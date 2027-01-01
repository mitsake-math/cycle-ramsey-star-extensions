import A5Seven073
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c16070 (_x12 : p false 2 3) (_x25 : ¬ p true 0 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h1 h0)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 4 6 := fun t => c12029 h h5 h4 t _x7 h1 h0
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : ¬ p false 3 6 := fun t => c16068 h t _x25 _x7
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p true 2 5 := fun t => c773 h h0 h3 t h2 h7 h9
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c16067 h t _x25 _x7)
  have h12 : ¬ p true 5 6 := fun t => c16066 h t _x25 _x7
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 0 2 := fun t => c16065 h t _x25 _x7
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16059 h t _x25 _x7)
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h1 h0)
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h1 h0)
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h1 h0)
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h1 h0)
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h22 : ¬ p true 3 5 := fun t => c5792 h _x12 h0 t h15
  have h23 : ¬ p false 2 6 := fun t => c290 h h21 h11 h4 h19 _x12 t
  have h24 : ¬ p false 1 6 := fun t => c306 h h18 h11 t h13 h20 _x12
  have h25 : ¬ p false 1 4 := fun t => c120 h h5 h18 _x12 h20 h4 t
  have h26 : p true 2 6 := Classical.byContradiction (fun t => c15 h h23 t)
  have h27 : p true 1 6 := Classical.byContradiction (fun t => c11 h h24 t)
  have h28 : p true 1 4 := Classical.byContradiction (fun t => c9 h h25 t)
  exact c13386 h h22 h7 h9 h3 h16 h26 h17 h27 h10 h0 h28
theorem c16071 (_x9 : p false 1 4) (_x25 : ¬ p true 0 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c16070 h t _x25 _x7
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h3 h2)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : ¬ p false 4 6 := fun t => c12029 h h7 h6 t _x7 h3 h2
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p false 3 6 := fun t => c16068 h t _x25 _x7
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p true 2 5 := fun t => c773 h h2 h5 t h4 h9 h11
  have h13 : ¬ p true 5 6 := fun t => c16066 h t _x25 _x7
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16059 h t _x25 _x7)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h3 h2)
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h3 h2)
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h3 h2)
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h3 h2)
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h21 : ¬ p false 2 6 := fun t => c470 h h20 h7 _x9 h6 h19 t
  have h22 : ¬ p false 1 6 := fun t => c576 h h7 h17 h18 h14 t _x9
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c15 h h21 t)
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  exact c13318 h h13 h12 h1 h24 h16 h23 h15 h9 h5 h2
theorem c16072 (_x25 : ¬ p true 0 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h1 h0)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h1 h0)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h1 h0)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h1 h0)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h1 h0)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : ¬ p false 4 6 := fun t => c12029 h h9 h7 t _x7 h1 h0
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : ¬ p false 0 2 := fun t => c16065 h t _x25 _x7
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p true 5 6 := fun t => c16066 h t _x25 _x7
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c16067 h t _x25 _x7)
  have h16 : ¬ p false 3 6 := fun t => c16068 h t _x25 _x7
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h18 : ¬ p true 0 1 := fun t => c165 h h13 t h0 h17 h11 h2
  have h19 : ¬ p true 2 5 := fun t => c773 h h0 h8 t h4 h11 h17
  have h20 : ¬ p false 2 3 := fun t => c16070 h t _x25 _x7
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h22 : ¬ p true 1 5 := fun t => c751 h t h8 h21 h17 h11 h4
  have h23 : ¬ p false 1 4 := fun t => c16071 h t _x25 _x7
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h23 t)
  have h25 : ¬ p true 0 3 := fun t => c13076 h t h24 h11 h15 h13 h6 h1 h0
  have h26 : ¬ p true 1 6 := fun t => c3815 h h22 h17 h2 h21 h24 h0 t h11 h14 h19 h8
  have h27 : p true 3 5 := Classical.byContradiction (fun t => c1095 h h18 h25 _x25 h1 h22 h19 t h14)
  have h28 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h26)
  have h29 : ¬ p true 2 6 := fun t => c785 h h0 h8 t h11 h4 h27
  have h30 : ¬ p false 2 6 := fun t => c300 h h3 h15 h28 t h6 h5
  exact c15 h h30 h29
theorem c16073 (_x42 : p true 5 6) (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h2 : ¬ p false 4 6 := fun t => c12026 h _x1 t _x7 h1 h0
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16072 h t _x7)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h1 h0)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h1 h0)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h1 h0)
  have h9 : ¬ p false 2 4 := fun t => c11192 h t h1 h0
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h1 h0)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h1 h0)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h14 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h16 : ¬ p true 3 5 := fun t => c765 h h0 h15 h6 h3 _x42 t
  have h17 : ¬ p true 3 6 := fun t => c761 h h0 h15 h6 h8 _x42 t
  have h18 : ¬ p true 2 6 := fun t => c393 h h5 h4 h15 t _x42 h8
  have h19 : ¬ p true 2 5 := fun t => c389 h h5 h4 h15 t _x42 h3
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h21 : ¬ p false 0 4 := fun t => c718 h h12 t _x16 h10 h11 h20
  have h22 : ¬ p false 4 5 := fun t => c686 h h12 h7 _x16 t h11 h20
  have h23 : ¬ p false 1 3 := fun t => c350 h h12 h7 t h13 h11 h20
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c1279 h _x1 _x7 h23 t h21 h9 h22 h2)
  have h25 : ¬ p false 0 2 := fun t => c340 h h7 t h20 h24 h13 h10
  have h26 : p true 0 2 := Classical.byContradiction (fun t => c2 h h25 t)
  have h27 : ¬ p true 1 6 := fun t => c441 h h5 h26 h15 t _x42 h8
  have h28 : ¬ p true 1 5 := fun t => c437 h h5 h26 h15 t _x42 h3
  exact c1911 h h14 h28 h19 h16 h1 h27 h18 h17
theorem c16074 (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p true 5 6 := fun t => c16073 h t h0 _x1 _x7
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h5 : ¬ p false 4 6 := fun t => c12026 h _x1 t _x7 h4 h3
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16072 h t _x7)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h4 h3)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h4 h3)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h4 h3)
  have h12 : ¬ p false 2 4 := fun t => c11192 h t h4 h3
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h4 h3)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h16 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h18 : ¬ p true 0 3 := fun t => c229 h h8 t h3 h17 _x36 h6
  have h19 : ¬ p true 3 6 := fun t => c163 h h8 h7 h3 t _x36 h9
  have h20 : ¬ p true 2 3 := fun t => c157 h h8 h7 h3 t _x36 h6
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h23 : ¬ p false 1 6 := fun t => c358 h h14 h10 h22 h13 h15 t
  have h24 : ¬ p false 0 4 := fun t => c714 h h14 t h0 h22 h13 h2
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c11 h h23 t)
  have h26 : ¬ p true 2 5 := fun t => c421 h h8 h7 h25 _x36 t h11
  have h27 : p true 1 5 := Classical.byContradiction (fun t => c1695 h h18 h20 _x37 h19 h16 t h26 h1)
  have h28 : ¬ p true 0 2 := fun t => c413 h t h7 h27 h11 h6 _x36
  have h29 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h28)
  have h30 : ¬ p false 1 3 := fun t => c330 h h14 h29 h13 h15 t h21
  have h31 : ¬ p false 4 5 := fun t => c650 h h14 h29 h13 t h0 h21
  exact c1279 h _x1 _x7 h30 h23 h24 h12 h31 h5
theorem c16075 (_x37 : ¬ p true 3 4) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h2 : ¬ p false 4 6 := fun t => c12026 h _x1 t _x7 h1 h0
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16072 h t _x7)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h1 h0)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h1 h0)
  have h8 : ¬ p false 2 4 := fun t => c11192 h t h1 h0
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h1 h0)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h1 h0)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h17 : ¬ p true 2 6 := fun t => c16074 h t _x37 _x1 _x7
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h19 : ¬ p false 0 4 := fun t => c718 h h11 t h16 h9 h10 h18
  have h20 : ¬ p false 4 5 := fun t => c686 h h11 h6 h16 t h10 h18
  have h21 : ¬ p false 1 3 := fun t => c350 h h11 h6 t h12 h10 h18
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c1279 h _x1 _x7 h21 t h19 h8 h20 h2)
  have h23 : ¬ p false 0 2 := fun t => c340 h h6 t h18 h22 h12 h9
  have h24 : ¬ p false 2 3 := fun t => c360 h h14 h6 t h18 h22 h12
  have h25 : p true 0 2 := Classical.byContradiction (fun t => c2 h h23 t)
  have h26 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  have h27 : ¬ p true 3 6 := fun t => c193 h h5 h25 h15 h0 t h3
  have h28 : ¬ p true 3 5 := fun t => c73 h h5 h25 h15 h0 t h7
  have h29 : ¬ p true 1 5 := fun t => c85 h h5 h25 h26 h0 t h7
  have h30 : ¬ p true 2 5 := fun t => c37 h h5 h4 h0 h26 t h7
  have h31 : ¬ p true 1 6 := fun t => c205 h h5 h25 h26 h0 t h3
  exact c1911 h h13 h29 h30 h28 h1 h31 h17 h27
theorem c16076 (_x4 : p false 0 4) (_x36 : p true 2 6) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h2 : ¬ p false 4 6 := fun t => c12026 h _x1 t _x7 h1 h0
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16072 h t _x7)
  have h6 : ¬ p true 2 3 := fun t => c157 h h5 h4 h0 t _x36 h3
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16075 h t _x1 _x7)
  have h9 : ¬ p true 0 2 := fun t => c161 h t h4 h0 h8 h3 _x36
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h1 h0)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p true 5 6 := fun t => c789 h h0 h12 _x36 t h11 h8
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p true 3 6 := fun t => c151 h h5 h4 h12 _x36 t h8
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : ¬ p false 2 4 := fun t => c11192 h t h1 h0
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h1 h0)
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h1 h0)
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h21 : ¬ p false 3 4 := fun t => c714 h h20 _x4 t h7 h19 h14
  have h22 : ¬ p false 4 5 := fun t => c722 h h20 _x4 t h19 h7 h16
  exact c11853 h h21 h7 h20 _x1 h2 h19 h16 h10 h22 _x7 h18 h17
theorem c16077 (_x36 : p true 2 6) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16075 h t _x1 _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h3 : ¬ p false 4 6 := fun t => c12026 h _x1 t _x7 h2 h1
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16072 h t _x7)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h2 h1)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h2 h1)
  have h9 : ¬ p false 2 4 := fun t => c11192 h t h2 h1
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h2 h1)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h2 h1)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h15 : ¬ p true 3 6 := fun t => c151 h h6 h5 h14 _x36 t h0
  have h16 : ¬ p true 5 6 := fun t => c789 h h1 h14 _x36 t h8 h0
  have h17 : ¬ p true 0 2 := fun t => c161 h t h5 h1 h0 h4 _x36
  have h18 : ¬ p true 2 3 := fun t => c157 h h6 h5 h1 t _x36 h4
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h21 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h23 : ¬ p false 1 3 := fun t => c330 h h12 h21 h11 h13 t h19
  have h24 : ¬ p false 1 6 := fun t => c332 h h7 h21 h11 h13 t h19
  have h25 : ¬ p false 0 4 := fun t => c16076 h t _x36 _x1 _x7
  have h26 : p false 3 4 := Classical.byContradiction (fun t => c8033 h h25 _x1 h10 h23 _x7 h11 h22 h7 h20 h24 h12 t)
  have h27 : p false 4 5 := Classical.byContradiction (fun t => c1279 h _x1 _x7 h23 h24 h25 h9 t h3)
  exact c650 h h12 h21 h11 h27 h26 h19
theorem c16078 (_x2 : p false 0 2) (_x42 : p true 5 6) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h1 h0)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h1 h0)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 3 6 := fun t => c761 h h0 h4 h2 h3 _x42 t
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 3 4 := fun t => c16073 h _x42 t _x1 _x7
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h1 h0)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h1 h0)
  have h12 : ¬ p true 2 6 := fun t => c16077 h t _x1 _x7
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : ¬ p false 1 3 := fun t => c350 h h9 h10 t h8 h11 h13
  have h15 : ¬ p false 4 6 := fun t => c12026 h _x1 t _x7 h1 h0
  have h16 : ¬ p false 2 4 := fun t => c11192 h t h1 h0
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h1 h0)
  have h18 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h20 : ¬ p false 1 6 := fun t => c332 h h10 _x2 h11 h8 t h6
  have h21 : ¬ p false 4 5 := fun t => c15578 h h10 h6 _x2 _x7 h13 h19 h17 t _x1
  exact c1277 h _x1 _x7 h14 h20 h16 h7 h21 h15
theorem c16079 (_x42 : p true 5 6) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 2 6 := fun t => c16077 h t _x1 _x7
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16075 h t _x1 _x7)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h4 : ¬ p false 4 6 := fun t => c12026 h _x1 t _x7 h3 h2
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16072 h t _x7)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h3 h2)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h3 h2)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p true 2 5 := fun t => c777 h h2 h10 t _x42 h5 h1
  have h12 : ¬ p true 3 5 := fun t => c765 h h2 h10 h7 h5 _x42 t
  have h13 : ¬ p true 3 6 := fun t => c761 h h2 h10 h7 h8 _x42 t
  have h14 : ¬ p false 0 2 := fun t => c16078 h t _x42 _x1 _x7
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : ¬ p true 1 6 := fun t => c441 h h6 h15 h10 t _x42 h8
  have h17 : ¬ p true 1 5 := fun t => c437 h h6 h15 h10 t _x42 h5
  exact c1911 h h9 h17 h11 h12 h3 h16 h0 h13
theorem c16080 (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h1 h0)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h1 h0)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h5 : ¬ p true 2 6 := fun t => c16077 h t _x1 _x7
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : ¬ p false 1 6 := fun t => c340 h h2 _x2 h6 t h4 h3
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p true 5 6 := fun t => c16079 h t _x1 _x7
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h1 h0)
  have h13 : ¬ p false 1 3 := fun t => c350 h h11 h2 t h4 h12 h6
  have h14 : ¬ p false 4 6 := fun t => c12026 h _x1 t _x7 h1 h0
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c16072 h t _x7)
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h1 h0)
  have h18 : ¬ p false 2 4 := fun t => c11192 h t h1 h0
  have h19 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  have h21 : ¬ p false 3 4 := fun t => c718 h h11 _x4 t h3 h12 h6
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c1277 h _x1 _x7 h13 h7 h18 h21 t h14)
  have h23 : ¬ p false 3 6 := fun t => c11642 h t h7 h14 h6 _x1 _x2 _x7 h22 h3 h18 h20
  have h24 : ¬ p false 2 3 := fun t => c680 h _x4 h2 t h6 h10 h22
  have h25 : p true 3 6 := Classical.byContradiction (fun t => c18 h h23 t)
  have h26 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  exact c183 h h16 h15 h8 h25 h26 h17
theorem c16081 (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h1 h3)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h1 h3)
  have h6 : ¬ p true 2 6 := fun t => c16077 h t _x1 _x7
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : ¬ p false 1 3 := fun t => c350 h h2 h4 t h0 h5 h7
  have h9 : ¬ p false 4 6 := fun t => c12026 h _x1 t _x7 h1 h3
  have h10 : ¬ p false 2 4 := fun t => c11192 h t h1 h3
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h1 h3)
  have h12 : ¬ p false 1 6 := fun t => c340 h h4 _x2 h7 t h0 h11
  have h13 : ¬ p false 0 4 := fun t => c16080 h t _x2 _x1 _x7
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c1280 h _x1 _x7 h8 h12 h13 h10 t h9)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c1279 h _x1 _x7 h8 h12 h13 h10 t h9)
  exact c686 h h2 h4 h14 h15 h5 h7
theorem c16082 (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h3 : ¬ p false 4 6 := fun t => c12026 h _x1 t _x7 h2 h0
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16072 h t _x7)
  have h6 : ¬ p false 0 2 := fun t => c16081 h t _x1 _x7
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p true 3 6 := fun t => c193 h h5 h7 h1 h0 t h4
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h2 h0)
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h2 h0)
  have h14 : ¬ p true 2 6 := fun t => c16077 h t _x1 _x7
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h16 : ¬ p false 1 3 := fun t => c350 h h11 h12 t h10 h13 h15
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16075 h t _x1 _x7)
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h19 : ¬ p false 2 4 := fun t => c11192 h t h2 h0
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h2 h0)
  have h21 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  have h23 : ¬ p false 3 4 := fun t => c718 h h11 _x4 t h20 h13 h15
  have h24 : ¬ p false 1 4 := fun t => c470 h h11 _x4 t h10 h13 h15
  have h25 : ¬ p false 4 5 := fun t => c700 h _x4 h12 h9 h15 h13 t
  have h26 : p true 1 4 := Classical.byContradiction (fun t => c9 h h24 t)
  have h27 : p false 1 6 := Classical.byContradiction (fun t => c1277 h _x1 _x7 h16 t h19 h23 h25 h3)
  have h28 : ¬ p true 2 3 := fun t => c12012 h h7 t h26 h17 h5 h18 h1 h2 h0
  have h29 : ¬ p false 2 3 := fun t => c360 h h22 h12 t h15 h27 h10
  exact c12 h h29 h28
theorem c16083 (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 4 := fun t => c16082 h t _x1 _x7
  have h1 : ¬ p false 0 2 := fun t => c16081 h t _x1 _x7
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : ¬ p true 5 6 := fun t => c16079 h t _x1 _x7
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h6 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h6 h8)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h6 h8)
  have h11 : ¬ p true 2 6 := fun t => c16077 h t _x1 _x7
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : ¬ p false 1 3 := fun t => c350 h h7 h9 t h5 h10 h12
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16075 h t _x1 _x7)
  have h15 : ¬ p false 4 6 := fun t => c12026 h _x1 t _x7 h6 h8
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c16072 h t _x7)
  have h18 : ¬ p false 2 4 := fun t => c11192 h t h6 h8
  have h19 : ¬ p true 0 5 := fun t => c10284 h t h8
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  have h21 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h22 : ¬ p false 1 4 := fun t => c562 h h7 h9 _x16 t h5 h4
  have h23 : ¬ p false 4 5 := fun t => c686 h h7 h9 _x16 t h10 h12
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h22 t)
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c1279 h _x1 _x7 h13 t h0 h18 h23 h15)
  have h26 : ¬ p true 2 3 := fun t => c12012 h h2 t h24 h14 h17 h16 h21 h6 h8
  have h27 : ¬ p false 2 3 := fun t => c360 h h20 h9 t h12 h25 h5
  exact c12 h h27 h26
theorem c16084 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16072 h t _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h2 h1)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h2 h1)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t h2 h1
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h2 h1)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p false 4 6 := fun t => c12026 h _x1 t _x7 h2 h1
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16075 h t _x1 _x7)
  have h15 : ¬ p true 2 6 := fun t => c16077 h t _x1 _x7
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h17 : ¬ p false 0 2 := fun t => c16081 h t _x1 _x7
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h19 : ¬ p true 3 6 := fun t => c193 h h0 h18 h10 h1 t h13
  have h20 : ¬ p true 3 5 := fun t => c73 h h0 h18 h10 h1 t h4
  have h21 : ¬ p true 2 5 := fun t => c41 h h18 h11 h1 h14 h4 t
  have h22 : ¬ p false 0 4 := fun t => c16082 h t _x1 _x7
  have h23 : ¬ p false 3 4 := fun t => c16083 h t _x1 _x7
  have h24 : ¬ p false 2 3 := fun t => c11529 h h8 h12 t h22 h16 h23 h3 _x1 h6 _x7 h5 h7
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  have h26 : ¬ p true 1 5 := fun t => c85 h h0 h18 h25 h1 t h4
  have h27 : ¬ p true 1 6 := fun t => c205 h h0 h18 h25 h1 t h13
  exact c1911 h h9 h26 h21 h20 h2 h27 h15 h19
theorem c16085 (_x4 : p false 0 4) (_x15 : ¬ p false 2 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c16084 h t _x7)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16072 h t _x7)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h3 h2)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h3 h2)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h3 h2)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p false 4 6 := fun t => c12029 h _x4 h8 t _x7 h3 h2
  have h11 : ¬ p false 0 2 := fun t => c4881 h _x4 h4 h0 t
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h14 : ¬ p true 3 6 := fun t => c193 h h1 h13 h9 h2 t h12
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : ¬ p false 2 3 := fun t => c286 h h7 h0 h8 h6 t h15
  have h17 : ¬ p false 1 4 := fun t => c590 h h7 _x4 t h8 h5 h15
  have h18 : ¬ p false 4 5 := fun t => c11560 h _x4 h15 h1 h12 h0 h6 h13 t h3 h2
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c1477 h h11 _x7 h16 _x15 h17 t h18 h10)
  have h21 : ¬ p true 1 6 := fun t => c205 h h1 h13 h19 h2 t h12
  have h22 : ¬ p false 1 6 := fun t => c598 h h7 _x4 h20 h5 h8 t
  exact c11 h h22 h21
theorem c16086 (_x12 : p false 2 3) (_x30 : p true 1 4) (_x2 : p false 0 2) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h2 h1)
  have h4 : ¬ p true 3 5 := fun t => c785 h h1 h0 _x36 _x41 h3 t
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16072 h t _x7)
  have h6 : ¬ p true 0 3 := fun t => c229 h h5 t h1 h0 _x36 _x41
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c16084 h t _x7)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h2 h1)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h2 h1)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h12 : ¬ p false 3 6 := fun t => c286 h h10 h7 h11 h9 _x12 t
  have h13 : ¬ p true 2 5 := fun t => c12008 h _x2 _x30 _x12 h11 _x36 _x41 h7 t h0 h2 h1
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h15 : ¬ p true 0 1 := fun t => c163 h h5 t h1 h14 _x36 h8
  have h16 : ¬ p true 0 2 := fun t => c193 h h5 t h0 h1 h14 _x41
  have h17 : ¬ p true 5 6 := fun t => c761 h h1 h0 h8 h3 t h14
  have h18 : ¬ p true 1 5 := fun t => c819 h t h1 h14 _x36 h8 h3
  exact c1105 h h15 h16 h6 h2 h18 h13 h4 h17
theorem c16087 (_x2 : p false 0 2) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h2 h1)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h2 h1)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c16084 h t _x7)
  have h8 : ¬ p false 4 6 := fun t => c526 h h5 h7 h4 h6 _x16 t
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p true 3 5 := fun t => c785 h h1 h0 _x36 h9 h3 t
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c16072 h t _x7)
  have h12 : ¬ p true 0 3 := fun t => c229 h h11 t h1 h0 _x36 h9
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h2 h1)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h2 h1)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h2 h1)
  have h16 : ¬ p false 1 4 := fun t => c52 h _x2 h7 t _x16 h6 h15
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p false 2 3 := fun t => c16086 h t h17 _x2 h9 _x36 _x7
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c7057 h h18 h16 _x7 t h5 h12 h4 _x16 h8 h7)
  have h21 : ¬ p true 0 1 := fun t => c157 h h11 t h1 h19 _x36 h9
  have h22 : ¬ p true 1 5 := fun t => c799 h t h1 h19 _x36 h9 h3
  have h23 : ¬ p true 5 6 := fun t => c801 h h17 h1 h19 _x36 t h3
  have h24 : ¬ p false 1 6 := fun t => c332 h h14 _x2 h15 h4 t h20
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c11 h h24 t)
  have h26 : ¬ p true 0 2 := fun t => c205 h h11 t h19 h1 h25 h9
  have h27 : ¬ p true 2 5 := fun t => c795 h h25 h1 h19 t h3 h9
  exact c3178 h h26 h21 h12 h23 h19 h10 h25 h22 h13 h27 h1
theorem c16088 (_x16 : p false 3 4) (_x15 : ¬ p false 2 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 4 := fun t => c16085 h t _x15 _x7
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c16084 h t _x7)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16072 h t _x7)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h5 h4)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h5 h4)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p false 4 6 := fun t => c526 h h8 h2 h9 h6 _x16 t
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : ¬ p false 0 2 := fun t => c16087 h t _x16 h1 _x7
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : ¬ p true 3 6 := fun t => c193 h h3 h16 h12 h4 t h14
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h19 : ¬ p false 2 3 := fun t => c286 h h8 h2 h9 h7 t h18
  have h20 : ¬ p false 1 4 := fun t => c612 h h8 h11 h9 t _x16 h18
  exact c12628 h _x15 _x16 h20 h19 h0 h15 h9 h2 h13 _x7 h8
theorem c16089 (_x12 : p false 2 3) (_x30 : p true 1 4) (_x15 : ¬ p false 2 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h2 h0)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 3 4 := fun t => c16088 h t _x15 _x7
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : ¬ p true 5 6 := fun t => c789 h h0 h4 h1 t h3 h6
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c16084 h t _x7)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16072 h t _x7)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h2 h0)
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h2 h0)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h2 h0)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h15 : ¬ p false 3 6 := fun t => c286 h h13 h8 h14 h12 _x12 t
  have h16 : ¬ p false 1 6 := fun t => c358 h h13 h11 _x12 h12 h14 t
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h19 : ¬ p true 0 1 := fun t => c163 h h9 t h0 h17 h1 h10
  have h20 : ¬ p true 0 3 := fun t => c247 h h9 t h17 h18 h4 h10
  have h21 : ¬ p true 0 2 := fun t => c223 h h9 t h1 h17 h0 _x30
  have h22 : ¬ p true 2 5 := fun t => c771 h h18 h4 t h3 h6 h17
  have h23 : ¬ p true 1 5 := fun t => c819 h t h0 h17 h1 h10 h3
  have h24 : ¬ p true 3 5 := fun t => c759 h h18 h4 h10 h3 t h17
  exact c1105 h h19 h21 h20 h2 h23 h22 h24 h7
theorem c16090 (_x39 : p true 3 6) (_x30 : p true 1 4) (_x15 : ¬ p false 2 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p false 3 4 := fun t => c16088 h t _x15 _x7
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16072 h t _x7)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h7 : ¬ p false 2 3 := fun t => c16089 h t _x30 _x15 _x7
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : ¬ p true 0 1 := fun t => c12020 h h8 h4 h5 _x30 h1 h2 t _x7 h0 h6
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h0 h6)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p true 5 6 := fun t => c789 h h6 h11 h2 t h10 h4
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h0 h6)
  have h14 : ¬ p true 0 2 := fun t => c223 h h5 t h2 _x39 h6 _x30
  have h15 : ¬ p true 2 5 := fun t => c821 h _x30 h6 _x39 h2 t h10
  have h16 : ¬ p true 0 3 := fun t => c249 h h5 t _x39 h2 h11 _x30
  have h17 : ¬ p true 1 5 := fun t => c819 h t h6 _x39 h2 h13 h10
  have h18 : ¬ p true 3 5 := fun t => c781 h _x30 h11 h2 _x39 t h10
  exact c1105 h h9 h14 h16 h0 h17 h15 h18 h12
theorem c16091 (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 3 4 := fun t => c16088 h t _x15 _x7
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : ¬ p false 0 4 := fun t => c16085 h t _x15 _x7
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c16084 h t _x7)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16072 h t _x7)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h7 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h7 h6)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h7 h6)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h7 h6)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h7 h6)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h7 h6)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : ¬ p false 1 4 := fun t => c11997 h t _x20 h4 h13 h7 h6
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : ¬ p false 2 3 := fun t => c16089 h t h15 _x15 _x7
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h18 : ¬ p true 1 6 := fun t => c13337 h h3 h10 h5 h6 h1 t h8 h17
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : ¬ p false 4 5 := fun t => c544 h h9 h4 h19 _x20 t h11
  have h21 : ¬ p true 3 6 := fun t => c16090 h t h15 _x15 _x7
  have h22 : p false 0 2 := Classical.byContradiction (fun t => c1481 h t _x7 h16 _x15 h2 h14 h0 h20)
  have h23 : ¬ p false 3 6 := fun t => c304 h h22 h4 h19 t h11 h12
  exact c18 h h23 h21
theorem c16092 (_x12 : p false 2 3) (_x15 : ¬ p false 2 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h2 h1)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : ¬ p false 4 6 := fun t => c16091 h t _x15 _x7
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : ¬ p true 3 5 := fun t => c785 h h1 h0 h4 h6 h3 t
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16072 h t _x7)
  have h9 : ¬ p true 0 3 := fun t => c229 h h8 t h1 h0 h4 h6
  have h10 : ¬ p false 3 4 := fun t => c16088 h t _x15 _x7
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p true 5 6 := fun t => c789 h h1 h0 h4 t h3 h11
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c16084 h t _x7)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h2 h1)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h2 h1)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h2 h1)
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h19 : ¬ p false 3 6 := fun t => c286 h h17 h13 h18 h16 _x12 t
  have h20 : ¬ p false 1 6 := fun t => c358 h h17 h15 _x12 h16 h18 t
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h23 : ¬ p true 0 1 := fun t => c163 h h8 t h1 h21 h4 h14
  have h24 : ¬ p true 2 5 := fun t => c771 h h22 h0 t h3 h11 h21
  have h25 : ¬ p true 1 5 := fun t => c819 h t h1 h21 h4 h14 h3
  have h26 : ¬ p true 0 2 := fun t => c199 h h8 t h0 h22 h21 h11
  exact c1105 h h23 h26 h9 h2 h25 h24 h7 h12
theorem c16093 (_x39 : p true 3 6) (_x15 : ¬ p false 2 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p false 4 6 := fun t => c16091 h t _x15 _x7
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h3 h0)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : ¬ p false 2 3 := fun t => c16092 h t _x15 _x7
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : ¬ p true 1 5 := fun t => c799 h t h0 h7 h5 h2 h4
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16072 h t _x7)
  have h10 : ¬ p true 0 1 := fun t => c157 h h9 t h0 h7 h5 h2
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p true 3 5 := fun t => c785 h h0 h11 h5 h2 h4 t
  have h13 : ¬ p true 0 3 := fun t => c229 h h9 t h0 h11 h5 h2
  have h14 : ¬ p false 3 4 := fun t => c16088 h t _x15 _x7
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c789 h h0 h11 h5 t h4 h15
  have h17 : ¬ p true 0 2 := fun t => c193 h h9 t h11 h0 _x39 h2
  have h18 : ¬ p true 2 5 := fun t => c773 h h0 h11 t h4 h2 _x39
  exact c1105 h h10 h17 h13 h3 h8 h18 h12 h16
theorem c16094 (_x15 : ¬ p false 2 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c16084 h t _x7)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16072 h t _x7)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h3 h2)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h3 h2)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h3 h2)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h3 h2)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h11 : ¬ p false 0 4 := fun t => c16085 h t _x15 _x7
  have h12 : ¬ p false 3 4 := fun t => c16088 h t _x15 _x7
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 5 6 := fun t => c789 h h2 h9 h10 t h6 h13
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : ¬ p false 4 6 := fun t => c16091 h t _x15 _x7
  have h17 : ¬ p false 2 3 := fun t => c16092 h t _x15 _x7
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h19 : ¬ p true 1 6 := fun t => c13337 h h10 h6 h1 h2 h13 t h4 h18
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h21 : ¬ p true 3 6 := fun t => c16093 h t _x15 _x7
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h21)
  have h23 : ¬ p false 0 2 := fun t => c332 h h5 t h7 h8 h20 h22
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c1480 h h23 _x7 h17 _x15 h11 t h12 h16)
  have h25 : p false 4 5 := Classical.byContradiction (fun t => c1478 h h23 _x7 h17 _x15 h11 h12 t h16)
  exact c520 h h5 h0 h24 h25 h15 h22
theorem c16095 (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h3 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h3 h1)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h3 h1)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h3 h1)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h3 h1)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h3 h1)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c16072 h t _x7)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c16084 h t _x7)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c16094 h t _x7)
  have h13 : ¬ p false 4 6 := fun t => c12028 h h12 t _x7 h3 h1
  have h14 : ¬ p false 3 6 := fun t => c288 h h8 h11 h2 h5 h12 t
  have h15 : ¬ p false 1 6 := fun t => c300 h h8 h11 t h12 h5 h6
  have h16 : ¬ p false 2 3 := fun t => c290 h h4 h11 h2 h6 t h12
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h21 : ¬ p true 0 1 := fun t => c183 h h10 t h19 h18 h20 h9
  have h22 : ¬ p true 0 3 := fun t => c247 h h10 t h18 h19 h0 h9
  have h23 : ¬ p true 5 6 := fun t => c761 h h1 h0 h9 h7 t h18
  have h24 : ¬ p true 3 5 := fun t => c759 h h19 h0 h9 h7 t h18
  have h25 : ¬ p true 1 5 := fun t => c751 h t h0 h20 h18 h17 h7
  have h26 : ¬ p true 0 2 := fun t => c193 h h10 t h0 h1 h18 h17
  have h27 : ¬ p true 2 5 := fun t => c773 h h1 h0 t h7 h17 h18
  exact c3178 h h26 h21 h22 h23 h20 h24 h19 h25 h9 h27 h1
theorem c16096 (_x17 : p false 3 5) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 4 5 := fun t => c72 h h2 _x2 h0 h1 _x17 t
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h5 : ¬ p true 0 5 := fun t => c391 h t _x22 _x28 _x36 _x41 h4
  have h6 : ¬ p true 0 6 := fun t => c387 h t _x22 _x28 _x35 h4 _x41
  have h7 : ¬ p true 0 2 := fun t => c413 h t _x22 _x31 h4 _x41 _x36
  have h8 : ¬ p true 3 4 := fun t => c771 h _x32 _x28 _x35 h4 t _x39
  have h9 : ¬ p true 2 3 := fun t => c751 h _x31 _x28 t _x39 _x41 h4
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h11 : ¬ p true 2 4 := fun t => c12329 h h9 t h7 _x32 h4 h5 _x25 h8 _x28 _x29 h6
  have h12 : ¬ p false 2 4 := fun t => c134 h h10 h2 t h0 h1 _x17
  exact c13 h h12 h11
theorem c16097 (_x39 : p true 3 6) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x18 : p false 3 6) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 4 6 := fun t => c192 h h1 _x2 h0 h2 _x18 t
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : ¬ p false 3 5 := fun t => c16096 h t _x39 _x32 _x31 h4 _x2 _x28 _x29 _x36 _x35 _x25 _x22
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p true 3 4 := fun t => c767 h _x32 _x28 _x35 h6 t h4
  have h8 : ¬ p true 0 6 := fun t => c267 h t _x22 _x28 _x35 h6 _x39
  have h9 : ¬ p true 1 4 := fun t => c769 h t _x28 _x35 h6 _x39 h4
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  exact c194 h h11 _x2 h0 h12 h10 _x18
theorem c16098 (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 0 5 := fun t => c391 h t _x22 _x28 _x36 _x41 _x40
  have h1 : ¬ p true 0 6 := fun t => c387 h t _x22 _x28 _x35 _x40 _x41
  have h2 : ¬ p true 0 2 := fun t => c413 h t _x22 _x31 _x40 _x41 _x36
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12163 h _x39 h2 h0 _x25 _x36 t _x31 _x41 _x28 _x29 h1)
  have h4 : ¬ p true 3 4 := fun t => c861 h _x32 _x31 _x40 t h3 _x36
  have h5 : ¬ p true 3 5 := fun t => c747 h _x32 _x28 h3 t _x40 _x41
  exact c988 h h2 _x25 h0 h1 _x29 h4 h5 _x39
theorem c16099 (_x32 : p true 1 6) (_x31 : p true 1 5) (_x18 : p false 3 6) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 4 6 := fun t => c192 h h1 _x2 h0 h2 _x18 t
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c16097 h t _x32 _x31 _x18 _x2 _x28 _x29 _x36 _x35 _x25 _x22
  have h6 : ¬ p true 4 5 := fun t => c16098 h t h5 _x32 _x31 h4 _x28 _x29 _x36 _x35 _x25 _x22
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : ¬ p false 3 5 := fun t => c72 h h1 _x2 h0 h2 t h7
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : ¬ p true 3 4 := fun t => c767 h _x32 _x28 _x35 h9 t h4
  have h11 : ¬ p true 0 3 := fun t => c301 h t _x22 _x32 _x36 _x35 h9
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h13 : ¬ p false 0 5 := fun t => c70 h t _x2 h0 h2 h12 h7
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h15 : ¬ p true 1 4 := fun t => c403 h h14 _x22 t h4 _x36 _x35
  exact c14429 h _x35 _x32 _x22 h14 h4 _x25 h15 h11 _x36 _x29 _x28
theorem c16100 (_x31 : p true 1 5) (_x18 : p false 3 6) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 4 6 := fun t => c192 h h1 _x2 h0 h2 _x18 t
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : ¬ p true 1 6 := fun t => c16099 h t _x31 _x18 _x2 _x28 _x29 _x36 _x35 _x25 _x22
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : ¬ p false 3 4 := fun t => c198 h h1 _x2 h0 h6 _x18 t
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p true 3 5 := fun t => c783 h _x31 _x28 _x36 h4 h8 t
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : ¬ p false 4 5 := fun t => c72 h h1 _x2 h0 h2 h10 t
  have h12 : ¬ p false 0 5 := fun t => c318 h t _x2 h0 h6 _x18 h10
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  exact c391 h h14 _x22 _x28 _x36 h4 h13
theorem c16101 (_x17 : p false 3 5) (_x10 : p false 1 5) (_x18 : p false 3 6) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c192 h _x4 _x2 h0 _x8 _x18 t
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : ¬ p false 4 5 := fun t => c72 h _x4 _x2 h0 _x8 _x17 t
  have h4 : ¬ p false 0 6 := fun t => c314 h t _x2 h0 _x10 _x17 _x18
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  exact c387 h h6 _x22 _x28 _x35 h5 h2
theorem c16102 (_x32 : p true 1 6) (_x38 : p true 3 5) (_x10 : p false 1 5) (_x41 : p true 4 6) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 3 4 := fun t => c767 h _x32 _x28 _x35 _x38 t _x41
  have h2 : ¬ p true 0 3 := fun t => c301 h t _x22 _x32 _x36 _x35 _x38
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h5 : ¬ p false 4 5 := fun t => c80 h h4 _x2 h0 _x10 t h3
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h7 : ¬ p true 0 5 := fun t => c391 h t _x22 _x28 _x36 _x41 h6
  have h8 : ¬ p true 2 3 := fun t => c747 h _x32 _x28 t _x38 h6 _x41
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  exact c140 h h9 _x4 h3 h10 h0 _x10
theorem c16103 (_x18 : p false 3 6) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 4 6 := fun t => c192 h h2 _x2 h0 h1 _x18 t
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : ¬ p true 1 5 := fun t => c16100 h t _x18 _x2 _x28 _x29 _x36 _x35 _x25 _x22
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : ¬ p false 3 5 := fun t => c16101 h t h6 _x18 _x2 _x28 h1 _x35 h2 _x22
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : ¬ p true 1 6 := fun t => c16102 h t h8 h6 h4 _x2 _x28 _x36 _x35 h2 _x22
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 3 4 := fun t => c198 h h2 _x2 h0 h10 _x18 t
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c153 h t _x22 _x28 _x36 h4 h12
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p false 2 4 := fun t => c246 h h2 h14 _x18 h10 h0 t
  have h16 : ¬ p false 5 6 := fun t => c316 h h14 _x2 h0 h6 t _x18
  have h17 : ¬ p false 4 5 := fun t => c580 h h2 h14 _x18 h10 h6 t
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h21 : ¬ p true 0 5 := fun t => c27 h t _x22 _x28 h18 h12 h8
  have h22 : ¬ p true 0 6 := fun t => c383 h t _x22 _x28 h18 h20 h19
  have h23 : ¬ p true 1 4 := fun t => c787 h t _x28 _x36 h19 h8 h12
  exact c887 h h13 _x25 h21 h22 _x29 h23 h5 h9
theorem c16104 (_x11 : ¬ p false 1 6) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p false 3 6 := fun t => c16103 h t _x2 _x28 _x29 h1 h2 _x25 _x22
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p false 4 5 := fun t => c72 h h6 _x2 h0 h7 _x17 t
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : ¬ p true 3 4 := fun t => c779 h h5 _x28 h1 h4 t h9
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h13 : ¬ p true 4 6 := fun t => c16096 h _x17 h4 h12 h5 t _x2 _x28 _x29 h1 h2 _x25 _x22
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h15 : ¬ p false 0 6 := fun t => c190 h t _x2 h0 h7 h11 h14
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c1881 h t _x10 _x14 h8 h15 _x11 _x15 h3)
  have h18 : ¬ p true 1 4 := fun t => c399 h h16 _x22 t h9 h2 h1
  have h19 : ¬ p false 1 4 := fun t => c74 h h17 _x2 h0 t h11 _x17
  exact c9 h h19 h18
theorem c16105 (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p false 3 6 := fun t => c16103 h t _x2 _x28 _x29 h1 h2 _x25 _x22
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : ¬ p true 0 3 := fun t => c289 h t _x22 h5 h2 h1 h4
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : ¬ p false 4 5 := fun t => c72 h h9 _x2 h0 h8 _x17 t
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : ¬ p true 3 4 := fun t => c779 h h5 _x28 h1 h4 t h11
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c16104 h t _x17 _x10 _x2 _x28 _x29 _x15 _x14 _x25 _x22)
  have h15 : ¬ p false 4 6 := fun t => c200 h h7 _x2 h0 h14 t h13
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h17 : ¬ p true 0 5 := fun t => c391 h t _x22 _x28 h1 h16 h11
  have h18 : ¬ p true 0 6 := fun t => c387 h t _x22 _x28 h2 h11 h16
  have h19 : ¬ p true 2 3 := fun t => c751 h h5 _x28 t h4 h16 h11
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h18)
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  exact c380 h h21 h20 _x17 h22 h0 h14
theorem c16106 (_x16 : p false 3 4) (_x11 : ¬ p false 1 6) (_x5 : p false 0 5) (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x18 : ¬ p false 3 6) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 5 := fun t => c70 h _x5 _x2 h0 _x8 _x16 t
  have h2 : ¬ p false 4 6 := fun t => c190 h _x6 _x2 h0 _x8 _x16 t
  exact c1862 h _x10 _x14 _x17 h1 _x11 _x15 _x18 h2
theorem c16107 (_x11 : ¬ p false 1 6) (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x27 : ¬ p true 0 6) (_x17 : ¬ p false 3 5) (_x24 : ¬ p true 0 3) (_x10 : ¬ p false 1 5) (_x18 : ¬ p false 3 6) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h8 : ¬ p false 3 4 := fun t => c16106 h t _x11 h0 h1 _x17 _x10 _x18 _x2 _x8 _x15 _x14
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : ¬ p true 4 6 := fun t => c783 h h3 _x28 h5 t h9 h2
  have h11 : ¬ p true 2 4 := fun t => c853 h h7 h3 h6 t h9 h4
  have h12 : ¬ p true 1 4 := fun t => c839 h h7 t h9 h2 h6 h5
  have h13 : ¬ p true 4 5 := fun t => c779 h h3 _x28 h5 h4 h9 t
  exact c1039 h _x23 _x24 _x26 _x27 h12 h11 h13 h10
theorem c16108 (_x40 : p true 4 5) (_x11 : p false 1 6) (_x6 : p false 0 6) (_x31 : p true 1 5) (_x39 : p true 3 6) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x36 : p true 2 6) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 3 4 := fun t => c779 h _x31 _x28 _x36 _x39 t _x40
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : ¬ p false 4 6 := fun t => c190 h _x6 _x2 h0 _x8 h2 t
  have h4 : ¬ p false 2 3 := fun t => c260 h _x6 _x4 h2 t h0 _x11
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  exact c751 h _x31 _x28 h6 _x39 h5 _x40
theorem c16109 (_x10 : ¬ p false 1 5) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p false 3 6 := fun t => c16103 h t _x2 _x28 _x29 h2 h1 _x25 _x22
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : ¬ p true 0 3 := fun t => c289 h t _x22 h7 h1 h2 h4
  have h9 : ¬ p false 3 5 := fun t => c16105 h t _x10 _x2 _x28 _x29 _x15 _x14 _x25 _x22
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p true 0 6 := fun t => c267 h t _x22 _x28 h1 h10 h4
  have h12 : ¬ p true 0 2 := fun t => c293 h t _x22 h7 h10 h4 h2
  have h13 : ¬ p true 0 5 := fun t => c271 h t _x22 _x28 h2 h4 h10
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c16107 h t h13 h12 h11 h9 h8 _x10 h3 _x2 _x28 h5 _x15 _x14)
  have h17 : ¬ p true 4 5 := fun t => c16108 h t h16 h14 h7 h4 _x2 _x28 h5 h2 h6
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h19 : ¬ p false 4 6 := fun t => c438 h h15 _x2 h0 h16 t h18
  have h20 : ¬ p false 3 4 := fun t => c620 h h14 h15 h18 t h5 h16
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c16 h h20 t)
  exact c783 h h7 _x28 h2 h21 h22 h10
theorem c16110 (_x17 : p false 3 5) (_x10 : p false 1 5) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c16103 h t _x2 _x28 _x29 _x36 _x35 _x25 _x22
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p false 4 5 := fun t => c72 h h4 _x2 h0 h3 _x17 t
  have h6 : ¬ p false 3 4 := fun t => c78 h h4 _x2 h0 _x10 _x17 t
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h9 : ¬ p true 0 3 := fun t => c33 h t _x22 _x28 _x35 h7 h8
  have h10 : ¬ p true 1 5 := fun t => c779 h t _x28 _x36 h2 h8 h7
  have h11 : ¬ p true 1 6 := fun t => c771 h t _x28 _x35 h7 h8 h2
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h14 : ¬ p false 2 4 := fun t => c126 h h4 h12 _x17 _x10 h0 t
  have h15 : ¬ p false 4 6 := fun t => c572 h h4 h12 _x17 _x10 h13 t
  have h16 : ¬ p false 5 6 := fun t => c320 h h12 _x2 h0 h13 t _x17
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h20 : ¬ p true 0 6 := fun t => c147 h t _x22 _x28 h17 h8 h2
  have h21 : ¬ p true 0 5 := fun t => c391 h t _x22 _x28 _x36 h18 h7
  have h22 : ¬ p true 1 4 := fun t => c775 h t _x28 _x35 h19 h2 h8
  have h23 : ¬ p true 0 2 := fun t => c14895 h h2 t h20 _x25 h11 h17 h19 h9 h22 h8 _x29 _x28
  exact c897 h h23 h9 h21 h20 _x29 h22 h10 h11
theorem c16111 (_x32 : p true 1 6) (_x38 : p true 3 5) (_x10 : p false 1 5) (_x39 : p true 3 6) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 6 := fun t => c267 h t _x22 _x28 _x35 _x38 _x39
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : ¬ p true 4 6 := fun t => c16102 h _x32 _x38 _x10 t _x2 _x28 _x36 _x35 _x4 _x22
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 3 4 := fun t => c190 h h2 _x2 h0 _x8 t h4
  have h6 : ¬ p false 4 5 := fun t => c434 h h2 _x2 h0 _x10 t h4
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  exact c771 h _x32 _x28 _x35 h8 h7 _x39
theorem c16112 (_x40 : p true 4 5) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : ¬ p false 3 6 := fun t => c16103 h t _x2 _x28 _x29 _x36 _x35 _x25 _x22
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p true 0 6 := fun t => c267 h t _x22 _x28 _x35 _x38 h3
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : ¬ p true 0 5 := fun t => c271 h t _x22 _x28 _x36 h3 _x38
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : ¬ p true 1 4 := fun t => c781 h t _x28 _x36 h3 _x38 _x40
  have h10 : ¬ p true 1 5 := fun t => c16108 h _x40 h1 h5 t h3 _x2 _x28 h7 _x36 h8
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c887 h t _x25 h6 h4 _x29 h9 h10 _x32)
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c892 h t _x25 h6 h4 _x29 h9 h10 _x32)
  have h13 : ¬ p true 3 4 := fun t => c33 h h11 _x22 _x28 _x35 _x40 t
  have h14 : ¬ p true 4 6 := fun t => c665 h h11 h12 _x36 t _x40 _x38
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  exact c190 h h5 _x2 h0 h7 h15 h16
theorem c16113 (_x2 : p false 0 2) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p false 3 6 := fun t => c16103 h t _x2 _x28 _x29 h2 h3 _x25 _x22
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c16109 h t _x2 _x28 _x29 _x15 _x14 _x25 _x22)
  have h8 : ¬ p false 3 5 := fun t => c16110 h t h7 _x2 _x28 _x29 h2 h3 _x25 _x22
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : ¬ p true 0 6 := fun t => c267 h t _x22 _x28 h3 h9 h6
  have h11 : ¬ p true 0 5 := fun t => c271 h t _x22 _x28 h2 h6 h9
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h14 : ¬ p true 1 6 := fun t => c16111 h t h9 h7 h6 _x2 _x28 h1 h2 h3 h4 _x22
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : ¬ p true 4 5 := fun t => c16112 h t h14 h9 _x2 _x28 _x29 h2 h3 _x25 _x22
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h18 : ¬ p false 4 6 := fun t => c434 h h12 _x2 h0 h7 h17 t
  have h19 : ¬ p false 2 3 := fun t => c84 h h4 _x2 t h1 h7 h17
  have h20 : ¬ p false 2 4 := fun t => c446 h h12 _x2 t h17 h7 h15
  have h21 : ¬ p false 3 4 := fun t => c620 h h12 h13 h17 t h1 h15
  have h22 : ¬ p false 5 6 := fun t => c440 h h4 _x2 h0 h15 t h17
  have h23 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h25 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h26 : p true 3 4 := Classical.byContradiction (fun t => c16 h h21 t)
  have h27 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  exact c2988 h h27 h25 h24 h23 h2 h6 h9 h26 h3
theorem c16114 (_x27 : p true 0 6) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 0 3 := fun t => c289 h t _x22 _x31 _x35 _x36 _x39
  have h1 : ¬ p true 4 6 := fun t => c413 h _x23 _x22 _x31 _x40 t _x36
  have h2 : ¬ p true 1 4 := fun t => c399 h _x27 _x22 t _x40 _x35 _x36
  have h3 : ¬ p true 2 4 := fun t => c411 h _x27 _x22 _x31 _x40 t _x36
  have h4 : ¬ p true 2 3 := fun t => c287 h _x27 _x22 _x31 _x35 t _x39
  exact c13947 h h3 h0 _x23 h4 h2 _x25 h1 _x31 _x27 _x29 _x28
theorem c16115 (_x6 : p false 0 6) (_x18 : p false 3 6) (_x40 : p true 4 5) (_x32 : p true 1 6) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x2 : ¬ p false 0 2) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p true 4 6 := fun t => c413 h h2 h4 h1 _x40 t h3
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 2 4 := fun t => c254 h _x6 _x4 t h0 _x8 _x18
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : ¬ p false 0 5 := fun t => c11953 h _x2 _x10 h6 _x15 _x18 _x4 _x1 _x14 _x17 h7 _x6 t
  have h10 : ¬ p true 0 5 := fun t => c419 h t h4 _x32 h3 h8 _x40
  exact c5 h h9 h10
theorem c16116 (_x18 : p false 3 6) (_x40 : p true 4 5) (_x32 : p true 1 6) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x2 : ¬ p false 0 2) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 4 6 := fun t => c413 h h1 h3 h0 _x40 t h2
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p false 0 6 := fun t => c16115 h t _x18 _x40 _x32 _x17 _x10 _x2 h5 _x15 _x14 _x4 _x1
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h9 : ¬ p true 1 4 := fun t => c399 h h8 h3 t _x40 h6 h2
  have h10 : ¬ p true 0 5 := fun t => c13929 h _x40 h4 _x32 t h0 h2 h8 _x29 _x28
  have h11 : ¬ p true 5 6 := fun t => c13523 h t _x40 h1 h0 h3 _x32 h8 _x29 _x28
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  exact c588 h h13 _x4 h12 h5 _x18 h14
theorem c16117 (_x40 : p true 4 5) (_x11 : ¬ p false 1 6) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p false 0 2 := fun t => c16113 h t _x28 _x29 _x15 _x14 _x25 h3
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : ¬ p true 4 6 := fun t => c413 h h5 h3 h2 _x40 t h7
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c16116 h t _x40 h1 _x17 _x10 h4 _x28 _x29 _x15 _x14 h9 _x1
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p true 0 3 := fun t => c289 h t h3 h2 h8 h7 h13
  have h15 : ¬ p true 0 6 := fun t => c16114 h t h13 _x40 h2 h5 _x28 _x29 h7 h8 _x25 h3
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h15)
  have h18 : ¬ p false 2 4 := fun t => c226 h h17 h16 h6 h0 t h11
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h20 : ¬ p false 5 6 := fun t => c9256 h _x11 h18 t h9 h4 _x15 _x17 _x10 h17 _x14 _x1
  have h21 : ¬ p true 5 6 := fun t => c429 h h5 h3 h1 t _x40 h19
  exact c21 h h20 h21
theorem c16118 (_x41 : ¬ p true 4 6) (_x39 : p true 3 6) (_x18 : p false 3 6) (_x27 : p true 0 6) (_x40 : ¬ p true 4 5) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x2 : ¬ p false 0 2) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p true 2 3 := fun t => c287 h _x27 h0 h1 _x35 t _x39
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : ¬ p true 3 5 := fun t => c293 h h5 h0 h1 t _x39 h4
  have h7 : ¬ p true 0 3 := fun t => c289 h t h0 h1 _x35 h4 _x39
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c1659 h h7 _x29 h2 h6 _x25 t _x40 _x41)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c1658 h h7 _x29 h2 h6 _x25 t _x40 _x41)
  have h13 : ¬ p true 5 6 := fun t => c14035 h _x35 _x40 _x28 h0 _x25 t _x41 h2 h7 _x27 _x29
  have h14 : ¬ p true 0 5 := fun t => c493 h _x27 t h1 h11 h12 h4
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  exact c13995 h h9 _x18 _x1 _x2 h15 h10 h3 _x11 h16 _x10 _x15 h8
theorem c16119 (_x39 : p true 3 6) (_x18 : p false 3 6) (_x27 : p true 0 6) (_x40 : ¬ p true 4 5) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x2 : ¬ p false 0 2) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 0 3 := fun t => c289 h t h3 h0 _x35 h2 _x39
  have h5 : ¬ p true 3 5 := fun t => c293 h h1 h3 h0 t _x39 h2
  have h6 : ¬ p true 2 3 := fun t => c287 h _x27 h3 h0 _x35 t _x39
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c16118 h t _x39 _x18 _x27 _x40 _x11 _x10 _x2 _x28 _x29 _x15 _x35 _x25 _x1)
  have h8 : ¬ p true 2 4 := fun t => c407 h _x27 h3 h0 _x35 t h7
  have h9 : ¬ p true 1 4 := fun t => c451 h _x27 h1 _x35 h0 t h7
  exact c1661 h h4 _x29 h6 h5 _x25 h9 h8 _x40
theorem c16120 (_x26 : p true 0 5) (_x38 : ¬ p true 3 5) (_x41 : ¬ p true 4 6) (_x39 : ¬ p true 3 6) (_x18 : p false 3 6) (_x27 : p true 0 6) (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 5 6 := fun t => c13899 h _x35 _x41 _x22 t _x32 _x26 _x31 _x36 _x27 _x29 _x28
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : ¬ p false 2 4 := fun t => c760 h h2 h0 t h1 h4 _x18
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : ¬ p true 1 4 := fun t => c497 h _x27 _x26 _x35 h6 t _x32
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c13904 h t h7 _x25 _x41 _x40 _x22 _x26 _x31 _x36 _x27 _x29 _x28)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c1649 h t _x29 _x38 _x39 _x25 h7 _x40 _x41)
  exact c359 h _x27 h9 h8 _x35 _x31 _x32
theorem c16121 (_x38 : ¬ p true 3 5) (_x41 : ¬ p true 4 6) (_x18 : p false 3 6) (_x27 : p true 0 6) (_x11 : ¬ p false 1 6) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 0 2 := fun t => c16113 h t _x28 _x29 _x15 _x14 _x25 h2
  have h4 : ¬ p true 4 5 := fun t => c16117 h t _x11 _x17 _x10 _x28 _x29 _x15 _x14 _x25 _x1
  have h5 : ¬ p true 3 6 := fun t => c16119 h t _x18 _x27 h4 _x11 _x10 h3 _x28 _x29 _x15 h1 _x25 _x1
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : ¬ p true 0 5 := fun t => c16120 h t _x38 _x41 h5 _x18 _x27 h4 h6 h7 _x28 _x29 h9 h1 _x25 h2
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 2 4 := fun t => c134 h h12 h10 t h0 h8 _x17
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c1168 h _x1 t _x10 _x11 h3 h13 _x14 _x15)
  have h16 : ¬ p false 5 6 := fun t => c588 h h12 h10 h15 h8 _x18 t
  have h17 : ¬ p false 2 3 := fun t => c130 h h12 h10 h15 h0 t _x17
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h20 : ¬ p true 0 3 := fun t => c307 h t h2 h6 h18 h1 h19
  exact c14070 h h1 h14 h4 _x41 _x38 h2 _x25 h18 h19 h20 h7 _x27 _x29
theorem c16122 (_x41 : ¬ p true 4 6) (_x18 : p false 3 6) (_x27 : p true 0 6) (_x11 : ¬ p false 1 6) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 0 2 := fun t => c16113 h t _x28 _x29 _x15 _x14 _x25 h1
  have h3 : ¬ p true 4 5 := fun t => c16117 h t _x11 _x17 _x10 _x28 _x29 _x15 _x14 _x25 _x1
  have h4 : ¬ p true 3 6 := fun t => c16119 h t _x18 _x27 h3 _x11 _x10 h2 _x28 _x29 _x15 h0 _x25 _x1
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c16121 h t _x41 _x18 _x27 _x11 _x17 _x10 _x28 _x29 _x15 _x14 _x25 _x1)
  have h11 : ¬ p true 2 3 := fun t => c327 h _x27 h8 t h10 h7 h6
  have h12 : ¬ p true 0 3 := fun t => c301 h t h1 h6 h9 h0 h10
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c1653 h h12 _x29 h11 h4 _x25 t h3 _x41)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c1654 h h12 _x29 h11 h4 _x25 t h3 _x41)
  have h16 : ¬ p true 0 5 := fun t => c493 h _x27 t h7 h15 h13 h9
  exact c15145 h _x10 h16 h11 h12 _x15 h2 h3 h4 _x1 h5 h13 h14 _x27 h15 _x29
theorem c16123 (_x18 : p false 3 6) (_x27 : p true 0 6) (_x11 : ¬ p false 1 6) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 4 5 := fun t => c16117 h t _x11 _x17 _x10 _x28 _x29 _x15 _x14 _x25 _x1
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 0 2 := fun t => c16113 h t _x28 _x29 _x15 _x14 _x25 h5
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c16122 h t _x18 _x27 _x11 _x17 _x10 _x28 _x29 _x15 _x14 _x25 _x1)
  have h13 : ¬ p true 2 4 := fun t => c407 h _x27 h5 h4 h10 t h12
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : ¬ p false 0 5 := fun t => c134 h t h11 h14 h0 h8 _x17
  have h16 : ¬ p false 5 6 := fun t => c760 h h8 h0 h14 h2 t _x18
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h19 : ¬ p true 2 3 := fun t => c12115 h h17 h1 h3 h9 h10 t h4 h5 h12 _x29
  exact c13922 h h19 h7 h12 h18 h3 h17 h4 h9 _x27 _x29 _x28
theorem c16124 (_x41 : ¬ p true 4 6) (_x38 : ¬ p true 3 5) (_x39 : p true 3 6) (_x27 : p true 0 6) (_x40 : ¬ p true 4 5) (_x10 : ¬ p false 1 5) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p true 2 3 := fun t => c287 h _x27 h0 h1 _x35 t _x39
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : ¬ p true 0 3 := fun t => c289 h t h0 h1 _x35 h4 _x39
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c1659 h h5 _x29 h2 _x38 _x25 t _x40 _x41)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c1658 h h5 _x29 h2 _x38 _x25 t _x40 _x41)
  have h12 : ¬ p true 5 6 := fun t => c14035 h _x35 _x40 _x28 h0 _x25 t _x41 h2 h5 _x27 _x29
  have h13 : ¬ p true 3 4 := fun t => c841 h h1 h10 t _x39 h4 _x35
  have h14 : ¬ p true 0 5 := fun t => c493 h _x27 t h1 h10 h11 h4
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  exact c14057 h h9 _x1 h8 h15 h3 h6 h17 _x10 _x15 h16 h7
theorem c16125 (_x27 : p true 0 6) (_x11 : ¬ p false 1 6) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p true 4 5 := fun t => c16117 h t _x11 _x17 _x10 _x28 _x29 _x15 _x14 _x25 _x1
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 0 2 := fun t => c16113 h t _x28 _x29 _x15 _x14 _x25 h2
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p false 3 6 := fun t => c16123 h t _x27 _x11 _x17 _x10 _x28 _x29 _x15 _x14 _x25 _x1
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p true 0 3 := fun t => c289 h t h2 h1 h6 h5 h8
  have h10 : ¬ p true 3 5 := fun t => c293 h h4 h2 h1 t h8 h5
  have h11 : ¬ p true 2 3 := fun t => c287 h _x27 h2 h1 h6 t h8
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c16124 h t h10 h8 _x27 h0 _x10 _x28 _x29 _x15 h6 _x25 _x1)
  have h13 : ¬ p true 2 4 := fun t => c407 h _x27 h2 h1 h6 t h12
  have h14 : ¬ p true 1 4 := fun t => c451 h _x27 h4 h6 h1 t h12
  exact c1661 h h9 _x29 h11 h10 _x25 h14 h13 h0
theorem c16126 (_x18 : p false 3 6) (_x6 : p false 0 6) (_x40 : ¬ p true 4 5) (_x11 : ¬ p false 1 6) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x2 : ¬ p false 0 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 2 4 := fun t => c254 h _x6 h7 t h0 h5 _x18
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p false 5 6 := fun t => c9256 h _x11 h9 t h7 _x2 _x15 _x17 _x10 _x6 _x14 _x1
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c1168 h _x1 t _x10 _x11 _x2 h9 _x14 _x15)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h14 : ¬ p false 2 3 := fun t => c250 h _x6 h7 h12 h0 t _x18
  have h15 : ¬ p false 0 5 := fun t => c618 h _x6 t h1 h12 h5 _x18
  have h16 : ¬ p true 4 6 := fun t => c417 h h4 h8 h3 h13 t h10
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h19 : ¬ p true 3 6 := fun t => c297 h h4 h8 h3 h13 t h17
  have h20 : ¬ p true 3 5 := fun t => c299 h h18 h8 h2 h6 h17 t
  have h21 : ¬ p true 0 3 := fun t => c361 h h18 t h17 h6 h2 h3
  have h22 : ¬ p true 1 4 := fun t => c445 h h18 h4 h10 t h2 h13
  exact c1649 h h21 _x29 h20 h19 _x25 h22 _x40 h16
theorem c16127 (_x20 : p false 4 6) (_x11 : ¬ p false 1 6) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p false 0 2 := fun t => c16113 h t _x28 _x29 _x15 _x14 _x25 h2
  have h6 : ¬ p true 4 5 := fun t => c16117 h t _x11 _x17 _x10 _x28 _x29 _x15 _x14 _x25 _x1
  have h7 : ¬ p true 0 6 := fun t => c16125 h t _x11 _x17 _x10 _x28 _x29 _x15 _x14 _x25 _x1
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : ¬ p false 3 6 := fun t => c16126 h t h8 h6 _x11 _x17 _x10 h5 _x29 _x15 _x14 _x25 _x1
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 0 3 := fun t => c289 h t h2 h3 h4 h1 h10
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h16 : ¬ p false 2 4 := fun t => c226 h h8 h12 h14 h0 t _x20
  have h17 : ¬ p false 0 5 := fun t => c11952 h _x11 h5 _x10 _x20 _x15 _x1 _x14 _x17 h16 h8 t
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h19 : ¬ p false 5 6 := fun t => c9256 h _x11 h16 t h15 h5 _x15 _x17 _x10 h8 _x14 _x1
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h22 : ¬ p true 2 3 := fun t => c303 h h20 h2 h13 h10 t h4
  exact c14172 h h20 h6 h18 h22 h11 h2 _x25 h21 h1 _x29 _x28
theorem c16128 (_x34 : ¬ p true 2 4) (_x41 : p true 4 6) (_x24 : ¬ p true 0 3) (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p false 0 5 := fun t => c134 h t h2 h3 h0 h1 _x17
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : ¬ p true 2 3 := fun t => c12115 h h5 _x40 _x32 _x36 _x35 t _x31 _x22 _x41 _x29
  have h7 : ¬ p true 1 4 := fun t => c403 h h5 _x22 t _x41 _x36 _x35
  exact c13943 h h7 _x24 h6 _x40 _x25 _x34 _x32 h5 _x36 _x29 _x28
theorem c16129 (_x11 : ¬ p false 1 6) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 0 2 := fun t => c16113 h t _x28 _x29 _x15 _x14 _x25 h2
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h10 : ¬ p true 4 5 := fun t => c16117 h t _x11 _x17 _x10 _x28 _x29 _x15 _x14 _x25 _x1
  have h11 : ¬ p true 0 6 := fun t => c16125 h t _x11 _x17 _x10 _x28 _x29 _x15 _x14 _x25 _x1
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h13 : ¬ p false 3 6 := fun t => c16126 h t h12 h10 _x11 _x17 _x10 h3 _x29 _x15 _x14 _x25 _x1
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : ¬ p true 0 3 := fun t => c289 h t h2 h1 h7 h6 h14
  have h16 : ¬ p false 4 6 := fun t => c16127 h t _x11 _x17 _x10 _x28 _x29 _x15 _x14 _x25 _x1
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c16128 h t h17 h15 h10 h9 _x17 h1 _x28 _x29 h6 h7 _x25 h2)
  have h19 : ¬ p true 0 5 := fun t => c449 h t h4 h18 h17 h9 h1
  have h20 : ¬ p true 5 6 := fun t => c417 h h4 h2 h1 t h17 h18
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h23 : ¬ p false 2 4 := fun t => c134 h h21 h8 t h0 h5 _x17
  exact c9256 h _x11 h23 h22 h8 h3 _x15 _x17 _x10 h12 _x14 _x1
theorem c16130 (_x39 : p true 3 6) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x11 : p false 1 6) (_x31 : p true 1 5) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 4 6 := fun t => c413 h _x23 _x22 _x31 _x40 t _x36
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p true 0 3 := fun t => c289 h t _x22 _x31 _x35 _x36 _x39
  have h5 : ¬ p true 3 5 := fun t => c293 h _x23 _x22 _x31 t _x39 _x36
  have h6 : ¬ p true 3 4 := fun t => c779 h _x31 _x28 _x36 _x39 t _x40
  have h7 : ¬ p true 0 6 := fun t => c16114 h t _x39 _x40 _x31 _x23 _x28 _x29 _x36 _x35 _x25 _x22
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h9 : ¬ p false 2 3 := fun t => c236 h h3 h8 t h0 _x11 h2
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p true 5 6 := fun t => c297 h _x23 _x22 _x31 t _x39 h10
  have h12 : ¬ p true 1 6 := fun t => c329 h _x26 _x23 h10 _x39 t _x31
  exact c1749 h h4 _x29 h6 h5 h7 h12 h1 h11
theorem c16131 (_x27 : p true 0 6) (_x18 : p false 3 6) (_x40 : p true 4 5) (_x11 : p false 1 6) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x2 : ¬ p false 0 2) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 4 6 := fun t => c413 h h2 h3 h1 _x40 t _x36
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p true 2 4 := fun t => c411 h _x27 h3 h1 _x40 t _x36
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p false 0 3 := fun t => c246 h _x4 t _x18 _x11 h0 h7
  have h9 : ¬ p false 4 5 := fun t => c758 h _x11 h0 h7 t _x17 _x18
  have h10 : ¬ p false 5 6 := fun t => c764 h _x8 h0 h7 h5 t _x17
  exact c13749 h h10 h9 h8 h7 _x1 _x2 _x4 _x10 _x11 _x27 _x8 _x28
theorem c16132 (_x24 : p true 0 3) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x40 : p true 4 5) (_x11 : p false 1 6) (_x31 : p true 1 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 3 4 := fun t => c33 h _x24 _x22 _x28 _x35 _x40 t
  have h2 : ¬ p true 2 3 := fun t => c67 h _x24 _x22 _x31 _x40 _x34 t
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  exact c260 h _x6 _x4 h3 h4 h0 _x11
theorem c16133 (_x40 : p true 4 5) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c16129 h t _x17 _x10 _x28 _x29 _x15 _x14 _x25 _x1)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p false 0 2 := fun t => c16113 h t _x28 _x29 _x15 _x14 _x25 h3
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : ¬ p true 4 6 := fun t => c413 h h5 h3 h2 _x40 t h7
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 0 5 := fun t => c606 h t h9 h11 h1 h6 _x17
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : ¬ p true 3 6 := fun t => c16130 h t h13 _x40 h1 h2 h5 _x28 _x29 h7 h8 _x25 h3
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : ¬ p true 1 6 := fun t => c16116 h h15 _x40 t _x17 _x10 h4 _x28 _x29 _x15 _x14 h9 _x1
  have h17 : ¬ p true 0 6 := fun t => c16131 h t h15 _x40 h1 _x17 _x10 h4 _x28 h6 h7 h9 _x1
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h17)
  have h19 : ¬ p false 4 5 := fun t => c604 h h18 h9 t _x17 h6 h1
  have h20 : ¬ p false 2 4 := fun t => c254 h h18 h9 t h0 h6 h15
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h22 : ¬ p true 0 3 := fun t => c16132 h t h21 h18 _x40 h1 h2 _x28 h8 h9 h3
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h22)
  have h24 : ¬ p false 2 3 := fun t => c236 h h9 h23 t h0 h1 h11
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  have h26 : p false 5 6 := Classical.byContradiction (fun t => c1519 h h4 h24 h20 _x15 h12 _x10 h19 t)
  have h27 : ¬ p true 3 4 := fun t => c69 h h5 h3 h2 _x40 t h25
  have h28 : ¬ p false 1 4 := fun t => c576 h h9 h23 _x17 h26 h1 t
  have h29 : p true 1 4 := Classical.byContradiction (fun t => c9 h h28 t)
  have h30 : ¬ p true 5 6 := fun t => c401 h h5 h3 h29 _x40 t h7
  exact c12905 h h29 h21 h17 h2 h30 h16 h3 _x40 h5 h27 _x28 _x29
theorem c16134 (_x13 : ¬ p false 2 4) (_x40 : ¬ p true 4 5) (_x11 : p false 1 6) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p false 0 6 := fun t => c604 h t h1 h3 _x17 h2 _x11
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h10 : ¬ p true 4 6 := fun t => c407 h h5 h8 _x31 h7 h9 t
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 0 5 := fun t => c606 h t h1 h11 _x11 h2 _x17
  have h13 : ¬ p false 2 3 := fun t => c746 h _x11 h0 t _x17 h3 h11
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c922 h _x1 t h12 h4 h13 _x13 _x14 _x15)
  have h17 : ¬ p true 1 4 := fun t => c493 h h5 h14 _x31 t h9 h6
  have h18 : ¬ p true 3 6 := fun t => c287 h h5 h8 _x31 h7 h15 t
  have h19 : ¬ p true 3 5 := fun t => c291 h h5 h8 _x31 t h15 h6
  have h20 : ¬ p false 5 6 := fun t => c560 h h1 h16 h2 _x11 t h3
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c1649 h t _x29 h19 h18 _x25 h17 _x40 h10)
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  exact c355 h h5 h21 h15 _x28 _x31 h22
theorem c16135 (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 0 2 := fun t => c16113 h t _x28 _x29 _x15 _x14 _x25 h2
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c16129 h t _x17 _x10 _x28 _x29 _x15 _x14 _x25 _x1)
  have h10 : ¬ p true 4 5 := fun t => c16133 h t _x17 _x10 _x28 _x29 _x15 _x14 _x25 _x1
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p false 0 6 := fun t => c604 h t h8 h11 _x17 h5 h9
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c16134 h t h10 h9 _x17 h1 _x28 _x29 _x15 _x14 _x25 _x1)
  have h15 : ¬ p false 3 6 := fun t => c758 h h9 h0 h14 h11 _x17 t
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : ¬ p true 0 3 := fun t => c289 h t h2 h1 h7 h6 h16
  have h18 : ¬ p true 3 5 := fun t => c293 h h4 h2 h1 t h16 h6
  have h19 : ¬ p true 2 3 := fun t => c287 h h13 h2 h1 h7 t h16
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c16124 h t h18 h16 h13 h10 _x10 _x28 _x29 _x15 h7 _x25 _x1)
  have h22 : ¬ p true 5 6 := fun t => c12152 h t h18 h4 h17 _x25 h10 h19 h7 h1 h2 h21 _x29
  have h23 : ¬ p false 5 6 := fun t => c560 h h8 h20 h5 h9 t h11
  exact c21 h h23 h22
theorem c16136 (_x27 : p true 0 6) (_x32 : p true 1 6) (_x40 : p true 4 5) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 0 3 := fun t => c301 h t _x22 _x32 _x36 _x35 _x38
  have h1 : ¬ p true 4 6 := fun t => c413 h _x23 _x22 _x31 _x40 t _x36
  have h2 : ¬ p true 1 4 := fun t => c399 h _x27 _x22 t _x40 _x35 _x36
  have h3 : ¬ p true 2 4 := fun t => c411 h _x27 _x22 _x31 _x40 t _x36
  have h4 : ¬ p true 2 3 := fun t => c327 h _x27 _x23 t _x38 _x31 _x32
  exact c13947 h h3 h0 _x23 h4 h2 _x25 h1 _x31 _x27 _x29 _x28
theorem c16137 (_x11 : ¬ p false 1 6) (_x40 : p true 4 5) (_x10 : ¬ p false 1 5) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p false 0 2 := fun t => c16113 h t _x28 _x29 _x15 _x14 _x25 h3
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p false 3 5 := fun t => c16135 h t _x10 _x28 _x29 _x15 _x14 _x25 _x1
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 3 6 := fun t => c293 h h5 h3 h2 h7 t h1
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h14 : ¬ p true 0 6 := fun t => c16136 h t h13 _x40 h7 h2 h5 _x28 _x29 h1 h11 _x25 h3
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h14)
  have h16 : ¬ p false 2 4 := fun t => c254 h h15 h12 t h0 h10 h9
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c1168 h _x1 t _x10 _x11 h4 h16 _x14 _x15)
  have h19 : ¬ p true 0 5 := fun t => c419 h t h3 h13 h1 h17 _x40
  have h20 : ¬ p true 5 6 := fun t => c429 h h5 h3 h13 t _x40 h17
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  exact c588 h h21 h12 h18 h10 h9 h22
theorem c16138 (_x27 : p true 0 6) (_x40 : p true 4 5) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 4 6 := fun t => c413 h _x23 _x22 _x31 _x40 t _x36
  have h1 : ¬ p true 1 4 := fun t => c399 h _x27 _x22 t _x40 _x35 _x36
  have h2 : ¬ p true 2 4 := fun t => c411 h _x27 _x22 _x31 _x40 t _x36
  have h3 : ¬ p true 2 3 := fun t => c291 h _x27 _x22 _x31 _x38 t _x36
  have h4 : ¬ p true 0 3 := fun t => c363 h _x27 t _x38 _x31 _x28 _x36
  exact c13947 h h2 h4 _x23 h3 h1 _x25 h0 _x31 _x27 _x29 _x28
theorem c16139 (_x21 : ¬ p false 5 6) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x2 : ¬ p false 0 2) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c1520 h _x2 _x12 _x13 _x15 t _x10 _x17 _x21)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c1517 h _x2 _x12 _x13 _x15 _x10 _x17 t _x21)
  exact c618 h _x6 h0 h1 _x9 _x8 _x18
theorem c16140 (_x40 : p true 4 5) (_x10 : ¬ p false 1 5) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p false 0 2 := fun t => c16113 h t _x28 _x29 _x15 _x14 _x25 h3
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p false 3 5 := fun t => c16135 h t _x10 _x28 _x29 _x15 _x14 _x25 _x1
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 3 6 := fun t => c293 h h5 h3 h2 h7 t h1
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h13 : ¬ p true 4 6 := fun t => c413 h h5 h3 h2 _x40 t h1
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c16137 h t _x40 _x10 _x28 _x29 _x15 _x14 _x25 _x1)
  have h16 : ¬ p true 0 6 := fun t => c16138 h t _x40 h7 h2 h5 _x28 _x29 h1 h11 _x25 h3
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h16)
  have h18 : ¬ p false 2 4 := fun t => c254 h h17 h12 t h0 h10 h9
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h20 : ¬ p true 0 3 := fun t => c16132 h t h19 h17 _x40 h15 h2 _x28 h11 h12 h3
  have h21 : ¬ p true 3 4 := fun t => c65 h h5 h3 h2 h7 t h19
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h21)
  have h24 : ¬ p false 2 3 := fun t => c236 h h12 h22 t h0 h15 h14
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  have h26 : ¬ p true 1 4 := fun t => c57 h h5 h3 t _x40 h7 h25
  have h27 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h26)
  have h28 : p false 5 6 := Classical.byContradiction (fun t => c16139 h t h27 h24 h18 h17 h9 h6 _x10 h4 h10 _x15)
  have h29 : ¬ p false 4 5 := fun t => c560 h h12 h22 h10 h15 h28 t
  have h30 : ¬ p false 0 5 := fun t => c596 h t h12 h23 h10 h15 h28
  exact c1521 h h4 h24 h18 _x15 h30 _x10 h6 h29
theorem c16141 (_x41 : ¬ p true 4 6) (_x33 : ¬ p true 2 3) (_x27 : p true 0 6) (_x24 : ¬ p true 0 3) (_x40 : ¬ p true 4 5) (_x39 : ¬ p true 3 6) (_x10 : ¬ p false 1 5) (_x2 : ¬ p false 0 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c1653 h _x24 _x29 _x33 _x39 _x25 t _x40 _x41)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c1654 h _x24 _x29 _x33 _x39 _x25 t _x40 _x41)
  have h6 : ¬ p true 0 5 := fun t => c493 h _x27 t h2 h5 h4 h3
  exact c15145 h _x10 h6 _x33 _x24 _x15 _x2 _x40 _x39 _x1 h1 h4 h0 _x27 h5 _x29
theorem c16142 (_x27 : p true 0 6) (_x24 : ¬ p true 0 3) (_x40 : ¬ p true 4 5) (_x38 : p true 3 5) (_x10 : ¬ p false 1 5) (_x2 : ¬ p false 0 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 3 6 := fun t => c293 h h2 h3 h1 _x38 t h0
  have h5 : ¬ p true 2 3 := fun t => c291 h _x27 h3 h1 _x38 t h0
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c16141 h t h5 _x27 _x24 _x40 h4 _x10 _x2 _x29 _x15 _x25 _x1)
  have h7 : ¬ p true 2 4 := fun t => c407 h _x27 h3 h1 _x35 t h6
  have h8 : ¬ p true 1 4 := fun t => c451 h _x27 h2 _x35 h1 t h6
  exact c1656 h _x24 _x29 h5 h4 _x25 h8 h7 _x40
theorem c16143 (_x11 : ¬ p false 1 6) (_x40 : ¬ p true 4 5) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x2 : ¬ p false 0 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p true 3 6 := fun t => c293 h h4 h5 h3 h6 t h2
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h13 : ¬ p true 0 3 := fun t => c301 h t h5 h12 h2 h10 h6
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p true 0 6 := fun t => c16142 h t h13 _x40 h6 _x10 _x2 _x29 _x15 h10 _x25 _x1
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h15)
  have h17 : ¬ p false 2 4 := fun t => c254 h h16 h11 t h0 h9 h8
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c1168 h _x1 t _x10 _x11 _x2 h17 _x14 _x15)
  have h19 : ¬ p false 2 3 := fun t => c250 h h16 h11 h18 h0 t h8
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c16139 h t h18 h19 h17 h16 h8 _x17 _x10 _x2 h9 _x15)
  exact c550 h h16 h14 h9 h18 h1 h20
theorem c16144 (_x27 : p true 0 6) (_x40 : ¬ p true 4 5) (_x38 : p true 3 5) (_x10 : ¬ p false 1 5) (_x2 : ¬ p false 0 2) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p true 0 3 := fun t => c363 h _x27 t _x38 h0 _x28 h1
  exact c16142 h _x27 h2 _x40 _x38 _x10 _x2 _x29 _x15 _x35 _x25 _x1
theorem c16145 (_x10 : ¬ p false 1 5) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 0 2 := fun t => c16113 h t _x28 _x29 _x15 _x14 _x25 h1
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h9 : ¬ p false 3 5 := fun t => c16135 h t _x10 _x28 _x29 _x15 _x14 _x25 _x1
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p true 3 6 := fun t => c293 h h3 h1 h8 h10 t h5
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p true 4 5 := fun t => c16140 h t _x10 _x28 _x29 _x15 _x14 _x25 _x1
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c16143 h t h13 h9 _x10 h2 _x29 _x15 _x14 _x25 _x1)
  have h16 : ¬ p true 0 6 := fun t => c16144 h t h13 h10 _x10 h2 _x28 _x29 _x15 h6 _x25 _x1
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h16)
  have h18 : ¬ p false 2 4 := fun t => c254 h h17 h7 t h0 h4 h12
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h20 : ¬ p true 3 4 := fun t => c65 h h3 h1 h8 h10 t h19
  have h21 : ¬ p true 0 3 := fun t => c13354 h h8 h10 t h6 h19 _x28 h5 h1 _x25
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h20)
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h21)
  have h24 : ¬ p false 2 3 := fun t => c260 h h17 h7 h22 t h0 h15
  have h25 : ¬ p false 0 5 := fun t => c620 h h17 t h14 h22 h4 h15
  have h26 : ¬ p false 5 6 := fun t => c560 h h7 h23 h4 h15 t h14
  exact c1520 h h2 h24 h18 _x15 h25 _x10 h9 h26
theorem c16146 (_x31 : p true 1 5) (_x32 : p true 1 6) (_x41 : ¬ p true 4 6) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x40 : p true 4 5) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 2 4 := fun t => c411 h _x27 _x22 _x31 _x40 t _x36
  have h3 : ¬ p true 0 5 := fun t => c13929 h _x40 _x41 _x32 t _x31 _x36 _x27 _x29 _x28
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  exact c134 h h5 _x4 h4 h0 h1 _x17
theorem c16147 (_x13 : p false 2 4) (_x11 : ¬ p false 1 6) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x10 : p false 1 5) (_x2 : ¬ p false 0 2) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 5 := fun t => c134 h t _x4 _x13 h0 _x8 _x17
  have h2 : ¬ p false 0 3 := fun t => c126 h _x4 t _x17 _x10 h0 _x13
  have h3 : ¬ p false 5 6 := fun t => c764 h _x8 h0 _x13 _x20 t _x17
  have h4 : ¬ p false 3 6 := fun t => c762 h _x10 h0 _x13 _x20 t _x17
  exact c1130 h _x1 _x2 h2 h1 _x11 _x15 h4 h3
theorem c16148 (_x24 : p true 0 3) (_x26 : ¬ p true 0 5) (_x42 : ¬ p true 5 6) (_x31 : ¬ p true 1 5) (_x32 : p true 1 6) (_x30 : ¬ p true 1 4) (_x27 : p true 0 6) (_x40 : p true 4 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 4 6 := fun t => c387 h _x27 _x22 _x28 _x35 _x40 t
  have h1 : ¬ p true 3 4 := fun t => c33 h _x24 _x22 _x28 _x35 _x40 t
  have h2 : ¬ p true 3 5 := fun t => c365 h _x27 _x24 t _x35 _x28 _x32
  exact c1799 h _x25 _x30 h1 h0 _x26 _x31 h2 _x42
theorem c16149 (_x11 : ¬ p false 1 6) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x40 : p true 4 5) (_x10 : p false 1 5) (_x2 : ¬ p false 0 2) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p true 4 6 := fun t => c387 h _x27 h0 _x28 _x35 _x40 t
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p true 1 4 := fun t => c399 h _x27 h0 t _x40 _x35 h3
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h8 : ¬ p true 1 5 := fun t => c16146 h t h7 h1 _x27 _x17 _x40 _x28 _x29 h3 h6 h0
  have h9 : ¬ p false 2 4 := fun t => c16147 h t _x11 h2 _x17 _x10 _x2 h5 _x15 h6 _x1
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p true 5 6 := fun t => c383 h _x27 h0 _x28 h10 _x40 t
  have h12 : ¬ p true 0 5 := fun t => c419 h t h0 h7 h3 h10 _x40
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h14 : ¬ p true 0 3 := fun t => c16148 h t h12 h11 h8 h7 h4 _x27 _x40 _x28 _x35 _x25 h0
  have h15 : ¬ p false 0 3 := fun t => c556 h h6 t h5 _x10 h13 h2
  exact c3 h h15 h14
theorem c16151 (_x13 : p false 2 4) (_x26 : p true 0 5) (_x11 : p false 1 6) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x10 : p false 1 5) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 3 := fun t => c854 h _x11 _x10 _x17 t _x13 _x20
  have h2 : ¬ p false 5 6 := fun t => c764 h _x8 h0 _x13 _x20 t _x17
  have h3 : ¬ p false 3 6 := fun t => c762 h _x10 h0 _x13 _x20 t _x17
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  exact c265 h _x26 _x22 _x28 h4 h6 h5
theorem c16152 (_x27 : p true 0 6) (_x17 : p false 3 5) (_x40 : p true 4 5) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c16145 h t _x28 _x29 _x15 _x14 _x25 _x1)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 0 2 := fun t => c16113 h t _x28 _x29 _x15 _x14 _x25 h2
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : ¬ p true 4 6 := fun t => c387 h _x27 h2 _x28 h6 _x40 t
  have h9 : ¬ p true 1 4 := fun t => c399 h _x27 h2 t _x40 h6 h5
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c16149 h t _x27 _x17 _x40 h1 h3 _x28 _x29 _x15 h6 _x25 _x1)
  have h13 : ¬ p false 0 5 := fun t => c606 h t h7 h10 h12 h4 _x17
  have h14 : ¬ p false 0 3 := fun t => c572 h h7 t _x17 h1 h12 h10
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h17 : ¬ p true 3 4 := fun t => c14485 h _x40 h1 h15 _x14 h10 _x27 h7 h16 h9 t _x29 _x28
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h19 : ¬ p false 0 6 := fun t => c598 h t h7 h18 _x17 h1 h12
  have h20 : ¬ p false 2 4 := fun t => c16151 h t h15 h12 h10 _x17 h1 _x28 h4 h2
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c922 h _x1 h14 h13 h19 t h20 _x14 _x15)
  have h23 : ¬ p true 5 6 := fun t => c383 h _x27 h2 _x28 h21 _x40 t
  have h24 : ¬ p false 5 6 := fun t => c748 h h11 h0 h22 _x17 t h10
  exact c21 h h24 h23
theorem c16153 (_x11 : ¬ p false 1 6) (_x6 : p false 0 6) (_x17 : p false 3 5) (_x40 : p true 4 5) (_x10 : p false 1 5) (_x2 : ¬ p false 0 2) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : ¬ p true 4 6 := fun t => c425 h h0 h2 h3 t _x40 _x35
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 2 4 := fun t => c16147 h t _x11 h5 _x17 _x10 _x2 _x8 _x15 _x4 _x1
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : ¬ p true 0 5 := fun t => c419 h t h2 h3 h1 h7 _x40
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c608 h h9 _x4 h5 t _x8 _x10
  have h11 : ¬ p false 3 4 := fun t => c610 h _x6 h9 _x10 _x8 t h5
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  exact c771 h h3 _x28 _x35 _x40 h13 h12
theorem c16154 (_x17 : p false 3 5) (_x40 : p true 4 5) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c16145 h t _x28 _x29 _x15 _x14 _x25 _x1)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 0 2 := fun t => c16113 h t _x28 _x29 _x15 _x14 _x25 h2
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : ¬ p true 0 6 := fun t => c16152 h t _x17 _x40 _x28 _x29 _x15 _x14 _x25 _x1
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c16153 h t h10 _x17 _x40 h1 h3 _x28 h5 _x15 h7 h8 _x1)
  have h12 : ¬ p false 3 4 := fun t => c598 h h10 h8 t _x17 h1 h11
  have h13 : ¬ p false 4 5 := fun t => c604 h h10 h8 t _x17 h5 h11
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h15 : ¬ p true 0 3 := fun t => c33 h t h2 _x28 h7 _x40 h14
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : ¬ p false 4 6 := fun t => c572 h h8 h16 _x17 h1 h11 t
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h19 : ¬ p true 0 5 := fun t => c391 h t h2 _x28 h6 h18 _x40
  have h20 : ¬ p true 1 5 := fun t => c413 h h4 h2 t _x40 h18 h6
  have h21 : ¬ p true 1 6 := fun t => c425 h h4 h2 t h18 _x40 h7
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c887 h h15 _x25 h19 h9 _x29 t h20 h21)
  have h24 : ¬ p false 2 3 := fun t => c380 h h10 h22 _x17 t h0 h11
  have h25 : ¬ p true 3 6 := fun t => c173 h h4 h2 h23 h14 t h6
  have h26 : p false 1 4 := Classical.byContradiction (fun t => c1467 h h3 h24 _x14 _x15 t h12 h13 h17)
  have h27 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h25)
  exact c590 h h10 h8 h26 h1 _x17 h27
theorem c16155 (_x32 : p true 1 6) (_x26 : p true 0 5) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 2 4 := fun t => c419 h _x26 _x22 _x32 _x36 t _x40
  have h1 : ¬ p true 0 3 := fun t => c301 h t _x22 _x32 _x36 _x35 _x38
  have h2 : ¬ p true 2 3 := fun t => c299 h _x26 _x22 _x32 _x36 t _x38
  exact c12827 h h2 _x26 _x30 _x36 h1 _x41 h0 _x22 _x25 _x28 _x29
theorem c16156 (_x13 : p false 2 4) (_x11 : p false 1 6) (_x18 : p false 3 6) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x10 : p false 1 5) (_x28 : p true 1 2) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 3 := fun t => c246 h _x4 t _x18 _x11 h0 _x13
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : ¬ p true 3 4 := fun t => c33 h h2 _x22 _x28 _x35 _x40 t
  have h4 : ¬ p true 5 6 := fun t => c273 h h2 _x22 _x28 _x36 t _x38
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  exact c756 h _x10 h0 _x13 h5 _x18 h6
theorem c16157 (_x27 : p true 0 6) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x10 : p false 1 5) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p true 4 6 := fun t => c387 h _x27 _x22 _x28 _x35 _x40 t
  have h3 : ¬ p true 1 4 := fun t => c399 h _x27 _x22 t _x40 _x35 _x36
  have h4 : ¬ p true 3 6 := fun t => c267 h _x27 _x22 _x28 _x35 _x38 t
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h7 : ¬ p false 0 5 := fun t => c608 h t h1 h5 h6 h0 _x10
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 1 6 := fun t => c16155 h t h8 h3 h2 _x38 _x40 _x28 _x29 _x36 _x35 _x25 _x22
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 2 4 := fun t => c16156 h t h10 h6 _x38 _x40 _x10 _x28 _x36 _x35 h1 _x22
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c383 h _x27 _x22 _x28 h12 _x40 t
  have h14 : ¬ p true 0 3 := fun t => c695 h _x27 t _x38 _x40 h12 _x36
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  exact c556 h h1 h16 h0 _x10 h15 h5
theorem c16158 (_x32 : p true 1 6) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x10 : p false 1 5) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p true 4 6 := fun t => c425 h _x23 _x22 _x32 t _x40 _x35
  have h3 : ¬ p true 3 6 := fun t => c305 h _x23 _x22 _x32 t _x38 _x35
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h6 : ¬ p false 0 5 := fun t => c608 h t h1 h4 h5 h0 _x10
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p true 1 4 := fun t => c459 h h7 _x23 _x36 _x32 t _x40
  exact c16155 h _x32 h7 h8 h2 _x38 _x40 _x28 _x29 _x36 _x35 _x25 _x22
theorem c16159 (_x13 : p false 2 4) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x38 : p true 3 5) (_x10 : p false 1 5) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 5 := fun t => c490 h _x6 t _x10 h0 _x13 _x20
  have h2 : ¬ p false 3 6 := fun t => c254 h _x6 _x4 _x13 h0 _x8 t
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  exact c271 h h3 _x22 _x28 _x36 h4 _x38
theorem c16160 (_x20 : p false 4 6) (_x11 : p false 1 6) (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) (_x40 : p true 4 5) (_x10 : p false 1 5) (_x2 : ¬ p false 0 2) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p false 2 4 := fun t => c16159 h t _x20 _x6 h1 _x10 _x28 _x8 h2 _x4 _x22
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : ¬ p true 0 3 := fun t => c29 h t _x22 _x28 h4 _x40 h1
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : ¬ p false 2 3 := fun t => c236 h _x4 h6 t h0 _x11 _x20
  have h8 : ¬ p false 5 6 := fun t => c556 h _x4 h6 _x8 _x10 t _x20
  have h9 : ¬ p false 4 5 := fun t => c554 h _x6 h6 _x8 _x10 t _x20
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c1518 h _x2 h7 h3 _x15 t _x17 h9 h8)
  have h13 : ¬ p false 3 6 := fun t => c608 h h12 _x4 _x20 t _x8 _x10
  have h14 : ¬ p false 3 4 := fun t => c610 h _x6 h12 _x10 _x8 t _x20
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  exact c2973 h h4 h11 h10 _x35 h2 _x40 h15 h1 h16
theorem c16161 (_x40 : p true 4 5) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c16145 h t _x28 _x29 _x15 _x14 _x25 _x1)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 0 2 := fun t => c16113 h t _x28 _x29 _x15 _x14 _x25 h2
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : ¬ p false 3 5 := fun t => c16154 h t _x40 _x28 _x29 _x15 _x14 _x25 _x1
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p true 0 6 := fun t => c16157 h t h10 _x40 h1 _x28 _x29 h6 h7 _x25 h2
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h13 : ¬ p true 1 6 := fun t => c16158 h t h10 _x40 h1 h4 _x28 _x29 h6 h7 _x25 h2
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c16160 h t h14 h12 h9 _x40 h1 h3 _x28 h5 _x15 h7 h8 h2
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h17 : ¬ p true 0 5 := fun t => c391 h t h2 _x28 h6 h16 _x40
  have h18 : ¬ p true 1 5 := fun t => c413 h h4 h2 t _x40 h16 h6
  have h19 : ¬ p true 0 3 := fun t => c665 h t h4 h6 h16 _x40 h10
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c887 h h19 _x25 h17 h11 _x29 t h18 h13)
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h22 : ¬ p true 5 6 := fun t => c401 h h4 h2 h20 _x40 t h6
  have h23 : ¬ p true 2 3 := fun t => c57 h h4 h2 h20 _x40 h10 t
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h22)
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h23)
  exact c354 h h12 h21 h25 h0 h1 h24
theorem c16162 (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x27 : p true 0 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : ¬ p true 4 5 := fun t => c16161 h t _x28 _x29 _x15 _x14 _x25 _x1
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c16145 h t _x28 _x29 _x15 _x14 _x25 _x1)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p false 0 5 := fun t => c608 h t h8 h2 _x18 h6 h5
  have h11 : ¬ p false 0 6 := fun t => c602 h t h8 h4 h5 h6 _x18
  have h12 : ¬ p false 2 3 := fun t => c750 h h5 h0 t _x18 h2 h4
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c922 h _x1 t h10 h11 h12 _x13 _x14 _x15)
  have h16 : ¬ p true 1 4 := fun t => c497 h _x27 h13 h7 h1 t _x32
  have h17 : ¬ p true 3 5 := fun t => c381 h _x27 h13 t h14 _x28 _x32
  have h18 : ¬ p true 3 6 := fun t => c303 h h13 h9 _x32 t h14 h7
  have h19 : ¬ p false 5 6 := fun t => c556 h h8 h15 h6 h5 t h2
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c1649 h t _x29 h17 h18 _x25 h16 h3 _x41)
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  exact c357 h h13 h20 h14 _x28 _x32 h21
theorem c16163 (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 3 5 := fun t => c305 h _x23 _x22 _x32 _x39 t _x35
  have h1 : ¬ p true 1 4 := fun t => c213 h _x24 _x23 _x34 t _x32 _x39
  have h2 : ¬ p true 0 5 := fun t => c367 h t _x24 _x39 _x32 _x28 _x35
  have h3 : ¬ p true 1 5 := fun t => c289 h _x24 _x22 t _x35 _x36 _x39
  have h4 : ¬ p true 5 6 := fun t => c269 h _x24 _x22 _x28 _x35 t _x39
  exact c1799 h _x25 h1 _x37 _x41 h2 h3 h0 h4
theorem c16164 (_x41 : ¬ p true 4 6) (_x11 : ¬ p false 1 6) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : ¬ p true 4 5 := fun t => c16161 h t _x28 _x29 _x15 _x14 _x25 _x1
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c16145 h t _x28 _x29 _x15 _x14 _x25 _x1)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 0 2 := fun t => c16113 h t _x28 _x29 _x15 _x14 _x25 h5
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h13 : ¬ p false 2 4 := fun t => c16147 h t _x11 h12 _x17 h4 h6 h8 _x15 h11 _x1
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p false 3 6 := fun t => c16162 h t h13 _x41 h1 _x27 _x28 _x29 _x15 _x14 _x25 _x1
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : ¬ p true 3 4 := fun t => c147 h _x27 h5 _x28 h14 t h16
  have h18 : ¬ p true 0 3 := fun t => c16163 h t h17 h16 h14 _x41 h1 h7 _x28 h9 h10 _x25 h5
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h20 : ¬ p false 5 6 := fun t => c556 h h11 h19 h8 h4 t h12
  have h21 : ¬ p false 0 6 := fun t => c554 h t h19 h8 h4 h3 h12
  have h22 : ¬ p false 2 3 := fun t => c116 h h11 h19 t h0 h4 h3
  exact c1570 h h6 h22 h13 _x14 h21 _x11 h15 h20
theorem c16165 (_x13 : p false 2 4) (_x11 : ¬ p false 1 6) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x2 : ¬ p false 0 2) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 5 := fun t => c134 h t _x4 _x13 h0 _x8 _x17
  have h2 : ¬ p false 0 3 := fun t => c126 h _x4 t _x17 _x10 h0 _x13
  have h3 : ¬ p false 4 6 := fun t => c16147 h _x13 _x11 t _x17 _x10 _x2 _x8 _x15 _x4 _x1
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c1129 h _x1 _x2 h2 h1 _x11 _x15 h3 t)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c1131 h _x1 _x2 h2 h1 _x11 _x15 t h3)
  exact c760 h _x8 h0 _x13 _x19 h4 h5
theorem c16166 (_x24 : p true 0 3) (_x5 : p false 0 5) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x32 : p true 1 6) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x28 : p true 1 2) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 3 4 := fun t => c245 h _x27 _x24 t _x34 _x28 _x32
  have h2 : ¬ p true 2 3 := fun t => c187 h _x24 _x22 _x32 _x41 _x34 t
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  exact c140 h _x5 _x4 h3 h4 h0 _x10
theorem c16167 (_x18 : p false 3 6) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x5 : p false 0 5) (_x13 : ¬ p false 2 4) (_x11 : ¬ p false 1 6) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x2 : ¬ p false 0 2) (_x8 : p false 1 3) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p false 4 6 := fun t => c608 h _x5 _x4 t _x18 _x8 _x10
  have h1 : ¬ p false 0 6 := fun t => c602 h t _x4 _x19 _x10 _x8 _x18
  have h2 : ¬ p false 5 6 := fun t => c588 h _x5 _x4 _x9 _x8 _x18 t
  exact c1569 h _x2 _x12 _x13 _x14 h1 _x11 h0 h2
theorem c16168 (_x20 : p false 4 6) (_x18 : ¬ p false 3 6) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x13 : ¬ p false 2 4) (_x11 : ¬ p false 1 6) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x8 : p false 1 3) (_x14 : ¬ p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c614 h t _x5 _x17 _x8 _x9 _x20
  have h1 : ¬ p false 5 6 := fun t => c552 h _x5 _x3 _x8 _x9 _x20 t
  exact c1570 h _x2 _x12 _x13 _x14 h0 _x11 _x18 h1
theorem c16169 (_x11 : ¬ p false 1 6) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 4 5 := fun t => c16161 h t _x28 _x29 _x15 _x14 _x25 _x1
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c16145 h t _x28 _x29 _x15 _x14 _x25 _x1)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 0 2 := fun t => c16113 h t _x28 _x29 _x15 _x14 _x25 h4
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c16164 h t _x11 _x27 _x17 _x28 _x29 _x15 _x14 _x25 _x1)
  have h11 : ¬ p false 2 4 := fun t => c16165 h t _x11 _x17 h2 h3 h5 h6 _x15 h8 _x1
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p true 0 5 := fun t => c423 h t h4 h9 h10 h12 h7
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p true 0 3 := fun t => c16166 h t h14 h12 h10 h9 _x27 h3 _x28 h8 h4
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : ¬ p false 2 3 := fun t => c116 h h8 h16 t h0 h3 h2
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h19 : ¬ p true 3 4 := fun t => c143 h _x27 h4 _x28 h18 t h10
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h19)
  have h21 : ¬ p true 1 4 := fun t => c14456 h h4 h7 h10 h13 h8 h14 t h15 h3 _x27 h19 _x29 _x28
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h23 : ¬ p false 3 6 := fun t => c16167 h t h22 h17 h14 h11 _x11 h2 h3 h5 h6 _x14 h8
  have h24 : ¬ p false 4 6 := fun t => c16168 h t h23 h22 h17 h16 h14 h11 _x11 _x17 h5 h6 _x14
  have h25 : p false 0 6 := Classical.byContradiction (fun t => c1571 h h5 h17 h11 _x14 t _x11 h23 h24)
  have h26 : p false 5 6 := Classical.byContradiction (fun t => c1567 h h5 h17 h11 _x14 _x11 h23 h24 t)
  exact c594 h h25 h8 h20 h6 h3 h26
theorem c16170 (_x20 : p false 4 6) (_x11 : p false 1 6) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 6 := fun t => c604 h t _x4 _x19 _x17 _x8 _x11
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 0 5 := fun t => c606 h t _x4 _x20 _x11 _x8 _x17
  have h4 : ¬ p false 0 3 := fun t => c572 h _x4 t _x17 _x10 _x11 _x20
  have h5 : ¬ p false 2 3 := fun t => c746 h _x11 h0 t _x17 _x19 _x20
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c922 h _x1 h4 h3 h1 h5 t _x14 _x15)
  exact c16151 h h7 h6 _x11 _x20 _x17 _x10 _x28 _x8 h2
theorem c16171 (_x13 : p false 2 4) (_x20 : ¬ p false 4 6) (_x11 : p false 1 6) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x2 : ¬ p false 0 2) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p false 0 5 := fun t => c134 h t _x4 _x13 h0 _x8 _x17
  have h5 : ¬ p false 0 3 := fun t => c126 h _x4 t _x17 _x10 h0 _x13
  have h6 : ¬ p false 3 6 := fun t => c758 h _x11 h0 _x13 _x19 _x17 t
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c1127 h _x1 _x2 h5 h4 _x15 h6 _x20 t)
  have h9 : ¬ p true 3 4 := fun t => c153 h h7 h3 _x28 h2 h1 t
  have h10 : ¬ p false 3 4 := fun t => c754 h _x11 h0 _x13 t _x17 h8
  exact c16 h h10 h9
theorem c16172 (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x41 : p true 4 6) (_x6 : ¬ p false 0 6) (_x11 : p false 1 6) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x28 : p true 1 2) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p false 0 3 := fun t => c580 h _x4 t _x18 _x11 _x10 _x19
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p true 3 4 := fun t => c153 h h5 h3 _x28 h2 _x41 t
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : ¬ p false 0 5 := fun t => c600 h t _x4 h7 _x18 _x11 _x10
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c922 h _x1 h4 h8 _x6 t _x13 _x14 _x15)
  have h11 : ¬ p true 5 6 := fun t => c385 h h9 h3 _x28 h1 _x41 t
  have h12 : ¬ p false 5 6 := fun t => c742 h _x11 h0 h10 h7 _x19 t
  exact c21 h h12 h11
theorem c16173 (_x11 : p false 1 6) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x2 : ¬ p false 0 2) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 0 6 := fun t => c604 h t _x4 _x19 _x17 _x8 _x11
  have h3 : ¬ p false 4 6 := fun t => c16170 h t _x11 _x17 _x19 _x10 _x28 _x8 _x15 _x14 _x4 _x1
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : ¬ p false 2 4 := fun t => c16171 h t h3 _x11 _x17 _x19 _x10 _x2 _x28 _x8 _x15 _x4 _x1
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : ¬ p false 3 6 := fun t => c16172 h t h5 h4 h2 _x11 _x19 _x10 _x28 _x15 _x14 _x4 _x1
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p true 0 3 := fun t => c149 h t h1 _x28 h6 h4 h8
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p false 2 3 := fun t => c116 h _x4 h10 t h0 _x10 _x19
  have h12 : ¬ p false 5 6 := fun t => c560 h _x4 h10 _x8 _x11 t _x19
  exact c1568 h _x2 h11 h5 _x14 h2 h7 h3 h12
theorem c16174 (_x17 : p false 3 5) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 4 5 := fun t => c16161 h t _x28 _x29 _x15 _x14 _x25 _x1
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c16145 h t _x28 _x29 _x15 _x14 _x25 _x1)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 0 2 := fun t => c16113 h t _x28 _x29 _x15 _x14 _x25 h4
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : ¬ p false 1 6 := fun t => c16173 h t _x17 h2 h3 h5 _x28 h7 _x15 _x14 h9 _x1
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : ¬ p false 2 4 := fun t => c16165 h t h10 _x17 h2 h3 h5 h7 _x15 h9 _x1
  have h13 : ¬ p true 0 6 := fun t => c16169 h h10 t _x17 _x28 _x29 _x15 _x14 _x25 _x1
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h13)
  have h16 : ¬ p false 3 6 := fun t => c602 h h15 h9 h2 h3 h7 t
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h18 : ¬ p true 3 4 := fun t => c185 h h6 h4 h11 h17 t h14
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  have h20 : ¬ p false 5 6 := fun t => c594 h h15 h9 h19 h7 h3 t
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h22 : ¬ p true 0 3 := fun t => c269 h t h4 _x28 h8 h21 h17
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h22)
  have h24 : ¬ p false 2 3 := fun t => c116 h h9 h23 t h0 h3 h2
  have h25 : ¬ p false 4 6 := fun t => c554 h h15 h23 h7 h3 h2 t
  exact c1567 h h5 h24 h12 _x14 h10 h16 h25 h20
theorem c16175 (_x32 : p true 1 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c16174 h t _x28 _x29 _x15 _x14 _x25 _x1
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : ¬ p true 4 5 := fun t => c16161 h t _x28 _x29 _x15 _x14 _x25 _x1
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c16145 h t _x28 _x29 _x15 _x14 _x25 _x1)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p false 0 2 := fun t => c16113 h t _x28 _x29 _x15 _x14 _x25 h6
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h13 : ¬ p true 3 6 := fun t => c305 h h8 h6 _x32 t h2 h11
  have h14 : ¬ p true 0 3 := fun t => c301 h t h6 _x32 h10 h11 h2
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h17 : ¬ p false 0 6 := fun t => c602 h t h12 h4 h5 h9 h15
  have h18 : ¬ p false 2 3 := fun t => c116 h h12 h16 t h0 h5 h4
  have h19 : p true 0 6 := Classical.byContradiction (fun t => c6 h h17 t)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h21 : ¬ p true 0 5 := fun t => c381 h h19 t h2 h20 _x28 _x32
  have h22 : ¬ p true 1 5 := fun t => c327 h h19 h8 h20 h2 t _x32
  have h23 : ¬ p true 5 6 := fun t => c309 h h8 h6 _x32 t h2 h20
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  have h25 : p true 3 4 := Classical.byContradiction (fun t => c1699 h h14 _x29 t h13 h21 h22 h3 h23)
  have h26 : ¬ p false 2 4 := fun t => c106 h h24 h16 h9 h0 t h4
  have h27 : ¬ p true 4 6 := fun t => c143 h h19 h6 _x28 h20 h25 t
  exact c16162 h h15 h26 h27 _x32 h19 _x28 _x29 _x15 _x14 _x25 _x1
theorem c16176 (_x18 : p false 3 6) (_x11 : p false 1 6) (_x38 : p true 3 5) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 0 6 := fun t => c602 h t _x4 _x19 _x10 _x8 _x18
  have h4 : ¬ p false 0 3 := fun t => c580 h _x4 t _x18 _x11 _x10 _x19
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p true 5 6 := fun t => c273 h h5 h2 _x28 h1 t _x38
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p false 2 4 := fun t => c760 h _x8 h0 t _x19 h7 _x18
  have h9 : ¬ p true 4 6 := fun t => c16172 h _x18 h8 t h3 _x11 _x19 _x10 _x28 _x15 _x14 _x4 _x1
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 0 5 := fun t => c608 h t _x4 h10 _x18 _x8 _x10
  have h12 : ¬ p false 2 3 := fun t => c750 h _x10 h0 t _x18 h10 _x19
  exact c922 h _x1 h4 h11 h3 h12 h8 _x14 _x15
theorem c16177 (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 0 2 := fun t => c16113 h t _x28 _x29 _x15 _x14 _x25 h5
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c16145 h t _x28 _x29 _x15 _x14 _x25 _x1)
  have h9 : ¬ p true 4 5 := fun t => c16161 h t _x28 _x29 _x15 _x14 _x25 _x1
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c16174 h t _x28 _x29 _x15 _x14 _x25 _x1
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : ¬ p true 1 6 := fun t => c16175 h t _x28 _x29 _x15 _x14 _x25 _x1
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p false 3 6 := fun t => c16176 h t h14 h12 h10 h8 _x28 h1 _x15 _x14 h4 _x1
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : ¬ p true 0 6 := fun t => c267 h t h5 _x28 h3 h12 h16
  have h18 : ¬ p true 0 5 := fun t => c271 h t h5 _x28 h2 h16 h12
  have h19 : ¬ p true 1 5 := fun t => c293 h h7 h5 t h12 h16 h2
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h17)
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h22 : ¬ p false 3 4 := fun t => c620 h h20 h21 h10 t h1 h14
  have h23 : ¬ p false 2 4 := fun t => c500 h h20 h21 h10 t h0 h14
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c16 h h22 t)
  have h25 : ¬ p false 5 6 := fun t => c5967 h h15 _x14 h4 h23 _x15 h6 h10 t h14 h22 h11
  have h26 : p false 0 3 := Classical.byContradiction (fun t => c1418 h h6 h23 _x14 _x15 t h22 h11 h15)
  have h27 : ¬ p true 1 4 := fun t => c15341 h h3 h5 h12 h10 h26 h2 t h24 h1 _x28
  have h28 : p true 5 6 := Classical.byContradiction (fun t => c21 h h25 t)
  have h29 : p true 0 3 := Classical.byContradiction (fun t => c887 h t _x25 h18 h17 _x29 h27 h19 h13)
  exact c273 h h29 h5 _x28 h2 h28 h12
theorem c16178 (_x24 : p true 0 3) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 3 6 := fun t => c289 h _x24 _x22 _x31 _x35 _x36 t
  have h1 : ¬ p true 3 5 := fun t => c301 h _x24 _x22 _x32 _x36 _x35 t
  have h2 : ¬ p true 2 3 := fun t => c361 h _x26 _x24 t _x36 _x32 _x31
  exact c1640 h _x29 h2 h1 h0 _x25 _x30 _x34 _x41
theorem c16179 (_x23 : p true 0 2) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) (_x41 : ¬ p true 4 6) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 1 4 := fun t => c399 h _x27 _x22 t _x40 _x35 _x36
  have h1 : ¬ p true 2 4 := fun t => c411 h _x27 _x22 _x31 _x40 t _x36
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c13518 h t _x24 h0 _x42 _x25 _x41 h1 _x23 _x22 _x32 _x29)
  have h3 : ¬ p true 2 3 := fun t => c14079 h _x22 h0 h1 _x41 _x23 _x25 _x42 t _x24 _x31 _x36 _x27 _x29
  have h4 : ¬ p true 3 5 := fun t => c305 h _x23 _x22 _x32 h2 t _x35
  exact c1660 h _x24 _x29 h3 h4 _x25 h0 h1 _x41
theorem c16180 (_x41 : ¬ p true 4 6) (_x40 : p true 4 5) (_x13 : p false 2 4) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p true 1 4 := fun t => c399 h _x27 _x22 t _x40 h1 h2
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : ¬ p true 2 4 := fun t => c411 h _x27 _x22 h5 _x40 t h2
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : ¬ p false 0 5 := fun t => c134 h t h7 _x13 h0 h8 _x17
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h13 : ¬ p false 5 6 := fun t => c764 h h8 h0 _x13 h12 t _x17
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : ¬ p true 0 3 := fun t => c16178 h t _x41 h3 h6 h10 h11 h5 _x29 h2 h1 _x25 _x22
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : ¬ p true 0 2 := fun t => c16179 h t h15 h14 _x41 _x40 _x27 h11 h5 _x29 h2 h1 _x25 _x22
  have h18 : ¬ p false 0 6 := fun t => c226 h t h16 h8 h0 _x13 h12
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h20 : ¬ p false 4 5 := fun t => c72 h h7 h19 h0 h8 _x17 t
  have h21 : ¬ p false 3 6 := fun t => c196 h h16 h19 h0 h4 h12 t
  exact c1881 h h9 _x10 _x14 h20 h18 _x11 _x15 h21
theorem c16181 (_x24 : p true 0 3) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x5 : ¬ p false 0 5) (_x27 : p true 0 6) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p true 1 4 := fun t => c399 h _x27 _x22 t _x40 h1 h2
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : ¬ p true 3 4 := fun t => c687 h _x27 _x24 t _x40 h1 h2
  have h7 : ¬ p true 3 6 := fun t => c289 h _x24 _x22 h5 h1 h2 t
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c4676 h _x15 h4 t _x11 h0 _x10 _x14 _x19 h8 _x5 _x2)
  exact c192 h _x4 _x2 h0 _x8 h9 h10
theorem c16182 (_x18 : p false 3 6) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c192 h _x4 _x2 h0 _x8 _x18 t
  have h2 : ¬ p false 0 6 := fun t => c254 h t _x4 _x13 h0 _x8 _x18
  exact c1880 h _x5 _x10 _x14 _x19 h2 _x11 _x15 h1
theorem c16183 (_x40 : p true 4 5) (_x13 : p false 2 4) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 0 5 := fun t => c134 h t h1 _x13 h0 h2 _x17
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c16180 h t _x40 _x13 _x17 _x27 _x11 _x10 _x29 _x15 _x14 _x25 _x22)
  have h7 : ¬ p true 0 2 := fun t => c413 h t _x22 h4 _x40 h6 h5
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p false 4 5 := fun t => c72 h h1 h8 h0 h2 _x17 t
  have h10 : ¬ p true 0 3 := fun t => c16181 h t h9 h8 _x40 h3 _x27 _x11 _x10 h2 _x15 _x14 h1 _x22
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c16182 h t h9 h8 h3 _x13 _x11 _x10 h2 _x15 _x14 h1
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c1881 h h3 _x10 _x14 h9 t _x11 _x15 h12)
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c1877 h h3 _x10 _x14 h9 _x11 _x15 h12 t)
  exact c226 h h13 h11 h2 h0 _x13 h14
theorem c16184 (_x24 : p true 0 3) (_x42 : p true 5 6) (_x41 : ¬ p true 4 6) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x27 : p true 0 6) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 3 6 := fun t => c289 h _x24 _x22 _x31 _x35 _x36 t
  have h1 : ¬ p true 3 5 := fun t => c301 h _x24 _x22 _x32 _x36 _x35 t
  have h2 : ¬ p true 2 3 := fun t => c361 h _x26 _x24 t _x36 _x32 _x31
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c1639 h _x29 h2 h1 h0 _x25 t _x40 _x41)
  exact c13539 h h3 _x35 _x25 h1 h2 h0 _x42 _x26 _x40 _x23 _x31 _x32 _x27 _x29
theorem c16185 (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x13 : p false 2 4) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x32 : p true 1 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p false 0 2 := fun t => c72 h h1 t h0 h2 _x17 h3
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p false 0 5 := fun t => c134 h t h1 _x13 h0 h2 _x17
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h12 : ¬ p false 5 6 := fun t => c764 h h2 h0 _x13 h11 t _x17
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 0 3 := fun t => c16184 h t h13 _x41 h5 _x40 h7 _x27 _x32 h8 _x29 h9 _x35 _x25 h10
  have h15 : ¬ p true 3 5 := fun t => c16142 h _x27 h14 _x40 t _x10 h4 _x29 _x15 _x35 _x25 _x1
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13055 h h14 h15 t _x41 h7 _x40 h8 _x32 _x25 h5 _x29)
  have h17 : ¬ p true 1 4 := fun t => c497 h _x27 h7 _x35 h16 t _x32
  have h18 : ¬ p true 2 3 := fun t => c14070 h _x35 h16 _x40 _x41 h15 h10 _x25 h13 t h14 h8 _x27 _x29
  exact c1659 h h14 _x29 h18 h15 _x25 h17 _x40 _x41
theorem c16186 (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 3 6 := fun t => c289 h _x24 _x22 _x31 _x35 _x36 t
  have h1 : ¬ p true 3 5 := fun t => c301 h _x24 _x22 _x32 _x36 _x35 t
  exact c1641 h _x29 _x33 h1 h0 _x25 _x30 _x34 _x40
theorem c16187 (_x13 : p false 2 4) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 0 5 := fun t => c134 h t h6 _x13 h0 h3 _x17
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : ¬ p true 4 5 := fun t => c16183 h t _x13 _x17 _x27 _x11 _x10 _x29 _x15 _x14 _x25 h7
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p false 0 2 := fun t => c72 h h6 t h0 h3 _x17 h11
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c16185 h t h10 _x13 _x17 _x27 h1 _x10 _x29 _x15 h5 _x25 _x1)
  have h15 : ¬ p true 2 4 := fun t => c407 h _x27 h7 h2 h5 t h14
  have h16 : ¬ p true 1 4 := fun t => c451 h _x27 h13 h5 h2 t h14
  have h17 : ¬ p true 2 3 := fun t => c12115 h h9 h10 h1 h4 h5 t h2 h7 h14 _x29
  have h18 : ¬ p true 0 3 := fun t => c16186 h t h17 h16 h15 h10 h1 h2 _x29 h4 h5 _x25 h7
  have h19 : ¬ p true 3 5 := fun t => c16142 h _x27 h18 h10 t _x10 h12 _x29 _x15 h5 _x25 _x1
  exact c1661 h h18 _x29 h17 h19 _x25 h16 h15 h10
theorem c16188 (_x24 : p true 0 3) (_x9 : p false 1 4) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 4 5 := fun t => c411 h _x27 _x22 _x31 t _x34 _x36
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h3 : ¬ p true 4 6 := fun t => c407 h _x27 _x22 _x31 _x35 _x34 t
  have h4 : ¬ p true 3 6 := fun t => c289 h _x24 _x22 _x31 _x35 _x36 t
  have h5 : ¬ p true 3 5 := fun t => c301 h _x24 _x22 _x32 _x36 _x35 t
  have h6 : ¬ p true 2 3 := fun t => c359 h _x27 _x24 t _x35 _x31 _x32
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c1639 h _x29 h6 h5 h4 _x25 t h1 h3)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h10 : ¬ p false 5 6 := fun t => c752 h _x9 h0 h9 h7 t h2
  have h11 : ¬ p true 5 6 := fun t => c443 h _x27 _x23 _x34 h8 _x31 t
  exact c21 h h10 h11
theorem c16189 (_x30 : ¬ p true 1 4) (_x38 : ¬ p true 3 5) (_x24 : ¬ p true 0 3) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x27 : p true 0 6) (_x31 : p true 1 5) (_x29 : ¬ p true 1 3) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c1649 h _x24 _x29 _x38 t _x25 _x30 _x40 _x41)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c1659 h _x24 _x29 t _x38 _x25 _x30 _x40 _x41)
  exact c287 h _x27 _x22 _x31 _x35 h1 h0
theorem c16190 (_x17 : p false 3 5) (_x27 : p true 0 6) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 2 4 := fun t => c16187 h t _x17 _x27 _x11 _x10 _x29 _x15 _x14 _x25 _x1
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h10 : ¬ p true 4 5 := fun t => c411 h _x27 h7 h2 t h9 h4
  have h11 : ¬ p true 4 6 := fun t => c407 h _x27 h7 h2 h5 h9 t
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h14 : ¬ p false 0 2 := fun t => c72 h h6 t h0 h3 _x17 h12
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c1168 h _x1 t _x10 _x11 h14 h8 _x14 _x15)
  have h17 : ¬ p true 0 3 := fun t => c16188 h t h16 h15 h9 _x27 h1 h2 _x29 h4 h5 _x25 h7
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h19 : ¬ p true 3 5 := fun t => c16142 h _x27 h17 h10 t _x10 h14 _x29 _x15 h5 _x25 _x1
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c16189 h t h19 h17 h11 h10 _x27 h2 _x29 h5 _x25 h7)
  have h21 : ¬ p true 5 6 := fun t => c443 h _x27 h15 h9 h20 h2 t
  have h22 : ¬ p true 0 5 := fun t => c493 h _x27 t h2 h20 h9 h4
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h22)
  exact c552 h h24 h18 h3 h16 h13 h23
theorem c16191 (_x41 : ¬ p true 4 6) (_x40 : p true 4 5) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p true 1 4 := fun t => c399 h _x27 _x22 t _x40 h1 h2
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : ¬ p true 2 4 := fun t => c411 h _x27 _x22 h5 _x40 t h2
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p true 0 3 := fun t => c301 h t _x22 h7 h2 h1 h8
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p true 2 3 := fun t => c291 h _x27 _x22 h5 h8 t h2
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c1655 h h9 _x29 h11 t _x25 h3 h6 _x41)
  have h16 : ¬ p false 0 6 := fun t => c234 h t h10 h12 h0 h4 h14
  have h17 : ¬ p true 0 2 := fun t => c305 h t _x22 h7 h15 h8 h1
  have h18 : ¬ p true 3 4 := fun t => c531 h _x27 _x22 h5 _x40 t h15
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  have h21 : ¬ p false 3 6 := fun t => c196 h h10 h19 h0 h4 h14 t
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c1886 h t _x10 _x14 _x17 h16 _x11 _x15 h21)
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c1866 h _x10 _x14 _x17 t h16 _x11 _x15 h21)
  exact c70 h h22 h19 h0 h13 h20 h23
theorem c16192 (_x20 : p false 4 6) (_x5 : ¬ p false 0 5) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x17 : ¬ p false 3 5) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 6 := fun t => c234 h t _x3 _x12 h0 _x9 _x20
  have h2 : ¬ p false 3 6 := fun t => c196 h _x3 _x2 h0 _x9 _x20 t
  exact c1886 h _x5 _x10 _x14 _x17 h1 _x11 _x15 h2
theorem c16193 (_x5 : ¬ p false 0 5) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x17 : ¬ p false 3 5) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c16192 h t _x5 _x2 _x9 _x3 _x12 _x17 _x11 _x10 _x15 _x14
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c1885 h _x5 _x10 _x14 _x17 t _x11 _x15 h1)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c1882 h _x5 _x10 _x14 _x17 _x11 _x15 t h1)
  exact c254 h h2 _x4 _x13 h0 _x8 h3
theorem c16194 (_x40 : p true 4 5) (_x13 : p false 2 4) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 0 3 := fun t => c301 h t _x22 h1 h2 h3 h4
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : ¬ p true 2 3 := fun t => c291 h _x27 _x22 h7 h4 t h2
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : ¬ p true 1 4 := fun t => c399 h _x27 _x22 t _x40 h3 h2
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c16191 h t _x40 _x17 _x27 _x11 _x10 _x29 _x15 _x14 _x25 _x22)
  have h15 : ¬ p true 0 2 := fun t => c413 h t _x22 h7 _x40 h14 h2
  have h16 : ¬ p true 3 4 := fun t => c527 h _x27 _x22 h7 h4 t h14
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c16193 h t h17 h13 _x13 h6 h9 _x17 _x11 _x10 h10 _x15 _x14 h11)
  have h20 : ¬ p false 4 5 := fun t => c70 h h19 h17 h0 h10 h18 t
  have h21 : ¬ p false 0 6 := fun t => c1956 h h19 t h11 h6 h9 h13 h10 h0 _x13
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c1866 h _x10 _x14 _x17 h20 h21 _x11 _x15 t)
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c1865 h _x10 _x14 _x17 h20 h21 _x11 _x15 t)
  exact c192 h h11 h17 h0 h10 h22 h23
theorem c16195 (_x13 : p false 2 4) (_x27 : p true 0 6) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p false 3 5 := fun t => c16190 h t _x27 _x11 _x10 _x29 _x15 _x14 _x25 _x1
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p true 0 3 := fun t => c301 h t h1 h2 h3 h4 h6
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h10 : ¬ p true 2 3 := fun t => c291 h _x27 h1 h9 h6 t h3
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h14 : ¬ p true 4 5 := fun t => c16194 h t _x13 h5 _x27 _x11 _x10 _x29 _x15 _x14 _x25 h1
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c16143 h _x11 h14 h5 _x10 t _x29 _x15 _x14 _x25 _x1)
  have h17 : ¬ p false 0 5 := fun t => c106 h t h8 h12 h0 _x13 h15
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h19 : ¬ p false 1 4 := fun t => c16193 h h17 h16 t _x13 h8 h11 h5 _x11 _x10 h12 _x15 _x14 h13
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h21 : ¬ p true 4 6 := fun t => c403 h h18 h1 h20 t h3 h4
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h21)
  have h23 : ¬ p false 0 6 := fun t => c226 h t h8 h12 h0 _x13 h22
  have h24 : ¬ p false 3 6 := fun t => c192 h h13 h16 h0 h12 t h22
  exact c1886 h h17 _x10 _x14 h5 h23 _x11 _x15 h24
theorem c16196 (_x27 : p true 0 6) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 3 5 := fun t => c16190 h t _x27 _x11 _x10 _x29 _x15 _x14 _x25 _x1
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : ¬ p false 2 4 := fun t => c16195 h t _x27 _x11 _x10 _x29 _x15 _x14 _x25 _x1
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p true 4 5 := fun t => c411 h _x27 h7 h2 t h11 h4
  have h13 : ¬ p true 4 6 := fun t => c407 h _x27 h7 h2 h5 h11 t
  have h14 : ¬ p true 3 4 := fun t => c857 h h1 h2 h9 t h11 h4
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c16143 h _x11 h12 h8 _x10 t _x29 _x15 _x14 _x25 _x1)
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h19 : ¬ p false 0 5 := fun t => c70 h t h16 h0 h3 h18 h15
  have h20 : ¬ p false 3 6 := fun t => c192 h h6 h16 h0 h3 t h17
  have h21 : ¬ p false 0 6 := fun t => c190 h t h16 h0 h3 h18 h17
  exact c1886 h h19 _x10 _x14 h8 h21 _x11 _x15 h20
theorem c16197 (_x2 : p false 0 2) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x8 : p false 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c192 h _x4 _x2 h0 _x8 t _x20
  have h2 : ¬ p false 3 4 := fun t => c190 h _x6 _x2 h0 _x8 t _x20
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h5 : ¬ p true 0 3 := fun t => c289 h t _x22 _x31 _x35 _x36 h3
  have h6 : ¬ p true 2 4 := fun t => c853 h _x32 _x31 _x35 t h4 h3
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  exact c226 h _x6 h7 _x8 h0 h8 _x20
theorem c16198 (_x20 : p false 4 6) (_x40 : p true 4 5) (_x17 : p false 3 5) (_x6 : p false 0 6) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 0 2 := fun t => c16197 h t _x20 _x6 h1 h2 _x8 h3 h4 _x4 h5
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p false 3 6 := fun t => c16115 h _x6 t _x40 h1 _x17 _x10 h6 _x8 _x15 _x14 _x4 _x1
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p true 0 3 := fun t => c289 h t h5 h2 h4 h3 h9
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : ¬ p false 2 4 := fun t => c226 h _x6 h11 _x8 h0 t _x20
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h14 : ¬ p false 5 6 := fun t => c9256 h _x11 h12 t _x4 h6 _x15 _x17 _x10 _x6 _x14 _x1
  have h15 : ¬ p true 5 6 := fun t => c429 h h7 h5 h1 t _x40 h13
  exact c21 h h14 h15
theorem c16199 (_x13 : p false 2 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) (_x17 : p false 3 5) (_x6 : p false 0 6) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 5 := fun t => c134 h t _x4 _x13 h0 _x8 _x17
  have h2 : ¬ p false 3 6 := fun t => c254 h _x6 _x4 _x13 h0 _x8 t
  exact c1877 h h1 _x10 _x14 _x19 _x11 _x15 h2 _x20
theorem c16200 (_x24 : p true 0 3) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x27 : ¬ p true 0 6) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 0 5 := fun t => c419 h t _x22 _x32 _x36 _x34 _x40
  have h1 : ¬ p true 0 2 := fun t => c413 h t _x22 _x31 _x40 _x41 _x36
  have h2 : ¬ p true 3 5 := fun t => c545 h _x24 _x22 _x32 _x41 _x40 t
  have h3 : ¬ p true 3 6 := fun t => c289 h _x24 _x22 _x31 _x35 _x36 t
  have h4 : ¬ p true 3 4 := fun t => c549 h _x24 _x22 _x32 _x42 _x40 t
  have h5 : ¬ p true 2 3 := fun t => c67 h _x24 _x22 _x31 _x40 _x34 t
  exact c987 h h1 _x25 h0 _x27 h5 h4 h2 h3
theorem c16201 (_x9 : p false 1 4) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x17 : p false 3 5) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 3 := fun t => c130 h _x5 _x4 _x9 h0 t _x17
  have h2 : ¬ p false 3 4 := fun t => c74 h _x5 _x2 h0 _x9 t _x17
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  exact c861 h _x32 _x31 _x40 h4 h3 _x36
theorem c16202 (_x40 : p true 4 5) (_x17 : p false 3 5) (_x6 : p false 0 6) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p false 4 6 := fun t => c16198 h t _x40 _x17 _x6 _x11 _x10 _x8 _x15 _x14 h5 _x1
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p true 0 2 := fun t => c413 h t h6 h2 _x40 h8 h3
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : ¬ p false 4 5 := fun t => c72 h h5 h10 h0 _x8 _x17 t
  have h12 : ¬ p false 5 6 := fun t => c310 h _x6 h10 h0 _x8 _x17 t
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p false 2 4 := fun t => c16199 h t h11 h7 _x17 _x6 _x11 _x10 _x8 _x15 _x14 h5
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p true 0 5 := fun t => c419 h t h6 h1 h3 h15 _x40
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : ¬ p false 1 4 := fun t => c16201 h t h17 h10 _x40 _x17 h1 h2 h3 h5
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h20 : ¬ p true 3 5 := fun t => c3064 h _x25 h9 t h1 h3 _x40 h15 h8 h4 h19
  exact c3074 h h9 h2 h20 h1 h3 _x40 h13 h15 h8 h4 h19
theorem c16203 (_x20 : p false 4 6) (_x39 : p true 3 6) (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x6 : p false 0 6) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p true 0 3 := fun t => c289 h t h2 h3 h4 h1 _x39
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : ¬ p false 2 4 := fun t => c226 h _x6 h6 _x8 h0 t _x20
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c1168 h _x1 t _x10 _x11 _x2 h8 _x14 _x15)
  have h10 : ¬ p false 5 6 := fun t => c9256 h _x11 h8 t _x4 _x2 _x15 _x17 _x10 _x6 _x14 _x1
  have h11 : ¬ p false 2 3 := fun t => c234 h _x6 h6 t h0 h9 _x20
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  exact c297 h h7 h2 h3 h12 _x39 h13
theorem c16204 (_x26 : p true 0 5) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 3 5 := fun t => c293 h _x23 _x22 _x31 t _x39 _x36
  have h1 : ¬ p true 0 3 := fun t => c289 h t _x22 _x31 _x35 _x36 _x39
  have h2 : ¬ p true 2 3 := fun t => c329 h _x26 _x23 t _x39 _x32 _x31
  have h3 : ¬ p true 2 4 := fun t => c423 h _x26 _x22 _x32 _x41 t _x35
  have h4 : ¬ p true 1 4 := fun t => c403 h _x26 _x22 t _x41 _x36 _x35
  exact c1661 h h1 _x29 h2 h0 _x25 h4 h3 _x40
theorem c16205 (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 6 := fun t => c16196 h t _x11 _x10 _x29 _x15 _x14 _x25 _x1
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p true 4 5 := fun t => c16202 h t _x17 h2 _x11 _x10 h5 _x15 _x14 _x25 _x1
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p false 0 2 := fun t => c72 h h8 t h0 h5 _x17 h11
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p false 3 6 := fun t => c16126 h t h2 h10 _x11 _x17 _x10 h12 _x29 _x15 _x14 _x25 _x1
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p false 4 6 := fun t => c16203 h t h15 h12 _x17 h2 _x11 _x10 h5 _x15 _x14 h8 _x1
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h18 : ¬ p true 0 5 := fun t => c16204 h t h17 h15 h13 h10 h3 h4 _x29 h6 h7 _x25 h9
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h20 : ¬ p false 2 4 := fun t => c134 h h19 h8 t h0 h5 _x17
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h22 : ¬ p false 5 6 := fun t => c9256 h _x11 h20 t h8 h12 _x15 _x17 _x10 h2 _x14 _x1
  have h23 : ¬ p true 5 6 := fun t => c417 h h13 h9 h4 t h17 h21
  exact c21 h h22 h23
theorem c16206 (_x13 : p false 2 4) (_x20 : ¬ p false 4 6) (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c254 h _x6 _x4 _x13 h0 _x8 t
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c1882 h t _x10 _x14 _x17 _x11 _x15 h1 _x20)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c1862 h _x10 _x14 _x17 t _x11 _x15 h1 _x20)
  exact c106 h h2 _x3 _x8 h0 _x13 h3
theorem c16207 (_x40 : p true 4 5) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h7 : ¬ p false 4 6 := fun t => c16197 h _x2 t _x6 h6 h1 _x8 h5 h4 h3 _x22
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p true 0 3 := fun t => c301 h t _x22 h6 h5 h4 h2
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p false 2 4 := fun t => c16206 h t h7 h10 _x17 _x6 _x11 _x10 _x8 _x15 _x14 h3
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p true 2 3 := fun t => c855 h h6 h1 h2 t h12 h8
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h15 : ¬ p true 3 4 := fun t => c857 h h6 h1 h2 t h12 h5
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h17 : ¬ p true 0 2 := fun t => c413 h t _x22 h1 _x40 h8 h5
  have h18 : ¬ p true 0 5 := fun t => c419 h t _x22 h6 h5 h12 _x40
  have h19 : ¬ p true 1 4 := fun t => c3064 h _x25 h17 h2 h6 h5 _x40 h12 h8 h4 t
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c16106 h h16 _x11 h20 _x6 _x17 _x10 t _x2 _x8 _x15 _x14)
  exact c250 h _x6 h3 h21 h0 h14 h22
theorem c16208 (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 0 3 := fun t => c301 h t _x22 h1 h2 h3 h4
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : ¬ p false 4 6 := fun t => c16197 h _x2 t _x6 h1 h7 _x8 h2 h3 h8 _x22
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p false 2 4 := fun t => c16206 h t h9 h6 _x17 _x6 _x11 _x10 _x8 _x15 _x14 h8
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p true 3 4 := fun t => c857 h h1 h7 h4 t h12 h2
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h15 : ¬ p true 4 5 := fun t => c16207 h t _x2 _x17 _x6 _x11 _x10 _x8 _x15 _x14 _x25 _x22
  have h16 : ¬ p true 0 5 := fun t => c423 h t _x22 h1 h10 h12 h3
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  exact c70 h h18 _x2 h0 _x8 h14 h17
theorem c16209 (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h8 : ¬ p true 0 6 := fun t => c16196 h t _x11 _x10 _x29 _x15 _x14 _x25 _x1
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : ¬ p false 3 5 := fun t => c16205 h t _x11 _x10 _x29 _x15 _x14 _x25 _x1
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : ¬ p true 0 3 := fun t => c301 h t h6 h7 h3 h4 h11
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p false 0 2 := fun t => c16208 h t h10 h9 _x11 _x10 h2 _x15 _x14 _x25 h6
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c16143 h _x11 t h10 _x10 h14 _x29 _x15 _x14 _x25 _x1)
  have h17 : ¬ p true 3 6 := fun t => c305 h h15 h6 h7 t h11 h4
  have h18 : ¬ p true 4 6 := fun t => c413 h h15 h6 h1 h16 t h3
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h21 : ¬ p false 2 4 := fun t => c254 h h9 h5 t h0 h2 h19
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h21 t)
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c1168 h _x1 t _x10 _x11 h14 h21 _x14 _x15)
  have h24 : ¬ p true 0 5 := fun t => c419 h t h6 h7 h3 h22 h16
  have h25 : ¬ p true 5 6 := fun t => c429 h h15 h6 h7 t h16 h22
  have h26 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h24)
  have h27 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h25)
  exact c552 h h26 h13 h2 h23 h20 h27
theorem c16210 (_x20 : p false 4 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x11 : p false 1 6) (_x31 : p true 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 0 5 := fun t => c606 h t h2 _x20 _x11 h1 _x17
  have h4 : ¬ p false 3 6 := fun t => c192 h h2 _x2 h0 h1 t _x20
  have h5 : ¬ p false 2 3 := fun t => c204 h h2 _x2 t h1 _x11 _x20
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h9 : ¬ p true 0 3 := fun t => c289 h t _x22 _x31 _x35 _x36 h7
  have h10 : ¬ p true 1 6 := fun t => c303 h h6 _x22 t h7 h8 _x35
  have h11 : ¬ p true 0 6 := fun t => c287 h t _x22 _x31 _x35 h8 h7
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h13 : ¬ p false 5 6 := fun t => c320 h h12 _x2 h0 _x11 t _x17
  have h14 : ¬ p false 2 4 := fun t => c216 h h12 _x2 t _x20 _x11 h1
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h17 : ¬ p true 0 2 := fun t => c297 h t _x22 _x31 h15 h7 h8
  have h18 : ¬ p true 1 4 := fun t => c829 h _x31 t h16 h8 h7 h15
  exact c905 h h17 h9 _x25 h11 _x28 _x29 h18 h10
theorem c16212 (_x18 : ¬ p false 3 6) (_x27 : p true 0 6) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x11 : p false 1 6) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p true 2 4 := fun t => c411 h _x27 _x22 h3 h1 t h2
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c2375 h _x19 h0 _x10 _x18 _x20 t h5 _x8 _x14 _x15 _x4)
  have h8 : ¬ p true 3 4 := fun t => c531 h _x27 _x22 h3 h1 t h6
  have h9 : ¬ p false 3 4 := fun t => c214 h h7 _x2 h5 t _x8 _x11
  exact c16 h h9 h8
theorem c16213 (_x27 : p true 0 6) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x11 : p false 1 6) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p true 2 4 := fun t => c411 h _x27 _x22 h2 h1 t h3
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c16212 h t _x27 _x20 _x19 _x2 _x11 _x10 _x8 _x15 _x14 _x4 _x22)
  have h8 : ¬ p false 3 4 := fun t => c198 h _x4 _x2 h0 _x11 h7 t
  have h9 : ¬ p false 0 3 := fun t => c246 h _x4 t h7 _x11 h0 h6
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  exact c687 h _x27 h11 h10 h1 h4 h3
theorem c16214 (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x11 : p false 1 6) (_x31 : p true 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 4 5 := fun t => c72 h h2 _x2 h0 h3 _x17 t
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : ¬ p false 4 6 := fun t => c16210 h t _x2 _x17 _x11 _x31 _x28 _x29 _x36 _x35 _x25 _x22
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : ¬ p true 0 2 := fun t => c413 h t _x22 _x31 h5 h7 _x36
  have h9 : ¬ p false 0 5 := fun t => c134 h t h2 _x13 h0 h3 _x17
  have h10 : ¬ p false 3 4 := fun t => c214 h h1 _x2 _x13 t h3 _x11
  have h11 : ¬ p false 2 3 := fun t => c256 h h1 h2 _x13 t h3 _x11
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h15 : ¬ p true 1 4 := fun t => c403 h h12 _x22 t h7 _x36 _x35
  have h16 : ¬ p true 0 3 := fun t => c689 h h12 t h13 h7 _x36 _x35
  have h17 : ¬ p true 1 6 := fun t => c861 h t _x31 h5 h13 h14 _x36
  exact c905 h h8 h16 _x25 _x27 _x28 _x29 h15 h17
theorem c16215 (_x32 : p true 1 6) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x11 : p false 1 6) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c419 h t _x22 _x32 _x36 _x34 _x40
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 3 6 := fun t => c318 h h2 _x2 h0 _x11 t _x17
  have h4 : ¬ p false 2 3 := fun t => c380 h _x6 h2 _x17 t h0 _x11
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  exact c859 h _x32 _x31 _x40 _x34 h6 h5
theorem c16216 (_x18 : p false 3 6) (_x32 : ¬ p true 1 6) (_x27 : ¬ p true 0 6) (_x23 : ¬ p true 0 2) (_x41 : p true 4 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x11 : p false 1 6) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p false 3 4 := fun t => c198 h h1 _x2 h0 _x11 _x18 t
  have h3 : ¬ p false 0 5 := fun t => c318 h t _x2 h0 _x11 _x18 _x17
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h6 : ¬ p true 0 3 := fun t => c689 h h5 t h4 _x41 _x36 _x35
  have h7 : ¬ p true 1 4 := fun t => c403 h h5 _x22 t _x41 _x36 _x35
  exact c905 h _x23 h6 _x25 _x27 _x28 _x29 h7 _x32
theorem c16217 (_x2 : p false 0 2) (_x17 : p false 3 5) (_x11 : p false 1 6) (_x10 : ¬ p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 4 5 := fun t => c72 h h5 _x2 h0 h2 _x17 t
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : ¬ p false 4 6 := fun t => c16210 h t _x2 _x17 _x11 h1 _x28 _x29 h3 h4 _x25 _x22
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p true 0 2 := fun t => c413 h t _x22 h1 h7 h9 h3
  have h11 : ¬ p true 0 6 := fun t => c16213 h t h8 h6 _x2 _x11 _x10 h2 _x15 _x14 h5 _x22
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c310 h h12 _x2 h0 h2 _x17 t
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : ¬ p false 2 4 := fun t => c16214 h t h11 _x2 _x17 _x11 h1 _x28 _x29 h3 h4 _x25 _x22
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h17 : ¬ p true 1 6 := fun t => c16215 h t h16 h12 h7 _x2 _x17 _x11 h1 h3 _x22
  have h18 : ¬ p false 3 6 := fun t => c16216 h t h17 h11 h10 h9 _x2 _x17 _x11 _x28 _x29 h3 h4 _x25 _x22
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h20 : ¬ p true 0 3 := fun t => c289 h t _x22 h1 h4 h3 h19
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c905 h h10 h20 _x25 h11 _x28 _x29 t h17)
  have h22 : ¬ p true 0 5 := fun t => c403 h t _x22 h21 h9 h3 h4
  have h23 : ¬ p true 2 3 := fun t => c829 h h1 h21 h16 t h19 h14
  have h24 : ¬ p true 3 4 := fun t => c841 h h1 h21 t h19 h3 h4
  have h25 : ¬ p true 3 5 := fun t => c833 h h1 h21 h16 h3 h19 t
  exact c991 h h10 _x25 h22 h11 _x29 h23 h24 h25
theorem c16219 (_x18 : p false 3 6) (_x21 : ¬ p false 5 6) (_x13 : p false 2 4) (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x11 : p false 1 6) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 5 := fun t => c758 h _x11 h0 _x13 t _x17 _x18
  have h2 : ¬ p false 0 3 := fun t => c246 h _x4 t _x18 _x11 h0 _x13
  have h3 : ¬ p false 0 6 := fun t => c254 h t _x4 _x13 h0 _x8 _x18
  exact c1079 h _x1 _x2 h2 h3 _x10 _x14 h1 _x21
theorem c16220 (_x40 : p true 4 5) (_x13 : p false 2 4) (_x27 : p true 0 6) (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x11 : p false 1 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 4 6 := fun t => c413 h h1 h6 h2 _x40 t _x36
  have h8 : ¬ p true 2 4 := fun t => c411 h _x27 h6 h2 _x40 t _x36
  have h9 : ¬ p true 1 4 := fun t => c399 h _x27 h6 t _x40 h4 _x36
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h11 : ¬ p false 5 6 := fun t => c764 h h3 h0 _x13 h10 t _x17
  have h12 : ¬ p false 3 6 := fun t => c16219 h t h11 _x13 _x2 _x17 _x11 _x10 h3 _x14 h5 _x1
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p true 0 3 := fun t => c289 h t h6 h2 h4 _x36 h13
  have h15 : ¬ p true 2 3 := fun t => c287 h _x27 h6 h2 h4 t h13
  have h16 : ¬ p true 3 5 := fun t => c293 h h1 h6 h2 t h13 _x36
  exact c1660 h h14 _x29 h15 h16 _x25 h9 h8 h7
theorem c16221 (_x13 : p false 2 4) (_x27 : p true 0 6) (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x11 : p false 1 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 4 5 := fun t => c16220 h t _x13 _x27 _x2 _x17 _x11 _x10 _x29 _x36 _x14 _x25 _x1
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p false 3 6 := fun t => c758 h _x11 h0 _x13 h8 _x17 t
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 0 3 := fun t => c289 h t h6 h2 h4 _x36 h10
  have h12 : ¬ p true 2 3 := fun t => c287 h _x27 h6 h2 h4 t h10
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h15 : ¬ p false 5 6 := fun t => c560 h h5 h13 h3 _x11 t h8
  have h16 : ¬ p false 4 6 := fun t => c236 h h5 h13 h14 h0 _x11 t
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  exact c12154 h h1 h17 h10 _x36 h7 h12 h4 h2 h6 h18 _x29
theorem c16222 (_x27 : p true 0 6) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 1 2 := fun t => c16177 h t _x29 _x15 _x14 _x25 _x1
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c16209 h t _x10 _x29 _x15 _x14 _x25 _x1)
  have h4 : ¬ p false 0 2 := fun t => c16217 h t _x17 h3 _x10 h2 _x29 _x15 _x14 _x25 h1
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : ¬ p false 2 4 := fun t => c16221 h t _x27 h4 _x17 h3 _x10 _x29 h7 _x14 _x25 _x1
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p true 4 5 := fun t => c411 h _x27 h1 h5 t h11 h7
  have h13 : ¬ p true 4 6 := fun t => c407 h _x27 h1 h5 h8 h11 t
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h16 : ¬ p false 0 6 := fun t => c604 h t h9 h14 _x17 h6 h3
  have h17 : ¬ p false 0 5 := fun t => c606 h t h9 h15 h3 h6 _x17
  have h18 : ¬ p false 2 3 := fun t => c746 h h3 h0 t _x17 h14 h15
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c922 h _x1 t h17 h16 h18 h10 _x14 _x15)
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h22 : ¬ p false 5 6 := fun t => c560 h h9 h19 h6 h3 t h14
  have h23 : ¬ p true 1 4 := fun t => c493 h _x27 h20 h5 t h11 h7
  have h24 : ¬ p true 3 6 := fun t => c287 h _x27 h1 h5 h8 h21 t
  have h25 : ¬ p true 3 5 := fun t => c291 h _x27 h1 h5 t h21 h7
  have h26 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h27 : p true 0 3 := Classical.byContradiction (fun t => c1649 h t _x29 h25 h24 _x25 h23 h12 h13)
  exact c295 h h27 h1 h5 h26 h7 h21
theorem c16223 (_x13 : p false 2 4) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x23 : p true 0 2) (_x17 : p false 3 5) (_x11 : p false 1 6) (_x31 : p true 1 5) (_x8 : p false 1 3) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 3 := fun t => c256 h _x6 _x4 _x13 t _x8 _x11
  have h2 : ¬ p false 3 6 := fun t => c254 h _x6 _x4 _x13 h0 _x8 t
  have h3 : ¬ p false 5 6 := fun t => c764 h _x8 h0 _x13 _x20 t _x17
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  exact c297 h _x23 _x22 _x31 h6 h5 h4
theorem c16224 (_x24 : p true 0 3) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 2 3 := fun t => c67 h _x24 _x22 _x31 _x40 _x34 t
  have h2 : ¬ p true 3 4 := fun t => c61 h _x24 _x22 _x31 _x35 _x34 t
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  exact c260 h _x6 _x4 h4 h3 h0 _x11
theorem c16225 (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c16209 h t _x10 _x29 _x15 _x14 _x25 _x1)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : ¬ p true 1 2 := fun t => c16177 h t _x29 _x15 _x14 _x25 _x1
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 0 2 := fun t => c16217 h t _x17 h1 _x10 h3 _x29 _x15 _x14 _x25 h8
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : ¬ p true 0 6 := fun t => c16222 h t _x17 _x10 _x29 _x15 _x14 _x25 _x1
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h13 : ¬ p false 4 5 := fun t => c604 h h12 h7 t _x17 h4 h1
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h15 : ¬ p true 4 6 := fun t => c413 h h10 h8 h2 h14 t h5
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : ¬ p false 0 5 := fun t => c606 h t h7 h16 h1 h4 _x17
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h19 : ¬ p false 2 4 := fun t => c16223 h t h16 h12 h10 _x17 h1 h2 h4 h7 h8
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h21 : ¬ p true 1 6 := fun t => c419 h h18 h8 t h5 h20 h14
  have h22 : ¬ p true 0 3 := fun t => c16224 h t h20 h14 h12 h1 h2 h6 h7 h8
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h22)
  have h24 : ¬ p false 2 3 := fun t => c236 h h7 h23 t h0 h1 h16
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  have h26 : p false 5 6 := Classical.byContradiction (fun t => c1519 h h9 h24 h19 _x15 h17 _x10 h13 t)
  have h27 : ¬ p true 3 4 := fun t => c69 h h10 h8 h2 h14 t h25
  have h28 : ¬ p false 1 4 := fun t => c576 h h7 h23 _x17 h26 h1 t
  have h29 : p true 1 4 := Classical.byContradiction (fun t => c9 h h28 t)
  have h30 : ¬ p true 5 6 := fun t => c401 h h10 h8 h29 h14 t h5
  have h31 : ¬ p true 3 5 := fun t => c47 h h18 h8 h29 h20 h25 t
  exact c1749 h h22 _x29 h27 h31 h11 h21 h15 h30
theorem c16226 (_x27 : p true 0 6) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x17 : ¬ p false 3 5) (_x11 : p false 1 6) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p true 2 3 := fun t => c291 h _x27 _x22 h2 h1 t h3
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : ¬ p false 4 6 := fun t => c204 h _x4 _x2 h5 _x8 _x11 t
  have h7 : ¬ p false 0 6 := fun t => c256 h t _x4 _x13 h5 _x8 _x11
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c16213 h _x27 h6 t _x2 _x11 _x10 _x8 _x15 _x14 _x4 _x22)
  have h10 : ¬ p true 3 4 := fun t => c527 h _x27 _x22 h2 h1 t h8
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c198 h _x4 _x2 h0 _x11 t h11
  have h13 : ¬ p false 0 5 := fun t => c70 h t _x2 h0 _x8 h11 h9
  exact c1883 h h13 _x10 _x14 _x17 h7 _x15 h12 h6
theorem c16227 (_x2 : p false 0 2) (_x13 : p false 2 4) (_x17 : ¬ p false 3 5) (_x11 : p false 1 6) (_x10 : ¬ p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p true 0 6 := fun t => c16226 h t _x2 _x13 _x17 _x11 _x10 h3 _x15 _x14 h6 _x22
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : ¬ p false 2 3 := fun t => c256 h h8 h6 _x13 t h3 _x11
  have h10 : ¬ p false 3 6 := fun t => c254 h h8 h6 _x13 h0 h3 t
  have h11 : ¬ p false 3 4 := fun t => c214 h h8 _x2 _x13 t h3 _x11
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h15 : ¬ p true 0 3 := fun t => c289 h t _x22 h2 h5 h4 h13
  have h16 : ¬ p true 0 2 := fun t => c293 h t _x22 h2 h1 h13 h4
  have h17 : ¬ p true 1 4 := fun t => c841 h h2 t h14 h13 h4 h5
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c905 h h16 h15 _x25 h7 _x28 _x29 h17 t)
  have h20 : ¬ p false 4 6 := fun t => c216 h h18 _x2 _x13 t _x11 h3
  have h21 : ¬ p true 4 6 := fun t => c851 h h19 h2 h5 h12 h14 t
  exact c20 h h20 h21
theorem c16228 (_x13 : p false 2 4) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c16225 h t _x10 _x29 _x15 _x14 _x25 _x1
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c16209 h t _x10 _x29 _x15 _x14 _x25 _x1)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : ¬ p true 1 2 := fun t => c16177 h t _x29 _x15 _x14 _x25 _x1
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p false 0 2 := fun t => c16227 h t _x13 h1 h3 _x10 h5 _x29 _x15 _x14 _x25 h9
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p true 3 6 := fun t => c293 h h11 h9 h4 h2 t h7
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c246 h h8 t h13 h3 h0 _x13
  have h15 : ¬ p false 0 6 := fun t => c254 h t h8 _x13 h0 h6 h13
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c1080 h _x1 h10 h14 h15 _x10 _x14 h1 t)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c1081 h _x1 h10 h14 h15 _x10 _x14 h1 t)
  exact c760 h h6 h0 _x13 h17 h16 h13
theorem c16229 (_x27 : p true 0 6) (_x2 : p false 0 2) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x11 : p false 1 6) (_x31 : p true 1 5) (_x8 : p false 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 2 3 := fun t => c291 h _x27 _x22 _x31 _x38 t _x36
  have h1 : ¬ p true 4 6 := fun t => c407 h _x27 _x22 _x31 _x35 _x34 t
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  exact c204 h _x4 _x2 h2 _x8 _x11 h3
theorem c16230 (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x2 : p false 0 2) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p false 3 6 := fun t => c192 h h3 _x2 h0 h2 t _x20
  have h5 : ¬ p true 1 6 := fun t => c16197 h _x2 _x20 h1 t _x31 h2 _x36 _x35 h3 _x22
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h7 : ¬ p true 0 3 := fun t => c289 h t _x22 _x31 _x35 _x36 h6
  have h8 : ¬ p true 0 2 := fun t => c293 h t _x22 _x31 _x38 h6 _x36
  have h9 : ¬ p true 1 4 := fun t => c833 h _x31 t _x34 _x36 h6 _x38
  exact c905 h h8 h7 _x25 _x27 _x28 _x29 h9 h5
theorem c16231 (_x18 : p false 3 6) (_x2 : p false 0 2) (_x13 : ¬ p false 2 4) (_x17 : ¬ p false 3 5) (_x11 : p false 1 6) (_x10 : ¬ p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p true 0 6 := fun t => c16229 h t _x2 h4 h3 _x11 h2 h6 _x36 h1 h5 _x22
  have h8 : ¬ p false 4 6 := fun t => c16230 h t h7 _x2 h4 h3 h2 _x28 _x29 _x36 h1 _x25 _x22
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h11 : ¬ p false 3 4 := fun t => c198 h h5 _x2 h0 _x11 _x18 t
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p true 0 2 := fun t => c65 h t _x22 h2 h3 h12 h4
  have h14 : ¬ p true 0 3 := fun t => c61 h t _x22 h2 h1 h4 h12
  have h15 : ¬ p true 1 6 := fun t => c857 h t h2 h3 h12 h4 _x36
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c905 h h13 h14 _x25 h7 _x28 _x29 t h15)
  have h18 : ¬ p true 0 5 := fun t => c403 h t _x22 h17 h9 _x36 h1
  have h19 : ¬ p true 2 3 := fun t => c847 h h2 h17 h9 _x36 t h3
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h22 : ¬ p false 5 6 := fun t => c356 h h20 h16 h21 h0 _x11 t
  have h23 : ¬ p false 1 4 := fun t => c250 h h10 h5 t h0 h21 _x18
  exact c1762 h h23 _x13 h11 h8 _x10 _x14 _x17 h22
theorem c16232 (_x2 : p false 0 2) (_x13 : ¬ p false 2 4) (_x17 : ¬ p false 3 5) (_x11 : p false 1 6) (_x10 : ¬ p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p true 0 6 := fun t => c16229 h t _x2 h1 h2 _x11 h3 h4 _x36 h5 h6 _x22
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : ¬ p false 4 6 := fun t => c16230 h t h7 _x2 h1 h2 h3 _x28 _x29 _x36 h5 _x25 _x22
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p false 3 6 := fun t => c16231 h t _x2 _x13 _x17 _x11 _x10 _x28 _x29 _x36 _x14 _x25 _x22
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c289 h t _x22 h3 h5 _x36 h12
  have h14 : ¬ p true 0 2 := fun t => c293 h t _x22 h3 h2 h12 _x36
  have h15 : ¬ p true 1 4 := fun t => c833 h h3 t h1 _x36 h12 h2
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c905 h h14 h13 _x25 h7 _x28 _x29 h15 t)
  have h17 : ¬ p true 3 4 := fun t => c853 h h16 h3 h5 h1 t h12
  have h18 : ¬ p true 2 3 := fun t => c855 h h16 h3 h2 t h1 h10
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  exact c260 h h8 h6 h19 h20 h0 _x11
theorem c16233 (_x27 : p true 0 6) (_x2 : ¬ p false 0 2) (_x34 : p true 2 4) (_x17 : ¬ p false 3 5) (_x11 : p false 1 6) (_x10 : ¬ p false 1 5) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : ¬ p true 3 4 := fun t => c65 h h4 h3 h1 h2 t _x34
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p true 2 3 := fun t => c291 h _x27 h3 h1 h2 t _x36
  have h9 : ¬ p true 4 5 := fun t => c411 h _x27 h3 h1 t _x34 _x36
  have h10 : ¬ p true 4 6 := fun t => c407 h _x27 h3 h1 h7 _x34 t
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h14 : ¬ p false 0 6 := fun t => c260 h t _x4 h6 h11 h0 _x11
  have h15 : ¬ p false 5 6 := fun t => c742 h _x11 h0 h11 h6 h12 t
  have h16 : ¬ p false 0 3 := fun t => c236 h _x4 t h11 h0 _x11 h13
  exact c1080 h _x1 _x2 h16 h14 _x10 _x14 _x17 h15
theorem c16234 (_x40 : p true 4 5) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x2 : ¬ p false 0 2) (_x13 : ¬ p false 2 4) (_x17 : ¬ p false 3 5) (_x11 : p false 1 6) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : ¬ p true 3 4 := fun t => c65 h h4 _x22 h1 h2 t h3
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p false 2 3 := fun t => c260 h _x6 _x4 h6 t h0 _x11
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h10 : ¬ p true 3 6 := fun t => c293 h h4 _x22 h1 h2 t h9
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p true 0 3 := fun t => c16224 h t h3 _x40 _x6 _x11 h1 _x35 _x4 _x22
  have h13 : ¬ p true 1 4 := fun t => c57 h h4 _x22 t _x40 h2 h8
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c16139 h t h15 h7 _x13 _x6 h11 _x17 _x10 _x2 _x8 _x15)
  have h17 : ¬ p false 4 5 := fun t => c550 h _x6 h14 _x8 h15 t h16
  have h18 : ¬ p false 0 5 := fun t => c552 h t h14 _x8 h15 _x20 h16
  exact c1521 h _x2 h7 _x13 _x15 h18 _x10 _x17 h17
theorem c16235 (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x2 : ¬ p false 0 2) (_x13 : ¬ p false 2 4) (_x17 : ¬ p false 3 5) (_x11 : p false 1 6) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : ¬ p true 3 4 := fun t => c65 h h5 _x22 h2 h3 t h4
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p false 2 3 := fun t => c260 h h8 h1 h7 t h0 _x11
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h12 : ¬ p true 3 6 := fun t => c293 h h5 _x22 h2 h3 t h11
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h14 : ¬ p false 0 5 := fun t => c620 h h8 t h13 h7 _x8 _x11
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c1520 h _x2 h9 _x13 _x15 h14 _x10 _x17 t)
  have h17 : ¬ p true 1 6 := fun t => c299 h h15 _x22 t h11 h10 h3
  have h18 : ¬ p true 1 4 := fun t => c47 h h15 _x22 t h4 h10 h3
  have h19 : ¬ p false 0 3 := fun t => c560 h h1 t _x8 _x11 h16 h13
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c1849 h _x25 h18 h6 _x40 _x27 h17 h12 t)
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  exact c295 h h21 _x22 h2 h20 h11 h10
theorem c16236 (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p true 1 2 := fun t => c16177 h t _x29 _x15 _x14 _x25 _x1
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c16209 h t _x10 _x29 _x15 _x14 _x25 _x1)
  have h8 : ¬ p false 3 5 := fun t => c16225 h t _x10 _x29 _x15 _x14 _x25 _x1
  have h9 : ¬ p false 2 4 := fun t => c16228 h t _x10 _x29 _x15 _x14 _x25 _x1
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p false 0 2 := fun t => c16232 h t h9 h8 h7 _x10 h0 _x29 h2 _x14 _x25 h5
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 0 6 := fun t => c16233 h t h11 h10 h8 h7 _x10 h2 _x14 h4 _x1
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h13)
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c16235 h t h13 h11 h9 h8 h7 _x10 h1 _x15 _x25 h5)
  have h16 : ¬ p true 4 6 := fun t => c413 h h12 h5 h6 h15 t h2
  have h17 : ¬ p false 4 6 := fun t => c16234 h h15 t h14 h11 h9 h8 h7 _x10 h1 _x15 h3 h4 h5
  exact c20 h h17 h16
theorem c16237 (_x2 : p false 0 2) (_x13 : p false 2 4) (_x17 : p false 3 5) (_x32 : p true 1 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 3 := fun t => c126 h _x4 t _x17 _x10 h0 _x13
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : ¬ p false 0 5 := fun t => c134 h t _x4 _x13 h0 _x8 _x17
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : ¬ p false 4 5 := fun t => c72 h _x4 _x2 h0 _x8 _x17 t
  have h6 : ¬ p false 3 4 := fun t => c78 h _x4 _x2 h0 _x10 _x17 t
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h9 : ¬ p true 0 6 := fun t => c687 h t h2 h8 h7 _x35 _x36
  have h10 : ¬ p true 3 6 := fun t => c539 h h4 _x22 _x32 t h8 h7
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  exact c314 h h11 _x2 h0 _x10 _x17 h12
theorem c16238 (_x13 : p false 2 4) (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 0 2 := fun t => c16237 h t _x13 _x17 h0 _x10 _x8 h1 _x35 _x4 h2
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p false 4 6 := fun t => c16147 h _x13 _x11 t _x17 _x10 h3 _x8 _x15 _x4 _x1
  have h6 : ¬ p false 4 5 := fun t => c16165 h _x13 _x11 _x17 t _x10 h3 _x8 _x15 _x4 _x1
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  exact c425 h h4 h2 h0 h7 h8 _x35
theorem c16239 (_x27 : p true 0 6) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 3 := fun t => c181 h t _x22 _x32 _x36 _x34 _x37
  have h2 : ¬ p true 0 5 := fun t => c419 h t _x22 _x32 _x36 _x34 _x40
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p true 1 5 := fun t => c411 h _x27 _x22 t _x40 _x34 _x36
  have h6 : ¬ p true 1 4 := fun t => c399 h _x27 _x22 t _x40 _x35 _x36
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c911 h t h1 _x25 h2 _x28 _x29 h6 h5)
  have h8 : ¬ p true 4 6 := fun t => c425 h h7 _x22 _x32 t _x40 _x35
  have h9 : ¬ p true 3 6 := fun t => c651 h _x27 h7 _x35 _x40 _x37 t
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  exact c192 h h4 _x2 h0 h3 h11 h10
theorem c16240 (_x2 : p false 0 2) (_x13 : ¬ p false 2 4) (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 4 5 := fun t => c72 h h5 _x2 h0 h3 _x17 t
  have h7 : ¬ p false 3 4 := fun t => c78 h h5 _x2 h0 _x10 _x17 t
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h10 : ¬ p true 0 5 := fun t => c419 h t _x22 h2 h4 h1 h8
  have h11 : ¬ p true 0 3 := fun t => c181 h t _x22 h2 h4 h1 h9
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h13 : ¬ p true 0 6 := fun t => c16239 h t h9 h8 _x2 h1 h2 _x28 _x29 h4 _x35 _x25 _x22
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h13)
  have h15 : ¬ p false 3 6 := fun t => c314 h h14 _x2 h0 _x10 _x17 t
  have h16 : ¬ p false 5 6 := fun t => c310 h h14 _x2 h0 h3 _x17 t
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c1812 h t _x13 h7 h6 _x11 _x15 h15 h16)
  have h19 : ¬ p true 0 2 := fun t => c185 h t _x22 h2 h17 h9 h1
  have h20 : ¬ p true 1 5 := fun t => c853 h h2 t _x35 h1 h9 h17
  have h21 : ¬ p false 2 3 := fun t => c130 h h12 h5 h18 h0 t _x17
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c901 h h19 h11 h10 h13 _x28 _x29 t h20)
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  exact c843 h h2 h22 h8 _x35 h23 h17
theorem c16241 (_x18 : p false 3 6) (_x31 : p true 1 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x10 : p false 1 5) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 4 6 := fun t => c407 h _x27 _x22 _x31 _x35 _x34 t
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p true 4 5 := fun t => c411 h _x27 _x22 _x31 t _x34 _x36
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p false 2 3 := fun t => c750 h _x10 h0 t _x18 h2 h4
  have h8 : ¬ p false 0 5 := fun t => c608 h t h6 h2 _x18 h5 _x10
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h11 : ¬ p true 3 5 := fun t => c291 h _x27 _x22 _x31 t h9 _x36
  have h12 : ¬ p true 0 3 := fun t => c359 h _x27 t h9 _x35 _x31 _x32
  have h13 : ¬ p true 1 4 := fun t => c493 h _x27 h10 _x31 t _x34 _x36
  exact c16189 h h13 h11 h12 h1 h3 _x27 _x31 _x29 _x35 _x25 _x22
theorem c16242 (_x31 : p true 1 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x10 : p false 1 5) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p true 4 5 := fun t => c411 h _x27 _x22 _x31 t _x34 _x36
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : ¬ p false 3 6 := fun t => c16241 h t _x31 _x27 _x34 _x32 _x10 _x29 _x36 _x35 _x25 _x22
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p true 0 3 := fun t => c289 h t _x22 _x31 _x35 _x36 h5
  have h7 : ¬ p true 2 3 := fun t => c287 h _x27 _x22 _x31 _x35 t h5
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  exact c116 h h1 h8 h9 h0 _x10 h3
theorem c16243 (_x40 : p true 4 5) (_x20 : p false 4 6) (_x31 : ¬ p true 1 5) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x17 : p false 3 5) (_x32 : p true 1 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p true 0 5 := fun t => c419 h t _x22 _x32 _x36 _x34 _x40
  have h3 : ¬ p true 5 6 := fun t => c429 h _x23 _x22 _x32 t _x40 _x34
  have h4 : ¬ p true 1 4 := fun t => c399 h _x27 _x22 t _x40 _x35 _x36
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h8 : ¬ p false 3 6 := fun t => c608 h h5 h1 _x20 t _x8 _x10
  have h9 : ¬ p false 0 3 := fun t => c556 h h1 t _x8 _x10 h6 _x20
  have h10 : ¬ p false 2 3 := fun t => c130 h h5 h1 h7 h0 t _x17
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h14 : ¬ p true 3 4 := fun t => c185 h _x23 _x22 _x32 h11 t _x34
  have h15 : ¬ p true 3 5 := fun t => c305 h _x23 _x22 _x32 h11 t _x35
  exact c14367 h h4 h2 h15 _x31 _x32 h3 _x25 h13 _x22 h12 h14
theorem c16244 (_x18 : p false 3 6) (_x40 : ¬ p true 4 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x13 : ¬ p false 2 4) (_x32 : p true 1 6) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c16236 h t _x29 _x15 _x14 _x25 _x1)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 0 6 := fun t => c602 h t h7 h1 h3 h4 _x18
  have h10 : ¬ p false 2 3 := fun t => c750 h h3 h0 t _x18 _x20 h1
  have h11 : ¬ p false 0 5 := fun t => c608 h t h7 _x20 _x18 h4 h3
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c922 h _x1 t h11 h9 h10 _x13 _x14 _x15)
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h15 : ¬ p true 3 5 := fun t => c299 h h14 h8 _x32 h5 h12 t
  have h16 : ¬ p true 3 6 := fun t => c303 h h14 h8 _x32 t h12 h6
  have h17 : ¬ p false 5 6 := fun t => c556 h h7 h13 h4 h3 t _x20
  have h18 : ¬ p true 4 6 := fun t => c423 h h14 h8 _x32 t h2 h6
  have h19 : ¬ p true 1 4 := fun t => c497 h _x27 h14 h6 h2 t _x32
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c1649 h t _x29 h15 h16 _x25 h19 _x40 h18)
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  exact c307 h h20 h8 _x32 h21 h6 h12
theorem c16245 (_x12 : p false 2 3) (_x16 : p false 3 4) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x10 : p false 1 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 3 := fun t => c116 h _x4 t _x12 h0 _x10 _x19
  exact c9002 h _x16 _x1 h1 _x11 _x18 _x12 h0 _x4 _x17 _x10 _x20
theorem c16246 (_x24 : p true 0 3) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x31 : ¬ p true 1 5) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 0 5 := fun t => c303 h t _x22 _x32 _x39 _x33 _x35
  have h1 : ¬ p true 3 5 := fun t => c305 h _x23 _x22 _x32 _x39 t _x35
  have h2 : ¬ p true 3 4 := fun t => c185 h _x23 _x22 _x32 _x39 t _x34
  have h3 : ¬ p true 1 4 := fun t => c213 h _x24 _x23 _x34 t _x32 _x39
  have h4 : ¬ p true 5 6 := fun t => c307 h _x24 _x22 _x32 t _x35 _x33
  have h5 : ¬ p true 4 6 := fun t => c187 h _x24 _x22 _x32 t _x34 _x33
  exact c1799 h _x25 h3 h2 h5 h0 _x31 h1 h4
theorem c16247 (_x20 : p false 4 6) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c16236 h t _x29 _x15 _x14 _x25 _x1)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 2 4 := fun t => c16238 h t _x17 _x11 h3 h6 _x15 h1 h5 _x1
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : ¬ p true 1 5 := fun t => c16242 h t _x27 h8 h4 h3 _x29 h2 h1 _x25 h0
  have h10 : ¬ p true 1 2 := fun t => c16177 h t _x29 _x15 _x14 _x25 _x1
  have h11 : ¬ p false 0 2 := fun t => c16240 h t h7 _x17 _x11 h3 h10 _x29 _x15 h1 _x25 h0
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c16243 h t _x20 h9 _x27 h12 h8 _x17 h4 h3 h6 h2 h1 _x25 h0
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p false 3 6 := fun t => c16244 h t h13 _x20 _x27 h7 h4 _x29 _x15 _x14 _x25 _x1
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : ¬ p true 3 4 := fun t => c185 h h12 h0 h4 h16 t h8
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h19 : ¬ p false 2 3 := fun t => c16245 h t h18 h15 h14 _x20 _x17 _x11 h3 h5 _x1
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h21 : ¬ p true 0 5 := fun t => c303 h t h0 h4 h16 h20 h1
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  have h23 : ¬ p true 0 3 := fun t => c16246 h t h20 h16 h9 h12 h8 h4 h1 _x25 h0
  have h24 : ¬ p false 0 6 := fun t => c610 h t h22 h3 h6 h18 _x20
  have h25 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h23)
  have h26 : p false 5 6 := Classical.byContradiction (fun t => c1570 h h11 h19 h7 _x14 h24 _x11 h15 t)
  exact c556 h h5 h25 h6 h3 h26 _x20
theorem c16248 (_x24 : p true 0 3) (_x5 : p false 0 5) (_x41 : p true 4 6) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 3 4 := fun t => c181 h _x24 _x22 _x32 _x36 _x34 t
  have h2 : ¬ p true 2 3 := fun t => c187 h _x24 _x22 _x32 _x41 _x34 t
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  exact c140 h _x5 _x4 h3 h4 h0 _x10
theorem c16249 (_x27 : p true 0 6) (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 1 2 := fun t => c16177 h t _x29 _x15 _x14 _x25 _x1
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c16236 h t _x29 _x15 _x14 _x25 _x1)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 2 4 := fun t => c16238 h t _x17 _x11 h4 h6 _x15 h2 h5 _x1
  have h8 : ¬ p false 0 2 := fun t => c16240 h t h7 _x17 _x11 h4 h3 _x29 _x15 h2 _x25 h1
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h13 : ¬ p false 4 6 := fun t => c16247 h t _x27 _x17 _x11 _x29 _x15 _x14 _x25 _x1
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : ¬ p true 4 5 := fun t => c425 h h9 h1 h11 h14 t h2
  have h16 : ¬ p true 0 5 := fun t => c423 h t h1 h11 h14 h10 h2
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h19 : ¬ p true 0 3 := fun t => c16248 h t h18 h14 h10 h11 h4 h12 h5 h1
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h21 : ¬ p false 2 3 := fun t => c116 h h5 h20 t h0 h4 h17
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h23 : ¬ p true 3 4 := fun t => c189 h h9 h1 h11 h14 t h22
  have h24 : ¬ p true 1 4 := fun t => c14455 h h15 h1 _x29 h2 h14 h16 h5 h18 t h19 h4 _x27 h23
  have h25 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h24)
  have h26 : ¬ p false 3 6 := fun t => c16167 h t h25 h21 h18 h7 _x11 h17 h4 h8 h6 _x14 h5
  have h27 : p false 0 6 := Classical.byContradiction (fun t => c1571 h h8 h21 h7 _x14 t _x11 h26 h13)
  have h28 : p false 5 6 := Classical.byContradiction (fun t => c1567 h h8 h21 h7 _x14 _x11 h26 h13 t)
  exact c586 h h27 h5 h25 h6 _x17 h28
theorem c16252 (_x5 : p false 0 5) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p false 3 6 := fun t => c608 h _x5 _x4 _x20 t _x8 _x10
  have h1 : ¬ p false 3 4 := fun t => c610 h _x6 _x5 _x10 _x8 t _x20
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  exact c185 h _x23 _x22 _x32 h2 h3 _x34
theorem c16253 (_x20 : p false 4 6) (_x6 : p false 0 6) (_x2 : ¬ p false 0 2) (_x34 : p true 2 4) (_x11 : ¬ p false 1 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p false 0 5 := fun t => c16252 h t _x20 _x6 h0 _x34 h1 _x10 _x8 _x4 h3
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : ¬ p true 4 5 := fun t => c419 h h5 h3 h1 h2 _x34 t
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c602 h _x6 _x4 h7 _x10 _x8 t
  have h9 : ¬ p false 0 3 := fun t => c554 h _x6 t _x8 _x10 h7 _x20
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c1130 h _x1 _x2 h9 h4 _x11 _x15 h8 t)
  have h12 : ¬ p true 3 4 := fun t => c185 h h0 h3 h1 h10 t _x34
  have h13 : ¬ p false 3 4 := fun t => c594 h _x6 _x4 t _x8 _x10 h11
  exact c16 h h13 h12
theorem c16254 (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c16236 h t _x29 _x15 _x14 _x25 _x1)
  have h3 : ¬ p true 1 2 := fun t => c16177 h t _x29 _x15 _x14 _x25 _x1
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 2 4 := fun t => c16238 h t _x17 _x11 h2 h4 _x15 h6 h7 _x1
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p false 0 2 := fun t => c16240 h t h9 _x17 _x11 h2 h3 _x29 _x15 h6 _x25 h8
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 0 6 := fun t => c16249 h t _x17 _x11 _x29 _x15 _x14 _x25 _x1
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c16253 h t h14 h11 h10 _x11 h2 h4 _x15 h7 _x1
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h17 : ¬ p true 4 5 := fun t => c425 h h12 h8 h1 h16 t h6
  have h18 : ¬ p true 0 5 := fun t => c423 h t h8 h1 h16 h10 h6
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h21 : ¬ p false 3 6 := fun t => c602 h h14 h7 h19 h2 h4 t
  have h22 : ¬ p true 0 3 := fun t => c16248 h t h20 h16 h10 h1 h2 h5 h7 h8
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  have h24 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h22)
  have h25 : ¬ p true 3 4 := fun t => c185 h h12 h8 h1 h23 t h10
  have h26 : ¬ p false 2 3 := fun t => c116 h h7 h24 t h0 h2 h19
  have h27 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h25)
  have h28 : p false 5 6 := Classical.byContradiction (fun t => c1567 h h11 h26 h9 _x14 _x11 h21 h15 t)
  exact c594 h h14 h7 h27 h4 h2 h28
theorem c16255 (_x2 : p false 0 2) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x13 : p false 2 4) (_x17 : ¬ p false 3 5) (_x11 : ¬ p false 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p true 0 3 := fun t => c301 h t _x22 h2 h3 h4 h5
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : ¬ p false 0 6 := fun t => c226 h t h7 h1 h0 _x13 _x20
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : ¬ p false 4 5 := fun t => c96 h h7 _x2 _x13 t _x10 h1
  have h11 : ¬ p false 3 6 := fun t => c192 h h9 _x2 h0 h1 t _x20
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c1871 h t _x14 _x17 h10 h8 _x11 _x15 h11)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h15 : ¬ p true 1 4 := fun t => c399 h _x27 _x22 t h12 h4 h3
  have h16 : ¬ p false 2 3 := fun t => c136 h h13 h9 _x13 t h1 _x10
  have h17 : ¬ p false 3 4 := fun t => c94 h h13 _x2 _x13 t h1 _x10
  have h18 : ¬ p true 0 2 := fun t => c305 h t _x22 h2 h14 h5 h4
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h21 : ¬ p true 1 5 := fun t => c287 h _x27 _x22 t h4 h19 h14
  have h22 : ¬ p true 0 5 := fun t => c741 h _x27 t h12 h20 h19 h3
  exact c911 h h18 h6 _x25 h22 _x28 _x29 h15 h21
theorem c16256 (_x20 : p false 4 6) (_x27 : p true 0 6) (_x13 : p false 2 4) (_x17 : ¬ p false 3 5) (_x11 : ¬ p false 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 0 3 := fun t => c301 h t _x22 h1 h2 h3 h4
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : ¬ p false 5 6 := fun t => c556 h h8 h6 h7 _x10 t _x20
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p false 0 2 := fun t => c16255 h t _x20 _x27 _x13 _x17 _x11 _x10 _x28 _x29 _x15 _x14 _x25 _x22
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 2 3 := fun t => c309 h h12 _x22 h1 h10 h4 t
  have h14 : ¬ p true 3 6 := fun t => c305 h h12 _x22 h1 t h4 h3
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h16 : ¬ p false 4 5 := fun t => c116 h h8 h6 h15 h0 _x10 t
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h18 : ¬ p true 1 4 := fun t => c399 h _x27 _x22 t h17 h3 h2
  have h19 : ¬ p true 2 4 := fun t => c429 h h12 _x22 h1 h10 h17 t
  have h20 : ¬ p true 4 6 := fun t => c425 h h12 _x22 h1 t h17 h3
  exact c13518 h h14 h5 h18 h10 _x25 h20 h19 h12 _x22 h1 _x29
theorem c16257 (_x5 : p false 0 5) (_x23 : ¬ p true 0 2) (_x30 : ¬ p true 1 4) (_x2 : p false 0 2) (_x27 : p true 0 6) (_x13 : p false 2 4) (_x24 : ¬ p true 0 3) (_x38 : p true 3 5) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 4 5 := fun t => c96 h h0 _x2 _x13 t _x10 h1
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p false 2 3 := fun t => c136 h _x5 h4 _x13 t h1 _x10
  have h6 : ¬ p false 3 4 := fun t => c94 h _x5 _x2 _x13 t h1 _x10
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h9 : ¬ p true 1 5 := fun t => c291 h _x27 _x22 t _x38 h7 _x36
  have h10 : ¬ p true 0 5 := fun t => c741 h _x27 t h3 h8 h7 _x36
  exact c911 h _x23 _x24 _x25 h10 _x28 _x29 _x30 h9
theorem c16258 (_x2 : p false 0 2) (_x27 : p true 0 6) (_x13 : p false 2 4) (_x17 : ¬ p false 3 5) (_x11 : ¬ p false 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c16256 h t _x27 _x13 _x17 _x11 _x10 _x28 _x29 _x15 _x14 _x25 _x22
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p true 0 3 := fun t => c301 h t _x22 h3 h4 h5 h6
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : ¬ p false 4 5 := fun t => c96 h h8 _x2 _x13 t _x10 h9
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : ¬ p true 1 4 := fun t => c399 h _x27 _x22 t h12 h5 h4
  have h14 : ¬ p true 0 2 := fun t => c425 h t _x22 h3 h2 h12 h5
  have h15 : ¬ p false 0 5 := fun t => c16257 h t h14 h13 _x2 _x27 _x13 h7 h6 _x10 _x28 _x29 h4 _x25 _x22
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c1867 h h15 _x14 _x17 h11 _x11 _x15 t h1)
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c1870 h h15 _x14 _x17 h11 t _x11 _x15 h1)
  exact c254 h h17 h10 _x13 h0 h9 h16
theorem c16259 (_x27 : p true 0 6) (_x13 : p false 2 4) (_x17 : ¬ p false 3 5) (_x11 : ¬ p false 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 0 3 := fun t => c301 h t _x22 h1 h2 h3 h4
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : ¬ p false 4 6 := fun t => c16256 h t _x27 _x13 _x17 _x11 _x10 _x28 _x29 _x15 _x14 _x25 _x22
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p false 0 2 := fun t => c16258 h t _x27 _x13 _x17 _x11 _x10 _x28 _x29 _x15 _x14 _x25 _x22
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 3 6 := fun t => c305 h h12 _x22 h1 t h4 h3
  have h14 : ¬ p true 4 5 := fun t => c425 h h12 _x22 h1 h10 t h3
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h17 : ¬ p false 5 6 := fun t => c760 h h7 h0 _x13 h16 t h15
  have h18 : ¬ p false 2 3 := fun t => c116 h h8 h6 t h0 _x10 h16
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  exact c309 h h12 _x22 h1 h19 h4 h20
theorem c16260 (_x13 : p false 2 4) (_x17 : ¬ p false 3 5) (_x11 : ¬ p false 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 0 3 := fun t => c301 h t _x22 h1 h2 h3 h4
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : ¬ p true 0 6 := fun t => c16259 h t _x13 _x17 _x11 _x10 _x28 _x29 _x15 _x14 _x25 _x22
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : ¬ p false 3 6 := fun t => c254 h h10 h8 _x13 h0 h7 t
  have h12 : ¬ p false 5 6 := fun t => c474 h h10 h8 _x13 h0 _x10 t
  have h13 : ¬ p false 4 6 := fun t => c226 h h10 h6 h7 h0 _x13 t
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h17 : ¬ p true 0 2 := fun t => c305 h t _x22 h1 h14 h4 h3
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h19 : ¬ p false 4 5 := fun t => c96 h h6 h18 _x13 t _x10 h7
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h19 t)
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c1867 h t _x14 _x17 h19 _x11 _x15 h11 h13)
  have h22 : ¬ p true 3 4 := fun t => c2332 h t h4 h15 h16 h20 h14
  have h23 : ¬ p false 3 4 := fun t => c94 h h21 h18 _x13 t h7 _x10
  exact c16 h h23 h22
theorem c16261 (_x2 : p false 0 2) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x32 : p true 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p true 0 3 := fun t => c301 h t _x22 _x32 _x36 _x35 _x38
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : ¬ p false 5 6 := fun t => c556 h h2 h4 h1 _x10 t _x20
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p true 1 4 := fun t => c395 h _x27 _x22 t _x34 _x35 h6
  have h8 : ¬ p true 1 5 := fun t => c16242 h t _x27 _x34 _x32 _x10 _x29 _x36 _x35 _x25 _x22
  have h9 : ¬ p false 3 6 := fun t => c192 h h2 _x2 h0 h1 t _x20
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 0 2 := fun t => c305 h t _x22 _x32 h10 _x38 _x35
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c911 h h11 h3 _x25 t _x28 _x29 h7 h8)
  have h13 : ¬ p true 4 5 := fun t => c419 h h12 _x22 _x32 _x36 _x34 t
  have h14 : ¬ p true 3 4 := fun t => c737 h _x27 h12 _x38 t _x34 _x36
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  exact c80 h h4 _x2 h0 _x10 h15 h16
theorem c16262 (_x20 : p false 4 6) (_x27 : p true 0 6) (_x11 : ¬ p false 1 6) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p true 1 2 := fun t => c16177 h t _x29 _x15 _x14 _x25 _x1
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c16236 h t _x29 _x15 _x14 _x25 _x1)
  have h3 : ¬ p false 3 5 := fun t => c16254 h t _x11 _x29 _x15 _x14 _x25 _x1
  have h4 : ¬ p false 2 4 := fun t => c16260 h t h3 _x11 h2 h1 _x29 _x15 _x14 _x25 h0
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h10 : ¬ p true 0 3 := fun t => c301 h t h0 h6 h7 h8 h9
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h14 : ¬ p false 5 6 := fun t => c556 h h13 h11 h12 h2 t _x20
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p false 0 2 := fun t => c16261 h t _x20 _x27 h5 h9 h6 h2 h1 _x29 h7 h8 _x25 h0
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h18 : ¬ p true 3 6 := fun t => c305 h h17 h0 h6 t h9 h8
  have h19 : ¬ p true 4 5 := fun t => c429 h h17 h0 h6 h15 t h5
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  exact c16244 h h20 h19 _x20 _x27 h4 h6 _x29 _x15 _x14 _x25 _x1
theorem c16263 (_x40 : p true 4 5) (_x26 : ¬ p true 0 5) (_x41 : p true 4 6) (_x31 : ¬ p true 1 5) (_x27 : p true 0 6) (_x24 : ¬ p true 0 3) (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 1 4 := fun t => c399 h _x27 _x22 t _x40 _x35 _x36
  have h1 : ¬ p true 0 2 := fun t => c425 h t _x22 _x32 _x41 _x40 _x35
  exact c911 h h1 _x24 _x25 _x26 _x28 _x29 h0 _x31
theorem c16264 (_x2 : p false 0 2) (_x19 : p false 4 5) (_x26 : ¬ p true 0 5) (_x41 : p true 4 6) (_x31 : ¬ p true 1 5) (_x27 : p true 0 6) (_x24 : ¬ p true 0 3) (_x32 : p true 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p false 3 4 := fun t => c80 h h1 _x2 h0 _x10 _x19 t
  have h5 : ¬ p false 2 3 := fun t => c84 h h3 _x2 t h2 _x10 _x19
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h8 : ¬ p true 1 4 := fun t => c171 h _x27 _x22 t h6 h7 _x36
  have h9 : ¬ p true 0 2 := fun t => c189 h t _x22 _x32 _x41 h6 h7
  exact c911 h h9 _x24 _x25 _x26 _x28 _x29 h8 _x31
theorem c16265 (_x27 : p true 0 6) (_x11 : ¬ p false 1 6) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 1 2 := fun t => c16177 h t _x29 _x15 _x14 _x25 _x1
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c16236 h t _x29 _x15 _x14 _x25 _x1)
  have h4 : ¬ p false 3 5 := fun t => c16254 h t _x11 _x29 _x15 _x14 _x25 _x1
  have h5 : ¬ p false 2 4 := fun t => c16260 h t h4 _x11 h3 h2 _x29 _x15 _x14 _x25 h1
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h11 : ¬ p true 0 3 := fun t => c301 h t h1 h7 h8 h9 h10
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h14 : ¬ p true 1 5 := fun t => c16242 h t _x27 h6 h7 h3 _x29 h8 h9 _x25 h1
  have h15 : ¬ p false 4 6 := fun t => c16262 h t _x27 _x11 _x29 _x15 _x14 _x25 _x1
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h17 : ¬ p true 0 5 := fun t => c423 h t h1 h7 h16 h6 h9
  have h18 : ¬ p true 4 5 := fun t => c16263 h t h17 h16 h14 _x27 h11 h7 h2 _x29 h8 h9 _x25 h1
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h20 : ¬ p false 0 2 := fun t => c16264 h t h19 h17 h16 h14 _x27 h11 h7 h3 h2 _x29 h8 _x25 h1
  have h21 : ¬ p false 2 3 := fun t => c116 h h13 h12 t h0 h3 h19
  have h22 : p true 0 2 := Classical.byContradiction (fun t => c2 h h20 t)
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h24 : ¬ p true 3 6 := fun t => c305 h h22 h1 h7 t h10 h9
  have h25 : ¬ p true 3 4 := fun t => c647 h _x27 h22 h9 h10 t h16
  have h26 : ¬ p true 5 6 := fun t => c309 h h22 h1 h7 t h10 h23
  exact c1699 h h11 _x29 h25 h24 h17 h14 h18 h26
theorem c16266 (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x11 : ¬ p false 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : ¬ p true 0 3 := fun t => c301 h t h2 h3 h4 _x35 _x38
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p false 5 6 := fun t => c556 h _x4 h6 h7 _x10 t _x20
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c16253 h _x20 h1 t _x34 _x11 _x10 h7 _x15 _x4 _x1)
  have h10 : ¬ p false 4 5 := fun t => c554 h h1 h6 h7 _x10 t _x20
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h12 : ¬ p false 3 6 := fun t => c192 h _x4 h9 h0 h7 t _x20
  have h13 : ¬ p true 1 5 := fun t => c16197 h h9 _x20 h1 h3 t h7 h4 _x35 _x4 h2
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h16 : ¬ p true 0 5 := fun t => c419 h t h2 h3 h4 _x34 h14
  have h17 : ¬ p true 0 2 := fun t => c429 h t h2 h3 h11 h14 _x34
  have h18 : ¬ p true 1 4 := fun t => c831 h h3 t _x34 _x35 _x38 h15
  exact c901 h h17 h5 h16 _x27 _x28 _x29 h18 h13
theorem c16267 (_x31 : p true 1 5) (_x5 : p false 0 5) (_x41 : p true 4 6) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x32 : p true 1 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 2 3 := fun t => c855 h _x32 _x31 _x38 t _x34 _x41
  have h2 : ¬ p true 3 4 := fun t => c857 h _x32 _x31 _x38 t _x34 _x36
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  exact c140 h _x5 _x4 h4 h3 h0 _x10
theorem c16268 (_x11 : ¬ p false 1 6) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c16236 h t _x29 _x15 _x14 _x25 _x1)
  have h1 : ¬ p true 1 2 := fun t => c16177 h t _x29 _x15 _x14 _x25 _x1
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h8 : ¬ p false 3 5 := fun t => c16254 h t _x11 _x29 _x15 _x14 _x25 _x1
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : ¬ p true 0 3 := fun t => c301 h t h6 h7 h3 h4 h9
  have h11 : ¬ p false 2 4 := fun t => c16260 h t h8 _x11 h0 h1 _x29 _x15 _x14 _x25 h6
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p true 0 6 := fun t => c16265 h t _x11 _x29 _x15 _x14 _x25 _x1
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c16266 h t h13 h12 h9 _x11 h0 h1 _x29 _x15 h4 h5 _x1
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h17 : ¬ p true 0 5 := fun t => c423 h t h6 h7 h16 h12 h4
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h19 : ¬ p true 1 5 := fun t => c16267 h t h18 h16 h12 h9 h7 h0 h3 h5
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c891 h h10 _x25 h17 h13 h1 _x29 t h19)
  have h21 : ¬ p true 3 6 := fun t => c831 h h7 h20 h12 h4 h9 t
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h21)
  have h23 : ¬ p false 4 5 := fun t => c602 h h14 h5 t h0 h2 h22
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c19 h h23 t)
  have h25 : ¬ p true 0 2 := fun t => c425 h t h6 h7 h16 h24 h4
  exact c3064 h _x25 h25 h9 h7 h3 h24 h12 h16 h4 h20
theorem c16269 (_x40 : p true 4 5) (_x32 : ¬ p true 1 6) (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x24 : p true 0 3) (_x26 : p true 0 5) (_x27 : p true 0 6) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) : False := by
  have h0 : ¬ p true 2 4 := fun t => c699 h _x26 _x24 _x39 _x36 t _x40
  have h1 : ¬ p true 3 4 := fun t => c687 h _x27 _x24 t _x40 _x35 _x36
  have h2 : ¬ p true 4 6 := fun t => c675 h _x27 _x24 _x33 _x35 _x40 t
  exact c1290 h _x28 _x29 _x31 _x32 _x25 h0 h1 h2
theorem c16270 (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x32 : ¬ p true 1 6) (_x31 : ¬ p true 1 5) (_x24 : p true 0 3) (_x26 : p true 0 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c1289 h _x28 _x29 _x31 _x32 _x25 _x34 _x40 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c1291 h _x28 _x29 _x31 _x32 _x25 _x34 t _x40)
  exact c689 h _x26 _x24 h1 h0 _x36 _x35
theorem c16271 (_x32 : ¬ p true 1 6) (_x31 : ¬ p true 1 5) (_x25 : ¬ p true 0 4) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x24 : p true 0 3) (_x26 : p true 0 5) (_x27 : p true 0 6) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : ¬ p true 4 5 := fun t => c16269 h t _x32 _x31 _x33 _x39 _x24 _x26 _x27 _x28 _x29 _x36 _x35 _x25
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c16270 h t h0 _x32 _x31 _x24 _x26 _x28 _x29 _x36 _x35 _x25)
  have h2 : ¬ p true 4 6 := fun t => c703 h _x26 _x24 _x39 t h1 _x35
  have h3 : ¬ p true 3 4 := fun t => c733 h _x27 _x26 _x35 h1 t _x39
  exact c1288 h _x28 _x29 _x31 _x32 _x25 h3 h0 h2
theorem c16272 (_x17 : p false 3 5) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 0 5 := fun t => c134 h t h2 _x13 h0 h1 _x17
  have h4 : ¬ p false 0 3 := fun t => c126 h h2 t _x17 _x10 h0 _x13
  have h5 : ¬ p false 3 6 := fun t => c762 h _x10 h0 _x13 _x20 t _x17
  have h6 : ¬ p false 2 3 := fun t => c854 h _x11 _x10 _x17 t _x13 _x20
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h11 : ¬ p true 1 5 := fun t => c289 h h8 _x22 t _x35 _x36 h9
  have h12 : ¬ p true 1 6 := fun t => c303 h h7 _x22 t h9 h10 _x35
  exact c16271 h h12 h11 _x25 h10 h9 h8 h7 _x27 _x28 _x29 _x36 _x35
theorem c16273 (_x32 : p true 1 6) (_x38 : p true 3 5) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x11 : p false 1 6) (_x8 : p false 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 3 := fun t => c301 h t _x22 _x32 _x36 _x35 _x38
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : ¬ p false 3 6 := fun t => c246 h _x4 h2 t _x11 h0 _x13
  have h4 : ¬ p false 0 2 := fun t => c216 h h2 t _x13 _x20 _x11 _x8
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  exact c305 h h6 _x22 _x32 h5 _x38 _x35
theorem c16274 (_x2 : p false 0 2) (_x24 : p true 0 3) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 3 5 := fun t => c16272 h t _x20 _x13 _x27 _x11 _x10 _x28 _x29 _x36 _x35 _x25 _x22
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : ¬ p true 1 6 := fun t => c16273 h t h4 _x20 _x13 _x11 h2 _x36 _x35 h1 _x22
  have h6 : ¬ p false 3 6 := fun t => c192 h h1 _x2 h0 h2 t _x20
  have h7 : ¬ p false 2 3 := fun t => c204 h h1 _x2 t h2 _x11 _x20
  have h8 : ¬ p false 0 5 := fun t => c448 h t _x2 _x13 _x20 _x11 _x10
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h12 : ¬ p true 1 5 := fun t => c289 h _x24 _x22 t _x35 _x36 h9
  exact c16271 h h5 h12 _x25 h10 h9 _x24 h11 _x27 _x28 _x29 _x36 _x35
end A5.SevenCert
