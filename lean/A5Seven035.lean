import A5Seven034
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c7905 (_x40 : p true 4 5) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c7897 h t _x28 _x29 _x9 _x17)
  have h1 : ¬ p false 2 3 := fun t => c7891 h t _x28 _x29 _x9 _x17
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c7870 h t _x28 _x29 _x9 _x17)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p true 2 6 := fun t => c781 h h6 _x28 t h3 h7 _x40
  have h9 : ¬ p true 5 6 := fun t => c753 h h6 _x28 h2 h3 t _x40
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c7901 h t _x40 _x28 _x29 _x9 _x17)
  have h13 : ¬ p true 0 2 := fun t => c57 h t h12 h6 _x40 h7 h2
  have h14 : ¬ p true 0 4 := fun t => c25 h t h12 _x28 h2 h7 _x40
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h17 : ¬ p false 0 1 := fun t => c4881 h h16 h4 t h15
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c7902 h t _x40 _x28 _x29 _x9 _x17)
  have h19 : ¬ p false 1 3 := fun t => c216 h h4 h15 h5 h0 h18 t
  have h20 : ¬ p false 1 5 := fun t => c7903 h t h19 h18 h17 h16 h15 h11 h10 h0 _x29 _x9 _x17
  have h21 : ¬ p false 3 4 := fun t => c7904 h t _x40 _x28 _x29 _x9 _x17
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c16 h h21 t)
  have h23 : ¬ p true 0 5 := fun t => c23 h t h12 _x28 h2 h22 _x40
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h23)
  have h25 : ¬ p false 1 2 := fun t => c476 h h24 h16 h5 t h18 h11
  have h26 : p false 3 6 := Classical.byContradiction (fun t => c1232 h h17 h25 _x9 h20 h1 h21 _x17 t)
  have h27 : ¬ p false 2 5 := fun t => c704 h h16 h4 h26 h11 t h5
  have h28 : p true 2 5 := Classical.byContradiction (fun t => c14 h h27 t)
  have h29 : ¬ p true 1 6 := fun t => c843 h t h6 _x40 h28 h2 h3
  have h30 : ¬ p true 0 3 := fun t => c55 h t h12 h6 _x40 h28 h2
  exact c7477 h h29 h13 h30 h14 h23 h28 _x40 h9 _x28 _x29 h6 h7
theorem c7906 (_x5 : p false 0 5) (_x4 : p false 0 4) (_x11 : p false 1 6) (_x1 : ¬ p false 0 1) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 4 5 := fun t => c7905 h t _x28 _x29 _x9 _x17
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 4 6 := fun t => c7893 h h1 h0 t _x28 _x29 _x9 _x17
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c7897 h t _x28 _x29 _x9 _x17)
  have h5 : ¬ p false 2 3 := fun t => c7891 h t _x28 _x29 _x9 _x17
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c7870 h t _x28 _x29 _x9 _x17)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h9 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h14 : ¬ p false 1 2 := fun t => c476 h _x5 _x4 h10 t _x11 _x21
  have h15 : ¬ p false 2 6 := fun t => c7546 h t _x11 h8 _x4 h3 _x21 _x5 h5 h10 _x9 _x17
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h17 : ¬ p true 0 5 := fun t => c271 h t h1 _x28 h16 h7 h13
  have h18 : ¬ p true 0 2 := fun t => c7547 h h7 h16 _x11 h8 h3 h1 t h11 h12 h13
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h18)
  have h20 : ¬ p false 1 5 := fun t => c446 h h11 h19 h10 h3 t _x11
  have h21 : ¬ p false 3 6 := fun t => c640 h h8 h19 h10 h3 _x21 t
  have h22 : p true 1 5 := Classical.byContradiction (fun t => c10 h h20 t)
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c1232 h _x1 h14 _x9 h20 h5 t _x17 h21)
  have h24 : ¬ p true 0 6 := fun t => c291 h t h1 h22 h13 h6 h16
  have h25 : ¬ p false 2 5 := fun t => c656 h h8 h19 t _x21 h4 h23
  have h26 : p true 2 5 := Classical.byContradiction (fun t => c14 h h25 t)
  have h27 : ¬ p true 0 3 := fun t => c289 h t h1 h22 h26 h16 h7
  have h28 : ¬ p true 3 4 := fun t => c841 h h22 h12 t h7 h16 h26
  exact c1037 h h18 h27 h17 h24 h9 h28 h0 h2
theorem c7907 (_x2 : p false 0 2) (_x4 : p false 0 4) (_x11 : p false 1 6) (_x1 : ¬ p false 0 1) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c7870 h t _x28 _x29 _x9 _x17)
  have h3 : ¬ p false 0 5 := fun t => c7906 h t _x4 _x11 _x1 _x21 _x28 _x29 _x9 _x17
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : ¬ p true 2 6 := fun t => c271 h h4 h0 _x28 t h2 h1
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : ¬ p true 4 5 := fun t => c7905 h t _x28 _x29 _x9 _x17
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c7897 h t _x28 _x29 _x9 _x17)
  have h10 : ¬ p false 2 3 := fun t => c7891 h t _x28 _x29 _x9 _x17
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h14 : ¬ p false 1 5 := fun t => c446 h h13 _x2 h12 h8 t _x11
  have h15 : ¬ p false 3 6 := fun t => c640 h h11 _x2 h12 h8 _x21 t
  have h16 : ¬ p false 1 2 := fun t => c440 h _x4 _x2 t _x11 _x21 h8
  have h17 : ¬ p false 3 4 := fun t => c6891 h h13 h8 _x17 h11 h3 _x4 _x2 h9 h6 _x1 t
  exact c1232 h _x1 h16 _x9 h14 h10 h17 _x17 h15
theorem c7908 (_x4 : p false 0 4) (_x11 : p false 1 6) (_x1 : ¬ p false 0 1) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p true 4 5 := fun t => c7905 h t _x28 _x29 _x9 _x17
  have h2 : ¬ p false 2 3 := fun t => c7891 h t _x28 _x29 _x9 _x17
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c7870 h t _x28 _x29 _x9 _x17)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h6 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : ¬ p false 0 5 := fun t => c7906 h t _x4 _x11 _x1 _x21 _x28 _x29 _x9 _x17
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : ¬ p true 0 4 := fun t => c131 h h12 t h9 _x28 h3 h10
  have h14 : ¬ p true 2 6 := fun t => c271 h h12 h0 _x28 t h4 h10
  have h15 : ¬ p true 5 6 := fun t => c265 h h12 h0 _x28 h3 h4 t
  have h16 : ¬ p false 0 2 := fun t => c7907 h t _x4 _x11 _x1 _x21 _x28 _x29 _x9 _x17
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h18 : ¬ p true 3 4 := fun t => c75 h h12 h17 _x28 h9 t h10
  have h19 : ¬ p true 1 6 := fun t => c319 h h12 h17 _x28 t h4 h10
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  have h21 : p true 0 6 := Classical.byContradiction (fun t => c1845 h h13 h6 h18 h1 t h19 h14 h15)
  have h22 : ¬ p false 2 5 := fun t => c682 h h8 h5 h20 h7 t _x21
  have h23 : ¬ p true 2 5 := fun t => c267 h h21 h0 _x28 t h10 h4
  exact c14 h h22 h23
theorem c7909 (_x23 : p true 0 2) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 6 := fun t => c223 h _x25 _x23 t _x39 _x29 _x30
  have h1 : ¬ p true 1 6 := fun t => c209 h _x25 _x23 _x33 _x39 t _x30
  have h2 : ¬ p true 1 5 := fun t => c89 h _x25 _x23 _x33 _x38 t _x30
  have h3 : ¬ p true 2 5 := fun t => c103 h _x25 _x23 t _x38 _x29 _x30
  exact c1905 h _x26 h2 h3 _x40 _x27 h1 h0 _x41
theorem c7910 (_x11 : p false 1 6) (_x1 : ¬ p false 0 1) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 4 5 := fun t => c7905 h t _x28 _x29 _x9 _x17
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 4 6 := fun t => c7893 h h1 h0 t _x28 _x29 _x9 _x17
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c7897 h t _x28 _x29 _x9 _x17)
  have h5 : ¬ p false 2 3 := fun t => c7891 h t _x28 _x29 _x9 _x17
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c7870 h t _x28 _x29 _x9 _x17)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h9 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h14 : ¬ p false 0 4 := fun t => c7908 h t _x11 _x1 _x21 _x28 _x29 _x9 _x17
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h16 : ¬ p true 0 5 := fun t => c131 h t h15 h12 _x28 h6 h13
  have h17 : ¬ p true 0 6 := fun t => c251 h t h15 h12 _x28 h6 h7
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h19 : ¬ p false 1 2 := fun t => c500 h h11 h18 h3 h10 t _x11
  have h20 : ¬ p true 0 2 := fun t => c7909 h t h17 h16 h15 h2 h0 h6 h7 _x29 h12 h13
  have h21 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h20)
  have h22 : ¬ p false 1 5 := fun t => c446 h h11 h21 h10 h3 t _x11
  have h23 : ¬ p false 3 6 := fun t => c640 h h8 h21 h10 h3 _x21 t
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c10 h h22 t)
  have h25 : p false 3 4 := Classical.byContradiction (fun t => c1232 h _x1 h19 _x9 h22 h5 t _x17 h23)
  have h26 : ¬ p false 2 5 := fun t => c656 h h8 h21 t _x21 h4 h25
  have h27 : ¬ p false 2 6 := fun t => c684 h h18 h8 h25 h10 t _x21
  have h28 : p true 2 5 := Classical.byContradiction (fun t => c14 h h26 t)
  have h29 : p true 2 6 := Classical.byContradiction (fun t => c15 h h27 t)
  have h30 : ¬ p true 0 3 := fun t => c289 h t h1 h24 h28 h29 h7
  have h31 : ¬ p true 3 4 := fun t => c841 h h24 h12 t h7 h29 h28
  exact c1037 h h20 h30 h16 h17 h9 h31 h0 h2
theorem c7911 (_x36 : p true 2 6) (_x23 : ¬ p true 0 2) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x41 : ¬ p true 4 6) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x30 : p true 1 4) : False := by
  have h0 : ¬ p true 3 4 := fun t => c151 h _x25 _x22 _x28 _x36 _x39 t
  have h1 : ¬ p true 0 3 := fun t => c249 h _x25 t _x39 _x36 _x28 _x30
  exact c1037 h _x23 h1 _x26 _x27 _x34 h0 _x40 _x41
theorem c7912 (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c7910 h t _x1 _x21 _x28 _x29 _x9 _x17
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h2 : ¬ p true 4 5 := fun t => c7905 h t _x28 _x29 _x9 _x17
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 4 6 := fun t => c7893 h h3 h2 t _x28 _x29 _x9 _x17
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c7897 h t _x28 _x29 _x9 _x17)
  have h7 : ¬ p false 2 3 := fun t => c7891 h t _x28 _x29 _x9 _x17
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c7870 h t _x28 _x29 _x9 _x17)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h11 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h16 : ¬ p true 0 5 := fun t => c131 h t _x25 h14 _x28 h8 h15
  have h17 : ¬ p true 0 6 := fun t => c251 h t _x25 h14 _x28 h8 h9
  have h18 : ¬ p true 0 2 := fun t => c209 h _x25 t h8 h9 h1 h14
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h18)
  have h21 : ¬ p false 3 6 := fun t => c640 h h10 h20 h12 h5 _x21 t
  have h22 : ¬ p true 2 6 := fun t => c7911 h t h18 h17 h16 _x25 h4 h3 h2 h9 h11 _x28 h14
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h22)
  have h24 : ¬ p false 3 4 := fun t => c684 h h19 h10 t h12 h23 _x21
  have h25 : p false 1 5 := Classical.byContradiction (fun t => c1217 h _x1 _x9 t h0 h7 h24 _x17 h21)
  have h26 : p false 1 2 := Classical.byContradiction (fun t => c1227 h _x1 t _x9 h0 h7 h24 _x17 h21)
  exact c434 h h13 h20 h26 h25 h5 h6
theorem c7913 (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x4 : p false 0 4) (_x11 : ¬ p false 1 6) (_x1 : ¬ p false 0 1) (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c1217 h _x1 _x9 t _x11 _x12 _x16 _x17 _x18)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c1227 h _x1 t _x9 _x11 _x12 _x16 _x17 _x18)
  exact c474 h h1 _x4 h0 h3 h2 _x21
theorem c7914 (_x23 : ¬ p true 0 2) (_x1 : ¬ p false 0 1) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c7912 h t _x1 _x21 _x28 _x29 _x9 _x17
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : ¬ p false 1 6 := fun t => c7910 h t _x1 _x21 _x28 _x29 _x9 _x17
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : ¬ p true 4 5 := fun t => c7905 h t _x28 _x29 _x9 _x17
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p true 4 6 := fun t => c7893 h h5 h4 t _x28 _x29 _x9 _x17
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c7897 h t _x28 _x29 _x9 _x17)
  have h9 : ¬ p false 2 3 := fun t => c7891 h t _x28 _x29 _x9 _x17
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c7870 h t _x28 _x29 _x9 _x17)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h13 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h18 : ¬ p false 3 6 := fun t => c640 h h12 h17 h14 h7 _x21 t
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c7913 h t h18 h1 h2 _x1 _x21 h9 _x29 _x9 _x17)
  have h20 : ¬ p false 2 5 := fun t => c656 h h12 h17 t _x21 h8 h19
  have h21 : ¬ p false 2 6 := fun t => c668 h h12 h17 t _x21 h7 h19
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c14 h h20 t)
  have h23 : ¬ p true 0 6 := fun t => c6322 h h12 h5 h15 h4 h20 h10 _x23 h16 t _x29
  have h24 : p true 2 6 := Classical.byContradiction (fun t => c15 h h21 t)
  have h25 : ¬ p true 0 5 := fun t => c303 h t h5 h3 h11 h10 h22
  have h26 : ¬ p true 3 4 := fun t => c839 h h3 h15 t h16 h22 h24
  have h27 : ¬ p true 0 3 := fun t => c301 h t h5 h3 h24 h22 h16
  exact c1037 h _x23 h27 h25 h23 h13 h26 h4 h6
theorem c7915 (_x1 : ¬ p false 0 1) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c7891 h t _x28 _x29 _x9 _x17
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c7870 h t _x28 _x29 _x9 _x17)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p false 1 6 := fun t => c7910 h t _x1 _x21 _x28 _x29 _x9 _x17
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p true 0 4 := fun t => c7912 h t _x1 _x21 _x28 _x29 _x9 _x17
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c7914 h t _x1 _x21 _x28 _x29 _x9 _x17)
  have h12 : ¬ p true 2 5 := fun t => c305 h h11 h6 h8 h1 h5 t
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c682 h h4 h2 t h3 h13 _x21
  have h15 : ¬ p false 3 6 := fun t => c704 h h10 h2 t _x21 h13 h3
  exact c7913 h h14 h15 h10 h7 _x1 _x21 h0 _x29 _x9 _x17
theorem c7916 (_x18 : ¬ p false 3 6) (_x16 : ¬ p false 3 4) (_x11 : ¬ p false 1 6) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c7915 h t _x21 _x28 _x29 _x9 _x17)
  have h2 : ¬ p false 0 2 := fun t => c4881 h _x4 h0 h1 t
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : ¬ p true 4 5 := fun t => c7905 h t _x28 _x29 _x9 _x17
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p false 1 2 := fun t => c382 h h4 h1 t h3 h6 _x21
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c7897 h t _x28 _x29 _x9 _x17)
  have h9 : ¬ p false 2 3 := fun t => c7891 h t _x28 _x29 _x9 _x17
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c1212 h h7 _x9 t _x11 h9 _x16 _x17 _x18)
  have h11 : ¬ p false 1 3 := fun t => c554 h h4 h0 t h10 h6 h8
  have h12 : ¬ p false 2 5 := fun t => c406 h h4 h1 h10 t h3 h8
  have h13 : ¬ p false 2 6 := fun t => c414 h _x4 h1 h10 _x21 t h3
  exact c1422 h h2 h7 h12 h13 h11 _x16 _x17 _x18
theorem c7917 (_x18 : p false 3 6) (_x5 : p false 0 5) (_x11 : ¬ p false 1 6) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x12 : ¬ p false 2 3) (_x3 : p false 0 3) (_x13 : p false 2 4) (_x9 : ¬ p false 1 4) : False := by
  have h0 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h1 : ¬ p false 2 5 := fun t => c704 h _x4 _x3 _x18 _x21 t _x13
  have h2 : ¬ p false 2 6 := fun t => c698 h _x5 _x3 _x18 t _x13 _x19
  have h3 : ¬ p false 1 5 := fun t => c532 h _x3 _x1 t _x19 _x20 _x18
  exact c7549 h h3 h1 h0 _x18 h2 _x11 _x4 _x19 _x21 _x12 _x9
theorem c7918 (_x11 : ¬ p false 1 6) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c7915 h t _x21 _x28 _x29 _x9 _x17)
  have h2 : ¬ p false 0 2 := fun t => c4881 h _x4 h0 h1 t
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : ¬ p true 4 5 := fun t => c7905 h t _x28 _x29 _x9 _x17
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c7897 h t _x28 _x29 _x9 _x17)
  have h7 : ¬ p false 2 3 := fun t => c7891 h t _x28 _x29 _x9 _x17
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c7870 h t _x28 _x29 _x9 _x17)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h13 : ¬ p true 0 5 := fun t => c319 h t h3 _x28 h12 h8 h11
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 3 6 := fun t => c7917 h t h14 _x11 _x4 h1 _x21 h5 h6 h7 h0 h9 _x9
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c7916 h h15 t _x11 _x4 _x21 _x28 _x29 _x9 _x17)
  have h17 : ¬ p false 2 5 := fun t => c682 h h10 h0 h16 h9 t _x21
  have h18 : ¬ p false 1 3 := fun t => c502 h h10 h1 t h16 h5 _x21
  have h19 : ¬ p false 1 5 := fun t => c536 h h0 h1 t _x21 h6 h16
  have h20 : ¬ p false 2 6 := fun t => c684 h h14 h0 h16 h9 t _x21
  exact c1164 h h18 _x9 h19 _x11 h2 h7 h17 h20
theorem c7919 (_x4 : p false 0 4) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : ¬ p true 4 5 := fun t => c7905 h t _x28 _x29 _x9 _x17
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c7915 h t _x21 _x28 _x29 _x9 _x17)
  have h5 : ¬ p false 1 2 := fun t => c382 h h1 h4 t h0 h3 _x21
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c7897 h t _x28 _x29 _x9 _x17)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c7870 h t _x28 _x29 _x9 _x17)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : ¬ p false 0 2 := fun t => c4881 h _x4 h8 h4 t
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c7918 h t _x4 _x21 _x28 _x29 _x9 _x17)
  have h13 : ¬ p false 2 5 := fun t => c426 h _x4 h4 h12 _x21 t h0
  have h14 : ¬ p false 3 4 := fun t => c548 h h8 h4 h12 _x21 h3 t
  have h15 : ¬ p false 1 3 := fun t => c560 h _x4 h8 t h12 _x21 h3
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h18 : ¬ p false 2 6 := fun t => c7895 h h12 t h4 h3 h17 _x21 _x28 h0 h9 h10
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c1422 h h11 h5 h13 h18 h15 h14 _x17 t)
  have h21 : ¬ p true 1 5 := fun t => c841 h t h9 h17 h7 h19 h16
  have h22 : ¬ p false 1 5 := fun t => c532 h h8 h4 t h3 h6 h20
  exact c10 h h22 h21
theorem c7920 (_x11 : p false 1 6) (_x5 : p false 0 5) (_x25 : p true 0 4) (_x1 : p false 0 1) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x39 : p true 3 6) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) : False := by
  have h0 : ¬ p false 0 2 := fun t => c428 h t _x1 _x11 _x21 _x19 _x13
  have h1 : ¬ p false 2 6 := fun t => c418 h _x5 _x1 _x11 t _x13 _x19
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  exact c223 h _x25 h2 h3 _x39 _x29 _x30
theorem c7921 (_x21 : p false 5 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 4 5 := fun t => c7905 h t _x28 _x29 _x9 _x17
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c7897 h t _x28 _x29 _x9 _x17)
  have h3 : ¬ p false 2 3 := fun t => c7891 h t _x28 _x29 _x9 _x17
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c7870 h t _x28 _x29 _x9 _x17)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h7 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c7915 h t _x21 _x28 _x29 _x9 _x17)
  have h13 : ¬ p false 1 2 := fun t => c382 h h9 h12 t h8 h1 _x21
  have h14 : ¬ p false 0 4 := fun t => c7919 h t _x21 _x28 _x29 _x9 _x17
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h16 : ¬ p true 0 5 := fun t => c131 h t h15 h10 _x28 h4 h11
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : ¬ p false 1 6 := fun t => c7920 h t h17 h15 h12 _x21 h1 h5 h8 _x29 h10
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h20 : ¬ p true 0 2 := fun t => c209 h h15 t h4 h5 h19 h10
  have h21 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h20)
  have h22 : ¬ p false 3 6 := fun t => c640 h h6 h21 h8 h1 _x21 t
  have h23 : ¬ p false 1 5 := fun t => c416 h h21 h12 t _x21 h2 h8
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c10 h h23 t)
  have h25 : p false 3 4 := Classical.byContradiction (fun t => c1212 h h13 _x9 h23 h18 h3 t _x17 h22)
  have h26 : ¬ p false 2 5 := fun t => c656 h h6 h21 t _x21 h2 h25
  have h27 : ¬ p false 2 6 := fun t => c668 h h6 h21 t _x21 h1 h25
  have h28 : p true 2 5 := Classical.byContradiction (fun t => c14 h h26 t)
  have h29 : p true 2 6 := Classical.byContradiction (fun t => c15 h h27 t)
  have h30 : ¬ p true 4 6 := fun t => c769 h h10 _x28 h28 h11 h5 t
  have h31 : p true 3 4 := Classical.byContradiction (fun t => c3492 h h24 h30 h28 h0 h4 h5 t h19 _x29 h11 h7 h29)
  exact c839 h h19 h10 h31 h11 h28 h29
theorem c7922 (_x37 : p true 3 4) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x42 : p true 5 6) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x12 : ¬ p false 2 3) (_x39 : p true 3 6) (_x3 : p false 0 3) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 2 6 := fun t => c787 h h0 _x28 t _x42 h1 _x37
  have h3 : ¬ p true 2 5 := fun t => c775 h h0 _x28 t _x42 _x39 _x37
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h6 : ¬ p false 1 5 := fun t => c412 h _x2 _x1 t _x19 _x20 h4
  have h7 : ¬ p false 1 2 := fun t => c390 h _x5 _x1 t h4 _x20 _x19
  have h8 : ¬ p false 3 4 := fun t => c686 h _x6 _x3 t _x19 h5 h4
  exact c3856 h _x19 _x17 h6 h8 _x12 _x9 _x20 h5 h7 _x3 _x2 _x1
theorem c7923 (_x37 : ¬ p true 3 4) (_x23 : ¬ p true 0 2) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c1037 h _x23 t _x26 _x27 _x34 _x37 _x40 _x41)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1047 h t _x23 _x26 _x27 _x34 _x37 _x40 _x41)
  have h2 : ¬ p true 2 5 := fun t => c129 h _x25 h0 _x38 t _x28 _x30
  have h3 : ¬ p true 2 6 := fun t => c273 h h0 h1 _x28 t _x42 _x38
  have h4 : ¬ p true 1 6 := fun t => c577 h _x25 h0 _x38 _x42 t _x30
  have h5 : ¬ p true 1 5 := fun t => c585 h _x25 h0 _x39 _x42 t _x30
  exact c1905 h _x26 h5 h2 _x40 _x27 h4 h3 _x41
theorem c7924 (_x25 : p true 0 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 2 3 := fun t => c7891 h t _x28 _x29 _x9 _x17
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p false 5 6 := fun t => c7921 h t _x28 _x29 _x9 _x17
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : ¬ p true 4 6 := fun t => c749 h h0 _x28 h3 h1 h5 t
  have h7 : ¬ p true 4 5 := fun t => c7905 h t _x28 _x29 _x9 _x17
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c7897 h t _x28 _x29 _x9 _x17)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c7870 h t _x28 _x29 _x9 _x17)
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h12 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h14 : ¬ p true 0 5 := fun t => c131 h t _x25 h0 _x28 h3 h1
  have h15 : ¬ p true 0 6 := fun t => c251 h t _x25 h0 _x28 h3 h10
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h17 : ¬ p true 0 2 := fun t => c7909 h t h15 h14 _x25 h6 h7 h3 h10 _x29 h0 h1
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c7923 h t h17 h15 h14 _x25 h6 h5 h7 h10 h12 _x28 h0 h1)
  have h20 : ¬ p true 2 6 := fun t => c787 h h0 _x28 t h5 h1 h19
  have h21 : ¬ p true 2 5 := fun t => c775 h h0 _x28 t h5 h10 h19
  have h22 : ¬ p false 0 1 := fun t => c7922 h h19 t h18 h16 h5 h8 h9 h2 h10 h11 _x28 h13 _x9 _x17
  have h23 : p true 0 1 := Classical.byContradiction (fun t => c1 h h22 t)
  have h24 : ¬ p true 1 6 := fun t => c547 h _x25 h23 t h5 h1 h19
  have h25 : ¬ p true 1 5 := fun t => c535 h _x25 h23 t h5 h10 h19
  exact c1905 h h14 h25 h21 h7 h15 h24 h20 h6
theorem c7925 (_x10 : p false 1 5) (_x16 : ¬ p false 3 4) (_x14 : p false 2 5) (_x18 : ¬ p false 3 6) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c7924 h t _x28 _x29 _x9 _x17
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : ¬ p true 4 5 := fun t => c7905 h t _x28 _x29 _x9 _x17
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c7897 h t _x28 _x29 _x9 _x17)
  have h5 : ¬ p false 2 3 := fun t => c7891 h t _x28 _x29 _x9 _x17
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h8 : ¬ p false 1 6 := fun t => c478 h h7 h1 h6 _x14 _x10 t
  have h9 : ¬ p false 1 2 := fun t => c434 h h7 _x2 t _x10 h3 h4
  exact c1227 h _x1 h9 _x9 h8 h5 _x16 _x17 _x18
theorem c7926 (_x14 : p false 2 5) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : ¬ p true 4 5 := fun t => c7905 h t _x28 _x29 _x9 _x17
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h4 : ¬ p false 5 6 := fun t => c7921 h t _x28 _x29 _x9 _x17
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c7870 h t _x28 _x29 _x9 _x17)
  have h7 : ¬ p false 2 3 := fun t => c7891 h t _x28 _x29 _x9 _x17
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p true 0 5 := fun t => c265 h t h9 _x28 h8 h6 h5
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c698 h h11 h3 t _x15 h0 h2
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h14 : ¬ p false 3 4 := fun t => c686 h h13 h3 t h2 _x14 _x15
  have h15 : ¬ p false 1 5 := fun t => c7925 h t h14 _x14 h12 _x2 _x1 _x28 _x29 _x9 _x17
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c1217 h _x1 _x9 h15 t h7 h14 _x17 h12)
  have h17 : p false 1 2 := Classical.byContradiction (fun t => c1232 h _x1 t _x9 h15 h7 h14 _x17 h12)
  exact c500 h h13 h11 h2 h0 h17 h16
theorem c7927 (_x35 : p true 2 5) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) (_x22 : p true 0 1) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) : False := by
  have h0 : ¬ p true 3 4 := fun t => c775 h _x30 _x28 _x35 _x42 _x39 t
  have h1 : ¬ p true 0 3 := fun t => c269 h t _x22 _x28 _x35 _x42 _x39
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c1037 h t h1 _x26 _x27 _x34 h0 _x40 _x41)
  exact c285 h h2 _x22 _x29 _x39 _x42 _x35
theorem c7928 (_x36 : p true 2 6) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) (_x22 : p true 0 1) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x40 : ¬ p true 4 5) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c281 h t _x22 _x29 _x38 _x42 _x36
  have h1 : ¬ p true 3 4 := fun t => c787 h _x30 _x28 _x36 _x42 _x38 t
  have h2 : ¬ p true 0 3 := fun t => c273 h t _x22 _x28 _x36 _x42 _x38
  exact c1037 h h0 h2 _x26 _x27 _x34 h1 _x40 _x41
theorem c7929 (_x1 : ¬ p false 0 1) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 2 3 := fun t => c7891 h t _x28 _x29 _x9 _x17
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p false 5 6 := fun t => c7921 h t _x28 _x29 _x9 _x17
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : ¬ p true 4 6 := fun t => c749 h h0 _x28 h3 h1 h5 t
  have h7 : ¬ p true 4 5 := fun t => c7905 h t _x28 _x29 _x9 _x17
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c7870 h t _x28 _x29 _x9 _x17)
  have h9 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p true 0 5 := fun t => c265 h t h10 _x28 h3 h8 h5
  have h12 : ¬ p true 0 6 := fun t => c263 h t h10 _x28 h3 h1 h5
  have h13 : ¬ p true 2 5 := fun t => c7927 h t h12 h11 h10 h6 h5 h7 h8 h9 _x28 _x29 h0
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h15 : ¬ p true 2 6 := fun t => c7928 h t h12 h11 h10 h6 h5 h7 h9 _x28 _x29 h0 h1
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h17 : ¬ p false 0 2 := fun t => c7926 h h14 h16 t _x1 _x28 _x29 _x9 _x17
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h19 : ¬ p true 1 5 := fun t => c297 h h18 h10 t h5 h8 h3
  have h20 : ¬ p true 1 6 := fun t => c309 h h18 h10 t h5 h1 h3
  exact c1905 h h11 h19 h13 h7 h12 h20 h15 h6
theorem c7930 (_x22 : p true 0 1) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) (_x23 : p true 0 2) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 5 := fun t => c297 h _x23 _x22 t _x42 _x39 _x33
  have h1 : ¬ p true 2 6 := fun t => c281 h _x23 _x22 _x29 _x38 _x42 t
  have h2 : ¬ p true 1 6 := fun t => c309 h _x23 _x22 t _x42 _x38 _x33
  have h3 : ¬ p true 2 5 := fun t => c285 h _x23 _x22 _x29 _x39 _x42 t
  exact c1905 h _x26 h0 h3 _x40 _x27 h2 h1 _x41
theorem c7931 (_x15 : p false 2 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c7870 h t _x28 _x29 _x9 _x17)
  have h2 : ¬ p false 2 3 := fun t => c7891 h t _x28 _x29 _x9 _x17
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p true 4 5 := fun t => c7905 h t _x28 _x29 _x9 _x17
  have h5 : ¬ p false 5 6 := fun t => c7921 h t _x28 _x29 _x9 _x17
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : ¬ p true 4 6 := fun t => c749 h h7 _x28 h3 h0 h6 t
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h10 : ¬ p true 0 4 := fun t => c7924 h t _x28 _x29 _x9 _x17
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c7929 h t _x28 _x29 _x9 _x17)
  have h13 : ¬ p false 0 2 := fun t => c4881 h h11 h9 h12 t
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 0 5 := fun t => c313 h t h14 _x28 _x29 h1 h6
  have h16 : ¬ p true 0 6 := fun t => c311 h t h14 _x28 _x29 h0 h6
  have h17 : ¬ p true 0 1 := fun t => c7930 h t h16 h15 h14 h8 h6 h4 h3 h1 _x29 h0
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c7897 h t _x28 _x29 _x9 _x17)
  have h21 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h23 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h24 : ¬ p false 3 6 := fun t => c698 h h18 h9 t _x15 h22 h19
  have h25 : ¬ p false 1 6 := fun t => c418 h h18 h12 t _x15 h22 h19
  have h26 : ¬ p false 1 5 := fun t => c410 h h23 h12 t h19 h22 _x15
  have h27 : ¬ p false 1 2 := fun t => c390 h h18 h12 t _x15 h20 h19
  have h28 : p true 1 6 := Classical.byContradiction (fun t => c11 h h25 t)
  have h29 : p false 3 4 := Classical.byContradiction (fun t => c1212 h h27 _x9 h26 h25 h2 t _x17 h24)
  have h30 : ¬ p true 0 3 := fun t => c321 h t h14 _x28 h28 h6 h0
  have h31 : ¬ p false 2 5 := fun t => c688 h h18 h9 h29 h20 _x15 t
  have h32 : p true 3 4 := Classical.byContradiction (fun t => c1042 h h17 h30 h15 h16 h21 t h4 h8)
  have h33 : p true 2 5 := Classical.byContradiction (fun t => c14 h h31 t)
  exact c775 h h7 _x28 h33 h6 h1 h32
theorem c7932 (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c7870 h t _x28 _x29 _x9 _x17)
  have h6 : ¬ p false 2 3 := fun t => c7891 h t _x28 _x29 _x9 _x17
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : ¬ p true 4 5 := fun t => c7905 h t _x28 _x29 _x9 _x17
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c7921 h t _x28 _x29 _x9 _x17
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p true 4 6 := fun t => c749 h h1 _x28 h7 h2 h11 t
  have h13 : ¬ p true 0 4 := fun t => c7924 h t _x28 _x29 _x9 _x17
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c7929 h t _x28 _x29 _x9 _x17)
  have h16 : ¬ p false 0 2 := fun t => c4881 h h14 h4 h15 t
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h18 : ¬ p true 0 5 := fun t => c313 h t h17 _x28 _x29 h5 h11
  have h19 : ¬ p true 0 6 := fun t => c311 h t h17 _x28 _x29 h2 h11
  have h20 : ¬ p true 0 1 := fun t => c7930 h t h19 h18 h17 h12 h11 h8 h7 h5 _x29 h2
  have h21 : ¬ p false 2 6 := fun t => c7931 h t _x28 _x29 _x9 _x17
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c15 h h21 t)
  have h23 : ¬ p true 3 4 := fun t => c787 h h1 _x28 h22 h11 h2 t
  have h24 : p true 0 3 := Classical.byContradiction (fun t => c5373 h h8 h18 t h20 h22 h3 h12 h19 h11 _x28 h2)
  have h25 : ¬ p true 1 5 := fun t => c3946 h _x29 h22 h12 t h3 _x28 h8 h23 h11 h2 h5 h7
  have h26 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h23)
  have h27 : ¬ p true 1 6 := fun t => c321 h h24 h17 _x28 t h11 h2
  have h28 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h25)
  have h29 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h27)
  exact c566 h h0 h4 h26 h9 h28 h29
theorem c7933 (_x42 : p true 5 6) (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x23 : p true 0 2) (_x5 : p false 0 5) (_x39 : p true 3 6) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p true 0 1 := fun t => c309 h _x23 t _x32 _x42 _x38 h3
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h6 : ¬ p false 2 5 := fun t => c386 h _x6 h5 _x7 t h1 h0
  have h7 : ¬ p false 2 6 := fun t => c390 h _x5 h5 _x7 t h0 h1
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  exact c3146 h h3 _x38 _x32 _x40 _x42 _x31 _x39 h9 _x41 h8 _x29
theorem c7934 (_x16 : p false 3 4) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x20 : p false 4 6) (_x4 : p false 0 4) (_x19 : p false 4 5) (_x12 : ¬ p false 2 3) (_x5 : p false 0 5) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : ¬ p false 0 3 := fun t => c682 h h1 t _x16 h0 _x14 _x21
  exact c7682 h _x14 _x20 _x16 _x21 _x12 _x15 _x19 _x4 _x5 h2 _x29 _x9 _x17
theorem c7935 (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x23 : p true 0 2) (_x5 : p false 0 5) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : ¬ p false 1 6 := fun t => c500 h h4 _x5 h8 h7 h6 t
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p true 0 4 := fun t => c209 h t _x23 h2 _x39 h10 h3
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h14 : ¬ p false 1 5 := fun t => c490 h h4 _x5 t h6 h7 h13
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c7933 h t h15 _x41 h10 _x40 _x23 _x5 _x39 h6 h4 _x29 h0
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p false 0 1 := fun t => c384 h _x5 t h6 h7 h13 h17
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h h18 t)
  have h20 : ¬ p true 2 5 := fun t => c305 h _x23 h19 h10 _x39 h0 t
  have h21 : ¬ p true 2 6 := fun t => c293 h _x23 h19 h15 h0 _x39 t
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h21)
  have h24 : ¬ p false 3 4 := fun t => c7934 h t h23 h22 h17 h13 h12 h8 h1 _x5 _x29 _x9 _x17
  have h25 : p false 0 3 := Classical.byContradiction (fun t => c1221 h h18 _x9 h14 h9 t h1 h24 _x17)
  have h26 : p false 3 6 := Classical.byContradiction (fun t => c7913 h h24 t h12 h9 h18 h17 h1 _x29 _x9 _x17)
  exact c704 h h12 h25 h26 h17 h22 h7
theorem c7936 (_x40 : ¬ p true 4 5) (_x23 : p true 0 2) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h4 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : ¬ p false 1 6 := fun t => c500 h h7 h3 h9 h6 h5 t
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : ¬ p true 0 4 := fun t => c209 h t _x23 h2 _x39 h11 h8
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c7935 h t _x40 _x23 h3 _x39 _x29 _x9 _x17)
  have h15 : ¬ p true 0 1 := fun t => c177 h _x23 t h8 h14 _x39 h2
  have h16 : ¬ p true 0 6 := fun t => c203 h t _x23 h2 _x29 h8 h14
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h18 : ¬ p false 5 6 := fun t => c382 h h7 h17 h5 h6 h9 t
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h20 : ¬ p true 2 4 := fun t => c827 h h11 h8 t h2 h0 h19
  have h21 : ¬ p true 2 5 := fun t => c797 h h8 _x29 h2 t h19 h14
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h21)
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c943 h h15 h12 _x26 h16 h4 h20 h21 t)
  have h24 : ¬ p false 4 6 := fun t => c386 h h7 h17 h5 h22 h9 t
  have h25 : ¬ p true 1 5 := fun t => c847 h t h8 h14 h23 h2 h0
  have h26 : ¬ p true 0 3 := fun t => c225 h t _x23 h23 h14 h8 _x29
  have h27 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h25)
  have h28 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h26)
  have h29 : ¬ p false 1 3 := fun t => c112 h h13 h28 t h27 h22 h6
  have h30 : ¬ p false 3 4 := fun t => c60 h h28 h17 h27 h22 h6 t
  exact c3217 h h1 h8 _x17 h18 h6 h30 h10 h24 h9 h23 h29 h7 h17
theorem c7937 (_x42 : p true 5 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x28 : ¬ p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p true 0 6 := fun t => c627 h t _x23 h1 _x38 _x40 _x41
  have h3 : ¬ p true 0 1 := fun t => c57 h _x23 t _x30 _x40 _x38 h1
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : ¬ p true 2 5 := fun t => c797 h _x30 _x29 h1 t _x42 _x41
  have h6 : ¬ p true 3 4 := fun t => c2332 h t _x38 _x42 _x41 _x40 _x39
  have h7 : ¬ p true 2 6 := fun t => c801 h _x30 _x29 h1 t _x42 _x40
  have h8 : ¬ p true 0 4 := fun t => c629 h t _x23 h1 _x38 _x42 _x41
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c943 h h3 h8 _x26 h2 _x28 t h5 h7)
  have h12 : ¬ p true 1 5 := fun t => c829 h t _x30 h11 h1 _x39 _x42
  have h13 : ¬ p true 0 3 := fun t => c645 h t _x23 h11 _x41 _x42 _x38
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  exact c60 h h15 h4 h14 h9 _x13 h10
theorem c7938 (_x3 : p false 0 3) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x21 : p false 5 6) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x40 : p true 4 5) (_x12 : ¬ p false 2 3) (_x5 : p false 0 5) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h6 : ¬ p false 4 5 := fun t => c382 h h3 _x1 h5 h2 t _x21
  have h7 : ¬ p false 4 6 := fun t => c384 h _x5 _x1 h5 h2 t _x21
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : ¬ p false 1 3 := fun t => c348 h _x5 _x3 t h5 h1 _x21
  have h12 : ¬ p false 3 4 := fun t => c682 h h3 _x3 t h2 h0 _x21
  have h13 : ¬ p false 3 6 := fun t => c268 h _x3 _x1 h5 h0 _x21 t
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c1614 h h11 _x12 _x17 h13 t _x9 h6 h7)
  have h16 : ¬ p false 1 6 := fun t => c476 h _x5 h15 h2 h5 t _x21
  have h17 : ¬ p false 1 5 := fun t => c474 h h3 h15 h2 h5 t _x21
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h20 : ¬ p true 2 4 := fun t => c859 h h18 h19 _x40 t h8 _x39
  exact c3247 h h10 h18 _x29 _x39 h14 h19 h20 h9 _x40 _x36 _x41 _x35
theorem c7939 (_x31 : p true 1 5) (_x24 : p true 0 3) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x27 : ¬ p true 0 6) (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x23 : p true 0 2) (_x26 : ¬ p true 0 5) (_x28 : ¬ p true 1 2) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c89 h t _x23 _x33 _x38 _x31 _x30
  have h1 : ¬ p true 2 4 := fun t => c93 h _x24 _x23 t _x30 _x31 _x38
  exact c943 h _x22 h0 _x26 _x27 _x28 h1 _x35 _x36
theorem c7940 (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x23 : p true 0 2) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 h2 _x23
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c7936 h t _x23 _x26 _x39 _x29 _x9 _x17)
  have h7 : ¬ p true 0 1 := fun t => c57 h _x23 t h5 h6 h2 h4
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h11 : ¬ p true 5 6 := fun t => c7937 h t _x41 h6 _x23 _x26 _x39 h9 h0 _x29 h5 h2
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 4 5 := fun t => c382 h h1 h8 h10 h0 t h12
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h15 : ¬ p false 4 6 := fun t => c384 h h14 h8 h10 h0 t h12
  have h16 : ¬ p true 0 6 := fun t => c627 h t _x23 h4 h2 h6 _x41
  have h17 : ¬ p false 0 3 := fun t => c7938 h t _x35 _x36 h12 _x41 h8 h6 h3 h14 _x39 _x29 _x9 _x17
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h19 : ¬ p true 1 5 := fun t => c7939 h t h18 _x35 _x36 h16 h7 h4 _x23 _x26 h9 h5 h2
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c6935 h h4 h19 h16 h10 _x23 _x9 h15 h17 _x29 h13 _x35 t)
  have h22 : ¬ p false 0 4 := fun t => c474 h h1 t h0 h10 h20 h12
  have h23 : ¬ p true 0 4 := fun t => c209 h t _x23 h4 _x39 h21 h5
  exact c4 h h22 h23
theorem c7941 (_x35 : p true 2 5) (_x21 : p false 5 6) (_x41 : p true 4 6) (_x33 : p true 2 3) (_x23 : p true 0 2) (_x39 : p true 3 6) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 5 := fun t => c849 h t _x30 _x41 _x39 _x33 _x35
  have h1 : ¬ p true 0 4 := fun t => c649 h t _x23 _x35 _x38 _x39 _x41
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  exact c474 h _x6 h3 _x13 _x7 h2 _x21
theorem c7942 (_x41 : p true 4 6) (_x23 : p true 0 2) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c7936 h t _x23 _x26 _x39 _x29 _x9 _x17)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 _x23
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : ¬ p true 5 6 := fun t => c7937 h t _x41 h0 _x23 _x26 _x39 h4 h6 _x29 h8 h1
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p true 2 5 := fun t => c7941 h t h10 _x41 h3 _x23 _x39 h5 h6 h7 h8 h1
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c7940 h h11 t _x41 _x23 _x26 _x39 _x29 _x9 _x17)
  have h13 : ¬ p true 1 5 := fun t => c847 h t h8 _x41 h12 h3 h1
  have h14 : ¬ p true 0 4 := fun t => c223 h t _x23 h12 _x39 _x29 h8
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  exact c474 h h7 h16 h6 h5 h15 h10
theorem c7943 (_x23 : p true 0 2) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p false 2 3 := fun t => c5792 h t _x29 h6 _x23
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c7936 h t _x23 _x26 _x39 _x29 _x9 _x17)
  have h10 : ¬ p true 0 1 := fun t => c57 h _x23 t h5 h9 h6 h8
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h12 : ¬ p true 4 6 := fun t => c7942 h t _x23 _x26 _x39 _x29 _x9 _x17
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p false 1 5 := fun t => c490 h h4 h0 t h2 h3 h13
  have h15 : ¬ p false 5 6 := fun t => c384 h h0 h11 h2 h3 h13 t
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h18 : ¬ p true 0 4 := fun t => c89 h t _x23 h8 h6 h16 h5
  have h19 : ¬ p true 2 4 := fun t => c829 h h16 h5 t h8 _x39 h17
  have h20 : ¬ p true 2 6 := fun t => c801 h h5 _x29 h8 t h17 h9
  have h21 : ¬ p true 0 6 := fun t => c323 h t _x23 h8 _x29 h16 h17
  have h22 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c943 h h10 h18 _x26 h21 h1 h19 t h20)
  have h24 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h20)
  have h25 : ¬ p true 1 6 := fun t => c843 h t h5 h9 h23 h8 _x39
  have h26 : ¬ p true 0 3 := fun t => c105 h t _x23 h23 h9 h5 _x29
  have h27 : ¬ p false 4 5 := fun t => c390 h h0 h11 h2 h24 h13 t
  have h28 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h25)
  have h29 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h26)
  have h30 : ¬ p false 1 3 := fun t => c232 h h22 h29 t h28 h24 h3
  have h31 : ¬ p false 2 5 := fun t => c422 h h0 h11 h28 h13 h3 t
  have h32 : ¬ p false 3 6 := fun t => c246 h h22 h29 t h28 h2 h3
  have h33 : ¬ p false 3 4 := fun t => c180 h h29 h11 h28 h24 h3 t
  exact c1662 h h30 h7 h33 h32 h14 h31 h27 h15
theorem c7944 (_x3 : p false 0 3) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x11 : p false 1 6) (_x21 : ¬ p false 5 6) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x10 : ¬ p false 1 5) (_x20 : p false 4 6) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c228 h _x4 _x3 t _x7 _x15 _x20
  have h1 : ¬ p false 3 4 := fun t => c244 h _x6 _x3 t _x13 _x7 _x11
  have h2 : ¬ p false 3 6 := fun t => c246 h _x4 _x3 t _x11 _x7 _x13
  exact c1662 h h0 _x12 h1 h2 _x10 _x14 _x19 _x21
theorem c7945 (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x11 : p false 1 6) (_x21 : ¬ p false 5 6) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x10 : ¬ p false 1 5) (_x20 : p false 4 6) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c7944 h t _x12 _x14 _x19 _x11 _x21 _x4 _x15 _x10 _x20 _x7 _x13 _x6
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c2185 h t _x12 h0 _x19 _x21 _x11 _x14 _x7 _x10 _x4 _x2)
  have h2 : ¬ p false 3 6 := fun t => c192 h _x4 _x2 _x7 h1 t _x20
  have h3 : ¬ p false 3 4 := fun t => c190 h _x6 _x2 _x7 h1 t _x20
  exact c1667 h h0 _x12 h3 h2 _x10 _x14 _x19 _x21
theorem c7946 (_x40 : p true 4 5) (_x21 : ¬ p false 5 6) (_x4 : p false 0 4) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x39 : p true 3 6) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x30 : p true 1 4) : False := by
  have h0 : ¬ p false 1 5 := fun t => c490 h _x6 _x5 t _x7 _x13 _x20
  have h1 : ¬ p true 1 6 := fun t => c843 h t _x30 _x40 _x35 _x33 _x39
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : ¬ p false 4 5 := fun t => c500 h _x6 _x5 t _x13 _x7 h2
  have h4 : ¬ p false 2 5 := fun t => c486 h _x5 _x4 _x20 h2 _x7 t
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c7945 h t h4 h3 h2 _x21 _x4 _x15 h0 _x20 _x2 _x7 _x13 _x6)
  have h6 : ¬ p false 0 3 := fun t => c236 h _x4 t h5 _x7 h2 _x20
  have h7 : ¬ p false 1 3 := fun t => c204 h _x4 _x2 h5 t h2 _x20
  have h8 : ¬ p false 3 4 := fun t => c260 h _x6 _x4 t h5 _x7 h2
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c1672 h h6 h7 h8 t h0 h4 h3 _x21)
  have h11 : ¬ p true 0 1 := fun t => c55 h h9 t _x30 _x40 _x35 _x33
  have h12 : ¬ p false 0 1 := fun t => c144 h _x4 t _x7 h5 h10 _x20
  exact c1 h h12 h11
theorem c7947 (_x21 : ¬ p false 5 6) (_x4 : p false 0 4) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x15 : p false 2 6) (_x41 : ¬ p true 4 6) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x30 : p true 1 4) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : ¬ p false 1 5 := fun t => c490 h _x6 h0 t _x7 _x13 h1
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : ¬ p true 2 4 := fun t => c829 h h3 _x30 t _x33 _x39 h5
  have h7 : ¬ p true 4 5 := fun t => c7946 h t _x21 _x4 _x33 _x35 _x15 h1 h4 h0 _x39 _x7 _x13 _x6 _x30
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p false 1 6 := fun t => c500 h _x6 h0 h8 _x13 _x7 t
  have h10 : ¬ p false 0 1 := fun t => c390 h h0 t _x7 _x15 h1 h8
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h13 : ¬ p true 3 4 := fun t => c835 h h11 _x30 t _x33 _x35 h5
  have h14 : ¬ p true 0 3 := fun t => c307 h t h12 h11 h5 _x35 _x33
  have h15 : ¬ p true 0 6 := fun t => c287 h t h12 h3 _x35 _x33 _x39
  exact c1037 h _x23 h14 _x26 h15 h6 h13 h7 _x41
theorem c7948 (_x3 : p false 0 3) (_x19 : p false 4 5) (_x11 : ¬ p false 1 6) (_x1 : ¬ p false 0 1) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x10 : ¬ p false 1 5) (_x20 : p false 4 6) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x13 : p false 2 4) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c698 h _x5 _x3 t _x15 _x13 _x19
  have h1 : ¬ p false 3 4 := fun t => c668 h _x3 _x2 _x15 _x21 _x19 t
  have h2 : ¬ p false 2 3 := fun t => c678 h _x5 _x3 t _x15 _x20 _x19
  exact c1217 h _x1 _x9 _x10 _x11 h2 h1 _x17 h0
theorem c7949 (_x4 : p false 0 4) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x15 : p false 2 6) (_x41 : ¬ p true 4 6) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h6 : ¬ p false 1 5 := fun t => c490 h h0 h1 t h3 h4 h5
  have h7 : ¬ p true 0 2 := fun t => c7943 h t _x26 _x39 _x29 _x9 _x17
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c7947 h t _x4 _x33 _x35 _x15 _x41 h7 _x26 _x39 h3 h4 h0 h9)
  have h11 : ¬ p false 0 1 := fun t => c384 h h1 t h3 h4 h5 h10
  have h12 : ¬ p false 1 6 := fun t => c476 h h1 _x4 h4 h3 t h10
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c843 h h13 h9 t _x35 _x33 _x39
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p false 0 3 := fun t => c7948 h t h15 h12 h11 h10 _x15 h6 h5 h8 h1 h4 _x9 _x17
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c7711 h h6 h11 t h12 h15 h1 h16 _x29 _x9 _x17)
  have h18 : ¬ p false 2 3 := fun t => c740 h h0 h1 h15 h17 t _x15
  have h19 : ¬ p false 3 6 := fun t => c658 h h1 h8 _x15 t h17 h15
  exact c1219 h h11 _x9 h6 h12 h16 h18 _x17 h19
theorem c7950 (_x21 : p false 5 6) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x15 : p false 2 6) (_x31 : p true 1 5) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x7 : p false 1 2) (_x13 : p false 2 4) : False := by
  have h0 : ¬ p false 0 1 := fun t => c384 h _x5 t _x7 _x13 _x20 _x21
  have h1 : ¬ p false 3 4 := fun t => c684 h _x5 _x3 t _x13 _x15 _x21
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h0 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  exact c59 h _x25 h2 _x31 _x35 _x33 h3
theorem c7951 (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x24 : ¬ p true 0 3) (_x27 : ¬ p true 0 6) (_x25 : p true 0 4) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c59 h _x25 _x22 _x31 _x35 _x33 t
  have h1 : ¬ p true 4 5 := fun t => c37 h _x25 _x22 _x29 _x33 _x35 t
  exact c1037 h _x23 _x24 _x26 _x27 _x34 h0 h1 _x41
theorem c7952 (_x33 : p true 2 3) (_x35 : p true 2 5) (_x15 : p false 2 6) (_x41 : ¬ p true 4 6) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h6 : ¬ p false 1 5 := fun t => c490 h h0 h1 t h3 h4 h5
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h8 : ¬ p true 0 2 := fun t => c7943 h t _x26 _x39 _x29 _x9 _x17
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : ¬ p false 0 4 := fun t => c7949 h t _x33 _x35 _x15 _x41 _x26 _x39 _x29 _x9 _x17
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p true 0 6 := fun t => c591 h t h12 h9 h7 h10 _x39
  have h14 : ¬ p true 0 3 := fun t => c121 h h12 t _x33 _x35 h7 h9
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : ¬ p false 1 3 := fun t => c226 h h0 h15 t h3 h4 h5
  have h17 : ¬ p false 5 6 := fun t => c7950 h t h15 h12 _x33 _x35 _x15 h7 h5 h1 h3 h4
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h19 : ¬ p true 2 4 := fun t => c829 h h7 h9 t _x33 _x39 h18
  have h20 : ¬ p true 0 1 := fun t => c7951 h t h19 h14 h13 h12 _x33 _x35 h7 _x41 h8 _x26 _x29
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h20)
  have h22 : ¬ p false 4 5 := fun t => c390 h h1 h21 h3 _x15 h5 t
  have h23 : ¬ p false 3 6 := fun t => c148 h h15 h21 h3 h4 h5 t
  have h24 : ¬ p false 3 4 := fun t => c152 h h15 h21 h3 _x15 h5 t
  have h25 : p true 4 5 := Classical.byContradiction (fun t => c19 h h22 t)
  have h26 : ¬ p true 1 6 := fun t => c843 h t h9 h25 _x35 _x33 _x39
  have h27 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h26)
  have h28 : ¬ p false 2 3 := fun t => c186 h h15 h21 h27 h5 h4 t
  have h29 : ¬ p false 2 5 := fun t => c422 h h1 h21 h27 h5 h4 t
  exact c1662 h h16 h28 h24 h23 h6 h29 h22 h17
theorem c7953 (_x1 : p false 0 1) (_x27 : ¬ p true 0 6) (_x25 : p true 0 4) (_x33 : ¬ p true 2 3) (_x35 : p true 2 5) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) (_x20 : p false 4 6) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x28 : ¬ p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h3 : ¬ p false 5 6 := fun t => c384 h h1 _x1 h2 _x13 _x20 t
  have h4 : ¬ p false 4 5 := fun t => c390 h h1 _x1 h2 h0 _x20 t
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h7 : ¬ p true 2 4 := fun t => c825 h _x30 _x29 _x39 h5 _x35 t
  have h8 : ¬ p true 0 3 := fun t => c585 h _x25 t _x39 h5 _x31 _x30
  have h9 : ¬ p true 0 1 := fun t => c513 h _x25 t _x29 _x39 h5 h6
  exact c950 h h9 h8 _x26 _x27 _x28 _x33 h7 _x36
theorem c7954 (_x3 : p false 0 3) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x12 : p false 2 3) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x39 : p true 3 6) (_x13 : p false 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 5 6 := fun t => c672 h _x5 _x3 _x12 _x13 _x20 t
  have h1 : ¬ p false 4 5 := fun t => c678 h _x5 _x3 _x12 _x15 _x20 t
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  exact c513 h _x25 _x22 _x29 _x39 h2 h3
theorem c7955 (_x25 : p true 0 4) (_x35 : p true 2 5) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p true 2 3 := fun t => c7952 h t _x35 h0 _x41 _x26 _x39 _x29 _x9 _x17
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h5 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h9 : ¬ p false 1 5 := fun t => c490 h h3 h4 t h6 h7 h8
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h11 : ¬ p true 0 2 := fun t => c7943 h t _x26 _x39 _x29 _x9 _x17
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h14 : ¬ p true 0 6 := fun t => c591 h t _x25 h12 h10 h13 _x39
  have h15 : ¬ p false 0 1 := fun t => c7953 h t h14 _x25 h1 _x35 _x36 h10 h8 _x26 _x39 h5 h7 _x29 h12
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h h15 t)
  have h17 : ¬ p true 2 4 := fun t => c43 h _x25 h16 _x29 h13 _x35 t
  have h18 : ¬ p false 0 3 := fun t => c7954 h t h16 _x25 h2 h0 h8 h4 _x39 h7 _x29
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h20 : ¬ p true 5 6 := fun t => c585 h _x25 h19 _x39 t h10 h12
  have h21 : ¬ p false 3 4 := fun t => c6914 h h1 _x41 h20 h11 h5 h19 h14 _x29 h10 _x25 t
  have h22 : ¬ p true 4 5 := fun t => c6913 h h17 t h1 _x41 h20 h11 h5 h19 h14 h10 _x25
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h22)
  have h24 : ¬ p false 1 6 := fun t => c500 h h3 h4 h23 h7 h6 t
  exact c7711 h h9 h15 h21 h24 h23 h4 h18 _x29 _x9 _x17
theorem c7956 (_x19 : p false 4 5) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h4 : ¬ p false 1 5 := fun t => c490 h h0 _x5 t h2 h3 _x20
  have h5 : ¬ p false 1 6 := fun t => c500 h h0 _x5 _x19 h3 h2 t
  have h6 : ¬ p false 0 3 := fun t => c678 h _x5 t _x12 _x15 _x20 _x19
  have h7 : ¬ p false 3 4 := fun t => c740 h h0 _x5 _x19 t _x12 _x15
  exact c7711 h h4 _x1 h7 h5 _x19 _x5 h6 _x29 _x9 _x17
theorem c7957 (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : ¬ p false 4 5 := fun t => c7956 h t _x1 _x12 _x15 _x20 h0 _x29 _x9 _x17
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h8 : ¬ p false 1 5 := fun t => c490 h h4 h0 t h6 h7 _x20
  have h9 : ¬ p true 0 2 := fun t => c7943 h t _x26 _x39 _x29 _x9 _x17
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h12 : ¬ p true 5 6 := fun t => c521 h _x24 h3 h11 h2 t _x39
  have h13 : ¬ p false 3 4 := fun t => c7721 h _x12 _x15 _x20 t h10 h2 _x4 h0 _x24 _x29 _x9 _x17
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h15 : ¬ p false 1 6 := fun t => c476 h h0 _x4 h7 h6 t h14
  have h16 : ¬ p false 0 3 := fun t => c672 h h0 t _x12 h7 _x20 h14
  have h17 : ¬ p false 3 6 := fun t => c708 h h0 _x4 h7 _x12 t h14
  exact c1218 h _x1 _x9 h8 h15 h16 h13 _x17 h17
theorem c7958 (_x1 : ¬ p false 0 1) (_x25 : ¬ p true 0 4) (_x33 : ¬ p true 2 3) (_x35 : p true 2 5) (_x36 : ¬ p true 2 6) (_x20 : p false 4 6) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h4 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 4 5 := fun t => c7956 h t _x1 h1 h2 _x20 h3 _x29 _x9 _x17
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : ¬ p true 0 6 := fun t => c519 h t h8 h6 h10 h7 _x39
  have h12 : ¬ p true 0 3 := fun t => c7957 h t _x1 h0 h1 h2 _x20 _x26 _x39 _x29 _x9 _x17
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c940 h h12 _x25 _x26 h11 h4 _x33 t _x36)
  have h15 : ¬ p false 5 6 := fun t => c672 h h3 h13 h1 h5 _x20 t
  have h16 : ¬ p true 5 6 := fun t => c825 h h6 _x29 _x39 t _x35 h14
  exact c21 h h15 h16
theorem c7959 (_x35 : p true 2 5) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h3 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h3)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h7 : ¬ p false 1 5 := fun t => c490 h h1 h2 t h4 h5 h6
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h9 : ¬ p true 0 2 := fun t => c7943 h t _x26 _x39 _x29 _x9 _x17
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : ¬ p true 2 3 := fun t => c7952 h t _x35 h0 _x41 _x26 _x39 _x29 _x9 _x17
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h15 : ¬ p true 0 4 := fun t => c7955 h t _x35 _x36 _x41 _x26 _x39 _x29 _x9 _x17
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c7958 h t h15 h13 _x35 _x36 h6 _x26 _x39 _x29 _x9 _x17)
  have h18 : ¬ p false 1 3 := fun t => c154 h h1 h17 t h14 h5 h6
  have h19 : ¬ p false 5 6 := fun t => c384 h h2 h17 h4 h5 h6 t
  have h20 : ¬ p false 4 5 := fun t => c390 h h2 h17 h4 h0 h6 t
  have h21 : ¬ p false 0 3 := fun t => c4881 h h16 t h17 h10
  have h22 : ¬ p false 3 6 := fun t => c144 h h16 h17 h4 h14 t h6
  have h23 : ¬ p false 3 4 := fun t => c142 h h1 h17 h4 h14 t h6
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c19 h h20 t)
  have h25 : p true 0 3 := Classical.byContradiction (fun t => c3 h h21 t)
  have h26 : ¬ p true 2 4 := fun t => c7333 h h6 h14 h21 h16 h7 h22 _x36 h17 h3 t h1 _x29 h11 h12
  have h27 : p false 2 5 := Classical.byContradiction (fun t => c1672 h h21 h18 h23 h22 h7 t h20 h19)
  exact c5495 h h23 _x36 h3 h16 h8 h26 h27 h6 h24 h17 h25 h4 h14 _x29
theorem c7960 (_x1 : p false 0 1) (_x37 : p true 3 4) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x20 : p false 4 6) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x28 : ¬ p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h4 : ¬ p false 5 6 := fun t => c384 h h2 _x1 h3 _x13 _x20 t
  have h5 : ¬ p false 4 5 := fun t => c390 h h2 _x1 h3 h1 _x20 t
  have h6 : ¬ p false 1 6 := fun t => c422 h h2 _x1 t _x20 _x13 h0
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c3276 h t _x39 _x28 _x33 _x38 _x37 _x36 h9 h7 h8 _x30 _x35 _x29)
  have h11 : ¬ p true 0 1 := fun t => c515 h h10 t _x30 _x37 _x38 h7
  have h12 : ¬ p true 0 4 := fun t => c587 h h10 t _x30 _x29 _x38 h7
  have h13 : ¬ p true 0 3 := fun t => c551 h h10 t _x29 _x30 h8 h7
  exact c959 h h11 h13 h12 _x26 _x28 _x33 _x35 _x36
theorem c7961 (_x25 : ¬ p true 0 4) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x20 : p false 4 6) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h3 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h8 : ¬ p false 3 4 := fun t => c730 h h6 h5 h4 h7 t _x20
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : ¬ p false 0 1 := fun t => c7960 h t h9 _x33 _x35 _x36 _x20 _x26 _x39 h3 h2 _x29 h0 h1
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h13 : ¬ p false 4 5 := fun t => c7956 h t h10 h7 h12 _x20 h5 _x29 _x9 _x17
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h15 : ¬ p true 0 6 := fun t => c519 h t h11 h0 h14 h1 _x39
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c939 h t _x25 _x26 h15 h3 _x33 _x35 _x36)
  exact c7957 h h17 h10 h16 h7 h12 _x20 _x26 _x39 _x29 _x9 _x17
theorem c7962 (_x33 : ¬ p true 2 3) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 2 5 := fun t => c7959 h t _x36 _x41 _x26 _x39 _x29 _x9 _x17
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h5 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h9 : ¬ p false 1 5 := fun t => c490 h h3 h4 t h6 h7 h8
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h11 : ¬ p true 0 2 := fun t => c7943 h t _x26 _x39 _x29 _x9 _x17
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h15 : ¬ p false 3 4 := fun t => c730 h h3 h4 h1 h14 t h8
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : ¬ p false 0 1 := fun t => c7960 h t h16 _x33 h0 _x36 h8 _x26 _x39 h5 h7 _x29 h12 h13
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h h17 t)
  have h19 : ¬ p false 4 5 := fun t => c7956 h t h17 h14 h2 h8 h4 _x29 _x9 _x17
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h19 t)
  have h21 : ¬ p true 0 6 := fun t => c519 h t h18 h12 h20 h13 _x39
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c7961 h t _x33 h0 _x36 h8 _x26 _x39 _x29 _x9 _x17)
  have h23 : ¬ p true 5 6 := fun t => c535 h h22 h18 h10 t _x39 h16
  have h24 : ¬ p true 1 6 := fun t => c541 h h22 h18 t _x39 h13 h20
  exact c1604 h h11 h5 _x33 h0 h21 h24 _x41 h23
theorem c7964 (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x35 : ¬ p true 2 5) (_x41 : ¬ p true 4 6) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x28 : ¬ p true 1 2) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 5 6 := fun t => c513 h _x25 _x22 _x29 _x39 t _x40
  have h1 : ¬ p true 1 6 := fun t => c541 h _x25 _x22 t _x39 _x38 _x40
  exact c1599 h _x23 _x28 _x34 _x35 _x27 h1 _x41 h0
theorem c7965 (_x21 : p false 5 6) (_x19 : p false 4 5) (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h4 : ¬ p false 1 6 := fun t => c500 h h0 _x5 _x19 h3 h2 t
  have h5 : ¬ p false 1 5 := fun t => c490 h h0 _x5 t h2 h3 _x20
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c7646 h _x15 h6 _x19 _x2 _x21 _x14 _x25 _x5 t _x29 _x9 _x17)
  exact c7948 h h7 _x19 h4 _x1 _x21 _x15 h5 _x20 _x2 _x5 h3 _x9 _x17
theorem c7966 (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c7962 h t _x36 _x41 _x26 _x39 _x29 _x9 _x17)
  have h2 : ¬ p true 2 5 := fun t => c7959 h t _x36 _x41 _x26 _x39 _x29 _x9 _x17
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h7 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h7)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h11 : ¬ p false 1 5 := fun t => c490 h h5 h6 t h8 h9 h10
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h13 : ¬ p true 0 2 := fun t => c7943 h t _x26 _x39 _x29 _x9 _x17
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h17 : ¬ p true 0 6 := fun t => c591 h t _x25 h15 h12 h16 _x39
  have h18 : ¬ p true 2 4 := fun t => c63 h _x25 h0 h12 h16 h1 t
  have h19 : ¬ p true 4 5 := fun t => c7964 h t h18 h17 _x25 h0 h2 _x41 h13 _x39 h7 _x29 h16
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h19)
  have h21 : ¬ p false 5 6 := fun t => c7965 h t h20 _x25 _x1 h3 h4 h10 h14 h6 _x29 _x9 _x17
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  have h23 : ¬ p true 3 4 := fun t => c535 h _x25 h0 h12 h22 _x39 t
  have h24 : ¬ p true 0 3 := fun t => c585 h _x25 t _x39 h22 h12 h15
  exact c1037 h h13 h24 _x26 h17 h18 h23 h19 _x41
theorem c7967 (_x3 : p false 0 3) (_x12 : ¬ p false 2 3) (_x19 : p false 4 5) (_x11 : ¬ p false 1 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x10 : ¬ p false 1 5) (_x5 : p false 0 5) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : ¬ p false 3 6 := fun t => c698 h _x5 _x3 t _x15 h0 _x19
  have h3 : ¬ p false 3 4 := fun t => c686 h h1 _x3 t _x19 _x14 _x15
  exact c1217 h _x1 _x9 _x10 _x11 _x12 h3 _x17 h2
theorem c7968 (_x19 : p false 4 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h0)
  have h2 : ¬ p false 1 6 := fun t => c486 h _x5 _x4 _x20 t h1 _x14
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h5 : ¬ p false 1 5 := fun t => c490 h h3 _x5 t h1 h4 _x20
  have h6 : ¬ p false 2 3 := fun t => c7956 h _x19 _x1 t _x15 _x20 _x5 _x29 _x9 _x17
  have h7 : ¬ p false 0 3 := fun t => c7967 h t h6 _x19 h2 _x1 _x14 _x15 h5 _x5 _x29 _x9 _x17
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c1221 h _x1 _x9 h5 h2 h7 h6 t _x17)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c1219 h _x1 _x9 h5 h2 h7 h6 _x17 t)
  exact c720 h _x5 _x4 h8 h9 _x15 _x14
theorem c7969 (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x11 : ¬ p false 1 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x10 : ¬ p false 1 5) (_x5 : p false 0 5) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c1221 h _x1 _x9 _x10 _x11 _x3 _x12 t _x17)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c1219 h _x1 _x9 _x10 _x11 _x3 _x12 _x17 t)
  exact c720 h _x5 _x4 h0 h1 _x15 _x14
theorem c7970 (_x1 : ¬ p false 0 1) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c7962 h t _x36 _x41 _x26 _x39 _x29 _x9 _x17)
  have h1 : ¬ p true 2 5 := fun t => c7959 h t _x36 _x41 _x26 _x39 _x29 _x9 _x17
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h6 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h6)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h10 : ¬ p false 1 5 := fun t => c490 h h4 h5 t h7 h8 h9
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h15 : ¬ p true 0 4 := fun t => c7966 h t _x1 _x36 _x41 _x26 _x39 _x29 _x9 _x17
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c486 h h5 h16 h9 t h7 h2
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : ¬ p false 4 5 := fun t => c7968 h t h16 _x1 h2 h3 h9 h5 _x29 _x9 _x17
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h19 t)
  have h21 : ¬ p true 0 6 := fun t => c519 h t h14 h12 h20 h13 _x39
  have h22 : ¬ p true 2 4 := fun t => c859 h h18 h11 h20 t h0 _x39
  have h23 : p true 0 3 := Classical.byContradiction (fun t => c938 h t h15 _x26 h21 h6 h22 h1 _x36)
  have h24 : ¬ p false 2 3 := fun t => c7957 h h23 _x1 h16 t h3 h9 _x26 _x39 _x29 _x9 _x17
  have h25 : ¬ p true 5 6 := fun t => c521 h h23 h14 h12 h20 t _x39
  have h26 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h25)
  have h27 : p false 0 3 := Classical.byContradiction (fun t => c7969 h t h24 h17 h16 _x1 h2 h3 h10 h5 _x9 _x17)
  have h28 : ¬ p false 3 4 := fun t => c682 h h4 h27 t h8 h2 h26
  have h29 : ¬ p false 3 6 := fun t => c702 h h5 h27 t h9 h8 h2
  exact c1217 h _x1 _x9 h10 h17 h24 h28 _x17 h29
theorem c7971 (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h6 : ¬ p false 1 5 := fun t => c490 h h0 h1 t h3 h4 h5
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h11 : ¬ p true 2 5 := fun t => c7959 h t _x36 _x41 _x26 _x39 _x29 _x9 _x17
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c7962 h t _x36 _x41 _x26 _x39 _x29 _x9 _x17)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c7970 h t _x36 _x41 _x26 _x39 _x29 _x9 _x17)
  have h15 : ¬ p false 5 6 := fun t => c384 h h1 h14 h3 h4 h5 t
  have h16 : ¬ p false 4 5 := fun t => c390 h h1 h14 h3 h10 h5 t
  have h17 : ¬ p false 1 6 := fun t => c422 h h1 h14 t h5 h4 h12
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h21 : ¬ p true 2 4 := fun t => c829 h h7 h8 t h13 _x39 h18
  have h22 : ¬ p true 3 4 := fun t => c3284 h _x39 _x29 h21 h7 h9 t _x36 h20 h18 h19 h8 h11
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h22)
  have h24 : ¬ p false 2 3 := fun t => c142 h h0 h14 h3 t h23 h5
  have h25 : ¬ p false 1 3 := fun t => c158 h h0 h14 t h23 h4 h10
  have h26 : ¬ p false 3 6 := fun t => c146 h h0 h14 h3 h4 h23 t
  have h27 : ¬ p false 0 3 := fun t => c688 h h1 t h23 h5 h10 h12
  have h28 : ¬ p true 0 6 := fun t => c6151 h h16 h27 h15 h25 h10 h6 h26 h14 h12 h24 t _x29
  have h29 : p true 0 3 := Classical.byContradiction (fun t => c3 h h27 t)
  have h30 : ¬ p true 0 4 := fun t => c585 h t h29 _x39 h18 h7 h8
  have h31 : ¬ p true 0 1 := fun t => c521 h h29 t h8 h19 h18 _x39
  exact c943 h h31 h30 _x26 h28 h2 h21 h11 _x36
theorem c7972 (_x35 : ¬ p true 2 5) (_x1 : p false 0 1) (_x36 : p true 2 6) (_x20 : p false 4 6) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x28 : ¬ p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h2 : ¬ p false 5 6 := fun t => c384 h h0 _x1 h1 _x13 _x20 t
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h4 : ¬ p false 1 5 := fun t => c490 h _x6 h0 t h1 _x13 _x20
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h6 : ¬ p true 2 4 := fun t => c833 h h5 _x30 t _x36 _x39 _x38
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h8 : ¬ p false 4 5 := fun t => c386 h _x6 _x1 h1 h7 t _x20
  have h9 : ¬ p false 1 6 := fun t => c422 h h0 _x1 t _x20 _x13 h7
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h12 : ¬ p true 2 3 := fun t => c801 h _x30 _x29 t _x36 h3 h10
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c730 h _x6 h0 h7 h13 t _x20
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : ¬ p true 0 1 := fun t => c3272 h t h6 _x38 _x28 h15 _x39 h12 h11 h3 h10 _x30 _x35 _x29
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c3271 h h16 t h5 _x38 h15 _x39 _x36 h11 h3 h10 _x30 _x35 _x29)
  have h18 : ¬ p true 0 4 := fun t => c1999 h h11 h16 h5 t _x35 _x36 h15 _x38 _x39 h10
  exact c4205 h h5 _x26 _x35 h16 h18 _x28 _x30 h6 h15 _x36 h3 h17
theorem c7973 (_x1 : p false 0 1) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x28 : ¬ p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : ¬ p false 1 5 := fun t => c490 h _x6 h0 t h1 _x13 h2
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h5 : ¬ p false 5 6 := fun t => c384 h h0 _x1 h1 _x13 h2 t
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c7972 h t _x1 _x36 h2 _x26 _x39 _x28 _x13 _x6 _x29 _x30 _x38)
  have h8 : ¬ p true 3 4 := fun t => c841 h h4 _x30 t _x39 _x36 h7
  have h9 : ¬ p true 4 5 := fun t => c821 h _x30 _x29 _x39 _x36 h7 t
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h12 : ¬ p false 2 3 := fun t => c142 h _x6 _x1 h1 t h10 h2
  have h13 : ¬ p false 1 6 := fun t => c500 h _x6 h0 h11 _x13 h1 t
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  exact c3146 h h14 _x38 h15 h9 h6 h4 _x39 _x36 _x41 h7 _x29
theorem c7974 (_x35 : p true 2 5) (_x22 : p true 0 1) (_x36 : p true 2 6) (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 4 := fun t => c833 h _x31 _x30 t _x36 _x39 _x38
  have h1 : ¬ p true 3 4 := fun t => c841 h _x31 _x30 t _x39 _x36 _x35
  have h2 : ¬ p true 4 5 := fun t => c821 h _x30 _x29 _x39 _x36 _x35 t
  have h3 : ¬ p true 0 3 := fun t => c289 h t _x22 _x31 _x35 _x36 _x39
  have h4 : ¬ p true 0 6 := fun t => c279 h t _x22 _x29 _x38 _x35 _x36
  exact c1037 h _x23 h3 _x26 h4 h0 h1 h2 _x41
theorem c7975 (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p false 1 6 := fun t => c500 h h0 h1 h5 h4 h3 t
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h9 : ¬ p false 1 5 := fun t => c490 h h0 h1 t h3 h4 h8
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h13 : ¬ p false 2 3 := fun t => c730 h h0 h1 _x14 t h12 h8
  have h14 : ¬ p false 3 6 := fun t => c732 h h0 h1 _x14 h4 h12 t
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c1219 h _x1 _x9 h9 h6 t h13 _x17 h14)
  have h17 : ¬ p true 0 6 := fun t => c291 h t h7 h10 h11 h15 _x36
  have h18 : ¬ p false 5 6 := fun t => c682 h h0 h16 h12 h4 _x14 t
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c1037 h _x23 t _x26 h17 _x34 _x37 _x40 _x41)
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  exact c295 h h19 h7 h10 h20 _x36 h15
theorem c7976 (_x12 : ¬ p false 2 3) (_x37 : p true 3 4) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x36 : p true 2 6) (_x20 : p false 4 6) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h4 : ¬ p false 1 6 := fun t => c500 h h0 _x5 _x19 h3 h2 t
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p false 1 5 := fun t => c490 h h0 _x5 t h2 h3 _x20
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h11 : ¬ p true 5 6 := fun t => c837 h h8 h9 _x37 h10 _x36 t
  have h12 : ¬ p true 0 4 := fun t => c179 h t h6 h5 _x36 h10 _x37
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c7713 h _x20 _x14 h13 h4 _x2 _x19 h14 _x5 t _x29 _x9 _x17)
  have h16 : ¬ p false 3 4 := fun t => c682 h h0 h15 t h3 _x14 h13
  have h17 : ¬ p false 3 6 := fun t => c702 h _x5 h15 t _x20 h3 _x14
  exact c1217 h _x1 _x9 h7 h4 _x12 h16 _x17 h17
theorem c7977 (_x40 : ¬ p true 4 5) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h6 : ¬ p false 1 5 := fun t => c490 h h0 h1 t h3 h4 h5
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : ¬ p false 1 6 := fun t => c500 h h0 h1 h8 h4 h3 t
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c7975 h t _x40 _x14 _x1 _x34 _x36 _x41 _x23 _x26 _x29 _x9 _x17)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c7976 h t h10 h8 _x14 _x1 _x36 h5 h7 h1 _x29 _x9 _x17)
  have h12 : ¬ p false 3 4 := fun t => c730 h h0 h1 _x14 h11 t h5
  have h13 : ¬ p false 0 3 := fun t => c674 h h0 t h11 _x14 h8 h5
  exact c7711 h h6 _x1 h12 h9 h8 h1 h13 _x29 _x9 _x17
theorem c7978 (_x41 : ¬ p true 4 6) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c7943 h t _x26 _x39 _x29 _x9 _x17
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h3 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h3)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h10 : ¬ p false 1 5 := fun t => c490 h h6 h2 t h4 h5 h9
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c7971 h t _x41 _x26 _x39 _x29 _x9 _x17)
  have h13 : ¬ p true 2 4 := fun t => c833 h h11 h7 t h12 _x39 h8
  have h14 : ¬ p false 0 1 := fun t => c7973 h t h12 _x41 _x26 _x39 h3 h5 h6 _x29 h7 h8
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h h14 t)
  have h16 : ¬ p true 2 5 := fun t => c7974 h t h15 h12 h11 _x41 h0 _x26 _x39 _x29 h7 h8
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c7977 h t h17 h14 h13 h12 _x41 h0 _x26 _x29 _x9 _x17)
  have h19 : ¬ p true 0 6 := fun t => c519 h t h15 h7 h18 h8 _x39
  have h20 : ¬ p true 0 4 := fun t => c7964 h h18 h13 h19 t h15 h16 _x41 h0 _x39 h3 _x29 h8
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h20)
  have h22 : ¬ p false 1 6 := fun t => c486 h h2 h21 h9 t h4 h17
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  have h24 : ¬ p true 2 3 := fun t => c845 h h23 h7 h18 h8 t h12
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h24)
  have h26 : p true 0 3 := Classical.byContradiction (fun t => c941 h t h20 _x26 h19 h3 h24 h13 h16)
  have h27 : ¬ p false 3 4 := fun t => c730 h h6 h2 h17 h25 t h9
  have h28 : ¬ p true 5 6 := fun t => c521 h h26 h15 h7 h18 t _x39
  have h29 : p false 0 3 := Classical.byContradiction (fun t => c7732 h h14 h17 h9 h27 h1 h21 h2 t _x29 _x9 _x17)
  have h30 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h28)
  exact c672 h h2 h29 h25 h5 h9 h30
theorem c7979 (_x31 : p true 1 5) (_x40 : p true 4 5) (_x35 : ¬ p true 2 5) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x28 : ¬ p true 1 2) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 6 := fun t => c519 h t _x22 _x30 _x40 _x38 _x39
  have h1 : ¬ p true 2 3 := fun t => c847 h _x31 _x30 _x41 _x36 t _x38
  have h2 : ¬ p true 0 4 := fun t => c529 h t _x22 _x31 _x38 _x39 _x41
  have h3 : ¬ p true 2 4 := fun t => c833 h _x31 _x30 t _x36 _x39 _x38
  have h4 : ¬ p true 0 3 := fun t => c533 h t _x22 _x31 _x40 _x41 _x39
  exact c941 h h4 h2 _x26 h0 _x28 h1 h3 _x35
theorem c7980 (_x25 : ¬ p true 0 4) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x10 : p false 1 5) (_x27 : ¬ p true 0 6) (_x35 : ¬ p true 2 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x26 : ¬ p true 0 5) (_x28 : ¬ p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c941 h t _x25 _x26 _x27 _x28 _x33 _x34 _x35)
  have h3 : ¬ p false 5 6 := fun t => c474 h _x6 h1 _x13 h0 _x10 t
  have h4 : ¬ p true 5 6 := fun t => c525 h h2 _x22 _x30 _x41 t _x38
  exact c21 h h3 h4
theorem c7981 (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x10 : p false 1 5) (_x40 : p true 4 5) (_x35 : ¬ p true 2 5) (_x22 : p true 0 1) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h5 : ¬ p false 4 6 := fun t => c490 h h0 h1 _x10 h3 h4 t
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p true 0 6 := fun t => c519 h t _x22 h6 _x40 h7 _x39
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c7978 h t _x26 _x39 _x29 _x9 _x17)
  have h10 : ¬ p true 0 2 := fun t => c7943 h t _x26 _x39 _x29 _x9 _x17
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c7980 h t _x33 _x34 _x10 h8 _x35 _x22 h9 _x26 h2 h4 h0 h6 h7)
  have h14 : ¬ p true 5 6 := fun t => c509 h h13 _x22 _x29 h7 t h9
  have h15 : ¬ p true 1 6 := fun t => c541 h h13 _x22 t _x39 h7 _x40
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : ¬ p false 0 3 := fun t => c354 h h0 t h12 h3 _x10 h16
  have h19 : ¬ p false 0 4 := fun t => c474 h h0 t h4 h3 _x10 h16
  have h20 : ¬ p false 1 3 := fun t => c322 h h0 h11 h12 t _x10 h16
  have h21 : ¬ p false 4 5 := fun t => c500 h h0 h1 t h4 h3 h17
  exact c6926 h _x17 h1 h11 h18 h20 _x29 h5 h21 _x9 _x35 h15 h19
theorem c7982 (_x33 : p true 2 3) (_x10 : p false 1 5) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x30 : p true 1 4) : False := by
  have h0 : ¬ p true 5 6 := fun t => c801 h _x30 _x29 _x33 _x36 t _x40
  have h1 : ¬ p true 0 4 := fun t => c157 h t _x22 _x29 _x33 _x36 _x41
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  exact c474 h _x6 h3 _x13 _x7 _x10 h2
theorem c7983 (_x40 : p true 4 5) (_x36 : p true 2 6) (_x1 : ¬ p false 0 1) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c7978 h t _x26 _x39 _x29 _x9 _x17)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 2 5 := fun t => c813 h h0 _x29 h2 t _x36 h1
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h6)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h10 : ¬ p true 1 5 := fun t => c7979 h t _x40 h3 _x36 h5 h1 _x26 _x39 h6 h0 h2
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : ¬ p true 2 3 := fun t => c7982 h t h11 _x40 _x36 h5 h1 h7 h8 h9 _x29 h0
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c7981 h h12 t h11 _x40 h3 h5 _x26 _x39 _x29 _x9 _x17)
  have h15 : ¬ p true 0 3 := fun t => c169 h t h5 h0 h14 _x36 _x39
  have h16 : ¬ p true 0 4 := fun t => c163 h t h5 _x29 _x39 _x36 h14
  have h17 : ¬ p true 5 6 := fun t => c817 h h0 _x29 h2 t _x36 h14
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c7189 h h1 t h12 h16 h17 _x1 h6 h14 _x29 _x9 _x17)
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  exact c358 h h9 h19 h13 h4 h11 h18
theorem c7985 (_x4 : p false 0 4) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x5 : p false 0 5) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 4 6 := fun t => c490 h _x6 _x5 _x10 _x7 _x13 t
  have h1 : ¬ p false 1 6 := fun t => c500 h _x6 _x5 _x19 _x13 _x7 t
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 5 6 := fun t => c474 h _x6 _x4 _x13 _x7 _x10 t
  have h4 : ¬ p false 2 6 := fun t => c482 h _x6 _x4 _x19 _x10 _x7 t
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h6 : ¬ p true 0 3 := fun t => c525 h t _x22 _x30 _x41 h5 h2
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : ¬ p false 1 3 := fun t => c108 h _x4 h7 t _x7 _x14 _x19
  have h9 : ¬ p false 3 4 := fun t => c124 h _x5 h7 t _x13 _x7 _x10
  have h10 : ¬ p false 2 3 := fun t => c116 h _x4 h7 t _x7 _x10 _x19
  exact c1712 h h8 h10 h9 _x17 h1 h4 h0 h3
theorem c7986 (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x28 : ¬ p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 2 5 := fun t => c813 h _x30 _x29 h1 t _x36 _x41
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h8 : ¬ p false 0 4 := fun t => c7985 h t h7 h0 h3 _x22 _x41 h4 h5 _x13 h6 _x30 _x17
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p true 5 6 := fun t => c509 h h9 _x22 _x29 h1 t _x41
  have h11 : ¬ p true 2 3 := fun t => c157 h h9 _x22 _x29 t _x36 _x41
  exact c6452 h _x28 _x26 _x31 h9 h10 _x40 _x39 h11 _x22 _x23 _x29
theorem c7987 (_x21 : p false 5 6) (_x10 : ¬ p false 1 5) (_x18 : ¬ p false 3 6) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x19 : p false 4 5) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : ¬ p false 3 4 := fun t => c622 h h1 _x2 _x12 t _x19 _x21
  have h3 : ¬ p false 0 3 := fun t => c670 h h1 t _x12 h0 _x19 _x21
  exact c1218 h _x1 _x9 _x10 _x11 h3 h2 _x17 _x18
theorem c7988 (_x36 : p true 2 6) (_x1 : ¬ p false 0 1) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c7978 h t _x26 _x39 _x29 _x9 _x17)
  have h2 : ¬ p true 0 2 := fun t => c7943 h t _x26 _x39 _x29 _x9 _x17
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h5 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : ¬ p true 2 5 := fun t => c813 h h9 _x29 h10 t _x36 h1
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h13 : ¬ p true 4 5 := fun t => c7983 h t _x36 _x1 _x26 _x39 _x29 _x9 _x17
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c500 h h8 h4 h14 h7 h6 t
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c7986 h t h13 _x36 h0 h1 h2 _x26 _x39 h5 h7 _x29 h9 _x17)
  have h18 : ¬ p true 2 3 := fun t => c847 h h17 h9 h1 _x36 t h10
  have h19 : ¬ p true 0 4 := fun t => c529 h t h0 h17 h10 _x39 h1
  have h20 : ¬ p true 2 4 := fun t => c833 h h17 h9 t _x36 _x39 h10
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h22 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  have h23 : ¬ p false 3 6 := fun t => c738 h h8 h4 h14 h7 h21 t
  have h24 : ¬ p false 1 5 := fun t => c7985 h h22 t h14 h12 h0 h1 h4 h6 h7 h8 h9 _x17
  have h25 : ¬ p false 5 6 := fun t => c7987 h t h24 h23 h21 h15 h14 _x1 h3 _x29 _x9 _x17
  have h26 : p true 5 6 := Classical.byContradiction (fun t => c21 h h25 t)
  have h27 : ¬ p true 0 3 := fun t => c525 h t h0 h9 h1 h26 h10
  have h28 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h27)
  have h29 : ¬ p true 3 4 := fun t => c3220 h h19 h27 h18 h17 h5 h10 h20 t h16 h1 h11 _x29
  have h30 : ¬ p false 1 3 := fun t => c108 h h22 h28 t h6 h12 h14
  have h31 : ¬ p false 4 6 := fun t => c674 h h8 h28 h21 h12 h14 t
  have h32 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h29)
  have h33 : p false 2 6 := Classical.byContradiction (fun t => c1367 h _x1 h30 _x9 h24 t h23 h31 h25)
  exact c740 h h8 h4 h14 h32 h21 h33
theorem c7989 (_x33 : ¬ p true 2 3) (_x27 : ¬ p true 0 6) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x28 : ¬ p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c3235 h _x25 _x27 _x24 _x28 _x33 _x38 _x39 _x30 _x36 _x41 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c940 h _x24 _x25 _x26 _x27 _x28 _x33 t _x36)
  exact c823 h _x31 _x29 _x39 _x41 h1 h0
theorem c7990 (_x27 : ¬ p true 0 6) (_x32 : p true 1 6) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x28 : ¬ p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c7989 h t _x27 _x24 _x25 _x31 _x36 _x41 _x26 _x39 _x28 _x29 _x30 _x38)
  have h1 : ¬ p true 2 4 := fun t => c855 h _x32 _x31 _x38 h0 t _x41
  have h2 : ¬ p true 2 5 := fun t => c849 h _x31 _x30 _x41 _x39 h0 t
  exact c3242 h _x25 _x27 _x24 _x28 _x38 _x39 h1 _x30 _x36 _x41 h2
theorem c7991 (_x40 : ¬ p true 4 5) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x28 : ¬ p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c525 h t _x22 _x30 _x41 _x42 _x38
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : ¬ p true 0 4 := fun t => c529 h t _x22 _x31 _x38 _x39 _x41
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p false 1 6 := fun t => c500 h _x6 h4 h6 _x13 h5 t
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c7990 h t h8 h0 h2 _x31 _x36 _x41 _x26 _x39 _x28 _x29 _x30 _x38)
  have h10 : ¬ p true 3 4 := fun t => c515 h h9 _x22 _x30 t _x38 _x42
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h12 : ¬ p false 2 3 := fun t => c740 h _x6 h4 h6 h11 t h3
  have h13 : ¬ p false 2 5 := fun t => c686 h _x6 h1 h11 h6 t h3
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  exact c6322 h h1 _x22 _x30 _x40 h13 h14 _x23 _x38 h9 _x29
theorem c7992 (_x42 : p true 5 6) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x28 : ¬ p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c529 h t _x22 _x31 _x38 _x39 _x41
  have h1 : ¬ p true 0 3 := fun t => c525 h t _x22 _x30 _x41 _x42 _x38
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c7991 h t _x42 _x31 _x36 _x22 _x41 _x23 _x26 _x39 _x28 _x13 _x6 _x29 _x30 _x38)
  have h3 : ¬ p true 0 6 := fun t => c519 h t _x22 _x30 h2 _x38 _x39
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c2290 h _x29 _x31 _x28 t h3 _x30 _x36 _x39 h2 _x41 _x42)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c7989 h t h3 h1 h0 _x31 _x36 _x41 _x26 _x39 _x28 _x29 _x30 _x38)
  exact c829 h _x31 _x30 h4 h5 _x39 _x42
theorem c7993 (_x24 : ¬ p true 0 3) (_x21 : p false 5 6) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x28 : ¬ p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : ¬ p true 0 4 := fun t => c529 h t _x22 _x31 _x38 _x39 _x41
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h4 : ¬ p false 1 6 := fun t => c476 h h3 h2 _x13 h0 t _x21
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c7990 h t h5 _x24 h1 _x31 _x36 _x41 _x26 _x39 _x28 _x29 _x30 _x38)
  have h9 : ¬ p false 3 4 := fun t => c684 h h3 h7 t _x13 h6 _x21
  have h10 : ¬ p true 3 4 := fun t => c527 h h8 _x22 _x31 _x38 t _x41
  exact c16 h h9 h10
theorem c7994 (_x16 : p false 3 4) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x4 : p false 0 4) (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x5 : p false 0 5) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : ¬ p false 1 6 := fun t => c476 h _x5 _x4 h0 h2 t _x21
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : ¬ p false 2 3 := fun t => c740 h h4 _x5 _x19 _x16 t _x15
  have h6 : ¬ p false 0 3 := fun t => c684 h _x5 t _x16 h0 _x15 _x21
  exact c7969 h h6 h5 h3 _x4 _x1 _x14 _x15 _x10 _x5 _x9 _x17
theorem c7995 (_x14 : p false 2 5) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x4 : p false 0 4) (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : ¬ p false 1 6 := fun t => c476 h _x5 _x4 h0 h2 t _x21
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : ¬ p false 3 4 := fun t => c7994 h t _x14 _x19 _x21 _x4 _x10 _x15 _x1 _x5 _x29 _x9 _x17
  have h6 : ¬ p false 2 3 := fun t => c7190 h _x19 _x15 h3 h5 _x2 t _x4 _x21 _x1 h2 h4 _x9 _x17
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c7712 h _x1 h5 _x21 h3 _x19 _x4 _x5 t _x29 _x9 _x17)
  exact c7967 h h7 h6 _x19 h3 _x1 _x14 _x15 _x10 _x5 _x29 _x9 _x17
theorem c7996 (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 2 6 := fun t => c7988 h t _x1 _x26 _x39 _x29 _x9 _x17
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c7978 h t _x26 _x39 _x29 _x9 _x17)
  have h4 : ¬ p true 0 2 := fun t => c7943 h t _x26 _x39 _x29 _x9 _x17
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h7 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h7)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h14 : ¬ p true 0 4 := fun t => c529 h t h2 h13 h12 _x39 h3
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h16 : ¬ p true 5 6 := fun t => c7992 h t h13 h0 h2 h3 h4 _x26 _x39 h7 h9 h10 _x29 h11 h12
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p false 1 6 := fun t => c476 h h6 h15 h9 h8 t h17
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c7993 h t h17 h13 h0 h2 h3 _x26 _x39 h7 h9 _x29 h11 h12)
  have h21 : ¬ p true 4 5 := fun t => c545 h h20 h2 h19 h3 t h12
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h21)
  have h23 : ¬ p false 2 5 := fun t => c7995 h t h22 h17 h15 _x10 h1 _x1 h5 h6 _x29 _x9 _x17
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c14 h h23 t)
  have h25 : ¬ p true 2 3 := fun t => c849 h h13 h11 h3 _x39 t h24
  have h26 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h25)
  have h27 : ¬ p false 3 6 := fun t => c738 h h10 h6 h22 h9 h26 t
  exact c7987 h h17 _x10 h27 h26 h18 h22 _x1 h5 _x29 _x9 _x17
theorem c7997 (_x40 : ¬ p true 4 5) (_x31 : ¬ p true 1 5) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x28 : ¬ p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c1549 h _x23 _x28 t _x36 _x26 _x31 _x40 _x42)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c1554 h _x23 _x28 t _x36 _x26 _x31 _x40 _x42)
  have h5 : ¬ p false 1 6 := fun t => c500 h _x6 h0 h2 _x13 h1 t
  have h6 : ¬ p true 1 6 := fun t => c183 h _x25 _x22 t _x39 h4 h3
  exact c11 h h5 h6
theorem c7998 (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) (_x1 : ¬ p false 0 1) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c7996 h t _x1 _x26 _x39 _x29 _x9 _x17)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h8 : ¬ p false 0 4 := fun t => c474 h h0 t h4 h3 h6 h7
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : ¬ p true 0 2 := fun t => c7943 h t _x26 _x39 _x29 _x9 _x17
  have h12 : ¬ p true 2 6 := fun t => c7988 h t _x1 _x26 _x39 _x29 _x9 _x17
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c7978 h t _x26 _x39 _x29 _x9 _x17)
  have h14 : ¬ p true 1 5 := fun t => c529 h h9 h5 t h10 _x39 h13
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c7997 h t h14 h9 _x42 h12 h5 h11 _x26 _x39 h2 h4 h0)
  have h16 : ¬ p true 1 6 := fun t => c541 h h9 h5 t _x39 h10 h15
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p false 4 5 := fun t => c500 h h0 h1 t h4 h3 h17
  have h19 : ¬ p false 4 6 := fun t => c490 h h0 h1 h6 h3 h4 t
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h21 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h23 : ¬ p false 1 3 := fun t => c6924 h t h3 h19 h1 h7 h21 h0 h18 _x9 h22 h17 h8
  have h24 : p false 0 3 := Classical.byContradiction (fun t => c6926 h _x17 h1 h21 t h23 _x29 h19 h18 _x9 _x35 h16 h8)
  have h25 : ¬ p false 2 3 := fun t => c5780 h h17 h1 h0 h5 _x39 h4 h9 h24 h3 t _x29
  have h26 : ¬ p false 3 6 := fun t => c368 h h1 h24 t h20 h3 h6
  exact c1614 h h23 h25 _x17 h26 h8 _x9 h18 h19
theorem c7999 (_x42 : ¬ p true 5 6) (_x1 : ¬ p false 0 1) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c7996 h t _x1 _x26 _x39 _x29 _x9 _x17)
  have h6 : ¬ p false 4 6 := fun t => c490 h h0 h1 h5 h3 h4 t
  have h7 : ¬ p true 2 6 := fun t => c7988 h t _x1 _x26 _x39 _x29 _x9 _x17
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c7978 h t _x26 _x39 _x29 _x9 _x17)
  have h11 : ¬ p true 0 2 := fun t => c7943 h t _x26 _x39 _x29 _x9 _x17
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h14 : ¬ p false 0 4 := fun t => c474 h h0 t h4 h3 h5 h13
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h16 : ¬ p true 1 5 := fun t => c529 h h15 h9 t h12 _x39 h10
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c7997 h t h16 h15 _x42 h7 h9 h11 _x26 _x39 h2 h4 h0)
  have h18 : ¬ p true 1 6 := fun t => c541 h h15 h9 t _x39 h12 h17
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : ¬ p false 4 5 := fun t => c500 h h0 h1 t h4 h3 h19
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c7998 h t _x42 _x1 _x26 _x39 _x29 _x9 _x17)
  have h22 : ¬ p true 2 3 := fun t => c37 h h15 h9 _x29 t h21 h17
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h22)
  have h24 : ¬ p false 1 3 := fun t => c372 h h0 h1 h5 t h23 h8
  have h25 : ¬ p false 3 6 := fun t => c370 h h0 h1 h5 h3 h23 t
  have h26 : ¬ p false 0 3 := fun t => c354 h h0 t h23 h3 h5 h13
  exact c1624 h h26 h24 _x17 h25 h14 _x9 h20 h6
theorem c8000 (_x1 : ¬ p false 0 1) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c7978 h t _x26 _x39 _x29 _x9 _x17)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p true 2 6 := fun t => c7988 h t _x1 _x26 _x39 _x29 _x9 _x17
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c7996 h t _x1 _x26 _x39 _x29 _x9 _x17)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c7999 h t _x1 _x26 _x39 _x29 _x9 _x17)
  have h13 : ¬ p true 0 3 := fun t => c525 h t h8 h6 h0 h12 h7
  have h14 : ¬ p true 0 4 := fun t => c509 h t h8 _x29 h7 h12 h0
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h17 : ¬ p false 3 4 := fun t => c124 h h1 h15 t h4 h3 h11
  have h18 : ¬ p false 4 5 := fun t => c482 h h5 h16 t h11 h3 h10
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h18 t)
  exact c2332 h h19 h7 h12 h0 h20 _x39
theorem c8001 (_x10 : p false 1 5) (_x16 : p false 3 4) (_x27 : ¬ p true 0 6) (_x40 : p true 4 5) (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : ¬ p true 0 5) (_x28 : ¬ p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h3 : ¬ p false 2 3 := fun t => c140 h h1 h0 _x16 t h2 _x10
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p true 2 6 := fun t => c801 h _x30 _x29 h4 t _x42 _x40
  have h6 : ¬ p true 2 5 := fun t => c797 h _x30 _x29 h4 t _x42 _x41
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c943 h _x22 _x25 _x26 _x27 _x28 t h6 h5)
  have h9 : ¬ p false 1 6 := fun t => c480 h h1 h0 _x13 h7 t _x10
  have h10 : ¬ p true 1 6 := fun t => c827 h t _x30 h8 h4 _x38 _x42
  exact c11 h h9 h10
theorem c8002 (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x28 : ¬ p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 6 := fun t => c2371 h _x30 t _x38 _x39 _x40 _x41 _x42
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c2290 h _x29 _x31 _x28 t h0 _x30 _x36 _x39 _x40 _x41 _x42)
  have h2 : ¬ p true 2 5 := fun t => c823 h _x31 _x29 _x39 _x41 h1 t
  exact c7334 h _x42 _x41 h2 _x24 _x31 _x39 _x36 _x28 h1 _x30 _x38
theorem c8003 (_x31 : p true 1 5) (_x40 : p true 4 5) (_x38 : p true 3 5) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x28 : ¬ p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c8002 h t _x31 _x40 _x24 _x42 _x41 _x39 _x28 _x29 _x30 _x38)
  have h1 : ¬ p true 2 5 := fun t => c813 h _x30 _x29 _x38 t h0 _x41
  have h2 : ¬ p true 2 4 := fun t => c817 h _x30 _x29 _x38 _x42 h0 t
  have h3 : ¬ p true 2 3 := fun t => c799 h _x31 _x29 t h0 _x41 _x40
  exact c3192 h _x24 _x42 _x28 h3 _x31 _x30 _x39 h2 _x40 _x41 h1 _x29
theorem c8004 (_x40 : p true 4 5) (_x24 : p true 0 3) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x28 : ¬ p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 1 := fun t => c525 h _x24 t _x30 _x41 _x42 _x38
  have h1 : ¬ p true 3 4 := fun t => c2332 h t _x38 _x42 _x41 _x40 _x39
  have h2 : ¬ p true 0 6 := fun t => c2371 h _x30 t _x38 _x39 _x40 _x41 _x42
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h4 : ¬ p false 1 5 := fun t => c8001 h t h3 h2 _x40 h0 _x25 _x42 _x41 _x26 _x28 _x13 _x29 _x30 _x38
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  exact c8003 h h5 _x40 _x38 _x24 _x42 _x41 _x39 _x28 _x29 _x30
theorem c8005 (_x33 : p true 2 3) (_x27 : ¬ p true 0 6) (_x31 : p true 1 5) (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x28 : ¬ p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 6 := fun t => c847 h _x31 _x30 _x41 t _x33 _x38
  have h1 : ¬ p true 2 5 := fun t => c797 h _x30 _x29 _x33 t _x42 _x41
  have h2 : ¬ p true 2 4 := fun t => c829 h _x31 _x30 t _x33 _x39 _x42
  exact c943 h _x22 _x25 _x26 _x27 _x28 h2 h1 h0
theorem c8006 (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x33 : ¬ p true 2 3) (_x27 : ¬ p true 0 6) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x28 : ¬ p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c2305 h _x22 _x26 _x25 _x32 _x28 t _x27 _x30 _x36 _x37 _x42)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c944 h _x22 _x25 _x26 _x27 _x28 _x33 t _x36)
  exact c823 h _x31 _x29 _x39 _x41 h0 h1
theorem c8007 (_x31 : p true 1 5) (_x32 : p true 1 6) (_x19 : p false 4 5) (_x24 : p true 0 3) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x28 : ¬ p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 1 := fun t => c525 h _x24 t _x30 _x41 _x42 _x38
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h3 : ¬ p true 0 6 := fun t => c571 h t _x24 _x38 _x31 _x30 _x41
  have h4 : ¬ p true 2 3 := fun t => c8005 h t h3 _x31 h0 _x25 _x42 _x41 _x26 _x39 _x28 _x29 _x30 _x38
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : ¬ p false 3 4 := fun t => c22 h h1 _x1 h2 h5 t _x19
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c8006 h t h7 h4 h3 _x31 _x32 h0 _x25 _x42 _x41 _x26 _x39 _x28 _x29 _x30)
  have h9 : ¬ p true 2 5 := fun t => c813 h _x30 _x29 _x38 t h8 _x41
  have h10 : ¬ p true 2 4 := fun t => c817 h _x30 _x29 _x38 _x42 h8 t
  exact c3218 h _x24 h4 _x31 _x28 _x30 _x38 _x42 h10 _x39 h7 _x41 h9 _x29
theorem c8008 (_x16 : ¬ p false 3 4) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x10 : p false 1 5) (_x21 : ¬ p false 5 6) (_x11 : ¬ p false 1 6) (_x3 : ¬ p false 0 3) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x13 : p false 2 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c1717 h _x3 t _x16 _x17 _x11 _x15 _x20 _x21)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1722 h _x3 t _x16 _x17 _x11 _x15 _x20 _x21)
  exact c136 h _x5 _x4 _x13 h0 h1 _x10
theorem c8009 (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x2 : p false 0 2) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x28 : ¬ p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p false 0 3 := fun t => c3932 h _x41 h2 h0 h4 t _x2 _x1
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p true 4 5 := fun t => c8004 h t h6 _x25 _x42 _x41 _x26 _x39 _x28 _x13 _x29 _x30 h3
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p false 1 6 := fun t => c500 h h2 h0 h8 _x13 h1 t
  have h10 : ¬ p false 5 6 := fun t => c382 h h2 _x1 h1 _x13 h8 t
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h12 : ¬ p true 1 5 := fun t => c8007 h t h11 h8 h6 _x25 _x42 _x1 _x41 _x26 _x39 _x28 _x29 _x30 h3
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h14 : ¬ p false 4 6 := fun t => c490 h h2 h0 h13 h1 _x13 t
  have h15 : ¬ p false 2 6 := fun t => c410 h h2 _x1 h13 h8 _x13 t
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c8008 h t h15 h14 h13 h10 h9 h5 h4 h0 _x13 _x17)
  have h17 : ¬ p false 2 3 := fun t => c22 h h0 _x1 h1 t h16 h8
  have h18 : ¬ p false 1 3 := fun t => c70 h h0 _x2 h1 t h16 h8
  exact c1727 h h5 h18 h17 _x17 h9 h15 h14 h10
theorem c8010 (_x16 : p false 3 4) (_x10 : p false 1 5) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h4 : ¬ p false 4 6 := fun t => c490 h h0 _x5 _x10 h2 h3 t
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p false 3 6 := fun t => c146 h h0 _x1 h2 h3 _x16 t
  have h8 : ¬ p false 0 3 := fun t => c124 h _x5 t _x16 h3 h2 _x10
  have h9 : ¬ p false 1 3 := fun t => c94 h _x5 _x2 h3 _x16 t _x10
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h11 : ¬ p true 1 6 := fun t => c577 h _x25 h10 h6 _x42 t h5
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p false 4 5 := fun t => c500 h h0 _x5 t h3 h2 h12
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c1624 h h8 h9 _x17 h7 t _x9 h13 h4)
  have h16 : ¬ p false 2 3 := fun t => c140 h _x5 h15 _x16 t h2 _x10
  have h17 : ¬ p false 2 6 := fun t => c480 h _x5 h15 h3 t h12 _x10
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  exact c801 h h5 _x29 h18 h19 _x42 h14
theorem c8011 (_x10 : p false 1 5) (_x42 : p true 5 6) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h3 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h4 : ¬ p true 0 2 := fun t => c7943 h t _x26 _x39 _x29 _x9 _x17
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c7978 h t _x26 _x39 _x29 _x9 _x17)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c8000 h t _x26 _x39 _x29 _x9 _x17)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c8009 h t _x42 h7 h6 h5 _x26 _x39 h3 h2 _x29 h1 _x17)
  have h9 : ¬ p true 0 6 := fun t => c587 h t h8 h1 _x29 h0 _x42
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h3)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h13 : ¬ p false 4 6 := fun t => c490 h h12 h10 _x10 h11 h2 t
  have h14 : ¬ p false 3 4 := fun t => c8010 h t _x10 h8 _x42 h7 h5 h10 _x29 _x9 _x17
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : ¬ p true 4 5 := fun t => c2314 h h9 h15 h0 _x39 t h6 _x42
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h18 : ¬ p false 1 6 := fun t => c500 h h12 h10 h17 h2 h11 t
  have h19 : ¬ p false 5 6 := fun t => c382 h h12 h7 h11 h2 h17 t
  have h20 : ¬ p false 2 6 := fun t => c410 h h12 h7 _x10 h17 h2 t
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h22 : ¬ p true 0 3 := fun t => c577 h h8 t h0 _x42 h21 h1
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h22)
  have h24 : ¬ p false 2 3 := fun t => c66 h h23 h7 _x10 h17 h2 t
  have h25 : ¬ p false 1 3 := fun t => c96 h h23 h5 h2 h17 _x10 t
  exact c1712 h h25 h24 h14 _x17 h18 h20 h13 h19
theorem c8013 (_x10 : p false 1 5) (_x12 : p false 2 3) (_x11 : p false 1 6) (_x37 : p true 3 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : ¬ p true 0 6 := fun t => c611 h t _x26 _x31 _x29 _x37 _x41
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h2 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p false 0 2 := fun t => c326 h h1 t _x12 _x17 _x10 _x11
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p true 2 4 := fun t => c95 h _x26 h5 t _x37 _x29 _x31
  have h7 : ¬ p true 2 5 := fun t => c99 h _x25 h5 t _x31 _x29 _x37
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h10 : ¬ p false 4 5 := fun t => c858 h _x11 _x10 t h8 _x12 h3
  have h11 : ¬ p false 0 3 := fun t => c358 h h1 t _x12 h9 _x10 _x11
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h14 : ¬ p true 1 2 := fun t => c71 h _x26 h5 t _x29 _x37 h12
  exact c5465 h _x26 h14 _x37 _x30 _x31 h6 h7 h2 _x41 h12 h13 _x29 h5
theorem c8014 (_x34 : ¬ p true 2 4) (_x32 : ¬ p true 1 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : ¬ p true 1 2) (_x27 : ¬ p true 0 6) (_x37 : p true 3 4) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x30 : p true 1 4) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c1600 h t _x28 _x34 _x35 _x27 _x32 _x39 _x42)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c1590 h _x28 t _x34 _x35 _x27 _x32 _x39 _x42)
  exact c87 h _x26 h0 h1 _x37 _x30 _x31
theorem c8015 (_x35 : ¬ p true 2 5) (_x28 : ¬ p true 1 2) (_x11 : p false 1 6) (_x37 : p true 3 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : ¬ p true 0 6 := fun t => c611 h t _x26 _x31 _x29 _x37 _x41
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h5 : ¬ p false 0 3 := fun t => c364 h h2 t _x17 h4 h0 _x11
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p true 5 6 := fun t => c557 h _x25 h6 _x29 _x31 t _x41
  have h8 : ¬ p true 1 6 := fun t => c569 h _x26 h6 _x37 _x41 t _x31
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c8014 h t h8 h7 _x35 _x28 h1 _x37 h3 _x31 _x26 _x30)
  have h10 : ¬ p true 0 2 := fun t => c95 h _x26 t h9 _x37 _x29 _x31
  have h11 : ¬ p true 2 3 := fun t => c119 h _x26 h6 t h9 _x30 _x31
  exact c7292 h h1 h11 _x26 h8 h6 h7 _x31 _x35 h10 _x28 _x30
theorem c8016 (_x34 : p true 2 4) (_x35 : p true 2 5) (_x5 : ¬ p false 0 5) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x12 : p false 2 3) (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x18 : p false 3 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x9 : ¬ p false 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : ¬ p true 0 2 := fun t => c99 h _x25 t _x35 _x31 _x29 h0
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 0 1 := fun t => c39 h _x26 t _x29 h0 _x34 _x35
  have h4 : ¬ p true 0 3 := fun t => c113 h _x25 t _x29 _x31 _x35 _x34
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h7 : ¬ p false 2 5 := fun t => c266 h _x6 h5 _x7 t _x17 _x18
  have h8 : ¬ p false 5 6 := fun t => c262 h _x6 h5 _x7 _x12 _x17 t
  have h9 : ¬ p false 0 4 := fun t => c4881 h t h6 h5 h2
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c1775 h h9 _x9 _x16 t _x5 _x10 h7 h8)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c1785 h h9 _x9 t _x16 _x5 _x10 h7 h8)
  exact c148 h h6 h5 _x7 h11 h10 _x18
theorem c8017 (_x3 : p false 0 3) (_x13 : p false 2 4) (_x2 : p false 0 2) (_x5 : ¬ p false 0 5) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x11 : p false 1 6) (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x18 : p false 3 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x9 : ¬ p false 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : ¬ p false 0 4 := fun t => c246 h t _x3 _x18 _x11 _x7 _x13
  have h2 : ¬ p false 2 5 := fun t => c364 h _x6 _x3 _x17 t _x7 _x11
  have h3 : ¬ p false 5 6 := fun t => c320 h _x3 _x2 _x7 _x11 t _x17
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c1775 h h1 _x9 _x16 t _x5 _x10 h2 h3)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h6 : ¬ p false 0 1 := fun t => c148 h _x3 t _x7 _x13 h4 _x18
  have h7 : ¬ p true 0 1 := fun t => c505 h _x26 t _x29 h0 _x41 h5
  exact c1 h h6 h7
theorem c8018 (_x28 : ¬ p true 1 2) (_x12 : p false 2 3) (_x11 : p false 1 6) (_x16 : ¬ p false 3 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x9 : ¬ p false 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : ¬ p false 1 5 := fun t => c8013 h t _x12 _x11 h1 _x25 _x31 _x41 _x26 h0 _x29 _x17
  have h3 : ¬ p true 0 6 := fun t => c611 h t _x26 _x31 _x29 h1 _x41
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h8 : ¬ p false 0 5 := fun t => c380 h h4 t _x17 _x12 h7 _x11
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c8015 h t _x28 _x11 h1 _x25 _x31 _x41 _x26 h0 _x29 _x17)
  have h10 : ¬ p true 0 2 := fun t => c99 h _x25 t h9 _x31 _x29 h1
  have h11 : ¬ p true 2 3 := fun t => c133 h _x26 _x25 h0 _x29 t h9
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h13 : ¬ p true 2 4 := fun t => c8016 h t h9 h8 h7 h2 _x12 h4 _x16 h6 _x25 _x31 _x26 _x9 _x29 _x17
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : ¬ p false 0 3 := fun t => c8017 h t h14 h12 h8 h7 h2 _x11 h4 _x16 h6 _x41 _x26 _x9 _x29 _x17
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h17 : ¬ p true 5 6 := fun t => c557 h _x25 h16 _x29 _x31 t _x41
  have h18 : ¬ p true 1 6 := fun t => c569 h _x26 h16 h1 _x41 t _x31
  exact c1610 h h10 _x28 h11 h13 h3 h18 h5 h17
theorem c8019 (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x11 : p false 1 6) (_x37 : p true 3 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x9 : ¬ p false 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : ¬ p true 2 5 := fun t => c139 h _x26 _x25 _x37 _x29 _x28 t
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 0 6 := fun t => c611 h t _x26 _x31 _x29 _x37 _x41
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : ¬ p false 0 4 := fun t => c710 h h5 t h6 h1 _x17 h3
  have h8 : ¬ p true 2 6 := fun t => c489 h _x26 _x25 _x41 t _x28 _x31
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : ¬ p true 2 3 := fun t => c141 h _x26 _x25 _x37 t _x28 _x31
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h12 : ¬ p false 1 5 := fun t => c8013 h t _x12 _x11 _x37 _x25 _x31 _x41 _x26 h11 _x29 _x17
  have h13 : ¬ p true 5 6 := fun t => c557 h _x25 _x24 _x29 _x31 t _x41
  have h14 : ¬ p true 1 6 := fun t => c569 h _x26 _x24 _x37 _x41 t _x31
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c1595 h t h10 _x34 h0 h4 h14 h2 h13)
  have h17 : ¬ p true 4 5 := fun t => c71 h _x26 h16 _x28 _x29 _x37 t
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h19 : ¬ p false 0 3 := fun t => c670 h h5 t _x12 h6 h18 h15
  have h20 : ¬ p false 0 2 := fun t => c638 h h5 t h6 h18 _x17 h3
  have h21 : ¬ p false 0 5 := fun t => c738 h h5 t h18 h6 _x12 h3
  have h22 : ¬ p false 1 3 := fun t => c814 h _x11 t _x17 h18 h6 h9
  have h23 : ¬ p false 1 2 := fun t => c758 h _x11 t h6 h18 _x17 h3
  exact c886 h h20 h19 h7 h21 h23 h22 _x9 h12
theorem c8020 (_x34 : ¬ p true 2 4) (_x12 : p false 2 3) (_x11 : p false 1 6) (_x16 : ¬ p false 3 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x9 : ¬ p false 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c8018 h t _x12 _x11 _x16 _x25 _x31 _x41 _x26 _x9 _x29 _x17)
  have h2 : ¬ p true 2 5 := fun t => c139 h _x26 _x25 h0 _x29 h1 t
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : ¬ p true 2 6 := fun t => c489 h _x26 _x25 _x41 t h1 _x31
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : ¬ p false 1 5 := fun t => c8013 h t _x12 _x11 h0 _x25 _x31 _x41 _x26 h6 _x29 _x17
  have h8 : ¬ p true 0 6 := fun t => c611 h t _x26 _x31 _x29 h0 _x41
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h13 : ¬ p false 0 4 := fun t => c710 h h9 t h12 h3 _x17 h11
  have h14 : ¬ p true 0 3 := fun t => c8019 h t _x34 h1 _x12 _x11 h0 _x25 _x31 _x41 _x26 _x9 _x29 _x17
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : ¬ p false 1 2 := fun t => c364 h h9 h15 _x17 h3 t _x11
  have h17 : ¬ p false 4 6 := fun t => c690 h h9 h15 _x17 h3 h12 t
  have h18 : ¬ p false 0 1 := fun t => c300 h h15 t _x11 h5 h3 _x17
  have h19 : ¬ p false 4 5 := fun t => c694 h h9 h15 _x17 t h12 h5
  have h20 : p false 1 3 := Classical.byContradiction (fun t => c1283 h h18 h16 t h7 h13 _x16 h19 h17)
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c19 h h19 t)
  have h22 : ¬ p false 0 2 := fun t => c334 h h9 t h3 _x17 h20 _x11
  have h23 : ¬ p true 0 2 := fun t => c71 h _x26 t h1 _x29 h0 h21
  exact c2 h h22 h23
theorem c8021 (_x13 : p false 2 4) (_x8 : ¬ p false 1 3) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x3 : p false 0 3) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x10 : ¬ p false 1 5) (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x18 : p false 3 6) (_x17 : p false 3 5) : False := by
  have h0 : ¬ p false 0 4 := fun t => c710 h _x6 t _x13 _x14 _x17 _x18
  have h1 : ¬ p false 4 6 := fun t => c690 h _x6 _x3 _x17 _x14 _x13 t
  have h2 : ¬ p false 4 5 := fun t => c694 h _x6 _x3 _x17 t _x13 _x15
  exact c1283 h _x1 _x7 _x8 _x10 h0 _x16 h2 h1
theorem c8022 (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x8 : ¬ p false 1 3) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x2 : p false 0 2) (_x3 : p false 0 3) (_x15 : p false 2 6) (_x10 : ¬ p false 1 5) (_x16 : ¬ p false 3 4) (_x17 : p false 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c1286 h _x1 _x7 _x8 _x10 _x4 _x13 _x16 t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c1285 h _x1 _x7 _x8 _x10 _x4 _x13 _x16 t)
  exact c664 h _x3 _x2 _x15 h1 h0 _x17
theorem c8023 (_x12 : p false 2 3) (_x11 : p false 1 6) (_x16 : ¬ p false 3 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x9 : ¬ p false 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : ¬ p true 0 6 := fun t => c611 h t _x26 _x31 _x29 h0 _x41
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : ¬ p false 1 5 := fun t => c8013 h t _x12 _x11 h0 _x25 _x31 _x41 _x26 h5 _x29 _x17
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c8018 h t _x12 _x11 _x16 _x25 _x31 _x41 _x26 _x9 _x29 _x17)
  have h8 : ¬ p true 2 6 := fun t => c489 h _x26 _x25 _x41 t h7 _x31
  have h9 : ¬ p true 2 5 := fun t => c139 h _x26 _x25 h0 _x29 h7 t
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c8020 h t _x12 _x11 _x16 _x25 _x31 _x41 _x26 _x9 _x29 _x17)
  have h13 : ¬ p true 0 3 := fun t => c125 h _x26 t h0 h12 h7 _x31
  have h14 : ¬ p true 0 2 := fun t => c95 h _x26 t h12 h0 _x29 _x31
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h17 : ¬ p false 1 2 := fun t => c364 h h2 h15 _x17 h11 t _x11
  have h18 : ¬ p false 0 1 := fun t => c300 h h15 t _x11 h10 h11 _x17
  have h19 : ¬ p false 1 3 := fun t => c334 h h2 h16 h11 _x17 t _x11
  have h20 : ¬ p false 2 4 := fun t => c8021 h t h19 h18 h17 h15 h11 h10 h6 h2 _x16 h4 _x17
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c8022 h t h20 h19 h18 h17 h16 h15 h10 h6 _x16 _x17)
  have h22 : ¬ p false 4 5 := fun t => c724 h h2 h21 t _x17 _x12 h10
  have h23 : ¬ p false 4 6 := fun t => c648 h h21 h16 h11 _x17 h4 t
  exact c1282 h h18 h17 h19 h6 h20 _x16 h22 h23
theorem c8024 (_x11 : p false 1 6) (_x16 : ¬ p false 3 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x9 : ¬ p false 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : ¬ p false 2 3 := fun t => c8023 h t _x11 _x16 _x25 _x31 _x41 _x26 _x9 _x29 _x17
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p true 1 2 := fun t => c141 h _x26 _x25 h0 h3 t _x31
  have h5 : ¬ p true 2 5 := fun t => c133 h _x26 _x25 h1 _x29 h3 t
  exact c8015 h h5 h4 _x11 h0 _x25 _x31 _x41 _x26 h1 _x29 _x17
theorem c8025 (_x33 : p true 2 3) (_x3 : p false 0 3) (_x11 : ¬ p false 1 6) (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x18 : p false 3 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : ¬ p true 5 6 := fun t => c597 h _x26 _x25 h0 _x29 h1 t
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : ¬ p true 1 2 := fun t => c141 h _x26 _x25 h0 _x33 t _x31
  have h5 : ¬ p true 2 5 := fun t => c133 h _x26 _x25 _x30 _x29 _x33 t
  have h6 : ¬ p true 2 4 := fun t => c137 h _x26 _x25 t _x33 _x29 _x31
  have h7 : ¬ p true 0 2 := fun t => c87 h _x26 t _x33 h0 _x30 _x31
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h12 : ¬ p false 1 5 := fun t => c314 h _x6 h11 h8 t _x17 _x18
  have h13 : ¬ p false 0 1 := fun t => c266 h _x6 t h8 h9 _x17 _x18
  have h14 : ¬ p false 0 4 := fun t => c710 h _x6 t h10 h9 _x17 _x18
  have h15 : ¬ p false 4 6 := fun t => c690 h _x6 _x3 _x17 h9 h10 t
  have h16 : ¬ p false 4 5 := fun t => c638 h _x6 h11 h10 t _x17 _x18
  exact c7816 h h12 h13 _x11 h9 h15 h14 _x16 h16 h3 _x3 _x6
theorem c8026 (_x13 : p false 2 4) (_x7 : p false 1 2) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x21 : p false 5 6) (_x11 : ¬ p false 1 6) (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x18 : p false 3 6) (_x17 : p false 3 5) : False := by
  have h0 : ¬ p false 1 5 := fun t => c354 h _x6 _x3 _x12 _x7 t _x21
  have h1 : ¬ p false 0 1 := fun t => c266 h _x6 t _x7 _x14 _x17 _x18
  have h2 : ¬ p false 0 4 := fun t => c710 h _x6 t _x13 _x14 _x17 _x18
  have h3 : ¬ p false 4 6 := fun t => c690 h _x6 _x3 _x17 _x14 _x13 t
  have h4 : ¬ p false 4 5 := fun t => c670 h _x6 _x3 _x12 _x13 t _x21
  exact c7816 h h0 h1 _x11 _x14 h3 h2 _x16 h4 _x21 _x3 _x6
theorem c8027 (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x13 : ¬ p false 2 4) (_x10 : ¬ p false 1 5) (_x8 : ¬ p false 1 3) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x11 : ¬ p false 1 6) (_x16 : ¬ p false 3 4) (_x17 : p false 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c1271 h _x1 _x8 _x10 _x11 _x4 _x13 _x16 t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c1270 h _x1 _x8 _x10 _x11 _x4 _x13 _x16 t)
  exact c664 h _x3 _x2 _x15 h1 h0 _x17
theorem c8028 (_x7 : p false 1 2) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x11 : ¬ p false 1 6) (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x18 : p false 3 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : ¬ p true 5 6 := fun t => c597 h _x26 _x25 h0 _x29 h1 t
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : ¬ p false 0 1 := fun t => c266 h _x6 t _x7 _x14 _x17 _x18
  have h5 : ¬ p false 1 3 := fun t => c346 h _x6 _x3 t _x7 _x14 h3
  have h6 : ¬ p false 1 5 := fun t => c354 h _x6 _x3 _x12 _x7 t h3
  have h7 : ¬ p false 2 4 := fun t => c8026 h t _x7 _x14 _x12 _x3 h3 _x11 _x6 _x16 _x18 _x17
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : ¬ p true 2 6 := fun t => c481 h _x26 _x25 h8 t h1 _x31
  have h10 : ¬ p true 0 2 := fun t => c95 h _x26 t h8 h0 _x29 _x31
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c8027 h t h12 h11 h7 h6 h5 h4 _x3 _x11 _x16 _x17)
  have h14 : ¬ p false 4 5 := fun t => c724 h _x6 h13 t _x17 _x12 h11
  have h15 : ¬ p false 4 6 := fun t => c648 h h13 h12 _x14 _x17 _x18 t
  exact c1267 h h4 h5 h6 _x11 h7 _x16 h14 h15
theorem c8029 (_x4 : p false 0 4) (_x10 : ¬ p false 1 5) (_x8 : ¬ p false 1 3) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x21 : p false 5 6) (_x11 : ¬ p false 1 6) (_x6 : p false 0 6) (_x18 : p false 3 6) (_x17 : p false 3 5) : False := by
  have h0 : ¬ p false 0 1 := fun t => c3838 h _x18 _x12 _x8 _x21 _x14 _x7 _x6 _x4 _x3 t
  exact c5044 h _x4 _x17 _x11 _x10 h0 _x7 _x6 _x3 _x12 _x14 _x21 _x15
theorem c8030 (_x13 : ¬ p false 2 4) (_x4 : ¬ p false 0 4) (_x10 : ¬ p false 1 5) (_x8 : ¬ p false 1 3) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x14 : p false 2 5) (_x3 : p false 0 3) (_x21 : p false 5 6) (_x11 : ¬ p false 1 6) (_x16 : ¬ p false 3 4) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : ¬ p true 0 2 := fun t => c95 h _x26 t h1 h0 _x29 _x31
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c7498 h _x11 _x7 _x8 _x4 _x3 _x10 _x14 h3 t _x21 _x13)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c1265 h _x7 _x8 _x10 _x11 _x4 _x13 _x16 t)
  exact c664 h _x3 h3 _x15 h5 h4 _x17
theorem c8031 (_x10 : ¬ p false 1 5) (_x8 : ¬ p false 1 3) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x21 : p false 5 6) (_x11 : ¬ p false 1 6) (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x18 : p false 3 6) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : ¬ p false 0 4 := fun t => c8029 h t _x10 _x8 _x15 _x7 _x14 _x12 _x3 _x21 _x11 _x6 _x18 _x17
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c8030 h t h0 _x10 _x8 _x15 _x7 _x14 _x3 _x21 _x11 _x16 _x31 _x26 _x29 _x17)
  have h2 : ¬ p false 4 6 := fun t => c690 h _x6 _x3 _x17 _x14 h1 t
  have h3 : ¬ p false 4 5 := fun t => c670 h _x6 _x3 _x12 h1 t _x21
  exact c1263 h _x7 _x8 _x10 _x11 h0 _x16 h3 h2
theorem c8032 (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x7 : ¬ p false 1 2) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x21 : p false 5 6) (_x11 : ¬ p false 1 6) (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x17 : p false 3 5) : False := by
  have h0 : ¬ p false 4 6 := fun t => c690 h _x6 _x3 _x17 _x14 _x13 t
  have h1 : ¬ p false 4 5 := fun t => c670 h _x6 _x3 _x12 _x13 t _x21
  exact c1278 h _x1 _x7 _x8 _x11 _x4 _x16 h1 h0
theorem c8033 (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x8 : ¬ p false 1 3) (_x7 : ¬ p false 1 2) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x21 : p false 5 6) (_x11 : ¬ p false 1 6) (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) : False := by
  have h0 : ¬ p false 2 4 := fun t => c8032 h t _x4 _x1 _x8 _x7 _x14 _x12 _x3 _x21 _x11 _x6 _x16 _x17
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c1280 h _x1 _x7 _x8 _x11 _x4 h0 _x16 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c1281 h _x1 _x7 _x8 _x11 _x4 h0 _x16 t)
  exact c674 h _x6 _x3 _x12 _x14 h2 h1
theorem c8034 (_x8 : ¬ p false 1 3) (_x15 : p false 2 6) (_x17 : p false 3 5) (_x7 : ¬ p false 1 2) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x21 : p false 5 6) (_x11 : ¬ p false 1 6) (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x18 : p false 3 6) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c8031 h t _x8 _x15 _x7 _x14 _x12 _x3 _x21 _x11 _x6 _x16 _x18 _x31 _x26 _x29 _x17)
  have h1 : ¬ p false 0 1 := fun t => c294 h _x3 t h0 _x21 _x15 _x12
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c8033 h t h1 _x17 _x8 _x7 _x14 _x12 _x3 _x21 _x11 _x6 _x16)
  have h3 : ¬ p false 4 5 := fun t => c724 h _x6 h2 t _x17 _x12 _x15
  have h4 : ¬ p false 2 4 := fun t => c710 h _x6 h2 t _x14 _x17 _x18
  have h5 : ¬ p false 4 6 := fun t => c676 h h2 _x3 _x12 _x14 _x21 t
  exact c1277 h h1 _x7 _x8 _x11 h4 _x16 h3 h5
theorem c8035 (_x14 : p false 2 5) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x16 : ¬ p false 3 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : ¬ p true 0 3 := fun t => c569 h _x26 t h0 _x41 h1 _x31
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : ¬ p true 5 6 := fun t => c597 h _x26 _x25 h0 _x29 h1 t
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p true 0 6 := fun t => c611 h t _x26 _x31 _x29 h0 _x41
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h8 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 1 2 := fun t => c8028 h t _x14 _x12 h3 _x11 h7 _x16 h9 _x25 _x31 _x26 _x29 _x17
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h h10 t)
  have h12 : ¬ p true 2 6 := fun t => c489 h _x26 _x25 _x41 t h11 _x31
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : ¬ p false 1 3 := fun t => c5050 h _x17 _x11 h7 h3 _x12 _x14 t h5 h12
  exact c8034 h h14 h13 _x17 h10 _x14 _x12 h3 h5 _x11 h7 _x16 h9 _x31 _x26 _x29
theorem c8036 (_x16 : ¬ p false 3 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x9 : ¬ p false 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : ¬ p true 0 6 := fun t => c611 h t _x26 _x31 _x29 h3 _x41
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : ¬ p false 1 6 := fun t => c8024 h t _x16 _x25 _x31 _x41 _x26 _x9 _x29 _x17
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p true 5 6 := fun t => c597 h _x26 _x25 h3 _x29 h7 t
  have h9 : ¬ p true 0 3 := fun t => c569 h _x26 t h3 _x41 h7 _x31
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h12 : ¬ p true 2 3 := fun t => c8025 h t h11 h6 h5 _x16 h1 _x25 _x31 _x26 h2 _x29 _x17
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p false 2 5 := fun t => c8035 h t h13 h6 _x16 _x25 _x31 _x41 _x26 _x29 _x17
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : ¬ p true 2 6 := fun t => c809 h _x31 _x29 h3 _x41 t h15
  have h17 : ¬ p true 0 2 := fun t => c99 h _x25 t h15 _x31 _x29 h3
  have h18 : ¬ p true 1 2 := fun t => c487 h _x26 _x25 _x41 h7 t h15
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h21 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h18)
  have h22 : ¬ p false 1 5 := fun t => c362 h h5 h11 _x17 t h21 h19
  have h23 : ¬ p false 1 3 := fun t => c310 h h5 h20 h21 t _x17 h10
  have h24 : ¬ p false 0 1 := fun t => c262 h h5 t h21 h13 _x17 h10
  have h25 : p true 0 1 := Classical.byContradiction (fun t => c1 h h24 t)
  have h26 : ¬ p true 2 4 := fun t => c423 h _x26 h25 h7 _x41 t h15
  have h27 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h26)
  have h28 : ¬ p false 0 4 := fun t => c696 h t h11 _x17 h10 h19 h27
  have h29 : ¬ p false 4 6 := fun t => c644 h h11 h20 h27 t h10 _x17
  have h30 : ¬ p false 4 5 := fun t => c670 h h5 h11 h13 h27 t h10
  exact c1268 h h24 h23 h22 h6 h28 _x16 h30 h29
theorem c8037 (_x21 : p false 5 6) (_x2 : p false 0 2) (_x35 : p true 2 5) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x12 : p false 2 3) (_x32 : p true 1 6) (_x16 : p false 3 4) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x17 : p false 3 5) : False := by
  have h0 : ¬ p false 2 4 := fun t => c634 h _x6 _x2 t _x16 _x17 _x21
  have h1 : ¬ p false 0 1 := fun t => c262 h _x6 t _x7 _x12 _x17 _x21
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h0 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  exact c423 h _x26 h3 _x32 _x41 h2 _x35
theorem c8038 (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x32 : p true 1 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x9 : ¬ p false 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : ¬ p true 3 5 := fun t => c607 h _x26 _x25 _x41 _x32 _x29 t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c8036 h t _x25 _x31 _x41 _x26 _x9 _x29 _x17)
  have h2 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p true 0 2 := fun t => c453 h _x25 t h5 _x31 _x32 _x41
  have h7 : ¬ p true 1 2 := fun t => c487 h _x26 _x25 _x41 _x32 t h5
  have h8 : ¬ p true 2 6 := fun t => c473 h _x26 _x25 h4 _x32 t h5
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h11 : ¬ p false 1 5 := fun t => c314 h _x6 h9 _x7 t _x17 h3
  have h12 : ¬ p false 5 6 := fun t => c8037 h t h9 h5 _x7 _x6 _x12 _x32 h1 _x41 _x26 _x17
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 3 4 := fun t => c597 h _x26 _x25 t _x29 _x32 h13
  have h15 : ¬ p true 0 3 := fun t => c553 h _x26 t _x29 h4 _x41 h13
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c1453 h h6 h7 t h8 h15 h14 h0 h2)
  have h17 : ¬ p true 0 1 := fun t => c423 h _x26 t _x32 _x41 h16 h5
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h17)
  have h19 : ¬ p false 2 4 := fun t => c146 h _x6 h18 _x7 t h1 h3
  have h20 : ¬ p false 0 4 := fun t => c4881 h t _x3 h18 h9
  have h21 : ¬ p false 0 5 := fun t => c270 h t h18 _x7 h10 h3 _x17
  have h22 : ¬ p false 4 6 := fun t => c142 h _x6 h18 _x7 _x12 h1 t
  exact c1780 h h20 _x9 h19 h22 h21 h11 _x14 h12
theorem c8039 (_x35 : p true 2 5) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x22 : p true 0 1) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x30 : p true 1 4) : False := by
  have h0 : ¬ p true 0 2 := fun t => c453 h _x25 t _x35 _x31 _x32 _x41
  have h1 : ¬ p true 1 2 := fun t => c487 h _x26 _x25 _x41 _x32 t _x35
  have h2 : ¬ p true 2 6 := fun t => c473 h _x26 _x25 _x30 _x32 t _x35
  have h3 : ¬ p true 2 4 := fun t => c423 h _x26 _x22 _x32 _x41 t _x35
  exact c1453 h h0 h1 h3 h2 _x24 _x37 _x38 _x39
theorem c8040 (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x23 : ¬ p true 0 2) (_x35 : ¬ p true 2 5) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x22 : p true 0 1) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c1443 h _x23 _x34 _x35 t _x24 _x37 _x38 _x39)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c1458 h _x23 t _x34 _x35 _x24 _x37 _x38 _x39)
  exact c391 h _x26 _x22 h1 h0 _x41 _x40
theorem c8041 (_x23 : ¬ p true 0 2) (_x35 : ¬ p true 2 5) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x42 : p true 5 6) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x16 : p false 3 4) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : ¬ p false 4 5 := fun t => c650 h _x6 h1 _x14 t _x16 h0
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c8040 h t h3 _x23 _x35 _x24 _x37 _x22 _x38 _x39 _x41 _x26)
  have h5 : ¬ p true 2 6 := fun t => c415 h _x25 _x22 _x31 _x42 t h4
  have h6 : ¬ p true 1 2 := fun t => c477 h _x26 _x25 h4 t _x32 _x42
  exact c1448 h _x23 h6 _x35 h5 _x24 _x37 _x38 _x39
theorem c8042 (_x42 : p true 5 6) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x32 : p true 1 6) (_x16 : p false 3 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x30 : p true 1 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 5 := fun t => c607 h _x26 _x25 _x41 _x32 _x29 t
  have h1 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h2 : ¬ p true 3 4 := fun t => c597 h _x26 _x25 t _x29 _x32 _x42
  have h3 : ¬ p true 0 3 := fun t => c553 h _x26 t _x29 _x30 _x41 _x42
  have h4 : ¬ p true 2 5 := fun t => c8039 h t h3 h2 _x22 h0 _x32 h1 _x25 _x31 _x41 _x26 _x30
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c8041 h t h4 h3 h2 _x42 _x22 _x14 _x6 h0 _x32 _x16 h1 _x25 _x31 _x41 _x26)
  have h6 : ¬ p true 2 6 := fun t => c463 h _x26 h5 t _x41 _x30 _x31
  have h7 : ¬ p true 2 4 := fun t => c417 h h5 _x22 _x31 _x42 _x41 t
  have h8 : ¬ p true 1 2 := fun t => c433 h _x26 h5 t _x30 _x41 _x42
  exact c1438 h h8 h7 h4 h6 h3 h2 h0 h1
theorem c8043 (_x7 : p false 1 2) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x9 : ¬ p false 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c8036 h t _x25 _x31 _x41 _x26 _x9 _x29 _x17)
  have h2 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c8038 h t _x7 _x6 _x3 _x12 h0 _x25 _x31 _x41 _x26 _x9 _x29 _x17)
  have h6 : ¬ p false 0 1 := fun t => c266 h _x6 t _x7 h5 _x17 h3
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h8 : ¬ p true 5 6 := fun t => c8042 h t h7 h5 _x6 h0 h1 _x25 _x31 _x41 _x26 h4 _x29
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p false 2 4 := fun t => c682 h _x6 _x3 h1 t h5 h9
  have h11 : ¬ p false 1 3 := fun t => c346 h _x6 _x3 t _x7 h5 h9
  have h12 : ¬ p false 1 5 := fun t => c354 h _x6 _x3 _x12 _x7 t h9
  have h13 : ¬ p false 0 4 := fun t => c714 h _x6 t h1 _x12 h5 h9
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h15 : ¬ p true 2 6 := fun t => c481 h _x26 _x25 h14 t h0 _x31
  have h16 : ¬ p true 0 2 := fun t => c449 h _x26 t h14 _x41 h0 _x31
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h19 : ¬ p false 4 5 := fun t => c686 h _x6 _x3 h1 t h5 h17
  have h20 : ¬ p false 4 6 := fun t => c646 h _x6 h18 h5 _x17 h1 t
  exact c1269 h h6 h11 h12 _x11 h13 h10 h19 h20
theorem c8044 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x16 : p false 3 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 2 5 := fun t => c487 h _x26 _x25 _x41 h0 h1 t
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : ¬ p true 2 6 := fun t => c489 h _x26 _x25 _x41 t h1 _x31
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p false 4 5 := fun t => c686 h _x6 _x3 _x16 t h3 h5
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : ¬ p true 0 2 := fun t => c439 h _x26 t h1 h0 _x41 h7
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : ¬ p false 4 6 := fun t => c646 h _x6 h9 h3 _x17 _x16 t
  have h11 : ¬ p false 0 4 := fun t => c718 h _x6 t _x16 _x17 h3 h5
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : ¬ p true 5 6 := fun t => c8042 h t h12 h3 _x6 h0 _x16 _x25 _x31 _x41 _x26 _x30 _x29
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p false 2 4 := fun t => c682 h _x6 _x3 _x16 t h3 h14
  have h16 : ¬ p false 1 3 := fun t => c5050 h _x17 _x11 _x6 _x3 _x12 h3 t h14 h4
  exact c1279 h _x1 _x7 h16 _x11 h11 h15 h6 h10
theorem c8045 (_x6 : p false 0 6) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x9 : ¬ p false 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : ¬ p true 3 5 := fun t => c607 h _x26 _x25 _x41 h0 _x29 t
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c8036 h t _x25 _x31 _x41 _x26 _x9 _x29 _x17)
  have h3 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : ¬ p false 1 2 := fun t => c8043 h t _x6 _x3 _x12 _x11 _x25 _x31 _x41 _x26 _x9 _x29 _x17
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h5 t)
  have h7 : ¬ p true 2 6 := fun t => c489 h _x26 _x25 _x41 t h6 _x31
  have h8 : ¬ p true 2 5 := fun t => c487 h _x26 _x25 _x41 h0 h6 t
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h11 : ¬ p false 4 5 := fun t => c686 h _x6 _x3 h2 t h10 h9
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : ¬ p true 0 2 := fun t => c439 h _x26 t h6 h0 _x41 h12
  have h14 : ¬ p true 0 3 := fun t => c559 h _x26 t _x29 h0 _x41 h12
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h16 : ¬ p false 4 6 := fun t => c646 h _x6 h15 h10 _x17 h2 t
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c8044 h t h5 _x6 _x3 _x12 _x11 h2 _x25 _x31 _x41 _x26 h4 _x29 _x17)
  have h18 : ¬ p false 1 5 := fun t => c290 h _x6 h17 t _x17 _x12 h9
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c7031 h _x3 t h10 h18 h2 h16 h9 h17 h5 _x17 _x6)
  have h20 : ¬ p false 5 6 := fun t => c634 h _x6 h15 h19 h2 _x17 t
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h22 : ¬ p true 3 4 := fun t => c597 h _x26 _x25 t _x29 h0 h21
  have h23 : ¬ p true 2 4 := fun t => c477 h _x26 _x25 t h6 h0 h21
  exact c1443 h h13 h23 h8 h7 h14 h22 h1 h3
theorem c8046 (_x28 : p true 1 2) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x30 : p true 1 4) : False := by
  have h0 : ¬ p true 2 5 := fun t => c487 h _x26 _x25 _x41 _x32 _x28 t
  have h1 : ¬ p true 2 4 := fun t => c491 h _x27 _x26 _x31 _x28 t _x41
  have h2 : ¬ p true 0 2 := fun t => c433 h _x26 t _x28 _x30 _x41 _x42
  exact c1443 h h2 h1 h0 _x36 _x24 _x37 _x38 _x39
theorem c8047 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x24 : ¬ p true 0 3) (_x36 : ¬ p true 2 6) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x30 : p true 1 4) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c1453 h _x23 _x28 t _x36 _x24 _x37 _x38 _x39)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c1448 h _x23 _x28 t _x36 _x24 _x37 _x38 _x39)
  exact c497 h _x27 _x26 h1 h0 _x30 _x32
theorem c8048 (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 1 2 := fun t => c8046 h t _x24 _x42 _x36 _x37 _x27 _x38 _x32 _x39 _x25 _x31 _x41 _x26 _x30
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c8047 h t h0 _x24 _x36 _x37 _x27 _x38 _x32 _x39 _x26 _x30)
  have h2 : ¬ p true 2 5 := fun t => c451 h _x27 h1 t _x31 _x30 _x41
  have h3 : ¬ p true 2 4 := fun t => c445 h _x26 h1 t _x30 _x32 _x42
  exact c1438 h h0 h3 h2 _x36 _x24 _x37 _x38 _x39
theorem c8049 (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x27 : p true 0 6) (_x32 : p true 1 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x30 : p true 1 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c611 h _x27 _x26 _x31 _x29 t _x41
  have h1 : ¬ p true 3 5 := fun t => c607 h _x26 _x25 _x41 _x32 _x29 t
  have h2 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h3 : ¬ p true 0 3 := fun t => c553 h _x26 t _x29 _x30 _x41 _x42
  exact c8048 h h3 _x42 _x30 _x36 h0 _x27 h1 _x32 h2 _x25 _x31 _x41 _x26
theorem c8050 (_x36 : ¬ p true 2 6) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x9 : ¬ p false 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c8045 h t _x3 _x12 _x11 _x25 _x31 _x41 _x26 _x9 _x29 _x17
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h2 : ¬ p true 3 4 := fun t => c611 h h1 _x26 _x31 _x29 t _x41
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : ¬ p true 3 5 := fun t => c607 h _x26 _x25 _x41 h3 _x29 t
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c8036 h t _x25 _x31 _x41 _x26 _x9 _x29 _x17)
  have h6 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : ¬ p true 5 6 := fun t => c8049 h t _x36 h1 h3 _x25 _x31 _x41 _x26 h7 _x29
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p false 1 2 := fun t => c272 h _x3 _x1 t h8 h10 _x17
  have h12 : ¬ p false 1 5 := fun t => c294 h _x3 _x1 t h10 h8 _x12
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h h11 t)
  have h14 : ¬ p true 2 5 := fun t => c487 h _x26 _x25 _x41 h3 h13 t
  have h15 : ¬ p true 2 4 := fun t => c491 h h1 _x26 _x31 h13 t _x41
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h17 : ¬ p false 0 4 := fun t => c696 h t _x3 _x17 h10 h8 h16
  have h18 : ¬ p false 0 5 := fun t => c684 h t _x3 h5 h16 h8 h10
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c868 h t h17 h18 h0 h11 _x9 h12 _x11)
  have h20 : ¬ p false 4 5 := fun t => c668 h _x3 h19 h8 h10 t h5
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c19 h h20 t)
  have h22 : ¬ p true 0 2 := fun t => c439 h _x26 t h13 h3 _x41 h21
  have h23 : ¬ p true 0 3 := fun t => c559 h _x26 t _x29 h3 _x41 h21
  exact c1443 h h22 h15 h14 _x36 h23 h2 h4 h6
theorem c8051 (_x1 : p false 0 1) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x9 : ¬ p false 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c8045 h t _x3 _x12 _x11 _x25 _x31 _x41 _x26 _x9 _x29 _x17
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h2 : ¬ p true 3 4 := fun t => c611 h h1 _x26 _x31 _x29 t _x41
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : ¬ p true 3 5 := fun t => c607 h _x26 _x25 _x41 h3 _x29 t
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c8036 h t _x25 _x31 _x41 _x26 _x9 _x29 _x17)
  have h6 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c8050 h t _x1 _x3 _x12 _x11 _x25 _x31 _x41 _x26 _x9 _x29 _x17)
  have h9 : ¬ p true 1 2 := fun t => c489 h _x26 _x25 _x41 h8 t _x31
  have h10 : ¬ p true 2 5 := fun t => c473 h _x26 _x25 h7 h3 h8 t
  have h11 : ¬ p true 0 2 := fun t => c463 h _x26 t h8 _x41 h7 _x31
  have h12 : ¬ p true 2 4 := fun t => c481 h _x26 _x25 t h8 h3 _x31
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c1458 h h11 h9 h12 h10 t h2 h4 h6)
  have h16 : ¬ p false 4 5 := fun t => c32 h _x3 _x1 h13 h14 t h5
  have h17 : ¬ p true 4 5 := fun t => c555 h h1 h15 _x29 _x31 t _x41
  exact c19 h h16 h17
theorem c8052 (_x36 : p true 2 6) (_x27 : p true 0 6) (_x3 : p false 0 3) (_x32 : p true 1 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x30 : p true 1 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c611 h _x27 _x26 _x31 _x29 t _x41
  have h1 : ¬ p true 3 5 := fun t => c607 h _x26 _x25 _x41 _x32 _x29 t
  have h2 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 1 2 := fun t => c489 h _x26 _x25 _x41 _x36 t _x31
  have h5 : ¬ p true 2 5 := fun t => c473 h _x26 _x25 _x30 _x32 _x36 t
  have h6 : ¬ p true 0 2 := fun t => c463 h _x26 t _x36 _x41 _x30 _x31
  have h7 : ¬ p true 2 4 := fun t => c481 h _x26 _x25 t _x36 _x32 _x31
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c1458 h h6 h4 h7 h5 t h0 h1 h2)
  have h11 : ¬ p true 5 6 := fun t => c557 h _x25 h10 _x29 _x31 t _x41
  have h12 : ¬ p true 4 5 := fun t => c555 h _x27 h10 _x29 _x31 t _x41
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  exact c640 h _x3 h8 h9 h14 h13 h3
theorem c8053 (_x7 : p false 1 2) (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x9 : ¬ p false 1 4) : False := by
  have h0 : ¬ p false 1 3 := fun t => c788 h t _x7 _x15 _x21 _x19 _x16
  have h1 : ¬ p false 1 5 := fun t => c778 h t _x7 _x15 _x18 _x16 _x19
  exact c867 h _x2 _x4 _x5 _x6 h0 _x9 h1 _x11
theorem c8054 (_x24 : p true 0 3) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x6 : ¬ p false 0 6) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x9 : ¬ p false 1 4) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : ¬ p true 4 5 := fun t => c555 h h0 _x24 _x29 _x31 t _x41
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : ¬ p false 0 2 := fun t => c668 h _x3 t _x15 _x21 h3 _x16
  have h5 : ¬ p false 0 4 := fun t => c680 h t _x3 _x12 _x15 _x21 h3
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h7 : ¬ p true 2 4 := fun t => c217 h _x24 h6 t _x41 h1 _x29
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c684 h t _x3 _x16 h8 _x15 _x21
  have h10 : ¬ p false 1 2 := fun t => c8053 h t h9 h5 h4 h3 _x21 _x15 _x6 _x11 _x16 _x18 _x9
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c870 h h4 h5 h9 _x6 h10 t _x9 _x11)
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c868 h h4 h5 h9 _x6 h10 _x9 t _x11)
  exact c818 h h12 h11 _x18 _x15 h8 h3
theorem c8055 (_x19 : p false 4 5) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x6 : ¬ p false 0 6) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x9 : ¬ p false 1 4) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : ¬ p false 0 2 := fun t => c668 h _x3 t _x15 _x21 _x19 _x16
  have h2 : ¬ p false 0 4 := fun t => c680 h t _x3 _x12 _x15 _x21 _x19
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h4 : ¬ p true 2 4 := fun t => c449 h _x26 h3 t _x41 h0 _x31
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c684 h t _x3 _x16 h5 _x15 _x21
  have h7 : ¬ p false 1 2 := fun t => c8053 h t h6 h2 h1 _x19 _x21 _x15 _x6 _x11 _x16 _x18 _x9
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c870 h h1 h2 h6 _x6 h7 t _x9 _x11)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c868 h h1 h2 h6 _x6 h7 _x9 t _x11)
  exact c818 h h9 h8 _x18 _x15 h5 _x19
theorem c8056 (_x23 : p true 0 2) (_x40 : p true 4 5) (_x35 : ¬ p true 2 5) (_x24 : ¬ p true 0 3) (_x36 : ¬ p true 2 6) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 2 4 := fun t => c449 h _x26 _x23 t _x41 _x32 _x31
  have h1 : ¬ p true 1 2 := fun t => c439 h _x26 _x23 t _x32 _x41 _x40
  exact c1438 h h1 h0 _x35 _x36 _x24 _x37 _x38 _x39
theorem c8057 (_x3 : p false 0 3) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x9 : ¬ p false 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : ¬ p true 3 5 := fun t => c607 h _x26 _x25 _x41 h0 _x29 t
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c8036 h t _x25 _x31 _x41 _x26 _x9 _x29 _x17)
  have h3 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : ¬ p false 0 6 := fun t => c8045 h t _x3 _x12 _x11 _x25 _x31 _x41 _x26 _x9 _x29 _x17
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : ¬ p true 3 4 := fun t => c611 h h7 _x26 _x31 _x29 t _x41
  have h9 : ¬ p false 0 1 := fun t => c8051 h t _x3 _x12 _x11 _x25 _x31 _x41 _x26 _x9 _x29 _x17
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h11 : ¬ p true 2 6 := fun t => c8052 h t h7 _x3 h0 _x25 _x31 _x41 _x26 h5 _x29
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : ¬ p true 5 6 := fun t => c8049 h t h11 h7 h0 _x25 _x31 _x41 _x26 h5 _x29
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p true 0 3 := fun t => c8054 h t h14 h12 h6 _x3 _x12 _x11 h2 h4 _x31 _x41 _x9 _x29
  have h16 : ¬ p true 2 5 := fun t => c8039 h t h15 h8 h10 h1 h0 h3 _x25 _x31 _x41 _x26 h5
  have h17 : ¬ p false 4 5 := fun t => c8055 h t h14 h12 h6 _x3 _x12 _x11 h2 h4 _x31 _x41 _x26 _x9
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h19 : ¬ p true 0 2 := fun t => c8056 h t h18 h16 h15 h11 h8 h1 h0 h3 _x31 _x41 _x26
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c1443 h h19 t h16 h11 h15 h8 h1 h3)
  have h21 : p true 1 2 := Classical.byContradiction (fun t => c1448 h h19 t h16 h11 h15 h8 h1 h3)
  exact c501 h h7 _x26 h18 h20 h21 h0
theorem c8058 (_x7 : p false 1 2) (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x11 : ¬ p false 1 6) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x9 : ¬ p false 1 4) : False := by
  have h0 : ¬ p false 1 3 := fun t => c788 h t _x7 _x15 _x21 _x19 _x16
  have h1 : ¬ p false 1 5 := fun t => c778 h t _x7 _x15 _x18 _x16 _x19
  exact c5630 h _x5 _x6 _x9 h1 h0 _x11 _x21 _x4 _x16 _x19 _x15
theorem c8059 (_x2 : p false 0 2) (_x6 : ¬ p false 0 6) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x9 : ¬ p false 1 4) (_x17 : p false 3 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p false 0 4 := fun t => c666 h t _x2 _x15 _x21 _x17 _x16
  have h2 : ¬ p false 0 5 := fun t => c658 h t _x2 _x15 _x18 _x16 _x19
  have h3 : ¬ p false 1 2 := fun t => c8058 h t h2 h1 _x6 _x15 _x19 _x21 _x11 _x16 _x18 _x9
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c5129 h _x3 _x11 _x19 h1 _x9 t _x16 h2 _x21 h3 _x12)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c863 h _x3 h1 h2 _x6 h3 _x9 t _x11)
  have h7 : ¬ p true 2 4 := fun t => c491 h h0 _x26 _x31 h4 t _x41
  have h8 : ¬ p false 2 4 := fun t => c804 h h6 h5 _x16 t _x15 _x21
  exact c13 h h8 h7
theorem c8060 (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x13 : p false 2 4) (_x2 : ¬ p false 0 2) (_x6 : ¬ p false 0 6) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x12 : p false 2 3) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x9 : ¬ p false 1 4) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : ¬ p false 0 5 := fun t => c5139 h _x15 _x13 _x16 _x19 _x3 t _x10 h1 _x21 _x7 _x12 h0
  have h3 : ¬ p false 1 3 := fun t => c804 h _x10 t _x16 _x13 _x15 _x21
  exact c5085 h h3 _x9 _x6 _x2 h2 _x18 _x3 _x13 _x19 _x7 _x12
theorem c8061 (_x7 : ¬ p false 1 2) (_x13 : p false 2 4) (_x2 : ¬ p false 0 2) (_x6 : ¬ p false 0 6) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x9 : ¬ p false 1 4) (_x17 : p false 3 5) : False := by
  have h0 : ¬ p false 1 5 := fun t => c8060 h t _x7 _x13 _x2 _x6 _x15 _x19 _x21 _x3 _x12 _x16 _x18 _x9
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c873 h _x2 _x3 t _x6 _x7 _x9 h0 _x11)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c878 h _x2 _x3 t _x6 _x7 _x9 h0 _x11)
  exact c712 h h1 h2 _x13 _x15 _x18 _x17
theorem c8062 (_x13 : p false 2 4) (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x9 : ¬ p false 1 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c8061 h t _x13 _x2 _x6 _x15 _x19 _x21 _x3 _x12 _x11 _x16 _x18 _x9 _x17)
  have h1 : ¬ p false 1 3 := fun t => c788 h t h0 _x15 _x21 _x19 _x16
  have h2 : ¬ p false 1 5 := fun t => c778 h t h0 _x15 _x18 _x16 _x19
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c877 h _x2 _x3 t _x6 h1 _x9 h2 _x11)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5612 h _x18 _x3 _x11 t h1 _x21 _x6 h2 h3 _x19 h0 _x12)
  exact c712 h h4 h3 _x13 _x15 _x18 _x17
theorem c8063 (_x6 : ¬ p false 0 6) (_x15 : p false 2 6) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x9 : ¬ p false 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : ¬ p false 0 3 := fun t => c8057 h t _x12 _x11 _x25 _x31 _x41 _x26 _x9 _x29 _x17
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : ¬ p true 4 5 := fun t => c559 h _x26 h2 _x29 h0 _x41 t
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : ¬ p true 5 6 := fun t => c557 h _x25 h2 _x29 _x31 t _x41
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c8036 h t _x25 _x31 _x41 _x26 _x9 _x29 _x17)
  have h8 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 0 2 := fun t => c8059 h t _x6 _x15 h4 h6 h1 _x12 _x11 h7 h9 _x31 _x41 _x26 _x9 _x17
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p true 2 4 := fun t => c217 h h2 h11 t _x41 h0 _x29
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  exact c8062 h h13 h10 _x17 _x6 _x15 h4 h6 h1 _x12 _x11 h7 h9 _x9
theorem c8064 (_x7 : p false 1 2) (_x14 : p false 2 5) (_x4 : ¬ p false 0 4) (_x6 : p false 0 6) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x9 : ¬ p false 1 4) : False := by
  have h0 : ¬ p false 1 3 := fun t => c788 h t _x7 _x15 _x21 _x19 _x16
  have h1 : ¬ p false 1 5 := fun t => c778 h t _x7 _x15 _x18 _x16 _x19
  exact c5629 h _x6 _x9 h1 h0 _x11 _x21 _x14 _x4 _x16 _x19 _x15 _x12
theorem c8065 (_x15 : p false 2 6) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x9 : ¬ p false 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : ¬ p false 0 3 := fun t => c8057 h t _x12 _x11 _x25 _x31 _x41 _x26 _x9 _x29 _x17
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : ¬ p true 4 5 := fun t => c559 h _x26 h2 _x29 h0 _x41 t
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : ¬ p true 5 6 := fun t => c557 h _x25 h2 _x29 _x31 t _x41
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c8036 h t _x25 _x31 _x41 _x26 _x9 _x29 _x17)
  have h8 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c8063 h t _x15 _x12 _x11 _x25 _x31 _x41 _x26 _x9 _x29 _x17)
  have h11 : ¬ p false 0 5 := fun t => c740 h h10 t h4 h7 _x12 _x15
  have h12 : ¬ p false 0 2 := fun t => c622 h h10 t _x12 h7 h4 h6
  have h13 : ¬ p false 0 4 := fun t => c724 h h10 t h4 _x17 _x12 _x15
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h15 : ¬ p true 2 4 := fun t => c217 h h2 h14 t _x41 h0 _x29
  have h16 : ¬ p true 2 5 := fun t => c453 h _x25 h14 t _x31 h0 _x41
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h19 : ¬ p false 1 2 := fun t => c8064 h t h18 h13 h10 _x15 h4 h6 _x12 _x11 h7 h9 _x9
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c883 h h12 h1 h13 h11 h19 _x9 t _x11)
  have h21 : p false 1 3 := Classical.byContradiction (fun t => c5129 h h1 _x11 h4 h13 _x9 t h7 h11 h6 h19 _x12)
  exact c804 h h20 h21 h7 h17 _x15 h6
theorem c8066 (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x9 : ¬ p false 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c8036 h t _x25 _x31 _x41 _x26 _x9 _x29 _x17)
  have h2 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : ¬ p false 0 3 := fun t => c8057 h t _x12 _x11 _x25 _x31 _x41 _x26 _x9 _x29 _x17
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p true 5 6 := fun t => c557 h _x25 h6 _x29 _x31 t _x41
  have h8 : ¬ p true 4 5 := fun t => c559 h _x26 h6 _x29 h0 _x41 t
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h11 : ¬ p false 2 6 := fun t => c8065 h t _x12 _x11 _x25 _x31 _x41 _x26 _x9 _x29 _x17
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p true 1 2 := fun t => c489 h _x26 _x25 _x41 h12 t _x31
  have h14 : ¬ p true 2 5 := fun t => c473 h _x26 _x25 h4 h0 h12 t
  have h15 : ¬ p true 0 2 := fun t => c463 h _x26 t h12 _x41 h4 _x31
  have h16 : ¬ p true 2 4 := fun t => c481 h _x26 _x25 t h12 h0 _x31
  have h17 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h13)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h21 : ¬ p false 1 5 := fun t => c756 h t h17 h20 h1 h3 h9
  have h22 : ¬ p false 1 3 := fun t => c760 h t h17 h20 h10 h9 h3
  have h23 : ¬ p false 0 4 := fun t => c654 h t h19 h18 h9 h3 h1
  have h24 : ¬ p false 0 6 := fun t => c622 h t h19 _x12 h1 h10 h9
  have h25 : ¬ p false 0 5 := fun t => c636 h t h19 h20 h1 h3 h9
  exact c862 h h5 h23 h25 h24 h22 _x9 h21 _x11
theorem c8067 (_x36 : p true 2 6) (_x14 : p false 2 5) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x16 : p false 3 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c489 h _x26 _x25 _x41 _x36 t _x31
  have h1 : ¬ p true 0 3 := fun t => c361 h _x26 t _x33 _x36 _x32 _x31
  have h2 : ¬ p true 0 1 := fun t => c157 h _x25 t _x29 _x33 _x36 _x41
  have h3 : ¬ p true 4 5 := fun t => c799 h _x31 _x29 _x33 _x36 _x41 t
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h0)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  exact c32 h h5 h6 h4 _x14 h7 _x16
theorem c8068 (_x19 : p false 4 5) (_x11 : ¬ p false 1 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x9 : ¬ p false 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c8036 h t _x25 _x31 _x41 _x26 _x9 _x29 _x17)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : ¬ p false 2 3 := fun t => c8066 h t _x11 _x25 _x31 _x41 _x26 _x9 _x29 _x17
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : ¬ p true 2 5 := fun t => c133 h _x26 _x25 h4 _x29 h3 t
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : ¬ p true 2 6 := fun t => c8067 h t h6 h3 h1 h0 _x25 _x31 _x41 _x26 _x29
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : ¬ p true 0 2 := fun t => c205 h _x25 t h3 _x29 h1 _x41
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : ¬ p true 2 4 := fun t => c137 h _x26 _x25 t h3 _x29 _x31
  have h12 : ¬ p true 3 5 := fun t => c607 h _x26 _x25 _x41 h1 _x29 t
  have h13 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p false 0 6 := fun t => c650 h t h10 h6 _x19 h0 h14
  have h16 : ¬ p false 0 5 := fun t => c658 h t h10 h8 h14 h0 _x19
  have h17 : ¬ p false 0 4 := fun t => c660 h t h10 h8 h14 _x17 _x19
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h19 : ¬ p true 3 4 := fun t => c611 h h18 _x26 _x31 _x29 t _x41
  have h20 : ¬ p true 5 6 := fun t => c8049 h t h7 h18 h1 _x25 _x31 _x41 _x26 h4 _x29
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c1443 h h9 h11 h5 h7 t h19 h12 h13)
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h23 : ¬ p true 1 2 := fun t => c237 h _x25 h21 h3 t h1 _x41
  have h24 : ¬ p false 1 2 := fun t => c8058 h t h16 h17 h15 h8 _x19 h22 _x11 h0 h14 _x9
  exact c7 h h24 h23
theorem c8069 (_x11 : ¬ p false 1 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x9 : ¬ p false 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c8036 h t _x25 _x31 _x41 _x26 _x9 _x29 _x17)
  have h1 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : ¬ p true 3 5 := fun t => c607 h _x26 _x25 _x41 h3 _x29 t
  have h5 : ¬ p false 2 3 := fun t => c8066 h t _x11 _x25 _x31 _x41 _x26 _x9 _x29 _x17
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : ¬ p true 2 5 := fun t => c133 h _x26 _x25 h2 _x29 h6 t
  have h8 : ¬ p true 2 4 := fun t => c137 h _x26 _x25 t h6 _x29 _x31
  have h9 : ¬ p true 0 2 := fun t => c205 h _x25 t h6 _x29 h3 _x41
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h13 : ¬ p true 2 6 := fun t => c8067 h t h10 h6 h3 h0 _x25 _x31 _x41 _x26 _x29
  have h14 : ¬ p false 4 5 := fun t => c8068 h t _x11 _x25 _x31 _x41 _x26 _x9 _x29 _x17
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h16 : ¬ p true 0 3 := fun t => c559 h _x26 t _x29 h3 _x41 h15
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c1443 h h9 h8 h7 h13 h16 t h4 h1)
  have h18 : ¬ p true 0 6 := fun t => c611 h t _x26 _x31 _x29 h17 _x41
  have h19 : ¬ p true 5 6 := fun t => c597 h _x26 _x25 h17 _x29 h3 t
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h18)
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  exact c634 h h20 h12 h11 h0 _x17 h21
theorem c8071 (_x23 : ¬ p true 0 2) (_x34 : ¬ p true 2 4) (_x24 : ¬ p true 0 3) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x16 : p false 3 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 3 5 := fun t => c607 h _x26 _x25 _x41 _x32 _x29 t
  have h2 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c1443 h _x23 _x34 _x35 _x36 _x24 t h1 h2)
  have h5 : ¬ p true 0 6 := fun t => c611 h t _x26 _x31 _x29 h4 _x41
  have h6 : ¬ p true 5 6 := fun t => c597 h _x26 _x25 h4 _x29 _x32 t
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  exact c634 h h7 h3 h0 _x16 _x17 h8
theorem c8072 (_x23 : p true 0 2) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x11 : p false 1 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c559 h _x26 t _x29 _x32 _x41 _x40
  have h1 : ¬ p true 3 5 := fun t => c607 h _x26 _x25 _x41 _x32 _x29 t
  have h2 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h3 : ¬ p true 1 2 := fun t => c439 h _x26 _x23 t _x32 _x41 _x40
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c8056 h _x23 _x40 _x35 h0 _x36 t h1 _x32 h2 _x31 _x41 _x26)
  exact c8015 h _x35 h3 _x11 h4 _x25 _x31 _x41 _x26 _x30 _x29 _x17
theorem c8073 (_x37 : p true 3 4) (_x2 : p false 0 2) (_x32 : p true 1 6) (_x14 : p false 2 5) (_x19 : ¬ p false 4 5) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x16 : p false 3 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : ¬ p true 0 3 := fun t => c559 h _x26 t _x29 _x32 _x41 h0
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p false 1 5 := fun t => c332 h h2 _x2 _x14 t _x11 h4
  have h6 : ¬ p false 0 1 := fun t => c300 h h2 t _x11 _x15 _x14 _x17
  have h7 : ¬ p true 0 6 := fun t => c611 h t _x26 _x31 _x29 _x37 _x41
  have h8 : ¬ p true 5 6 := fun t => c597 h _x26 _x25 _x37 _x29 _x32 t
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h11 : ¬ p false 0 4 := fun t => c718 h h9 t _x16 _x17 _x14 _x15
  have h12 : ¬ p false 4 6 := fun t => c646 h h9 _x2 _x14 _x17 _x16 t
  have h13 : ¬ p false 1 2 := fun t => c364 h h9 h2 _x17 _x14 t _x11
  have h14 : ¬ p false 1 3 := fun t => c334 h h9 _x2 _x14 _x17 t _x11
  have h15 : ¬ p false 2 4 := fun t => c682 h h9 h2 _x16 t _x14 h10
  exact c1284 h h6 h13 h14 h5 h11 h15 _x19 h12
theorem c8074 (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x19 : ¬ p false 4 5) (_x36 : ¬ p true 2 6) (_x11 : p false 1 6) (_x16 : p false 3 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p true 3 5 := fun t => c607 h _x26 _x25 _x41 _x32 _x29 t
  have h6 : ¬ p true 0 3 := fun t => c559 h _x26 t _x29 _x32 _x41 h1
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : ¬ p false 0 1 := fun t => c300 h h7 t _x11 h2 h0 _x17
  have h9 : ¬ p true 0 2 := fun t => c8072 h t _x32 _x35 h1 _x36 _x11 _x25 _x31 _x41 _x26 _x30 _x29 _x17
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c8071 h h9 t h6 _x32 _x35 _x36 _x16 _x25 _x31 _x41 _x26 _x29 _x17)
  have h12 : ¬ p false 1 5 := fun t => c332 h h7 h10 h0 t _x11 h4
  have h13 : ¬ p true 3 4 := fun t => c8073 h t h10 _x32 h0 _x19 h2 _x11 _x16 _x25 _x31 _x41 _x26 _x29 _x17
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c1448 h h9 t _x35 _x36 h6 h13 h5 h3)
  have h15 : ¬ p true 0 6 := fun t => c491 h t _x26 _x31 h14 h11 _x41
  have h16 : ¬ p true 5 6 := fun t => c477 h _x26 _x25 h11 h14 _x32 t
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h15)
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h19 : ¬ p false 0 4 := fun t => c718 h h17 t _x16 _x17 h0 h2
  have h20 : ¬ p false 4 6 := fun t => c646 h h17 h10 h0 _x17 _x16 t
  have h21 : ¬ p false 1 2 := fun t => c364 h h17 h7 _x17 h0 t _x11
  have h22 : ¬ p false 1 3 := fun t => c334 h h17 h10 h0 _x17 t _x11
  have h23 : ¬ p false 2 4 := fun t => c682 h h17 h7 _x16 t h0 h18
  exact c1284 h h8 h21 h22 h12 h19 h23 _x19 h20
theorem c8075 (_x13 : ¬ p false 2 4) (_x20 : ¬ p false 4 6) (_x4 : ¬ p false 0 4) (_x6 : p false 0 6) (_x23 : ¬ p true 0 2) (_x32 : ¬ p true 1 6) (_x35 : ¬ p true 2 5) (_x19 : ¬ p false 4 5) (_x11 : p false 1 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : ¬ p false 1 3 := fun t => c334 h _x6 h0 h1 _x17 t _x11
  have h3 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p false 0 1 := fun t => c304 h h0 t _x11 h4 _x17 h1
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h9 : ¬ p true 2 3 := fun t => c137 h _x26 _x25 h8 t _x29 _x31
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : ¬ p false 1 5 := fun t => c326 h _x6 h0 h10 _x17 t _x11
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c1284 h h5 t h2 h11 _x4 _x13 _x19 _x20)
  have h13 : ¬ p false 0 3 := fun t => c364 h _x6 t _x17 h1 h12 _x11
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c557 h _x25 h14 _x29 _x31 t _x41
  have h16 : ¬ p true 1 2 := fun t => c107 h _x26 h14 _x29 t h8 h7
  have h17 : ¬ p true 0 6 := fun t => c555 h t h14 _x29 _x31 h7 _x41
  exact c6925 h h16 h15 h17 h3 _x31 h6 _x23 h14 h7 _x35 _x32
theorem c8076 (_x42 : p true 5 6) (_x37 : ¬ p true 3 4) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x35 : ¬ p true 2 5) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x30 : p true 1 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c553 h _x26 t _x29 _x30 _x41 _x42
  have h1 : ¬ p true 3 5 := fun t => c509 h _x25 _x22 _x29 t _x42 _x41
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c8040 h t _x40 _x23 _x35 h0 _x37 _x22 h1 _x39 _x41 _x26)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c1448 h _x23 t _x35 _x36 h0 _x37 h1 _x39)
  exact c385 h _x26 _x22 h3 h2 _x41 _x42
theorem c8077 (_x24 : ¬ p true 0 3) (_x21 : p false 5 6) (_x37 : ¬ p true 3 4) (_x23 : ¬ p true 0 2) (_x35 : ¬ p true 2 5) (_x19 : ¬ p false 4 5) (_x36 : ¬ p true 2 6) (_x11 : p false 1 6) (_x16 : p false 3 4) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : ¬ p false 0 4 := fun t => c654 h t h1 h0 _x21 h2 _x16
  have h4 : ¬ p false 0 1 := fun t => c304 h h1 t _x11 h2 _x17 h0
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h6 : ¬ p false 1 5 := fun t => c332 h h5 h1 h0 t _x11 h2
  have h7 : ¬ p false 1 2 := fun t => c320 h h5 h1 t _x11 _x21 _x17
  have h8 : ¬ p false 1 3 := fun t => c336 h h5 h1 h0 _x21 _x11 t
  have h9 : ¬ p false 4 6 := fun t => c656 h h5 h1 h0 _x21 t _x16
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h h7 t)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c1284 h h4 h7 h8 h6 h3 t _x19 h9)
  have h12 : ¬ p false 0 6 := fun t => c634 h t h1 h11 _x16 _x17 _x21
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h14 : ¬ p true 3 5 := fun t => c615 h h13 _x26 t _x29 _x30 _x41
  have h15 : ¬ p true 2 4 := fun t => c491 h h13 _x26 _x31 h10 t _x41
  exact c1443 h _x23 h15 _x35 _x36 _x24 _x37 h14 _x39
theorem c8078 (_x37 : ¬ p true 3 4) (_x23 : ¬ p true 0 2) (_x35 : ¬ p true 2 5) (_x19 : ¬ p false 4 5) (_x36 : ¬ p true 2 6) (_x11 : p false 1 6) (_x16 : p false 3 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : ¬ p false 0 1 := fun t => c304 h h3 t _x11 h1 _x17 h2
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h6 : ¬ p true 1 6 := fun t => c8074 h t _x35 _x19 _x36 _x11 _x16 _x25 _x31 _x41 _x26 _x30 _x29 _x17
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p true 5 6 := fun t => c8076 h t _x37 h5 _x23 _x35 h7 _x36 h0 _x25 _x41 _x26 _x30 _x29
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c8077 h t h9 _x37 _x23 _x35 _x19 _x36 _x11 _x16 h0 _x31 _x41 _x26 _x30 _x29 _x17)
  have h11 : ¬ p true 0 6 := fun t => c555 h t h10 _x29 _x31 h7 _x41
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c6925 h t h8 h11 h0 _x31 h5 _x23 h10 h7 _x35 h6)
  have h13 : ¬ p true 2 3 := fun t => c117 h _x25 h10 t h12 _x31 h7
  have h14 : ¬ p true 2 4 := fun t => c107 h _x26 h10 _x29 h12 t h7
  exact c1595 h _x23 h13 h14 _x35 h11 h6 h0 h8
theorem c8079 (_x23 : ¬ p true 0 2) (_x35 : ¬ p true 2 5) (_x19 : ¬ p false 4 5) (_x36 : ¬ p true 2 6) (_x11 : p false 1 6) (_x16 : p false 3 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : ¬ p true 1 6 := fun t => c8074 h t _x35 _x19 _x36 _x11 _x16 _x25 _x31 _x41 _x26 _x30 _x29 _x17
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h6 : ¬ p false 0 1 := fun t => c304 h h5 t _x11 h4 _x17 h1
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c8078 h t _x23 _x35 _x19 _x36 _x11 _x16 _x25 _x31 _x41 _x26 _x30 _x29 _x17)
  have h9 : ¬ p true 0 6 := fun t => c611 h t _x26 _x31 _x29 h8 _x41
  have h10 : ¬ p true 5 6 := fun t => c505 h _x26 h7 _x29 h8 _x41 t
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h13 : ¬ p false 0 4 := fun t => c718 h h11 t _x16 _x17 h1 h2
  have h14 : ¬ p false 4 6 := fun t => c646 h h11 h5 h1 _x17 _x16 t
  have h15 : ¬ p false 2 4 := fun t => c634 h h11 h5 t _x16 _x17 h12
  exact c8075 h h15 h14 h13 h11 _x23 h0 _x35 _x19 _x11 _x25 _x31 _x41 _x26 _x29 _x17
theorem c8080 (_x37 : p true 3 4) (_x23 : p true 0 2) (_x35 : ¬ p true 2 5) (_x40 : p true 4 5) (_x11 : p false 1 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : ¬ p true 1 2 := fun t => c71 h _x26 _x23 t _x29 _x37 _x40
  exact c8015 h _x35 h0 _x11 _x37 _x25 _x31 _x41 _x26 _x30 _x29 _x17
theorem c8081 (_x21 : p false 5 6) (_x7 : p false 1 2) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x19 : ¬ p false 4 5) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x31 : p true 1 5) (_x9 : ¬ p false 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : ¬ p false 4 6 := fun t => c766 h _x11 _x7 _x14 _x17 _x16 t
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p false 2 4 := fun t => c754 h _x11 _x7 t _x16 _x17 _x21
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : ¬ p true 0 3 := fun t => c97 h t _x23 h3 h1 _x31 _x29
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : ¬ p false 0 1 := fun t => c300 h h5 t _x11 _x15 _x14 _x17
  have h7 : ¬ p false 0 2 := fun t => c320 h h5 t _x7 _x11 _x21 _x17
  have h8 : ¬ p false 0 6 := fun t => c364 h t h5 _x17 _x14 _x7 _x11
  have h9 : ¬ p false 0 5 := fun t => c366 h t h5 _x18 _x11 _x7 _x14
  exact c1024 h h6 h7 h9 h8 _x9 h2 _x19 h0
theorem c8082 (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x19 : ¬ p false 4 5) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x9 : ¬ p false 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c8069 h t _x25 _x31 _x41 _x26 _x9 _x29 _x17)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c8036 h t _x25 _x31 _x41 _x26 _x9 _x29 _x17)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c8079 h t _x35 _x19 _x36 h1 h3 _x25 _x31 _x41 _x26 h0 _x29 _x17)
  have h5 : ¬ p true 3 4 := fun t => c8080 h t h4 _x35 h2 h1 _x25 _x31 _x41 _x26 h0 _x29 _x17
  have h6 : ¬ p true 3 5 := fun t => c7804 h h4 h2 _x26 _x29 h0 t
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h12 : ¬ p false 5 6 := fun t => c8081 h t h11 h4 h7 _x19 h8 h1 h3 h10 _x31 _x9 _x29 _x17
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 0 3 := fun t => c553 h _x26 t _x29 h0 _x41 h13
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c1438 h _x28 t _x35 _x36 h14 h5 h6 h9)
  have h17 : ¬ p false 0 1 := fun t => c300 h h15 t h1 h8 h7 _x17
  have h18 : ¬ p true 0 1 := fun t => c417 h h4 t _x31 h13 _x41 h16
  exact c1 h h17 h18
theorem c8083 (_x35 : ¬ p true 2 5) (_x19 : ¬ p false 4 5) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x9 : ¬ p false 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c8069 h t _x25 _x31 _x41 _x26 _x9 _x29 _x17)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c8036 h t _x25 _x31 _x41 _x26 _x9 _x29 _x17)
  have h4 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h8 : ¬ p true 1 6 := fun t => c8074 h t _x35 _x19 _x36 h2 h3 _x25 _x31 _x41 _x26 h6 _x29 _x17
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c8079 h t _x35 _x19 _x36 h2 h3 _x25 _x31 _x41 _x26 h6 _x29 _x17)
  have h10 : ¬ p true 3 5 := fun t => c7804 h h9 h0 _x26 _x29 h6 t
  have h11 : ¬ p true 2 3 := fun t => c85 h _x25 h9 t _x29 _x31 h0
  have h12 : ¬ p true 3 4 := fun t => c8080 h t h9 _x35 h0 h2 _x25 _x31 _x41 _x26 h6 _x29 _x17
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c8082 h t _x35 _x19 _x36 _x25 _x31 _x41 _x26 _x9 _x29 _x17)
  have h14 : ¬ p true 5 6 := fun t => c433 h _x26 h9 h13 h6 _x41 t
  have h15 : ¬ p true 0 6 := fun t => c435 h t h9 h13 _x31 h0 _x41
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h15)
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c1745 h t h11 h12 h10 h15 h8 _x36 h14)
  have h19 : ¬ p false 1 2 := fun t => c8081 h h16 t h9 h7 _x19 h1 h2 h3 h5 _x31 _x9 _x29 _x17
  have h20 : ¬ p false 0 4 := fun t => c718 h h17 t h3 _x17 h7 h1
  have h21 : ¬ p true 2 4 := fun t => c107 h _x26 h18 _x29 h13 t h0
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  have h23 : ¬ p false 1 5 := fun t => c856 h h2 t _x17 h3 h22 h1
  have h24 : ¬ p false 0 2 := fun t => c634 h h17 t h22 h3 _x17 h16
  have h25 : ¬ p false 0 5 := fun t => c736 h h17 t _x17 h3 h22 h1
  have h26 : ¬ p false 0 3 := fun t => c682 h h17 t h3 h22 h7 h16
  have h27 : ¬ p false 1 3 := fun t => c802 h h2 t h3 h22 h7 h16
  exact c886 h h24 h26 h20 h25 h19 h27 _x9 h23
theorem c8084 (_x24 : ¬ p true 0 3) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x33 : ¬ p true 2 3) (_x35 : p true 2 5) (_x9 : ¬ p false 1 4) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c1745 h _x24 _x33 _x37 _x38 _x27 _x32 _x36 t)
  have h9 : ¬ p true 1 2 := fun t => c433 h _x26 _x23 t h5 _x41 h8
  have h10 : ¬ p true 0 1 := fun t => c405 h _x23 t h5 _x41 h8 _x35
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h13 : ¬ p false 0 5 := fun t => c380 h h0 t h3 h4 h11 h1
  have h14 : ¬ p false 0 4 := fun t => c260 h h0 t h2 h4 h11 h1
  have h15 : ¬ p false 2 5 := fun t => c364 h h0 h7 h3 t h11 h1
  have h16 : ¬ p false 1 5 := fun t => c362 h h0 h7 h3 t h11 h6
  have h17 : ¬ p false 2 4 := fun t => c244 h h0 h7 h2 t h11 h1
  have h18 : ¬ p false 5 6 := fun t => c272 h h7 h12 h11 h6 t h3
  have h19 : ¬ p false 4 6 := fun t => c152 h h7 h12 h11 h6 t h2
  exact c1780 h h14 _x9 h17 h19 h13 h16 h15 h18
theorem c8085 (_x23 : p true 0 2) (_x35 : p true 2 5) (_x9 : ¬ p false 1 4) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : ¬ p true 2 3 := fun t => c133 h _x26 _x25 h0 _x29 t _x35
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p true 3 5 := fun t => c103 h _x25 _x23 _x35 t _x29 h0
  have h7 : ¬ p true 3 4 := fun t => c99 h _x25 _x23 _x35 _x31 _x29 t
  have h8 : ¬ p true 1 6 := fun t => c453 h _x25 _x23 _x35 _x31 t _x41
  have h9 : ¬ p true 0 6 := fun t => c451 h t _x23 _x35 _x31 h0 _x41
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c8084 h t h9 h8 h7 h6 _x23 h1 _x35 _x9 _x36 _x41 _x26)
  have h15 : ¬ p true 5 6 := fun t => c557 h _x25 h14 _x29 _x31 t _x41
  have h16 : ¬ p true 4 5 := fun t => c105 h h14 _x23 _x35 t h0 _x29
  have h17 : ¬ p true 2 4 := fun t => c113 h _x25 h14 _x29 _x31 _x35 t
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h21 : ¬ p false 1 2 := fun t => c742 h h12 t h2 h11 h19 h18
  have h22 : ¬ p false 1 5 := fun t => c860 h h12 t h19 h11 h2 h3
  have h23 : ¬ p false 0 2 := fun t => c638 h h13 t h20 h19 h10 h5
  have h24 : ¬ p false 0 5 := fun t => c740 h h13 t h19 h11 h2 h3
  have h25 : ¬ p false 0 3 := fun t => c670 h h13 t h2 h20 h19 h18
  have h26 : ¬ p false 0 4 := fun t => c724 h h13 t h19 h10 h2 h3
  have h27 : ¬ p false 1 3 := fun t => c814 h h12 t h10 h19 h20 h3
  exact c886 h h23 h25 h26 h24 h21 h27 _x9 h22
theorem c8086 (_x13 : p false 2 4) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x16 : p false 3 4) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x35 : p true 2 5) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c634 h t _x2 _x13 _x16 _x17 _x21
  have h1 : ¬ p false 1 2 := fun t => c754 h _x11 t _x13 _x16 _x17 _x21
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h1 t)
  exact c495 h h2 _x26 _x35 h3 _x30 _x41
theorem c8087 (_x21 : p false 5 6) (_x11 : p false 1 6) (_x16 : p false 3 4) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x35 : p true 2 5) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c133 h _x26 _x25 _x30 _x29 t _x35
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p false 0 1 := fun t => c308 h _x2 t _x11 _x21 _x17 h1
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h4 : ¬ p false 2 4 := fun t => c8086 h t _x21 _x11 _x16 _x17 _x2 _x35 _x30 _x41 _x26
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : ¬ p true 3 4 := fun t => c39 h _x26 h3 _x29 t h5 _x35
  have h7 : ¬ p true 0 6 := fun t => c407 h t h3 _x31 _x35 h5 _x41
  have h8 : ¬ p true 1 6 := fun t => c423 h _x26 h3 t _x41 h5 _x35
  have h9 : ¬ p true 0 3 := fun t => c113 h _x25 t _x29 _x31 _x35 h5
  have h10 : ¬ p true 3 5 := fun t => c43 h _x25 h3 _x29 t _x35 h5
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c1745 h h9 h0 h6 h10 h7 h8 _x36 t)
  have h13 : ¬ p false 1 2 := fun t => c320 h h11 _x2 t _x11 _x21 _x17
  have h14 : ¬ p true 1 2 := fun t => c389 h _x25 h3 t _x35 h12 _x41
  exact c7 h h13 h14
theorem c8088 (_x1 : p false 0 1) (_x3 : p false 0 3) (_x21 : ¬ p false 5 6) (_x11 : p false 1 6) (_x16 : p false 3 4) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x9 : ¬ p false 1 4) (_x15 : p false 2 6) (_x18 : p false 3 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c340 h _x3 _x2 _x15 _x11 t _x17
  have h1 : ¬ p false 0 5 := fun t => c298 h t _x1 _x11 _x15 _x12 _x17
  have h2 : ¬ p false 2 5 := fun t => c304 h _x2 _x1 _x11 _x18 _x17 t
  have h3 : ¬ p false 0 4 := fun t => c178 h t _x1 _x11 _x15 _x12 _x16
  have h4 : ¬ p false 2 4 := fun t => c180 h _x3 _x1 _x11 _x15 t _x16
  have h5 : ¬ p false 4 6 := fun t => c188 h _x2 _x1 _x11 t _x16 _x12
  exact c1780 h h3 _x9 h4 h5 h1 h0 h2 _x21
theorem c8089 (_x17 : p false 3 5) (_x35 : p true 2 5) (_x9 : ¬ p false 1 4) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c8085 h t _x35 _x9 _x36 _x25 _x31 _x41 _x26 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : ¬ p true 2 3 := fun t => c133 h _x26 _x25 h2 _x29 t _x35
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c8036 h t _x25 _x31 _x41 _x26 _x9 _x29 _x17)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c8069 h t _x25 _x31 _x41 _x26 _x9 _x29 _x17)
  have h10 : ¬ p false 5 6 := fun t => c8087 h t h9 h8 _x17 h1 _x35 h2 _x36 _x25 _x31 _x41 _x26 _x29
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p true 0 3 := fun t => c553 h _x26 t _x29 h2 _x41 h11
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p false 1 5 := fun t => c340 h h13 h1 h5 h9 t _x17
  have h15 : ¬ p false 0 1 := fun t => c8088 h t h13 h10 h9 h8 _x17 h1 h4 _x9 h5 h7
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h h15 t)
  have h17 : ¬ p true 3 4 := fun t => c505 h _x26 h16 _x29 t _x41 h11
  have h18 : ¬ p true 3 5 := fun t => c509 h _x25 h16 _x29 t h11 _x41
  have h19 : ¬ p true 1 2 := fun t => c389 h _x25 h16 t _x35 h11 _x41
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c1453 h h0 h19 t _x36 h12 h17 h18 h6)
  have h21 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h19)
  have h22 : ¬ p true 0 6 := fun t => c407 h t h16 _x31 _x35 h20 _x41
  have h23 : ¬ p false 0 4 := fun t => c198 h t h1 h21 h9 h7 h8
  have h24 : ¬ p false 0 5 := fun t => c318 h t h1 h21 h9 h7 _x17
  have h25 : ¬ p false 4 6 := fun t => c200 h h13 h1 h21 h9 t h8
  have h26 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h22)
  have h27 : ¬ p false 2 5 := fun t => c364 h h26 h13 _x17 t h21 h9
  have h28 : ¬ p false 2 4 := fun t => c244 h h26 h13 h8 t h21 h9
  exact c1780 h h23 _x9 h28 h25 h24 h14 h27 h10
theorem c8090 (_x24 : p true 0 3) (_x32 : ¬ p true 1 6) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x35 : p true 2 5) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c557 h _x25 _x24 _x29 _x31 t _x41
  have h1 : ¬ p true 2 4 := fun t => c113 h _x25 _x24 _x29 _x31 _x35 t
  exact c1610 h _x23 _x28 _x33 h1 _x27 _x32 _x39 h0
theorem c8091 (_x21 : p false 5 6) (_x20 : ¬ p false 4 6) (_x1 : p false 0 1) (_x16 : ¬ p false 3 4) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) (_x12 : p false 2 3) (_x9 : ¬ p false 1 4) (_x18 : p false 3 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c354 h _x6 _x3 _x12 _x7 t _x21
  have h1 : ¬ p false 2 5 := fun t => c268 h _x3 _x1 _x7 t _x21 _x18
  have h2 : ¬ p false 0 5 := fun t => c356 h t _x3 _x12 _x7 _x11 _x21
  exact c1776 h _x4 _x9 _x16 _x20 h2 h0 h1 _x17
theorem c8092 (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x20 : ¬ p false 4 6) (_x16 : ¬ p false 3 4) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x17 : ¬ p false 3 5) (_x2 : p false 0 2) (_x9 : ¬ p false 1 4) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c1774 h _x4 _x9 _x16 _x20 _x5 t _x17 _x21)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c1773 h _x4 _x9 _x16 _x20 _x5 t _x17 _x21)
  exact c332 h _x3 _x2 h1 h0 _x11 _x18
theorem c8093 (_x1 : p false 0 1) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x9 : ¬ p false 1 4) (_x18 : p false 3 6) : False := by
  have h0 : ¬ p false 3 4 := fun t => c244 h _x6 _x3 t _x13 _x7 _x11
  have h1 : ¬ p false 0 4 := fun t => c246 h t _x3 _x18 _x11 _x7 _x13
  have h2 : ¬ p false 4 6 := fun t => c186 h _x3 _x1 _x11 t _x13 _x12
  have h3 : ¬ p false 5 6 := fun t => c8091 h t h2 _x1 h0 h1 _x3 _x11 _x7 _x6 _x17 _x12 _x9 _x18
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c8092 h t h3 h2 h0 h1 _x3 _x11 _x17 _x2 _x9 _x18)
  have h5 : ¬ p false 2 5 := fun t => c302 h h4 _x1 _x11 _x18 _x12 t
  have h6 : ¬ p false 1 5 := fun t => c328 h h4 _x2 _x12 _x18 _x11 t
  exact c1772 h h1 _x9 h0 h2 h6 h5 _x17 h3
theorem c8094 (_x35 : p true 2 5) (_x9 : ¬ p false 1 4) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p true 2 3 := fun t => c133 h _x26 _x25 h0 _x29 t _x35
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : ¬ p true 0 2 := fun t => c8085 h t _x35 _x9 _x36 _x25 _x31 _x41 _x26 _x29
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p false 3 5 := fun t => c8089 h t _x35 _x9 _x36 _x25 _x31 _x41 _x26 _x29
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h7 t _x29)
  have h10 : ¬ p true 1 2 := fun t => c7870 h h1 t _x29 _x9 h7
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 h7)
  have h12 : ¬ p true 0 6 := fun t => c615 h t _x26 h8 _x29 h0 _x41
  have h13 : ¬ p true 1 6 := fun t => c607 h _x26 _x25 _x41 t _x29 h8
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h10)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h16 : ¬ p true 0 3 := fun t => c8090 h t h13 h12 h10 h5 h3 _x35 h1 _x25 _x31 _x41 _x29
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h18 : ¬ p false 0 4 := fun t => c246 h t h17 h2 h15 h14 h11
  have h19 : ¬ p false 3 4 := fun t => c244 h h9 h17 t h11 h14 h15
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h19 t)
  have h21 : ¬ p false 0 1 := fun t => c8093 h t h17 h15 h14 h11 h9 h7 h6 h4 _x9 h2
  have h22 : p true 0 1 := Classical.byContradiction (fun t => c1 h h21 t)
  have h23 : ¬ p true 5 6 := fun t => c505 h _x26 h22 _x29 h20 _x41 t
  have h24 : ¬ p true 2 4 := fun t => c7232 h _x26 _x31 h3 h18 _x25 h23 h22 h10 t _x29 h0 h8
  exact c1610 h h5 h10 h3 h24 h12 h13 h1 h23
theorem c8095 (_x12 : p false 2 3) (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x35 : ¬ p true 2 5) (_x9 : ¬ p false 1 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h1 : ¬ p true 1 2 := fun t => c7870 h h0 t _x29 _x9 _x17
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p true 1 6 := fun t => c607 h _x26 _x25 _x41 t _x29 h3
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h8 : ¬ p false 3 4 := fun t => c244 h h7 _x3 t h6 h2 h5
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h11 : ¬ p true 0 6 := fun t => c615 h t _x26 h3 _x29 h10 _x41
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h13 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h3 t
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h15 : ¬ p false 0 1 := fun t => c8093 h t _x3 h5 h2 h6 h7 _x17 h14 _x12 _x9 h12
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h h15 t)
  have h17 : ¬ p true 5 6 := fun t => c505 h _x26 h16 _x29 h9 _x41 t
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c1605 h h13 h1 t _x35 h11 h4 h0 h17)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c1600 h h13 h1 t _x35 h11 h4 h0 h17)
  exact c137 h _x26 _x25 h19 h18 _x29 _x31
theorem c8096 (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x35 : ¬ p true 2 5) (_x9 : ¬ p false 1 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 1 6 := fun t => c607 h _x26 _x25 _x41 t _x29 h0
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h4 : ¬ p true 1 2 := fun t => c7870 h h3 t _x29 _x9 _x17
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : ¬ p true 0 6 := fun t => c615 h t _x26 h0 _x29 h6 _x41
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h12 : ¬ p false 0 4 := fun t => c246 h t _x3 h11 h2 h5 h8
  have h13 : ¬ p false 3 4 := fun t => c244 h h9 _x3 t h8 h5 h2
  have h14 : ¬ p false 0 5 := fun t => c366 h t _x3 h11 h2 h5 h10
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h16 : ¬ p false 2 3 := fun t => c8095 h t _x3 _x17 _x35 _x9 _x25 _x31 _x41 _x26 _x29
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h18 : ¬ p true 2 4 := fun t => c137 h _x26 _x25 t h17 _x29 _x31
  have h19 : ¬ p true 0 2 := fun t => c87 h _x26 t h17 h15 h6 _x31
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c1600 h h19 h4 h18 _x35 h7 h1 h3 t)
  have h21 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h19)
  have h22 : ¬ p true 0 1 := fun t => c509 h _x25 t _x29 h0 h20 _x41
  have h23 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h22)
  have h24 : ¬ p false 4 6 := fun t => c148 h _x3 h23 h5 h8 t h11
  have h25 : ¬ p false 5 6 := fun t => c268 h _x3 h23 h5 h10 t h11
  exact c8092 h h14 h25 h24 h13 h12 _x3 h2 _x17 h21 _x9 h11
theorem c8097 (_x33 : p true 2 3) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x38 : p true 3 5) (_x35 : ¬ p true 2 5) (_x30 : p true 1 4) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 4 := fun t => c137 h _x26 _x25 t _x33 _x29 _x31
  have h1 : ¬ p true 0 2 := fun t => c89 h _x25 t _x33 _x38 _x31 _x30
  exact c1600 h h1 _x28 h0 _x35 _x27 _x32 _x39 _x42
theorem c8098 (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x38 : p true 3 5) (_x35 : ¬ p true 2 5) (_x30 : p true 1 4) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 2 3 := fun t => c8097 h t _x42 _x32 _x27 _x28 _x38 _x35 _x30 _x39 _x25 _x31 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c1605 h t _x28 h0 _x35 _x27 _x32 _x39 _x42)
  exact c5792 h h1 _x29 _x38 h2
theorem c8099 (_x17 : ¬ p false 3 5) (_x35 : ¬ p true 2 5) (_x9 : ¬ p false 1 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 1 2 := fun t => c7870 h h1 t _x29 _x9 _x17
  have h4 : ¬ p true 0 6 := fun t => c615 h t _x26 h2 _x29 h0 _x41
  have h5 : ¬ p true 1 6 := fun t => c607 h _x26 _x25 _x41 t _x29 h2
  have h6 : ¬ p false 0 3 := fun t => c8096 h t _x17 _x35 _x9 _x25 _x31 _x41 _x26 _x29
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : ¬ p true 5 6 := fun t => c557 h _x25 h7 _x29 _x31 t _x41
  exact c8098 h h8 h5 _x29 h4 h3 h2 _x35 h0 h1 _x25 _x31 _x26
theorem c8100 (_x38 : p true 3 5) (_x23 : p true 0 2) (_x7 : ¬ p false 1 2) (_x30 : p true 1 4) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 2 3 := fun t => c131 h _x26 _x25 _x30 h0 t _x38
  have h2 : ¬ p false 2 3 := fun t => c5354 h _x41 _x7 t _x29 _x23 _x38
  exact c12 h h2 h1
theorem c8101 (_x13 : p false 2 4) (_x3 : ¬ p false 0 3) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x6 : p false 0 6) (_x8 : ¬ p false 1 3) (_x7 : ¬ p false 1 2) (_x11 : p false 1 6) (_x16 : p false 3 4) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c856 h _x11 t _x17 _x16 _x13 _x15
  have h1 : ¬ p false 0 5 := fun t => c736 h _x6 t _x17 _x16 _x13 _x15
  exact c886 h _x2 _x3 _x4 h1 _x7 _x8 _x9 h0
theorem c8102 (_x6 : p false 0 6) (_x19 : p false 4 5) (_x11 : p false 1 6) (_x16 : p false 3 4) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 3 := fun t => c806 h _x11 t _x16 _x19 _x14 _x15
  have h1 : ¬ p false 1 2 := fun t => c770 h _x11 t _x14 _x19 _x16 _x18
  have h2 : ¬ p false 0 4 := fun t => c718 h _x6 t _x16 _x17 _x14 _x15
  have h3 : ¬ p false 0 2 := fun t => c650 h _x6 t _x14 _x19 _x16 _x18
  have h4 : ¬ p false 0 3 := fun t => c686 h _x6 t _x16 _x19 _x14 _x15
  have h5 : ¬ p false 2 4 := fun t => c8101 h t h4 h3 h2 _x6 h0 h1 _x11 _x16 _x17 _x9 _x15
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : ¬ p true 2 3 := fun t => c137 h _x26 _x25 h6 t _x29 _x31
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p false 1 5 := fun t => c860 h _x11 t _x19 _x16 h8 _x15
  have h10 : ¬ p false 0 5 := fun t => c740 h _x6 t _x19 _x16 h8 _x15
  exact c886 h h3 h4 h2 h10 h1 h0 _x9 h9
theorem c8103 (_x3 : ¬ p false 0 3) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x13 : p false 2 4) (_x6 : ¬ p false 0 6) (_x8 : ¬ p false 1 3) (_x7 : ¬ p false 1 2) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x15 : p false 2 6) (_x18 : p false 3 6) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c876 h _x2 _x3 t _x6 _x7 _x8 _x9 _x10)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c881 h _x2 _x3 t _x6 _x7 _x8 _x9 _x10)
  exact c712 h h0 h1 _x13 _x15 _x18 _x17
theorem c8104 (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x13 : p false 2 4) (_x6 : ¬ p false 0 6) (_x8 : ¬ p false 1 3) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p true 5 6 := fun t => c433 h _x26 h2 h0 h1 _x41 t
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c8103 h t _x2 _x10 _x13 _x6 _x8 _x7 _x17 _x9 _x15 _x18)
  have h6 : ¬ p false 0 4 := fun t => c696 h t h5 _x17 h4 _x15 _x13
  have h7 : ¬ p false 0 5 := fun t => c698 h t h5 _x18 _x15 _x13 _x19
  exact c871 h _x2 h6 h7 _x6 _x7 _x8 _x9 _x10
theorem c8105 (_x9 : ¬ p false 1 4) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p true 2 5 := fun t => c8094 h t _x9 _x36 _x25 _x31 _x41 _x26 _x29
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c8099 h t h4 _x9 _x25 _x31 _x41 _x26 _x29)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c8036 h t _x25 _x31 _x41 _x26 _x9 _x29 h6)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c8069 h t _x25 _x31 _x41 _x26 _x9 _x29 h6)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c8083 h h4 t _x36 _x25 _x31 _x41 _x26 _x9 _x29 h6)
  have h10 : ¬ p false 1 2 := fun t => c770 h h8 t h5 h9 h7 h2
  have h11 : ¬ p false 1 3 := fun t => c806 h h8 t h7 h9 h5 h0
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h h10 t)
  have h13 : ¬ p false 0 6 := fun t => c8102 h t h9 h8 h7 h6 h5 _x9 h0 h2 _x25 _x31 _x26 _x29
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h15 : ¬ p true 3 5 := fun t => c615 h h14 _x26 t _x29 h3 _x41
  have h16 : ¬ p true 3 4 := fun t => c611 h h14 _x26 _x31 _x29 t _x41
  have h17 : ¬ p true 2 4 := fun t => c491 h h14 _x26 _x31 h12 t _x41
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h19 : ¬ p false 1 5 := fun t => c856 h h8 t h6 h7 h18 h0
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c8104 h t h19 h18 h13 h11 h10 h9 h6 _x9 h0 h2 _x41 _x26)
  have h21 : ¬ p false 0 5 := fun t => c658 h t h20 h0 h2 h7 h9
  have h22 : ¬ p false 0 4 := fun t => c660 h t h20 h0 h2 h6 h9
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c866 h t h22 h21 h13 h10 h11 _x9 h19)
  have h24 : ¬ p false 5 6 := fun t => c640 h h23 h20 h18 h9 t h2
  have h25 : p true 5 6 := Classical.byContradiction (fun t => c21 h h24 t)
  have h26 : ¬ p true 0 3 := fun t => c553 h _x26 t _x29 h3 _x41 h25
  have h27 : ¬ p true 0 2 := fun t => c433 h _x26 t h12 h3 _x41 h25
  exact c1443 h h27 h17 h4 _x36 h26 h16 h15 h1
theorem c8106 (_x14 : p false 2 5) (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x16 : p false 3 4) (_x28 : p true 1 2) (_x11 : p false 1 6) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c8105 h t _x36 _x25 _x31 _x41 _x26 _x29)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h4 : ¬ p false 3 5 := fun t => c838 h _x11 h1 _x16 t _x14 h2
  have h5 : ¬ p false 2 3 := fun t => c834 h _x11 h1 _x16 t _x14 h0
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h8 : ¬ p true 1 6 := fun t => c607 h _x26 _x25 _x41 t _x29 h6
  have h9 : ¬ p true 2 4 := fun t => c135 h _x26 _x25 t _x28 _x29 h6
  have h10 : ¬ p true 4 5 := fun t => c25 h _x25 _x22 _x28 h7 h6 t
  have h11 : ¬ p true 1 4 := fun t => c131 h _x26 _x25 t _x28 h7 h6
  have h12 : ¬ p true 3 4 := fun t => c141 h _x26 _x25 t h7 _x28 _x31
  exact c1837 h h11 h9 h12 h10 h8 _x36 h3 _x42
theorem c8107 (_x16 : p false 3 4) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x11 : p false 1 6) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c8105 h t _x36 _x25 _x31 _x41 _x26 _x29)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p false 0 3 := fun t => c220 h t _x2 h1 _x11 h0 _x16
  have h5 : ¬ p false 0 1 := fun t => c172 h _x2 t h0 _x16 h3 h1
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h8 : ¬ p true 5 6 := fun t => c557 h _x25 h6 _x29 _x31 t _x41
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p false 2 5 := fun t => c8106 h t h8 h7 _x16 _x28 _x11 _x36 _x25 _x31 _x41 _x26 _x29
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h12 : ¬ p true 1 6 := fun t => c487 h _x26 _x25 _x41 t _x28 h11
  have h13 : ¬ p true 3 4 := fun t => c139 h _x26 _x25 t _x29 _x28 h11
  have h14 : ¬ p true 2 4 := fun t => c113 h _x25 h6 _x29 _x31 h11 t
  have h15 : ¬ p true 4 5 := fun t => c109 h _x25 h6 _x29 _x28 h11 t
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c1837 h t h14 h13 h15 h12 _x36 h2 h8)
  have h17 : ¬ p false 3 5 := fun t => c8087 h h9 _x11 _x16 t _x2 h11 h16 _x36 _x25 _x31 _x41 _x26 _x29
  have h18 : ¬ p true 3 5 := fun t => c129 h _x25 h6 t h11 _x28 h16
  exact c17 h h17 h18
theorem c8108 (_x38 : p true 3 5) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x11 : p false 1 6) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 4 := fun t => c8107 h t _x2 _x28 _x11 _x36 _x25 _x31 _x41 _x26 _x29
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c8105 h t _x36 _x25 _x31 _x41 _x26 _x29)
  have h3 : ¬ p true 2 5 := fun t => c139 h _x26 _x25 h1 _x29 _x28 t
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h5 : ¬ p true 0 6 := fun t => c611 h t _x26 _x31 _x29 h1 _x41
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : ¬ p false 4 5 := fun t => c454 h h6 _x2 h4 t h2 _x11
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : ¬ p true 0 2 := fun t => c71 h _x26 t _x28 _x29 h1 h8
  have h10 : ¬ p true 2 3 := fun t => c141 h _x26 _x25 h1 t _x28 _x31
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h13 : ¬ p true 1 6 := fun t => c607 h _x26 _x25 _x41 t _x29 _x38
  have h14 : ¬ p true 2 4 := fun t => c135 h _x26 _x25 t _x28 _x29 _x38
  have h15 : ¬ p false 0 3 := fun t => c5205 h _x11 t _x26 h12 h6 h2 _x28 h11 _x29 _x38
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c7770 h h5 h13 _x31 h9 h10 _x25 t h3 _x26 h14 _x29)
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  exact c557 h _x25 h17 _x29 _x31 h16 _x41
end A5.SevenCert
