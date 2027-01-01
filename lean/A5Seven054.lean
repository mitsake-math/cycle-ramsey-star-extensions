import A5Seven053
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c11760 (_x23 : p true 0 2) (_x3 : ¬ p false 0 3) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c11746 h t _x40 _x27 _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c11756 h t _x3 _x40 _x27 _x29)
  have h5 : ¬ p false 3 6 := fun t => c266 h h3 h4 h2 h0 h1 t
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p false 4 6 := fun t => c386 h h3 h4 h2 h0 h6 t
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c11751 h t _x40 _x27 _x29)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c11724 h t _x40 _x27 _x29)
  have h11 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p true 1 6 := fun t => c217 h h8 _x23 h12 h10 t _x29
  have h16 : ¬ p true 0 1 := fun t => c165 h _x23 t _x29 h9 h10 h12
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : ¬ p false 2 3 := fun t => c380 h h3 h14 h1 t h2 h17
  have h19 : ¬ p false 0 4 := fun t => c484 h h3 t h6 h0 h2 h17
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h21 : ¬ p true 1 2 := fun t => c193 h h20 _x23 t _x29 h9 h10
  have h22 : ¬ p false 2 6 := fun t => c11757 h t h19 h18 h5 h7 _x3 h2 h6 h1 h11 h3 h14
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c15 h h22 t)
  have h24 : ¬ p true 1 4 := fun t => c225 h h8 _x23 h23 h10 t _x29
  exact c11759 h h24 h21 h13 h20 h16 h15 _x23 h8 h9 h10 _x40 h12
theorem c11763 (_x12 : ¬ p false 2 3) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c11756 h t _x3 _x40 _x27 _x29)
  have h8 : ¬ p false 1 5 := fun t => c11743 h _x15 _x3 h7 t h6 h5 h4 h3 h2 h1
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c11746 h t _x40 _x27 _x29)
  have h11 : ¬ p false 3 6 := fun t => c266 h h2 h7 h6 h10 h4 t
  have h12 : ¬ p false 4 6 := fun t => c386 h h2 h7 h6 h10 h5 t
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c11724 h t _x40 _x27 _x29)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c11757 h _x15 t _x12 h11 h12 _x3 h6 h5 h4 h3 h2 h1)
  have h17 : ¬ p true 5 6 := fun t => c793 h h9 _x29 h15 h14 h13 t
  have h18 : ¬ p false 5 6 := fun t => c392 h h16 h7 h6 _x15 t h5
  exact c21 h h18 h17
theorem c11764 (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c11756 h t _x3 _x40 _x27 _x29)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c11724 h t _x40 _x27 _x29)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h6 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 1 5 := fun t => c11743 h _x15 _x3 h0 t h3 h4 h5 h6 h7 h9
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c11763 h t _x15 _x3 _x40 _x27 _x29)
  have h13 : ¬ p false 5 6 := fun t => c262 h h7 h0 h3 h12 h5 t
  have h14 : ¬ p false 0 4 := fun t => c724 h h7 t h4 h5 h12 _x15
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  exact c557 h h16 h1 _x29 h11 h15 h2
theorem c11765 (_x22 : p true 0 1) (_x3 : ¬ p false 0 3) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 6 := fun t => c11764 h t _x3 _x40 _x27 _x29
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : ¬ p true 0 2 := fun t => c11760 h t _x3 _x40 _x27 _x29
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c11746 h t _x40 _x27 _x29)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c11756 h t _x3 _x40 _x27 _x29)
  have h9 : ¬ p false 4 6 := fun t => c386 h h6 h8 h5 h7 h4 t
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c11751 h t _x40 _x27 _x29)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h14 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : ¬ p true 1 4 := fun t => c169 h h10 _x22 t h13 h1 h11
  have h17 : ¬ p true 0 4 := fun t => c163 h t _x22 _x29 h11 h1 h13
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h20 : ¬ p false 3 4 := fun t => c74 h h15 h3 h5 h18 t h12
  have h21 : ¬ p false 1 6 := fun t => c454 h h6 h3 h7 h4 h18 t
  have h22 : ¬ p false 2 3 := fun t => c56 h h3 h8 h18 h4 h12 t
  have h23 : ¬ p false 5 6 := fun t => c430 h h6 h3 h5 h18 h4 t
  have h24 : ¬ p false 1 3 := fun t => c72 h h19 h3 h5 t h12 h4
  exact c1732 h _x3 h24 h22 h20 h21 h0 h9 h23
theorem c11766 (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x3 : ¬ p false 0 3) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p true 0 1 := fun t => c11765 h t _x3 _x40 _x27 _x29
  have h2 : ¬ p false 2 6 := fun t => c11764 h t _x3 _x40 _x27 _x29
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : ¬ p true 0 2 := fun t => c11760 h t _x3 _x40 _x27 _x29
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c11746 h t _x40 _x27 _x29)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c11756 h t _x3 _x40 _x27 _x29)
  have h11 : ¬ p false 4 6 := fun t => c386 h h8 h10 h7 h9 h6 t
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c11751 h t _x40 _x27 _x29)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c11724 h t _x40 _x27 _x29)
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h17 : ¬ p false 3 4 := fun t => c30 h _x4 h10 h7 h9 h15 t
  have h18 : ¬ p false 1 6 := fun t => c484 h h8 _x4 h6 h9 h7 t
  have h19 : ¬ p false 1 3 := fun t => c72 h _x4 h5 h7 t h15 h6
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c1732 h _x3 h19 _x12 h17 h18 h2 h11 t)
  have h23 : ¬ p true 0 4 := fun t => c233 h t h12 _x29 h21 h3 h16
  have h24 : ¬ p false 1 4 := fun t => c466 h h8 _x4 t h7 h9 h22
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c9 h h24 t)
  have h26 : ¬ p true 2 5 := fun t => c11620 h t h1 h13 h4 h23 h3 h25 h14 _x40 _x27 _x29
  exact c4474 h h0 _x29 h26 h13 h20 h21 h14 h3 h16 h25
theorem c11767 (_x12 : ¬ p false 2 3) (_x3 : ¬ p false 0 3) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 6 := fun t => c11764 h t _x3 _x40 _x27 _x29
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : ¬ p true 0 2 := fun t => c11760 h t _x3 _x40 _x27 _x29
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c11746 h t _x40 _x27 _x29)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c11756 h t _x3 _x40 _x27 _x29)
  have h9 : ¬ p false 3 6 := fun t => c266 h h7 h8 h6 h4 h5 t
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h11 : ¬ p false 4 6 := fun t => c386 h h7 h8 h6 h4 h10 t
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h13 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h15 : ¬ p false 0 4 := fun t => c11766 h t _x12 _x3 _x40 _x27 _x29
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h17 : ¬ p true 1 6 := fun t => c233 h h16 h12 _x29 t h1 h14
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h19 : ¬ p false 1 4 := fun t => c454 h h7 h3 h4 h10 t h18
  have h20 : ¬ p false 1 3 := fun t => c334 h h7 h3 h4 h5 t h18
  exact c1630 h _x3 h20 _x12 h9 h15 h19 h13 h11
theorem c11768 (_x3 : ¬ p false 0 3) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c11746 h t _x40 _x27 _x29)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c11756 h t _x3 _x40 _x27 _x29)
  have h9 : ¬ p false 3 6 := fun t => c266 h h5 h8 h1 h0 h3 t
  have h10 : ¬ p true 0 2 := fun t => c11760 h t _x3 _x40 _x27 _x29
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : ¬ p false 2 6 := fun t => c11764 h t _x3 _x40 _x27 _x29
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c11767 h t _x3 _x40 _x27 _x29)
  have h14 : ¬ p false 3 4 := fun t => c22 h h7 h8 h1 h13 t h2
  have h15 : ¬ p false 1 6 := fun t => c380 h h5 h7 h3 h13 h1 t
  have h16 : ¬ p false 1 4 := fun t => c56 h h11 h8 t h2 h3 h13
  have h17 : ¬ p false 5 6 := fun t => c262 h h5 h8 h1 h13 h3 t
  have h18 : ¬ p false 0 4 := fun t => c24 h t h8 h1 h13 h3 h2
  exact c1832 h h18 h16 h4 h14 h15 h12 h9 h17
theorem c11769 (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c11724 h t _x40 _x27 _x29)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c11751 h t _x40 _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c11768 h t _x40 _x27 _x29)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h7 : ¬ p false 1 5 := fun t => c362 h h3 h5 h6 t h4 _x15
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h9 : ¬ p true 2 5 := fun t => c823 h h8 _x29 h2 h1 h0 t
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c11746 h t _x40 _x27 _x29)
  have h12 : ¬ p false 3 4 := fun t => c686 h h3 h5 t h10 h11 _x15
  have h13 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 1 3 := fun t => c378 h h3 h14 h6 t h4 _x15
  have h16 : ¬ p false 1 6 := fun t => c364 h h3 h5 h6 h11 h4 t
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h18 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h20 : ¬ p true 0 2 := fun t => c165 h t h19 _x29 h2 h1 h0
  have h21 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h20)
  have h22 : p false 0 4 := Classical.byContradiction (fun t => c8027 h t h21 _x15 h18 h7 h15 _x1 h5 h16 h12 h6)
  have h23 : ¬ p true 0 3 := fun t => c11754 h h16 h7 h15 _x15 h21 _x1 t h1 h10 h6 h18 h0 h3 h14
  have h24 : ¬ p false 2 3 := fun t => c724 h h3 h22 h10 h6 t _x15
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  have h26 : ¬ p true 0 4 := fun t => c183 h t h19 h17 h2 h25 h0
  have h27 : ¬ p true 5 6 := fun t => c793 h h8 _x29 h25 h0 h1 t
  have h28 : ¬ p true 3 5 := fun t => c855 h h17 h8 t h25 h0 h1
  exact c1087 h h20 h23 h26 _x27 h9 h28 _x40 h27
theorem c11770 (_x36 : ¬ p true 2 6) (_x42 : p true 5 6) (_x27 : ¬ p true 0 6) (_x25 : p true 0 4) (_x28 : ¬ p true 1 2) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x35 : ¬ p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c7341 h _x42 _x37 t _x35 _x27 _x25 _x31 _x39 _x36 _x28 _x34 _x29 _x30)
  exact c585 h _x25 h0 _x39 _x42 _x31 _x30
theorem c11771 (_x15 : p false 2 6) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c11768 h t _x40 _x27 _x29)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c11751 h t _x40 _x27 _x29)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c11746 h t _x40 _x27 _x29)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c11724 h t _x40 _x27 _x29)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 1 4 := fun t => c498 h h8 h10 h5 t h4 _x15
  have h12 : ¬ p false 1 5 := fun t => c362 h h8 h0 h6 t h4 _x15
  have h13 : ¬ p false 3 4 := fun t => c686 h h8 h0 t h5 h2 _x15
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h17 : ¬ p true 2 5 := fun t => c823 h h15 _x29 h1 h3 h7 t
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c11769 h t _x15 _x40 _x27 _x29)
  have h19 : ¬ p false 5 6 := fun t => c272 h h0 h18 h4 _x15 t h6
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h21 : ¬ p true 1 2 := fun t => c757 h h15 t h7 h16 h1 h20
  have h22 : ¬ p true 2 3 := fun t => c793 h h15 _x29 t h7 h3 h20
  have h23 : ¬ p true 2 6 := fun t => c805 h h15 _x29 h16 h7 t h20
  have h24 : p true 0 4 := Classical.byContradiction (fun t => c2173 h h9 h22 h17 h15 h21 t _x27 h23 h16 h3 h20)
  exact c11770 h h23 h20 _x27 h24 h21 h15 h14 h17 h7 h16 h1 _x29
theorem c11773 (_x31 : p true 1 5) (_x33 : p true 2 3) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c11751 h t _x40 _x27 _x29)
  have h1 : ¬ p false 2 6 := fun t => c11771 h t _x40 _x27 _x29
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c11768 h t _x40 _x27 _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c11724 h t _x40 _x27 _x29)
  have h9 : ¬ p true 0 2 := fun t => c165 h t _x22 _x29 h0 h8 h3
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : ¬ p false 1 4 := fun t => c76 h h4 h10 h7 t h5 h6
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c169 h t _x22 h12 h3 h2 h0
  have h14 : ¬ p true 0 4 := fun t => c163 h t _x22 _x29 h0 h2 h3
  have h15 : ¬ p true 2 5 := fun t => c823 h _x31 _x29 h0 h8 h3 t
  have h16 : ¬ p true 3 5 := fun t => c833 h _x31 h12 h3 h2 h0 t
  have h17 : ¬ p true 5 6 := fun t => c793 h _x31 _x29 _x33 h3 h8 t
  exact c1087 h h9 h13 h14 _x27 h15 h16 _x40 h17
theorem c11774 (_x33 : p true 2 3) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c11751 h t _x40 _x27 _x29)
  have h1 : ¬ p false 2 6 := fun t => c11771 h t _x40 _x27 _x29
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c11768 h t _x40 _x27 _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c11724 h t _x40 _x27 _x29)
  have h9 : ¬ p true 0 2 := fun t => c165 h t _x22 _x29 h0 h8 h3
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : ¬ p false 1 4 := fun t => c76 h h4 h10 h7 t h5 h6
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c169 h t _x22 h12 h3 h2 h0
  have h14 : ¬ p true 0 4 := fun t => c163 h t _x22 _x29 h0 h2 h3
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c11746 h t _x40 _x27 _x29)
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h17 : ¬ p false 1 6 := fun t => c364 h h16 h4 h6 h15 h7 t
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : ¬ p true 1 5 := fun t => c11773 h t _x33 _x22 _x40 _x27 _x29
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c11634 h h19 h18 t h9 h13 h12 h14 _x33 _x40 h3 _x27)
  have h21 : ¬ p true 3 5 := fun t => c811 h h18 _x29 t h20 h3 h8
  have h22 : ¬ p true 5 6 := fun t => c825 h h12 _x29 h0 t h20 h3
  exact c1088 h h9 h13 h14 _x27 h19 h21 _x40 h22
theorem c11775 (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 6 := fun t => c11771 h t _x40 _x27 _x29
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c11768 h t _x40 _x27 _x29)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c11751 h t _x40 _x27 _x29)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c11746 h t _x40 _x27 _x29)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c11724 h t _x40 _x27 _x29)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p true 0 2 := fun t => c165 h t h11 _x29 h3 h5 h9
  have h13 : ¬ p true 0 4 := fun t => c163 h t h11 _x29 h3 h1 h9
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h16 : ¬ p false 1 4 := fun t => c76 h h2 h14 h6 t h7 h8
  have h17 : ¬ p false 1 3 := fun t => c72 h h15 h14 h6 t h8 h7
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h19 : ¬ p true 0 3 := fun t => c169 h t h11 h18 h9 h1 h3
  have h20 : ¬ p true 2 3 := fun t => c11774 h t h11 _x40 _x27 _x29
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h22 : ¬ p false 3 6 := fun t => c722 h h10 h15 h7 h4 h21 t
  have h23 : ¬ p false 4 6 := fun t => c626 h h10 h14 h21 h8 h7 t
  have h24 : ¬ p false 1 5 := fun t => c116 h h15 h2 h21 h6 t h7
  have h25 : p true 1 5 := Classical.byContradiction (fun t => c10 h h24 t)
  have h26 : p false 5 6 := Classical.byContradiction (fun t => c1367 h _x1 h17 h16 h24 h0 h22 h23 t)
  have h27 : ¬ p true 2 5 := fun t => c823 h h25 _x29 h3 h5 h9 t
  have h28 : ¬ p true 3 5 := fun t => c833 h h25 h18 h9 h1 h3 t
  have h29 : ¬ p false 3 4 := fun t => c622 h h10 h14 h21 t h7 h26
  have h30 : p true 5 6 := Classical.byContradiction (fun t => c1087 h h12 h19 h13 _x27 h27 h28 _x40 t)
  have h31 : p true 3 4 := Classical.byContradiction (fun t => c16 h h29 t)
  exact c805 h h25 _x29 h31 h9 h1 h30
theorem c11776 (_x24 : p true 0 3) (_x37 : p true 3 4) (_x1 : p false 0 1) (_x36 : p true 2 6) (_x32 : p true 1 6) (_x3 : p false 0 3) (_x41 : p true 4 6) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c217 h _x24 t _x34 _x41 _x32 _x29
  have h1 : ¬ p true 0 4 := fun t => c233 h t _x24 _x29 _x32 _x36 _x34
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  exact c4639 h _x37 h3 _x3 h2 _x1
theorem c11777 (_x25 : ¬ p true 0 4) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 1 := fun t => c11774 h _x33 t _x40 _x27 _x29
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c11724 h t _x40 _x27 _x29)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c11768 h t _x40 _x27 _x29)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c11746 h t _x40 _x27 _x29)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p false 1 6 := fun t => c364 h h7 h3 h5 h4 h6 t
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p false 2 6 := fun t => c11771 h t _x40 _x27 _x29
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c11775 h t _x40 _x27 _x29)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h14 : ¬ p false 3 4 := fun t => c32 h h3 h12 h6 h4 h13 t
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : ¬ p true 0 3 := fun t => c11776 h t h15 h12 h11 h9 h3 h2 h1 _x29
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c11751 h t _x40 _x27 _x29)
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h19 : ¬ p false 1 4 := fun t => c128 h h18 h3 h5 h4 h6 t
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c4474 h _x33 _x29 t h17 h15 h9 h2 h11 h1 h20)
  exact c11556 h h21 _x33 h0 h17 h11 h16 _x25 h2 h20 _x40 _x27 _x29
theorem c11778 (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c11768 h t _x40 _x27 _x29)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c11746 h t _x40 _x27 _x29)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c11775 h t _x40 _x27 _x29)
  have h5 : ¬ p false 3 4 := fun t => c32 h h1 h4 h3 h2 h0 t
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : ¬ p false 2 6 := fun t => c11771 h t _x40 _x27 _x29
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p false 1 6 := fun t => c364 h h10 h1 h9 h2 h3 t
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c11751 h t _x40 _x27 _x29)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c11724 h t _x40 _x27 _x29)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h16 : ¬ p true 0 1 := fun t => c11774 h _x33 t _x40 _x27 _x29
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c11777 h t _x33 _x40 _x27 _x29)
  have h18 : ¬ p true 0 2 := fun t => c205 h h17 t _x33 _x29 h12 h14
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h18)
  have h20 : ¬ p false 1 4 := fun t => c76 h h1 h19 h3 t h0 h9
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c4474 h _x33 _x29 t h13 h6 h12 h14 h8 h15 h21)
  exact c11639 h h22 h18 h16 h21 h6 h13 h12 h8 _x33 _x40 _x27 _x29
theorem c11779 (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h1 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c11746 h t _x40 _x27 _x29)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c11768 h t _x40 _x27 _x29)
  have h7 : ¬ p false 1 6 := fun t => c364 h h2 h6 h0 h5 h4 t
  have h8 : ¬ p false 2 6 := fun t => c11771 h t _x40 _x27 _x29
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c11775 h t _x40 _x27 _x29)
  have h10 : ¬ p false 3 4 := fun t => c32 h h6 h9 h4 h5 h3 t
  have h11 : ¬ p false 3 6 := fun t => c266 h h2 h9 h4 h5 h0 t
  have h12 : ¬ p true 2 3 := fun t => c11778 h t _x40 _x27 _x29
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p false 1 4 := fun t => c54 h h6 h9 t h3 h5 h13
  have h15 : ¬ p false 5 6 := fun t => c262 h h2 h9 h4 h13 h0 t
  have h16 : ¬ p false 0 4 := fun t => c24 h t h9 h4 h13 h0 h3
  exact c1832 h h16 h14 h1 h10 h7 h8 h11 h15
theorem c11780 (_x35 : p true 2 5) (_x18 : p false 3 6) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : ¬ p true 1 5 := fun t => c67 h _x24 _x22 t h0 h1 _x33
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 4 := fun t => c109 h t _x24 _x29 _x28 _x35 h0
  have h7 : ¬ p true 1 4 := fun t => c55 h _x24 _x22 t h0 _x35 _x33
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  exact c590 h h5 h8 h9 h3 h4 _x18
theorem c11781 (_x39 : ¬ p true 3 6) (_x22 : p true 0 1) (_x12 : ¬ p false 2 3) (_x41 : ¬ p true 4 6) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : ¬ p true 1 5 := fun t => c67 h _x24 _x22 t h1 h2 h0
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : ¬ p true 3 5 := fun t => c29 h _x24 _x22 _x28 h2 h1 t
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h8 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h13 : ¬ p true 2 5 := fun t => c11780 h t h12 _x22 h0 _x28 _x24 _x27 _x29
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c1908 h h10 h3 h13 h5 _x27 t _x39 _x41)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c1909 h h10 h3 h13 h5 _x27 t _x39 _x41)
  have h17 : ¬ p true 0 4 := fun t => c233 h t _x24 _x29 h16 h15 h2
  have h18 : ¬ p true 3 4 := fun t => c181 h _x24 _x22 h16 h15 h2 t
  have h19 : ¬ p true 5 6 := fun t => c791 h h16 _x29 h0 h2 h1 t
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h21 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h23 : ¬ p false 1 3 := fun t => c608 h h11 h20 h6 h12 t h4
  have h24 : ¬ p false 0 2 := fun t => c648 h h20 t h14 h7 h12 h6
  have h25 : ¬ p false 1 4 := fun t => c590 h h9 h20 t h4 h7 h12
  exact c7425 h h21 h11 h24 h23 h4 _x12 h20 h14 h22 h12 h8 h25
theorem c11782 (_x35 : p true 2 5) (_x42 : ¬ p true 5 6) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x41 : ¬ p true 4 6) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x40 : p true 4 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 0 4 := fun t => c109 h t _x24 _x29 _x28 _x35 _x40
  have h2 : ¬ p true 3 4 := fun t => c33 h _x24 _x22 _x28 _x35 _x40 t
  have h3 : ¬ p true 1 4 := fun t => c55 h _x24 _x22 t _x40 _x35 _x33
  exact c1799 h h1 h3 h2 _x41 h0 _x31 _x38 _x42
theorem c11783 (_x15 : p false 2 6) (_x23 : p true 0 2) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x39 : p true 3 6) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x22 : p true 0 1) (_x41 : ¬ p true 4 6) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 1 4 := fun t => c470 h h2 _x4 t h0 _x14 _x15
  have h4 : ¬ p false 3 4 := fun t => c718 h h2 _x4 t h1 _x14 _x15
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  exact c11484 h _x39 _x31 _x38 _x22 h6 _x41 h5 _x23 _x27 _x29
theorem c11784 (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x39 : p true 3 6) (_x31 : ¬ p true 1 5) (_x22 : p true 0 1) (_x41 : ¬ p true 4 6) (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : ¬ p true 5 6 := fun t => c761 h _x29 h1 h2 h0 t _x39
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : ¬ p true 3 5 := fun t => c29 h h6 _x22 h1 h2 h0 t
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h10 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h15 : ¬ p false 2 6 := fun t => c11783 h t h14 _x4 _x14 _x39 _x31 h7 _x22 _x41 _x27 _x29
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h17 : ¬ p true 1 4 := fun t => c169 h h6 _x22 t h2 h16 _x39
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h19 : ¬ p false 1 3 := fun t => c614 h h11 h13 h9 t h18 h8
  have h20 : ¬ p false 3 6 := fun t => c590 h h11 _x4 h18 h5 h9 t
  have h21 : ¬ p false 3 4 := fun t => c11442 h t _x39 h4 _x14 h6 h18 _x2 h1 _x27 _x29
  exact c1430 h _x2 _x7 h10 h15 _x3 h19 h21 h20
theorem c11785 (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x41 : ¬ p true 4 6) (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : ¬ p true 3 5 := fun t => c29 h h1 h4 h2 h5 h0 t
  have h7 : ¬ p true 1 5 := fun t => c67 h h1 h4 t h0 h5 h3
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c11781 h t h4 _x12 _x41 h2 h1 _x27 _x29)
  have h9 : ¬ p true 5 6 := fun t => c761 h _x29 h2 h5 h0 t h8
  have h10 : ¬ p true 2 5 := fun t => c11782 h t h9 h7 h6 h4 h3 _x41 h2 h1 h0 _x29
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h16 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c11784 h t _x4 h11 h8 h7 h4 _x41 _x7 _x3 _x27 _x29)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c11581 h _x4 _x12 h13 t h11 _x1 _x3 h18 _x7 _x19 h14 h5 h17)
  exact c450 h h15 h18 h11 h12 h19 h13
theorem c11786 (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x41 : ¬ p true 4 6) (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 3 5 := fun t => c29 h h2 h6 h1 h4 h3 t
  have h8 : ¬ p true 1 5 := fun t => c67 h h2 h6 t h3 h4 h0
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c11781 h t h6 _x12 _x41 h1 h2 _x27 _x29)
  have h10 : ¬ p true 5 6 := fun t => c761 h _x29 h1 h4 h3 t h9
  have h11 : ¬ p true 2 5 := fun t => c11782 h t h10 h8 h7 h6 h0 _x41 h1 h2 h3 _x29
  have h12 : ¬ p false 0 4 := fun t => c11785 h t _x1 _x12 _x41 _x19 _x7 _x3 _x27 _x29
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : ¬ p true 2 6 := fun t => c163 h h13 h6 _x29 h9 t h4
  have h15 : ¬ p true 1 6 := fun t => c247 h h13 h2 h9 t h1 h4
  exact c1910 h h5 h8 h11 h7 _x27 h15 h14 _x41
theorem c11787 (_x4 : p false 0 4) (_x18 : p false 3 6) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h2 : ¬ p false 1 4 := fun t => c518 h h0 _x1 t _x19 h1 _x18
  have h3 : ¬ p false 1 3 := fun t => c506 h h0 _x1 t h1 _x19 _x20
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : ¬ p false 1 5 := fun t => c528 h _x4 _x1 t h1 _x18 _x20
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h9 : ¬ p true 0 2 := fun t => c97 h _x24 t h6 h4 h8 _x29
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : ¬ p false 2 5 := fun t => c648 h _x4 h10 t h1 _x18 _x20
  exact c11591 h _x4 _x18 h2 h11 h3 _x12 _x20 _x1 h10 _x19 h1 h5
theorem c11788 (_x38 : ¬ p true 3 5) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c1908 h h1 _x31 _x35 _x38 _x27 t _x39 _x41)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c1909 h h1 _x31 _x35 _x38 _x27 t _x39 _x41)
  exact c233 h _x25 _x24 _x29 h3 h2 h0
theorem c11789 (_x39 : ¬ p true 3 6) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x41 : ¬ p true 4 6) (_x19 : p false 4 5) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h8 : ¬ p false 1 4 := fun t => c518 h h6 _x1 t _x19 h3 h7
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p false 0 4 := fun t => c11787 h t h7 _x1 _x12 h1 _x19 _x24 _x27 _x29
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : ¬ p true 2 5 := fun t => c109 h h11 _x24 _x29 _x28 t h2
  have h13 : ¬ p true 1 5 := fun t => c117 h h11 _x24 h0 _x28 t h2
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c11788 h t h13 h12 h11 _x39 _x41 _x24 _x27 _x29)
  have h17 : ¬ p true 0 2 := fun t => c77 h _x24 t _x28 h9 h2 h16
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h19 : ¬ p false 1 6 := fun t => c424 h h18 _x1 t h1 _x19 h14
  have h20 : ¬ p false 2 6 := fun t => c412 h h18 _x1 h15 _x19 h1 t
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c7460 h h20 _x19 h2 t h7 _x28 h4 _x29 h8 h16)
  exact c791 h h21 _x29 h0 h5 h2 h22
theorem c11790 (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x18 : ¬ p false 3 6) (_x21 : p false 5 6) (_x1 : p false 0 1) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c506 h _x6 _x1 t _x17 _x19 _x20
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c1435 h _x2 _x7 _x13 _x14 _x3 h0 t _x18)
  have h2 : ¬ p false 1 6 := fun t => c542 h _x5 _x1 t _x20 h1 _x17
  have h3 : ¬ p false 1 4 := fun t => c514 h _x6 _x1 t h1 _x17 _x21
  exact c11501 h h1 h2 _x20 _x1 _x14 h3 _x2 _x19 _x17 _x13 _x6 _x5
theorem c11791 (_x14 : ¬ p false 2 5) (_x18 : ¬ p false 3 6) (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x39 : p true 3 6) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x41 : ¬ p true 4 6) (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : ¬ p false 1 3 := fun t => c506 h _x6 _x1 t _x17 _x19 h1
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c11790 h t _x14 _x18 h0 _x1 h1 _x19 _x7 _x3 _x17 _x13 _x6 h4)
  have h7 : ¬ p false 1 4 := fun t => c11588 h h0 t _x14 h2 _x1 _x3 h6 _x7 _x19 _x17 _x13 _x6
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c11594 h t _x18 h7 _x14 h2 _x12 h1 _x1 _x3 _x7 _x17 _x13 _x6 h4)
  exact c11593 h h9 _x25 _x42 _x39 h8 h5 _x41 _x1 h3 h6 _x19 _x17 _x34 _x26
theorem c11792 (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) (_x18 : ¬ p false 3 6) (_x4 : p false 0 4) (_x8 : ¬ p false 1 3) (_x1 : p false 0 1) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : ¬ p true 1 5 := fun t => c97 h h0 h6 h4 h1 t _x29
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : ¬ p false 3 4 := fun t => c526 h h5 _x1 h8 h2 t _x20
  have h10 : ¬ p false 2 6 := fun t => c408 h _x4 _x1 h8 _x14 t _x20
  exact c1430 h _x2 _x7 h3 h10 _x3 _x8 h9 _x18
theorem c11793 (_x25 : ¬ p true 0 4) (_x12 : ¬ p false 2 3) (_x41 : ¬ p true 4 6) (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c11786 h t _x12 _x41 _x19 _x7 _x3 _x27 _x29)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c11789 h t h4 _x12 _x41 _x19 h1 h3 _x27 _x29)
  have h6 : ¬ p true 5 6 := fun t => c761 h _x29 h1 h2 h0 t h5
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h11 : ¬ p false 1 3 := fun t => c506 h h9 h4 t h8 _x19 h10
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h13 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h14 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h16 : ¬ p false 3 6 := fun t => c11787 h h15 t h4 _x12 h10 _x19 h3 _x27 _x29
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c11791 h t h16 _x25 h6 h5 h4 _x12 _x41 _x19 _x7 _x3 h8 h13 h2 h9 h14)
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c11792 h t h17 h16 h15 h11 h4 h10 _x7 _x3 _x27 _x29)
  have h19 : ¬ p false 1 6 := fun t => c424 h h18 h4 t h10 _x19 h17
  have h20 : ¬ p false 1 4 := fun t => c404 h h18 h4 t h10 h7 h17
  have h21 : ¬ p false 3 4 := fun t => c646 h h9 h18 h17 h8 t h10
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c7023 h _x19 h18 _x3 t h17 h21 h10 h4 h16 _x7 h8 h20 h9)
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h25 : p true 3 4 := Classical.byContradiction (fun t => c16 h h21 t)
  have h26 : ¬ p false 2 6 := fun t => c412 h h18 h4 h22 _x19 h10 t
  have h27 : ¬ p true 3 5 := fun t => c759 h h23 h1 h2 h0 t h5
  have h28 : ¬ p true 1 5 := fun t => c859 h h23 t h0 h2 h12 h5
  have h29 : ¬ p true 2 5 := fun t => c843 h h23 h24 h0 t h12 h5
  have h30 : ¬ p true 2 6 := fun t => c3783 h h28 h27 h1 h25 h2 t h24 h5 h12 h23 h6 h29
  exact c15 h h26 h30
theorem c11794 (_x12 : ¬ p false 2 3) (_x41 : ¬ p true 4 6) (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c11786 h t _x12 _x41 _x19 _x7 _x3 _x27 _x29)
  have h11 : ¬ p false 1 3 := fun t => c506 h h7 h10 t h4 _x19 h0
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c11789 h t h10 _x12 _x41 _x19 h1 h2 _x27 _x29)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c11793 h t _x12 _x41 _x19 _x7 _x3 _x27 _x29)
  have h14 : ¬ p true 2 5 := fun t => c109 h h13 h2 _x29 h1 t h3
  have h15 : ¬ p true 1 5 := fun t => c117 h h13 h2 h9 h1 t h3
  have h16 : ¬ p true 1 6 := fun t => c247 h h13 h2 h12 t h1 h6
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h20 : ¬ p false 3 4 := fun t => c526 h h7 h10 h18 h4 t h0
  have h21 : ¬ p false 0 2 := fun t => c424 h t h10 h19 h0 _x19 h17
  have h22 : p true 0 2 := Classical.byContradiction (fun t => c2 h h21 t)
  have h23 : ¬ p true 3 5 := fun t => c73 h h13 h22 h1 _x29 t h3
  have h24 : p true 2 6 := Classical.byContradiction (fun t => c1910 h h8 h15 h14 h23 _x27 h16 t _x41)
  have h25 : ¬ p true 1 4 := fun t => c249 h h13 h2 h12 h24 h1 t
  have h26 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h25)
  have h27 : ¬ p false 2 6 := fun t => c398 h h7 h10 h26 _x19 h17 t
  have h28 : ¬ p false 3 6 := fun t => c518 h h7 h10 h26 _x19 h4 t
  exact c1430 h h21 _x7 h5 h27 _x3 h11 h20 h28
theorem c11795 (_x4 : p false 0 4) (_x18 : p false 3 6) (_x23 : p true 0 2) (_x12 : p false 2 3) (_x20 : p false 4 6) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : ¬ p true 1 5 := fun t => c97 h _x24 _x23 h1 h0 t _x29
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 2 5 := fun t => c728 h h7 _x4 _x20 _x18 _x12 t
  have h9 : ¬ p false 1 4 := fun t => c590 h h5 _x4 t h3 h4 _x18
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  exact c105 h _x24 _x23 h10 h0 h11 _x29
theorem c11796 (_x39 : ¬ p true 3 6) (_x23 : p true 0 2) (_x12 : p false 2 3) (_x41 : ¬ p true 4 6) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 5 := fun t => c5792 h _x12 _x29 t _x23
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : ¬ p true 1 5 := fun t => c97 h _x24 _x23 h2 h1 t _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : ¬ p false 0 4 := fun t => c11795 h t h5 _x23 _x12 h4 _x24 _x27 _x29
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : ¬ p true 2 5 := fun t => c109 h h7 _x24 _x29 _x28 t h1
  exact c11788 h h0 h3 h8 h7 _x39 _x41 _x24 _x27 _x29
theorem c11797 (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) (_x41 : ¬ p true 4 6) (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c11794 h t _x41 _x19 _x7 _x3 _x27 _x29)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p false 0 2 := fun t => c626 h h7 t h4 h5 _x19 h6
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c11796 h t h9 h4 _x41 h1 h3 _x27 _x29)
  have h11 : ¬ p true 5 6 := fun t => c761 h _x29 h1 h2 h0 t h10
  have h12 : ¬ p true 3 5 := fun t => c5792 h h4 _x29 t h9
  have h13 : ¬ p true 1 5 := fun t => c97 h h3 h9 h2 h0 t _x29
  have h14 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h16 : ¬ p false 2 6 := fun t => c724 h h7 h15 _x19 h5 h4 t
  have h17 : ¬ p false 2 5 := fun t => c11784 h h8 h15 t h10 h13 _x22 _x41 _x7 _x3 _x27 _x29
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h20 : ¬ p true 1 4 := fun t => c169 h h3 _x22 t h2 h18 h10
  have h21 : ¬ p true 3 4 := fun t => c33 h h3 _x22 h1 h19 h0 t
  exact c1799 h _x25 h20 h21 _x41 h14 h13 h12 h11
theorem c11798 (_x22 : p true 0 1) (_x41 : ¬ p true 4 6) (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c11794 h t _x41 _x19 _x7 _x3 _x27 _x29)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p false 0 2 := fun t => c626 h h5 t h2 h3 _x19 h4
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c11796 h t h7 h2 _x41 h1 h0 _x27 _x29)
  have h9 : ¬ p true 3 5 := fun t => c5792 h h2 _x29 t h7
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h12 : ¬ p true 1 5 := fun t => c97 h h0 h7 h11 h10 t _x29
  have h13 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c11797 h t _x22 _x41 _x19 _x7 _x3 _x27 _x29)
  have h15 : ¬ p true 2 5 := fun t => c109 h h14 h0 _x29 h1 t h10
  have h16 : ¬ p true 1 6 := fun t => c247 h h14 h0 h8 t h1 h11
  have h17 : ¬ p true 2 6 := fun t => c163 h h14 _x22 _x29 h8 t h11
  exact c1910 h h13 h12 h15 h9 _x27 h16 h17 _x41
theorem c11799 (_x41 : ¬ p true 4 6) (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c11794 h t _x41 _x19 _x7 _x3 _x27 _x29)
  have h9 : ¬ p false 0 2 := fun t => c626 h h6 t h8 h3 _x19 h7
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : ¬ p true 1 5 := fun t => c97 h h1 h10 h5 h2 t _x29
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c11796 h t h10 h8 _x41 h0 h1 _x27 _x29)
  have h14 : ¬ p true 0 1 := fun t => c11798 h t _x41 _x19 _x7 _x3 _x27 _x29
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h16 : ¬ p false 1 3 := fun t => c506 h h6 h15 t h3 _x19 h7
  have h17 : ¬ p false 2 6 := fun t => c290 h h6 h15 h12 h3 h8 t
  have h18 : ¬ p false 3 4 := fun t => c526 h h6 h15 h12 h3 t h7
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c1430 h h9 _x7 h4 h17 _x3 h16 h18 t)
  have h21 : ¬ p false 1 4 := fun t => c518 h h6 h15 t _x19 h3 h20
  have h22 : ¬ p false 0 4 := fun t => c528 h t h15 h12 h3 h20 h7
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h h21 t)
  have h24 : p true 0 4 := Classical.byContradiction (fun t => c4 h h22 t)
  exact c249 h h24 h1 h13 h19 h0 h23
theorem c11800 (_x22 : p true 0 1) (_x33 : p true 2 3) (_x4 : p false 0 4) (_x39 : ¬ p true 3 6) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : ¬ p true 3 5 := fun t => c29 h _x24 _x22 _x28 h3 h1 t
  have h7 : ¬ p true 1 5 := fun t => c67 h _x24 _x22 t h1 h3 _x33
  have h8 : ¬ p true 1 6 := fun t => c187 h _x24 _x22 t _x41 h3 _x33
  have h9 : ¬ p true 2 5 := fun t => c11780 h t h0 _x22 _x33 _x28 _x24 _x27 _x29
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c1911 h h5 h7 h9 h6 _x27 h8 t _x39)
  have h12 : ¬ p false 1 4 := fun t => c590 h h4 _x4 t h10 h2 h0
  have h13 : ¬ p true 1 4 := fun t => c175 h _x24 _x22 t _x41 h11 _x33
  exact c9 h h12 h13
theorem c11801 (_x33 : p true 2 3) (_x25 : ¬ p true 0 4) (_x39 : ¬ p true 3 6) (_x41 : p true 4 6) (_x19 : p false 4 5) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 1 := fun t => c11800 h t _x33 h0 _x39 _x41 _x28 _x24 _x27 _x29
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : ¬ p false 1 4 := fun t => c518 h h5 h7 t _x19 h3 h1
  have h9 : ¬ p false 1 6 := fun t => c540 h h0 h7 t h1 h3 _x19
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h12 : ¬ p true 0 2 := fun t => c11551 h _x24 h0 _x41 h7 h10 t _x28 _x19 _x27 _x29
  have h13 : ¬ p true 5 6 := fun t => c791 h h11 _x29 _x33 h4 h2 t
  have h14 : ¬ p true 2 5 := fun t => c795 h h11 _x29 _x33 t h2 _x41
  have h15 : ¬ p true 3 5 := fun t => c747 h h11 _x28 _x33 t h2 _x41
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c1100 h h6 h12 _x25 _x27 t h14 h15 h13)
  have h18 : ¬ p false 2 6 := fun t => c660 h h0 h16 t h1 h3 _x19
  have h19 : ¬ p true 2 6 := fun t => c799 h h17 _x29 _x33 t _x41 h2
  exact c15 h h18 h19
theorem c11802 (_x23 : p true 0 2) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x18 : p false 3 6) (_x41 : p true 4 6) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 1 5 := fun t => c97 h _x24 _x23 h2 h0 t _x29
  have h5 : ¬ p true 1 4 := fun t => c225 h _x24 _x23 _x36 _x41 t _x29
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  exact c590 h h3 _x4 h7 h6 h1 _x18
theorem c11803 (_x25 : ¬ p true 0 4) (_x39 : ¬ p true 3 6) (_x41 : p true 4 6) (_x19 : p false 4 5) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p true 2 3 := fun t => c11801 h t _x25 _x39 _x41 _x19 _x28 _x24 _x27 _x29
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p false 2 6 := fun t => c724 h h3 h5 _x19 h2 h7 t
  have h9 : ¬ p false 2 5 := fun t => c722 h h3 h5 _x19 t h7 h0
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h12 : ¬ p true 3 5 := fun t => c785 h _x29 _x28 h10 _x41 h1 t
  have h13 : ¬ p true 0 2 := fun t => c11802 h t h10 h5 h0 _x41 _x24 _x27 _x29
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c987 h h13 _x25 h4 _x27 h6 t h12 _x39)
  exact c11070 h h11 h1 h0 h15 _x41 h14 h7 h10 _x29
theorem c11804 (_x33 : p true 2 3) (_x25 : p true 0 4) (_x39 : ¬ p true 3 6) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : ¬ p true 2 5 := fun t => c109 h _x25 _x24 _x29 _x28 t h0
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : ¬ p true 2 6 := fun t => c229 h _x25 _x24 _x29 _x28 t _x41
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : ¬ p true 1 6 := fun t => c237 h _x25 _x24 _x33 _x28 t _x41
  have h9 : ¬ p true 1 5 := fun t => c117 h _x25 _x24 _x33 _x28 t h0
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c1911 h h7 h9 h1 t _x27 h8 h3 _x39)
  have h12 : ¬ p true 0 1 := fun t => c29 h _x24 t _x28 h6 h0 h11
  have h13 : ¬ p true 0 2 := fun t => c73 h _x25 t _x28 _x29 h11 h0
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  exact c304 h h15 h14 h10 h4 h5 h2
theorem c11805 (_x23 : p true 0 2) (_x38 : ¬ p true 3 5) (_x36 : ¬ p true 2 6) (_x35 : ¬ p true 2 5) (_x39 : ¬ p true 3 6) (_x41 : p true 4 6) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : ¬ p true 1 5 := fun t => c97 h _x24 _x23 h1 h0 t _x29
  have h4 : ¬ p true 1 6 := fun t => c217 h _x24 _x23 h1 _x41 t _x29
  exact c1911 h h2 h3 _x35 _x38 _x27 h4 _x36 _x39
theorem c11806 (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x41 : p true 4 6) (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c11803 h t _x39 _x41 _x19 h0 _x24 _x27 _x29)
  have h2 : ¬ p true 2 6 := fun t => c229 h h1 _x24 _x29 h0 t _x41
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 2 3 := fun t => c11804 h t h1 _x39 _x41 h0 _x24 _x27 _x29
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p false 3 4 := fun t => c740 h h6 h5 _x19 t h8 h3
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h11 : ¬ p false 0 4 := fun t => c724 h h6 t _x19 h10 h8 h3
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h13 : ¬ p true 2 5 := fun t => c109 h h1 _x24 _x29 h0 t h12
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h16 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h19 : ¬ p true 3 5 := fun t => c29 h _x24 h18 h0 h17 h12 t
  have h20 : ¬ p true 0 2 := fun t => c11805 h t h19 h2 h13 _x39 _x41 _x24 _x27 _x29
  have h21 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h20)
  have h22 : ¬ p false 4 6 := fun t => c626 h h6 h21 h8 h10 _x19 t
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11586 h t h22 h11 h3 h9 h15 _x1 h21 _x7 h16 h5)
  have h24 : ¬ p false 1 3 := fun t => c376 h h6 h5 h14 h8 t h23
  have h25 : ¬ p false 1 5 := fun t => c326 h h6 h21 h8 h10 t h23
  exact c1285 h _x1 _x7 h24 h25 h11 h16 h9 h22
theorem c11807 (_x39 : ¬ p true 3 6) (_x41 : p true 4 6) (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c11803 h t _x39 _x41 _x19 h0 _x24 _x27 _x29)
  have h8 : ¬ p true 2 5 := fun t => c109 h h7 _x24 _x29 h0 t h1
  have h9 : ¬ p true 2 6 := fun t => c229 h h7 _x24 _x29 h0 t _x41
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h12 : ¬ p true 2 3 := fun t => c11804 h t h7 _x39 _x41 h0 _x24 _x27 _x29
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c11806 h t _x39 _x41 _x19 _x7 _x24 _x27 _x29)
  have h15 : ¬ p false 1 5 := fun t => c286 h h5 h14 t h10 h13 h6
  have h16 : ¬ p false 0 2 := fun t => c11616 h h6 h11 h10 _x41 h14 _x24 t _x7 _x19 h2 h3 h5
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  exact c97 h _x24 h18 h4 h1 h17 _x29
theorem c11808 (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c11799 h t _x19 _x7 _x3 _x27 _x29)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c11807 h t h3 _x19 _x7 h2 _x27 _x29)
  have h5 : ¬ p true 0 1 := fun t => c149 h h2 t h0 h1 h3 h4
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h8 : ¬ p true 5 6 := fun t => c761 h _x29 h0 h1 h7 t h4
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p true 2 5 := fun t => c773 h _x29 h0 t h7 h3 h4
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h13 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h16 : ¬ p true 1 6 := fun t => c217 h h2 h15 h1 h3 t _x29
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p false 3 4 := fun t => c546 h _x4 h6 h17 h9 h12 t
  have h19 : ¬ p false 3 6 := fun t => c540 h _x4 h6 h17 t h12 _x19
  have h20 : ¬ p false 2 6 := fun t => c420 h _x4 h6 h17 t h11 _x19
  have h21 : ¬ p false 1 3 := fun t => c604 h h14 _x4 _x19 h12 t h17
  exact c1430 h _x2 _x7 h13 h20 _x3 h21 h18 h19
theorem c11809 (_x18 : p false 3 6) (_x10 : p false 1 5) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x19 : p false 4 5) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : ¬ p true 5 6 := fun t => c761 h _x29 _x28 h1 h0 t _x39
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : ¬ p true 2 5 := fun t => c773 h _x29 _x28 t h0 _x41 _x39
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h6 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p false 3 4 := fun t => c534 h _x4 _x1 _x10 h3 _x18 t
  have h9 : ¬ p false 1 4 := fun t => c518 h h7 _x1 t _x19 h5 _x18
  have h10 : ¬ p false 1 6 := fun t => c540 h _x4 _x1 t _x18 h5 _x19
  have h11 : ¬ p false 2 6 := fun t => c292 h _x2 _x1 _x10 h5 _x18 t
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h16 : ¬ p true 3 5 := fun t => c7460 h h11 _x19 h0 h2 _x18 _x28 h6 _x29 h9 t
  exact c3845 h h15 h1 _x28 h4 h16 _x39 h12 h13 _x29 h14 _x41 h2
theorem c11810 (_x15 : p false 2 6) (_x18 : ¬ p false 3 6) (_x33 : p true 2 3) (_x2 : p false 0 2) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x19 : p false 4 5) (_x28 : p true 1 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : ¬ p true 1 5 := fun t => c751 h t _x28 _x33 _x39 _x41 h0
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : ¬ p true 0 1 := fun t => c149 h h4 t _x28 h3 _x41 _x39
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : ¬ p true 2 5 := fun t => c773 h _x29 _x28 t h0 _x41 _x39
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p true 5 6 := fun t => c761 h _x29 _x28 h3 h0 t _x39
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p false 1 6 := fun t => c8527 h h11 h8 _x18 _x15 _x2 h10 t _x19 _x3 _x33 h2 _x41
  have h13 : ¬ p false 1 4 := fun t => c398 h h11 h6 t _x19 h8 _x15
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  exact c3815 h h1 _x39 h3 _x33 h15 _x29 h14 _x41 h9 h7 _x28
theorem c11811 (_x23 : p true 0 2) (_x2 : p false 0 2) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x19 : p false 4 5) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : ¬ p true 2 5 := fun t => c773 h _x29 _x28 t h0 _x41 _x39
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 1 6 := fun t => c217 h _x24 _x23 h3 _x41 t _x29
  have h6 : ¬ p true 1 4 := fun t => c197 h _x24 _x23 _x28 t _x41 _x39
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  exact c454 h h4 _x2 h2 _x19 h8 h7
theorem c11812 (_x33 : p true 2 3) (_x2 : p false 0 2) (_x25 : ¬ p true 0 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x19 : p false 4 5) (_x28 : p true 1 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p true 0 2 := fun t => c11811 h t _x2 _x39 _x41 _x19 _x28 h0 _x27 _x29
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : ¬ p true 0 1 := fun t => c149 h h0 t _x28 h3 _x41 _x39
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h7 : ¬ p true 5 6 := fun t => c761 h _x29 _x28 h3 h6 t _x39
  have h8 : ¬ p true 2 5 := fun t => c773 h _x29 _x28 t h6 _x41 _x39
  have h9 : ¬ p true 1 5 := fun t => c751 h t _x28 _x33 _x39 _x41 h6
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c1100 h h4 h1 _x25 _x27 h9 h8 t h7)
  have h12 : ¬ p false 3 6 := fun t => c11809 h t h10 _x2 h2 h5 _x39 _x41 _x19 _x28 _x27 _x29
  have h13 : ¬ p true 2 6 := fun t => c785 h _x29 _x28 t _x41 h6 h11
  have h14 : ¬ p false 2 6 := fun t => c11810 h t h12 _x33 _x2 _x39 _x41 _x19 _x28 _x3 _x27 _x29
  exact c15 h h14 h13
theorem c11813 (_x25 : ¬ p true 0 4) (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c11799 h t _x19 _x7 _x3 _x27 _x29)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c11807 h t h3 _x19 _x7 h2 _x27 _x29)
  have h5 : ¬ p true 0 1 := fun t => c149 h h2 t h0 h1 h3 h4
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h8 : ¬ p true 5 6 := fun t => c761 h _x29 h0 h1 h7 t h4
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p true 2 5 := fun t => c773 h _x29 h0 t h7 h3 h4
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c11808 h t h14 _x19 _x7 _x3 _x27 _x29)
  have h16 : ¬ p true 2 3 := fun t => c11812 h t h15 _x25 h4 h3 _x19 h0 _x3 _x27 _x29
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h18 : ¬ p false 2 6 := fun t => c724 h h13 h14 _x19 h12 h17 t
  have h19 : ¬ p false 1 6 := fun t => c308 h h15 h6 t h9 h12 h17
  have h20 : ¬ p false 3 4 := fun t => c714 h h13 h14 t h17 h11 h9
  have h21 : ¬ p false 1 4 := fun t => c56 h h15 h6 t _x19 h12 h17
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c16 h h20 t)
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c9 h h21 t)
  have h26 : ¬ p true 3 5 := fun t => c785 h _x29 h0 h22 h3 h7 t
  exact c3845 h h22 h1 h0 h10 h26 h4 h24 h25 _x29 h23 h3 h8
theorem c11814 (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c11799 h t _x19 _x7 _x3 _x27 _x29)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c11807 h t h7 _x19 _x7 h1 _x27 _x29)
  have h9 : ¬ p true 2 5 := fun t => c773 h _x29 h0 t h2 h7 h8
  have h10 : ¬ p true 0 1 := fun t => c149 h h1 t h0 h4 h7 h8
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c11813 h t _x19 _x7 _x3 _x27 _x29)
  have h14 : ¬ p true 1 6 := fun t => c247 h h13 h1 h8 t h0 h4
  have h15 : ¬ p true 2 6 := fun t => c229 h h13 h1 _x29 h0 t h7
  have h16 : ¬ p true 0 2 := fun t => c193 h h13 t h0 _x29 h8 h7
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h20 : ¬ p false 2 3 := fun t => c298 h h6 h12 h17 h18 t h3
  have h21 : ¬ p false 3 6 := fun t => c304 h h19 h12 h17 t h3 h11
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  exact c11810 h h18 h21 h22 h19 h8 h7 _x19 h0 _x3 _x27 _x29
theorem c11815 (_x23 : p true 0 2) (_x4 : p false 0 4) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : ¬ p true 1 5 := fun t => c97 h _x24 _x23 h4 h2 t _x29
  have h6 : ¬ p false 2 3 := fun t => c11796 h _x39 _x23 t _x41 _x28 _x24 _x27 _x29
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h8 : ¬ p true 0 1 := fun t => c11781 h _x39 t h6 _x41 _x28 _x24 _x27 _x29
  have h9 : ¬ p false 0 1 := fun t => c528 h _x4 t h7 h3 h0 h1
  exact c1 h h9 h8
theorem c11816 (_x22 : p true 0 1) (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : ¬ p true 3 5 := fun t => c29 h _x24 _x22 _x28 h2 h1 t
  have h5 : ¬ p true 2 3 := fun t => c11780 h _x35 h0 _x22 t _x28 _x24 _x27 _x29
  have h6 : ¬ p true 3 4 := fun t => c33 h _x24 _x22 _x28 _x35 h1 t
  exact c987 h _x23 _x25 h3 _x27 h5 h6 h4 _x39
theorem c11817 (_x36 : ¬ p true 2 6) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x22 : ¬ p true 0 1) (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h6 : ¬ p false 1 4 := fun t => c522 h h3 h5 t h0 h1 h4
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c3682 h _x23 _x39 h8 _x22 _x33 h7 _x31 _x41 _x29 t _x36 _x35 _x28)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c3718 h h2 _x23 _x22 _x31 t _x39 h7 _x33 _x41 _x36 _x35)
  exact c791 h h11 _x29 _x33 h9 h8 h10
theorem c11818 (_x12 : ¬ p false 2 3) (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h5 : ¬ p false 1 5 := fun t => c528 h h0 h4 t h3 h1 h2
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 1 4 := fun t => c522 h h8 h4 t h2 h1 h3
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h12 : ¬ p false 2 5 := fun t => c648 h h0 h11 t h3 h1 h2
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h15 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c11817 h t h16 h6 _x22 h13 _x23 _x39 _x41 _x28 _x27 _x29)
  have h18 : ¬ p true 5 6 := fun t => c801 h h10 _x29 h16 h17 t h14
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c1148 h _x22 _x23 _x25 h7 t _x39 _x41 h18)
  have h21 : ¬ p false 1 3 := fun t => c508 h h0 h4 t h3 h19 h2
  have h22 : ¬ p true 3 4 := fun t => c807 h h20 _x29 t h14 h13 h17
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h22)
  have h24 : ¬ p false 2 6 := fun t => c662 h h8 h11 t h2 h23 h3
  have h25 : ¬ p false 1 6 := fun t => c542 h h8 h4 t h2 h23 h3
  exact c1162 h h21 h9 h5 h25 _x12 h15 h12 h24
theorem c11819 (_x25 : ¬ p true 0 4) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : ¬ p true 0 2 := fun t => c11815 h t h8 _x39 _x41 _x28 _x24 _x27 _x29
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : ¬ p false 2 5 := fun t => c648 h h8 h10 t h3 h0 h1
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h13 : ¬ p true 0 1 := fun t => c11816 h t h12 h9 _x25 _x39 _x28 _x24 _x27 _x29
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h15 : ¬ p false 1 4 := fun t => c522 h h7 h14 t h1 h0 h3
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c11818 h t h13 h9 _x25 _x39 _x41 _x28 _x27 _x29)
  have h18 : ¬ p false 2 6 := fun t => c726 h h7 h8 h1 t h17 h3
  have h19 : ¬ p false 5 6 := fun t => c628 h h8 h10 h17 h3 t h1
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h22 : ¬ p true 2 3 := fun t => c801 h h16 _x29 t h20 h21 h2
  have h23 : ¬ p true 3 4 := fun t => c789 h _x29 _x28 h20 h21 h2 t
  have h24 : ¬ p true 3 5 := fun t => c7539 h h2 h9 _x25 _x24 h21 h0 _x28 h4 h5 _x29 h15 t
  exact c992 h h13 _x25 h6 _x27 h22 h23 h24 _x39
theorem c11820 (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c11819 h t _x39 _x41 _x28 _x24 _x27 _x29)
  have h2 : ¬ p true 2 5 := fun t => c109 h h1 _x24 _x29 _x28 t h0
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : ¬ p true 1 5 := fun t => c97 h _x24 _x23 h3 h0 t _x29
  have h5 : ¬ p true 3 5 := fun t => c73 h h1 _x23 _x28 _x29 t h0
  exact c11788 h h5 h4 h2 h1 _x39 _x41 _x24 _x27 _x29
theorem c11821 (_x10 : p false 1 5) (_x15 : p false 2 6) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x16 : ¬ p false 3 4) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x7 : ¬ p false 1 2) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c372 h _x6 _x5 _x10 t _x12 _x15
  have h1 : ¬ p false 1 6 := fun t => c326 h _x6 _x2 _x12 _x17 _x10 t
  exact c1281 h _x1 _x7 h0 h1 _x4 _x13 _x16 _x19
theorem c11822 (_x10 : ¬ p false 1 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x16 : ¬ p false 3 4) (_x4 : ¬ p false 0 4) (_x14 : p false 2 5) (_x19 : ¬ p false 4 5) (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c1276 h _x1 _x7 _x10 t _x4 _x13 _x16 _x19)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1286 h _x1 _x7 t _x10 _x4 _x13 _x16 _x19)
  exact c376 h _x6 _x5 _x14 _x12 h1 h0
theorem c11823 (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x19 : ¬ p false 4 5) (_x7 : ¬ p false 1 2) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c11819 h t _x39 _x41 h3 _x24 _x27 _x29)
  have h5 : ¬ p true 2 5 := fun t => c109 h h4 _x24 _x29 h3 t h2
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 2 := fun t => c11820 h t _x39 _x41 h3 _x24 _x27 _x29
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : ¬ p false 3 4 := fun t => c646 h h7 h9 h6 h0 t h1
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h12 : ¬ p false 0 4 := fun t => c648 h t h9 h6 h0 h11 h1
  have h13 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h14 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c11781 h _x39 h16 t _x41 h3 _x24 _x27 _x29)
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c11822 h t h17 _x1 h10 h12 h6 _x19 _x7 h13 h7 h15)
  have h19 : ¬ p false 1 3 := fun t => c330 h h7 h9 h6 h18 t h11
  have h20 : ¬ p false 1 6 := fun t => c326 h h7 h9 h17 h0 h18 t
  exact c1281 h _x1 _x7 h19 h20 h12 h13 h10 _x19
theorem c11824 (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x19 : ¬ p false 4 5) (_x7 : ¬ p false 1 2) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c11819 h t _x39 _x41 h1 _x24 _x27 _x29)
  have h9 : ¬ p true 2 5 := fun t => c109 h h8 _x24 _x29 h1 t h2
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : ¬ p true 0 2 := fun t => c11820 h t _x39 _x41 h1 _x24 _x27 _x29
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c648 h t h12 h10 h3 h7 h0
  have h14 : ¬ p false 3 4 := fun t => c646 h h6 h12 h10 h3 t h0
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c11823 h t _x39 _x41 _x19 _x7 _x24 _x27 _x29)
  have h16 : ¬ p false 1 6 := fun t => c304 h h12 h15 t h7 h3 h10
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h18 : ¬ p true 5 6 := fun t => c561 h h8 _x24 _x29 h17 t h2
  have h19 : ¬ p true 2 6 := fun t => c233 h h8 _x24 _x29 h17 t h5
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h22 : ¬ p false 1 3 := fun t => c284 h h12 h15 t h7 h20 h10
  have h23 : ¬ p false 1 5 := fun t => c292 h h12 h15 t h3 h7 h21
  exact c1266 h _x7 h22 h23 h16 h13 h4 h14 _x19
theorem c11825 (_x22 : p true 0 1) (_x25 : ¬ p true 0 4) (_x2 : ¬ p false 0 2) (_x41 : ¬ p true 4 6) (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : ¬ p true 1 5 := fun t => c97 h h2 h4 h3 h1 t _x29
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p false 4 5 := fun t => c11814 h t _x7 _x3 _x27 _x29
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c11824 h t _x41 h7 _x7 h2 _x27 _x29)
  have h9 : ¬ p true 5 6 := fun t => c761 h _x29 h6 h3 h1 t h8
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : ¬ p true 3 5 := fun t => c29 h h2 _x22 h6 h3 h1 t
  have h12 : ¬ p false 2 5 := fun t => c11784 h _x2 h0 t h8 h5 _x22 _x41 _x7 _x3 _x27 _x29
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h14 : ¬ p true 1 4 := fun t => c105 h h2 h4 h13 h1 t _x29
  have h15 : ¬ p true 3 4 := fun t => c33 h h2 _x22 h6 h13 h1 t
  exact c1799 h _x25 h14 h15 _x41 h10 h5 h11 h9
theorem c11826 (_x25 : ¬ p true 0 4) (_x2 : ¬ p false 0 2) (_x41 : ¬ p true 4 6) (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : ¬ p true 1 5 := fun t => c97 h h1 h3 h2 h0 t _x29
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p false 4 5 := fun t => c11814 h t _x7 _x3 _x27 _x29
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c11824 h t _x41 h7 _x7 h1 _x27 _x29)
  have h9 : ¬ p true 5 6 := fun t => c761 h _x29 h6 h2 h0 t h8
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h13 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h16 : ¬ p true 0 1 := fun t => c11825 h t _x25 _x2 _x41 _x7 _x3 _x27 _x29
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h18 : ¬ p false 3 6 := fun t => c528 h h15 h17 h5 h12 t h11
  have h19 : ¬ p false 3 4 := fun t => c526 h h14 h17 h5 h12 t h11
  have h20 : ¬ p false 1 3 := fun t => c508 h h15 h17 t h12 h10 h11
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c1435 h _x2 _x7 h13 t _x3 h20 h19 h18)
  exact c11792 h _x2 h21 h18 h15 h20 h17 h11 _x7 _x3 _x27 _x29
theorem c11827 (_x2 : ¬ p false 0 2) (_x41 : ¬ p true 4 6) (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p false 4 5 := fun t => c11814 h t _x7 _x3 _x27 _x29
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c11824 h t _x41 h1 _x7 h0 _x27 _x29)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h7 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h13 : ¬ p true 1 5 := fun t => c97 h h0 h12 h8 h5 t _x29
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c11826 h t _x2 _x41 _x7 _x3 _x27 _x29)
  have h16 : ¬ p true 2 5 := fun t => c109 h h15 h0 _x29 h4 t h5
  have h17 : ¬ p true 1 6 := fun t => c247 h h15 h0 h2 t h4 h8
  have h18 : ¬ p true 3 5 := fun t => c73 h h15 h12 h4 _x29 t h5
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c1910 h h10 h13 h16 h18 _x27 h17 t _x41)
  have h21 : ¬ p true 0 1 := fun t => c163 h h15 t _x29 h2 h20 h8
  have h22 : ¬ p true 1 4 := fun t => c249 h h15 h0 h2 h20 h4 t
  have h23 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h21)
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h22)
  have h25 : ¬ p false 3 4 := fun t => c526 h h9 h23 h14 h6 t h3
  have h26 : ¬ p false 3 6 := fun t => c522 h h11 h23 h24 h3 t h6
  have h27 : ¬ p false 2 6 := fun t => c402 h h11 h23 h24 h3 t h19
  have h28 : ¬ p false 1 3 := fun t => c614 h h9 h11 h6 t h24 h3
  exact c1430 h _x2 _x7 h7 h27 _x3 h28 h25 h26
theorem c11828 (_x1 : ¬ p false 0 1) (_x4 : p false 0 4) (_x41 : ¬ p true 4 6) (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p false 4 5 := fun t => c11814 h t _x7 _x3 _x27 _x29
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c11824 h t _x41 h4 _x7 h3 _x27 _x29)
  have h6 : ¬ p true 5 6 := fun t => c761 h _x29 h1 h2 h0 t h5
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c11827 h t _x41 _x7 _x3 _x27 _x29)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h11 : ¬ p false 2 3 := fun t => c628 h _x4 h9 t h8 h7 h10
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h15 : ¬ p true 3 5 := fun t => c29 h h3 h14 h1 h2 h0 t
  have h16 : ¬ p true 1 5 := fun t => c67 h h3 h14 t h0 h2 h12
  have h17 : ¬ p true 2 5 := fun t => c11782 h t h6 h16 h15 h14 h12 _x41 h1 h3 h0 _x29
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h20 : ¬ p false 1 4 := fun t => c450 h h13 h9 h19 h18 t h10
  have h21 : ¬ p false 3 6 := fun t => c648 h _x4 h9 h19 h8 t h10
  have h22 : ¬ p false 3 4 := fun t => c646 h h13 h9 h19 h8 t h10
  have h23 : ¬ p false 1 6 := fun t => c452 h _x4 h9 h19 h18 t h10
  exact c1230 h _x1 _x7 h20 h23 _x3 h11 h22 h21
theorem c11829 (_x18 : p false 3 6) (_x35 : p true 2 5) (_x1 : p false 0 1) (_x33 : p true 2 3) (_x4 : p false 0 4) (_x39 : p true 3 6) (_x41 : ¬ p true 4 6) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : ¬ p true 5 6 := fun t => c761 h _x29 _x28 h1 h0 t _x39
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 1 5 := fun t => c528 h _x4 _x1 t h4 _x18 h3
  have h8 : ¬ p true 0 1 := fun t => c11780 h _x35 _x18 t _x33 _x28 _x24 _x27 _x29
  have h9 : ¬ p false 1 4 := fun t => c522 h h6 _x1 t h3 _x18 h4
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h12 : ¬ p true 2 6 := fun t => c819 h h10 _x29 _x39 t h1 h0
  have h13 : ¬ p true 0 2 := fun t => c97 h _x24 t h1 h0 h10 _x29
  have h14 : ¬ p true 1 6 := fun t => c859 h t h10 h0 h1 _x33 _x39
  exact c3658 h h13 h8 _x33 h0 h11 h10 _x41 h14 _x29 h2 h12 _x35 _x28
theorem c11830 (_x22 : p true 0 1) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x42 : ¬ p true 5 6) (_x41 : ¬ p true 4 6) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : ¬ p true 3 5 := fun t => c29 h _x24 _x22 _x28 h1 h0 t
  have h3 : ¬ p true 1 5 := fun t => c67 h _x24 _x22 t h0 h1 _x33
  exact c11782 h _x35 _x42 h3 h2 _x22 _x33 _x41 _x28 _x24 h0 _x29
theorem c11831 (_x23 : p true 0 2) (_x14 : ¬ p false 2 5) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x41 : ¬ p true 4 6) (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : ¬ p false 4 5 := fun t => c11814 h t _x7 _x3 _x27 _x29
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c11824 h t _x41 h6 _x7 h5 _x27 _x29)
  have h8 : ¬ p true 5 6 := fun t => c761 h _x29 h3 h4 h2 t h7
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c11828 h t _x4 _x41 _x7 _x3 _x27 _x29)
  have h11 : ¬ p false 1 3 := fun t => c508 h _x4 h10 t h1 h9 h0
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c11827 h t _x41 _x7 _x3 _x27 _x29)
  have h13 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h15 : ¬ p true 1 5 := fun t => c97 h h5 _x23 h4 h2 t _x29
  have h16 : ¬ p true 1 4 := fun t => c105 h h5 _x23 _x35 h2 t _x29
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h19 : ¬ p false 3 4 := fun t => c526 h h14 h10 h17 h1 t h0
  have h20 : ¬ p false 2 6 := fun t => c464 h _x4 h12 t h9 h17 h18
  exact c5246 h h11 h13 _x14 h17 _x4 _x3 h14 h19 h20 h18 _x7
theorem c11832 (_x10 : p false 1 5) (_x14 : ¬ p false 2 5) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x41 : ¬ p true 4 6) (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : ¬ p true 0 2 := fun t => c11831 h t _x14 _x35 h0 _x41 _x7 _x3 _x27 _x29
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : ¬ p false 4 5 := fun t => c11814 h t _x7 _x3 _x27 _x29
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c11824 h t _x41 h6 _x7 h2 _x27 _x29)
  have h8 : ¬ p true 5 6 := fun t => c761 h _x29 h3 h5 h4 t h7
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c11827 h t _x41 _x7 _x3 _x27 _x29)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h13 : ¬ p false 2 3 := fun t => c628 h h0 h11 t h10 h9 h12
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p true 0 1 := fun t => c11830 h t _x35 h14 h8 _x41 h3 h2 _x27 _x29
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c11828 h t h0 _x41 _x7 _x3 _x27 _x29)
  have h17 : ¬ p false 3 6 := fun t => c11829 h t _x35 h16 h14 h0 h7 _x41 h3 h2 _x27 _x29
  have h18 : ¬ p false 1 3 := fun t => c508 h h0 h16 t h10 h9 h12
  have h19 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h21 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h22 : ¬ p false 3 4 := fun t => c526 h h20 h16 _x10 h10 t h12
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c16 h h22 t)
  have h24 : p false 2 6 := Classical.byContradiction (fun t => c1415 h _x7 h19 _x14 t _x3 h18 h22 h17)
  have h25 : ¬ p true 1 6 := fun t => c771 h t h3 _x35 h4 h23 h7
  have h26 : ¬ p false 1 4 := fun t => c464 h h0 h11 h24 h9 _x10 t
  have h27 : p true 2 6 := Classical.byContradiction (fun t => c1149 h h15 h1 _x25 h21 h25 t _x41 h8)
  have h28 : p true 1 4 := Classical.byContradiction (fun t => c9 h h26 t)
  exact c821 h h28 _x29 h7 h27 _x35 h4
theorem c11833 (_x14 : ¬ p false 2 5) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x41 : ¬ p true 4 6) (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : ¬ p false 4 5 := fun t => c11814 h t _x7 _x3 _x27 _x29
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c11824 h t _x41 h4 _x7 h0 _x27 _x29)
  have h6 : ¬ p true 5 6 := fun t => c761 h _x29 h1 h3 h2 t h5
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c11827 h t _x41 _x7 _x3 _x27 _x29)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : ¬ p false 2 3 := fun t => c628 h h11 h9 t h8 h7 h10
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : ¬ p true 0 1 := fun t => c11830 h t _x35 h13 h6 _x41 h1 h0 _x27 _x29
  have h15 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h16 : ¬ p true 0 2 := fun t => c11831 h t _x14 _x35 h11 _x41 _x7 _x3 _x27 _x29
  have h17 : ¬ p false 1 5 := fun t => c11832 h t _x14 _x35 _x25 _x41 _x7 _x3 _x27 _x29
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h19 : ¬ p true 2 6 := fun t => c819 h h18 _x29 h5 t h3 h2
  have h20 : ¬ p true 1 6 := fun t => c859 h t h18 h2 h3 h13 h5
  exact c1149 h h14 h16 _x25 h15 h20 h19 _x41 h6
theorem c11834 (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x41 : ¬ p true 4 6) (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c11828 h t h0 _x41 _x7 _x3 _x27 _x29)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : ¬ p false 4 5 := fun t => c11814 h t _x7 _x3 _x27 _x29
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c11824 h t _x41 h6 _x7 h5 _x27 _x29)
  have h8 : ¬ p true 5 6 := fun t => c761 h _x29 h3 h4 h2 t h7
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c11827 h t _x41 _x7 _x3 _x27 _x29)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h13 : ¬ p false 2 3 := fun t => c628 h h0 h11 t h10 h9 h12
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h16 : ¬ p true 0 1 := fun t => c11830 h t _x35 h14 h8 _x41 h3 h5 _x27 _x29
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c11833 h t _x35 _x25 _x41 _x7 _x3 _x27 _x29)
  have h18 : ¬ p false 1 4 := fun t => c404 h h11 h1 t h12 h9 h17
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h20 : ¬ p true 2 6 := fun t => c821 h h19 _x29 h7 t _x35 h2
  have h21 : ¬ p true 0 2 := fun t => c105 h h5 t _x35 h2 h19 _x29
  exact c7724 h h7 h16 h15 h14 h20 _x35 _x41 h21 h2 _x25 h3 h19
theorem c11835 (_x22 : p true 0 1) (_x30 : p true 1 4) (_x14 : p false 2 5) (_x1 : p false 0 1) (_x33 : p true 2 3) (_x4 : p false 0 4) (_x39 : p true 3 6) (_x20 : p false 4 6) (_x24 : p true 0 3) (_x40 : p true 4 5) (_x34 : p true 2 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c67 h _x24 _x22 t _x40 _x34 _x33
  have h1 : ¬ p true 2 6 := fun t => c169 h _x24 _x22 _x30 _x34 t _x39
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  exact c408 h _x4 _x1 h2 _x14 h3 _x20
theorem c11836 (_x23 : p true 0 2) (_x30 : p true 1 4) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x39 : p true 3 6) (_x20 : p false 4 6) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : ¬ p true 1 5 := fun t => c97 h _x24 _x23 h1 h0 t _x29
  have h3 : ¬ p true 1 6 := fun t => c213 h _x24 _x23 h1 _x30 t _x39
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  exact c452 h _x4 _x2 _x14 h4 h5 _x20
theorem c11837 (_x31 : ¬ p true 1 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x35 : ¬ p true 2 5) (_x25 : ¬ p true 0 4) (_x2 : p false 0 2) (_x42 : ¬ p true 5 6) (_x39 : p true 3 6) (_x20 : p false 4 6) (_x28 : p true 1 2) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c1100 h _x22 _x23 _x25 _x27 _x31 _x35 t _x42)
  have h4 : ¬ p false 1 6 := fun t => c452 h h1 _x2 h0 h2 t _x20
  have h5 : ¬ p true 1 6 := fun t => c759 h t _x28 _x34 _x40 h3 _x39
  exact c11 h h4 h5
theorem c11838 (_x25 : ¬ p true 0 4) (_x41 : ¬ p true 4 6) (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c11827 h t _x41 _x7 _x3 _x27 _x29)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : ¬ p false 4 5 := fun t => c11814 h t _x7 _x3 _x27 _x29
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c11824 h t _x41 h5 _x7 h4 _x27 _x29)
  have h7 : ¬ p true 5 6 := fun t => c761 h _x29 h2 h3 h1 t h6
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h13 : ¬ p false 2 3 := fun t => c628 h h12 h0 t h10 h8 h9
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c11828 h t h12 _x41 _x7 _x3 _x27 _x29)
  have h16 : ¬ p true 2 5 := fun t => c11834 h t _x25 _x41 _x7 _x3 _x27 _x29
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h18 : ¬ p false 1 4 := fun t => c404 h h0 h15 t h9 h8 h17
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h20 : ¬ p true 0 1 := fun t => c11835 h t h19 h17 h15 h14 h12 h6 h9 h4 h1 h3
  have h21 : ¬ p true 0 2 := fun t => c11836 h t h19 h17 h12 h0 h6 h9 h4 _x27 _x29
  have h22 : p true 1 5 := Classical.byContradiction (fun t => c11837 h t h21 h20 h16 _x25 h0 h7 h6 h9 h2 h1 h3 _x27)
  have h23 : ¬ p true 2 6 := fun t => c819 h h22 _x29 h6 t h3 h1
  have h24 : ¬ p true 1 6 := fun t => c859 h t h22 h1 h3 h14 h6
  exact c1149 h h20 h21 _x25 h11 h24 h23 _x41 h7
theorem c11839 (_x1 : ¬ p false 0 1) (_x41 : ¬ p true 4 6) (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c11827 h t _x41 _x7 _x3 _x27 _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c11838 h t _x41 _x7 _x3 _x27 _x29)
  have h6 : ¬ p true 2 5 := fun t => c109 h h5 h4 _x29 h3 t h2
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p false 4 5 := fun t => c11814 h t _x7 _x3 _x27 _x29
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c11824 h t _x41 h9 _x7 h4 _x27 _x29)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h12 : ¬ p true 1 6 := fun t => c247 h h5 h4 h10 t h3 h11
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p false 1 3 := fun t => c334 h h8 h0 h7 h1 t h13
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h16 : ¬ p false 3 4 := fun t => c646 h h8 h0 h7 h1 t h15
  have h17 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h18 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h20 : ¬ p false 0 4 := fun t => c11828 h _x1 t _x41 _x7 _x3 _x27 _x29
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c1286 h _x1 _x7 h14 t h20 h17 h16 h9)
  have h22 : ¬ p true 3 5 := fun t => c29 h h4 h19 h3 h11 h2 t
  have h23 : ¬ p true 2 6 := fun t => c163 h h5 h19 _x29 h10 t h11
  have h24 : ¬ p false 2 3 := fun t => c326 h h8 h0 t h1 h21 h13
  have h25 : p true 1 5 := Classical.byContradiction (fun t => c1910 h h18 t h6 h22 _x27 h12 h23 _x41)
  have h26 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  exact c67 h h4 h19 h25 h2 h11 h26
theorem c11840 (_x41 : ¬ p true 4 6) (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 4 5 := fun t => c11814 h t _x7 _x3 _x27 _x29
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c11824 h t _x41 h0 _x7 h2 _x27 _x29)
  have h10 : ¬ p true 5 6 := fun t => c761 h _x29 h1 h6 h3 t h9
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c11827 h t _x41 _x7 _x3 _x27 _x29)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c11838 h t _x41 _x7 _x3 _x27 _x29)
  have h14 : ¬ p true 2 5 := fun t => c109 h h13 h2 _x29 h1 t h3
  have h15 : ¬ p true 1 6 := fun t => c247 h h13 h2 h9 t h1 h6
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : ¬ p false 1 3 := fun t => c334 h h7 h12 h16 h4 t h17
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c11839 h t _x41 _x7 _x3 _x27 _x29)
  have h20 : ¬ p false 2 3 := fun t => c308 h h12 h19 h17 h11 h4 t
  have h21 : ¬ p false 1 4 := fun t => c404 h h12 h19 t h8 h11 h16
  have h22 : ¬ p false 3 6 := fun t => c304 h h12 h19 h17 t h4 h16
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h24 : p false 0 4 := Classical.byContradiction (fun t => c1631 h _x3 h18 h20 h22 t h21 h5 h0)
  have h25 : ¬ p true 1 5 := fun t => c117 h h13 h2 h23 h1 t h3
  have h26 : ¬ p false 1 5 := fun t => c452 h h24 h12 h16 t h17 h8
  exact c10 h h26 h25
theorem c11841 (_x18 : p false 3 6) (_x4 : p false 0 4) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 1 6 := fun t => c217 h _x24 _x23 h0 _x41 t _x29
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h4 : ¬ p true 1 5 := fun t => c97 h _x24 _x23 h0 h3 t _x29
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 1 4 := fun t => c592 h h7 _x4 t h2 _x18 h5
  have h9 : ¬ p true 2 6 := fun t => c11802 h _x23 t _x4 _x18 _x41 _x24 _x27 _x29
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c6930 h _x28 h4 _x27 h6 h9 _x23 h10 _x41 _x24 h3 t h1)
  exact c105 h _x24 _x23 h11 h3 h10 _x29
theorem c11842 (_x4 : p false 0 4) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c11840 h t _x7 _x3 _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : ¬ p true 1 6 := fun t => c217 h h2 h3 h1 h0 t _x29
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h7 : ¬ p true 1 5 := fun t => c97 h h2 h3 h1 h6 t _x29
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h11 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 3 4 := fun t => c598 h h12 _x4 t h10 h8 h5
  have h16 : ¬ p false 3 6 := fun t => c11841 h t _x4 h3 h0 h9 h2 _x27 _x29
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h18 : ¬ p true 2 5 := fun t => c773 h _x29 h9 t h6 h0 h17
  have h19 : ¬ p true 5 6 := fun t => c761 h _x29 h9 h1 h6 t h17
  have h20 : ¬ p true 1 4 := fun t => c197 h h2 h3 h9 t h0 h17
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h24 : ¬ p false 2 6 := fun t => c472 h h14 _x4 h23 h5 t h21
  have h25 : ¬ p false 1 3 := fun t => c586 h h12 _x4 h23 t h10 h22
  exact c1430 h _x2 _x7 h11 h24 _x3 h25 h15 h16
theorem c11843 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c11840 h t _x7 _x3 _x27 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : ¬ p false 0 4 := fun t => c11842 h t _x2 _x7 _x3 _x27 _x29
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : ¬ p true 2 5 := fun t => c109 h h6 h2 _x29 h1 t h3
  have h8 : ¬ p true 2 6 := fun t => c229 h h6 h2 _x29 h1 t h0
  have h9 : ¬ p true 3 6 := fun t => c193 h h6 h4 h1 _x29 t h0
  have h10 : ¬ p true 3 5 := fun t => c73 h h6 h4 h1 _x29 t h3
  exact c11805 h h4 h10 h8 h7 h9 h0 h2 _x27 _x29
theorem c11844 (_x12 : ¬ p false 2 3) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x9 : ¬ p false 1 4) (_x10 : p false 1 5) (_x14 : ¬ p false 2 5) (_x35 : p true 2 5) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x41 : p true 4 6) (_x19 : ¬ p false 4 5) (_x7 : ¬ p false 1 2) (_x40 : p true 4 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c1462 h _x7 _x12 _x14 _x15 _x9 t _x19 _x20)
  have h4 : ¬ p true 1 6 := fun t => c795 h t _x29 h2 _x35 _x40 _x41
  have h5 : ¬ p false 1 6 := fun t => c600 h h1 _x4 h3 _x18 t _x10
  exact c11 h h5 h4
theorem c11845 (_x10 : p false 1 5) (_x14 : ¬ p false 2 5) (_x1 : p false 0 1) (_x35 : p true 2 5) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x41 : p true 4 6) (_x19 : ¬ p false 4 5) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 1 4 := fun t => c590 h h3 _x4 t _x10 h2 _x18
  have h5 : ¬ p false 4 6 := fun t => c528 h _x4 _x1 _x10 h2 _x18 t
  have h6 : ¬ p false 2 6 := fun t => c292 h _x2 _x1 _x10 h2 _x18 t
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h9 : ¬ p true 3 5 := fun t => c785 h _x29 h0 h8 _x41 h1 t
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c11844 h t h6 h5 h4 _x10 _x14 _x35 _x18 _x4 _x41 _x19 _x7 h1 _x29)
  have h11 : ¬ p false 5 6 := fun t => c296 h _x2 _x1 _x10 t _x18 h10
  have h12 : ¬ p false 1 6 := fun t => c326 h h3 _x2 h10 h2 _x10 t
  have h13 : ¬ p true 3 4 := fun t => c11070 h _x35 h1 _x18 t _x41 _x2 h10 h8 _x29
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  exact c3605 h h1 h7 _x41 h13 h15 _x29 h14 h9 h8 _x35 h0
theorem c11846 (_x9 : p false 1 4) (_x31 : p true 1 5) (_x22 : ¬ p true 0 1) (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x39 : ¬ p true 3 6) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 4 6 := fun t => c522 h h8 h0 _x9 t h1 h4
  have h10 : ¬ p false 1 6 := fun t => c592 h h8 _x4 _x9 t h1 h4
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : ¬ p true 2 3 := fun t => c795 h h11 _x29 t _x35 h3 _x41
  have h13 : ¬ p true 3 5 := fun t => c811 h h11 _x29 t _x35 h6 _x41
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c3457 h h7 _x23 _x22 _x31 h12 _x39 t h13 h11 h6 _x35)
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h16 : ¬ p true 2 6 := fun t => c11613 h _x35 h14 t h11 _x41 h0 _x2 h2 h6 _x29
  have h17 : ¬ p true 5 6 := fun t => c777 h _x29 h2 _x35 t _x41 h14
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h20 : ¬ p false 3 4 := fun t => c666 h _x4 _x2 h18 h19 h4 t
  have h21 : ¬ p false 1 3 := fun t => c10941 h t h14 h4 h0 h15 h18 _x27 _x29
  exact c4053 h h15 h10 h9 h20 h21 h5 _x7 h1 h19 _x4 _x2 h0
theorem c11847 (_x36 : ¬ p true 2 6) (_x20 : p false 4 6) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x22 : ¬ p true 0 1) (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x39 : ¬ p true 3 6) (_x4 : p false 0 4) (_x41 : p true 4 6) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p false 2 3 := fun t => c726 h h3 _x4 _x20 h4 t h1
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : ¬ p true 1 6 := fun t => c795 h t _x29 h6 _x35 h0 _x41
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c3610 h h2 _x23 _x22 _x30 _x39 h7 _x31 h6 t _x36 _x35)
  exact c797 h _x30 _x29 h6 _x35 h8 _x41
theorem c11848 (_x36 : p true 2 6) (_x31 : p true 1 5) (_x22 : ¬ p true 0 1) (_x35 : p true 2 5) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : ¬ p true 3 5 := fun t => c785 h _x29 _x28 _x36 _x41 h0 t
  have h3 : ¬ p true 2 3 := fun t => c799 h _x31 _x29 t _x36 _x41 h0
  have h4 : ¬ p true 3 4 := fun t => c809 h _x31 _x29 t _x41 _x36 _x35
  exact c992 h _x22 _x25 h1 _x27 h3 h4 h2 _x39
theorem c11849 (_x33 : p true 2 3) (_x36 : ¬ p true 2 6) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x22 : ¬ p true 0 1) (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x39 : ¬ p true 3 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 1 6 := fun t => c795 h t _x29 _x33 _x35 _x40 _x41
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c3610 h h0 _x23 _x22 _x30 _x39 h1 _x31 _x33 t _x36 _x35)
  exact c797 h _x30 _x29 _x33 _x35 h2 _x41
theorem c11850 (_x10 : ¬ p false 1 5) (_x22 : ¬ p true 0 1) (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x2 : p false 0 2) (_x41 : p true 4 6) (_x19 : ¬ p false 4 5) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h10 : ¬ p false 1 4 := fun t => c11846 h t h9 _x22 _x35 _x23 _x39 h1 _x2 _x41 _x7 _x27 _x29
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : ¬ p true 2 6 := fun t => c11848 h t h9 _x22 _x35 _x39 _x25 _x41 h2 _x27 _x29
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : ¬ p false 4 6 := fun t => c11847 h h12 t h11 h9 _x22 _x35 _x23 _x39 h1 _x41 _x27 _x29
  have h15 : ¬ p true 2 3 := fun t => c11849 h t h12 h11 h9 _x22 _x35 _x23 _x39 _x41 h3 _x29
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c298 h h8 h0 t h13 h16 h4
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : ¬ p true 3 5 := fun t => c811 h h18 _x29 t _x35 h6 _x41
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c3457 h h7 _x23 _x22 h9 h15 _x39 t h19 h18 h6 _x35)
  have h21 : ¬ p true 5 6 := fun t => c777 h _x29 h2 _x35 t _x41 h20
  have h22 : ¬ p false 1 3 := fun t => c10941 h t h20 h4 h0 h16 h13 _x27 _x29
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c1262 h _x7 h22 _x10 h17 h5 t _x19 h14)
  exact c666 h h1 _x2 h13 h23 h4 h24
theorem c11851 (_x35 : p true 2 5) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x2 : p false 0 2) (_x41 : p true 4 6) (_x19 : ¬ p false 4 5) (_x7 : ¬ p false 1 2) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : ¬ p true 0 2 := fun t => c11841 h h2 h1 t _x41 h0 _x24 _x27 _x29
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 1 := fun t => c11816 h t _x35 h3 _x25 _x39 h0 _x24 _x27 _x29
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c11850 h t h7 _x35 h3 _x39 _x25 _x2 _x41 _x19 _x7 _x27 _x29)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c11845 h h9 t h8 _x35 h2 h1 _x2 _x41 _x19 _x7 _x27 _x29)
  have h11 : ¬ p false 1 6 := fun t => c304 h _x2 h8 t h2 h5 h10
  have h12 : ¬ p false 2 3 := fun t => c286 h h6 h8 h9 h10 t h2
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  exact c795 h h13 _x29 h14 _x35 h4 _x41
theorem c11852 (_x10 : p false 1 5) (_x16 : ¬ p false 3 4) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) (_x18 : p false 3 6) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x7 : ¬ p false 1 2) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c330 h _x6 _x2 _x14 _x10 t _x18
  have h1 : ¬ p false 1 6 := fun t => c326 h _x6 _x2 _x12 _x17 _x10 t
  exact c1277 h _x1 _x7 h0 h1 _x13 _x16 _x19 _x20
theorem c11853 (_x16 : ¬ p false 3 4) (_x12 : p false 2 3) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) (_x18 : p false 3 6) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x7 : ¬ p false 1 2) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) : False := by
  have h0 : ¬ p false 1 5 := fun t => c11852 h t _x16 _x12 _x1 _x20 _x14 _x18 _x2 _x19 _x7 _x17 _x13 _x6
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1282 h _x1 _x7 t h0 _x13 _x16 _x19 _x20)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c1272 h _x1 _x7 h0 t _x13 _x16 _x19 _x20)
  exact c334 h _x6 _x2 _x14 _x17 h1 h2
theorem c11854 (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x2 : p false 0 2) (_x41 : p true 4 6) (_x19 : ¬ p false 4 5) (_x7 : ¬ p false 1 2) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : ¬ p true 2 5 := fun t => c11851 h t _x39 _x25 _x2 _x41 _x19 _x7 _x24 _x27 _x29
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h5 : ¬ p false 4 6 := fun t => c648 h h1 _x2 h4 h0 h2 t
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 0 2 := fun t => c11841 h h2 h1 t _x41 h6 _x24 _x27 _x29
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h9 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h14 : ¬ p true 3 5 := fun t => c29 h _x24 h13 h6 h10 h8 t
  have h15 : ¬ p true 2 3 := fun t => c11800 h h13 t h1 _x39 _x41 h6 _x24 _x27 _x29
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c987 h h7 _x25 h12 _x27 h15 t h14 _x39)
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h18 : ¬ p true 2 6 := fun t => c153 h _x24 h13 h6 t _x41 h16
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h20 : ¬ p false 3 4 := fun t => c718 h h11 h1 t h0 h4 h19
  exact c11853 h h20 h17 h11 _x1 h5 h4 h2 _x2 _x19 _x7 h0 h9
theorem c11855 (_x22 : p true 0 1) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x2 : p false 0 2) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : ¬ p false 1 6 := fun t => c304 h _x2 _x1 t h1 h0 _x14
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p false 4 6 := fun t => c648 h h4 _x2 _x14 h0 h1 t
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 0 2 := fun t => c11841 h h1 h4 t _x41 h6 _x24 _x27 _x29
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h9 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : ¬ p true 3 5 := fun t => c29 h _x24 _x22 h6 h10 h8 t
  have h14 : ¬ p true 2 3 := fun t => c11800 h _x22 t h4 _x39 _x41 h6 _x24 _x27 _x29
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c987 h h7 _x25 h12 _x27 h14 t h13 _x39)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h17 : ¬ p true 2 6 := fun t => c153 h _x24 _x22 h6 t _x41 h15
  have h18 : ¬ p true 5 6 := fun t => c549 h _x24 _x22 h3 t h8 h15
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h21 : ¬ p false 1 3 := fun t => c278 h h11 _x1 t h0 _x14 h19
  have h22 : ¬ p false 3 4 := fun t => c718 h h11 h4 t h0 _x14 h19
  exact c4053 h h16 h2 h5 h22 h21 h9 _x7 h1 h20 h4 _x2 _x1
theorem c11856 (_x33 : p true 2 3) (_x22 : ¬ p true 0 1) (_x1 : p false 0 1) (_x35 : ¬ p true 2 5) (_x23 : ¬ p true 0 2) (_x18 : p false 3 6) (_x25 : ¬ p true 0 4) (_x2 : p false 0 2) (_x41 : p true 4 6) (_x19 : ¬ p false 4 5) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : ¬ p false 1 6 := fun t => c304 h _x2 _x1 t _x18 h0 h1
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p false 4 6 := fun t => c648 h h4 _x2 h1 h0 _x18 t
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h8 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h10 : ¬ p true 5 6 := fun t => c791 h h3 _x29 _x33 h9 h7 t
  have h11 : ¬ p true 3 5 := fun t => c747 h h3 h6 _x33 t h7 _x41
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c1100 h _x22 _x23 _x25 _x27 t _x35 h11 h10)
  have h14 : ¬ p false 1 3 := fun t => c284 h _x2 _x1 t _x18 h12 h1
  have h15 : ¬ p false 3 4 := fun t => c654 h h4 _x2 h1 h12 _x18 t
  have h16 : ¬ p true 2 6 := fun t => c799 h h13 _x29 _x33 t _x41 h7
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c1262 h _x7 h14 t h2 h8 h15 _x19 h5)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  exact c292 h _x2 _x1 h17 h0 _x18 h18
theorem c11857 (_x15 : p false 2 6) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x19 : ¬ p false 4 5) (_x7 : ¬ p false 1 2) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c278 h _x6 _x1 t _x17 _x14 _x15
  have h1 : ¬ p false 3 4 := fun t => c718 h _x6 _x4 t _x17 _x14 _x15
  exact c1262 h _x7 h0 _x10 _x11 _x13 h1 _x19 _x20
theorem c11858 (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x2 : p false 0 2) (_x41 : p true 4 6) (_x19 : ¬ p false 4 5) (_x7 : ¬ p false 1 2) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h9 : ¬ p true 0 2 := fun t => c11841 h h8 h0 t _x41 h1 _x24 _x27 _x29
  have h10 : ¬ p true 2 5 := fun t => c11851 h t _x39 _x25 _x2 _x41 _x19 _x7 _x24 _x27 _x29
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : ¬ p false 4 6 := fun t => c648 h h0 _x2 h11 h3 h8 t
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c11854 h t _x39 _x25 _x2 _x41 _x19 _x7 _x24 _x27 _x29)
  have h14 : ¬ p false 1 6 := fun t => c304 h _x2 h13 t h8 h3 h11
  have h15 : ¬ p true 0 1 := fun t => c11855 h t h13 h11 _x39 _x25 _x2 _x41 _x7 _x24 _x27 _x29
  have h16 : ¬ p true 2 3 := fun t => c11856 h t h15 h13 h10 h9 h8 _x25 _x2 _x41 _x19 _x7 _x27 _x29
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h18 : ¬ p false 1 5 := fun t => c286 h h6 h13 t h11 h17 h8
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  have h20 : ¬ p false 2 6 := fun t => c11857 h t h18 h14 h13 h12 h11 h0 _x19 _x7 h3 h4 h6
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c15 h h20 t)
  have h22 : ¬ p true 3 5 := fun t => c785 h _x29 h1 h21 _x41 h2 t
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c3072 h h7 _x25 h9 t h16 _x39 h19 h22 h21 h2 h5)
  have h24 : ¬ p true 5 6 := fun t => c789 h _x29 h1 h21 t h2 h23
  have h25 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h24)
  have h26 : ¬ p false 1 3 := fun t => c284 h _x2 h13 t h8 h25 h11
  have h27 : ¬ p false 3 4 := fun t => c714 h h6 h0 t h17 h11 h25
  exact c4053 h h17 h14 h12 h27 h26 h4 _x7 h8 h25 h0 _x2 h13
theorem c11859 (_x18 : p false 3 6) (_x25 : ¬ p true 0 4) (_x2 : p false 0 2) (_x41 : p true 4 6) (_x19 : ¬ p false 4 5) (_x7 : ¬ p false 1 2) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c11858 h t _x25 _x2 _x41 _x19 _x7 _x24 _x27 _x29)
  have h3 : ¬ p true 0 1 := fun t => c149 h _x24 t h0 h1 _x41 h2
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h6 : ¬ p true 5 6 := fun t => c761 h _x29 h0 h1 h5 t h2
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p true 2 5 := fun t => c773 h _x29 h0 t h5 _x41 h2
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h12 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h13 : ¬ p true 0 2 := fun t => c11841 h _x18 h10 t _x41 h0 _x24 _x27 _x29
  have h14 : ¬ p false 4 6 := fun t => c648 h h10 _x2 h9 h11 _x18 t
  have h15 : ¬ p false 1 3 := fun t => c284 h _x2 h4 t _x18 h7 h9
  have h16 : ¬ p false 3 4 := fun t => c654 h h10 _x2 h9 h7 _x18 t
  have h17 : ¬ p false 1 6 := fun t => c304 h _x2 h4 t _x18 h11 h9
  have h18 : ¬ p true 2 3 := fun t => c11856 h t h3 h4 h8 h13 _x18 _x25 _x2 _x41 _x19 _x7 _x27 _x29
  have h19 : ¬ p false 2 3 := fun t => c4053 h t h17 h14 h16 h15 h12 _x7 _x18 h7 h10 _x2 h4
  exact c12 h h19 h18
theorem c11861 (_x23 : p true 0 2) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x39 : p true 3 6) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c217 h _x24 _x23 _x34 _x41 t _x29
  have h1 : ¬ p true 1 4 := fun t => c197 h _x24 _x23 _x28 t _x41 _x39
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  exact c456 h _x4 _x2 _x14 _x21 h2 h3
theorem c11862 (_x12 : ¬ p false 2 3) (_x25 : ¬ p true 0 4) (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c11840 h t _x7 _x3 _x27 _x29)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c11843 h t _x7 _x3 _x27 _x29)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 4 5 := fun t => c11814 h t _x7 _x3 _x27 _x29
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c11858 h t _x25 h4 h3 h6 _x7 h1 _x27 _x29)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h9 : ¬ p true 2 5 := fun t => c773 h _x29 h2 t h8 h3 h7
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : ¬ p true 5 6 := fun t => c761 h _x29 h2 h0 h8 t h7
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p true 0 2 := fun t => c11861 h t h12 h10 h7 h5 h4 h3 h2 h1 h0 _x29
  have h14 : ¬ p false 3 6 := fun t => c11859 h t _x25 h4 h3 h6 _x7 h1 _x27 _x29
  have h15 : ¬ p true 0 1 := fun t => c149 h h1 t h2 h0 h3 h7
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h18 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h21 : ¬ p true 1 5 := fun t => c751 h t h2 h20 h7 h3 h8
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h21)
  have h23 : p true 3 5 := Classical.byContradiction (fun t => c1100 h h15 h13 _x25 _x27 h21 h9 t h11)
  have h24 : ¬ p true 1 6 := fun t => c759 h t h2 h0 h8 h23 h7
  have h25 : ¬ p true 2 6 := fun t => c785 h _x29 h2 t h3 h8 h23
  have h26 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h24)
  have h27 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h25)
  have h28 : ¬ p false 1 3 := fun t => c334 h h19 h4 h10 h17 t h26
  have h29 : ¬ p false 1 4 := fun t => c456 h h5 h4 h10 h12 h26 t
  exact c8534 h h29 h6 h28 h14 h18 h10 _x12 h27 h16 _x3 h22
theorem c11863 (_x25 : ¬ p true 0 4) (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c11843 h t _x7 _x3 _x27 _x29)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c11840 h t _x7 _x3 _x27 _x29)
  have h2 : ¬ p false 4 5 := fun t => c11814 h t _x7 _x3 _x27 _x29
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h7 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c11858 h t _x25 h0 h1 h2 _x7 h4 _x27 _x29)
  have h12 : ¬ p true 2 5 := fun t => c773 h _x29 h3 t h5 h1 h11
  have h13 : ¬ p true 5 6 := fun t => c761 h _x29 h3 h8 h5 t h11
  have h14 : ¬ p true 0 1 := fun t => c149 h h4 t h3 h8 h1 h11
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h18 : ¬ p true 0 2 := fun t => c11861 h t h16 h15 h11 h10 h0 h1 h3 h4 h8 _x29
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c11862 h t _x25 _x7 _x3 _x27 _x29)
  have h20 : ¬ p false 4 6 := fun t => c628 h h10 h0 h19 h6 h16 t
  have h21 : ¬ p false 1 6 := fun t => c308 h h0 h17 t h16 h6 h19
  have h22 : ¬ p false 3 4 := fun t => c714 h h9 h10 t h19 h15 h16
  have h23 : ¬ p false 1 3 := fun t => c274 h h9 h17 t h19 h15 h16
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h25 : p false 1 5 := Classical.byContradiction (fun t => c1262 h _x7 h23 t h21 h7 h22 h2 h20)
  have h26 : ¬ p true 3 5 := fun t => c759 h h24 h3 h8 h5 t h11
  have h27 : ¬ p false 2 6 := fun t => c290 h h9 h17 h25 h6 h19 t
  have h28 : p true 1 5 := Classical.byContradiction (fun t => c1100 h h14 h18 _x25 _x27 t h12 h26 h13)
  have h29 : p true 2 6 := Classical.byContradiction (fun t => c15 h h27 t)
  exact c819 h h28 _x29 h11 h29 h8 h5
theorem c11864 (_x39 : ¬ p true 3 6) (_x4 : p false 0 4) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x41 : p true 4 6) (_x19 : ¬ p false 4 5) (_x7 : ¬ p false 1 2) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 2 6 := fun t => c229 h _x25 _x24 _x29 h1 t _x41
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h5 : ¬ p true 2 5 := fun t => c109 h _x25 _x24 _x29 h1 t h4
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p false 3 4 := fun t => c718 h h7 _x4 t h0 h6 h3
  have h9 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h13 : ¬ p true 2 3 := fun t => c11804 h t _x25 _x39 _x41 h1 _x24 _x27 _x29
  have h14 : ¬ p false 4 6 := fun t => c648 h _x4 _x2 h6 h0 h12 t
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c11853 h h8 h15 h7 t h14 h6 h12 _x2 _x19 _x7 h0 h9)
  have h17 : ¬ p false 1 5 := fun t => c290 h h7 h16 t h0 h15 h3
  have h18 : ¬ p false 1 6 := fun t => c298 h h11 h16 t h3 h15 h0
  exact c11857 h h3 h17 h18 h16 h14 h6 _x4 _x19 _x7 h0 h9 h7
theorem c11865 (_x4 : p false 0 4) (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c11840 h t _x7 _x3 _x27 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c11863 h t _x7 _x3 _x27 _x29)
  have h4 : ¬ p true 2 6 := fun t => c229 h h3 h2 _x29 h1 t h0
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h7 : ¬ p true 2 5 := fun t => c109 h h3 h2 _x29 h1 t h6
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c11843 h t _x7 _x3 _x27 _x29)
  have h10 : ¬ p false 4 5 := fun t => c11814 h t _x7 _x3 _x27 _x29
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h12 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h14 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c11864 h t _x4 h3 h9 h0 h10 _x7 h2 _x27 _x29)
  have h17 : ¬ p true 5 6 := fun t => c761 h _x29 h1 h13 h6 t h16
  have h18 : ¬ p true 0 1 := fun t => c149 h h2 t h1 h13 h0 h16
  have h19 : ¬ p true 1 6 := fun t => c247 h h3 h2 h16 t h1 h13
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h18)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h23 : ¬ p false 1 3 := fun t => c280 h h9 h21 t h11 h20 h5
  have h24 : ¬ p false 3 6 := fun t => c304 h h9 h21 h22 t h11 h8
  have h25 : ¬ p false 1 4 := fun t => c456 h _x4 h9 h8 h20 h22 t
  have h26 : ¬ p false 2 3 := fun t => c298 h h15 h21 h22 h5 t h11
  have h27 : ¬ p false 1 5 := fun t => c8534 h h25 h10 h23 h24 h12 h8 h26 h5 h21 _x3 t
  have h28 : p true 2 3 := Classical.byContradiction (fun t => c12 h h26 t)
  have h29 : p true 1 5 := Classical.byContradiction (fun t => c10 h h27 t)
  exact c751 h h29 h1 h28 h16 h0 h6
theorem c11866 (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x7 : ¬ p false 1 2) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c330 h _x6 _x2 _x14 _x10 t _x18
  have h1 : ¬ p false 1 6 := fun t => c326 h _x6 _x2 _x12 _x17 _x10 t
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c11821 h _x10 _x15 _x12 _x1 t _x4 _x2 _x19 _x7 _x17 _x13 _x6 _x5)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c1279 h _x1 _x7 h0 h1 _x4 _x13 _x19 t)
  exact c646 h _x6 _x2 _x14 _x17 h2 h3
theorem c11867 (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x4 : ¬ p false 0 4) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x41 : p true 4 6) (_x19 : ¬ p false 4 5) (_x7 : ¬ p false 1 2) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 2 3 := fun t => c11804 h t _x25 _x39 _x41 h0 _x24 _x27 _x29
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : ¬ p true 2 6 := fun t => c229 h _x25 _x24 _x29 h0 t _x41
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h7 : ¬ p true 2 5 := fun t => c109 h _x25 _x24 _x29 h0 t h6
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h10 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 1 5 := fun t => c11866 h t _x1 h2 h3 _x4 h5 h8 _x2 _x19 _x7 h9 h10 h11 h13
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c11822 h h14 h2 _x1 t _x4 h8 _x19 _x7 h10 h11 h13)
  have h17 : ¬ p true 5 6 := fun t => c557 h _x25 _x24 _x29 h15 t _x41
  have h18 : ¬ p false 4 6 := fun t => c646 h h11 _x2 h8 h9 h16 t
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h20 : p false 1 3 := Classical.byContradiction (fun t => c1284 h _x1 _x7 t h14 _x4 h10 _x19 h18)
  exact c6874 h h2 _x2 _x4 _x7 h20 h10 h13 h14 h16 h5 _x19 h19
theorem c11868 (_x39 : ¬ p true 3 6) (_x4 : ¬ p false 0 4) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x41 : p true 4 6) (_x19 : ¬ p false 4 5) (_x7 : ¬ p false 1 2) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 2 6 := fun t => c229 h _x25 _x24 _x29 h0 t _x41
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h4 : ¬ p true 2 5 := fun t => c109 h _x25 _x24 _x29 h0 t h3
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h7 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c11867 h t _x39 _x4 _x25 _x2 _x41 _x19 _x7 _x24 _x27 _x29)
  have h11 : ¬ p false 1 3 := fun t => c278 h h8 h10 t h6 h5 h2
  have h12 : ¬ p false 1 6 := fun t => c304 h _x2 h10 t h9 h6 h5
  have h13 : ¬ p false 1 5 := fun t => c292 h _x2 h10 t h6 h9 h2
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c1264 h _x7 h11 h13 h12 _x4 h7 _x19 t)
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c1266 h _x7 h11 h13 h12 _x4 h7 t _x19)
  exact c646 h h8 _x2 h5 h6 h15 h14
theorem c11869 (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p false 4 5 := fun t => c11814 h t _x7 _x3 _x27 _x29
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c11840 h t _x7 _x3 _x27 _x29)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c11843 h t _x7 _x3 _x27 _x29)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c11863 h t _x7 _x3 _x27 _x29)
  have h12 : ¬ p true 2 5 := fun t => c109 h h11 h0 _x29 h7 t h1
  have h13 : ¬ p true 2 6 := fun t => c229 h h11 h0 _x29 h7 t h9
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h16 : ¬ p false 0 4 := fun t => c11865 h t _x7 _x3 _x27 _x29
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c11868 h t h16 h11 h10 h9 h8 _x7 h0 _x27 _x29)
  have h18 : ¬ p true 5 6 := fun t => c761 h _x29 h7 h4 h1 t h17
  have h19 : ¬ p true 0 1 := fun t => c149 h h0 t h7 h4 h9 h17
  have h20 : ¬ p true 1 6 := fun t => c247 h h11 h0 h17 t h7 h4
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h22 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h19)
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h24 : ¬ p false 1 3 := fun t => c280 h h10 h22 t h2 h21 h15
  have h25 : ¬ p false 3 6 := fun t => c304 h h10 h22 h23 t h2 h14
  have h26 : ¬ p false 2 3 := fun t => c298 h h6 h22 h23 h15 t h2
  have h27 : p false 4 6 := Classical.byContradiction (fun t => c1628 h _x3 h24 h26 h25 h16 h3 h8 t)
  have h28 : p false 1 4 := Classical.byContradiction (fun t => c1631 h _x3 h24 h26 h25 h16 t h3 h8)
  exact c402 h h6 h22 h28 h27 h15 h14
theorem c11870 (_x18 : p false 3 6) (_x4 : p false 0 4) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : ¬ p true 1 5 := fun t => c97 h h3 h5 h4 h2 t _x29
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h9 : ¬ p false 2 6 := fun t => c488 h h1 _x4 _x20 t h8 h7
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h11 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : ¬ p false 2 3 := fun t => c370 h h12 h1 h7 h8 t _x18
  have h14 : ¬ p false 1 3 := fun t => c608 h h1 _x4 _x20 _x18 t h7
  have h15 : ¬ p false 0 1 := fun t => c528 h _x4 t h7 h10 _x18 _x20
  have h16 : ¬ p false 1 4 := fun t => c590 h h12 _x4 t h7 h10 _x18
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c1180 h h15 h14 h16 t _x2 h13 h11 h9)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h19 : ¬ p false 2 5 := fun t => c486 h h1 _x4 _x20 h17 h8 t
  have h20 : ¬ p true 2 5 := fun t => c105 h h3 h5 t h2 h18 _x29
  exact c14 h h19 h20
theorem c11871 (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x2 : ¬ p false 0 2) (_x41 : ¬ p true 4 6) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 3 6 := fun t => c11870 h t h5 _x2 h4 _x3 _x27 _x29
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : ¬ p true 5 6 := fun t => c641 h h1 h3 h0 h2 t h7
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p true 1 5 := fun t => c97 h h1 h3 h0 h2 t _x29
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h15 : ¬ p false 2 6 := fun t => c488 h h11 h5 h4 t h14 h13
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h17 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h20 : ¬ p true 1 4 := fun t => c105 h h1 h3 h19 h2 t _x29
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h22 : ¬ p false 2 3 := fun t => c748 h h21 h14 t h16 h9 h4
  have h23 : ¬ p false 1 3 := fun t => c586 h h18 h5 h21 t h16 h9
  have h24 : ¬ p false 0 1 := fun t => c11719 h _x3 h6 _x2 h23 h15 t _x14 h7 h4 h16 h17 h18 h11
  have h25 : p false 3 4 := Classical.byContradiction (fun t => c1420 h _x2 h17 _x14 h15 _x3 h23 t h6)
  have h26 : ¬ p true 3 5 := fun t => c11419 h h25 h23 h9 h22 t _x14 h21 _x2 h16 h17 h18 h11
  have h27 : p true 0 1 := Classical.byContradiction (fun t => c1 h h24 t)
  have h28 : p true 3 4 := Classical.byContradiction (fun t => c1799 h _x25 h20 t _x41 h10 h12 h26 h8)
  exact c41 h h3 h27 _x29 h28 h2 h19
theorem c11872 (_x25 : ¬ p true 0 4) (_x2 : ¬ p false 0 2) (_x41 : ¬ p true 4 6) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : ¬ p true 1 5 := fun t => c97 h h1 h3 h2 h0 t _x29
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : ¬ p false 2 6 := fun t => c488 h h10 h11 h6 t h7 h5
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p false 3 6 := fun t => c11870 h t h11 _x2 h6 _x3 _x27 _x29
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c641 h h1 h3 h2 h0 t h15
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c11871 h t _x25 _x2 _x41 _x3 _x27 _x29)
  have h19 : ¬ p false 1 4 := fun t => c494 h h8 h10 h18 h7 t h6
  have h20 : ¬ p false 0 1 := fun t => c388 h h11 t h7 h18 h17 h6
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h22 : p true 0 1 := Classical.byContradiction (fun t => c1 h h20 t)
  exact c169 h h1 h22 h21 h2 h13 h15
theorem c11874 (_x35 : p true 2 5) (_x33 : p true 2 3) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c11820 h _x23 _x39 _x41 t _x24 _x27 _x29
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : ¬ p true 1 5 := fun t => c97 h _x24 _x23 h2 h1 t _x29
  have h4 : ¬ p true 0 1 := fun t => c37 h _x25 t _x29 _x33 _x35 h1
  have h5 : ¬ p true 1 4 := fun t => c105 h _x24 _x23 _x35 h1 t _x29
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c11273 h _x24 _x41 _x35 h4 _x23 h0 _x39 h1 t _x27 _x29)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c1398 h h4 h0 h5 h3 _x27 _x39 _x41 t)
  exact c681 h _x25 _x24 _x33 h6 h7 h1
theorem c11875 (_x39 : ¬ p true 3 6) (_x2 : ¬ p false 0 2) (_x41 : ¬ p true 4 6) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c11872 h t _x2 _x41 _x3 _x27 _x29)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : ¬ p true 1 5 := fun t => c97 h h2 h4 h3 h1 t _x29
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h13 : ¬ p false 2 3 := fun t => c370 h h9 h11 h6 h7 t h12
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p true 2 5 := fun t => c11874 h t h14 _x39 h0 h4 _x41 h2 _x27 _x29
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c11788 h t h5 h15 h0 _x39 _x41 h2 _x27 _x29)
  have h18 : ¬ p false 0 1 := fun t => c266 h h9 t h7 h16 h8 h12
  have h19 : ¬ p true 0 1 := fun t => c45 h h4 t _x29 h17 h1 h3
  exact c1 h h18 h19
theorem c11876 (_x35 : p true 2 5) (_x2 : ¬ p false 0 2) (_x41 : ¬ p true 4 6) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c11875 h t _x2 _x41 _x3 _x27 _x29)
  have h5 : ¬ p true 5 6 := fun t => c641 h h1 h3 h0 h2 t h4
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c11872 h t _x2 _x41 _x3 _x27 _x29)
  have h7 : ¬ p true 1 5 := fun t => c97 h h1 h3 h0 h2 t _x29
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h12 : ¬ p true 1 2 := fun t => c109 h h6 h1 _x29 t _x35 h2
  have h13 : ¬ p true 2 6 := fun t => c701 h h6 h1 h4 t _x35 h2
  have h14 : ¬ p true 1 4 := fun t => c105 h h1 h3 _x35 h2 t _x29
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1399 h t h12 h14 h7 _x27 h13 _x41 h5)
  have h17 : ¬ p false 3 4 := fun t => c782 h h8 h10 h15 h9 t h11
  have h18 : ¬ p true 3 4 := fun t => c41 h h3 h16 _x29 t h2 _x35
  exact c16 h h17 h18
theorem c11877 (_x2 : ¬ p false 0 2) (_x41 : ¬ p true 4 6) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h11 : ¬ p true 1 5 := fun t => c97 h h2 h10 h6 h3 t _x29
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c11872 h t _x2 _x41 _x3 _x27 _x29)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c11875 h t _x2 _x41 _x3 _x27 _x29)
  have h15 : ¬ p true 2 5 := fun t => c11876 h t _x2 _x41 _x3 _x27 _x29
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 1 4 := fun t => c494 h h7 h9 h16 h1 t h0
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h19 : ¬ p true 1 6 := fun t => c213 h h2 h10 h6 h18 t h14
  have h20 : ¬ p true 2 6 := fun t => c223 h h13 h10 t h14 _x29 h18
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h20)
  have h23 : p true 3 5 := Classical.byContradiction (fun t => c1910 h h8 h11 h15 t _x27 h19 h20 _x41)
  have h24 : ¬ p false 2 3 := fun t => c380 h h7 h9 h4 t h1 h21
  have h25 : ¬ p false 1 3 := fun t => c378 h h7 h9 h4 t h1 h22
  have h26 : ¬ p true 0 1 := fun t => c45 h h10 t _x29 h23 h3 h6
  have h27 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h26)
  have h28 : ¬ p false 4 5 := fun t => c386 h h7 h27 h1 h16 t h0
  have h29 : ¬ p false 3 6 := fun t => c266 h h7 h27 h1 h16 h4 t
  exact c8534 h h17 h28 h25 h29 h5 h16 h24 h22 h27 _x3 h12
theorem c11878 (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x24 : p true 0 3) (_x40 : p true 4 5) (_x17 : p false 3 5) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : ¬ p false 2 5 := fun t => c648 h h0 _x2 t _x17 h1 _x20
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h5 : ¬ p true 3 4 := fun t => c61 h _x24 _x22 _x31 h3 _x34 t
  have h6 : ¬ p true 2 3 := fun t => c67 h _x24 _x22 _x31 _x40 _x34 t
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c987 h _x23 _x25 _x26 _x27 h6 h5 t _x39)
  have h9 : ¬ p false 2 6 := fun t => c662 h h4 _x2 t _x20 h7 _x17
  have h10 : ¬ p true 2 6 := fun t => c301 h _x24 _x22 _x32 t h3 h8
  exact c15 h h9 h10
theorem c11879 (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x41 : ¬ p true 4 6) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c11877 h t _x41 _x3 _x27 _x29)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h7 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h13 : ¬ p false 1 5 := fun t => c314 h h9 h1 h3 t h6 h12
  have h14 : ¬ p false 2 5 := fun t => c648 h h0 h1 t h6 h12 h2
  have h15 : ¬ p false 1 6 := fun t => c318 h h11 h1 h3 t h12 h6
  have h16 : ¬ p false 1 3 := fun t => c192 h h0 h1 h3 t h12 h2
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h19 : ¬ p true 0 2 := fun t => c97 h h4 t h8 h5 h17 _x29
  have h20 : ¬ p true 0 1 := fun t => c11878 h t h19 h18 h17 _x39 _x25 h1 h2 h4 h5 h6 h8 _x27 h10
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h20)
  have h22 : ¬ p false 1 4 := fun t => c522 h h11 h21 t h2 h12 h6
  have h23 : ¬ p false 2 6 := fun t => c270 h h11 h21 h3 t h12 h6
  have h24 : ¬ p false 2 3 := fun t => c144 h h0 h21 h3 t h12 h2
  exact c1162 h h16 h22 h13 h15 h24 h7 h14 h23
theorem c11880 (_x18 : p false 3 6) (_x35 : p true 2 5) (_x39 : p true 3 6) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x7 : p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 1 5 := fun t => c314 h h3 _x2 _x7 t h1 _x18
  have h7 : ¬ p false 1 6 := fun t => c318 h h5 _x2 _x7 t _x18 h1
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h10 : ¬ p true 2 6 := fun t => c819 h h8 _x29 _x39 t h2 h0
  have h11 : ¬ p true 3 4 := fun t => c853 h h9 h8 _x35 h2 t _x39
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  exact c662 h h5 _x2 h12 _x20 h13 h1
theorem c11881 (_x10 : p false 1 5) (_x22 : p true 0 1) (_x35 : p true 2 5) (_x39 : p true 3 6) (_x25 : ¬ p true 0 4) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x7 : p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 5 6 := fun t => c436 h h0 _x2 _x7 _x10 t _x20
  have h7 : ¬ p false 3 4 := fun t => c78 h h0 _x2 _x7 _x10 h2 t
  have h8 : ¬ p false 2 6 := fun t => c488 h h5 h0 _x20 t _x7 _x10
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h12 : ¬ p true 1 2 := fun t => c761 h _x29 t h3 h1 h9 _x39
  have h13 : ¬ p true 1 4 := fun t => c825 h t _x29 _x39 h9 _x35 h3
  have h14 : ¬ p true 0 2 := fun t => c285 h t _x22 _x29 _x39 h9 _x35
  have h15 : ¬ p true 1 6 := fun t => c803 h t _x29 h10 h3 _x35 h9
  have h16 : ¬ p true 1 5 := fun t => c805 h t _x29 h10 h3 h11 h9
  exact c893 h h14 _x25 h4 _x27 h12 h13 h16 h15
theorem c11882 (_x22 : p true 0 1) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x41 : ¬ p true 4 6) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c11879 h t _x25 _x41 _x3 _x27 _x29)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c11877 h t _x41 _x3 _x27 _x29)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 1 5 := fun t => c11881 h t _x22 _x35 h0 _x25 h1 h2 h3 _x27 _x29
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p true 2 6 := fun t => c819 h h11 _x29 h0 t h7 h5
  have h13 : ¬ p true 3 4 := fun t => c61 h h4 _x22 h11 _x35 h7 t
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  exact c662 h h9 h1 h14 h2 h15 h6
theorem c11883 (_x10 : p false 1 5) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x41 : ¬ p true 4 6) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c11879 h t _x25 _x41 _x3 _x27 _x29)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c11877 h t _x41 _x3 _x27 _x29)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c436 h h1 h2 h4 _x10 t h3
  have h12 : ¬ p false 3 4 := fun t => c78 h h1 h2 h4 _x10 h7 t
  have h13 : ¬ p false 2 6 := fun t => c488 h h10 h1 h3 t h4 _x10
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h17 : ¬ p true 1 2 := fun t => c761 h _x29 t h8 h6 h14 h0
  have h18 : ¬ p true 1 4 := fun t => c825 h t _x29 h0 h14 _x35 h8
  have h19 : ¬ p true 0 2 := fun t => c641 h h5 t h8 h6 h14 h0
  have h20 : ¬ p true 1 6 := fun t => c803 h t _x29 h15 h8 _x35 h14
  have h21 : ¬ p true 1 5 := fun t => c805 h t _x29 h15 h8 h16 h14
  exact c893 h h19 _x25 h9 _x27 h17 h18 h21 h20
theorem c11884 (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x41 : ¬ p true 4 6) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c11879 h t _x25 _x41 _x3 _x27 _x29)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c11877 h t _x41 _x3 _x27 _x29)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h13 : ¬ p false 3 6 := fun t => c11880 h t h12 h0 h2 h3 h4 _x27 _x29
  have h14 : ¬ p true 0 1 := fun t => c11882 h t h12 _x25 _x41 _x3 _x27 _x29
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h16 : ¬ p false 1 5 := fun t => c11883 h t h12 _x25 _x41 _x3 _x27 _x29
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h18 : ¬ p true 2 6 := fun t => c819 h h17 _x29 h0 t h8 h6
  have h19 : ¬ p true 0 2 := fun t => c97 h h5 t h8 h6 h17 _x29
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h21 : ¬ p false 1 3 := fun t => c378 h h9 h11 h7 t h4 h20
  have h22 : ¬ p false 3 4 := fun t => c662 h h11 h2 h20 h3 t h7
  have h23 : ¬ p false 2 3 := fun t => c726 h h11 h1 h3 h20 t h7
  have h24 : ¬ p false 4 5 := fun t => c390 h h11 h15 h4 h20 h3 t
  have h25 : p true 3 4 := Classical.byContradiction (fun t => c16 h h22 t)
  have h26 : p false 5 6 := Classical.byContradiction (fun t => c1667 h _x3 h23 h22 h13 h16 _x14 h24 t)
  have h27 : ¬ p false 1 4 := fun t => c8164 h h26 _x14 h21 h23 t h9 h22 h20 _x3 h2 h4 h1
  have h28 : ¬ p true 1 6 := fun t => c853 h t h17 h12 h8 h25 h0
  have h29 : p true 1 4 := Classical.byContradiction (fun t => c9 h h27 t)
  have h30 : p true 5 6 := Classical.byContradiction (fun t => c1149 h h14 h19 _x25 h10 h28 h18 _x41 t)
  exact c825 h h29 _x29 h0 h30 h12 h8
theorem c11885 (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x11 : ¬ p false 1 6) (_x16 : ¬ p false 3 4) (_x9 : ¬ p false 1 4) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 4 5 := fun t => c434 h _x6 _x2 _x7 _x10 t _x20
  have h1 : ¬ p false 5 6 := fun t => c436 h _x4 _x2 _x7 _x10 t _x20
  have h2 : ¬ p false 2 6 := fun t => c488 h _x5 _x4 _x20 t _x7 _x10
  exact c1812 h _x9 _x13 _x16 h0 _x11 h2 _x18 h1
theorem c11886 (_x25 : ¬ p true 0 4) (_x41 : ¬ p true 4 6) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c11877 h t _x41 _x3 _x27 _x29)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c11879 h t _x25 _x41 _x3 _x27 _x29)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c11884 h t _x25 _x41 _x3 _x27 _x29)
  have h13 : ¬ p false 1 4 := fun t => c494 h h7 h9 h12 h2 t h1
  have h14 : ¬ p false 3 4 := fun t => c646 h h7 h0 h12 h4 t h1
  have h15 : ¬ p false 1 6 := fun t => c486 h h9 h10 h1 t h2 h12
  have h16 : ¬ p false 3 6 := fun t => c648 h h10 h0 h12 h4 t h1
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h18 : ¬ p false 1 5 := fun t => c11885 h t h16 h15 h14 h13 h10 h0 h1 h2 h5 h7 h9
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  have h20 : ¬ p true 2 6 := fun t => c819 h h19 _x29 h11 t h6 h3
  have h21 : ¬ p true 2 3 := fun t => c859 h h17 h19 h3 h6 t h11
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h20)
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h21)
  exact c726 h h9 h10 h1 h22 h23 h4
theorem c11887 (_x35 : p true 2 5) (_x41 : ¬ p true 4 6) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c11886 h t _x41 _x3 _x27 _x29)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c11877 h t _x41 _x3 _x27 _x29)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h7 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p true 1 2 := fun t => c109 h h0 h4 _x29 t _x35 h5
  have h13 : ¬ p true 1 5 := fun t => c113 h h0 h4 _x29 t _x35 h8
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h15 : ¬ p false 4 5 := fun t => c434 h h9 h1 h3 h14 t h2
  have h16 : ¬ p false 3 6 := fun t => c314 h h9 h1 h3 h14 h6 t
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h18 : ¬ p true 5 6 := fun t => c705 h h0 h4 h17 t _x35 h8
  have h19 : ¬ p true 2 6 := fun t => c701 h h0 h4 h17 t _x35 h5
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h21 : ¬ p false 1 3 := fun t => c310 h h9 h1 h3 t h6 h20
  have h22 : ¬ p false 1 4 := fun t => c432 h h11 h1 h3 t h2 h20
  have h23 : ¬ p false 0 4 := fun t => c436 h t h1 h3 h14 h20 h2
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h22 t)
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c1631 h _x3 h21 t h16 h23 h22 h7 h15)
  have h26 : ¬ p true 0 2 := fun t => c105 h h4 t _x35 h5 h24 _x29
  have h27 : ¬ p false 1 6 := fun t => c380 h h9 h11 h6 h25 h3 t
  have h28 : p true 1 6 := Classical.byContradiction (fun t => c11 h h27 t)
  have h29 : ¬ p true 2 3 := fun t => c843 h h28 h24 h5 _x35 t h17
  have h30 : ¬ p true 3 5 := fun t => c831 h h28 h24 h8 _x35 t h17
  exact c1555 h h26 h12 h29 h19 h10 h13 h30 h18
theorem c11888 (_x18 : p false 3 6) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x7 : p false 1 2) (_x24 : p true 0 3) (_x40 : p true 4 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c646 h _x6 _x2 _x14 _x17 t _x20
  have h1 : ¬ p false 1 5 := fun t => c314 h _x6 _x2 _x7 t _x17 _x18
  have h2 : ¬ p false 0 4 := fun t => c648 h t _x2 _x14 _x17 _x18 _x20
  have h3 : ¬ p false 1 3 := fun t => c374 h _x6 _x5 _x14 _x7 t _x18
  have h4 : ¬ p false 0 1 := fun t => c266 h _x6 t _x7 _x14 _x17 _x18
  have h5 : ¬ p false 1 6 := fun t => c318 h _x5 _x2 _x7 t _x18 _x17
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h1 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c1271 h h4 h3 h1 h5 h2 _x13 h0 t)
  have h9 : ¬ p true 2 3 := fun t => c67 h _x24 h7 h6 _x40 _x34 t
  have h10 : ¬ p false 2 3 := fun t => c626 h _x6 _x2 t _x17 h8 _x20
  exact c12 h h10 h9
theorem c11889 (_x4 : p false 0 4) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x16 : ¬ p false 3 4) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 4 := fun t => c494 h _x6 _x5 _x14 _x7 t _x20
  have h1 : ¬ p false 1 6 := fun t => c486 h _x5 _x4 _x20 t _x7 _x14
  exact c11885 h _x10 _x18 h1 _x16 h0 _x4 _x2 _x20 _x7 _x13 _x6 _x5
theorem c11890 (_x15 : p false 2 6) (_x10 : p false 1 5) (_x41 : ¬ p true 4 6) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c11877 h t _x41 _x3 _x27 _x29)
  have h7 : ¬ p true 2 5 := fun t => c11887 h t _x41 _x3 _x27 _x29
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h10 : ¬ p false 3 4 := fun t => c646 h h2 h6 h8 h9 t h5
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h14 : ¬ p false 3 6 := fun t => c11888 h t h8 h6 h5 h4 h13 h12 h9 h3 h11 h2 h1
  have h15 : ¬ p false 0 4 := fun t => c11889 h t _x10 h14 h10 h8 h6 h5 h4 h3 h2 h1
  have h16 : ¬ p false 4 5 := fun t => c434 h h2 h6 h4 _x10 t h5
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h18 : ¬ p false 1 4 := fun t => c494 h h2 h1 h8 h4 t h5
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c11886 h t _x41 _x3 _x27 _x29)
  have h21 : ¬ p false 1 3 := fun t => c378 h h2 h1 h9 t h4 _x15
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c1631 h _x3 h21 t h14 h15 h18 h3 h16)
  have h23 : ¬ p false 1 6 := fun t => c380 h h2 h1 h9 h22 h4 t
  have h24 : ¬ p false 0 1 := fun t => c290 h h2 t _x10 h9 h22 _x15
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c11 h h23 t)
  have h26 : p true 0 1 := Classical.byContradiction (fun t => c1 h h24 t)
  have h27 : ¬ p true 1 5 := fun t => c581 h h20 h13 h17 h25 t h12
  have h28 : ¬ p true 5 6 := fun t => c561 h h20 h13 _x29 h25 t h12
  have h29 : ¬ p true 1 2 := fun t => c247 h h20 h13 h17 h25 t h11
  have h30 : ¬ p true 2 6 := fun t => c233 h h20 h13 _x29 h25 t h11
  have h31 : ¬ p true 0 2 := fun t => c213 h h13 t h11 h19 h25 h17
  have h32 : ¬ p true 3 5 := fun t => c541 h h20 h26 h25 h17 t h12
  have h33 : ¬ p true 2 3 := fun t => c183 h h20 h26 h25 h17 t h11
  exact c1555 h h31 h29 h33 h30 h0 h27 h32 h28
theorem c11891 (_x10 : p false 1 5) (_x41 : ¬ p true 4 6) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c11877 h t _x41 _x3 _x27 _x29)
  have h11 : ¬ p true 2 5 := fun t => c11887 h t _x41 _x3 _x27 _x29
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h13 : ¬ p false 3 6 := fun t => c11888 h t h12 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1
  have h14 : ¬ p false 3 4 := fun t => c646 h h2 h10 h12 h5 t h9
  have h15 : ¬ p false 1 4 := fun t => c494 h h2 h1 h12 h8 t h9
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c11886 h t _x41 _x3 _x27 _x29)
  have h17 : ¬ p false 4 5 := fun t => c434 h h2 h10 h8 _x10 t h9
  have h18 : ¬ p false 0 4 := fun t => c11889 h t _x10 h13 h14 h12 h10 h9 h8 h4 h2 h1
  have h19 : ¬ p false 2 6 := fun t => c11890 h t _x10 _x41 _x3 _x27 _x29
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h19 t)
  have h21 : ¬ p true 1 6 := fun t => c233 h h16 h7 _x29 t h20 h3
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : ¬ p false 2 3 := fun t => c380 h h2 h1 h5 t h8 h22
  have h24 : ¬ p false 1 3 := fun t => c334 h h2 h10 h12 h5 t h22
  exact c1631 h _x3 h24 h23 h13 h18 h15 h4 h17
theorem c11892 (_x41 : ¬ p true 4 6) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c11877 h t _x41 _x3 _x27 _x29)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c11886 h t _x41 _x3 _x27 _x29)
  have h12 : ¬ p true 2 5 := fun t => c11887 h t _x41 _x3 _x27 _x29
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : ¬ p false 1 4 := fun t => c494 h h6 h8 h13 h0 t h9
  have h15 : ¬ p false 3 6 := fun t => c11888 h t h13 h10 h9 h0 h1 h2 h3 h4 h5 h6 h8
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : ¬ p false 1 5 := fun t => c11891 h t _x41 _x3 _x27 _x29
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h19 : ¬ p true 2 6 := fun t => c819 h h18 _x29 h16 t h5 h2
  have h20 : ¬ p true 1 6 := fun t => c581 h h11 h1 h16 t h18 h2
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h23 : ¬ p false 1 3 := fun t => c378 h h6 h8 h3 t h0 h21
  have h24 : ¬ p false 2 3 := fun t => c380 h h6 h8 h3 t h0 h22
  have h25 : ¬ p false 4 5 := fun t => c438 h h8 h10 h0 h22 h9 t
  have h26 : ¬ p false 0 4 := fun t => c486 h h8 t h9 h22 h0 h13
  exact c1631 h _x3 h23 h24 h15 h26 h14 h4 h25
theorem c11893 (_x35 : p true 2 5) (_x4 : p false 0 4) (_x23 : p true 0 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : ¬ p true 1 5 := fun t => c97 h h1 _x23 h2 h0 t _x29
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c11892 h t _x3 _x27 _x29)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 3 6 := fun t => c653 h h1 _x23 _x35 h0 h5 t
  have h9 : ¬ p true 1 4 := fun t => c105 h h1 _x23 _x35 h0 t _x29
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  exact c590 h h7 _x4 h11 h4 h6 h10
theorem c11894 (_x4 : p false 0 4) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c11892 h t _x3 _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : ¬ p true 1 6 := fun t => c217 h h2 h3 h1 h0 t _x29
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h7 : ¬ p true 1 5 := fun t => c97 h h2 h3 h1 h6 t _x29
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p true 2 5 := fun t => c11893 h t _x4 h3 _x3 _x27 _x29
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h16 : ¬ p false 4 6 := fun t => c486 h h13 _x4 t h5 h9 h15
  have h17 : ¬ p false 4 5 := fun t => c484 h h11 _x4 t h15 h9 h5
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c6936 h h7 _x27 h9 _x2 t h16 _x3 _x29 h17 h14 h4)
  have h19 : ¬ p false 5 6 := fun t => c466 h h11 _x4 h18 h9 h15 t
  have h20 : ¬ p false 3 6 := fun t => c590 h h11 _x4 h18 h8 h10 t
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  exact c641 h h2 h3 h1 h6 h21 h22
theorem c11895 (_x14 : ¬ p false 2 5) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c11894 h t _x2 _x3 _x27 _x29
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c11892 h t _x3 _x27 _x29)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h11 : ¬ p true 1 6 := fun t => c217 h h9 h10 h8 h7 t _x29
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p false 2 3 := fun t => c380 h h3 h5 h6 t h2 h12
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h16 : ¬ p true 1 5 := fun t => c97 h h9 h10 h8 h15 t _x29
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h19 : ¬ p true 3 6 := fun t => c653 h h9 h10 h18 h15 h7 t
  have h20 : ¬ p true 1 4 := fun t => c105 h h9 h10 h18 h15 t _x29
  have h21 : ¬ p true 0 1 := fun t => c37 h h1 t _x29 h14 h18 h15
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h24 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h21)
  have h25 : ¬ p false 3 4 := fun t => c612 h h3 h5 h17 h23 t h22
  have h26 : ¬ p false 4 5 := fun t => c518 h h3 h24 h23 t h6 h22
  have h27 : ¬ p false 4 6 := fun t => c522 h h5 h24 h23 t h22 h6
  have h28 : ¬ p false 2 6 := fun t => c270 h h5 h24 h2 t h22 h6
  exact c1468 h _x2 h13 _x14 h28 h0 h25 h26 h27
theorem c11896 (_x39 : ¬ p true 3 6) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c11895 h t _x2 _x3 _x27 _x29)
  have h1 : ¬ p false 0 4 := fun t => c11894 h t _x2 _x3 _x27 _x29
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c11892 h t _x3 _x27 _x29)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h12 : ¬ p true 1 6 := fun t => c217 h h10 h11 h9 h8 t _x29
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p false 2 3 := fun t => c380 h h4 h6 h7 t h3 h13
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h18 : ¬ p false 0 1 := fun t => c266 h h4 t h3 h0 h7 h17
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h h18 t)
  have h20 : ¬ p true 2 6 := fun t => c157 h h2 h19 _x29 h15 t h8
  have h21 : ¬ p true 2 5 := fun t => c37 h h2 h19 _x29 h15 t h16
  have h22 : ¬ p true 3 5 := fun t => c45 h h11 h19 _x29 t h16 h9
  exact c11805 h h11 h22 h20 h21 _x39 h8 h10 _x27 _x29
theorem c11897 (_x20 : p false 4 6) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c11895 h t _x2 _x3 _x27 _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c11892 h t _x3 _x27 _x29)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c11896 h t _x2 _x3 _x27 _x29)
  have h8 : ¬ p true 0 1 := fun t => c165 h h6 t _x29 h7 h5 h4
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c266 h h3 h9 h2 h0 h1 t
  have h11 : ¬ p false 0 4 := fun t => c11894 h t _x2 _x3 _x27 _x29
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h15 : ¬ p true 1 6 := fun t => c217 h h14 h6 h4 h5 t _x29
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : ¬ p false 2 3 := fun t => c380 h h3 h13 h1 t h2 h16
  have h18 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h19 : ¬ p false 1 4 := fun t => c494 h h3 h13 h0 h2 t _x20
  have h20 : ¬ p false 4 5 := fun t => c386 h h3 h9 h2 h0 t _x20
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h22 : p false 1 3 := Classical.byContradiction (fun t => c1631 h _x3 t h17 h10 h11 h19 h18 h20)
  have h23 : ¬ p true 2 6 := fun t => c225 h h14 h6 t h5 h21 _x29
  have h24 : ¬ p false 2 6 := fun t => c278 h h3 h9 h22 h1 h0 t
  exact c15 h h24 h23
theorem c11898 (_x15 : p false 2 6) (_x20 : ¬ p false 4 6) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x4 : ¬ p false 0 4) (_x12 : ¬ p false 2 3) (_x10 : p false 1 5) (_x7 : p false 1 2) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c378 h _x6 _x5 _x17 t _x7 _x15
  have h1 : ¬ p false 4 5 := fun t => c11743 h _x15 _x3 _x1 _x10 _x7 t _x17 _x13 _x6 _x5
  exact c1628 h _x3 h0 _x12 _x18 _x4 _x13 h1 _x20
theorem c11899 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c11892 h t _x3 _x27 _x29)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h11 : ¬ p true 1 5 := fun t => c97 h h2 h10 h6 h3 t _x29
  have h12 : ¬ p true 1 6 := fun t => c217 h h2 h10 h6 h0 t _x29
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h15 : ¬ p false 2 3 := fun t => c380 h h7 h9 h4 t h1 h14
  have h16 : ¬ p false 0 4 := fun t => c11894 h t _x2 _x3 _x27 _x29
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c11895 h t _x2 _x3 _x27 _x29)
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c11896 h t _x2 _x3 _x27 _x29)
  have h20 : ¬ p true 2 5 := fun t => c653 h h2 h10 t h3 h0 h19
  have h21 : ¬ p true 0 1 := fun t => c165 h h10 t _x29 h19 h0 h6
  have h22 : ¬ p true 1 2 := fun t => c193 h h17 h10 t _x29 h19 h0
  have h23 : ¬ p true 5 6 := fun t => c641 h h2 h10 h6 h3 t h19
  have h24 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h21)
  have h25 : ¬ p false 3 6 := fun t => c266 h h7 h24 h1 h18 h4 t
  have h26 : ¬ p false 4 6 := fun t => c11897 h t _x2 _x3 _x27 _x29
  have h27 : ¬ p false 2 6 := fun t => c11898 h t h26 h25 h24 h16 h15 h13 h1 _x3 h4 h5 h7 h9
  have h28 : p true 2 6 := Classical.byContradiction (fun t => c15 h h27 t)
  have h29 : ¬ p true 3 5 := fun t => c665 h h2 h10 h28 h0 h3 t
  have h30 : ¬ p true 1 4 := fun t => c225 h h2 h10 h28 h0 t _x29
  exact c1350 h h21 h22 h30 h12 h8 h20 h29 h23
theorem c11900 (_x18 : p false 3 6) (_x35 : p true 2 5) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c11899 h t _x3 _x27 _x29)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c11892 h t _x3 _x27 _x29)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 1 5 := fun t => c314 h h7 h0 h2 t h5 _x18
  have h11 : ¬ p false 1 6 := fun t => c318 h h9 h0 h2 t _x18 h5
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h14 : ¬ p true 3 6 := fun t => c823 h h12 _x29 t h1 h6 _x35
  have h15 : ¬ p true 0 4 := fun t => c113 h t h3 _x29 h12 _x35 h6
  have h16 : ¬ p true 2 3 := fun t => c795 h h13 _x29 t _x35 h4 h1
  have h17 : ¬ p true 3 5 := fun t => c811 h h13 _x29 t _x35 h6 h1
  have h18 : ¬ p true 0 1 := fun t => c11736 h h3 t h13 h12 h14 _x35 h1 _x27 _x29
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c992 h h18 h15 h8 _x27 h16 t h17 h14)
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h18)
  have h22 : ¬ p false 5 6 := fun t => c264 h h9 h21 h2 h19 _x18 t
  have h23 : ¬ p true 5 6 := fun t => c803 h h13 _x29 h20 h6 _x35 t
  exact c21 h h22 h23
theorem c11901 (_x42 : p true 5 6) (_x37 : p true 3 4) (_x25 : ¬ p true 0 4) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x35 : p true 2 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : ¬ p true 1 4 := fun t => c825 h t _x29 _x39 _x42 _x35 h0
  have h3 : ¬ p true 1 6 := fun t => c803 h t _x29 _x37 h0 _x35 _x42
  exact c893 h _x23 _x25 h1 _x27 _x28 h2 _x31 h3
theorem c11902 (_x30 : p true 1 4) (_x22 : p true 0 1) (_x42 : ¬ p true 5 6) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x35 : p true 2 5) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : ¬ p true 2 6 := fun t => c821 h _x30 _x29 _x39 t _x35 h0
  have h4 : ¬ p true 2 3 := fun t => c55 h _x24 _x22 _x30 h0 _x35 t
  have h5 : ¬ p true 3 5 := fun t => c49 h _x24 _x22 _x30 h1 _x35 t
  exact c1555 h _x23 _x28 h4 h3 h2 _x31 h5 _x42
theorem c11903 (_x30 : ¬ p true 1 4) (_x25 : ¬ p true 0 4) (_x35 : p true 2 5) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c11892 h t _x3 _x27 _x29)
  have h3 : ¬ p false 3 6 := fun t => c11900 h t _x35 _x3 _x27 _x29
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : ¬ p true 1 2 := fun t => c773 h _x29 t _x35 h1 h2 h4
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : ¬ p true 1 5 := fun t => c823 h t _x29 h4 h2 h6 _x35
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h9 : ¬ p true 0 2 := fun t => c653 h h8 t _x35 h1 h2 h4
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c893 h h9 _x25 h12 _x27 h5 _x30 h7 t)
  have h16 : ¬ p false 2 3 := fun t => c130 h h13 h0 h14 h10 t h11
  have h17 : ¬ p true 2 3 := fun t => c795 h h15 _x29 t _x35 h1 h2
  exact c12 h h16 h17
theorem c11904 (_x25 : ¬ p true 0 4) (_x35 : p true 2 5) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c11892 h t _x3 _x27 _x29)
  have h2 : ¬ p false 3 6 := fun t => c11900 h t _x35 _x3 _x27 _x29
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p true 1 5 := fun t => c823 h t _x29 h3 h1 h0 _x35
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h7 : ¬ p true 1 2 := fun t => c773 h _x29 t _x35 h6 h1 h3
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h9 : ¬ p true 0 2 := fun t => c653 h h8 t _x35 h6 h1 h3
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c11899 h t _x3 _x27 _x29)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h13 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h16 : ¬ p false 3 4 := fun t => c78 h h15 h10 h11 h5 h12 t
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p true 5 6 := fun t => c11901 h t h17 _x25 h7 h4 h9 h3 _x35 _x27 _x29
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h20 : ¬ p false 1 3 := fun t => c310 h h14 h10 h11 t h12 h19
  have h21 : ¬ p false 4 6 := fun t => c436 h h15 h10 h11 h5 h19 t
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c11903 h t _x25 _x35 _x3 _x27 _x29)
  have h23 : ¬ p true 2 6 := fun t => c821 h h22 _x29 h3 t _x35 h6
  have h24 : ¬ p true 0 1 := fun t => c11902 h h22 t h18 h7 h4 h9 h3 _x35 h8 _x27 _x29
  have h25 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h23)
  have h26 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h24)
  have h27 : ¬ p false 4 5 := fun t => c482 h h14 h15 t h5 h11 h25
  have h28 : ¬ p false 1 4 := fun t => c464 h h15 h10 h25 h19 h5 t
  have h29 : ¬ p false 2 3 := fun t => c290 h h14 h26 h5 h12 t h25
  exact c1627 h _x3 h20 h29 h2 h28 h13 h27 h21
theorem c11905 (_x4 : p false 0 4) (_x35 : p true 2 5) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c11899 h t _x3 _x27 _x29)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 3 6 := fun t => c11900 h t _x35 _x3 _x27 _x29
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c11904 h t _x35 _x3 _x27 _x29)
  have h9 : ¬ p true 5 6 := fun t => c705 h h8 h6 h5 t _x35 h7
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p false 1 3 := fun t => c310 h h3 h1 h2 t h0 h10
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h13 : ¬ p true 2 6 := fun t => c701 h h8 h6 h5 t _x35 h12
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c11892 h t _x3 _x27 _x29)
  have h16 : ¬ p true 1 5 := fun t => c823 h t _x29 h5 h15 h7 _x35
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h18 : ¬ p true 1 2 := fun t => c773 h _x29 t _x35 h12 h15 h5
  have h19 : ¬ p true 0 2 := fun t => c653 h h6 t _x35 h12 h15 h5
  have h20 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h21 : ¬ p false 4 6 := fun t => c436 h _x4 h1 h2 h17 h10 t
  have h22 : ¬ p false 4 5 := fun t => c482 h h3 _x4 t h17 h2 h14
  have h23 : ¬ p false 1 4 := fun t => c464 h _x4 h1 h14 h10 h17 t
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h23 t)
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c1627 h _x3 h11 t h4 h23 h20 h22 h21)
  have h26 : ¬ p true 0 1 := fun t => c11902 h h24 t h9 h18 h16 h19 h5 _x35 h6 _x27 _x29
  have h27 : ¬ p false 0 1 := fun t => c262 h h3 t h2 h25 h0 h10
  exact c1 h h27 h26
theorem c11906 (_x20 : p false 4 6) (_x35 : p true 2 5) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c11905 h t _x35 _x3 _x27 _x29
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c11899 h t _x3 _x27 _x29)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p false 3 6 := fun t => c11900 h t _x35 _x3 _x27 _x29
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c11904 h t _x35 _x3 _x27 _x29)
  have h10 : ¬ p true 5 6 := fun t => c705 h h9 h7 h6 t _x35 h8
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p false 1 3 := fun t => c310 h h4 h2 h3 t h1 h11
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c11892 h t _x3 _x27 _x29)
  have h14 : ¬ p true 1 5 := fun t => c823 h t _x29 h6 h13 h8 _x35
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h17 : ¬ p true 1 2 := fun t => c773 h _x29 t _x35 h16 h13 h6
  have h18 : ¬ p true 0 2 := fun t => c653 h h7 t _x35 h16 h13 h6
  have h19 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h20 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  have h22 : ¬ p false 4 5 := fun t => c434 h h4 h2 h3 h15 t _x20
  have h23 : ¬ p false 1 4 := fun t => c432 h h21 h2 h3 t _x20 h11
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h23 t)
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c1631 h _x3 h12 t h5 h0 h23 h19 h22)
  have h26 : ¬ p true 0 1 := fun t => c11902 h h24 t h10 h17 h14 h18 h6 _x35 h7 _x27 _x29
  have h27 : ¬ p false 0 1 := fun t => c262 h h4 t h3 h25 h1 h11
  exact c1 h h27 h26
theorem c11907 (_x22 : p true 0 1) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x25 : p true 0 4) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x23 : ¬ p true 0 2) (_x35 : p true 2 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : ¬ p true 2 3 := fun t => c37 h _x25 _x22 _x29 t _x35 h0
  have h4 : ¬ p true 3 5 := fun t => c43 h _x25 _x22 _x29 t _x35 h1
  exact c1555 h _x23 _x28 h3 _x36 h2 _x31 h4 _x42
theorem c11908 (_x35 : p true 2 5) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c11892 h t _x3 _x27 _x29)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c11900 h t _x35 _x3 _x27 _x29
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p true 0 2 := fun t => c653 h h2 t _x35 h3 h0 h11
  have h13 : ¬ p true 1 5 := fun t => c823 h t _x29 h11 h0 h6 _x35
  have h14 : ¬ p true 1 2 := fun t => c773 h _x29 t _x35 h3 h0 h11
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c11904 h t _x35 _x3 _x27 _x29)
  have h17 : ¬ p true 5 6 := fun t => c705 h h16 h2 h11 t _x35 h6
  have h18 : ¬ p true 2 6 := fun t => c701 h h16 h2 h11 t _x35 h3
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h20 : ¬ p false 0 4 := fun t => c11905 h t _x35 _x3 _x27 _x29
  have h21 : ¬ p false 4 6 := fun t => c11906 h t _x35 _x3 _x27 _x29
  have h22 : ¬ p true 0 1 := fun t => c11907 h t h18 h17 h16 h14 h13 h12 _x35 _x27 _x29
  have h23 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h22)
  have h24 : ¬ p false 2 3 := fun t => c290 h h7 h23 h15 h4 t h19
  exact c11898 h h19 h21 h10 h23 h20 h24 h15 h1 _x3 h4 h5 h7 h9
theorem c11909 (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x23 : ¬ p true 0 2) (_x32 : p true 1 6) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : ¬ p true 0 4 := fun t => c233 h t _x24 _x29 _x32 _x36 h0
  have h3 : ¬ p true 3 4 := fun t => c181 h _x24 _x22 _x32 _x36 h0 t
  exact c987 h _x23 h2 h1 _x27 _x33 h3 _x38 _x39
theorem c11910 (_x39 : ¬ p true 3 6) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c11908 h t _x3 _x27 _x29
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c11899 h t _x3 _x27 _x29)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c11892 h t _x3 _x27 _x29)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h8 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h14 : ¬ p false 1 5 := fun t => c314 h h10 h2 h4 t h7 h13
  have h15 : ¬ p false 1 3 := fun t => c374 h h10 h12 h1 h4 t h13
  have h16 : ¬ p false 0 1 := fun t => c266 h h10 t h4 h1 h7 h13
  have h17 : ¬ p false 1 6 := fun t => c318 h h12 h2 h4 t h13 h7
  have h18 : ¬ p false 4 6 := fun t => c11888 h h13 h1 h2 t h4 h5 h6 h7 h8 h9 h10 h12
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c1 h h16 t)
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h22 : ¬ p true 0 2 := fun t => c97 h h5 t h9 h6 h19 _x29
  have h23 : ¬ p true 2 3 := fun t => c67 h h5 h20 h19 h6 h9 t
  have h24 : ¬ p true 3 5 := fun t => c545 h h5 h20 h21 h3 h6 t
  have h25 : ¬ p true 2 6 := fun t => c11909 h t h24 h23 h22 h21 h20 _x39 h5 _x27 _x29
  have h26 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h25)
  have h27 : ¬ p false 4 5 := fun t => c11754 h h17 h14 h15 h26 h2 h16 h5 h3 t h7 h8 h9 h10 h12
  have h28 : p false 0 4 := Classical.byContradiction (fun t => c1269 h h16 h15 h14 h17 t h8 h27 h18)
  have h29 : p false 3 4 := Classical.byContradiction (fun t => c1267 h h16 h15 h14 h17 h8 t h27 h18)
  exact c720 h h12 h28 h29 h13 h26 h1
theorem c11911 (_x18 : p false 3 6) (_x39 : p true 3 6) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x41 : p true 4 6) (_x7 : p false 1 2) (_x24 : p true 0 3) (_x40 : p true 4 5) (_x17 : p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c314 h _x6 _x2 _x7 t _x17 _x18
  have h1 : ¬ p false 0 1 := fun t => c266 h _x6 t _x7 _x14 _x17 _x18
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  exact c533 h _x24 h3 h2 _x40 _x41 _x39
theorem c11912 (_x15 : p false 2 6) (_x23 : ¬ p true 0 2) (_x22 : p true 0 1) (_x31 : ¬ p true 1 5) (_x20 : ¬ p false 4 6) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x39 : p true 3 6) (_x14 : p false 2 5) (_x41 : p true 4 6) (_x7 : p false 1 2) (_x3 : ¬ p false 0 3) (_x40 : p true 4 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p true 1 2 := fun t => c149 h h0 _x22 t _x34 _x41 _x39
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h3 : ¬ p false 1 3 := fun t => c378 h _x6 h2 _x17 t _x7 _x15
  have h4 : ¬ p false 4 5 := fun t => c482 h _x6 _x4 t _x10 _x7 _x15
  have h5 : ¬ p false 1 4 := fun t => c470 h _x6 _x4 t _x10 _x14 _x15
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c1627 h _x3 h3 t _x18 h5 _x13 h4 _x20)
  have h8 : ¬ p true 5 6 := fun t => c521 h h0 _x22 h6 _x40 t _x39
  have h9 : ¬ p true 2 6 := fun t => c169 h h0 _x22 h6 _x34 t _x39
  have h10 : ¬ p false 1 6 := fun t => c380 h _x6 h2 _x17 h7 _x7 t
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : ¬ p true 2 3 := fun t => c187 h h0 _x22 h11 _x41 _x34 t
  have h13 : ¬ p true 3 5 := fun t => c545 h h0 _x22 h11 _x41 _x40 t
  exact c1555 h _x23 h1 h12 h9 _x26 _x31 h13 h8
theorem c11913 (_x22 : p true 0 1) (_x31 : ¬ p true 1 5) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c11899 h t _x3 _x27 _x29)
  have h3 : ¬ p false 3 4 := fun t => c78 h _x4 h2 h0 _x10 h1 t
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h9 : ¬ p true 2 5 := fun t => c11908 h t _x3 _x27 _x29
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c11892 h t _x3 _x27 _x29)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c11910 h t _x3 _x27 _x29)
  have h15 : ¬ p false 3 6 := fun t => c11911 h t h14 h10 h2 h13 h0 h12 h11 h1 h7
  have h16 : ¬ p false 4 6 := fun t => c11889 h _x4 _x10 h15 h3 h10 h2 t h0 h8 h7 h6
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h18 : ¬ p true 1 2 := fun t => c149 h h12 _x22 t h17 h13 h14
  have h19 : ¬ p true 0 2 := fun t => c165 h t _x22 _x29 h14 h13 h17
  have h20 : ¬ p false 2 6 := fun t => c11912 h t h19 _x22 _x31 h16 _x4 _x10 h15 h14 h10 h13 h0 _x3 h11 h1 h8 h17 h7 h5
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c15 h h20 t)
  have h22 : ¬ p true 1 4 := fun t => c169 h h12 _x22 t h17 h21 h14
  have h23 : ¬ p true 1 6 := fun t => c181 h h12 _x22 t h21 h17 h4
  have h24 : p true 0 4 := Classical.byContradiction (fun t => c893 h h19 t h5 _x27 h18 h22 _x31 h23)
  exact c163 h h24 _x22 _x29 h14 h21 h17
theorem c11914 (_x23 : p true 0 2) (_x20 : ¬ p false 4 6) (_x4 : p false 0 4) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c11892 h t _x3 _x27 _x29)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c11899 h t _x3 _x27 _x29)
  have h7 : ¬ p true 2 5 := fun t => c11908 h t _x3 _x27 _x29
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c11910 h t _x3 _x27 _x29)
  have h10 : ¬ p false 3 6 := fun t => c11911 h t h9 h8 h6 h5 h4 h3 h2 h1 h0
  have h11 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p true 1 6 := fun t => c217 h h3 _x23 h12 h5 t _x29
  have h16 : ¬ p true 5 6 := fun t => c641 h h3 _x23 h12 h2 t h9
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h19 : ¬ p false 2 3 := fun t => c380 h h0 h14 h1 t h4 h17
  have h20 : ¬ p false 1 3 := fun t => c334 h h0 h6 h8 h1 t h17
  have h21 : ¬ p false 4 5 := fun t => c440 h _x4 h6 h4 h17 h18 t
  have h22 : ¬ p false 1 4 := fun t => c466 h h0 _x4 t h4 h8 h18
  exact c1627 h _x3 h20 h19 h10 h22 h11 h21 _x20
theorem c11915 (_x15 : p false 2 6) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c378 h _x6 _x5 _x17 t _x7 _x15
  have h1 : ¬ p false 4 5 := fun t => c482 h _x6 _x4 t _x10 _x7 _x15
  have h2 : ¬ p false 1 4 := fun t => c470 h _x6 _x4 t _x10 _x14 _x15
  have h3 : ¬ p false 2 3 := fun t => c290 h _x6 _x1 _x10 _x17 t _x15
  exact c1627 h _x3 h0 h3 _x18 h2 _x13 h1 _x20
theorem c11916 (_x42 : p true 5 6) (_x33 : p true 2 3) (_x36 : p true 2 6) (_x31 : ¬ p true 1 5) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : ¬ p true 1 2 := fun t => c761 h _x29 t h1 h0 _x42 _x39
  have h4 : ¬ p true 1 4 := fun t => c801 h t _x29 _x33 _x36 _x42 h0
  have h5 : ¬ p true 1 6 := fun t => c791 h t _x29 _x33 h1 h0 _x42
  exact c10500 h _x31 _x23 h3 h4 h5 h0 _x42 _x36 _x33 _x27 h2
theorem c11917 (_x12 : ¬ p false 2 3) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x20 : ¬ p false 4 6) (_x4 : p false 0 4) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c11914 h t _x20 _x4 _x3 _x27 _x29
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c11892 h t _x3 _x27 _x29)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c11899 h t _x3 _x27 _x29)
  have h8 : ¬ p true 2 5 := fun t => c11908 h t _x3 _x27 _x29
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c11910 h t _x3 _x27 _x29)
  have h11 : ¬ p false 3 6 := fun t => c11911 h t h10 h9 h7 h6 h5 h4 h3 h2 h1
  have h12 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h15 : ¬ p true 5 6 := fun t => c11916 h t h14 _x36 _x31 h0 h10 _x27 _x29
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c1100 h _x22 h0 _x25 _x27 _x31 h8 t h15)
  have h18 : ¬ p false 1 3 := fun t => c310 h h1 h7 h5 t h2 h16
  have h19 : ¬ p false 1 4 := fun t => c466 h h1 _x4 t h5 h9 h16
  have h20 : ¬ p true 1 6 := fun t => c815 h t _x29 h17 h3 h13 _x36
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c1627 h _x3 h18 _x12 h11 h19 h12 t _x20)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  exact c484 h h1 _x4 h21 h9 h5 h22
theorem c11918 (_x12 : p false 2 3) (_x15 : ¬ p false 2 6) (_x1 : p false 0 1) (_x16 : ¬ p false 3 4) (_x4 : p false 0 4) (_x18 : ¬ p false 3 6) (_x7 : p false 1 2) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c380 h _x6 _x5 _x17 _x12 _x7 t
  have h1 : ¬ p false 4 5 := fun t => c24 h _x4 _x1 _x7 _x12 _x17 t
  have h2 : ¬ p false 5 6 := fun t => c262 h _x6 _x1 _x7 _x12 _x17 t
  have h3 : ¬ p false 1 4 := fun t => c130 h _x5 _x4 t _x7 _x12 _x17
  exact c1812 h h3 _x13 _x16 h1 h0 _x15 _x18 h2
theorem c11919 (_x31 : ¬ p true 1 5) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h5 : ¬ p true 2 5 := fun t => c11908 h t _x3 _x27 _x29
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c11899 h t _x3 _x27 _x29)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h9 : ¬ p false 3 4 := fun t => c78 h _x4 h7 h4 _x10 h8 t
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c11892 h t _x3 _x27 _x29)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c11910 h t _x3 _x27 _x29)
  have h14 : ¬ p false 3 6 := fun t => c11911 h t h13 h6 h7 h12 h4 h11 h10 h8 h2
  have h15 : ¬ p false 4 6 := fun t => c11889 h _x4 _x10 h14 h9 h6 h7 t h4 h3 h2 h1
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h17 : ¬ p true 0 1 := fun t => c11913 h t _x31 _x4 _x10 _x3 _x27 _x29
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h17)
  have h19 : ¬ p false 2 6 := fun t => c11915 h t h18 h15 _x4 _x10 h14 h6 h4 _x3 h8 h3 h2 h1
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h19 t)
  have h21 : ¬ p false 2 3 := fun t => c11918 h t h19 h18 h9 _x4 h14 h4 h8 h3 h2 h1
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c11917 h h21 t h20 h17 _x31 h15 _x4 _x3 _x27 _x29)
  have h24 : ¬ p true 5 6 := fun t => c681 h h23 h11 h22 h20 t h10
  have h25 : ¬ p true 1 6 := fun t => c233 h h23 h11 _x29 t h20 h16
  have h26 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h24)
  have h27 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h25)
  have h28 : ¬ p false 1 3 := fun t => c310 h h2 h7 h4 t h8 h26
  have h29 : ¬ p false 1 4 := fun t => c466 h h2 _x4 t h4 h6 h26
  have h30 : ¬ p false 4 5 := fun t => c440 h _x4 h7 h4 h27 h26 t
  exact c1627 h _x3 h28 h21 h14 h29 h3 h30 h15
theorem c11920 (_x4 : p false 0 4) (_x10 : p false 1 5) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c11892 h t _x3 _x27 _x29)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c11899 h t _x3 _x27 _x29)
  have h7 : ¬ p true 2 5 := fun t => c11908 h t _x3 _x27 _x29
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c11910 h t _x3 _x27 _x29)
  have h10 : ¬ p false 3 6 := fun t => c11911 h t h9 h8 h6 h5 h4 h3 h2 h1 h0
  have h11 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 3 4 := fun t => c78 h _x4 h6 h4 _x10 h1 t
  have h16 : ¬ p false 4 6 := fun t => c11889 h _x4 _x10 h10 h15 h8 h6 t h4 h11 h0 h14
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c11919 h t _x4 _x10 _x3 _x27 _x29)
  have h18 : ¬ p true 0 1 := fun t => c533 h h3 t h17 h2 h5 h9
  have h19 : ¬ p true 2 6 := fun t => c819 h h17 _x29 h9 t h12 h2
  have h20 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h18)
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  exact c11915 h h21 h20 h16 _x4 _x10 h10 h8 h4 _x3 h1 h11 h0 h14
theorem c11921 (_x32 : p true 1 6) (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x24 : p true 0 3) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c163 h _x25 _x22 _x29 _x39 t _x34
  have h1 : ¬ p true 0 2 := fun t => c165 h t _x22 _x29 _x39 _x41 _x34
  have h2 : ¬ p true 1 2 := fun t => c149 h _x24 _x22 t _x34 _x41 _x39
  have h3 : ¬ p true 2 3 := fun t => c187 h _x24 _x22 _x32 _x41 _x34 t
  exact c11168 h _x42 h3 h1 h0 _x24 _x39 _x25 _x32 _x41 _x22 h2 _x29
theorem c11922 (_x22 : p true 0 1) (_x10 : p false 1 5) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c11920 h t _x10 _x3 _x27 _x29
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c11892 h t _x3 _x27 _x29)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c11899 h t _x3 _x27 _x29)
  have h9 : ¬ p true 2 5 := fun t => c11908 h t _x3 _x27 _x29
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c11910 h t _x3 _x27 _x29)
  have h12 : ¬ p false 3 6 := fun t => c11911 h t h11 h10 h8 h7 h6 h5 h4 h3 h2
  have h13 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h15 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : ¬ p true 2 6 := fun t => c163 h h1 _x22 _x29 h11 t h14
  have h18 : ¬ p true 5 6 := fun t => c513 h h1 _x22 _x29 h11 t h4
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h20 : ¬ p false 1 3 := fun t => c378 h h2 h16 h3 t h6 h19
  have h21 : ¬ p true 1 6 := fun t => c11921 h t h18 _x22 h1 h11 h7 h5 h14 _x29
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : ¬ p false 2 3 := fun t => c380 h h2 h16 h3 t h6 h22
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h23 t)
  have h25 : ¬ p false 4 5 := fun t => c8527 h h2 h10 h12 h19 h8 h3 h22 t _x3 h24 _x10 h7
  have h26 : p false 4 6 := Classical.byContradiction (fun t => c1628 h _x3 h20 h23 h12 h0 h13 h25 t)
  have h27 : p false 1 4 := Classical.byContradiction (fun t => c1631 h _x3 h20 h23 h12 h0 t h13 h25)
  exact c494 h h2 h16 h10 h6 h27 h26
theorem c11923 (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c378 h _x6 _x5 _x17 t _x7 _x15
  have h1 : ¬ p false 2 3 := fun t => c290 h _x6 _x1 _x10 _x17 t _x15
  exact c8534 h _x9 _x19 h0 _x18 _x13 _x14 h1 _x15 _x1 _x3 _x10
theorem c11924 (_x20 : p false 4 6) (_x10 : p false 1 5) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 1 := fun t => c11922 h t _x10 _x3 _x27 _x29
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : ¬ p false 0 4 := fun t => c11920 h t _x10 _x3 _x27 _x29
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c11892 h t _x3 _x27 _x29)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c11899 h t _x3 _x27 _x29)
  have h11 : ¬ p true 2 5 := fun t => c11908 h t _x3 _x27 _x29
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c11910 h t _x3 _x27 _x29)
  have h14 : ¬ p false 3 6 := fun t => c11911 h t h13 h12 h10 h9 h8 h7 h6 h5 h4
  have h15 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h17 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h19 : ¬ p false 1 4 := fun t => c494 h h4 h18 h12 h8 t _x20
  have h20 : ¬ p false 4 5 := fun t => c434 h h4 h10 h8 _x10 t _x20
  have h21 : ¬ p false 2 6 := fun t => c11923 h t h20 h19 h1 _x10 h14 h12 h8 _x3 h5 h15 h4 h18
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c15 h h21 t)
  have h23 : ¬ p true 1 6 := fun t => c233 h h3 h7 _x29 t h22 h16
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  have h25 : ¬ p false 2 3 := fun t => c380 h h4 h18 h5 t h8 h24
  have h26 : ¬ p false 1 3 := fun t => c334 h h4 h10 h12 h5 t h24
  exact c1631 h _x3 h26 h25 h14 h2 h19 h15 h20
theorem c11925 (_x15 : p false 2 6) (_x20 : ¬ p false 4 6) (_x1 : p false 0 1) (_x4 : ¬ p false 0 4) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x7 : p false 1 2) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c290 h _x6 _x1 _x10 _x17 t _x15
  exact c11898 h _x15 _x20 _x18 _x1 _x4 h0 _x10 _x7 _x3 _x17 _x13 _x6 _x5
theorem c11926 (_x10 : p false 1 5) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c11892 h t _x3 _x27 _x29)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c11899 h t _x3 _x27 _x29)
  have h7 : ¬ p true 2 5 := fun t => c11908 h t _x3 _x27 _x29
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c11910 h t _x3 _x27 _x29)
  have h10 : ¬ p false 3 6 := fun t => c11911 h t h9 h8 h6 h5 h4 h3 h2 h1 h0
  have h11 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 0 4 := fun t => c11920 h t _x10 _x3 _x27 _x29
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h17 : ¬ p true 0 1 := fun t => c11922 h t _x10 _x3 _x27 _x29
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h17)
  have h19 : ¬ p false 4 6 := fun t => c11924 h t _x10 _x3 _x27 _x29
  have h20 : ¬ p false 2 6 := fun t => c11925 h t h19 h18 h15 _x10 h10 h4 _x3 h1 h11 h0 h14
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c15 h h20 t)
  have h22 : ¬ p true 1 6 := fun t => c233 h h16 h3 _x29 t h21 h12
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h22)
  have h24 : ¬ p false 2 3 := fun t => c380 h h0 h14 h1 t h4 h23
  have h25 : ¬ p false 1 3 := fun t => c334 h h0 h6 h8 h1 t h23
  have h26 : p false 4 5 := Classical.byContradiction (fun t => c2158 h h25 h24 h11 h4 h19 t _x10 _x3 h15 h0 h6)
  have h27 : p false 1 4 := Classical.byContradiction (fun t => c1630 h _x3 h25 h24 h10 h15 t h11 h19)
  exact c454 h h0 h6 h8 h26 h27 h23
theorem c11927 (_x20 : p false 4 6) (_x4 : p false 0 4) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c11910 h t _x3 _x27 _x29)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : ¬ p false 1 5 := fun t => c11926 h t _x3 _x27 _x29
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h5 : ¬ p true 2 6 := fun t => c819 h h4 _x29 h0 t h2 h1
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c11892 h t _x3 _x27 _x29)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h9 : ¬ p true 0 1 := fun t => c533 h h8 t h4 h1 h7 h0
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : ¬ p true 2 5 := fun t => c11908 h t _x3 _x27 _x29
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h15 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c486 h h16 _x4 _x20 t h13 h12
  have h18 : ¬ p false 2 3 := fun t => c726 h h16 _x4 _x20 h6 t h14
  have h19 : ¬ p false 5 6 := fun t => c388 h _x4 h10 h13 h12 t _x20
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  exact c791 h h20 _x29 h21 h2 h1 h22
theorem c11928 (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 4 6 := fun t => c11927 h t _x4 _x3 _x27 _x29
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c11910 h t _x3 _x27 _x29)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : ¬ p false 1 5 := fun t => c11926 h t _x3 _x27 _x29
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h11 : ¬ p true 2 6 := fun t => c819 h h10 _x29 h6 t h8 h7
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : ¬ p false 1 3 := fun t => c378 h h3 h2 h4 t h5 h12
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c11892 h t _x3 _x27 _x29)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h16 : ¬ p true 0 1 := fun t => c533 h h15 t h10 h7 h14 h6
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c11899 h t _x3 _x27 _x29)
  have h19 : ¬ p true 2 5 := fun t => c11908 h t _x3 _x27 _x29
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h21 : ¬ p false 3 6 := fun t => c11911 h t h6 h20 h18 h14 h5 h15 h7 h4 h3
  have h22 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h24 : ¬ p true 5 6 := fun t => c793 h h10 _x29 h23 h8 h14 t
  have h25 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h24)
  have h26 : ¬ p false 1 4 := fun t => c466 h h3 _x4 t h5 h20 h25
  have h27 : ¬ p false 4 5 := fun t => c392 h _x4 h17 h5 h12 h25 t
  exact c1627 h _x3 h13 _x12 h21 h26 h22 h27 h0
theorem c11929 (_x4 : p false 0 4) (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c11910 h t _x3 _x27 _x29)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : ¬ p false 1 5 := fun t => c11926 h t _x3 _x27 _x29
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h5 : ¬ p true 2 6 := fun t => c819 h h4 _x29 h0 t h2 h1
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c11892 h t _x3 _x27 _x29)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h9 : ¬ p true 0 1 := fun t => c533 h h8 t h4 h1 h7 h0
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : ¬ p true 2 5 := fun t => c11908 h t _x3 _x27 _x29
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h16 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : ¬ p false 3 4 := fun t => c718 h h15 _x4 t h14 h12 h6
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c11928 h t _x4 _x3 _x27 _x29)
  have h21 : ¬ p false 1 6 := fun t => c380 h h15 h17 h14 h20 h13 t
  have h22 : ¬ p false 5 6 := fun t => c262 h h15 h10 h13 h20 h14 t
  have h23 : ¬ p false 1 4 := fun t => c130 h h17 _x4 t h13 h20 h14
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h25 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h26 : p true 1 4 := Classical.byContradiction (fun t => c9 h h23 t)
  have h27 : ¬ p true 2 3 := fun t => c859 h h24 h4 h1 h2 t h0
  have h28 : ¬ p true 1 2 := fun t => c761 h _x29 t h2 h1 h25 h0
  exact c3275 h h9 _x27 h0 h28 h27 h19 h5 h24 h25 h1 h26 h11 _x29
theorem c11930 (_x20 : p false 4 6) (_x12 : ¬ p false 2 3) (_x4 : ¬ p false 0 4) (_x8 : ¬ p false 1 3) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x18 : ¬ p false 3 6) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x3 : ¬ p false 0 3) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 4 := fun t => c494 h _x6 _x5 _x14 _x7 t _x20
  have h1 : ¬ p false 4 5 := fun t => c390 h _x5 _x1 _x7 _x15 _x20 t
  exact c1631 h _x3 _x8 _x12 _x18 _x4 h0 _x13 h1
theorem c11931 (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h2 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c11869 h t _x3 _x27 _x29)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c11892 h t _x3 _x27 _x29)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c11899 h t _x3 _x27 _x29)
  have h11 : ¬ p true 2 5 := fun t => c11908 h t _x3 _x27 _x29
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c11910 h t _x3 _x27 _x29)
  have h14 : ¬ p false 3 6 := fun t => c11911 h t h13 h12 h10 h9 h8 h7 h0 h1 h4
  have h15 : ¬ p false 1 5 := fun t => c11926 h t _x3 _x27 _x29
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : ¬ p true 0 1 := fun t => c533 h h7 t h16 h0 h9 h13
  have h18 : ¬ p true 2 6 := fun t => c819 h h16 _x29 h13 t h3 h0
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h17)
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h21 : ¬ p false 1 3 := fun t => c378 h h4 h6 h1 t h8 h20
  have h22 : ¬ p false 0 4 := fun t => c11929 h t _x3 _x27 _x29
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c4 h h22 t)
  have h24 : ¬ p true 5 6 := fun t => c557 h h23 h7 _x29 h16 t h9
  have h25 : ¬ p true 1 6 := fun t => c581 h h23 h7 h13 t h16 h0
  have h26 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h24)
  have h27 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h25)
  have h28 : ¬ p false 2 3 := fun t => c262 h h4 h19 h8 t h1 h26
  have h29 : ¬ p false 4 6 := fun t => c11930 h t h28 h22 h21 h20 h19 h14 h12 h8 _x3 h2 h4 h6
  have h30 : ¬ p false 4 5 := fun t => c6750 h h6 _x3 h27 h22 h14 h29 h20 h19 h10 t h1
  exact c1628 h _x3 h21 h28 h14 h22 h2 h30 h29
theorem c11932 (_x10 : p false 1 5) (_x39 : ¬ p true 3 6) (_x24 : ¬ p true 0 3) (_x20 : p false 4 6) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 2 3 := fun t => c726 h h5 _x4 _x20 _x15 t h3
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : ¬ p true 0 4 := fun t => c37 h t h2 _x29 h7 h1 h0
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h10 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h12 : ¬ p false 1 4 := fun t => c582 h h5 h9 _x18 _x20 t _x10
  have h13 : ¬ p false 1 3 := fun t => c608 h h5 _x4 _x20 _x18 t _x10
  have h14 : ¬ p false 1 6 := fun t => c572 h _x4 h9 h3 _x10 t _x20
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c1181 h _x1 h13 h12 h14 t h6 h10 _x14)
  have h17 : ¬ p true 4 6 := fun t => c795 h h15 _x29 h7 h1 h0 t
  have h18 : ¬ p true 5 6 := fun t => c791 h h15 _x29 h7 h11 h0 t
  have h19 : ¬ p false 3 4 := fun t => c662 h h5 h16 _x15 _x20 t h3
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h19 t)
  have h21 : ¬ p true 2 6 := fun t => c807 h h15 _x29 h20 h0 h1 t
  have h22 : ¬ p true 0 2 := fun t => c41 h t h2 _x29 h20 h0 h1
  exact c1137 h h22 _x24 h8 h4 h21 _x39 h17 h18
theorem c11933 (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x12 : ¬ p false 2 3) (_x20 : p false 4 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c592 h _x5 _x4 _x9 t _x18 _x17
  have h1 : ¬ p false 1 3 := fun t => c614 h _x6 _x5 _x17 t _x9 _x20
  exact c1176 h _x1 h1 _x10 h0 _x2 _x12 _x13 _x14
theorem c11934 (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x5 : p false 0 5) (_x12 : ¬ p false 2 3) (_x20 : p false 4 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 4 := fun t => c11933 h t _x2 _x10 _x12 _x20 _x18 _x4 _x1 _x14 _x17 _x13 _x6 _x5
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1186 h _x1 t h0 _x10 _x2 _x12 _x13 _x14)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c1171 h _x1 h0 _x10 t _x2 _x12 _x13 _x14)
  exact c606 h _x5 _x4 _x20 h2 h1 _x17
theorem c11935 (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : ¬ p true 4 6 := fun t => c795 h _x32 _x29 _x33 _x35 h0 t
  have h4 : ¬ p true 5 6 := fun t => c791 h _x32 _x29 _x33 h1 h0 t
  have h5 : ¬ p true 2 6 := fun t => c861 h _x32 _x31 h0 _x37 _x33 t
  exact c1137 h _x23 _x24 _x25 h2 h5 _x39 h3 h4
theorem c11936 (_x41 : ¬ p true 4 6) (_x32 : ¬ p true 1 6) (_x23 : ¬ p true 0 2) (_x37 : p true 3 4) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x28 : p true 1 2) (_x40 : p true 4 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c1138 h _x23 _x24 _x25 h0 _x32 _x39 _x41 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c1141 h _x23 _x24 _x25 h0 _x32 t _x39 _x41)
  exact c789 h _x29 _x28 h2 h1 _x40 _x37
theorem c11937 (_x39 : ¬ p true 3 6) (_x20 : p false 4 6) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 2 3 := fun t => c726 h h5 _x4 _x20 _x15 t h3
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : ¬ p true 0 4 := fun t => c37 h t h2 _x29 h7 h1 h0
  have h9 : ¬ p true 0 3 := fun t => c11780 h h1 _x18 h2 h7 _x28 t _x27 _x29
  have h10 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p false 1 5 := fun t => c11932 h t _x39 h9 _x20 _x15 _x18 _x4 _x1 _x14 _x27 _x29
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c11934 h t h12 h5 h6 _x20 _x18 _x4 _x1 _x14 h3 h10 h11)
  have h15 : ¬ p false 3 4 := fun t => c662 h h5 h14 _x15 _x20 t h3
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : ¬ p true 0 2 := fun t => c41 h t h2 _x29 h16 h0 h1
  have h18 : ¬ p true 1 6 := fun t => c11935 h t h17 h16 h13 _x39 h8 h9 h7 h1 _x27 _x29
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c11936 h t h18 h17 h16 _x39 h8 h9 _x28 h0 _x29)
  have h20 : ¬ p true 5 6 := fun t => c745 h h13 _x28 h7 h16 h19 t
  have h21 : ¬ p true 2 6 := fun t => c799 h h13 _x29 h7 t h19 h0
  exact c1140 h h17 h9 h8 h4 h18 h21 _x39 h20
theorem c11938 (_x10 : p false 1 5) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x20 : p false 4 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x35 : p true 2 5) (_x3 : p false 0 3) (_x40 : p true 4 5) (_x17 : p false 3 5) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 4 := fun t => c582 h _x5 _x3 _x18 _x20 t _x10
  have h1 : ¬ p false 1 6 := fun t => c572 h _x4 _x3 _x17 _x10 t _x20
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  exact c843 h h3 h2 _x40 _x35 _x33 _x39
theorem c11939 (_x20 : p false 4 6) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 2 3 := fun t => c726 h h8 _x4 _x20 _x15 t h3
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c11937 h t _x20 _x15 _x18 _x4 _x1 _x14 _x28 _x27 _x29)
  have h12 : ¬ p true 4 6 := fun t => c773 h _x29 _x28 h0 h2 t h11
  have h13 : ¬ p true 5 6 := fun t => c761 h _x29 _x28 h5 h2 t h11
  have h14 : ¬ p false 1 5 := fun t => c11938 h t h11 h10 _x20 _x18 _x4 h0 h1 h2 h3 h8
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c11934 h t h14 h8 h9 _x20 _x18 _x4 _x1 _x14 h3 h4 h6)
  have h17 : ¬ p true 2 6 := fun t => c819 h h15 _x29 h11 t h5 h2
  have h18 : ¬ p true 1 6 := fun t => c859 h t h15 h2 h5 h10 h11
  have h19 : ¬ p false 3 4 := fun t => c662 h h8 h16 _x15 _x20 t h3
  have h20 : ¬ p true 3 4 := fun t => c3645 h h15 h2 _x28 h0 t h10 h5 h12 h18 _x29 h13 h17
  exact c16 h h19 h20
theorem c11940 (_x10 : p false 1 5) (_x9 : ¬ p false 1 4) (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 4 5 := fun t => c580 h _x4 _x3 _x18 _x11 _x10 t
  have h1 : ¬ p false 0 2 := fun t => c340 h _x3 t _x15 _x11 _x10 _x17
  have h2 : ¬ p false 3 4 := fun t => c598 h _x6 _x4 t _x17 _x10 _x11
  exact c1482 h h1 _x7 _x12 _x14 _x9 h2 h0 _x20
theorem c11941 (_x12 : ¬ p false 2 3) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 4 6 := fun t => c11939 h t _x15 _x18 _x4 _x1 _x14 h2 _x27 _x29
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c773 h _x29 h2 h1 h0 h4 t
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h9 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h14 : ¬ p true 0 3 := fun t => c11780 h h1 _x18 h6 h13 h2 t _x27 _x29
  have h15 : ¬ p true 0 4 := fun t => c37 h t h6 _x29 h13 h1 h0
  have h16 : ¬ p true 1 6 := fun t => c795 h t _x29 h13 h1 h0 h4
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p false 1 4 := fun t => c592 h h12 _x4 t h17 _x18 h8
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h20 : ¬ p true 5 6 := fun t => c797 h h19 _x29 h13 h1 t h4
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h22 : ¬ p false 1 5 := fun t => c11940 h t h18 h17 _x12 h3 _x15 _x18 _x4 _x14 _x7 h7 h8 h10
  have h23 : p true 1 5 := Classical.byContradiction (fun t => c10 h h22 t)
  have h24 : ¬ p true 2 6 := fun t => c799 h h23 _x29 h13 t h4 h0
  have h25 : p true 0 2 := Classical.byContradiction (fun t => c1140 h t h14 h15 h11 h16 h24 h5 h20)
  have h26 : ¬ p true 3 4 := fun t => c69 h h25 h6 h23 h0 t h13
  have h27 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h26)
  have h28 : ¬ p false 0 2 := fun t => c666 h _x4 t _x15 h21 h8 h27
  have h29 : ¬ p false 1 3 := fun t => c596 h h12 _x4 h27 t h17 h21
  exact c1186 h _x1 h29 h18 h22 h28 _x12 h9 _x14
theorem c11942 (_x10 : p false 1 5) (_x12 : p false 2 3) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h2 : ¬ p false 4 5 := fun t => c724 h h0 _x4 t h1 _x12 _x15
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : ¬ p true 3 6 := fun t => c773 h _x29 h4 _x35 h3 h5 t
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h9 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 1 6 := fun t => c360 h h12 h8 _x12 _x15 t _x10
  have h14 : ¬ p false 1 3 := fun t => c372 h h0 h12 _x10 t _x12 _x15
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c1277 h _x1 _x7 h14 h13 h9 t h2 _x20)
  have h17 : ¬ p true 2 3 := fun t => c795 h h15 _x29 t _x35 h3 h5
  have h18 : ¬ p true 3 5 := fun t => c811 h h15 _x29 t _x35 h10 h5
  have h19 : ¬ p true 0 2 := fun t => c425 h t h7 h15 h5 h3 _x35
  have h20 : ¬ p false 5 6 := fun t => c716 h h12 _x4 h16 _x12 _x15 t
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h22 : ¬ p true 3 4 := fun t => c777 h _x29 h4 _x35 h21 h5 t
  have h23 : ¬ p true 0 4 := fun t => c427 h t h7 h15 h21 _x35 h10
  exact c987 h h19 h23 h11 _x27 h17 h22 h18 h6
theorem c11943 (_x23 : p true 0 2) (_x31 : p true 1 5) (_x12 : p false 2 3) (_x41 : p true 4 6) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x22 : p true 0 1) (_x35 : p true 2 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p true 3 4 := fun t => c41 h _x23 _x22 _x29 t h0 _x35
  have h5 : ¬ p true 5 6 := fun t => c417 h _x23 _x22 _x31 t _x41 h1
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  exact c716 h h3 _x4 h6 _x12 _x15 h7
theorem c11945 (_x21 : p false 5 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x19 : ¬ p false 4 5) (_x12 : p false 2 3) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c716 h _x5 _x4 t _x12 _x15 _x21
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c1272 h _x1 _x7 _x10 t _x13 h0 _x19 _x20)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c1282 h _x1 _x7 t _x10 _x13 h0 _x19 _x20)
  exact c324 h _x5 _x2 _x12 h2 h1 _x21
theorem c11946 (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x42 : p true 5 6) (_x23 : ¬ p true 0 2) (_x39 : ¬ p true 3 6) (_x41 : p true 4 6) (_x22 : p true 0 1) (_x35 : p true 2 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : ¬ p true 2 3 := fun t => c795 h _x32 _x29 t _x35 h0 _x41
  have h4 : ¬ p true 3 5 := fun t => c811 h _x32 _x29 t _x35 h1 _x41
  have h5 : ¬ p true 0 4 := fun t => c427 h t _x22 _x32 _x42 _x35 h1
  exact c987 h _x23 h5 h2 _x27 h3 _x37 h4 _x39
theorem c11947 (_x15 : p false 2 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 4 6 := fun t => c11939 h t _x15 _x18 _x4 _x1 _x14 h2 _x27 _x29
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : ¬ p true 3 6 := fun t => c773 h _x29 h2 h1 h3 h11 t
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c11941 h t _x15 _x18 _x4 _x1 _x14 _x7 _x27 _x29)
  have h14 : ¬ p false 4 5 := fun t => c724 h h7 _x4 t h4 h13 _x15
  have h15 : ¬ p false 1 5 := fun t => c11942 h t h13 h10 _x15 _x4 _x1 h1 _x7 _x27 _x29
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : ¬ p true 0 2 := fun t => c11943 h t h16 h13 h11 _x15 _x4 h0 h1 _x27 _x29
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h19 : ¬ p false 5 6 := fun t => c11945 h t h18 h15 h14 h13 h10 _x15 _x4 _x1 _x7 h5 h9
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h21 : ¬ p true 3 4 := fun t => c777 h _x29 h2 h1 h20 h11 t
  have h22 : ¬ p true 2 3 := fun t => c793 h h16 _x29 t h6 h11 h20
  have h23 : ¬ p true 0 4 := fun t => c389 h t h0 h2 h1 h20 h11
  have h24 : ¬ p true 3 5 := fun t => c765 h _x29 h2 h6 h11 h20 t
  exact c987 h h17 h23 h8 _x27 h22 h21 h24 h12
theorem c11948 (_x10 : p false 1 5) (_x12 : ¬ p false 2 3) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 4 := fun t => c582 h _x5 _x3 _x18 _x20 t _x10
  have h1 : ¬ p false 1 3 := fun t => c608 h _x5 _x4 _x20 _x18 t _x10
  have h2 : ¬ p false 1 6 := fun t => c572 h _x4 _x3 _x17 _x10 t _x20
  exact c1177 h _x1 h1 h0 h2 _x12 _x13 _x14 _x15
theorem c11949 (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x12 : ¬ p false 2 3) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c1167 h _x1 t _x10 _x11 _x12 _x13 _x14 _x15)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1172 h _x1 t _x10 _x11 _x12 _x13 _x14 _x15)
  exact c614 h _x6 _x5 _x17 h1 h0 _x20
theorem c11950 (_x12 : ¬ p false 2 3) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 5 := fun t => c11948 h t _x12 _x20 _x15 _x18 _x4 _x1 _x14 _x3 _x17 _x13 _x5
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11949 h t h0 _x12 _x20 _x15 _x1 _x14 _x17 _x13 _x6 _x5)
  have h2 : ¬ p false 1 4 := fun t => c592 h _x5 _x4 t h1 _x18 _x17
  have h3 : ¬ p false 1 3 := fun t => c606 h _x5 _x4 _x20 h1 t _x17
  exact c1182 h _x1 h3 h2 h0 _x12 _x13 _x14 _x15
theorem c11951 (_x10 : p false 1 5) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c11950 h t _x20 _x15 _x18 _x4 _x1 _x14 h5 h4 h3 h2 h1)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h12 : ¬ p false 1 4 := fun t => c582 h h1 h5 _x18 _x20 t _x10
  have h13 : ¬ p false 1 3 := fun t => c608 h h1 _x4 _x20 _x18 t _x10
  have h14 : ¬ p false 1 6 := fun t => c572 h _x4 h5 h4 _x10 t _x20
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c1178 h _x1 h13 h12 h14 t h3 _x14 _x15)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h18 : ¬ p true 3 6 := fun t => c821 h h15 _x29 t h7 h9 h10
  have h19 : ¬ p false 5 6 := fun t => c628 h _x4 h16 h6 h4 t _x20
  have h20 : ¬ p true 3 4 := fun t => c807 h h17 _x29 t h10 h9 h7
  have h21 : ¬ p true 3 5 := fun t => c815 h h17 _x29 t h10 h11 h7
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h23 : ¬ p true 2 3 := fun t => c801 h h15 _x29 t h7 h22 h10
  exact c3464 h h8 h15 h10 h23 h18 h20 h21 h22 h17 h11 h7 h9
theorem c11952 (_x11 : ¬ p false 1 6) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c1173 h _x1 t _x10 _x11 _x2 _x13 _x14 _x15)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c1168 h _x1 t _x10 _x11 _x2 _x13 _x14 _x15)
  exact c614 h _x6 _x5 _x17 h0 h1 _x20
theorem c11953 (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11952 h t _x2 _x10 _x20 _x15 _x1 _x14 _x17 _x13 _x6 _x5)
  have h1 : ¬ p false 1 4 := fun t => c592 h _x5 _x4 t h0 _x18 _x17
  have h2 : ¬ p false 1 3 := fun t => c606 h _x5 _x4 _x20 h0 t _x17
  exact c1183 h _x1 h2 h1 _x10 _x2 _x13 _x14 _x15
theorem c11954 (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 0 4 := fun t => c415 h t _x22 _x31 _x42 _x36 h0
  have h2 : ¬ p true 3 4 := fun t => c805 h _x31 _x29 t h0 _x36 _x42
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h4 : ¬ p true 3 6 := fun t => c819 h _x31 _x29 t _x36 h0 h3
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : ¬ p true 0 2 := fun t => c429 h t _x22 _x32 _x42 h3 h0
  have h7 : ¬ p true 2 3 := fun t => c791 h _x32 _x29 t h0 h3 _x42
  exact c3072 h h5 h1 h6 h2 h7 h4 _x31 _x38 _x36 h3 h0
theorem c11955 (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c11950 h t _x20 _x15 _x18 _x4 _x1 _x14 h2 h4 h5 h7 h9)
  have h11 : ¬ p false 1 5 := fun t => c11951 h t _x20 _x15 _x18 _x4 _x1 _x14 _x27 _x29
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h13 : ¬ p true 3 6 := fun t => c819 h h12 _x29 t h0 h6 h3
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c11953 h t h11 _x20 _x15 _x18 _x4 _x1 _x14 h4 h5 h7 h9)
  have h15 : ¬ p false 5 6 := fun t => c628 h _x4 h14 h10 h4 t _x20
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : ¬ p true 3 5 := fun t => c8592 h t h3 _x18 h0 _x4 h6 h16 h10 _x29
  have h18 : ¬ p true 3 4 := fun t => c805 h h12 _x29 t h6 h0 h16
  have h19 : ¬ p true 0 4 := fun t => c415 h t h1 h12 h16 h0 h6
  have h20 : ¬ p true 1 6 := fun t => c11954 h t h17 h16 h12 h0 h1 _x27 _x29
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h22 : ¬ p false 1 4 := fun t => c592 h h9 _x4 t h21 _x18 h4
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h h22 t)
  have h24 : ¬ p true 0 2 := fun t => c401 h t h1 h23 h3 h16 h0
  have h25 : ¬ p true 2 3 := fun t => c801 h h23 _x29 t h0 h16 h3
  exact c3072 h h8 h19 h24 h18 h25 h13 h12 h17 h0 h3 h6
theorem c11956 (_x12 : ¬ p false 2 3) (_x10 : p false 1 5) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 1 4 := fun t => c590 h h1 _x4 t _x10 h0 _x18
  have h3 : ¬ p false 2 6 := fun t => c11947 h t _x18 _x4 _x1 _x14 _x7 _x27 _x29
  have h4 : ¬ p false 4 6 := fun t => c11955 h t h3 _x18 _x4 _x1 _x14 _x27 _x29
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h9 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c11844 h _x12 h3 h4 h2 _x10 _x14 h6 _x18 _x4 h5 t _x7 h8 _x29)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11574 h t _x18 h3 _x4 _x12 h2 _x14 _x1 h10 h9 h1)
  exact c580 h _x4 h7 _x18 h11 _x10 h10
theorem c11957 (_x23 : p true 0 2) (_x10 : p false 1 5) (_x41 : p true 4 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x22 : p true 0 1) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p true 3 4 := fun t => c41 h _x23 _x22 _x29 t _x40 _x35
  have h3 : ¬ p true 1 6 := fun t => c425 h _x23 _x22 t _x41 _x40 _x35
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  exact c600 h h1 _x4 h4 _x18 h5 _x10
theorem c11958 (_x10 : p false 1 5) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h2 : ¬ p false 2 6 := fun t => c11947 h t _x18 _x4 _x1 _x14 _x7 _x27 _x29
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : ¬ p false 4 6 := fun t => c11955 h t h2 _x18 _x4 _x1 _x14 _x27 _x29
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : ¬ p true 3 5 := fun t => c785 h _x29 h0 h3 h5 h1 t
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p true 3 6 := fun t => c773 h _x29 h0 h7 h1 h5 t
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c11956 h t _x10 _x18 _x4 _x1 _x14 _x7 _x27 _x29)
  have h14 : ¬ p true 0 2 := fun t => c11957 h t _x10 h5 _x18 _x4 h9 h7 h1 _x29
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h16 : ¬ p true 3 4 := fun t => c11070 h h7 h1 _x18 t h5 h15 h13 h3 _x29
  have h17 : ¬ p false 1 6 := fun t => c326 h h11 h15 h13 h10 _x10 t
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : ¬ p true 0 4 := fun t => c421 h t h9 h18 h3 h7 h1
  have h20 : ¬ p true 2 3 := fun t => c795 h h18 _x29 t h7 h1 h5
  exact c987 h h14 h19 h12 _x27 h20 h16 h6 h8
theorem c11959 (_x18 : p false 3 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : ¬ p false 2 6 := fun t => c11947 h t _x18 _x4 _x1 _x14 _x7 _x27 _x29
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : ¬ p false 4 6 := fun t => c11955 h t h6 _x18 _x4 _x1 _x14 _x27 _x29
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p true 3 6 := fun t => c773 h _x29 h2 h1 h3 h9 t
  have h11 : ¬ p true 3 5 := fun t => c785 h _x29 h2 h7 h9 h3 t
  have h12 : ¬ p false 1 5 := fun t => c11958 h t _x18 _x4 _x1 _x14 _x7 _x27 _x29
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : ¬ p true 0 4 := fun t => c409 h t h0 h13 h1 h7 h9
  have h15 : ¬ p true 3 4 := fun t => c809 h h13 _x29 t h9 h7 h1
  have h16 : ¬ p true 0 2 := fun t => c413 h t h0 h13 h3 h9 h7
  have h17 : ¬ p true 2 3 := fun t => c799 h h13 _x29 t h7 h9 h3
  exact c3072 h h5 h14 h16 h15 h17 h10 h13 h11 h7 h3 h4
theorem c11960 (_x10 : p false 1 5) (_x20 : p false 4 6) (_x39 : p true 3 6) (_x4 : p false 0 4) (_x35 : p true 2 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 1 4 := fun t => c570 h h3 h0 h2 _x10 t _x20
  have h7 : ¬ p false 1 6 := fun t => c572 h _x4 h0 h2 _x10 t _x20
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h10 : ¬ p true 2 6 := fun t => c821 h h8 _x29 _x39 t _x35 h1
  have h11 : ¬ p true 2 3 := fun t => c843 h h9 h8 h1 _x35 t _x39
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  exact c726 h h5 _x4 _x20 h12 h13 h2
theorem c11961 (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 3 6 := fun t => c11959 h t _x4 _x1 _x14 _x7 _x27 _x29
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 4 6 := fun t => c773 h _x29 h1 h0 h3 t h10
  have h12 : ¬ p true 5 6 := fun t => c761 h _x29 h1 h6 h3 t h10
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h15 : ¬ p false 1 5 := fun t => c11960 h t h13 h10 _x4 h0 _x27 _x29
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : ¬ p true 2 6 := fun t => c819 h h16 _x29 h10 t h6 h3
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h19 : ¬ p false 2 3 := fun t => c726 h h8 _x4 h13 h18 t h4
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h21 : ¬ p true 1 6 := fun t => c859 h t h16 h3 h6 h20 h10
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : ¬ p true 3 4 := fun t => c3645 h h16 h3 h1 h0 t h20 h6 h11 h21 _x29 h12 h17
  have h24 : ¬ p false 1 3 := fun t => c606 h h8 _x4 h13 h22 t h4
  have h25 : ¬ p false 1 4 := fun t => c576 h _x4 h2 h4 h14 h22 t
  have h26 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h23)
  have h27 : p false 0 2 := Classical.byContradiction (fun t => c1186 h _x1 h24 h25 h15 t h19 h5 _x14)
  exact c662 h h8 h27 h18 h13 h26 h4
theorem c11962 (_x23 : p true 0 2) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x22 : p true 0 1) (_x35 : p true 2 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : ¬ p true 3 4 := fun t => c41 h _x23 _x22 _x29 t h0 _x35
  have h2 : ¬ p true 4 6 := fun t => c425 h _x23 _x22 _x32 t h0 _x35
  exact c10025 h _x33 _x24 _x36 _x27 h1 _x42 _x23 h2 _x29
theorem c11963 (_x15 : p false 2 6) (_x10 : p false 1 5) (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : ¬ p true 2 3 := fun t => c37 h h2 h1 _x29 t _x35 h0
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 0 3 := fun t => c109 h h2 t _x29 h5 _x35 h0
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h9 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 1 6 := fun t => c360 h h13 h7 h4 _x15 t _x10
  have h15 : ¬ p false 1 3 := fun t => c372 h h11 h13 _x10 t h4 _x15
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h17 : ¬ p true 2 6 := fun t => c421 h h2 h1 h16 t _x35 h0
  have h18 : ¬ p true 5 6 := fun t => c427 h h2 h1 h16 t _x35 h10
  have h19 : ¬ p true 0 2 := fun t => c11962 h t h18 h17 h16 h3 h6 h1 _x35 _x27 _x29
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h19)
  have h21 : ¬ p false 4 5 := fun t => c11645 h _x18 _x15 _x1 h7 h20 _x7 t h8 h9 h13
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c11821 h _x10 _x15 h4 _x1 t _x4 h20 h21 _x7 h8 h9 h11 h13)
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c1279 h _x1 _x7 h15 h14 _x4 h9 h21 t)
  exact c662 h h13 h20 _x15 h23 h22 h8
theorem c11964 (_x10 : p false 1 5) (_x18 : p false 3 6) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 0 4 := fun t => c11961 h t _x1 _x14 _x7 _x27 _x29
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : ¬ p true 2 3 := fun t => c37 h h4 h2 _x29 t h1 h0
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 2 6 := fun t => c11963 h t _x10 _x18 h3 _x1 h1 _x7 _x27 _x29
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p true 1 6 := fun t => c421 h h4 h2 t h12 h1 h0
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p false 0 2 := fun t => c328 h h10 t h6 _x18 h14 _x10
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : ¬ p true 3 4 := fun t => c41 h h16 h2 _x29 t h0 h1
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h19 : ¬ p false 4 6 := fun t => c568 h h10 h7 h18 t h14 _x10
  have h20 : ¬ p false 4 5 := fun t => c566 h h8 h7 h18 t _x10 h14
  have h21 : ¬ p false 1 4 := fun t => c612 h h8 h10 _x10 t h18 _x18
  exact c1474 h h15 _x7 _x14 h11 h3 h21 h20 h19
theorem c11965 (_x11 : ¬ p false 1 6) (_x20 : p false 4 6) (_x15 : p false 2 6) (_x10 : ¬ p false 1 5) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h6 : ¬ p true 2 3 := fun t => c37 h h5 h4 _x29 t _x35 h3
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p false 4 5 := fun t => c678 h h2 h0 h7 _x15 _x20 t
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 0 3 := fun t => c109 h h5 t _x29 h9 _x35 h3
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h12 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c1276 h _x1 _x7 _x10 _x11 _x4 h12 t h8)
  have h16 : ¬ p true 2 6 := fun t => c421 h h5 h4 h14 t _x35 h3
  have h17 : ¬ p true 5 6 := fun t => c427 h h5 h4 h14 t _x35 h13
  have h18 : ¬ p false 0 2 := fun t => c662 h h2 t _x15 _x20 h15 h11
  have h19 : ¬ p true 0 2 := fun t => c11962 h t h17 h16 h14 h6 h10 h4 _x35 _x27 _x29
  exact c2 h h18 h19
end A5.SevenCert
