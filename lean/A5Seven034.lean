import A5Seven033
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c7702 (_x21 : p false 5 6) (_x11 : p false 1 6) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c7663 h t _x21 _x11 _x19 _x4 _x5 _x3 _x29 _x9 _x17
  exact c7664 h _x2 h0 _x21 _x11 _x19 _x5 _x3 _x29 _x9 _x17
theorem c7703 (_x11 : p false 1 6) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c7701 h t _x40 _x5 _x3 _x28 _x29 _x9 _x17
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c7693 h t _x40 _x5 _x3 _x28 _x29 _x9 _x17)
  have h3 : ¬ p true 0 5 := fun t => c7678 h t _x40 _x5 _x3 _x28 _x29 _x9 _x17
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p true 0 4 := fun t => c7662 h t _x5 _x3 _x28 _x29 _x9 _x17
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h8 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : ¬ p false 1 2 := fun t => c500 h h10 _x5 h4 h9 t _x11
  have h14 : ¬ p false 1 5 := fun t => c446 h h10 h1 h9 h4 t _x11
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : ¬ p false 2 6 := fun t => c7670 h _x11 h14 t h1 h4 _x5 _x3 _x29 _x9 _x17
  have h17 : ¬ p true 0 6 := fun t => c363 h t h7 h12 h15 _x28 h2
  have h18 : ¬ p false 5 6 := fun t => c7702 h t _x11 h1 h4 h6 _x5 _x3 _x29 _x9 _x17
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h20 : ¬ p true 0 1 := fun t => c273 h h7 t _x28 h2 h19 h12
  have h21 : ¬ p true 3 4 := fun t => c787 h h11 _x28 h2 h19 h12 t
  have h22 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h20)
  have h23 : p true 4 6 := Classical.byContradiction (fun t => c1047 h h20 h0 h3 h17 h8 h21 _x40 t)
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h21)
  have h25 : ¬ p false 3 6 := fun t => c184 h h1 h22 _x11 t h24 h9
  have h26 : ¬ p true 2 5 := fun t => c813 h h11 _x29 h12 t h2 h23
  have h27 : ¬ p false 1 3 := fun t => c620 h h10 _x5 h4 h24 t _x11
  have h28 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h26)
  have h29 : p false 4 6 := Classical.byContradiction (fun t => c1362 h h13 h27 _x9 h14 h16 h25 t h18)
  exact c424 h h1 h22 _x11 h29 h4 h28
theorem c7704 (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x14 : p false 2 5) (_x16 : p false 3 4) (_x1 : p false 0 1) (_x11 : ¬ p false 1 6) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : ¬ p false 3 6 := fun t => c732 h h1 _x5 _x14 h0 _x16 t
  have h3 : ¬ p false 2 3 := fun t => c730 h h1 _x5 _x14 t _x16 _x20
  have h4 : ¬ p false 1 5 := fun t => c406 h h1 _x1 t _x14 h0 _x20
  exact c1214 h _x7 _x9 h4 _x11 _x3 h3 _x17 h2
theorem c7705 (_x7 : ¬ p false 1 2) (_x14 : p false 2 5) (_x21 : ¬ p false 5 6) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c7693 h t _x40 _x5 _x3 _x28 _x29 _x9 _x17)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : ¬ p true 3 4 := fun t => c787 h h2 _x28 h0 h3 h1 t
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : ¬ p true 0 1 := fun t => c273 h h6 t _x28 h0 h3 h1
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h10 : ¬ p false 1 3 := fun t => c38 h _x5 h8 t h5 h9 _x14
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h12 : ¬ p false 3 6 := fun t => c732 h h11 _x5 _x14 h9 h5 t
  have h13 : ¬ p false 1 6 := fun t => c7703 h t _x40 _x5 _x3 _x28 _x29 _x9 _x17
  have h14 : ¬ p true 0 2 := fun t => c7701 h t _x40 _x5 _x3 _x28 _x29 _x9 _x17
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h17 : ¬ p false 4 6 := fun t => c7704 h t _x7 _x14 h5 h8 h13 _x5 _x3 _x29 _x9 _x17
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h19 : ¬ p true 2 3 := fun t => c749 h h2 _x28 t h1 h3 h18
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h21 : ¬ p false 2 6 := fun t => c740 h h11 _x5 h16 h5 h20 t
  have h22 : ¬ p false 1 5 := fun t => c68 h h15 h8 t h16 h5 h20
  exact c1362 h _x7 h10 _x9 h22 h21 h12 h17 _x21
theorem c7706 (_x14 : p false 2 5) (_x21 : ¬ p false 5 6) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c7693 h t _x40 _x5 _x3 _x28 _x29 _x9 _x17)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : ¬ p true 3 4 := fun t => c787 h h2 _x28 h0 h3 h1 t
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : ¬ p true 0 1 := fun t => c273 h h6 t _x28 h0 h3 h1
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : ¬ p false 1 6 := fun t => c7703 h t _x40 _x5 _x3 _x28 _x29 _x9 _x17
  have h10 : ¬ p true 0 2 := fun t => c7701 h t _x40 _x5 _x3 _x28 _x29 _x9 _x17
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h15 : ¬ p false 1 3 := fun t => c38 h _x5 h8 t h5 h13 _x14
  have h16 : p false 1 2 := Classical.byContradiction (fun t => c7705 h t _x14 _x21 _x40 _x5 _x3 _x28 _x29 _x9 _x17)
  have h17 : ¬ p false 2 3 := fun t => c22 h _x5 h8 h16 t h5 h12
  have h18 : ¬ p false 4 6 := fun t => c386 h h14 h8 h16 _x14 h12 t
  have h19 : ¬ p false 2 6 := fun t => c7688 h h17 h11 t h12 _x5 _x3 _x28 _x29 _x9 _x17
  exact c1727 h _x3 h15 h17 _x17 h9 h19 h18 _x21
theorem c7707 (_x21 : ¬ p false 5 6) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c7703 h t _x40 _x5 _x3 _x28 _x29 _x9 _x17
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h2 : ¬ p true 0 2 := fun t => c7701 h t _x40 _x5 _x3 _x28 _x29 _x9 _x17
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c7693 h t _x40 _x5 _x3 _x28 _x29 _x9 _x17)
  have h4 : ¬ p true 0 5 := fun t => c7678 h t _x40 _x5 _x3 _x28 _x29 _x9 _x17
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h10 : ¬ p true 0 1 := fun t => c273 h h5 t _x28 h3 h9 h8
  have h11 : ¬ p true 3 4 := fun t => c787 h h7 _x28 h3 h9 h8 t
  have h12 : ¬ p false 2 5 := fun t => c7706 h t _x21 _x40 _x5 _x3 _x28 _x29 _x9 _x17
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c3551 h h4 h2 h10 _x40 t h11 h1 h8 h6 h13 _x28)
  exact c813 h h7 _x29 h8 h13 h3 h14
theorem c7708 (_x35 : p true 2 5) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x36 : p true 2 6) (_x26 : ¬ p true 0 5) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 6 := fun t => c365 h t _x24 _x38 _x35 _x28 _x32
  have h1 : ¬ p true 0 1 := fun t => c301 h _x24 t _x32 _x36 _x35 _x38
  have h2 : ¬ p true 3 4 := fun t => c839 h _x32 _x30 t _x38 _x35 _x36
  have h3 : ¬ p true 4 6 := fun t => c813 h _x30 _x29 _x38 _x35 _x36 t
  exact c1047 h h1 _x23 _x26 h0 _x34 h2 _x40 h3
theorem c7709 (_x1 : p false 0 1) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x11 : ¬ p false 1 6) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : ¬ p false 1 2 := fun t => c382 h h1 _x1 t h0 _x19 _x21
  exact c7704 h _x20 h2 _x14 _x16 _x1 _x11 _x5 _x3 _x29 _x9 _x17
theorem c7710 (_x16 : p false 3 4) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x11 : ¬ p false 1 6) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : ¬ p false 2 3 := fun t => c622 h h1 _x2 t _x16 _x19 _x21
  have h3 : ¬ p false 3 6 := fun t => c636 h _x5 _x2 h0 _x16 t _x21
  have h4 : ¬ p false 0 1 := fun t => c7709 h t _x16 _x20 _x14 _x21 _x11 _x19 _x5 _x3 _x29 _x9 _x17
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c1219 h h4 _x9 t _x11 _x3 h2 _x17 h3)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c1229 h h4 t _x9 _x11 _x3 h2 _x17 h3)
  exact c474 h h1 _x4 h0 h6 h5 _x21
theorem c7711 (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x16 : ¬ p false 3 4) (_x11 : ¬ p false 1 6) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c1221 h _x1 _x9 _x10 _x11 _x3 t _x16 _x17)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c1218 h _x1 _x9 _x10 _x11 _x3 _x16 _x17 t)
  exact c738 h h1 _x5 _x19 h0 h2 h3
theorem c7712 (_x1 : ¬ p false 0 1) (_x16 : ¬ p false 3 4) (_x21 : p false 5 6) (_x11 : ¬ p false 1 6) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c7711 h t _x1 _x16 _x11 _x19 _x5 _x3 _x29 _x9 _x17)
  have h3 : ¬ p false 1 2 := fun t => c474 h h1 _x4 h0 t h2 _x21
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c1231 h _x1 h3 _x9 _x11 _x3 t _x16 _x17)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c1228 h _x1 h3 _x9 _x11 _x3 _x16 _x17 t)
  exact c738 h h1 _x5 _x19 h0 h4 h5
theorem c7713 (_x20 : p false 4 6) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x11 : ¬ p false 1 6) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : ¬ p false 3 4 := fun t => c7710 h t _x20 _x14 _x21 _x11 _x2 _x19 _x4 _x5 _x3 _x29 _x9 _x17
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c7712 h t h2 _x21 _x11 _x19 _x4 _x5 _x3 _x29 _x9 _x17)
  have h4 : ¬ p false 1 2 := fun t => c382 h h1 h3 t h0 _x19 _x21
  have h5 : ¬ p false 1 5 := fun t => c416 h _x2 h3 t _x21 _x20 h0
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c1216 h h4 _x9 h5 _x11 _x3 t h2 _x17)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c1213 h h4 _x9 h5 _x11 _x3 h2 _x17 t)
  exact c738 h h1 _x5 _x19 h0 h6 h7
theorem c7714 (_x37 : p true 3 4) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x23 : ¬ p true 0 2) (_x36 : p true 2 6) (_x40 : ¬ p true 4 5) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x28 : p true 1 2) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 5 6 := fun t => c787 h _x30 _x28 _x36 t _x38 _x37
  have h1 : ¬ p true 0 6 := fun t => c243 h t _x24 _x37 _x30 _x28 _x36
  have h2 : ¬ p true 0 1 := fun t => c153 h _x24 t _x28 _x36 _x41 _x37
  have h3 : ¬ p true 1 5 := fun t => c783 h t _x28 _x36 _x41 _x37 _x38
  exact c1099 h h2 _x23 _x25 h1 h3 _x35 _x40 h0
theorem c7715 (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c7662 h t _x5 _x3 _x28 _x29 _x9 _x17
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p true 0 5 := fun t => c7678 h t _x40 _x5 _x3 _x28 _x29 _x9 _x17
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c7693 h t _x40 _x5 _x3 _x28 _x29 _x9 _x17)
  have h10 : ¬ p true 0 2 := fun t => c7701 h t _x40 _x5 _x3 _x28 _x29 _x9 _x17
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : ¬ p false 1 6 := fun t => c7703 h t _x40 _x5 _x3 _x28 _x29 _x9 _x17
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c7707 h t _x40 _x5 _x3 _x28 _x29 _x9 _x17)
  have h15 : ¬ p true 2 5 := fun t => c7708 h t h13 h10 h9 h8 _x40 h2 h3 _x28 _x29 h5 h6
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 4 6 := fun t => c7713 h t h16 h14 h12 h11 h7 h1 _x5 _x3 _x29 _x9 _x17
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h19 : ¬ p true 3 4 := fun t => c7714 h t h18 h15 h10 h9 _x40 h0 h2 _x28 h5 h6
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h19)
  have h21 : ¬ p false 2 3 := fun t => c622 h h4 h11 t h20 h7 h14
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h23 : ¬ p true 1 5 := fun t => c847 h t h5 h18 h9 h22 h6
  have h24 : ¬ p true 5 6 := fun t => c749 h h5 _x28 h22 h6 t h18
  exact c3821 h h2 h23 h9 _x40 h22 h5 _x29 h13 h18 h24 h15 _x28
theorem c7716 (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 6 := fun t => c785 h _x29 _x28 t _x41 _x40 _x38
  have h1 : ¬ p true 0 6 := fun t => c575 h t _x24 _x38 _x40 _x30 _x32
  have h2 : ¬ p true 0 5 := fun t => c559 h t _x24 _x29 _x32 _x41 _x40
  have h3 : ¬ p true 2 3 := fun t => c747 h _x32 _x28 t _x38 _x40 _x41
  have h4 : ¬ p true 0 1 := fun t => c545 h _x24 t _x32 _x41 _x40 _x38
  exact c942 h h4 _x25 h2 h1 h3 _x34 _x35 h0
theorem c7717 (_x35 : ¬ p true 2 5) (_x41 : p true 4 6) (_x16 : p false 3 4) (_x40 : p true 4 5) (_x25 : ¬ p true 0 4) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 6 := fun t => c785 h _x29 _x28 t _x41 _x40 _x38
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h4 : ¬ p false 3 6 := fun t => c732 h _x6 _x5 h3 _x13 _x16 t
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p true 1 6 := fun t => c7716 h t _x35 _x41 _x40 _x25 _x24 _x34 _x28 _x29 _x30 _x38
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p false 1 5 := fun t => c480 h _x5 h2 _x13 h1 h7 t
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h10 : ¬ p true 0 6 := fun t => c571 h t _x24 _x38 h9 _x30 _x41
  have h11 : ¬ p true 2 3 := fun t => c751 h h9 _x28 t h5 _x41 _x40
  have h12 : ¬ p true 0 1 := fun t => c533 h _x24 t h9 _x40 _x41 h5
  have h13 : ¬ p true 0 5 := fun t => c583 h t _x24 h5 _x41 _x30 h9
  exact c942 h h12 _x25 h13 h10 h11 _x34 _x35 h0
theorem c7718 (_x41 : p true 4 6) (_x16 : p false 3 4) (_x40 : p true 4 5) (_x25 : ¬ p true 0 4) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 0 2 := fun t => c77 h _x24 t _x28 _x30 _x40 h0
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : ¬ p true 2 6 := fun t => c785 h _x29 _x28 t _x41 _x40 h0
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c7717 h t _x41 _x16 _x40 _x25 _x5 _x24 _x34 _x28 _x13 h4 _x29 _x30 h0)
  have h8 : ¬ p true 3 6 := fun t => c769 h _x30 _x28 h7 h0 t _x41
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c636 h _x5 h2 _x13 _x16 h9 t
  have h11 : ¬ p false 2 5 := fun t => c720 h _x5 h3 _x16 h9 h6 t
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h13 : ¬ p true 0 1 := fun t => c525 h _x24 t _x30 _x41 h12 h0
  have h14 : ¬ p true 2 3 := fun t => c749 h _x30 _x28 t h0 h12 _x41
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h17 : ¬ p false 1 6 := fun t => c184 h h2 h15 t h9 _x16 _x13
  have h18 : ¬ p false 1 3 := fun t => c158 h h4 h15 t _x16 _x13 h6
  have h19 : ¬ p false 1 2 := fun t => c146 h h4 h15 t _x13 _x16 h9
  exact c3574 h h9 _x17 h11 h10 h18 h16 h17 _x13 h19 h4 _x5 h15
theorem c7719 (_x1 : p false 0 1) (_x12 : p false 2 3) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x16 : p false 3 4) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) : False := by
  have h0 : ¬ p false 2 5 := fun t => c730 h _x6 _x5 t _x12 _x16 _x20
  have h1 : ¬ p false 4 5 := fun t => c740 h _x6 _x5 t _x16 _x12 _x15
  have h2 : ¬ p false 1 3 := fun t => c158 h _x6 _x1 t _x16 _x13 _x15
  have h3 : ¬ p false 1 2 := fun t => c142 h _x6 _x1 t _x12 _x16 _x20
  exact c3754 h _x12 h1 h0 _x16 _x9 h2 _x20 _x15 h3 _x5 _x4 _x2 _x1
theorem c7720 (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x16 : p false 3 4) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c1322 h _x1 _x7 _x9 t _x14 _x17 _x19 _x21)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c1332 h _x1 _x7 t _x9 _x14 _x17 _x19 _x21)
  exact c214 h h1 _x2 h0 _x16 h3 h2
theorem c7721 (_x12 : p false 2 3) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x16 : p false 3 4) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : ¬ p false 4 5 := fun t => c740 h h1 _x5 t _x16 _x12 _x15
  have h4 : ¬ p false 5 6 := fun t => c716 h _x5 _x4 _x16 _x12 _x15 t
  have h5 : ¬ p false 2 5 := fun t => c730 h h1 _x5 t _x12 _x16 _x20
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h7 : ¬ p false 0 1 := fun t => c7719 h t _x12 _x15 _x20 _x16 _x2 _x4 _x5 h0 h1 _x9
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h9 : ¬ p true 3 6 := fun t => c521 h _x24 h8 h2 _x40 h6 t
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7720 h t h7 h5 h4 h3 _x16 _x2 _x29 _x9 _x17)
  have h12 : ¬ p false 1 3 := fun t => c258 h h1 _x4 _x16 t h11 _x15
  have h13 : ¬ p false 1 6 := fun t => c198 h _x4 _x2 h11 t h10 _x16
  exact c5730 h h5 h4 h12 h7 _x9 h1 _x15 h13 h0 h3 _x16
theorem c7722 (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x1 : p false 0 1) (_x19 : ¬ p false 4 5) (_x12 : ¬ p false 2 3) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c158 h _x6 _x1 t _x16 _x13 _x15
  have h1 : ¬ p false 3 6 := fun t => c146 h _x6 _x1 _x7 _x13 _x16 t
  have h2 : ¬ p false 5 6 := fun t => c384 h _x5 _x1 _x7 _x13 _x20 t
  have h3 : ¬ p false 1 5 := fun t => c488 h _x5 _x4 _x20 _x15 _x7 t
  exact c1677 h _x3 h0 _x12 h1 h3 _x14 _x19 h2
theorem c7723 (_x21 : ¬ p false 5 6) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x8 : ¬ p false 1 3) (_x1 : p false 0 1) (_x19 : ¬ p false 4 5) (_x33 : p true 2 3) (_x16 : p false 3 4) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c1312 h _x7 _x8 _x9 t _x14 _x17 _x19 _x21)
  have h3 : ¬ p true 3 6 := fun t => c753 h h0 _x28 _x33 t h1 _x40
  have h4 : ¬ p false 3 6 := fun t => c184 h _x2 _x1 h2 t _x16 _x13
  exact c18 h h4 h3
theorem c7724 (_x39 : p true 3 6) (_x22 : ¬ p true 0 1) (_x26 : ¬ p true 0 5) (_x33 : p true 2 3) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x41 : ¬ p true 4 6) (_x23 : ¬ p true 0 2) (_x40 : p true 4 5) (_x25 : ¬ p true 0 4) (_x28 : p true 1 2) (_x30 : p true 1 4) : False := by
  have h0 : ¬ p true 1 6 := fun t => c843 h t _x30 _x40 _x35 _x33 _x39
  have h1 : ¬ p true 5 6 := fun t => c753 h _x30 _x28 _x33 _x39 t _x40
  exact c1149 h _x22 _x23 _x25 _x26 h0 _x36 _x41 h1
theorem c7725 (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x16 : p false 3 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h2 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p true 0 4 := fun t => c7662 h t _x5 _x3 _x28 _x29 _x9 _x17
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c7715 h t _x5 _x3 _x28 _x29 _x9 _x17)
  have h6 : ¬ p true 4 6 := fun t => c7718 h t _x16 h5 h4 _x5 h3 h2 _x28 h1 _x29 h0 _x17
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p true 0 2 := fun t => c77 h h3 t _x28 h0 h5 h8
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h14 : ¬ p false 2 3 := fun t => c7721 h t h13 h7 _x16 h10 h5 h11 _x5 h3 _x29 _x9 _x17
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h16 : ¬ p false 4 5 := fun t => c7688 h h14 h10 h13 t _x5 _x3 _x28 _x29 _x9 _x17
  have h17 : ¬ p true 0 5 := fun t => c115 h t h3 h15 _x28 h0 h5
  have h18 : ¬ p true 0 1 := fun t => c55 h h3 t h0 h5 _x35 h15
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h18)
  have h20 : ¬ p false 1 3 := fun t => c158 h h12 h19 t _x16 h1 h13
  have h21 : ¬ p true 3 6 := fun t => c7724 h t h18 h17 h15 _x36 _x35 h6 h9 h5 h4 _x28 h0
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h21)
  have h23 : ¬ p false 5 6 := fun t => c636 h _x5 h10 h1 _x16 h22 t
  have h24 : ¬ p false 2 5 := fun t => c720 h _x5 h11 _x16 h22 h13 t
  have h25 : ¬ p false 1 6 := fun t => c184 h h10 h19 t h22 _x16 h1
  have h26 : ¬ p false 1 2 := fun t => c146 h h12 h19 t h1 _x16 h22
  exact c1312 h h26 h20 _x9 h25 h24 _x17 h16 h23
theorem c7726 (_x36 : p true 2 6) (_x20 : p false 4 6) (_x16 : p false 3 4) (_x40 : p true 4 5) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 0 2 := fun t => c77 h _x24 t _x28 h0 _x40 h1
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : ¬ p true 3 6 := fun t => c781 h h0 _x28 _x36 t h1 _x40
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c636 h _x5 h3 h4 _x16 h7 t
  have h9 : ¬ p false 2 5 := fun t => c732 h h5 _x5 t h4 _x16 h7
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h11 : ¬ p true 2 3 := fun t => c801 h h0 _x29 t _x36 h10 _x40
  have h12 : ¬ p true 0 1 := fun t => c273 h _x24 t _x28 _x36 h10 h1
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h15 : ¬ p false 4 5 := fun t => c630 h _x5 h3 h13 h7 _x20 t
  have h16 : ¬ p false 1 2 := fun t => c144 h _x4 h14 t h13 h7 _x20
  have h17 : ¬ p false 1 6 := fun t => c182 h _x4 h14 t h7 h13 h4
  have h18 : ¬ p false 1 3 := fun t => c164 h h3 h14 t h7 _x20 h4
  exact c1312 h h16 h18 _x9 h17 h9 _x17 h15 h8
theorem c7727 (_x1 : p false 0 1) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : ¬ p false 1 6 := fun t => c422 h _x5 _x1 t _x20 h0 _x14
  have h2 : ¬ p false 1 2 := fun t => c388 h _x4 _x1 t _x14 _x21 _x20
  exact c7704 h _x20 h2 _x14 _x16 _x1 h1 _x5 _x3 _x29 _x9 _x17
theorem c7728 (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x18 : ¬ p false 3 6) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c7386 h _x1 _x7 _x5 t _x14 _x20 _x3 _x18 h1 _x9 _x17)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c1229 h _x1 _x7 _x9 t _x3 _x12 _x17 _x18)
  exact c480 h _x5 _x4 h0 _x15 h3 h2
theorem c7729 (_x16 : p false 3 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c7715 h t _x5 _x3 _x28 _x29 _x9 _x17)
  have h4 : ¬ p true 0 2 := fun t => c77 h h0 t _x28 h1 h3 h2
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p true 0 4 := fun t => c7662 h t _x5 _x3 _x28 _x29 _x9 _x17
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h11 : ¬ p true 4 6 := fun t => c7718 h t _x16 h3 h6 _x5 h0 h8 _x28 h9 _x29 h1 _x17
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p true 2 6 := fun t => c7726 h t h12 _x16 h3 h7 _x5 h0 _x28 _x29 _x9 _x17
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h15 : ¬ p true 2 5 := fun t => c7725 h h13 t _x16 _x5 _x3 _x28 _x29 _x9 _x17
  have h16 : ¬ p false 2 3 := fun t => c7721 h t h14 h12 _x16 h5 h3 h7 _x5 h0 _x29 _x9 _x17
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h19 : ¬ p false 3 6 := fun t => c732 h h10 _x5 h17 h9 _x16 t
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h21 : ¬ p true 5 6 := fun t => c753 h h1 _x28 h18 h20 t h3
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h23 : ¬ p false 0 1 := fun t => c7727 h t h22 h17 h12 _x16 h7 _x5 _x3 _x29 _x9 _x17
  have h24 : p false 1 2 := Classical.byContradiction (fun t => c7728 h t h23 h19 h17 h16 h14 h12 h7 _x5 _x3 _x29 _x9 _x17)
  have h25 : ¬ p false 1 6 := fun t => c486 h _x5 h7 h12 t h24 h17
  have h26 : ¬ p false 1 5 := fun t => c436 h h7 h5 h24 t h22 h12
  exact c1219 h h23 _x9 h26 h25 _x3 h16 _x17 h19
theorem c7730 (_x7 : p false 1 2) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x16 : ¬ p false 3 4) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : ¬ p false 1 6 := fun t => c486 h _x5 _x4 _x20 t _x7 _x14
  have h3 : ¬ p false 1 5 := fun t => c490 h h1 _x5 t _x7 h0 _x20
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c1218 h _x1 _x9 h3 h2 _x3 _x16 _x17 t)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c1221 h _x1 _x9 h3 h2 _x3 t _x16 _x17)
  exact c728 h _x5 _x4 _x20 h4 h5 _x14
theorem c7731 (_x11 : ¬ p false 1 6) (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x16 : ¬ p false 3 4) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c1231 h _x1 _x7 _x9 _x11 _x3 t _x16 _x17)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c1228 h _x1 _x7 _x9 _x11 _x3 _x16 _x17 t)
  exact c728 h _x5 _x4 _x20 h1 h0 _x14
theorem c7732 (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x16 : ¬ p false 3 4) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : ¬ p false 1 2 := fun t => c7730 h t _x1 _x14 _x20 _x16 _x4 _x5 _x3 _x29 _x9 _x17
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c7731 h t h2 _x1 _x14 _x20 _x16 _x4 _x5 _x3 _x9 _x17)
  have h4 : ¬ p false 1 5 := fun t => c448 h _x5 _x2 h0 _x20 h3 t
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c7386 h _x1 h2 _x5 h4 _x14 _x20 _x3 t h1 _x9 _x17)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c1236 h _x1 h2 _x9 h4 _x3 t _x16 _x17)
  exact c728 h _x5 _x4 _x20 h5 h6 _x14
theorem c7733 (_x7 : ¬ p false 1 2) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x16 : ¬ p false 3 4) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c1213 h _x7 _x9 _x10 _x11 _x3 _x16 _x17 t)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c1216 h _x7 _x9 _x10 _x11 _x3 t _x16 _x17)
  exact c728 h _x5 _x4 _x20 h0 h1 _x14
theorem c7734 (_x35 : ¬ p true 2 5) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c7729 h t _x5 _x3 _x28 _x29 _x9 _x17
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c7715 h t _x5 _x3 _x28 _x29 _x9 _x17)
  have h6 : ¬ p true 0 2 := fun t => c77 h h2 t _x28 h3 h5 h4
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p true 0 4 := fun t => c7662 h t _x5 _x3 _x28 _x29 _x9 _x17
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c7732 h t h13 _x20 h0 h7 h9 _x5 _x3 _x29 _x9 _x17)
  have h15 : ¬ p false 1 6 := fun t => c422 h _x5 h14 t _x20 h11 h13
  have h16 : ¬ p false 1 5 := fun t => c406 h h12 h14 t h13 h11 _x20
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h18 : ¬ p true 0 6 := fun t => c575 h t h2 h4 h5 h3 h17
  have h19 : p false 1 2 := Classical.byContradiction (fun t => c7733 h t h16 h15 h13 _x20 h0 h9 _x5 _x3 _x9 _x17)
  have h20 : ¬ p false 5 6 := fun t => c388 h h9 h14 h19 h13 t _x20
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h22 : ¬ p true 2 6 := fun t => c789 h _x29 _x28 t h21 h5 h1
  have h23 : ¬ p true 0 1 := fun t => c549 h h2 t h17 h21 h5 h1
  have h24 : ¬ p true 0 5 := fun t => c565 h t h2 h1 h3 h17 h21
  have h25 : ¬ p true 2 3 := fun t => c743 h h17 _x28 t h1 h5 h21
  exact c2309 h h23 h24 h17 h25 _x35 h10 h18 h3 h22 h4 h21
theorem c7735 (_x14 : p false 2 5) (_x22 : ¬ p true 0 1) (_x26 : ¬ p true 0 5) (_x35 : p true 2 5) (_x41 : ¬ p true 4 6) (_x37 : p true 3 4) (_x23 : ¬ p true 0 2) (_x40 : p true 4 5) (_x25 : ¬ p true 0 4) (_x5 : p false 0 5) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 1 6 := fun t => c422 h _x5 h0 t h1 _x13 _x14
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : ¬ p true 2 6 := fun t => c807 h h4 _x29 _x37 _x40 _x35 t
  have h6 : ¬ p true 3 6 := fun t => c771 h h4 _x28 _x35 _x40 _x37 t
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c1147 h _x22 _x23 _x25 _x26 h5 h6 _x41 t)
  have h9 : ¬ p false 2 3 := fun t => c728 h _x5 h2 h1 h7 t _x14
  have h10 : ¬ p true 2 3 := fun t => c835 h h4 _x30 _x37 t _x35 h8
  exact c12 h h9 h10
theorem c7736 (_x11 : ¬ p false 1 6) (_x22 : ¬ p true 0 1) (_x26 : ¬ p true 0 5) (_x35 : p true 2 5) (_x41 : ¬ p true 4 6) (_x37 : p true 3 4) (_x23 : ¬ p true 0 2) (_x40 : p true 4 5) (_x25 : ¬ p true 0 4) (_x5 : p false 0 5) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 2 5 := fun t => c7735 h t _x22 _x26 _x35 _x41 _x37 _x23 _x40 _x25 _x5 _x28 _x13 _x29 _x30
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h6 : ¬ p true 2 6 := fun t => c807 h h5 _x29 _x37 _x40 _x35 t
  have h7 : ¬ p true 3 6 := fun t => c771 h h5 _x28 _x35 _x40 _x37 t
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c1147 h _x22 _x23 _x25 _x26 h6 h7 _x41 t)
  have h11 : ¬ p false 1 3 := fun t => c162 h h3 h1 t h9 h8 _x13
  have h12 : ¬ p true 2 3 := fun t => c835 h h5 _x30 _x37 t _x35 h10
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p false 5 6 := fun t => c708 h _x5 h3 _x13 h13 h9 t
  have h15 : ¬ p false 1 2 := fun t => c144 h h3 h1 t h13 h9 h2
  exact c3574 h h9 _x17 h0 h14 h11 h13 _x11 _x13 h15 h4 _x5 h1
theorem c7737 (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x11 : p false 1 6) (_x22 : ¬ p true 0 1) (_x26 : ¬ p true 0 5) (_x35 : p true 2 5) (_x41 : ¬ p true 4 6) (_x37 : p true 3 4) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x30 : p true 1 4) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p true 3 6 := fun t => c775 h _x30 _x28 _x35 _x42 t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c1151 h _x22 _x23 _x25 _x26 t _x36 h2 _x41)
  have h5 : ¬ p false 2 3 := fun t => c182 h h1 h0 _x11 h3 t _x13
  have h6 : ¬ p true 2 3 := fun t => c835 h h4 _x30 _x37 t _x35 _x42
  exact c12 h h5 h6
theorem c7738 (_x36 : ¬ p true 2 6) (_x11 : p false 1 6) (_x22 : ¬ p true 0 1) (_x26 : ¬ p true 0 5) (_x35 : p true 2 5) (_x41 : ¬ p true 4 6) (_x37 : p true 3 4) (_x23 : ¬ p true 0 2) (_x40 : p true 4 5) (_x25 : ¬ p true 0 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x30 : p true 1 4) : False := by
  have h0 : ¬ p true 5 6 := fun t => c7737 h t _x36 _x11 _x22 _x26 _x35 _x41 _x37 _x23 _x25 _x28 _x13 _x30
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c1147 h _x22 _x23 _x25 _x26 _x36 t _x41 h0)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c1149 h _x22 _x23 _x25 _x26 t _x36 _x41 h0)
  exact c771 h h2 _x28 _x35 _x40 _x37 h1
theorem c7739 (_x41 : ¬ p true 4 6) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c7729 h t _x5 _x3 _x28 _x29 _x9 _x17
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c7715 h t _x5 _x3 _x28 _x29 _x9 _x17)
  have h6 : ¬ p true 0 2 := fun t => c77 h h2 t _x28 h3 h5 h4
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p true 0 4 := fun t => c7662 h t _x5 _x3 _x28 _x29 _x9 _x17
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c7734 h t h10 _x5 _x3 _x28 _x29 _x9 _x17)
  have h12 : ¬ p true 0 5 := fun t => c123 h t h2 h1 h3 _x28 h11
  have h13 : ¬ p true 0 1 := fun t => c33 h h2 t _x28 h11 h5 h1
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c7736 h t h13 h12 h11 _x41 h1 h6 h5 h8 _x5 _x28 h9 _x29 h3 _x17)
  have h15 : ¬ p false 1 5 := fun t => c448 h _x5 h7 h9 h10 h14 t
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c7738 h t h14 h13 h12 h11 _x41 h1 h6 h5 h8 _x28 h9 h3)
  have h18 : ¬ p true 3 6 := fun t => c781 h h3 _x28 h17 t h4 h5
  have h19 : ¬ p true 5 6 := fun t => c789 h _x29 _x28 h17 t h5 h1
  have h20 : ¬ p true 1 6 := fun t => c807 h t _x29 h1 h5 h11 h17
  exact c3320 h h12 h8 h13 h18 _x41 h5 h16 h1 h19 _x29 h20 h11 _x28
theorem c7740 (_x35 : p true 2 5) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 6 := fun t => c785 h _x29 _x28 t _x41 _x40 _x38
  have h1 : ¬ p true 0 2 := fun t => c77 h _x24 t _x28 _x30 _x40 _x38
  have h2 : ¬ p true 3 6 := fun t => c769 h _x30 _x28 _x35 _x38 t _x41
  have h3 : ¬ p true 0 5 := fun t => c123 h t _x24 _x37 _x30 _x28 _x35
  have h4 : ¬ p true 0 1 := fun t => c33 h _x24 t _x28 _x35 _x40 _x37
  have h5 : ¬ p true 1 6 := fun t => c767 h t _x28 _x35 _x38 _x37 _x41
  have h6 : ¬ p true 5 6 := fun t => c777 h _x29 _x28 _x35 t _x41 _x37
  exact c1150 h h4 h1 _x25 h3 h5 h0 h2 h6
theorem c7741 (_x21 : p false 5 6) (_x10 : ¬ p false 1 5) (_x11 : p false 1 6) (_x14 : p false 2 5) (_x16 : ¬ p false 3 4) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 0 1 := fun t => c426 h _x4 t _x11 _x21 _x14 _x13
  have h1 : ¬ p false 1 2 := fun t => c476 h _x5 _x4 _x13 t _x11 _x21
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c1236 h h0 h1 _x9 _x10 _x3 t _x16 _x17)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c1233 h h0 h1 _x9 _x10 _x3 _x16 _x17 t)
  exact c708 h _x5 _x4 _x13 h2 h3 _x21
theorem c7742 (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 0 4 := fun t => c7662 h t _x5 _x3 _x28 _x29 _x9 _x17
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c7715 h t _x5 _x3 _x28 _x29 _x9 _x17)
  have h8 : ¬ p false 3 4 := fun t => c7729 h t _x5 _x3 _x28 _x29 _x9 _x17
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c7739 h t _x5 _x3 _x28 _x29 _x9 _x17)
  have h11 : ¬ p true 2 6 := fun t => c785 h _x29 _x28 t h10 h7 h4
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : ¬ p true 2 5 := fun t => c7740 h t h10 h9 h7 h5 h0 _x28 _x29 h3 h4
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h15 : ¬ p true 1 6 := fun t => c7716 h t h13 h10 h7 h5 h0 h1 _x28 _x29 h3 h4
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : ¬ p false 1 5 := fun t => c480 h _x5 h6 h2 h12 h16 t
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h19 : ¬ p true 0 6 := fun t => c571 h t h0 h4 h18 h3 h10
  have h20 : ¬ p false 5 6 := fun t => c7741 h t h17 h16 h14 h8 h6 _x5 _x3 h2 _x9 _x17
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h22 : ¬ p true 0 5 := fun t => c553 h t h0 _x29 h3 h10 h21
  have h23 : ¬ p true 0 1 := fun t => c525 h h0 t h3 h10 h21 h4
  have h24 : ¬ p true 2 3 := fun t => c749 h h3 _x28 t h4 h21 h10
  exact c942 h h23 h5 h22 h19 h24 h1 h13 h11
theorem c7743 (_x40 : p true 4 5) (_x21 : ¬ p false 5 6) (_x23 : ¬ p true 0 2) (_x16 : ¬ p false 3 4) (_x4 : p false 0 4) (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x30 : p true 1 4) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : ¬ p false 1 5 := fun t => c478 h _x6 _x4 _x13 h1 t h2
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h7 : ¬ p true 0 6 := fun t => c563 h t h5 h6 _x30 h4 _x42
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h10 : ¬ p true 2 3 := fun t => c115 h h9 h5 t _x28 _x30 _x40
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c1596 h _x23 h10 _x34 _x35 h7 _x32 t _x41)
  have h13 : ¬ p false 1 3 := fun t => c256 h _x6 _x4 _x13 h11 t h2
  have h14 : ¬ p true 0 1 := fun t => c521 h h5 t _x30 _x40 _x42 h12
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h16 : ¬ p false 4 5 := fun t => c424 h h0 h15 h2 h8 t h1
  have h17 : ¬ p false 3 6 := fun t => c182 h _x4 h15 h2 t h11 _x13
  exact c1674 h _x3 h13 _x16 h17 _x5 h3 h16 _x21
theorem c7744 (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x3 : ¬ p false 0 3) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 1 2 := fun t => c484 h _x6 _x4 _x19 _x14 t _x11
  have h1 : ¬ p false 0 1 := fun t => c420 h _x4 t _x11 _x15 _x14 _x19
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c1236 h h1 h0 _x9 _x10 _x3 t _x16 _x17)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c1233 h h1 h0 _x9 _x10 _x3 _x16 _x17 t)
  exact c722 h _x6 _x4 _x19 _x14 h2 h3
theorem c7745 (_x16 : ¬ p false 3 4) (_x4 : p false 0 4) (_x32 : ¬ p true 1 6) (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h4 : ¬ p false 1 5 := fun t => c478 h h1 _x4 h3 h0 t h2
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : ¬ p false 0 5 := fun t => c7742 h t _x3 _x28 _x29 _x9 _x17
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 2 6 := fun t => c349 h h8 h6 _x29 _x28 t _x42
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h12 : ¬ p true 4 6 := fun t => c553 h h8 h6 _x29 h11 t _x42
  have h13 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h16 : ¬ p true 0 2 := fun t => c75 h h8 t _x28 h11 h15 h14
  have h17 : ¬ p true 0 6 := fun t => c563 h t h6 h15 h11 h5 _x42
  have h18 : ¬ p false 4 5 := fun t => c7744 h t _x16 h4 _x4 h2 h10 h0 _x3 h1 _x9 _x17
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h18 t)
  have h20 : ¬ p true 2 3 := fun t => c115 h h8 h6 t _x28 h11 h19
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c7743 h h19 t h16 _x16 _x4 _x32 h12 _x42 _x35 h7 _x3 h13 _x28 h3 h1 h11)
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c1596 h h16 h20 h13 _x35 h17 _x32 t h12)
  have h23 : ¬ p false 0 1 := fun t => c426 h _x4 t h2 h21 h0 h3
  have h24 : ¬ p true 0 1 := fun t => c521 h h6 t h11 h19 _x42 h22
  exact c1 h h23 h24
theorem c7746 (_x40 : p true 4 5) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x32 : ¬ p true 1 6) (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : ¬ p true 2 6 := fun t => c349 h _x26 _x24 _x29 _x28 t _x42
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : ¬ p true 4 6 := fun t => c553 h _x26 _x24 _x29 _x30 t _x42
  have h4 : ¬ p true 0 2 := fun t => c77 h _x24 t _x28 _x30 _x40 _x38
  have h5 : ¬ p true 2 3 := fun t => c115 h _x26 _x24 t _x28 _x30 _x40
  have h6 : ¬ p true 0 6 := fun t => c551 h t _x24 _x29 _x30 _x40 _x42
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c1596 h h4 h5 _x34 _x35 h6 _x32 t h3)
  have h9 : ¬ p false 0 1 := fun t => c178 h _x4 t h0 h2 h7 _x16
  have h10 : ¬ p true 0 1 := fun t => c521 h _x24 t _x30 _x40 _x42 h8
  exact c1 h h9 h10
theorem c7747 (_x25 : ¬ p true 0 4) (_x32 : ¬ p true 1 6) (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p false 0 5 := fun t => c7742 h t _x3 _x28 _x29 _x9 _x17
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : ¬ p true 2 6 := fun t => c349 h h3 h1 _x29 _x28 t _x42
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : ¬ p true 4 6 := fun t => c553 h h3 h1 _x29 h6 t _x42
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h9 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c7745 h t h12 _x32 _x42 _x35 _x3 _x28 _x29 _x9 _x17)
  have h14 : ¬ p true 4 5 := fun t => c7746 h t h13 h12 _x32 _x42 _x35 h3 h1 h9 _x28 _x29 h6 h11
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p true 0 2 := fun t => c7667 h t h4 _x42 _x32 h3 h14 _x25 h9 _x28 _x29 h6 h11
  have h17 : ¬ p false 0 1 := fun t => c420 h h12 t h0 h5 h8 h15
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h h17 t)
  have h20 : ¬ p false 3 6 := fun t => c650 h h10 h18 h8 h15 h13 t
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h22 : ¬ p true 2 3 := fun t => c265 h h3 h19 _x28 t h21 _x42
  have h23 : ¬ p true 3 4 := fun t => c517 h h3 h19 h6 t h21 _x42
  exact c1493 h h16 h22 _x35 h4 _x25 h23 h14 h7
theorem c7748 (_x32 : ¬ p true 1 6) (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : ¬ p false 0 5 := fun t => c7742 h t _x3 _x28 _x29 _x9 _x17
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : ¬ p true 4 6 := fun t => c553 h h3 h0 _x29 h1 t _x42
  have h5 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c7747 h t _x32 _x42 _x35 _x3 _x28 _x29 _x9 _x17)
  have h8 : ¬ p true 2 3 := fun t => c131 h h3 h7 h1 _x28 t h6
  have h9 : ¬ p true 3 6 := fun t => c589 h h3 h7 h1 _x29 t _x42
  have h10 : ¬ p true 0 6 := fun t => c587 h t h7 h1 _x29 h6 _x42
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c1596 h t h8 h5 _x35 h10 _x32 h9 h4)
  exact c5792 h h11 _x29 h6 h12
theorem c7749 (_x11 : p false 1 6) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) (_x12 : p false 2 3) (_x16 : p false 3 4) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x5 : ¬ p false 0 5) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : ¬ p false 1 3 := fun t => c214 h h1 _x2 h0 _x16 t _x11
  have h3 : ¬ p false 0 1 := fun t => c178 h _x4 t _x11 _x15 _x12 _x16
  have h4 : ¬ p false 1 2 := fun t => c260 h h1 _x4 _x16 _x12 t _x11
  exact c1333 h h3 h4 h2 _x9 _x5 _x17 _x19 _x21
theorem c7750 (_x1 : ¬ p false 0 1) (_x11 : ¬ p false 1 6) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x5 : ¬ p false 0 5) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 1 2 := fun t => c5733 h _x4 _x9 _x15 _x21 _x5 _x1 _x11 _x6 _x14 _x19 _x16 t
  exact c1323 h _x1 h0 _x9 _x11 _x5 _x17 _x19 _x21
theorem c7751 (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : ¬ p false 0 5 := fun t => c7742 h t _x3 _x28 _x29 _x9 _x17
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p true 4 6 := fun t => c553 h h2 h3 _x29 h6 t _x42
  have h9 : ¬ p true 2 6 := fun t => c349 h h2 h3 _x29 _x28 t _x42
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c7748 h t _x42 _x35 _x3 _x28 _x29 _x9 _x17)
  have h12 : ¬ p true 0 4 := fun t => c577 h t h3 h7 _x42 h11 h6
  have h13 : ¬ p true 0 2 := fun t => c321 h h3 t _x28 h11 _x42 h7
  have h14 : ¬ p true 3 4 := fun t => c565 h h2 h3 t h6 h11 _x42
  have h15 : ¬ p true 2 3 := fun t => c357 h h2 h3 t _x28 h11 _x42
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c1493 h h13 h15 _x35 h9 h12 h14 t h8)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h21 : ¬ p true 3 6 := fun t => c579 h h2 h3 t h11 h6 h19
  have h22 : ¬ p false 5 6 := fun t => c714 h h5 h16 h18 h20 h0 t
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h21)
  have h24 : ¬ p false 4 5 := fun t => c650 h h5 h17 h0 t h18 h23
  have h25 : ¬ p false 1 6 := fun t => c7749 h t h24 h22 h20 h18 h17 h16 h10 h1 _x29 _x9 _x17
  have h26 : p false 0 1 := Classical.byContradiction (fun t => c7750 h t h25 h24 h22 h18 h16 h10 h0 h1 h5 _x9 _x17)
  have h27 : ¬ p false 1 3 := fun t => c158 h h5 h26 t h18 h4 h10
  have h28 : ¬ p false 1 2 := fun t => c150 h h16 h26 t h10 h23 h18
  exact c1313 h h28 h27 _x9 h25 h1 _x17 h24 h22
theorem c7752 (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x11 : ¬ p false 1 6) (_x16 : ¬ p false 3 4) (_x23 : ¬ p true 0 2) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x26 : p true 0 5) (_x3 : ¬ p false 0 3) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : ¬ p true 0 6 := fun t => c617 h t _x26 h2 h1 h0 h3
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h10 : ¬ p true 4 6 := fun t => c569 h _x26 h8 h1 t h3 h9
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 1 2 := fun t => c388 h _x4 _x1 t h7 h6 h11
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c1213 h h12 _x9 _x10 _x11 _x3 _x16 _x17 t)
  have h14 : ¬ p false 4 5 := fun t => c632 h _x4 h5 _x12 h13 h6 t
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h16 : ¬ p true 2 3 := fun t => c115 h _x26 h8 t _x28 h0 h15
  have h17 : ¬ p true 3 6 := fun t => c579 h _x26 h8 t h3 h0 h15
  exact c1593 h _x23 h16 _x34 _x35 h4 h17 h10 _x42
theorem c7753 (_x1 : p false 0 1) (_x11 : ¬ p false 1 6) (_x12 : p false 2 3) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : ¬ p true 5 6 := fun t => c7751 h t _x35 _x3 _x28 _x29 _x9 _x17
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 3 4 := fun t => c714 h h4 h5 t _x12 h1 h3
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h8 t
  have h10 : ¬ p false 0 5 := fun t => c7742 h t _x3 _x28 _x29 _x9 _x17
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h13 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c7752 h t _x1 _x11 h6 h9 _x12 h5 h2 _x35 h11 _x3 h13 _x28 _x9 _x17)
  have h17 : ¬ p false 4 6 := fun t => c406 h h4 _x1 h16 h1 h14 t
  have h18 : ¬ p false 2 6 := fun t => c414 h h5 _x1 h16 h3 t h14
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h21 : ¬ p true 4 5 := fun t => c559 h h11 h12 _x29 h0 h19 t
  exact c7714 h h7 h19 _x35 h9 h20 h21 _x25 h12 _x28 h15 h8
theorem c7754 (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x22 : p true 0 1) (_x27 : ¬ p true 0 6) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x26 : p true 0 5) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 3 6 := fun t => c271 h _x26 _x22 _x28 _x36 t _x38
  have h1 : ¬ p true 2 3 := fun t => c299 h _x26 _x22 _x32 _x36 t _x38
  exact c1593 h _x23 h1 _x34 _x35 _x27 h0 _x41 _x42
theorem c7755 (_x19 : p false 4 5) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x11 : ¬ p false 1 6) (_x16 : ¬ p false 3 4) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h0 t
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : ¬ p false 1 2 := fun t => c7190 h _x19 _x15 _x11 _x16 h2 _x12 _x4 _x21 _x1 t h4 _x9 _x17
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c5089 h _x9 _x11 _x16 _x15 t _x17 h4 _x3 h3 _x19 h5)
  exact c632 h _x4 h2 _x12 h6 _x21 _x19
theorem c7756 (_x11 : ¬ p false 1 6) (_x12 : p false 2 3) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : ¬ p true 5 6 := fun t => c7751 h t _x35 _x3 _x28 _x29 _x9 _x17
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p false 3 4 := fun t => c714 h h3 h4 t _x12 h0 h2
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h7 t
  have h9 : ¬ p false 0 5 := fun t => c7742 h t _x3 _x28 _x29 _x9 _x17
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h12 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h15 : ¬ p true 0 6 := fun t => c617 h t h10 h7 h6 h13 h14
  have h16 : ¬ p false 0 1 := fun t => c7753 h t _x11 _x12 _x25 _x35 _x3 _x28 _x29 _x9 _x17
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1 h h16 t)
  have h18 : ¬ p true 4 6 := fun t => c543 h h10 h17 h14 t h6 h7
  have h19 : ¬ p true 2 6 := fun t => c7754 h t h18 h17 h15 h14 h8 h1 _x35 h10 h12 _x28 h7
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h21 : ¬ p false 4 5 := fun t => c7755 h t h20 h16 _x11 h5 _x12 h4 h2 _x3 _x29 _x9 _x17
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c19 h h21 t)
  have h23 : ¬ p true 2 3 := fun t => c115 h h10 h11 t _x28 h13 h22
  have h24 : ¬ p true 3 6 := fun t => c579 h h10 h11 t h14 h13 h22
  exact c1593 h h8 h23 h12 _x35 h15 h24 h18 h1
theorem c7757 (_x32 : p true 1 6) (_x33 : ¬ p true 2 3) (_x27 : ¬ p true 0 6) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x37 : p true 3 4) (_x23 : ¬ p true 0 2) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x30 : p true 1 4) : False := by
  have h0 : ¬ p true 4 6 := fun t => c569 h _x26 _x24 _x37 t _x32 _x31
  have h1 : ¬ p true 3 6 := fun t => c579 h _x26 _x24 t _x32 _x30 _x40
  exact c1593 h _x23 _x33 _x34 _x35 _x27 h1 h0 _x42
theorem c7758 (_x33 : ¬ p true 2 3) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x37 : p true 3 4) (_x23 : ¬ p true 0 2) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) : False := by
  have h0 : ¬ p true 1 6 := fun t => c7757 h t _x33 _x27 _x40 _x31 _x37 _x23 _x42 _x35 _x26 _x24 _x34 _x30
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c1594 h _x23 _x33 _x34 _x35 _x27 h0 t _x42)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c1595 h _x23 _x33 _x34 _x35 _x27 h0 t _x42)
  exact c583 h _x26 _x24 h2 h1 _x30 _x31
theorem c7759 (_x19 : ¬ p false 4 5) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x37 : p true 3 4) (_x12 : p false 2 3) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h0 t
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 0 6 := fun t => c6495 h _x19 _x30 _x5 _x24 _x22 _x12 h1 _x17 t _x29
  have h5 : ¬ p true 2 3 := fun t => c115 h h2 _x24 t _x28 _x30 h3
  exact c7758 h h5 h4 _x30 h3 _x31 _x37 h1 _x42 _x35 h2 _x24 _x34
theorem c7760 (_x12 : p false 2 3) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : ¬ p true 5 6 := fun t => c7751 h t _x35 _x3 _x28 _x29 _x9 _x17
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h4 : ¬ p false 0 5 := fun t => c7742 h t _x3 _x28 _x29 _x9 _x17
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h10 t
  have h12 : ¬ p false 3 4 := fun t => c714 h h8 h0 t _x12 h3 h2
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c7756 h t _x12 _x25 _x35 _x3 _x28 _x29 _x9 _x17)
  have h16 : ¬ p false 1 5 := fun t => c478 h h8 h0 h7 h3 t h15
  have h17 : ¬ p false 0 1 := fun t => c426 h h0 t h15 h2 h3 h7
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h h17 t)
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c7759 h t h19 h18 h14 _x12 h1 _x35 h4 h5 h6 _x28 _x29 h9 _x17)
  have h21 : ¬ p false 1 2 := fun t => c484 h h8 h0 h20 h3 t h15
  have h22 : ¬ p false 3 6 := fun t => c632 h h0 h13 _x12 t h2 h20
  exact c1233 h h17 h21 _x9 h16 _x3 h12 _x17 h22
theorem c7761 (_x11 : p false 1 6) (_x10 : ¬ p false 1 5) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : ¬ p false 0 1 := fun t => c426 h _x4 t _x11 _x21 _x14 h0
  have h3 : ¬ p false 1 2 := fun t => c484 h h1 _x4 _x19 _x14 t _x11
  exact c1236 h h2 h3 _x9 _x10 _x3 _x12 _x16 _x17
theorem c7762 (_x10 : ¬ p false 1 5) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : ¬ p false 1 6 := fun t => c7761 h t _x10 _x16 _x19 _x12 _x4 _x21 _x14 _x3 _x29 _x9 _x17
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c1216 h t _x9 _x10 h2 _x3 _x12 _x16 _x17)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1221 h t _x9 _x10 h2 _x3 _x12 _x16 _x17)
  exact c382 h h1 h4 h3 h0 _x19 _x21
theorem c7763 (_x16 : ¬ p false 3 4) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : ¬ p false 0 5 := fun t => c7742 h t _x3 _x28 _x29 _x9 _x17
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p false 2 3 := fun t => c7760 h t _x25 _x35 _x3 _x28 _x29 _x9 _x17
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p true 4 5 := fun t => c115 h h2 h3 h5 _x28 h0 t
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : ¬ p true 5 6 := fun t => c7751 h t _x35 _x3 _x28 _x29 _x9 _x17
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c7762 h t _x16 h7 h4 h8 h10 h11 _x3 _x29 _x9 _x17)
  have h16 : ¬ p false 1 2 := fun t => c474 h h13 h8 h12 t h15 h10
  have h17 : ¬ p false 1 6 := fun t => c478 h h13 h8 h12 h11 h15 t
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1231 h t h16 _x9 h17 _x3 h4 _x16 _x17)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h20 : ¬ p false 4 6 := fun t => c406 h h13 h18 h15 h11 h12 t
  have h21 : ¬ p false 2 6 := fun t => c414 h h8 h18 h15 h10 t h12
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c20 h h20 t)
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c15 h h21 t)
  have h24 : ¬ p true 1 5 := fun t => c569 h h2 h3 h14 h22 h19 t
  exact c3821 h h3 h24 h23 h6 h5 h0 _x29 h19 h22 h9 _x35 _x28
theorem c7764 (_x1 : p false 0 1) (_x27 : ¬ p true 0 6) (_x32 : p true 1 6) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x40 : ¬ p true 4 5) (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : ¬ p false 3 6 := fun t => c534 h h0 _x1 _x10 h1 t _x16
  have h3 : ¬ p false 2 6 := fun t => c414 h h0 _x1 _x10 h1 t _x13
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h6 : ¬ p true 0 2 := fun t => c319 h _x26 t _x28 _x32 h4 _x38
  exact c7675 h h4 h6 _x35 _x27 _x42 h5 _x26 _x40 _x25 _x24 _x28 _x38
theorem c7765 (_x10 : p false 1 5) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c7763 h t _x25 _x35 _x3 _x28 _x29 _x9 _x17)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : ¬ p false 0 5 := fun t => c7742 h t _x3 _x28 _x29 _x9 _x17
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : ¬ p false 2 3 := fun t => c7760 h t _x25 _x35 _x3 _x28 _x29 _x9 _x17
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : ¬ p true 4 5 := fun t => c115 h h3 h4 h6 _x28 h1 t
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : ¬ p true 5 6 := fun t => c7751 h t _x35 _x3 _x28 _x29 _x9 _x17
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h12 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h16 : ¬ p false 1 2 := fun t => c474 h h14 h8 h13 t _x10 h10
  have h17 : ¬ p false 1 6 := fun t => c478 h h14 h8 h13 h11 _x10 t
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : ¬ p true 0 6 := fun t => c381 h t h3 h15 h6 _x28 h18
  have h20 : ¬ p false 0 1 := fun t => c7764 h t h19 h18 _x10 h0 h7 _x25 h9 _x35 h3 h4 _x28 h13 h15
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c1229 h h20 h16 _x9 h17 _x3 h5 _x17 t)
  have h22 : ¬ p false 0 2 := fun t => c654 h h8 t h11 h10 h21 h0
  have h23 : p true 0 2 := Classical.byContradiction (fun t => c2 h h22 t)
  have h24 : ¬ p true 3 4 := fun t => c75 h h3 h23 _x28 h1 t h15
  exact c5134 h h18 h7 h4 _x25 h19 h24 h12 h3 _x28 _x29 h23 h15
theorem c7766 (_x23 : p true 0 2) (_x27 : ¬ p true 0 6) (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x25 : ¬ p true 0 4) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 3 4 := fun t => c75 h _x26 _x23 _x28 _x30 t _x38
  exact c5134 h _x32 _x40 _x24 _x25 _x27 h0 _x34 _x26 _x28 _x29 _x23 _x38
theorem c7767 (_x11 : ¬ p false 1 6) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 1 5 := fun t => c7765 h t _x25 _x35 _x3 _x28 _x29 _x9 _x17
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c7763 h t _x25 _x35 _x3 _x28 _x29 _x9 _x17)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p false 0 5 := fun t => c7742 h t _x3 _x28 _x29 _x9 _x17
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : ¬ p false 2 3 := fun t => c7760 h t _x25 _x35 _x3 _x28 _x29 _x9 _x17
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : ¬ p true 4 5 := fun t => c115 h h5 h6 h8 _x28 h3 t
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : ¬ p true 5 6 := fun t => c7751 h t _x35 _x3 _x28 _x29 _x9 _x17
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h15 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h18 : ¬ p true 0 6 := fun t => c381 h t h5 h16 h8 _x28 h17
  have h19 : ¬ p true 2 6 := fun t => c361 h h5 h6 h8 t h17 h1
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h21 : ¬ p true 0 2 := fun t => c7766 h t h18 h17 h9 _x25 h5 h6 h15 _x28 _x29 h3 h16
  have h22 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h21)
  have h23 : ¬ p false 3 6 := fun t => c654 h h11 h22 h14 h13 t h2
  have h24 : p false 0 1 := Classical.byContradiction (fun t => c1219 h t _x9 h0 _x11 _x3 h7 _x17 h23)
  exact c6149 h h10 h11 h13 h20 h0 h23 h24 h14 h7 h22 _x17
theorem c7768 (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 5 6 := fun t => c7751 h t _x35 _x3 _x28 _x29 _x9 _x17
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : ¬ p false 0 5 := fun t => c7742 h t _x3 _x28 _x29 _x9 _x17
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : ¬ p false 2 3 := fun t => c7760 h t _x25 _x35 _x3 _x28 _x29 _x9 _x17
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c115 h h4 h5 h13 _x28 h9 t
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c7763 h t _x25 _x35 _x3 _x28 _x29 _x9 _x17)
  have h17 : ¬ p false 1 5 := fun t => c7765 h t _x25 _x35 _x3 _x28 _x29 _x9 _x17
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c7767 h t _x25 _x35 _x3 _x28 _x29 _x9 _x17)
  have h20 : ¬ p false 0 1 := fun t => c426 h h11 t h19 h1 h2 h7
  have h21 : ¬ p false 1 2 := fun t => c484 h h8 h11 h15 h2 t h19
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c1234 h h20 h21 _x9 h17 _x3 h12 _x17 t)
  have h23 : ¬ p false 0 2 := fun t => c654 h h11 t h2 h1 h22 h16
  have h24 : p true 0 2 := Classical.byContradiction (fun t => c2 h h23 t)
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c7665 h h18 h24 h0 t h4 h14 _x25 h5 h6 _x28 _x29 h9 h10)
  have h26 : p true 0 6 := Classical.byContradiction (fun t => c7766 h h24 t h25 h14 _x25 h4 h5 h6 _x28 _x29 h9 h10)
  exact c381 h h26 h4 h10 h13 _x28 h25
theorem c7769 (_x32 : p true 1 6) (_x31 : p true 1 5) (_x37 : p true 3 4) (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x26 : p true 0 5) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : ¬ p true 0 2 := fun t => c5792 h h0 _x29 _x38 t
  have h2 : ¬ p true 3 6 := fun t => c593 h _x26 _x25 _x30 _x32 t _x38
  have h3 : ¬ p true 4 6 := fun t => c607 h _x26 _x25 t _x32 _x29 _x38
  have h4 : ¬ p true 0 6 := fun t => c599 h t _x25 _x37 _x38 _x31 _x32
  exact c1593 h h1 _x33 _x34 _x35 h4 h2 h3 _x42
theorem c7770 (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x31 : p true 1 5) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x26 : p true 0 5) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c1594 h _x23 _x33 _x34 _x35 _x27 _x32 t _x42)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c1595 h _x23 _x33 _x34 _x35 _x27 _x32 t _x42)
  exact c609 h _x26 _x25 h0 h1 _x29 _x31
theorem c7771 (_x19 : p false 4 5) (_x11 : p false 1 6) (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x26 : p true 0 5) (_x34 : ¬ p true 2 4) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : ¬ p true 0 2 := fun t => c5792 h h0 _x29 _x38 t
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : ¬ p false 3 4 := fun t => c622 h _x6 h2 h0 t _x19 h3
  have h5 : ¬ p false 1 5 := fun t => c446 h _x6 h2 _x13 _x19 t _x11
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h8 : ¬ p true 1 6 := fun t => c7769 h t h7 h6 _x33 _x25 _x42 _x35 _x26 _x34 _x29 _x30 _x38
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c7770 h t h8 h7 h1 _x33 _x25 _x42 _x35 _x26 _x34 _x29)
  have h10 : ¬ p true 4 6 := fun t => c615 h h9 _x26 _x38 _x29 _x30 t
  have h11 : ¬ p true 3 6 := fun t => c613 h h9 _x26 h7 _x30 h6 t
  exact c1592 h h1 _x33 _x34 _x35 h8 h11 h10 _x42
theorem c7772 (_x27 : p true 0 6) (_x32 : ¬ p true 1 6) (_x40 : p true 4 5) (_x33 : ¬ p true 2 3) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x26 : p true 0 5) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : ¬ p true 0 2 := fun t => c5792 h h0 _x29 _x38 t
  have h2 : ¬ p true 4 6 := fun t => c615 h _x27 _x26 _x38 _x29 _x30 t
  have h3 : ¬ p true 3 6 := fun t => c619 h _x27 _x26 _x40 _x30 _x29 t
  exact c1592 h h1 _x33 _x34 _x35 _x32 h3 h2 _x42
theorem c7773 (_x11 : p false 1 6) (_x35 : ¬ p true 2 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : ¬ p false 0 5 := fun t => c7742 h t _x3 _x28 _x29 _x9 _x17
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c7768 h t _x35 _x3 _x28 _x29 _x9 _x17)
  have h5 : ¬ p true 2 3 := fun t => c131 h h3 h4 h1 _x28 t h0
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p true 0 2 := fun t => c5792 h h6 _x29 h0 t
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p true 5 6 := fun t => c7751 h t _x35 _x3 _x28 _x29 _x9 _x17
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h12 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h15 : ¬ p false 4 5 := fun t => c7771 h t _x11 h5 h4 h9 _x35 h3 h12 h13 h14 _x29 h1 h0
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h17 : ¬ p true 1 6 := fun t => c7653 h t h15 h16 h7 h9 h4 _x3 _x28 _x29 _x9 _x17
  have h18 : ¬ p true 0 6 := fun t => c7772 h t h17 h16 h5 h9 _x35 h3 h12 _x29 h1 h0
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c1594 h h7 h5 h12 _x35 h18 h17 t h9)
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c1595 h h7 h5 h12 _x35 h18 h17 t h9)
  have h21 : ¬ p true 1 5 := fun t => c7770 h h18 h17 t h7 h5 h4 h9 _x35 h3 h12 _x29
  have h22 : ¬ p true 0 1 := fun t => c511 h h3 t _x29 h20 h19 h16
  have h23 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h21)
  have h24 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h22)
  have h25 : ¬ p false 0 4 := fun t => c478 h h14 t h13 h11 h23 _x11
  have h26 : ¬ p false 1 3 := fun t => c322 h h14 h8 h6 t h23 h10
  have h27 : ¬ p false 4 6 := fun t => c406 h h14 h24 h23 h11 h13 t
  have h28 : ¬ p false 3 6 := fun t => c286 h h14 h24 h23 h11 h6 t
  exact c1624 h _x3 h26 _x17 h28 h25 _x9 h15 h27
theorem c7774 (_x35 : ¬ p true 2 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 0 5 := fun t => c7742 h t _x3 _x28 _x29 _x9 _x17
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h8 : ¬ p true 5 6 := fun t => c7751 h t _x35 _x3 _x28 _x29 _x9 _x17
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c7768 h t _x35 _x3 _x28 _x29 _x9 _x17)
  have h10 : ¬ p true 2 3 := fun t => c131 h h1 h9 h5 _x28 t h6
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : ¬ p true 0 2 := fun t => c5792 h h11 _x29 h6 t
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h14 : ¬ p false 1 6 := fun t => c7773 h t _x35 _x3 _x28 _x29 _x9 _x17
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : ¬ p true 3 6 := fun t => c593 h h1 h9 h5 h15 t h6
  have h17 : ¬ p true 4 6 := fun t => c607 h h1 h9 t h15 _x29 h6
  have h18 : ¬ p true 4 5 := fun t => c7660 h h15 t h8 h10 h1 _x35 h9 h2 h3 _x29 h5 h6
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h20 : p true 0 6 := Classical.byContradiction (fun t => c1593 h h12 h10 h3 _x35 t h16 h17 h8)
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h22 : ¬ p false 3 4 := fun t => c650 h h4 h13 h7 h21 t h19
  have h23 : ¬ p true 3 4 := fun t => c617 h h20 h1 h6 t h5 h15
  exact c16 h h22 h23
theorem c7776 (_x1 : ¬ p false 0 1) (_x11 : ¬ p false 1 6) (_x19 : ¬ p false 4 5) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x12 : p false 2 3) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x5 : ¬ p false 0 5) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c5120 h _x11 _x15 _x1 _x17 _x14 _x6 _x5 _x19 _x4 t _x12)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1321 h _x1 t _x9 _x11 _x5 _x14 _x17 _x19)
  exact c258 h _x6 _x4 _x16 h1 h0 _x15
theorem c7777 (_x1 : p false 0 1) (_x20 : p false 4 6) (_x19 : ¬ p false 4 5) (_x14 : ¬ p false 2 5) (_x18 : p false 3 6) (_x12 : p false 2 3) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c5119 h _x1 _x17 _x14 _x20 _x18 _x6 _x5 _x13 _x19 _x4 t _x12)
  exact c146 h _x6 _x1 h0 _x13 _x16 _x18
theorem c7778 (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x27 : ¬ p true 0 6) (_x32 : p true 1 6) (_x12 : p false 2 3) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h2 t
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c1843 h _x25 _x34 _x37 t _x27 _x36 _x39 _x42)
  have h12 : ¬ p false 2 5 := fun t => c714 h h9 h6 h5 _x12 t h10
  have h13 : ¬ p false 4 5 := fun t => c622 h h9 h4 _x12 h5 t h10
  have h14 : ¬ p true 4 6 := fun t => c559 h h7 _x24 _x29 _x32 t h11
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h16 : ¬ p false 0 1 := fun t => c7777 h t h15 h13 h12 h0 _x12 h5 h6 _x5 h8 h9 _x17
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c7776 h h16 t h13 h12 h1 _x12 h5 h6 _x5 h9 _x9 _x17)
  have h18 : ¬ p false 1 3 := fun t => c256 h h9 h6 h8 _x12 t h17
  have h19 : ¬ p false 1 2 := fun t => c260 h h9 h6 h5 _x12 t h17
  exact c1336 h h16 h19 h18 _x9 _x5 h12 _x17 h13
theorem c7779 (_x11 : p false 1 6) (_x19 : ¬ p false 4 5) (_x15 : p false 2 6) (_x12 : p false 2 3) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x5 : ¬ p false 0 5) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h0 t
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c7749 h _x11 _x19 t _x12 _x16 h2 _x4 _x15 _x5 _x29 _x9 _x17)
  have h6 : ¬ p false 1 3 := fun t => c256 h h4 _x4 h3 _x12 t _x11
  have h7 : ¬ p false 1 2 := fun t => c260 h h4 _x4 _x16 _x12 t _x11
  have h8 : ¬ p false 0 1 := fun t => c178 h _x4 t _x11 _x15 _x12 _x16
  have h9 : ¬ p false 2 5 := fun t => c714 h h4 _x4 _x16 _x12 t h5
  exact c1336 h h8 h7 h6 _x9 _x5 h9 _x17 _x19
theorem c7780 (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x20 : p false 4 6) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x12 : p false 2 3) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x5 : ¬ p false 0 5) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c7779 h t _x19 _x15 _x12 _x16 _x4 _x5 _x29 _x9 _x17
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h3 : ¬ p false 0 1 := fun t => c7777 h t _x20 _x19 _x14 _x18 _x12 _x16 _x4 _x5 h1 h2 _x17
  exact c7776 h h3 h0 _x19 _x14 _x15 _x12 _x16 _x4 _x5 h2 _x9 _x17
theorem c7781 (_x19 : ¬ p false 4 5) (_x20 : p false 4 6) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x12 : p false 2 3) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x5 : ¬ p false 0 5) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : ¬ p false 1 6 := fun t => c7779 h t _x19 _x15 _x12 _x16 _x4 _x5 _x29 _x9 _x17
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c7780 h t _x19 _x20 _x18 _x15 _x12 _x16 _x4 _x5 _x29 _x9 _x17)
  have h4 : ¬ p false 5 6 := fun t => c714 h h1 _x4 _x16 _x12 h3 t
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c7750 h t h2 _x19 h4 _x16 _x4 _x15 h3 _x5 h1 _x9 _x17)
  have h6 : ¬ p false 1 3 := fun t => c158 h h1 h5 t _x16 h0 _x15
  have h7 : ¬ p false 1 2 := fun t => c146 h h1 h5 t h0 _x16 _x18
  exact c1313 h h7 h6 _x9 h2 _x5 _x17 _x19 h4
theorem c7782 (_x11 : ¬ p false 1 6) (_x14 : ¬ p false 2 5) (_x21 : ¬ p false 5 6) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 0 1 := fun t => c4878 h _x18 _x14 _x11 _x21 _x15 _x13 _x19 _x16 _x5 _x4 _x2 t
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1320 h h0 t _x9 _x11 _x5 _x14 _x17 _x21)
  exact c6469 h h1 _x20 _x5 _x14 h0 _x4 _x21 _x15 _x18 _x12 _x2 _x17
theorem c7783 (_x32 : p true 1 6) (_x12 : p false 2 3) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h0 t
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p false 0 5 := fun t => c7742 h t _x3 _x28 _x29 _x9 _x17
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c7774 h t _x3 _x28 _x29 _x9 _x17)
  have h8 : ¬ p true 3 4 := fun t => c123 h h5 h3 t h6 _x28 h7
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p true 0 4 := fun t => c129 h t h3 h0 h7 _x28 h6
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h15 : ¬ p true 0 6 := fun t => c365 h t h3 h0 h7 _x28 _x32
  have h16 : ¬ p true 2 6 := fun t => c353 h h5 h3 _x29 _x32 t h7
  have h17 : ¬ p true 3 6 := fun t => c367 h h5 h3 t _x32 _x28 h7
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c7778 h t h17 h16 h15 _x32 _x12 h8 h10 h4 h3 h12 _x29 _x9 _x17)
  have h21 : ¬ p true 4 6 := fun t => c553 h h5 h3 _x29 h6 t h20
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h21)
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c7781 h t h22 h19 h18 _x12 h9 h11 h4 _x29 _x9 _x17)
  have h24 : ¬ p false 5 6 := fun t => c622 h h14 h2 _x12 h9 h23 t
  have h25 : ¬ p false 2 5 := fun t => c722 h h14 h11 h23 t _x12 h19
  have h26 : p false 1 6 := Classical.byContradiction (fun t => c7782 h t h25 h24 h23 h22 h19 h18 h2 _x12 h9 h11 h4 h13 _x9 _x17)
  have h27 : ¬ p false 1 3 := fun t => c256 h h14 h11 h13 _x12 t h26
  have h28 : ¬ p false 1 2 := fun t => c260 h h14 h11 h9 _x12 t h26
  have h29 : ¬ p false 0 1 := fun t => c178 h h11 t h26 h18 _x12 h9
  exact c1335 h h29 h28 h27 _x9 h4 h25 _x17 h24
theorem c7784 (_x19 : p false 4 5) (_x12 : p false 2 3) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p false 0 5 := fun t => c7742 h t _x3 _x28 _x29 _x9 _x17
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c7774 h t _x3 _x28 _x29 _x9 _x17)
  have h6 : ¬ p true 3 4 := fun t => c123 h h3 h1 t h4 _x28 h5
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p true 0 4 := fun t => c129 h t h1 h8 h5 _x28 h4
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : ¬ p true 1 6 := fun t => c7783 h t _x12 _x3 _x28 _x29 _x9 _x17
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p false 1 2 := fun t => c260 h h0 h10 h7 _x12 t h12
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h15 : ¬ p false 1 3 := fun t => c256 h h0 h10 h14 _x12 t h12
  have h16 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h8 t
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h18 : ¬ p false 5 6 := fun t => c622 h h0 h17 _x12 h7 _x19 t
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h20 : ¬ p true 4 6 := fun t => c553 h h3 h1 _x29 h4 t h19
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h20)
  have h22 : ¬ p false 0 1 := fun t => c188 h h17 t h12 h21 h7 _x12
  have h23 : p true 0 1 := Classical.byContradiction (fun t => c1 h h22 t)
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c1335 h h22 h13 h15 _x9 h2 t _x17 h18)
  have h25 : ¬ p true 3 6 := fun t => c269 h h1 h23 _x28 h5 h19 t
  have h26 : ¬ p false 3 6 := fun t => c650 h h0 h17 h24 _x19 h7 t
  exact c18 h h26 h25
theorem c7785 (_x12 : p false 2 3) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p false 0 5 := fun t => c7742 h t _x3 _x28 _x29 _x9 _x17
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c7774 h t _x3 _x28 _x29 _x9 _x17)
  have h5 : ¬ p true 3 4 := fun t => c123 h h2 h0 t h3 _x28 h4
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p true 0 4 := fun t => c129 h t h0 h7 h4 _x28 h3
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h11 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h7 t
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : ¬ p true 1 6 := fun t => c7783 h t _x12 _x3 _x28 _x29 _x9 _x17
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p false 1 2 := fun t => c260 h h10 h9 h6 _x12 t h14
  have h16 : ¬ p false 4 5 := fun t => c7784 h t _x12 _x3 _x28 _x29 _x9 _x17
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h18 : ¬ p false 2 6 := fun t => c7779 h h14 h16 t _x12 h6 h9 h1 _x29 _x9 _x17
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h20 : ¬ p true 4 6 := fun t => c785 h _x29 _x28 h19 t h17 h7
  have h21 : ¬ p true 3 6 := fun t => c821 h h3 _x29 t h19 h4 h17
  have h22 : ¬ p true 5 6 := fun t => c349 h h2 h0 _x29 _x28 h19 t
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h20)
  have h24 : ¬ p true 0 1 := fun t => c6491 h h15 h9 h22 h13 h21 h16 h20 h3 h1 h0 t _x12 h11 _x17 _x29
  have h25 : ¬ p false 0 1 := fun t => c188 h h12 t h14 h23 h6 _x12
  exact c1 h h25 h24
theorem c7787 (_x42 : p true 5 6) (_x39 : ¬ p true 3 6) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x35 : p true 2 5) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c347 h t _x24 _x29 _x28 _x35 _x42
  have h1 : ¬ p true 2 6 := fun t => c349 h _x26 _x24 _x29 _x28 t _x42
  have h2 : ¬ p true 1 6 := fun t => c357 h _x26 _x24 _x33 _x28 t _x42
  exact c1846 h _x25 _x34 _x37 _x40 h0 h2 h1 _x39
theorem c7788 (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x40 : ¬ p true 4 5) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x35 : p true 2 5) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c1842 h _x25 _x34 _x37 _x40 t _x36 _x39 _x42)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c1843 h _x25 _x34 _x37 _x40 t _x36 _x39 _x42)
  exact c365 h h1 _x24 _x38 _x35 _x28 h0
theorem c7789 (_x39 : ¬ p true 3 6) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x35 : p true 2 5) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 5 6 := fun t => c7787 h t _x39 _x40 _x33 _x37 _x25 _x35 _x26 _x24 _x34 _x28 _x29
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c7788 h t h0 _x39 _x40 _x37 _x25 _x35 _x24 _x34 _x28 _x38)
  have h2 : ¬ p true 1 6 := fun t => c301 h _x24 _x22 t h1 _x35 _x38
  have h3 : ¬ p true 0 6 := fun t => c379 h t _x26 _x38 _x29 _x28 h1
  exact c1844 h _x25 _x34 _x37 _x40 h3 h2 _x39 h0
theorem c7790 (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x35 : p true 2 5) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c7789 h t _x22 _x40 _x33 _x37 _x25 _x35 _x26 _x24 _x34 _x28 _x29 _x38)
  have h1 : ¬ p true 1 6 := fun t => c367 h _x26 _x24 h0 t _x28 _x35
  have h2 : ¬ p true 2 6 := fun t => c283 h _x26 _x22 _x29 h0 t _x35
  have h3 : ¬ p true 5 6 := fun t => c269 h _x24 _x22 _x28 _x35 t h0
  have h4 : ¬ p true 0 6 := fun t => c375 h t _x26 _x35 _x28 _x29 h0
  exact c1845 h _x25 _x34 _x37 _x40 h4 h1 h2 h3
theorem c7791 (_x42 : ¬ p true 5 6) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x39 : p true 3 6) (_x11 : p false 1 6) (_x1 : p false 0 1) (_x40 : ¬ p true 4 5) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c1845 h _x25 _x34 _x37 _x40 _x27 _x32 t _x42)
  have h5 : ¬ p false 2 5 := fun t => c426 h h2 _x1 _x11 h3 t _x13
  have h6 : ¬ p false 1 3 := fun t => c502 h _x6 _x1 t h1 h0 h3
  have h7 : ¬ p false 1 2 := fun t => c382 h _x6 _x1 t _x13 h0 h3
  have h8 : ¬ p true 1 5 := fun t => c369 h _x26 _x24 _x39 h4 _x28 t
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : ¬ p false 2 6 := fun t => c414 h h2 _x1 h9 h3 t _x13
  have h11 : ¬ p false 3 6 := fun t => c530 h _x6 _x1 h9 h0 h1 t
  exact c7569 h h10 h6 h1 h5 h7 _x11 h11 _x1 h3 _x28 _x13 _x30 _x17
theorem c7792 (_x39 : p true 3 6) (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) (_x35 : p true 2 5) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 0 4 := fun t => c129 h t h0 h2 _x35 _x28 _x30
  have h4 : ¬ p true 3 4 := fun t => c123 h h1 h0 t _x30 _x28 _x35
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : ¬ p true 4 5 := fun t => c115 h h1 h0 h5 _x28 _x30 t
  have h7 : ¬ p true 0 1 := fun t => c7790 h t h6 h2 h5 h4 h3 _x35 h1 h0 _x34 _x28 _x29
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h13 : ¬ p true 1 6 := fun t => c367 h h1 h0 _x39 t _x28 _x35
  have h14 : ¬ p true 0 6 := fun t => c375 h t h1 _x35 _x28 _x29 _x39
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c7791 h t h14 h13 _x39 _x11 h8 h6 h4 h3 h1 h0 _x34 _x28 _x13 h12 _x30 _x17)
  have h16 : ¬ p true 2 6 := fun t => c349 h h1 h0 _x29 _x28 t h15
  have h17 : ¬ p true 0 2 := fun t => c7667 h t h16 h15 h13 h1 h6 h3 _x34 _x28 _x29 _x30 h2
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h20 : ¬ p false 1 3 := fun t => c218 h h11 h19 h18 _x11 t h10
  have h21 : ¬ p false 1 5 := fun t => c460 h h11 h19 h18 _x11 t h9
  have h22 : ¬ p false 2 5 := fun t => c420 h h11 h8 _x11 h18 t h9
  have h23 : ¬ p false 5 6 := fun t => c428 h h19 h8 _x11 t h9 _x13
  have h24 : ¬ p false 3 6 := fun t => c184 h h19 h8 _x11 t h10 _x13
  exact c1680 h _x3 h20 _x12 h24 _x5 h21 h22 h23
theorem c7793 (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) (_x35 : p true 2 5) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 0 4 := fun t => c129 h t h0 h2 _x35 _x28 _x30
  have h4 : ¬ p true 3 4 := fun t => c123 h h1 h0 t _x30 _x28 _x35
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : ¬ p true 4 5 := fun t => c115 h h1 h0 h5 _x28 _x30 t
  have h7 : ¬ p true 0 1 := fun t => c7790 h t h6 h2 h5 h4 h3 _x35 h1 h0 _x34 _x28 _x29
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h12 : ¬ p true 3 6 := fun t => c7792 h t _x11 _x12 _x35 _x5 _x3 _x34 _x28 _x13 _x29 _x30 _x17
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p true 5 6 := fun t => c7787 h t h12 h6 h5 h4 h3 _x35 h1 h0 _x34 _x28 _x29
  have h15 : ¬ p false 0 2 := fun t => c184 h t h8 _x11 h13 h10 _x13
  have h16 : ¬ p false 1 5 := fun t => c530 h h11 h8 t h9 h10 h13
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c7788 h t h14 h12 h6 h4 h3 _x35 h0 _x34 _x28 h2)
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  exact c5083 h h17 h4 h1 h12 h0 _x34 h3 h14 h6 h19 _x28 _x29 h18 h2
theorem c7794 (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : ¬ p false 0 5 := fun t => c7742 h t _x3 _x28 _x29 _x9 _x17
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c7774 h t _x3 _x28 _x29 _x9 _x17)
  have h8 : ¬ p true 0 4 := fun t => c129 h t h4 h3 h7 _x28 h2
  have h9 : ¬ p true 3 4 := fun t => c123 h h6 h4 t h2 _x28 h7
  have h10 : ¬ p false 2 3 := fun t => c7785 h t _x3 _x28 _x29 _x9 _x17
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p true 4 5 := fun t => c115 h h6 h4 h11 _x28 h2 t
  have h13 : ¬ p false 1 6 := fun t => c7793 h t h10 h7 h5 _x3 h0 _x28 h1 _x29 h2 _x17
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p true 0 6 := fun t => c365 h t h4 h3 h7 _x28 h14
  have h16 : ¬ p true 2 6 := fun t => c353 h h6 h4 _x29 h14 t h7
  have h17 : ¬ p true 5 6 := fun t => c357 h h6 h4 h11 _x28 h14 t
  have h18 : ¬ p true 3 6 := fun t => c367 h h6 h4 t h14 _x28 h7
  exact c1843 h h8 h0 h9 h12 h15 h16 h18 h17
theorem c7795 (_x36 : ¬ p true 2 6) (_x24 : p true 0 3) (_x35 : p true 2 5) (_x26 : p true 0 5) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : ¬ p true 0 4 := fun t => c129 h t _x24 h4 _x35 _x28 h5
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : ¬ p false 2 5 := fun t => c704 h h7 h0 h3 h2 t h1
  have h9 : ¬ p true 3 4 := fun t => c123 h _x26 _x24 t h5 _x28 _x35
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c7788 h _x36 _x42 _x39 t h9 h6 _x35 _x24 h11 _x28 h4)
  have h15 : ¬ p false 0 5 := fun t => c684 h t h0 h10 h1 h13 h2
  have h16 : ¬ p true 0 2 := fun t => c77 h _x24 t _x28 h5 h14 h4
  have h17 : ¬ p true 2 3 := fun t => c115 h _x26 _x24 t _x28 h5 h14
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h20 : ¬ p false 4 5 := fun t => c640 h h0 h18 h1 t h2 h3
  have h21 : ¬ p false 0 1 := fun t => c4881 h h7 h0 t h18
  have h22 : ¬ p false 1 6 := fun t => c7779 h t h20 h13 h19 h10 h7 h15 _x29 _x9 _x17
  exact c7776 h h21 h22 h20 h8 h13 h19 h10 h7 h15 h12 _x9 _x17
theorem c7796 (_x24 : p true 0 3) (_x35 : p true 2 5) (_x26 : p true 0 5) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h3 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p true 0 4 := fun t => c129 h t _x24 h7 _x35 _x28 h6
  have h9 : ¬ p true 3 4 := fun t => c123 h _x26 _x24 t h6 _x28 _x35
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h12 : ¬ p false 2 5 := fun t => c704 h h10 h2 h1 h0 t h4
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c7795 h t _x24 _x35 _x26 _x42 _x39 _x28 _x29 _x9 _x17)
  have h14 : ¬ p true 1 6 := fun t => c353 h _x26 _x24 _x29 t h13 _x35
  have h15 : ¬ p true 0 6 := fun t => c379 h t _x26 h7 _x29 _x28 h13
  have h16 : ¬ p true 4 6 := fun t => c813 h h6 _x29 h7 _x35 h13 t
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c1844 h h8 h3 h9 t h15 h14 _x39 _x42)
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h20 : ¬ p false 1 2 := fun t => c246 h h10 h2 h1 h17 t h4
  have h21 : ¬ p true 0 2 := fun t => c77 h _x24 t _x28 h6 h18 h7
  have h22 : ¬ p true 2 3 := fun t => c115 h _x26 _x24 t _x28 h6 h18
  have h23 : ¬ p false 0 5 := fun t => c7726 h h13 h19 h11 h18 h10 t _x24 _x28 _x29 _x9 _x17
  have h24 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h21)
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h22)
  have h26 : ¬ p false 4 5 := fun t => c640 h h2 h24 h4 t h0 h1
  have h27 : ¬ p false 0 1 := fun t => c4881 h h10 h2 t h24
  exact c5122 h h17 h27 _x17 h12 h5 h23 h4 h26 h2 h10 h20 h25
theorem c7797 (_x12 : p false 2 3) (_x7 : ¬ p false 1 2) (_x11 : p false 1 6) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x3 : p false 0 3) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 4 5 := fun t => c670 h _x6 _x3 _x12 _x13 t _x21
  have h1 : ¬ p false 0 1 := fun t => c186 h _x3 t _x11 _x20 _x13 _x12
  exact c5122 h _x11 h1 _x17 _x14 _x6 _x5 _x13 h0 _x3 _x4 _x7 _x12
theorem c7798 (_x11 : p false 1 6) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x40 : p true 4 5) (_x20 : p false 4 6) (_x26 : p true 0 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : ¬ p false 2 5 := fun t => c704 h _x4 _x3 _x18 _x21 t h0
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p false 1 2 := fun t => c246 h _x4 _x3 _x18 _x11 t h0
  have h5 : ¬ p false 2 3 := fun t => c7797 h t h4 _x11 _x5 h1 _x4 _x20 _x21 _x3 h0 h2 _x17
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : ¬ p true 0 2 := fun t => c83 h _x26 t h6 _x29 h3 _x40
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p false 4 5 := fun t => c640 h _x3 h8 h0 t _x21 _x18
  have h10 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t h8
  have h11 : ¬ p false 1 3 := fun t => c216 h _x3 h8 h0 _x20 _x11 t
  exact c1336 h h10 h4 h11 _x9 _x5 h1 _x17 h9
theorem c7799 (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x40 : p true 4 5) (_x20 : p false 4 6) (_x36 : p true 2 6) (_x26 : p true 0 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : ¬ p false 2 5 := fun t => c704 h _x4 _x3 _x18 _x21 t h0
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p false 1 6 := fun t => c7798 h t _x5 _x4 _x40 _x20 _x26 _x21 _x18 _x3 _x29 _x9 _x17
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : ¬ p true 0 2 := fun t => c339 h _x26 t _x36 h5 _x29 h3
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p false 4 5 := fun t => c640 h _x3 h7 h0 t _x21 _x18
  have h9 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t h7
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c1321 h h9 t _x9 h4 _x5 h1 _x17 h8)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c1326 h h9 t _x9 h4 _x5 h1 _x17 h8)
  exact c226 h h2 _x3 h10 h11 h0 _x20
theorem c7800 (_x25 : ¬ p true 0 4) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x24 : ¬ p true 0 3) (_x35 : p true 2 5) (_x26 : p true 0 5) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x3 : p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 4 6 := fun t => c813 h h0 _x29 h1 _x35 _x36 t
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c7799 h t h7 _x40 h3 _x36 _x26 h4 h5 _x3 _x29 _x9 _x17)
  have h9 : ¬ p false 2 3 := fun t => c708 h h8 h7 h6 t h5 h4
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p true 0 2 := fun t => c83 h _x26 t h10 _x29 h0 _x40
  have h12 : ¬ p true 1 6 := fun t => c845 h t h0 _x40 h1 h10 _x36
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1158 h t h11 _x24 _x25 h12 _x39 h2 _x42)
  have h15 : ¬ p false 3 4 := fun t => c636 h h8 h13 h6 t h5 h4
  have h16 : ¬ p true 3 4 := fun t => c51 h _x26 h14 h0 t h10 _x35
  exact c16 h h15 h16
theorem c7801 (_x25 : p true 0 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x26 : p true 0 5) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 4 6 := fun t => c813 h h0 _x29 h1 _x35 _x36 t
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : ¬ p true 2 3 := fun t => c131 h _x26 _x25 h0 _x28 t h1
  have h8 : ¬ p true 0 2 := fun t => c103 h _x25 t _x35 h1 _x29 h0
  have h9 : ¬ p true 3 4 := fun t => c139 h _x26 _x25 t _x29 _x28 _x35
  have h10 : ¬ p true 1 6 := fun t => c473 h _x26 _x25 h0 t _x36 _x35
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h15 : ¬ p false 4 5 := fun t => c670 h h6 h4 h11 h5 t _x21
  have h16 : ¬ p false 0 5 := fun t => c672 h t h4 h11 h5 h3 _x21
  have h17 : ¬ p false 0 1 := fun t => c186 h h4 t h14 h3 h5 h11
  have h18 : ¬ p false 1 3 := fun t => c216 h h4 h12 h5 h3 h14 t
  have h19 : ¬ p false 2 5 := fun t => c682 h h6 h4 h13 h5 t _x21
  have h20 : ¬ p false 1 2 := fun t => c244 h h6 h4 h13 h5 t h14
  exact c1336 h h17 h20 h18 _x9 h16 h19 _x17 h15
theorem c7802 (_x36 : p true 2 6) (_x35 : p true 2 5) (_x26 : p true 0 5) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c7796 h t _x35 _x26 _x42 _x39 _x28 _x29 _x9 _x17
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h4 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p true 0 6 := fun t => c379 h t _x26 h7 _x29 _x28 _x36
  have h9 : ¬ p true 0 4 := fun t => c7801 h t _x36 _x35 _x26 h1 _x28 _x29 _x9 _x17
  have h10 : ¬ p true 4 5 := fun t => c7800 h h9 t _x36 h0 _x35 _x26 _x42 _x39 h3 _x29 _x9 _x17
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p false 0 2 := fun t => c640 h h3 t h5 h11 h1 h2
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p true 3 4 := fun t => c75 h _x26 h13 _x28 h6 t h7
  have h15 : ¬ p true 1 6 := fun t => c339 h _x26 h13 _x36 t _x29 h7
  exact c1844 h h9 h4 h14 h10 h8 h15 _x39 _x42
theorem c7803 (_x40 : ¬ p true 4 5) (_x25 : ¬ p true 0 4) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x26 : p true 0 5) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x3 : p false 0 3) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p false 0 2 := fun t => c640 h _x3 t _x13 h2 h0 h1
  have h4 : ¬ p false 2 3 := fun t => c670 h _x6 _x3 t _x13 h2 h0
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h7 : ¬ p true 3 4 := fun t => c75 h _x26 h5 _x28 _x30 t _x38
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c1842 h _x25 _x34 h7 _x40 t _x36 _x39 _x42)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c1843 h _x25 _x34 h7 _x40 t _x36 _x39 _x42)
  exact c377 h h9 _x26 _x35 h6 _x29 h8
theorem c7804 (_x23 : p true 0 2) (_x40 : p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : ¬ p true 2 3 := fun t => c83 h _x26 _x23 t _x29 _x30 _x40
  exact c12 h h0 h1
theorem c7805 (_x20 : p false 4 6) (_x16 : p false 3 4) (_x40 : p true 4 5) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x26 : p true 0 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : ¬ p true 0 2 := fun t => c7804 h t _x40 _x26 _x29 h2 h1
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p false 0 5 := fun t => c636 h t h4 h0 _x16 _x18 _x21
  have h6 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t h4
  have h7 : ¬ p false 4 5 := fun t => c640 h _x3 h4 h0 t _x21 _x18
  have h8 : ¬ p false 2 5 := fun t => c704 h _x4 _x3 _x18 _x21 t h0
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h10 : ¬ p false 1 3 := fun t => c6887 h t _x18 h9 h7 _x17 _x3 h5 _x4 h4 _x20 _x15 h6 _x16
  have h11 : ¬ p false 1 6 := fun t => c7798 h t h5 _x4 _x40 _x20 _x26 _x21 _x18 _x3 _x29 _x9 _x17
  exact c1321 h h6 h10 _x9 h11 h5 h8 _x17 h7
theorem c7806 (_x33 : p true 2 3) (_x40 : p true 4 5) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x26 : p true 0 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : ¬ p true 0 2 := fun t => c7804 h t _x40 _x26 _x29 h2 h1
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p false 0 1 := fun t => c4881 h _x4 h0 t h4
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h8 : ¬ p false 4 5 := fun t => c640 h h0 h4 h7 t _x21 _x18
  have h9 : ¬ p true 3 4 := fun t => c51 h _x26 h6 h2 t _x33 _x35
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : ¬ p false 4 6 := fun t => c7805 h t h10 _x40 _x4 _x15 _x26 _x21 _x18 h0 _x29 _x9 _x17
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p true 1 6 := fun t => c747 h t _x28 _x33 h1 _x40 h12
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p false 1 3 := fun t => c232 h _x4 h0 t h14 _x15 h7
  exact c7584 h h10 h15 _x15 h8 h5 h0 _x21 h14 _x29 _x9 _x17
theorem c7807 (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : ¬ p false 1 6 := fun t => c7779 h t _x19 _x15 _x12 _x16 _x4 _x5 _x29 _x9 _x17
  exact c7776 h _x1 h1 _x19 _x14 _x15 _x12 _x16 _x4 _x5 h0 _x9 _x17
theorem c7808 (_x25 : ¬ p true 0 4) (_x35 : p true 2 5) (_x26 : p true 0 5) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 2 6 := fun t => c7802 h t _x35 _x26 _x42 _x39 _x28 _x29 _x9 _x17
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h5 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : ¬ p false 2 5 := fun t => c704 h h10 h4 h3 h2 t h6
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c7803 h t _x25 h0 _x35 _x26 _x42 _x39 h4 h5 _x28 h6 h7 _x29 h8 h9)
  have h13 : ¬ p true 0 2 := fun t => c7804 h t h12 _x26 _x29 h8 h9
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h15 : ¬ p false 4 5 := fun t => c640 h h4 h14 h6 t h2 h3
  have h16 : ¬ p false 0 1 := fun t => c4881 h h10 h4 t h14
  have h17 : ¬ p true 2 3 := fun t => c7806 h t h12 h10 h1 _x35 _x26 h2 h3 _x28 _x29 _x9 _x17
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h19 : ¬ p false 0 5 := fun t => c708 h t h10 h6 h18 h3 h2
  have h20 : ¬ p false 4 6 := fun t => c6480 h h19 h11 h10 h1 h3 t h15 h4 h18 h14 _x17
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h20 t)
  have h22 : ¬ p false 3 4 := fun t => c7807 h t h19 h18 h16 h15 h11 h10 h1 _x29 _x9 _x17
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c16 h h22 t)
  have h24 : ¬ p true 1 6 := fun t => c4569 h h12 h9 t h21 _x35 _x29 h5 h23 _x26
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h24)
  have h26 : ¬ p false 1 2 := fun t => c246 h h10 h4 h3 h25 t h6
  exact c5122 h h25 h16 _x17 h11 h7 h19 h6 h15 h4 h10 h26 h18
theorem c7809 (_x11 : p false 1 6) (_x19 : ¬ p false 4 5) (_x16 : p false 3 4) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x3 : p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : ¬ p false 0 1 := fun t => c180 h _x3 t _x11 _x15 h0 _x16
  have h3 : ¬ p false 1 3 := fun t => c214 h h1 _x2 h0 _x16 t _x11
  exact c7584 h _x16 h3 _x15 _x19 h2 _x3 _x21 _x11 _x29 _x9 _x17
theorem c7810 (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c1321 h _x1 t _x9 _x11 _x5 _x14 _x17 _x19)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c1326 h _x1 t _x9 _x11 _x5 _x14 _x17 _x19)
  exact c226 h h1 _x3 h2 h3 h0 _x20
theorem c7811 (_x35 : p true 2 5) (_x26 : p true 0 5) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p true 2 6 := fun t => c7802 h t _x35 _x26 _x42 _x39 _x28 _x29 _x9 _x17
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c7808 h t _x35 _x26 _x42 _x39 _x28 _x29 _x9 _x17)
  have h10 : ¬ p true 2 3 := fun t => c131 h _x26 h9 h5 _x28 t h6
  have h11 : ¬ p true 0 2 := fun t => c103 h h9 t _x35 h6 _x29 h5
  have h12 : ¬ p true 3 4 := fun t => c139 h _x26 h9 t _x29 _x28 _x35
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h16 : ¬ p false 4 5 := fun t => c670 h h4 h2 h13 h3 t h0
  have h17 : ¬ p false 2 5 := fun t => c682 h h4 h2 h15 h3 t h0
  have h18 : ¬ p false 0 5 := fun t => c636 h t h14 h3 h15 h1 h0
  have h19 : ¬ p false 1 6 := fun t => c7809 h t h16 h15 h14 h8 h0 h2 _x29 _x9 _x17
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h21 : ¬ p true 4 6 := fun t => c607 h _x26 h9 t h20 _x29 h6
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h21)
  have h23 : p false 0 1 := Classical.byContradiction (fun t => c7810 h t h22 h19 h18 h17 h16 h2 _x29 _x9 _x17)
  have h24 : ¬ p false 1 2 := fun t => c148 h h2 h23 t h3 h22 h1
  have h25 : ¬ p false 1 3 := fun t => c158 h h4 h23 t h15 h3 h8
  exact c1316 h h24 h25 _x9 h19 h18 h17 _x17 h16
theorem c7812 (_x32 : p true 1 6) (_x40 : p true 4 5) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x35 : ¬ p true 2 5) (_x26 : p true 0 5) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c607 h _x26 _x25 t _x32 _x29 _x38
  have h1 : ¬ p true 0 6 := fun t => c605 h t _x25 _x40 _x38 _x29 _x32
  exact c1593 h _x23 _x33 _x34 _x35 h1 _x39 h0 _x42
theorem c7813 (_x26 : p true 0 5) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h3 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p true 2 5 := fun t => c7811 h t _x26 _x42 _x39 _x28 _x29 _x9 _x17
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c704 h t h2 h1 h0 h9 h4
  have h11 : ¬ p false 3 4 := fun t => c682 h h5 h2 t h4 h9 h0
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h14 : ¬ p true 2 3 := fun t => c131 h _x26 h12 h6 _x28 t h7
  have h15 : ¬ p true 0 2 := fun t => c75 h _x26 t _x28 h6 h13 h7
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h17 : ¬ p false 4 5 := fun t => c670 h h5 h2 h16 h4 t h0
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h19 : ¬ p true 1 6 := fun t => c7812 h t h18 h15 h14 h12 h8 _x26 _x42 _x39 h3 _x29 h7
  have h20 : p true 0 6 := Classical.byContradiction (fun t => c1595 h h15 h14 h3 h8 t h19 _x39 _x42)
  exact c7772 h h20 h19 h18 h14 _x42 h8 _x26 h3 _x29 h6 h7
theorem c7815 (_x11 : p false 1 6) (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x4 : ¬ p false 0 4) (_x12 : p false 2 3) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x5 : p false 0 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 1 := fun t => c302 h _x5 t _x11 _x18 _x12 _x14
  have h1 : ¬ p false 1 5 := fun t => c358 h _x6 _x3 _x12 _x14 t _x11
  exact c7611 h _x11 _x4 _x20 _x16 _x14 _x12 _x5 _x3 _x19 h0 h1 _x21 _x6
theorem c7816 (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x11 : ¬ p false 1 6) (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x21 : p false 5 6) (_x3 : p false 0 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c1268 h _x1 t _x10 _x11 _x4 _x16 _x19 _x20)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c1273 h _x1 t _x10 _x11 _x4 _x16 _x19 _x20)
  exact c346 h _x6 _x3 h0 h1 _x14 _x21
theorem c7817 (_x1 : ¬ p false 0 1) (_x11 : ¬ p false 1 6) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x20 : ¬ p false 4 6) (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c7816 h t _x1 _x11 _x14 _x20 _x4 _x16 _x19 _x21 _x3 _x6)
  have h1 : ¬ p false 1 3 := fun t => c344 h _x3 _x2 _x15 _x21 h0 t
  have h2 : ¬ p false 1 2 := fun t => c316 h _x3 _x2 t h0 _x21 _x18
  exact c1278 h _x1 h2 h1 _x11 _x4 _x16 _x19 _x20
theorem c7818 (_x14 : p false 2 5) (_x15 : p false 2 6) (_x20 : ¬ p false 4 6) (_x4 : ¬ p false 0 4) (_x12 : p false 2 3) (_x16 : ¬ p false 3 4) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x5 : p false 0 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 6 := fun t => c7815 h t _x14 _x20 _x4 _x12 _x16 _x19 _x5 _x21 _x18 _x3 _x6
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c7817 h t h0 _x14 _x15 _x20 _x4 _x16 _x2 _x19 _x21 _x18 _x3 _x6)
  have h2 : ¬ p false 1 3 := fun t => c276 h _x5 h1 t _x12 _x15 _x21
  have h3 : ¬ p false 1 5 := fun t => c294 h _x3 h1 t _x21 _x15 _x12
  have h4 : ¬ p false 1 2 := fun t => c268 h _x3 h1 t _x14 _x21 _x18
  exact c1263 h h4 h2 h3 h0 _x4 _x16 _x19 _x20
theorem c7819 (_x12 : p false 2 3) (_x25 : p true 0 4) (_x23 : ¬ p true 0 2) (_x37 : p true 3 4) (_x19 : ¬ p false 4 5) (_x26 : ¬ p true 0 5) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x3 : p false 0 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : ¬ p false 3 4 := fun t => c636 h h0 h3 _x13 t h2 h1
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : ¬ p false 0 4 := fun t => c708 h h0 t _x13 _x12 h2 h1
  have h7 : ¬ p false 4 6 := fun t => c672 h h0 _x3 _x12 _x13 t h1
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p true 2 6 := fun t => c785 h _x29 _x28 t h8 h5 _x38
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : ¬ p false 2 5 := fun t => c7818 h t h10 h7 h6 _x12 h4 h3 _x19 h0 h1 h2 _x3 _x6
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c109 h _x25 t _x29 _x28 h12 h5
  have h14 : ¬ p true 0 1 := fun t => c31 h _x25 t _x28 h12 _x38 _x37
  have h15 : ¬ p true 1 6 := fun t => c767 h t _x28 h12 _x38 _x37 h8
  exact c1155 h h14 _x23 h13 _x26 h15 h9 _x39 _x42
theorem c7820 (_x41 : p true 4 6) (_x24 : ¬ p true 0 3) (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x40 : p true 4 5) (_x26 : ¬ p true 0 5) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 6 := fun t => c747 h t _x28 _x33 _x38 _x40 _x41
  have h1 : ¬ p true 2 6 := fun t => c785 h _x29 _x28 t _x41 _x40 _x38
  exact c1155 h _x22 _x23 _x24 _x26 h0 h1 _x39 _x42
theorem c7821 (_x35 : p true 2 5) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x23 : ¬ p true 0 2) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x26 : ¬ p true 0 5) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 1 := fun t => c25 h _x25 t _x28 _x33 _x38 _x40
  have h1 : ¬ p true 0 3 := fun t => c109 h _x25 t _x29 _x28 _x35 _x40
  have h2 : ¬ p true 4 6 := fun t => c7820 h t h1 h0 _x33 _x23 _x40 _x26 _x42 _x39 _x28 _x29 _x38
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c1152 h h0 _x23 h1 _x26 t _x39 h2 _x42)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c1153 h h0 _x23 h1 _x26 t _x39 h2 _x42)
  exact c807 h h4 _x29 _x37 _x40 _x35 h3
theorem c7822 (_x25 : p true 0 4) (_x23 : ¬ p true 0 2) (_x37 : p true 3 4) (_x19 : ¬ p false 4 5) (_x26 : ¬ p true 0 5) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x3 : p false 0 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : ¬ p false 2 3 := fun t => c7819 h t _x25 _x23 _x37 _x19 _x26 _x42 _x39 _x3 _x28 _x13 _x6 _x29 _x38
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p true 0 1 := fun t => c25 h _x25 t _x28 h4 _x38 h0
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : ¬ p true 2 5 := fun t => c7821 h t h4 _x25 _x23 _x37 h0 _x26 _x42 _x39 _x28 _x29 _x38
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p false 4 6 := fun t => c702 h h1 _x3 h2 t _x13 h8
  have h10 : ¬ p true 2 6 := fun t => c4194 h _x28 _x13 _x30 h0 _x29 t h8 _x38 h1 _x3
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c7820 h h11 t h5 h4 _x23 h0 _x26 _x42 _x39 _x28 _x29 _x38)
  have h14 : ¬ p false 1 5 := fun t => c288 h _x3 h6 t h8 h12 h2
  have h15 : ¬ p true 1 5 := fun t => c117 h _x25 h13 h4 _x28 t h0
  exact c10 h h14 h15
theorem c7823 (_x23 : ¬ p true 0 2) (_x37 : p true 3 4) (_x19 : ¬ p false 4 5) (_x26 : ¬ p true 0 5) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x3 : p false 0 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : ¬ p true 0 4 := fun t => c7822 h t _x23 _x37 _x19 _x26 _x42 _x39 _x3 _x28 _x13 _x6 _x29 _x30 _x38
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : ¬ p false 2 5 := fun t => c704 h h6 _x3 h3 h2 t _x13
  have h8 : ¬ p false 2 3 := fun t => c708 h h1 h6 _x13 t h3 h2
  have h9 : ¬ p false 0 1 := fun t => c4881 h h6 _x3 t h4
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h13 : ¬ p true 0 3 := fun t => c55 h t h12 _x30 h0 h10 h11
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c7477 h t _x23 h13 h5 _x26 h10 h0 _x42 _x28 _x29 _x30 _x38)
  have h15 : ¬ p true 2 6 := fun t => c807 h h14 _x29 _x37 h0 h10 t
  have h16 : ¬ p true 4 6 := fun t => c767 h h14 _x28 h10 _x38 _x37 t
  exact c1137 h _x23 h13 h5 _x26 h15 _x39 h16 _x42
theorem c7824 (_x37 : p true 3 4) (_x19 : ¬ p false 4 5) (_x26 : ¬ p true 0 5) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x3 : p false 0 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c7823 h t _x37 _x19 _x26 _x42 _x39 _x3 _x28 _x13 _x6 _x29 _x30 _x38)
  have h4 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 h3
  have h5 : ¬ p true 0 3 := fun t => c77 h t h3 _x28 _x30 h0 _x38
  have h6 : ¬ p true 0 4 := fun t => c73 h t h3 _x28 _x29 _x38 h0
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h9 : ¬ p true 0 1 := fun t => c57 h h3 t _x30 h0 _x38 h7
  have h10 : ¬ p false 2 5 := fun t => c704 h h8 _x3 h2 h1 t _x13
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c7522 h _x39 t h9 h5 h6 _x26 h0 _x42 _x28 _x29 _x30 _x38)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h13 : ¬ p true 2 6 := fun t => c807 h h11 _x29 _x37 h0 h12 t
  exact c5072 h h13 h12 _x39 _x37 _x42 h9 h6 h5 _x28 _x26 _x38
theorem c7825 (_x19 : ¬ p false 4 5) (_x26 : ¬ p true 0 5) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x3 : p false 0 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 3 4 := fun t => c7824 h t _x19 _x26 _x42 _x39 _x3 _x28 _x13 _x6 _x29 _x30 _x38
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : ¬ p false 0 2 := fun t => c636 h h0 t _x13 h5 h2 h1
  have h7 : ¬ p false 2 6 := fun t => c684 h h0 _x3 h5 _x13 t h1
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h10 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 h8
  have h11 : ¬ p true 0 3 := fun t => c77 h t h8 _x28 _x30 h3 _x38
  have h12 : ¬ p true 0 4 := fun t => c73 h t h8 _x28 _x29 _x38 h3
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h14 : ¬ p true 0 1 := fun t => c57 h h8 t _x30 h3 _x38 h13
  have h15 : ¬ p true 1 6 := fun t => c845 h t _x30 h3 _x38 h13 h9
  exact c7522 h _x39 h15 h14 h11 h12 _x26 h3 _x42 _x28 _x29 _x30 _x38
theorem c7826 (_x40 : p true 4 5) (_x36 : p true 2 6) (_x33 : p true 2 3) (_x23 : p true 0 2) (_x26 : ¬ p true 0 5) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c77 h t _x23 _x28 _x30 _x40 _x38
  have h1 : ¬ p true 0 4 := fun t => c73 h t _x23 _x28 _x29 _x38 _x40
  have h2 : ¬ p true 0 1 := fun t => c57 h _x23 t _x30 _x40 _x38 _x33
  have h3 : ¬ p true 1 6 := fun t => c845 h t _x30 _x40 _x38 _x33 _x36
  exact c7522 h _x39 h3 h2 h0 h1 _x26 _x40 _x42 _x28 _x29 _x30 _x38
theorem c7827 (_x4 : p false 0 4) (_x22 : ¬ p true 0 1) (_x12 : ¬ p false 2 3) (_x19 : p false 4 5) (_x26 : ¬ p true 0 5) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x3 : p false 0 3) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h3 : ¬ p false 2 6 := fun t => c698 h h2 _x3 h1 t _x13 _x19
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : ¬ p false 0 2 := fun t => c640 h _x3 t _x13 _x19 h6 h1
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h10 : ¬ p false 2 5 := fun t => c704 h _x4 _x3 h1 h6 t _x13
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h12 : ¬ p true 4 6 := fun t => c813 h h9 _x29 _x38 h11 h4 t
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p false 1 5 := fun t => c532 h _x3 h0 t _x19 h13 h1
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c7549 h h14 h10 h7 h1 h3 t _x4 _x19 h6 _x12 _x9)
  have h17 : ¬ p false 3 4 := fun t => c548 h _x3 h0 h16 h6 _x19 t
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h19 : ¬ p true 1 6 := fun t => c839 h t h9 h18 _x38 h11 h4
  have h20 : ¬ p true 0 3 := fun t => c101 h t h8 h11 h15 h9 h18
  exact c3292 h _x26 h20 _x22 h12 h15 _x39 h5 _x42 h9 _x38 h19
theorem c7828 (_x4 : ¬ p false 0 4) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x33 : p true 2 3) (_x2 : ¬ p false 0 2) (_x26 : ¬ p true 0 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : ¬ p true 2 5 := fun t => c103 h h2 h0 t _x38 _x29 h1
  have h4 : ¬ p true 1 5 := fun t => c89 h h2 h0 _x33 _x38 t h1
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c7432 h _x2 h4 t _x26 _x4 _x36 h3 _x40 _x21 _x18 _x28 _x6 _x29 _x9 _x38)
  have h7 : ¬ p false 3 4 := fun t => c682 h _x6 _x3 t _x13 h5 _x21
  have h8 : ¬ p true 3 4 := fun t => c219 h h2 h0 _x36 h6 _x29 t
  exact c16 h h7 h8
theorem c7829 (_x10 : p false 1 5) (_x20 : p false 4 6) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x15 : ¬ p false 2 6) (_x12 : ¬ p false 2 3) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) : False := by
  have h0 : ¬ p false 1 3 := fun t => c554 h _x6 _x3 t _x10 _x19 _x20
  have h1 : ¬ p false 0 1 := fun t => c536 h _x3 t _x10 _x21 _x20 _x16
  have h2 : ¬ p false 1 6 := fun t => c580 h _x4 _x3 _x18 t _x10 _x19
  exact c1179 h h1 h0 _x9 h2 _x2 _x12 _x14 _x15
theorem c7830 (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : ¬ p true 0 5 := fun t => c7813 h t _x42 _x39 _x28 _x29 _x9 _x17
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c7825 h t h7 _x42 _x39 h1 _x28 h2 h3 _x29 h4 h5)
  have h10 : ¬ p false 0 2 := fun t => c640 h h1 t h2 h9 h6 h0
  have h11 : ¬ p false 2 3 := fun t => c670 h h3 h1 t h2 h9 h6
  have h12 : ¬ p false 2 6 := fun t => c698 h h8 h1 h0 t h2 h9
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h16 : ¬ p true 4 5 := fun t => c7826 h t h15 h14 h13 h7 _x42 _x39 _x28 _x29 h4 h5
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c7828 h t h16 h15 h14 h10 h7 h6 h0 h1 _x28 h2 h3 _x29 _x9 h5)
  have h18 : ¬ p false 2 5 := fun t => c704 h h17 h1 h0 h6 t h2
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c7827 h h17 t h11 h9 h7 _x42 _x39 h1 h2 _x29 _x9 h5)
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  have h21 : ¬ p true 3 4 := fun t => c53 h h13 h19 h4 t h5 h20
  have h22 : ¬ p true 4 6 := fun t => c813 h h4 _x29 h5 h20 h15 t
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h21)
  have h24 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h22)
  have h25 : ¬ p false 1 5 := fun t => c7829 h t h24 h23 h18 h17 h12 h11 h10 h9 h6 h0 h1 h3 _x9
  have h26 : p false 1 6 := Classical.byContradiction (fun t => c7549 h h25 h18 h10 h0 h12 t h17 h9 h6 h11 _x9)
  have h27 : ¬ p false 1 3 := fun t => c596 h h8 h17 h23 t h26 h6
  have h28 : ¬ p false 0 1 := fun t => c548 h h1 t h26 h6 h9 h23
  exact c1184 h h28 h27 _x9 h25 h10 h11 h18 h12
theorem c7831 (_x26 : ¬ p true 0 5) (_x40 : ¬ p true 4 5) (_x37 : ¬ p true 3 4) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x33 : p true 2 3) (_x42 : p true 5 6) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h4 : ¬ p false 2 5 := fun t => c702 h h3 _x3 _x18 h2 _x13 t
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : ¬ p true 1 6 := fun t => c3559 h _x40 _x41 _x28 h5 _x37 _x33 t _x29 _x42 _x38 _x34 _x36
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p false 1 5 := fun t => c568 h h3 _x3 h1 h2 h7 t
  have h9 : ¬ p false 0 1 := fun t => c538 h h3 t h7 _x18 h1 h0
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h12 : ¬ p true 0 6 := fun t => c291 h t h11 h10 _x38 _x33 _x36
  have h13 : ¬ p true 0 3 := fun t => c295 h t h11 h10 _x42 _x36 _x33
  have h14 : ¬ p true 0 2 := fun t => c281 h t h11 _x29 _x38 _x42 _x36
  exact c1037 h h14 h13 _x26 h12 _x34 _x37 _x40 _x41
theorem c7832 (_x36 : p true 2 6) (_x12 : ¬ p false 2 3) (_x42 : p true 5 6) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : ¬ p true 4 6 := fun t => c749 h _x30 _x28 h1 h0 _x42 t
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : ¬ p true 3 4 := fun t => c787 h _x30 _x28 _x36 _x42 h0 t
  have h5 : ¬ p true 4 5 := fun t => c801 h _x30 _x29 h1 _x36 _x42 t
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c7831 h t h5 h4 _x36 h2 h1 _x42 _x18 _x3 _x34 _x28 _x13 _x29 h0)
  have h9 : ¬ p true 0 3 := fun t => c349 h h8 t _x29 _x28 _x36 _x42
  have h10 : ¬ p true 0 4 := fun t => c131 h h8 t _x30 _x28 h1 h0
  have h11 : ¬ p true 0 1 := fun t => c277 h h8 t _x29 h1 _x36 _x42
  have h12 : ¬ p true 0 6 := fun t => c379 h t h8 h0 _x29 _x28 _x36
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c1052 h h11 t h9 h12 _x34 h4 h5 h2)
  have h16 : ¬ p false 0 2 := fun t => c4881 h h13 _x3 h14 t
  have h17 : ¬ p false 1 2 := fun t => c146 h h3 h14 t _x13 h6 _x18
  have h18 : ¬ p false 1 5 := fun t => c530 h h3 h14 t h7 h6 _x18
  have h19 : ¬ p true 1 6 := fun t => c325 h h8 h15 h1 _x29 t _x42
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h21 : ¬ p false 2 6 := fun t => c180 h _x3 h14 h20 t _x13 h6
  have h22 : ¬ p false 0 5 := fun t => c538 h t h14 h20 _x18 h6 h7
  have h23 : ¬ p false 5 6 := fun t => c548 h _x3 h14 h20 t h7 h6
  exact c1530 h h16 h17 _x12 h21 h22 h18 _x17 h23
theorem c7833 (_x1 : p false 0 1) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x26 : p true 0 5) (_x15 : p false 2 6) (_x33 : p true 2 3) (_x42 : p true 5 6) (_x3 : p false 0 3) (_x13 : p false 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h1 : ¬ p false 1 6 := fun t => c180 h _x3 _x1 t _x15 _x13 _x16
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  exact c325 h _x26 h2 _x33 _x29 h3 _x42
theorem c7834 (_x37 : ¬ p true 3 4) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x12 : ¬ p false 2 3) (_x42 : p true 5 6) (_x39 : ¬ p true 3 6) (_x3 : p false 0 3) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : ¬ p true 2 6 := fun t => c7832 h t _x12 _x42 h0 _x3 _x34 _x28 _x13 _x29 _x30 _x17
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : ¬ p false 0 5 := fun t => c698 h t _x3 h0 h2 _x13 _x19
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : ¬ p true 0 4 := fun t => c131 h _x26 t _x30 _x28 h5 h4
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : ¬ p true 4 6 := fun t => c749 h _x30 _x28 h5 h4 _x42 t
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h12 : ¬ p false 0 1 := fun t => c7833 h t h11 h7 _x26 h2 h5 _x42 _x3 _x13 _x29
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h12 t)
  have h14 : ¬ p false 0 2 := fun t => c6891 h h10 _x19 _x17 _x3 h3 h7 t h9 h2 h12 h11
  have h15 : ¬ p true 0 6 := fun t => c263 h t h13 _x28 h5 h4 _x42
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h17 : ¬ p true 1 6 := fun t => c309 h h16 h13 t _x42 h4 h5
  have h18 : ¬ p true 4 5 := fun t => c57 h h16 h13 _x30 t h4 h5
  exact c1846 h h6 _x34 _x37 h18 h15 h17 h1 _x39
theorem c7835 (_x19 : p false 4 5) (_x26 : p true 0 5) (_x12 : ¬ p false 2 3) (_x42 : p true 5 6) (_x39 : ¬ p true 3 6) (_x3 : p false 0 3) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : ¬ p true 0 4 := fun t => c131 h _x26 t _x30 _x28 h1 h0
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : ¬ p true 2 6 := fun t => c7832 h t _x12 _x42 h4 _x3 _x34 _x28 _x13 _x29 _x30 _x17
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : ¬ p true 4 6 := fun t => c749 h _x30 _x28 h1 h0 _x42 t
  have h8 : ¬ p false 2 5 := fun t => c700 h h3 _x3 h4 h6 t _x19
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c7834 h t _x19 _x26 _x12 _x42 _x39 _x3 _x34 _x28 _x13 _x29 _x30 _x17)
  have h11 : ¬ p true 0 2 := fun t => c75 h _x26 t _x28 _x30 h10 h0
  have h12 : ¬ p true 1 6 := fun t => c835 h t _x30 h10 h1 h9 _x42
  have h13 : ¬ p true 0 3 := fun t => c123 h _x26 t h10 _x30 _x28 h9
  have h14 : ¬ p true 0 1 := fun t => c51 h _x26 t _x30 h10 h1 h9
  exact c1161 h h14 h11 h13 h2 h12 h5 _x39 h7
theorem c7836 (_x11 : p false 1 6) (_x21 : ¬ p false 5 6) (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x3 : p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : ¬ p false 1 2 := fun t => c244 h h1 _x3 _x16 h0 t _x11
  have h3 : ¬ p false 1 3 := fun t => c214 h h1 _x2 h0 _x16 t _x11
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c7720 h h2 _x1 t _x21 _x19 _x16 _x2 _x29 _x9 _x17)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c1333 h _x1 h2 h3 _x9 t _x17 _x19 _x21)
  exact c688 h h5 _x3 _x16 _x20 _x15 h4
theorem c7837 (_x14 : p false 2 5) (_x11 : ¬ p false 1 6) (_x21 : ¬ p false 5 6) (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x3 : p false 0 3) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 0 5 := fun t => c688 h t _x3 _x16 _x20 _x15 _x14
  exact c7750 h _x1 _x11 _x19 _x21 _x16 _x4 _x15 _x14 h0 _x6 _x9 _x17
theorem c7838 (_x26 : p true 0 5) (_x12 : ¬ p false 2 3) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h2 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c7830 h t _x39 _x28 _x29 _x9 _x17)
  have h6 : ¬ p true 2 6 := fun t => c7832 h t _x12 h5 h4 h3 h2 _x28 h1 _x29 h0 _x17
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h10 : ¬ p true 4 6 := fun t => c749 h h0 _x28 h9 h8 h5 t
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h13 : ¬ p true 0 4 := fun t => c131 h _x26 t h0 _x28 h9 h8
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h15 : ¬ p false 4 5 := fun t => c7835 h t _x26 _x12 h5 _x39 h3 h2 _x28 h1 _x29 h0 _x17
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h17 : ¬ p true 0 2 := fun t => c7804 h t h16 _x26 _x29 h0 h8
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h19 : ¬ p false 0 1 := fun t => c4881 h h14 h3 t h18
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c1 h h19 t)
  have h21 : ¬ p true 3 4 := fun t => c23 h _x26 h20 _x28 h9 t h16
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h21)
  have h23 : ¬ p false 5 6 := fun t => c7805 h h11 h22 h16 h14 h7 _x26 t h4 h3 _x29 _x9 _x17
  have h24 : ¬ p false 1 6 := fun t => c7836 h t h23 h22 h19 h18 h15 h7 h11 h3 _x29 _x9 _x17
  have h25 : ¬ p false 2 5 := fun t => c7837 h t h24 h23 h22 h19 h15 h14 h7 h11 h3 h12 _x9 _x17
  have h26 : p false 1 2 := Classical.byContradiction (fun t => c6483 h h24 t h25 h19 h14 h23 h7 h4 h15 h18 _x17)
  exact c6482 h h26 h25 h22 h14 h23 h4 h11 h15 h3 h18 _x17
theorem c7839 (_x1 : ¬ p false 0 1) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x33 : p true 2 3) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 0 2 := fun t => c57 h t h3 h1 h0 h2 _x33
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p false 1 2 := fun t => c6482 h t _x14 _x16 _x4 _x21 _x18 _x20 _x19 _x3 h5 _x17
  exact c7720 h h6 _x1 _x14 _x21 _x19 _x16 h5 _x29 _x9 _x17
theorem c7840 (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x33 : p true 2 3) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c7839 h t _x4 _x21 _x16 _x19 _x14 _x20 _x33 _x18 _x3 _x29 _x9 _x17)
  have h3 : ¬ p false 1 2 := fun t => c146 h h1 h2 t h0 _x16 _x18
  have h4 : ¬ p false 1 3 := fun t => c162 h _x4 h2 t _x18 _x15 h0
  have h5 : ¬ p false 1 6 := fun t => c180 h _x3 h2 t _x15 h0 _x16
  exact c1312 h h3 h4 _x9 h5 _x14 _x17 _x19 _x21
theorem c7841 (_x16 : p false 3 4) (_x5 : p false 0 5) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x33 : p true 2 3) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h2 : ¬ p false 4 5 := fun t => c698 h _x5 h1 _x18 _x15 h0 t
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h4 : ¬ p false 2 5 := fun t => c702 h _x5 h1 _x18 _x20 h0 t
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p false 5 6 := fun t => c684 h _x5 h1 _x16 h0 _x15 t
  have h10 : ¬ p false 0 4 := fun t => c7840 h t h9 _x16 h2 h4 _x15 _x20 _x33 _x18 h1 _x29 _x9 _x17
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : ¬ p true 0 2 := fun t => c103 h h11 t h5 h8 _x29 h7
  have h13 : ¬ p true 0 1 := fun t => c25 h h11 t _x28 _x33 h8 h3
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h16 : ¬ p false 1 2 := fun t => c146 h h6 h15 t h0 _x16 _x18
  have h17 : ¬ p false 1 3 := fun t => c164 h h14 h15 t _x18 _x20 h0
  exact c7723 h h9 h16 h4 h17 h15 h2 _x33 _x16 h14 h3 _x28 h0 _x9 _x17
theorem c7842 (_x25 : p true 0 4) (_x32 : ¬ p true 1 6) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x35 : p true 2 5) (_x26 : ¬ p true 0 5) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c103 h _x25 t _x35 _x38 _x29 _x30
  have h1 : ¬ p true 0 3 := fun t => c109 h _x25 t _x29 _x28 _x35 _x40
  have h2 : ¬ p true 0 1 := fun t => c31 h _x25 t _x28 _x35 _x38 _x37
  exact c1156 h h2 h0 h1 _x26 _x32 _x36 _x39 _x41
theorem c7843 (_x12 : ¬ p false 2 3) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c7830 h t _x39 _x28 _x29 _x9 _x17)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h3 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : ¬ p true 4 6 := fun t => c749 h h5 _x28 h7 h6 h0 t
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p true 2 6 := fun t => c7832 h t _x12 h0 h1 h2 h3 _x28 h4 _x29 h5 _x17
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : ¬ p true 0 5 := fun t => c7838 h t _x12 _x39 _x28 _x29 _x9 _x17
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 2 5 := fun t => c702 h h13 h2 h1 h9 h4 t
  have h15 : ¬ p false 4 5 := fun t => c698 h h13 h2 h1 h11 h4 t
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h18 : ¬ p false 3 4 := fun t => c7841 h t h13 h11 h9 h7 h1 _x28 _x29 _x9 _x17
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h20 : ¬ p true 1 6 := fun t => c835 h t h5 h19 h7 h16 h0
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h22 : ¬ p true 0 4 := fun t => c7842 h t h20 h19 h17 h16 h12 h10 h8 _x39 _x28 _x29 h5 h6
  have h23 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h22)
  have h24 : ¬ p false 1 5 := fun t => c480 h h13 h23 h4 h11 h21 t
  have h25 : p true 1 5 := Classical.byContradiction (fun t => c10 h h24 t)
  have h26 : p true 0 1 := Classical.byContradiction (fun t => c3737 h t h17 h7 h25 h19 h5 h20 _x29 h8 h0 h10 h16 _x28)
  have h27 : ¬ p true 0 2 := fun t => c57 h t h26 h5 h17 h6 h7
  have h28 : ¬ p true 0 3 := fun t => c55 h t h26 h5 h17 h16 h7
  exact c1141 h h27 h28 h22 h12 h20 h10 _x39 h8
theorem c7844 (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x37 : p true 3 4) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c7843 h t _x39 _x28 _x29 _x9 _x17)
  have h3 : ¬ p true 0 2 := fun t => c5792 h h2 _x29 h1 t
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p false 0 1 := fun t => c4881 h _x4 h0 t h4
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c7830 h t _x39 _x28 _x29 _x9 _x17)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : ¬ p true 2 6 := fun t => c787 h h7 _x28 t h6 h1 _x37
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h14 : ¬ p true 4 6 := fun t => c777 h _x29 _x28 h13 h6 t _x37
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c6480 h t _x14 _x4 h9 h10 h15 _x19 h0 h2 h4 _x17)
  have h17 : ¬ p false 5 6 := fun t => c708 h h16 _x4 h11 h2 h10 t
  have h18 : p false 1 2 := Classical.byContradiction (fun t => c5367 h _x9 h10 h2 t h17 _x4 h0 h9 h11 h15 h12)
  have h19 : ¬ p false 1 3 := fun t => c226 h h12 h0 t h18 h11 h15
  have h20 : ¬ p false 1 6 := fun t => c246 h _x4 h0 h10 t h18 h11
  exact c1317 h h5 h19 _x9 h20 _x14 _x17 _x19 h17
theorem c7845 (_x20 : p false 4 6) (_x14 : p false 2 5) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x12 : p false 2 3) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : ¬ p false 5 6 := fun t => c704 h _x4 _x3 _x18 t _x14 h0
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h2 t
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t h4
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : ¬ p false 0 5 := fun t => c728 h t _x4 _x20 _x18 _x12 _x14
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c5367 h _x9 _x18 _x12 t h1 _x4 _x3 _x15 h0 _x20 h6)
  have h9 : ¬ p false 1 3 := fun t => c226 h h6 _x3 t h8 h0 _x20
  have h10 : ¬ p false 1 6 := fun t => c246 h _x4 _x3 _x18 t h8 h0
  exact c1318 h h5 h9 _x9 h10 h7 _x17 _x19 h1
theorem c7846 (_x41 : p true 4 6) (_x22 : p true 0 1) (_x37 : p true 3 4) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 6 := fun t => c515 h t _x22 _x30 _x37 _x38 _x42
  have h1 : ¬ p true 2 6 := fun t => c787 h _x30 _x28 t _x42 _x38 _x37
  have h2 : ¬ p true 0 5 := fun t => c505 h t _x22 _x29 _x37 _x41 _x42
  have h3 : ¬ p true 0 4 := fun t => c509 h t _x22 _x29 _x38 _x42 _x41
  have h4 : ¬ p true 2 5 := fun t => c777 h _x29 _x28 t _x42 _x41 _x37
  have h5 : ¬ p true 2 3 := fun t => c749 h _x30 _x28 t _x38 _x42 _x41
  have h6 : ¬ p true 0 3 := fun t => c525 h t _x22 _x30 _x41 _x42 _x38
  exact c937 h h6 h3 h2 h0 h5 _x34 h4 h1
theorem c7847 (_x14 : p false 2 5) (_x20 : p false 4 6) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x12 : p false 2 3) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : ¬ p false 4 5 := fun t => c722 h h0 _x4 t _x14 _x12 _x18
  exact c7845 h _x20 _x14 h1 _x4 _x15 _x12 _x18 _x3 _x29 _x9 _x17
theorem c7848 (_x4 : p false 0 4) (_x37 : p true 3 4) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c7830 h t _x39 _x28 _x29 _x9 _x17)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : ¬ p true 2 6 := fun t => c787 h h2 _x28 t h0 h1 _x37
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c7843 h t _x39 _x28 _x29 _x9 _x17)
  have h6 : ¬ p true 0 2 := fun t => c5792 h h5 _x29 h1 t
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h10 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h13 : ¬ p false 0 1 := fun t => c4881 h _x4 h9 t h7
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h15 : ¬ p true 4 6 := fun t => c7846 h t h14 _x37 h0 h10 _x28 _x29 h2 h1
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : ¬ p false 2 5 := fun t => c7847 h t h16 _x4 h4 h5 h8 h9 _x29 _x9 _x17
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c7844 h h17 t _x4 _x37 _x39 _x28 _x29 _x9 _x17)
  have h19 : ¬ p false 5 6 := fun t => c670 h h12 h9 h5 h11 h18 t
  have h20 : ¬ p false 0 5 := fun t => c678 h t h9 h5 h4 h16 h18
  have h21 : p false 1 2 := Classical.byContradiction (fun t => c5367 h _x9 h8 h5 t h19 _x4 h9 h4 h11 h16 h12)
  have h22 : ¬ p false 1 3 := fun t => c6469 h t h16 h20 h17 h13 _x4 h19 h4 h8 h5 h7 _x17
  have h23 : ¬ p false 1 6 := fun t => c246 h _x4 h9 h8 t h21 h11
  exact c1320 h h13 h22 _x9 h23 h20 h17 _x17 h19
theorem c7849 (_x19 : p false 4 5) (_x20 : p false 4 6) (_x25 : p true 0 4) (_x15 : p false 2 6) (_x37 : p true 3 4) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 5 := fun t => c674 h _x6 _x3 _x12 t _x19 _x20
  have h1 : ¬ p false 0 5 := fun t => c678 h t _x3 _x12 _x15 _x20 _x19
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h h0 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  exact c139 h h3 _x25 _x37 _x29 _x28 h2
theorem c7850 (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x12 : p false 2 3) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 0 1 := fun t => c31 h _x25 t _x28 h2 h1 _x37
  have h4 : ¬ p true 0 5 := fun t => c139 h t _x25 _x37 _x29 _x28 h2
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h7 : ¬ p false 1 6 := fun t => c186 h _x3 h5 t _x20 _x13 _x12
  have h8 : ¬ p false 1 3 := fun t => c154 h h0 h5 t _x12 _x13 _x20
  have h9 : ¬ p false 1 2 := fun t => c148 h _x3 h5 t _x13 _x20 _x18
  have h10 : ¬ p false 5 6 := fun t => c672 h h6 _x3 _x12 _x13 _x20 t
  exact c3574 h _x18 _x17 _x14 h10 h8 _x12 h7 _x13 h9 h0 h6 h5
theorem c7851 (_x41 : ¬ p true 4 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x12 : p false 2 3) (_x42 : p true 5 6) (_x39 : ¬ p true 3 6) (_x3 : p false 0 3) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 0 6 := fun t => c587 h t _x25 _x30 _x29 h0 _x42
  have h2 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h0 t
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c7850 h t h4 _x25 _x37 _x12 h3 _x3 _x28 _x13 _x29 _x17)
  have h6 : ¬ p false 0 5 := fun t => c702 h t _x3 h3 h4 _x13 h5
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p true 2 3 := fun t => c131 h h7 _x25 _x30 _x28 t h0
  have h9 : ¬ p true 2 5 := fun t => c139 h h7 _x25 _x37 _x29 _x28 t
  have h10 : ¬ p true 1 6 := fun t => c597 h h7 _x25 _x37 _x29 t _x42
  exact c1596 h h2 h8 _x34 h9 h1 h10 _x39 _x41
theorem c7852 (_x37 : p true 3 4) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c7843 h t _x39 _x28 _x29 _x9 _x17)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c7830 h t _x39 _x28 _x29 _x9 _x17)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h4 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p true 2 6 := fun t => c787 h h7 _x28 t h1 h8 _x37
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c7848 h t _x37 _x39 _x28 _x29 _x9 _x17
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p true 0 6 := fun t => c587 h t h12 h7 _x29 h8 h1
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c7851 h t h12 _x37 h0 h1 _x39 h3 h4 _x28 h5 _x29 h7 _x17)
  have h15 : ¬ p true 0 1 := fun t => c509 h h12 t _x29 h8 h1 h14
  have h16 : ¬ p true 2 5 := fun t => c777 h _x29 _x28 t h1 h14 _x37
  have h17 : ¬ p true 2 3 := fun t => c749 h h7 _x28 t h8 h1 h14
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h20 : ¬ p true 1 6 := fun t => c3267 h h13 h17 _x28 h8 h4 h7 h1 _x37 t h9 h14 h16 _x29
  have h21 : ¬ p false 1 5 := fun t => c286 h h6 h18 t h19 h0 h2
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h23 : ¬ p false 0 5 := fun t => c302 h t h18 h22 h2 h0 h19
  have h24 : ¬ p false 3 4 := fun t => c180 h h3 h18 h22 h10 h5 t
  have h25 : ¬ p false 4 6 := fun t => c186 h h3 h18 h22 t h5 h0
  have h26 : ¬ p false 5 6 := fun t => c306 h h3 h18 h22 t h19 h0
  exact c1774 h h11 _x9 h24 h25 h23 h21 _x17 h26
theorem c7853 (_x25 : p true 0 4) (_x20 : ¬ p false 4 6) (_x41 : p true 4 6) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x42 : p true 5 6) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h0 t
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : ¬ p true 0 1 := fun t => c509 h _x25 t _x29 h0 _x42 _x41
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h6 : ¬ p false 1 2 := fun t => c146 h h3 h5 t _x13 _x16 _x18
  have h7 : ¬ p false 1 6 := fun t => c184 h h2 h5 t _x18 _x16 _x13
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p true 0 5 := fun t => c607 h t _x25 _x41 h8 _x29 h0
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 2 5 := fun t => c732 h h3 h10 t _x13 _x16 _x18
  have h12 : ¬ p false 5 6 := fun t => c636 h h10 h2 _x13 _x16 _x18 t
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c4960 h h0 _x20 h11 t _x3 h2 h5)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c3574 h _x18 _x17 h11 h12 t _x12 h7 _x13 h6 h3 h10 h5)
  exact c158 h h3 h5 h14 _x16 _x13 h13
theorem c7854 (_x5 : p false 0 5) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h0 t
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t h2
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : ¬ p false 4 5 := fun t => c738 h h5 _x5 t h4 _x12 _x18
  have h7 : ¬ p false 5 6 := fun t => c708 h _x5 _x4 h4 _x12 _x18 t
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7720 h t h3 _x14 h7 h6 _x16 h2 _x29 _x9 _x17)
  have h9 : ¬ p false 1 6 := fun t => c246 h _x4 _x3 _x18 t h8 h4
  have h10 : ¬ p false 1 3 := fun t => c258 h h5 _x4 _x16 t h8 _x15
  exact c1317 h h3 h10 _x9 h9 _x14 _x17 h6 h7
theorem c7855 (_x11 : ¬ p false 1 6) (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c1325 h _x1 t _x9 _x11 _x5 _x14 _x17 _x21)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1320 h _x1 t _x9 _x11 _x5 _x14 _x17 _x21)
  exact c258 h _x6 _x4 _x16 h1 h0 _x15
theorem c7856 (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x41 : p true 4 6) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h0 t
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t h2
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p true 2 6 := fun t => c813 h h6 _x29 h0 h7 t _x41
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : ¬ p false 0 5 := fun t => c7854 h t h9 _x14 _x4 _x16 _x12 _x18 _x3 _x29 _x9 _x17
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c7807 h _x16 h10 _x12 h3 t _x14 _x4 h9 _x29 _x9 _x17)
  have h12 : ¬ p false 5 6 := fun t => c670 h h5 _x3 _x12 h4 h11 t
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c7855 h t h12 h10 h9 _x14 h3 _x4 _x16 h5 _x9 _x17)
  have h14 : ¬ p false 1 3 := fun t => c256 h h5 _x4 h4 _x12 t h13
  have h15 : ¬ p false 1 2 := fun t => c246 h _x4 _x3 _x18 h13 t h4
  exact c1335 h h3 h15 h14 _x9 h10 _x14 _x17 h12
theorem c7857 (_x4 : p false 0 4) (_x41 : p true 4 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 3 4 := fun t => c7852 h t _x39 _x28 _x29 _x9 _x17
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c7843 h t _x39 _x28 _x29 _x9 _x17)
  have h4 : ¬ p true 0 2 := fun t => c5792 h h3 _x29 h2 t
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h10 : ¬ p false 0 1 := fun t => c4881 h _x4 h7 t h5
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c7856 h t _x4 _x41 h1 h3 h6 h7 _x29 _x9 _x17)
  have h12 : ¬ p false 5 6 := fun t => c704 h _x4 h7 h6 t h11 h8
  have h13 : ¬ p false 4 5 := fun t => c722 h h9 _x4 t h11 h3 h6
  have h14 : ¬ p false 0 5 := fun t => c732 h h9 t h11 h8 h1 h6
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h16 : ¬ p true 2 6 := fun t => c785 h _x29 _x28 t _x41 h15 h2
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c7750 h h10 t h13 h12 h1 _x4 h17 h11 h14 h9 _x9 _x17)
  exact c7749 h h18 h13 h12 h3 h1 h5 _x4 h17 h14 _x29 _x9 _x17
theorem c7858 (_x41 : p true 4 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 3 4 := fun t => c7852 h t _x39 _x28 _x29 _x9 _x17
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c7843 h t _x39 _x28 _x29 _x9 _x17)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c7830 h t _x39 _x28 _x29 _x9 _x17)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p false 0 4 := fun t => c7857 h t _x41 _x39 _x28 _x29 _x9 _x17
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p true 0 1 := fun t => c509 h h10 t _x29 h8 h3 _x41
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c7853 h h10 t _x41 h1 h2 h3 h4 h5 h6 _x29 _x17)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h14 : ¬ p false 1 6 := fun t => c186 h h5 h13 t h12 h6 h2
  have h15 : ¬ p false 1 3 := fun t => c154 h h7 h13 t h2 h6 h12
  have h16 : ¬ p false 1 2 := fun t => c148 h h5 h13 t h6 h12 h4
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h18 : ¬ p true 0 5 := fun t => c607 h t h10 _x41 h17 _x29 h8
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h20 : ¬ p false 2 5 := fun t => c702 h h19 h5 h4 h12 h6 t
  have h21 : ¬ p false 5 6 := fun t => c672 h h19 h5 h2 h6 h12 t
  exact c3574 h h4 _x17 h20 h21 h15 h2 h14 h6 h16 h7 h19 h13
theorem c7859 (_x1 : p false 0 1) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x18 : p false 3 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h0 t
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : ¬ p false 1 2 := fun t => c146 h h4 _x1 t h3 _x16 _x18
  have h6 : ¬ p false 1 6 := fun t => c184 h h2 _x1 t _x18 _x16 h3
  have h7 : ¬ p false 1 3 := fun t => c154 h h4 _x1 t _x12 h3 _x20
  exact c1312 h h5 h7 _x9 h6 _x14 _x17 _x19 _x21
theorem c7860 (_x5 : p false 0 5) (_x14 : ¬ p false 2 5) (_x25 : p true 0 4) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c7858 h t _x39 _x28 _x29 _x9 _x17
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p true 3 4 := fun t => c7852 h t _x39 _x28 _x29 _x9 _x17
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c7843 h t _x39 _x28 _x29 _x9 _x17)
  have h6 : ¬ p true 0 2 := fun t => c5792 h h5 _x29 h4 t
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c7830 h t _x39 _x28 _x29 _x9 _x17)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h13 : ¬ p false 4 5 := fun t => c738 h h12 _x5 t h11 h5 h9
  have h14 : ¬ p false 5 6 := fun t => c672 h _x5 h10 h5 h11 h1 t
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h16 : ¬ p false 0 1 := fun t => c7859 h t h14 h13 _x14 h1 h3 h5 h9 _x29 _x9 _x17
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1 h h16 t)
  have h18 : p false 1 2 := Classical.byContradiction (fun t => c7720 h t h16 _x14 h14 h13 h3 h7 _x29 _x9 _x17)
  have h19 : ¬ p true 2 6 := fun t => c393 h _x25 h17 _x28 t h8 h15
  have h20 : ¬ p false 1 3 := fun t => c226 h h12 h10 t h18 h11 h1
  have h21 : ¬ p false 1 6 := fun t => c244 h h12 h10 h3 h11 h18 t
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  exact c5730 h _x14 h14 h20 h16 _x9 h12 h22 h21 h11 h13 h3
theorem c7861 (_x11 : ¬ p false 1 6) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h0 t
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c7810 h _x1 _x20 _x11 _x5 _x14 t _x3 _x29 _x9 _x17)
  have h6 : ¬ p false 5 6 := fun t => c670 h h4 _x3 _x12 h3 h5 t
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c6890 h t _x14 h4 h6 _x17 _x3 _x5 h2 _x20 _x15 _x1 _x16)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c5329 h _x17 _x3 _x11 _x1 _x16 _x5 _x15 _x9 h4 h6 t)
  exact c226 h h4 _x3 h7 h8 h3 _x20
theorem c7862 (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h0 t
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c7861 h t _x1 _x15 _x5 _x14 _x20 _x16 _x12 _x3 _x29 _x9 _x17)
  have h6 : ¬ p false 1 2 := fun t => c200 h _x3 h2 t h5 _x20 _x16
  have h7 : ¬ p false 1 3 := fun t => c214 h h4 h2 h3 _x16 t h5
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c1335 h _x1 h6 h7 _x9 _x5 _x14 _x17 t)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c1336 h _x1 h6 h7 _x9 _x5 _x14 _x17 t)
  exact c640 h _x3 h2 h3 h9 h8 _x18
theorem c7863 (_x14 : ¬ p false 2 5) (_x25 : p true 0 4) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c7858 h t _x39 _x28 _x29 _x9 _x17
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p true 3 4 := fun t => c7852 h t _x39 _x28 _x29 _x9 _x17
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c7843 h t _x39 _x28 _x29 _x9 _x17)
  have h6 : ¬ p true 0 2 := fun t => c5792 h h5 _x29 h4 t
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c7830 h t _x39 _x28 _x29 _x9 _x17)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h14 : ¬ p false 0 5 := fun t => c7860 h t _x14 _x25 _x39 _x28 _x29 _x9 _x17
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h16 : ¬ p true 2 6 := fun t => c469 h h15 _x25 h13 _x28 t h8
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c7862 h t h17 h14 _x14 h1 h3 h5 h9 h10 _x29 _x9 _x17)
  have h19 : ¬ p false 1 2 := fun t => c146 h h12 h18 t h11 h3 h9
  have h20 : ¬ p false 1 6 := fun t => c184 h h7 h18 t h9 h3 h11
  have h21 : ¬ p false 1 3 := fun t => c154 h h12 h18 t h5 h11 h1
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c1316 h h19 h21 _x9 h20 h14 _x14 _x17 t)
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c1315 h h19 h21 _x9 h20 h14 _x14 _x17 t)
  exact c670 h h12 h10 h5 h11 h22 h23
theorem c7864 (_x1 : p false 0 1) (_x19 : ¬ p false 4 5) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x20 : p false 4 6) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x18 : p false 3 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h0 t
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : ¬ p false 1 2 := fun t => c146 h h4 _x1 t h3 _x16 _x18
  have h6 : ¬ p false 1 6 := fun t => c184 h h2 _x1 t _x18 _x16 h3
  have h7 : ¬ p false 1 3 := fun t => c154 h h4 _x1 t _x12 h3 _x20
  exact c1313 h h5 h7 _x9 h6 _x5 _x17 _x19 _x21
theorem c7865 (_x25 : p true 0 4) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c7858 h t _x39 _x28 _x29 _x9 _x17
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p true 3 4 := fun t => c7852 h t _x39 _x28 _x29 _x9 _x17
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c7843 h t _x39 _x28 _x29 _x9 _x17)
  have h6 : ¬ p true 0 2 := fun t => c5792 h h5 _x29 h4 t
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c7830 h t _x39 _x28 _x29 _x9 _x17)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c7863 h t _x25 _x39 _x28 _x29 _x9 _x17)
  have h15 : ¬ p false 5 6 := fun t => c656 h h10 h7 h14 t h1 h3
  have h16 : ¬ p false 0 5 := fun t => c730 h h12 t h14 h5 h3 h1
  have h17 : ¬ p false 4 5 := fun t => c650 h h12 h7 h14 t h3 h9
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h19 : ¬ p true 2 6 := fun t => c469 h h18 _x25 h13 _x28 t h8
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h21 : ¬ p false 0 1 := fun t => c7864 h t h17 h16 h15 h1 h3 h5 h9 _x29 _x9 _x17
  have h22 : ¬ p false 1 6 := fun t => c7836 h t h15 h3 h21 h7 h17 h20 h1 h10 _x29 _x9 _x17
  have h23 : p false 1 2 := Classical.byContradiction (fun t => c5329 h _x17 h10 h22 h21 h3 h16 h20 _x9 h12 h15 t)
  have h24 : p false 1 3 := Classical.byContradiction (fun t => c1318 h h21 t _x9 h22 h16 _x17 h17 h15)
  exact c226 h h12 h10 h24 h23 h11 h1
theorem c7866 (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x3 : p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c1318 h _x1 t _x9 _x11 _x5 _x17 _x19 _x21)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c1323 h _x1 t _x9 _x11 _x5 _x17 _x19 _x21)
  exact c226 h h1 _x3 h2 h3 h0 _x20
theorem c7867 (_x14 : p false 2 5) (_x4 : p false 0 4) (_x20 : p false 4 6) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h0 t
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t h2
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : ¬ p false 5 6 := fun t => c704 h _x4 _x3 _x18 t _x14 h4
  have h7 : ¬ p false 4 5 := fun t => c722 h h5 _x4 t _x14 _x12 _x18
  have h8 : ¬ p false 0 5 := fun t => c728 h t _x4 _x20 _x18 _x12 _x14
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c7866 h t h8 h7 h6 h3 _x20 _x3 _x29 _x9 _x17)
  have h10 : ¬ p false 1 3 := fun t => c256 h h5 _x4 h4 _x12 t h9
  have h11 : ¬ p false 1 2 := fun t => c200 h _x3 h2 t h9 _x20 _x16
  exact c1333 h h3 h11 h10 _x9 h8 _x17 h7 h6
theorem c7868 (_x11 : p false 1 6) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x20 : p false 4 6) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h0 t
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t h2
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : ¬ p false 1 3 := fun t => c256 h h5 _x4 h4 _x12 t _x11
  have h7 : ¬ p false 1 2 := fun t => c200 h _x3 h2 t _x11 _x20 _x16
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c6889 h _x9 h6 _x14 t _x17 _x3 _x5 h2 _x20 h3 _x16)
  exact c7797 h _x12 h7 _x11 _x5 _x14 _x4 _x20 h8 _x3 h4 h5 _x17
theorem c7869 (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x20 : p false 4 6) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h0 t
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t h2
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : ¬ p false 1 6 := fun t => c7868 h t _x5 _x14 _x4 _x20 _x16 _x12 _x3 _x29 _x9 _x17
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c7810 h h3 _x20 h6 _x5 _x14 t _x3 _x29 _x9 _x17)
  have h8 : ¬ p false 5 6 := fun t => c670 h h5 _x3 _x12 h4 h7 t
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c6889 h _x9 t _x14 h8 _x17 _x3 _x5 h2 _x20 h3 _x16)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c1325 h h3 t _x9 h6 _x5 _x14 _x17 h8)
  exact c226 h h5 _x3 h9 h10 h4 _x20
theorem c7870 (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c7843 h t _x39 _x28 _x29 _x9 _x17)
  have h6 : ¬ p true 0 2 := fun t => c5792 h h5 _x29 h3 t
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p true 3 4 := fun t => c7852 h t _x39 _x28 _x29 _x9 _x17
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p true 4 6 := fun t => c7858 h t _x39 _x28 _x29 _x9 _x17
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p true 0 4 := fun t => c7865 h t _x39 _x28 _x29 _x9 _x17
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : ¬ p false 0 1 := fun t => c4881 h h13 h0 t h7
  have h15 : ¬ p false 2 5 := fun t => c7867 h t h13 h11 h9 h5 h4 h0 _x29 _x9 _x17
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c7869 h t h15 h13 h11 h9 h5 h0 _x29 _x9 _x17)
  have h17 : ¬ p false 4 5 := fun t => c738 h h2 h16 t h1 h5 h4
  have h18 : ¬ p false 5 6 := fun t => c708 h h16 h13 h1 h5 h4 t
  have h19 : p false 1 2 := Classical.byContradiction (fun t => c7720 h t h14 h15 h18 h17 h9 h7 _x29 _x9 _x17)
  exact c6482 h h19 h15 h9 h13 h18 h4 h11 h17 h0 h7 _x17
theorem c7871 (_x7 : p false 1 2) (_x1 : ¬ p false 0 1) (_x5 : p false 0 5) (_x14 : ¬ p false 2 5) (_x12 : p false 2 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c7870 h t _x28 _x29 _x9 _x17)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p true 4 6 := fun t => c769 h h1 _x28 h0 h5 h2 t
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c672 h _x5 h3 _x12 h4 h7 t
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p true 3 4 := fun t => c775 h h1 _x28 h0 h9 h2 t
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h12 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h14 : ¬ p false 1 3 := fun t => c226 h h13 h3 t _x7 h4 h7
  have h15 : ¬ p false 1 6 := fun t => c244 h h13 h3 h11 h4 _x7 t
  have h16 : ¬ p false 1 5 := fun t => c124 h _x5 h3 h11 h4 _x7 t
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c1317 h _x1 h14 _x9 h15 _x14 _x17 t h8)
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h20 : ¬ p false 2 6 := fun t => c678 h _x5 h3 _x12 t h7 h18
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c15 h h20 t)
  have h22 : ¬ p true 4 5 := fun t => c821 h h1 _x29 h2 h21 h0 t
  exact c3577 h h22 h2 _x28 h19 h6 h10 h17 _x29 h9 h5 h12 h21 h0
theorem c7872 (_x1 : ¬ p false 0 1) (_x5 : p false 0 5) (_x14 : ¬ p false 2 5) (_x12 : p false 2 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c7870 h t _x28 _x29 _x9 _x17)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p true 4 6 := fun t => c769 h h1 _x28 h0 h5 h2 t
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c672 h _x5 h3 _x12 h4 h7 t
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p true 3 4 := fun t => c775 h h1 _x28 h0 h9 h2 t
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h12 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h5 t
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h14 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h16 : ¬ p true 0 3 := fun t => c269 h t h15 _x28 h0 h9 h2
  have h17 : ¬ p true 0 6 := fun t => c267 h t h15 _x28 h0 h5 h2
  have h18 : ¬ p false 1 2 := fun t => c7871 h t _x1 _x5 _x14 _x12 _x28 _x29 _x9 _x17
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c7720 h h18 _x1 _x14 h8 t h11 h13 _x29 _x9 _x17)
  have h20 : ¬ p false 2 6 := fun t => c678 h _x5 h3 _x12 t h7 h19
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c15 h h20 t)
  have h22 : ¬ p true 4 5 := fun t => c821 h h1 _x29 h2 h21 h0 t
  have h23 : ¬ p true 0 5 := fun t => c271 h t h15 _x28 h21 h2 h5
  exact c1037 h h12 h16 h23 h17 h14 h10 h22 h6
theorem c7873 (_x5 : p false 0 5) (_x14 : ¬ p false 2 5) (_x12 : p false 2 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c7870 h t _x28 _x29 _x9 _x17)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 4 6 := fun t => c769 h h0 _x28 h3 h2 h1 t
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h2 t
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h9 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h12 : ¬ p false 5 6 := fun t => c672 h _x5 h8 _x12 h10 h5 t
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 3 4 := fun t => c775 h h0 _x28 h3 h13 h1 t
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c7872 h t _x5 _x14 _x12 _x28 _x29 _x9 _x17)
  have h17 : ¬ p false 0 4 := fun t => c4881 h t h8 h16 h7
  have h18 : ¬ p false 1 2 := fun t => c142 h h11 h16 t _x12 h15 h5
  have h19 : ¬ p false 1 6 := fun t => c186 h h8 h16 t h5 h10 _x12
  have h20 : ¬ p false 1 3 := fun t => c154 h h11 h16 t _x12 h10 h5
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c1312 h h18 h20 _x9 h19 _x14 _x17 t h12)
  have h23 : ¬ p true 0 5 := fun t => c589 h t h21 h0 _x29 h1 h13
  have h24 : ¬ p true 0 6 := fun t => c587 h t h21 h0 _x29 h2 h13
  have h25 : ¬ p true 0 3 := fun t => c129 h h21 t h2 h3 _x28 h0
  have h26 : ¬ p false 2 6 := fun t => c678 h _x5 h8 _x12 t h5 h22
  have h27 : p true 4 5 := Classical.byContradiction (fun t => c1037 h h6 h25 h23 h24 h9 h14 t h4)
  have h28 : p true 2 6 := Classical.byContradiction (fun t => c15 h h26 t)
  exact c781 h h0 _x28 h28 h1 h2 h27
theorem c7874 (_x1 : p false 0 1) (_x26 : p true 0 5) (_x20 : p false 4 6) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x39 : p true 3 6) (_x3 : p false 0 3) (_x13 : p false 2 4) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h1 : ¬ p false 1 6 := fun t => c186 h _x3 _x1 t _x20 _x13 _x12
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  exact c593 h _x26 h2 _x30 h3 _x39 _x38
theorem c7875 (_x11 : ¬ p false 1 6) (_x14 : ¬ p false 2 5) (_x12 : p false 2 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c7870 h t _x28 _x29 _x9 _x17)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p false 0 5 := fun t => c7873 h t _x14 _x12 _x28 _x29 _x9 _x17
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h8 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h4 t
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : ¬ p true 4 6 := fun t => c769 h h5 _x28 h1 h4 h0 t
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 0 1 := fun t => c7874 h t h3 h11 h9 _x12 h0 h7 h6 h5 h4
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h12 t)
  have h14 : ¬ p true 2 6 := fun t => c283 h h3 h13 _x29 h0 t h1
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c7810 h h12 h11 _x11 h2 _x14 t h7 _x29 _x9 _x17)
  have h18 : ¬ p false 3 4 := fun t => c7861 h _x11 h12 h15 h2 _x14 h11 t _x12 h7 _x29 _x9 _x17
  have h19 : ¬ p false 5 6 := fun t => c670 h h16 h7 _x12 h6 h17 t
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  exact c775 h h5 _x28 h1 h21 h0 h20
theorem c7876 (_x21 : ¬ p false 5 6) (_x8 : ¬ p false 1 3) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x39 : p true 3 6) (_x3 : p false 0 3) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p true 4 6 := fun t => c769 h _x30 _x28 h1 h0 _x39 t
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : ¬ p false 3 4 := fun t => c6890 h _x8 _x14 _x6 _x21 _x17 _x3 _x5 _x2 h3 _x15 _x1 t
  have h6 : ¬ p true 3 4 := fun t => c775 h _x30 _x28 h1 h4 _x39 t
  exact c16 h h5 h6
theorem c7877 (_x14 : ¬ p false 2 5) (_x12 : p false 2 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h0 t
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c7870 h t _x28 _x29 _x9 _x17)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : ¬ p true 4 6 := fun t => c769 h h7 _x28 h8 h0 h3 t
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 0 5 := fun t => c7873 h t _x14 _x12 _x28 _x29 _x9 _x17
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : ¬ p false 0 1 := fun t => c7874 h t h12 h10 h2 _x12 h3 h4 h5 h7 h0
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h15 : ¬ p true 2 6 := fun t => c283 h h12 h14 _x29 h3 t h8
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c7875 h t _x14 _x12 _x28 _x29 _x9 _x17)
  have h18 : ¬ p false 1 3 := fun t => c216 h h4 h2 h5 h10 h17 t
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c7876 h t h18 h16 h13 h11 _x14 h2 h3 h4 _x28 h6 h7 _x17)
  have h20 : ¬ p false 4 5 := fun t => c670 h h6 h4 _x12 h5 t h19
  have h21 : ¬ p false 3 4 := fun t => c7809 h h17 h20 t h2 h16 h19 h4 _x29 _x9 _x17
  have h22 : ¬ p false 0 4 := fun t => c6478 h h17 h11 _x14 t h16 h10 h20 h4 _x12 h2 _x17
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c16 h h21 t)
  have h24 : p true 0 4 := Classical.byContradiction (fun t => c4 h h22 t)
  exact c31 h h24 h14 _x28 h8 h0 h23
theorem c7878 (_x21 : p false 5 6) (_x27 : ¬ p true 0 6) (_x41 : ¬ p true 4 6) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x14 : p false 2 5) (_x23 : ¬ p true 0 2) (_x12 : p false 2 3) (_x39 : p true 3 6) (_x3 : p false 0 3) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x30 : p true 1 4) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : ¬ p false 4 5 := fun t => c674 h _x6 _x3 _x12 _x14 t h0
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  have h3 : ¬ p false 3 4 := fun t => c682 h _x6 _x3 t _x13 _x14 _x21
  have h4 : ¬ p false 0 4 := fun t => c676 h t _x3 _x12 _x14 _x21 h0
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h7 : ¬ p true 2 3 := fun t => c23 h _x26 _x22 _x28 t h5 h2
  have h8 : ¬ p true 5 6 := fun t => c517 h _x26 _x22 _x30 h5 _x39 t
  have h9 : ¬ p true 1 6 := fun t => c539 h _x26 _x22 t _x39 h5 h2
  have h10 : ¬ p true 2 5 := fun t => c139 h _x26 h6 h5 _x29 _x28 t
  exact c1594 h _x23 h7 _x34 h10 _x27 h9 _x41 h8
theorem c7879 (_x1 : ¬ p false 0 1) (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c7877 h t _x12 _x28 _x29 _x9 _x17)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h2 t
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c7870 h t _x28 _x29 _x9 _x17)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h7 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p true 4 6 := fun t => c523 h h0 h11 h10 t h5 h2
  have h13 : ¬ p true 2 6 := fun t => c271 h h0 h11 _x28 t h5 h2
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h16 : ¬ p false 4 5 := fun t => c674 h h9 h6 _x12 h1 t h14
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h18 : ¬ p true 0 6 := fun t => c519 h t h11 h10 h17 h2 h5
  have h19 : ¬ p false 5 6 := fun t => c7878 h t h18 h12 h11 h0 h1 h3 _x12 h5 h6 h7 _x28 h8 h9 _x29 h10
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h21 : ¬ p true 3 4 := fun t => c517 h h0 h11 h10 t h5 h20
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h21)
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c7866 h t _x5 h16 h19 _x1 h14 h6 _x29 _x9 _x17)
  exact c7836 h h23 h19 h22 _x1 h4 h16 h15 h14 h6 _x29 _x9 _x17
theorem c7880 (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c7877 h t _x12 _x28 _x29 _x9 _x17)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h1 t
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c7870 h t _x28 _x29 _x9 _x17)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c7879 h t _x5 _x12 _x28 _x29 _x9 _x17)
  have h9 : ¬ p false 0 4 := fun t => c4881 h t h5 h8 h3
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p true 5 6 := fun t => c589 h h7 h10 h6 _x29 h4 t
  have h12 : ¬ p true 1 6 := fun t => c593 h h7 h10 h6 t h4 h1
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  exact c306 h h5 h8 h14 h13 h0 _x12
theorem c7881 (_x21 : p false 5 6) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x39 : p true 3 6) (_x3 : p false 0 3) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c682 h _x6 _x3 t _x13 _x14 _x21
  have h1 : ¬ p false 4 5 := fun t => c670 h _x6 _x3 _x12 _x13 t _x21
  have h2 : ¬ p false 4 6 := fun t => c672 h _x5 _x3 _x12 _x13 t _x21
  have h3 : ¬ p false 1 6 := fun t => c306 h _x3 _x1 t _x21 _x14 _x12
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h8 : ¬ p true 2 6 := fun t => c4194 h _x28 _x13 _x30 h5 _x29 t _x14 _x38 _x5 _x3
  have h9 : ¬ p true 2 5 := fun t => c769 h _x30 _x28 t _x38 _x39 h6
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h11 : ¬ p true 1 5 := fun t => c3247 h _x38 h7 _x29 _x39 h4 t _x34 _x30 h5 h8 h6 h9
  have h12 : ¬ p false 1 5 := fun t => c5785 h t _x6 _x1 h10 _x39 _x13 _x14 h4 _x3 _x12 _x38
  exact c10 h h12 h11
theorem c7882 (_x20 : ¬ p false 4 6) (_x32 : p true 1 6) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x39 : p true 3 6) (_x3 : p false 0 3) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 _x38 t
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 h2
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : ¬ p false 5 6 := fun t => c7881 h t _x1 _x5 _x14 _x12 _x39 _x3 _x34 _x28 _x13 _x6 _x29 h0 _x38
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p true 0 6 := fun t => c587 h t h4 h0 _x29 _x38 h6
  have h8 : ¬ p true 0 5 := fun t => c589 h t h4 h0 _x29 _x39 h6
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h10 : ¬ p true 2 5 := fun t => c769 h h0 _x28 t _x38 _x39 h9
  have h11 : ¬ p true 0 1 := fun t => c509 h h4 t _x29 _x38 h6 h9
  have h12 : ¬ p false 1 3 := fun t => c3881 h t _x13 _x39 _x12 _x38 h9 h6 _x14 _x5 _x1
  have h13 : ¬ p true 2 3 := fun t => c749 h h0 _x28 t _x38 h6 h9
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c2309 h h11 h8 _x32 h13 h10 _x34 h7 h0 t _x38 h6)
  have h15 : ¬ p true 4 5 := fun t => c3882 h t _x34 _x39 h0 _x38 _x32 h9 h6 h10 _x28
  have h16 : ¬ p true 3 4 := fun t => c787 h h0 _x28 h14 h6 _x38 t
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h19 : ¬ p false 3 6 := fun t => c738 h _x6 _x5 h17 _x13 _x12 t
  have h20 : ¬ p false 2 6 := fun t => c740 h _x6 _x5 h17 h18 _x12 t
  have h21 : ¬ p false 1 5 := fun t => c66 h _x3 _x1 t h17 _x13 _x12
  have h22 : ¬ p false 1 2 := fun t => c32 h _x3 _x1 t _x14 h17 h18
  exact c1362 h h22 h12 _x9 h21 h20 h19 _x20 h5
theorem c7883 (_x32 : p true 1 6) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x39 : p true 3 6) (_x3 : p false 0 3) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 _x38 t
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 h2
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : ¬ p false 5 6 := fun t => c7881 h t _x1 _x5 _x14 _x12 _x39 _x3 _x34 _x28 _x13 _x6 _x29 h0 _x38
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p true 0 6 := fun t => c587 h t h4 h0 _x29 _x38 h6
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c7882 h t _x32 _x1 _x5 _x14 _x12 _x39 _x3 _x34 _x28 _x13 _x6 _x29 _x9 _x38)
  have h9 : ¬ p false 3 4 := fun t => c730 h _x6 _x5 _x14 _x12 t h8
  have h10 : ¬ p false 4 5 := fun t => c674 h _x6 _x3 _x12 _x14 t h8
  have h11 : ¬ p false 1 5 := fun t => c406 h _x6 _x1 t _x14 _x13 h8
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h15 : ¬ p true 2 6 := fun t => c787 h h0 _x28 t h6 _x38 h12
  have h16 : ¬ p true 2 5 := fun t => c775 h h0 _x28 t h6 _x39 h12
  have h17 : ¬ p true 2 3 := fun t => c753 h h0 _x28 t _x39 h6 h13
  exact c3283 h h7 h17 _x39 _x34 h14 _x38 h12 h15 _x32 h6 h13 h0 h16
theorem c7884 (_x1 : p false 0 1) (_x5 : p false 0 5) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x39 : p true 3 6) (_x3 : p false 0 3) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 _x38 t
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 h1
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : ¬ p false 5 6 := fun t => c7881 h t _x1 _x5 _x14 _x12 _x39 _x3 _x34 _x28 _x13 _x6 _x29 h2 _x38
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p true 0 5 := fun t => c589 h t h4 h2 _x29 _x39 h6
  have h8 : ¬ p true 0 6 := fun t => c587 h t h4 h2 _x29 _x38 h6
  have h9 : ¬ p true 1 6 := fun t => c7883 h t _x1 _x5 _x14 _x12 _x39 _x3 _x34 _x28 _x13 _x6 _x29 _x9 _x38
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 3 6 := fun t => c302 h _x5 _x1 h10 t _x12 _x14
  have h12 : ¬ p false 4 6 := fun t => c186 h _x3 _x1 h10 t _x13 _x12
  have h13 : ¬ p false 1 5 := fun t => c358 h _x6 _x3 _x12 _x14 t h10
  have h14 : ¬ p false 1 3 := fun t => c376 h _x6 _x5 _x14 _x12 t h10
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h17 : ¬ p true 2 5 := fun t => c769 h h2 _x28 t _x38 _x39 h15
  have h18 : ¬ p true 0 1 := fun t => c509 h h4 t _x29 _x38 h6 h15
  have h19 : ¬ p true 2 3 := fun t => c749 h h2 _x28 t _x38 h6 h15
  have h20 : ¬ p true 0 3 := fun t => c557 h h4 t _x29 h16 h6 h15
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c947 h h18 h20 h7 h8 h19 _x34 h17 t)
  have h22 : ¬ p true 3 4 := fun t => c787 h h2 _x28 h21 h6 _x38 t
  have h23 : ¬ p true 4 5 := fun t => c781 h h2 _x28 h21 _x39 _x38 t
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h22)
  have h25 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h23)
  have h26 : ¬ p false 1 2 := fun t => c32 h _x3 _x1 t _x14 h25 h24
  have h27 : ¬ p false 2 6 := fun t => c180 h _x3 _x1 h10 t _x13 h24
  exact c1362 h h26 h14 _x9 h13 h27 h11 h12 h5
theorem c7885 (_x16 : p false 3 4) (_x20 : ¬ p false 4 6) (_x11 : p false 1 6) (_x12 : p false 2 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c7877 h t _x12 _x28 _x29 _x9 _x17)
  have h3 : ¬ p false 1 5 := fun t => c358 h h1 h0 _x12 h2 t _x11
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c7870 h t _x28 _x29 _x9 _x17)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h8 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c7880 h t _x12 _x28 _x29 _x9 _x17)
  have h10 : ¬ p false 0 1 := fun t => c7884 h t h9 h2 _x12 h5 h0 h8 _x28 h7 h1 _x29 _x9 h6
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h13 : ¬ p true 0 4 := fun t => c529 h t h11 h4 h6 h5 h12
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h16 : ¬ p true 0 5 := fun t => c523 h t h11 h15 h12 h5 h6
  have h17 : ¬ p true 2 5 := fun t => c769 h h15 _x28 t h6 h5 h12
  have h18 : ¬ p false 1 3 := fun t => c376 h h1 h9 h2 _x12 t _x11
  have h19 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h6 t
  have h20 : ¬ p false 1 2 := fun t => c244 h h1 h0 _x16 h7 t _x11
  have h21 : ¬ p false 5 6 := fun t => c714 h h1 h14 _x16 _x12 h2 t
  have h22 : ¬ p false 3 6 := fun t => c732 h h1 h9 h2 h7 _x16 t
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c1362 h h20 h18 _x9 h3 t h22 _x20 h21)
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  have h25 : ¬ p false 4 5 := fun t => c7073 h h1 _x16 _x12 h10 _x9 h3 h20 t h14 h0 h2 h22
  have h26 : ¬ p true 2 3 := fun t => c749 h h15 _x28 t h6 h24 h12
  have h27 : ¬ p true 0 3 := fun t => c525 h t h11 h15 h12 h24 h6
  have h28 : p true 4 5 := Classical.byContradiction (fun t => c19 h h25 t)
  have h29 : ¬ p true 0 6 := fun t => c6487 h h23 h25 h15 h26 h0 h11 _x12 h19 _x17 t _x29
  have h30 : p true 2 6 := Classical.byContradiction (fun t => c937 h h27 h13 h16 h29 h26 h8 h17 t)
  exact c4194 h _x28 h7 h15 h28 _x29 h30 h2 h6 h9 h0
theorem c7886 (_x20 : ¬ p false 4 6) (_x11 : p false 1 6) (_x12 : p false 2 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c7877 h t _x12 _x28 _x29 _x9 _x17)
  have h3 : ¬ p false 1 5 := fun t => c358 h h1 h0 _x12 h2 t _x11
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h7 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c7870 h t _x28 _x29 _x9 _x17)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c7880 h t _x12 _x28 _x29 _x9 _x17)
  have h10 : ¬ p false 0 1 := fun t => c7884 h t h9 h2 _x12 h8 h0 h7 _x28 h6 h1 _x29 _x9 h5
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h14 : ¬ p true 2 5 := fun t => c769 h h12 _x28 t h5 h8 h13
  have h15 : ¬ p true 0 4 := fun t => c529 h t h11 h4 h5 h8 h13
  have h16 : ¬ p false 3 4 := fun t => c7885 h t _x20 _x11 _x12 _x28 _x29 _x9 _x17
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p true 2 6 := fun t => c783 h h4 _x28 t h13 h17 h5
  have h19 : ¬ p true 5 6 := fun t => c7846 h h13 h11 h17 t h7 _x28 _x29 h12 h5
  have h20 : ¬ p true 0 6 := fun t => c527 h t h11 h4 h5 h17 h13
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h22 : ¬ p false 4 5 := fun t => c670 h h1 h0 _x12 h6 t h21
  have h23 : p true 4 5 := Classical.byContradiction (fun t => c19 h h22 t)
  have h24 : ¬ p true 2 3 := fun t => c751 h h4 _x28 t h8 h13 h23
  exact c2205 h h11 h24 h14 h4 h7 h15 h20 _x29 h18 h8 h23 h13
theorem c7887 (_x11 : p false 1 6) (_x12 : p false 2 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h3 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c7870 h t _x28 _x29 _x9 _x17)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c7877 h t _x12 _x28 _x29 _x9 _x17)
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c7880 h t _x12 _x28 _x29 _x9 _x17)
  have h8 : ¬ p false 0 1 := fun t => c7884 h t h7 h6 _x12 h5 h4 h3 _x28 h2 h1 _x29 _x9 h0
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h11 : ¬ p false 1 5 := fun t => c358 h h1 h4 _x12 h6 t _x11
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c7886 h t _x11 _x12 _x28 _x29 _x9 _x17)
  have h14 : ¬ p false 3 4 := fun t => c730 h h1 h7 h6 _x12 t h13
  have h15 : ¬ p false 4 5 := fun t => c674 h h1 h4 _x12 h6 t h13
  have h16 : ¬ p false 5 6 := fun t => c672 h h7 h4 _x12 h2 h13 t
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h20 : ¬ p true 0 5 := fun t => c517 h t h9 h10 h17 h5 h19
  have h21 : ¬ p true 2 5 := fun t => c775 h h10 _x28 t h19 h5 h17
  have h22 : ¬ p true 2 6 := fun t => c4194 h _x28 h2 h10 h18 _x29 t h6 h0 h7 h4
  have h23 : ¬ p true 2 3 := fun t => c753 h h10 _x28 t h5 h19 h18
  have h24 : ¬ p true 0 3 := fun t => c521 h t h9 h10 h18 h19 h5
  have h25 : ¬ p true 0 6 := fun t => c519 h t h9 h10 h18 h0 h5
  have h26 : ¬ p true 0 4 := fun t => c535 h t h9 h12 h19 h5 h17
  exact c937 h h24 h26 h20 h25 h23 h3 h21 h22
theorem c7888 (_x20 : p false 4 6) (_x32 : p true 1 6) (_x22 : p true 0 1) (_x5 : p false 0 5) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x39 : p true 3 6) (_x3 : p false 0 3) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c730 h _x6 _x5 _x14 _x12 t _x20
  have h1 : ¬ p false 4 5 := fun t => c674 h _x6 _x3 _x12 _x14 t _x20
  have h2 : ¬ p false 5 6 := fun t => c672 h _x5 _x3 _x12 _x13 _x20 t
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h6 : ¬ p true 0 5 := fun t => c517 h t _x22 _x30 h3 _x39 h5
  have h7 : ¬ p true 2 5 := fun t => c775 h _x30 _x28 t h5 _x39 h3
  have h8 : ¬ p true 0 4 := fun t => c547 h t _x22 _x32 h5 _x38 h3
  have h9 : ¬ p true 2 6 := fun t => c4194 h _x28 _x13 _x30 h4 _x29 t _x14 _x38 _x5 _x3
  have h10 : ¬ p true 2 3 := fun t => c753 h _x30 _x28 t _x39 h5 h4
  have h11 : ¬ p true 0 3 := fun t => c521 h t _x22 _x30 h4 h5 _x39
  have h12 : ¬ p true 0 6 := fun t => c519 h t _x22 _x30 h4 _x38 _x39
  exact c937 h h11 h8 h6 h12 h10 _x34 h7 h9
theorem c7889 (_x37 : p true 3 4) (_x41 : p true 4 6) (_x32 : p true 1 6) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x39 : p true 3 6) (_x3 : p false 0 3) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 5 := fun t => c769 h _x30 _x28 t _x38 _x39 _x41
  have h1 : ¬ p true 5 6 := fun t => c7846 h _x41 _x22 _x37 t _x34 _x28 _x29 _x30 _x38
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : ¬ p true 2 6 := fun t => c3836 h t _x39 _x38 _x37 _x12 _x30 _x29 _x32 _x41 h1 h0 _x28 _x6 _x3
  have h4 : ¬ p false 4 5 := fun t => c670 h _x6 _x3 _x12 _x13 t h2
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : ¬ p true 0 6 := fun t => c519 h t _x22 _x30 h5 _x38 _x39
  have h7 : ¬ p true 0 3 := fun t => c545 h t _x22 _x32 _x41 h5 _x38
  have h8 : ¬ p true 2 3 := fun t => c747 h _x32 _x28 t _x38 h5 _x41
  exact c3246 h h6 h7 h8 _x38 _x32 _x39 _x34 _x30 h5 h3 _x41 h0
theorem c7890 (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x19 : p false 4 5) (_x21 : ¬ p false 5 6) (_x18 : ¬ p false 3 6) (_x16 : p false 3 4) (_x20 : ¬ p false 4 6) (_x1 : ¬ p false 0 1) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x3 : p false 0 3) (_x13 : p false 2 4) (_x9 : ¬ p false 1 4) : False := by
  have h0 : ¬ p false 1 3 := fun t => c96 h _x3 _x2 _x13 _x19 _x10 t
  have h1 : ¬ p false 1 2 := fun t => c124 h _x5 _x3 _x16 _x13 t _x10
  exact c1382 h _x1 h1 h0 _x9 _x15 _x18 _x20 _x21
theorem c7891 (_x12 : p false 2 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c7870 h t _x28 _x29 _x9 _x17)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h2 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h6 t
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c7877 h t _x12 _x28 _x29 _x9 _x17)
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c7880 h t _x12 _x28 _x29 _x9 _x17)
  have h11 : ¬ p false 0 1 := fun t => c7884 h t h10 h9 _x12 h0 h1 h2 _x28 h3 h4 _x29 _x9 h6
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h13 : ¬ p false 1 6 := fun t => c7887 h t _x12 _x28 _x29 _x9 _x17
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p false 4 6 := fun t => c7888 h t h14 h12 h10 h9 _x12 h0 h1 h2 _x28 h3 h4 _x29 h5 h6
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h17 : ¬ p true 2 5 := fun t => c769 h h5 _x28 t h6 h0 h16
  have h18 : ¬ p true 3 4 := fun t => c7889 h t h16 h14 h12 _x12 h0 h1 h2 _x28 h3 h4 _x29 h5 h6
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  have h20 : ¬ p false 3 6 := fun t => c732 h h4 h10 h9 h3 h19 t
  have h21 : ¬ p false 5 6 := fun t => c682 h h4 h1 h19 h3 h9 t
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  have h23 : ¬ p true 0 4 := fun t => c509 h t h12 _x29 h6 h22 h16
  have h24 : ¬ p true 4 5 := fun t => c3882 h t h2 h0 h5 h6 h14 h16 h22 h17 _x28
  have h25 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h23)
  have h26 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h24)
  have h27 : ¬ p false 2 6 := fun t => c740 h h4 h10 h26 h19 _x12 t
  have h28 : ¬ p false 1 5 := fun t => c7890 h t h27 h26 h21 h20 h19 h15 h11 h10 h8 h1 h3 _x9
  have h29 : ¬ p false 1 3 := fun t => c7075 h h10 h28 t h26 h1 h19 _x12 h25 h11 h9 h20
  exact c1367 h h11 h29 _x9 h28 h27 h20 h15 h21
theorem c7892 (_x15 : p false 2 6) (_x22 : p true 0 1) (_x19 : p false 4 5) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h1 : ¬ p false 2 3 := fun t => c7891 h t _x28 _x29 _x9 _x17
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c7870 h t _x28 _x29 _x9 _x17)
  have h5 : ¬ p true 0 2 := fun t => c177 h t _x22 h3 _x41 h4 h2
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p true 0 4 := fun t => c145 h t _x22 _x28 h2 h4 _x41
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : ¬ p false 0 1 := fun t => c4881 h h8 h0 t h6
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : ¬ p true 5 6 := fun t => c749 h h3 _x28 h2 h11 t _x41
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 3 6 := fun t => c640 h h0 h6 h10 _x19 h13 t
  have h15 : ¬ p true 0 5 := fun t => c523 h t _x22 h3 _x41 h4 h11
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : ¬ p true 2 5 := fun t => c769 h h3 _x28 t h11 h4 _x41
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h20 : ¬ p false 3 4 := fun t => c682 h h19 h0 t h10 h18 h13
  have h21 : ¬ p false 1 6 := fun t => c7546 h _x15 t h0 h8 _x19 h13 h16 h1 h10 _x9 _x17
  have h22 : p false 1 2 := Classical.byContradiction (fun t => c1227 h h9 t _x9 h21 h1 h20 _x17 h14)
  have h23 : p false 1 5 := Classical.byContradiction (fun t => c1217 h h9 _x9 t h21 h1 h20 _x17 h14)
  exact c482 h h19 h8 _x19 h23 h22 _x15
theorem c7893 (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c7870 h t _x28 _x29 _x9 _x17)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 2 5 := fun t => c769 h h2 _x28 t h4 h3 _x41
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h9 : ¬ p false 2 3 := fun t => c7891 h t _x28 _x29 _x9 _x17
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p true 5 6 := fun t => c749 h h2 _x28 h10 h4 t _x41
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 3 4 := fun t => c682 h h7 h1 t h8 h6 h12
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : ¬ p true 0 6 := fun t => c143 h t _x22 _x28 h10 h14 _x41
  have h16 : ¬ p true 0 2 := fun t => c177 h t _x22 h2 _x41 h3 h10
  have h17 : ¬ p true 0 4 := fun t => c145 h t _x22 _x28 h10 h3 _x41
  have h18 : ¬ p false 2 6 := fun t => c7892 h t _x22 h0 _x41 _x28 _x29 _x9 _x17
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h20 : ¬ p true 0 3 := fun t => c7714 h h14 _x41 h5 h16 h19 _x40 h17 t _x28 h2 h4
  have h21 : ¬ p true 1 5 := fun t => c847 h t h2 _x41 h19 h10 h4
  exact c1089 h h16 h20 h17 h15 h21 h5 _x40 h11
theorem c7894 (_x15 : ¬ p false 2 6) (_x7 : ¬ p false 1 2) (_x1 : p false 0 1) (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x12 : ¬ p false 2 3) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : ¬ p true 5 6 := fun t => c749 h h1 _x28 h2 _x38 t h3
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p true 2 5 := fun t => c769 h h1 _x28 t _x38 _x39 h3
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : ¬ p true 1 6 := fun t => c3823 h h8 _x38 h0 _x39 h2 h1 _x29 t h3 h4 h6 _x28
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 0 2 := fun t => c428 h t _x1 h10 h5 _x19 _x13
  have h12 : ¬ p false 0 4 := fun t => c426 h t _x1 h10 h5 h7 _x13
  exact c1480 h h11 _x7 _x12 _x15 h12 _x9 _x16 _x20
theorem c7895 (_x11 : p false 1 6) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x19 : p false 4 5) (_x37 : p true 3 4) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c428 h t _x1 _x11 _x21 _x19 _x13
  have h1 : ¬ p false 0 5 := fun t => c418 h t _x1 _x11 _x15 _x13 _x19
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  exact c75 h h3 h2 _x28 _x30 _x37 _x38
theorem c7896 (_x40 : ¬ p true 4 5) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c7870 h t _x28 _x29 _x9 _x17)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : ¬ p true 2 5 := fun t => c769 h h1 _x28 t h3 h2 h4
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h9 : ¬ p false 2 3 := fun t => c7891 h t _x28 _x29 _x9 _x17
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p true 5 6 := fun t => c749 h h1 _x28 h10 h3 t h4
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 3 4 := fun t => c682 h h7 h0 t h8 h6 h12
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h16 : ¬ p true 0 1 := fun t => c7893 h t _x40 h4 _x28 _x29 _x9 _x17
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h18 : ¬ p false 1 2 := fun t => c382 h h7 h17 t h8 h15 h12
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c7894 h t h18 h17 h15 h13 _x20 h9 h2 _x28 h8 _x29 _x9 h3)
  have h20 : ¬ p false 1 5 := fun t => c410 h h7 h17 t h15 h8 h19
  have h21 : ¬ p false 1 6 := fun t => c7895 h t h19 h17 h15 h14 h12 _x28 h8 h1 h3
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c1212 h h18 _x9 h20 h21 h9 h13 _x17 t)
  have h23 : ¬ p false 0 2 := fun t => c640 h h0 t h8 h15 h12 h22
  have h24 : ¬ p false 0 5 := fun t => c698 h t h0 h22 h19 h8 h15
  have h25 : p true 0 2 := Classical.byContradiction (fun t => c2 h h23 t)
  have h26 : p true 0 5 := Classical.byContradiction (fun t => c5 h h24 t)
  exact c75 h h26 h25 _x28 h1 h14 h3
theorem c7897 (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c7891 h t _x28 _x29 _x9 _x17
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c7870 h t _x28 _x29 _x9 _x17)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : ¬ p true 2 5 := fun t => c769 h h6 _x28 t h7 h2 h8
  have h10 : ¬ p true 5 6 := fun t => c749 h h6 _x28 h1 h7 t h8
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c7896 h t _x20 _x28 _x29 _x9 _x17)
  have h14 : ¬ p true 2 6 := fun t => c785 h _x29 _x28 t h8 h13 h7
  have h15 : ¬ p true 1 6 := fun t => c747 h t _x28 h1 h7 h13 h8
  have h16 : ¬ p true 1 5 := fun t => c751 h t _x28 h1 h2 h8 h13
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h20 : ¬ p false 0 4 := fun t => c478 h h5 t h4 h11 h19 h18
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  have h22 : ¬ p true 0 2 := fun t => c73 h h21 t _x28 _x29 h7 h13
  have h23 : ¬ p true 0 1 := fun t => c145 h h21 t _x28 h1 h2 h8
  have h24 : ¬ p true 0 5 := fun t => c131 h t h21 h6 _x28 h1 h7
  have h25 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h22)
  have h26 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h23)
  have h27 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h24)
  have h28 : ¬ p false 3 6 := fun t => c332 h h3 h25 h11 h19 h18 t
  exact c7593 h h3 h27 h11 h19 h17 h26 h12 h18 h28 h25 h4 _x17
theorem c7898 (_x2 : p false 0 2) (_x11 : p false 1 6) (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x20 : p false 4 6) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x3 : p false 0 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : ¬ p true 2 6 := fun t => c781 h _x30 _x28 t _x39 _x38 _x40
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : ¬ p false 3 4 := fun t => c180 h _x3 h0 _x11 h2 _x13 t
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : ¬ p true 5 6 := fun t => c753 h _x30 _x28 _x33 _x39 t _x40
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p false 0 4 := fun t => c4881 h t _x3 h0 _x2
  have h8 : ¬ p false 1 5 := fun t => c416 h _x2 h0 t h6 _x20 _x13
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h11 : ¬ p true 0 5 := fun t => c131 h t h9 _x30 _x28 _x33 _x38
  have h12 : ¬ p true 0 3 := fun t => c117 h h9 t _x33 _x28 h10 _x40
  have h13 : ¬ p true 4 6 := fun t => c751 h h10 _x28 _x33 _x39 t _x40
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c3156 h h11 h12 _x22 h5 _x33 t h10 _x40 h1 h13 _x29)
  have h16 : ¬ p true 2 5 := fun t => c3683 h _x40 _x22 _x33 _x30 h4 h10 h13 h15 _x29 h5 h1 t _x28
  have h17 : ¬ p false 2 5 := fun t => c422 h h14 h0 _x11 _x20 _x13 t
  exact c14 h h17 h16
theorem c7899 (_x11 : p false 1 6) (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x20 : p false 4 6) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x3 : p false 0 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : ¬ p true 5 6 := fun t => c753 h _x30 _x28 _x33 _x39 t _x40
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : ¬ p true 2 6 := fun t => c781 h _x30 _x28 t _x39 _x38 _x40
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : ¬ p false 3 4 := fun t => c180 h _x3 h0 _x11 h4 _x13 t
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : ¬ p false 0 2 := fun t => c7898 h t _x11 _x22 _x40 _x20 _x33 _x39 _x3 _x28 _x13 _x29 _x30 _x38
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p true 0 5 := fun t => c75 h t h8 _x28 _x30 h6 _x38
  have h10 : ¬ p true 0 4 := fun t => c73 h t h8 _x28 _x29 _x38 _x40
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h13 : ¬ p false 2 5 := fun t => c422 h h11 h0 _x11 _x20 _x13 t
  have h14 : ¬ p false 1 5 := fun t => c414 h h12 h0 t h2 h4 _x13
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h17 : ¬ p true 4 6 := fun t => c769 h _x30 _x28 h15 _x38 _x39 t
  have h18 : ¬ p true 1 6 := fun t => c771 h t _x28 h15 _x40 h6 _x39
  exact c3659 h _x22 _x33 _x40 _x30 h6 h16 h17 h18 _x29 h1 h3 h15 _x28
theorem c7900 (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x16 : ¬ p false 3 4) (_x14 : p false 2 5) (_x11 : ¬ p false 1 6) (_x1 : p false 0 1) (_x21 : p false 5 6) (_x20 : p false 4 6) (_x12 : ¬ p false 2 3) (_x3 : p false 0 3) (_x13 : p false 2 4) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 1 2 := fun t => c384 h _x5 _x1 t _x13 _x20 _x21
  have h1 : ¬ p false 3 6 := fun t => c702 h _x5 _x3 t _x20 _x13 _x14
  exact c1212 h h0 _x9 _x10 _x11 _x12 _x16 _x17 h1
theorem c7901 (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c7891 h t _x28 _x29 _x9 _x17
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c7870 h t _x28 _x29 _x9 _x17)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p true 5 6 := fun t => c753 h h3 _x28 h1 h2 t _x40
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c7897 h t _x28 _x29 _x9 _x17)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h12 : ¬ p false 1 6 := fun t => c7899 h t _x22 _x40 h6 h1 h2 h7 _x28 h8 _x29 h3 h10
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 2 5 := fun t => c843 h h13 h3 _x40 t h1 h2
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h16 : ¬ p false 3 4 := fun t => c682 h h9 h7 t h8 h15 h5
  have h17 : ¬ p false 1 5 := fun t => c406 h h9 h11 t h15 h8 h6
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h19 : ¬ p false 0 5 := fun t => c7900 h t h17 h16 h15 h12 h11 h5 h6 h0 h7 h8 _x9 _x17
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h19 t)
  have h21 : ¬ p true 0 4 := fun t => c593 h h20 t h3 h13 h2 h10
  have h22 : ¬ p true 0 2 := fun t => c75 h h20 t _x28 h3 h18 h10
  have h23 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h21)
  have h24 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h22)
  exact c4881 h h23 h7 h11 h24
theorem c7902 (_x11 : ¬ p false 1 6) (_x40 : p true 4 5) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h1 : ¬ p false 2 3 := fun t => c7891 h t _x28 _x29 _x9 _x17
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c7901 h t _x40 _x28 _x29 _x9 _x17)
  have h6 : ¬ p true 0 2 := fun t => c57 h t h5 h3 _x40 h4 h2
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p true 0 4 := fun t => c25 h t h5 _x28 h2 h4 _x40
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : ¬ p false 0 1 := fun t => c4881 h h9 h0 t h7
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c7870 h t _x28 _x29 _x9 _x17)
  have h12 : ¬ p true 5 6 := fun t => c753 h h3 _x28 h2 h11 t _x40
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h17 : ¬ p true 2 5 := fun t => c843 h h16 h3 _x40 t h2 h11
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h19 : ¬ p false 3 4 := fun t => c682 h h15 h0 t h14 h18 h13
  have h20 : ¬ p false 3 6 := fun t => c704 h h9 h0 t h13 h18 h14
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c1217 h h10 _x9 t _x11 h1 h19 _x17 h20)
  have h22 : p false 1 2 := Classical.byContradiction (fun t => c1227 h h10 t _x9 _x11 h1 h19 _x17 h20)
  exact c474 h h15 h9 h14 h22 h21 h13
theorem c7903 (_x10 : p false 1 5) (_x8 : ¬ p false 1 3) (_x11 : p false 1 6) (_x1 : ¬ p false 0 1) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : ¬ p false 2 5 := fun t => c478 h h1 _x4 h0 t _x10 _x11
  have h3 : ¬ p false 4 5 := fun t => c460 h _x4 _x2 _x15 _x11 _x10 t
  have h4 : ¬ p false 1 2 := fun t => c474 h h1 _x4 h0 t _x10 _x21
  have h5 : ¬ p false 0 5 := fun t => c448 h t _x2 h0 _x20 _x11 _x10
  exact c1336 h _x1 h4 _x8 _x9 h5 h2 _x17 h3
theorem c7904 (_x16 : p false 3 4) (_x40 : p true 4 5) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c7902 h t _x40 _x28 _x29 _x9 _x17)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c7794 h t _x28 _x29 _x9 _x17)
  have h2 : ¬ p false 2 3 := fun t => c7891 h t _x28 _x29 _x9 _x17
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c7901 h t _x40 _x28 _x29 _x9 _x17)
  have h7 : ¬ p true 0 2 := fun t => c57 h t h6 h4 _x40 h5 h3
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p true 0 4 := fun t => c25 h t h6 _x28 h3 h5 _x40
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : ¬ p false 0 1 := fun t => c4881 h h10 h1 t h8
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c7870 h t _x28 _x29 _x9 _x17)
  have h13 : ¬ p true 5 6 := fun t => c753 h h4 _x28 h3 h12 t _x40
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p true 2 6 := fun t => c781 h h4 _x28 t h12 h5 _x40
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c7897 h t _x28 _x29 _x9 _x17)
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h20 : ¬ p false 0 5 := fun t => c684 h t h1 _x16 h18 h16 h14
  have h21 : ¬ p false 4 5 := fun t => c6891 h h19 t _x17 h1 h20 h10 h8 h17 h16 h11 _x16
  exact c7809 h h0 h21 _x16 h8 h16 h14 h1 _x29 _x9 _x17
end A5.SevenCert
