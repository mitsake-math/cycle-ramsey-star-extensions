import A5Seven038
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c8718 (_x1 : ¬ p false 0 1) (_x6 : ¬ p false 0 6) (_x38 : ¬ p true 3 5) (_x24 : ¬ p true 0 3) (_x30 : p true 1 4) (_x23 : ¬ p true 0 2) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h4 : ¬ p false 0 4 := fun t => c8715 h t h3 h2 _x30 h1 _x7 _x41 _x26 _x29
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p true 2 5 := fun t => c8712 h t h3 h2 _x30 h1 h12 h11 h9 h7 _x41 _x26
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h16 : ¬ p false 2 6 := fun t => c8717 h t h15 _x6 _x38 _x24 _x30 _x23 h12 _x41 _x26 _x29
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : ¬ p true 3 4 := fun t => c259 h h0 h5 t _x29 h12 h17
  have h19 : ¬ p true 4 5 := fun t => c391 h _x26 h15 h12 h17 _x41 t
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c1692 h _x24 h8 h18 t h6 h13 h19 h10)
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h19)
  have h23 : ¬ p false 4 6 := fun t => c656 h h2 h1 h14 h11 t h20
  have h24 : ¬ p false 1 4 := fun t => c100 h h2 h1 h14 h7 t h20
  have h25 : ¬ p true 2 4 := fun t => c163 h h5 h15 _x29 h21 h17 t
  have h26 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h25)
  have h27 : ¬ p false 3 6 := fun t => c640 h h2 h1 h26 h22 h11 t
  have h28 : ¬ p false 1 3 := fun t => c96 h h2 h1 h26 h22 h7 t
  exact c1386 h _x1 _x7 h28 h24 _x6 h16 h27 h23
theorem c8719 (_x6 : ¬ p false 0 6) (_x38 : ¬ p true 3 5) (_x24 : ¬ p true 0 3) (_x30 : p true 1 4) (_x23 : ¬ p true 0 2) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h3 : ¬ p false 0 4 := fun t => c8715 h t h2 h1 _x30 h0 _x7 _x41 _x26 _x29
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c8718 h t _x6 _x38 _x24 _x30 _x23 _x7 _x41 _x26 _x29)
  have h14 : ¬ p false 3 6 := fun t => c296 h h0 h13 h11 h7 t h9
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 4 5 := fun t => c619 h h12 _x26 t _x30 _x29 h15
  have h17 : ¬ p true 2 4 := fun t => c255 h h12 h4 t h5 _x29 h15
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  exact c66 h h1 h13 h11 h18 h19 h9
theorem c8720 (_x19 : p false 4 5) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x3 : p false 0 3) (_x30 : p true 1 4) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x42 : ¬ p true 5 6) (_x12 : p false 2 3) (_x10 : p false 1 5) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p false 2 6 := fun t => c294 h _x3 _x1 _x10 h0 t _x12
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : ¬ p false 3 6 := fun t => c296 h _x2 _x1 _x10 h0 t _x12
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h6 : ¬ p false 1 6 := fun t => c326 h _x6 _x2 _x12 h5 _x10 t
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p false 2 4 := fun t => c66 h _x3 _x1 _x10 _x19 t _x12
  have h9 : ¬ p false 3 4 := fun t => c622 h _x6 _x2 _x12 t _x19 h0
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  exact c3845 h h2 h10 _x28 _x35 _x38 h4 h11 _x30 _x29 h7 _x41 _x42
theorem c8721 (_x1 : p false 0 1) (_x6 : p false 0 6) (_x38 : ¬ p true 3 5) (_x24 : ¬ p true 0 3) (_x30 : p true 1 4) (_x23 : ¬ p true 0 2) (_x28 : p true 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h9 : ¬ p true 2 5 := fun t => c8712 h t h8 h7 _x30 h6 _x28 h5 h3 h1 _x41 _x26
  have h10 : ¬ p false 3 6 := fun t => c296 h h6 _x1 h1 h5 t h3
  have h11 : ¬ p false 2 6 := fun t => c294 h h7 _x1 h1 h5 t h3
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h14 : ¬ p false 4 5 := fun t => c8720 h t _x1 _x6 h9 _x38 h7 _x30 h6 _x28 h4 h3 h1 _x41 _x29
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h16 : ¬ p true 0 6 := fun t => c499 h t _x26 h15 _x30 _x28 h13
  have h17 : ¬ p true 0 1 := fun t => c511 h _x26 t _x29 h12 _x41 h15
  exact c1105 h h17 _x23 _x24 h16 h0 h9 _x38 h4
theorem c8722 (_x38 : ¬ p true 3 5) (_x24 : ¬ p true 0 3) (_x30 : p true 1 4) (_x23 : ¬ p true 0 2) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h10 : ¬ p true 2 5 := fun t => c8712 h t h9 h0 _x30 h1 h2 h4 h6 h8 _x41 _x26
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : ¬ p false 0 4 := fun t => c8715 h t h9 h0 _x30 h1 _x7 _x41 _x26 _x29
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c8719 h t _x38 _x24 _x30 _x23 _x7 _x41 _x26 _x29)
  have h14 : ¬ p false 1 6 := fun t => c326 h h13 h1 h6 h9 h8 t
  have h15 : ¬ p false 1 3 := fun t => c322 h h13 h1 h6 t h8 h4
  have h16 : ¬ p false 0 1 := fun t => c8721 h t h13 _x38 _x24 _x30 _x23 h2 _x41 _x26 _x29
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c8033 h h12 h16 h9 h15 _x7 h11 h6 h0 h4 h14 h13 t)
  have h18 : ¬ p false 4 5 := fun t => c622 h h13 h1 h6 h17 t h4
  have h19 : ¬ p false 2 4 := fun t => c634 h h13 h1 t h17 h9 h4
  have h20 : ¬ p false 4 6 := fun t => c646 h h13 h1 h11 h9 h17 t
  exact c1279 h h16 _x7 h15 h14 h12 h19 h18 h20
theorem c8723 (_x14 : p false 2 5) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x18 : p false 3 6) (_x38 : p true 3 5) (_x24 : ¬ p true 0 3) (_x30 : p true 1 4) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : ¬ p true 0 6 := fun t => c615 h t _x26 _x38 _x29 _x30 _x41
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h11 : ¬ p false 1 6 := fun t => c358 h h2 h3 h8 _x14 h10 t
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p true 0 4 := fun t => c607 h _x26 t _x41 h12 _x29 _x38
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c7492 h _x24 h13 _x14 _x15 _x2 _x19 h0 h5 _x18 h4 t h2 _x29 _x30 _x38)
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c8501 h h6 t h2 h14 _x2 h15 h10 _x29)
  exact c8715 h h14 h16 h3 _x30 _x2 _x7 _x41 _x26 _x29
theorem c8724 (_x19 : ¬ p false 4 5) (_x22 : p true 0 1) (_x38 : p true 3 5) (_x24 : ¬ p true 0 3) (_x30 : p true 1 4) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c523 h _x26 _x22 _x30 _x41 t _x38
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : ¬ p true 2 6 := fun t => c391 h _x26 _x22 h3 t _x41 h10
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : ¬ p false 2 5 := fun t => c8723 h t h12 _x19 h1 _x38 _x24 _x30 _x2 _x7 _x41 _x26 _x29
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h15 : ¬ p false 3 5 := fun t => c8712 h h14 t h2 _x30 _x2 h3 h5 h7 h9 _x41 _x26
  have h16 : ¬ p false 0 4 := fun t => c8282 h h2 _x2 h12 _x19 h3 h14 t _x41 _x26 _x29
  have h17 : ¬ p false 3 4 := fun t => c8418 h h15 h5 h3 h2 t h9 _x29
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  exact c139 h _x26 h18 h19 _x29 h3 h14
theorem c8725 (_x22 : p true 0 1) (_x38 : p true 3 5) (_x24 : ¬ p true 0 3) (_x30 : p true 1 4) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c615 h t _x26 _x38 _x29 _x30 _x41
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p true 3 6 := fun t => c523 h _x26 _x22 _x30 _x41 t _x38
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c8724 h t _x22 _x38 _x24 _x30 _x2 _x7 _x41 _x26 _x29)
  have h11 : ¬ p false 2 4 := fun t => c670 h h1 h2 h7 t h10 h5
  have h12 : ¬ p false 0 4 := fun t => c632 h t _x2 h7 h9 h5 h10
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  exact c135 h _x26 h14 h13 h3 _x29 _x38
theorem c8726 (_x24 : ¬ p true 0 3) (_x30 : p true 1 4) (_x23 : ¬ p true 0 2) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c8722 h t _x24 _x30 _x23 _x7 _x41 _x26 _x29)
  have h10 : ¬ p true 0 6 := fun t => c615 h t _x26 h9 _x29 _x30 _x41
  have h11 : ¬ p true 0 1 := fun t => c8725 h t h9 _x24 _x30 h0 _x7 _x41 _x26 _x29
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h13 : ¬ p false 3 6 := fun t => c296 h h0 h12 h7 h3 t h5
  have h14 : ¬ p false 2 6 := fun t => c294 h h8 h12 h7 h3 t h5
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h17 : ¬ p true 2 5 := fun t => c769 h _x30 h1 t h9 h15 _x41
  have h18 : ¬ p true 4 5 := fun t => c785 h _x29 h1 h16 _x41 t h9
  exact c1104 h h11 _x23 _x24 h10 h6 h17 h18 h2
theorem c8727 (_x39 : p true 3 6) (_x38 : p true 3 5) (_x3 : p false 0 3) (_x30 : p true 1 4) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c615 h t _x26 _x38 _x29 _x30 _x41
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h2 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : ¬ p true 2 5 := fun t => c769 h _x30 _x28 t _x38 _x39 _x41
  have h7 : ¬ p true 0 1 := fun t => c523 h _x26 t _x30 _x41 _x39 _x38
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h10 : ¬ p false 1 6 := fun t => c358 h h1 _x3 h3 h8 h5 t
  have h11 : ¬ p false 0 4 := fun t => c4881 h t _x3 h9 _x2
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  exact c607 h _x26 h13 _x41 h12 _x29 _x38
theorem c8728 (_x14 : p false 2 5) (_x22 : p true 0 1) (_x6 : p false 0 6) (_x38 : p true 3 5) (_x3 : p false 0 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : ¬ p false 1 6 := fun t => c358 h _x6 _x3 h3 _x14 h5 t
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p true 0 4 := fun t => c607 h _x26 t _x41 h7 _x29 _x38
  have h9 : ¬ p true 3 4 := fun t => c543 h _x26 _x22 h7 _x41 t _x38
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  exact c714 h _x6 h10 h11 h3 _x14 h1
theorem c8729 (_x35 : p true 2 5) (_x3 : p false 0 3) (_x24 : p true 0 3) (_x30 : p true 1 4) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : ¬ p true 3 4 := fun t => c123 h _x26 _x24 t _x30 _x28 _x35
  have h7 : ¬ p false 3 5 := fun t => c8712 h _x35 t _x3 _x30 _x2 _x28 h1 h3 h5 _x41 _x26
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  exact c8418 h h7 h1 _x28 _x3 h8 h5 _x29
theorem c8730 (_x16 : p false 3 4) (_x3 : p false 0 3) (_x24 : p true 0 3) (_x30 : p true 1 4) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c8418 h t h2 h0 _x3 _x16 h4 _x29)
  have h6 : ¬ p false 0 4 := fun t => c8715 h t h5 _x3 _x30 _x2 _x7 _x41 _x26 _x29
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : ¬ p true 2 6 := fun t => c229 h h7 _x24 _x29 h0 t _x41
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : ¬ p false 4 5 := fun t => c668 h _x3 _x2 h9 h2 t _x16
  have h11 : ¬ p false 1 6 := fun t => c340 h _x3 _x2 h9 t h4 h5
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  exact c559 h _x26 _x24 _x29 h13 _x41 h12
theorem c8731 (_x17 : p false 3 5) (_x3 : p false 0 3) (_x30 : p true 1 4) (_x23 : ¬ p true 0 2) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c8726 h t _x30 _x23 _x7 _x41 _x26 _x29)
  have h2 : ¬ p false 3 4 := fun t => c8730 h t _x3 h1 _x30 h0 _x7 _x41 _x26 _x29
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 2 5 := fun t => c8729 h t _x3 h1 _x30 h0 h4 _x41 _x26 _x29
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c8715 h t _x17 _x3 _x30 h0 _x7 _x41 _x26 _x29
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p true 2 6 := fun t => c229 h h14 h1 _x29 h4 t _x41
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h17 : ¬ p false 0 1 := fun t => c294 h _x3 t h12 h8 h16 h10
  have h18 : ¬ p false 1 3 := fun t => c344 h _x3 h0 h16 h8 h12 t
  have h19 : ¬ p false 1 6 := fun t => c340 h _x3 h0 h16 t h12 _x17
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h21 : ¬ p false 0 6 := fun t => c8033 h h13 h17 _x17 h18 _x7 h6 h10 _x3 h8 h19 t h2
  have h22 : ¬ p true 3 5 := fun t => c607 h _x26 h14 _x41 h20 _x29 t
  have h23 : ¬ p true 4 5 := fun t => c559 h _x26 h1 _x29 h20 _x41 t
  have h24 : p true 0 6 := Classical.byContradiction (fun t => c6 h h21 t)
  have h25 : ¬ p true 2 4 := fun t => c6772 h h20 h1 h22 h15 t h14 h23 _x23 h11 h3 _x30 h24 _x29
  exact c1542 h _x23 h9 h25 h15 h11 h22 h23 h7
theorem c8732 (_x3 : p false 0 3) (_x30 : p true 1 4) (_x23 : ¬ p true 0 2) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c8726 h t _x30 _x23 _x7 _x41 _x26 _x29)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : ¬ p true 2 5 := fun t => c8729 h t _x3 h0 _x30 h1 h2 _x41 _x26 _x29
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c8731 h t _x3 _x30 _x23 _x7 _x41 _x26 _x29
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h11 t _x29)
  have h14 : ¬ p true 3 6 := fun t => c8727 h t h12 _x3 _x30 h1 h2 _x41 _x26 _x29
  have h15 : ¬ p true 0 1 := fun t => c8728 h h10 t h13 h12 _x3 _x41 _x26 _x29
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  exact c296 h h1 h17 h8 h4 h16 h6
theorem c8733 (_x17 : ¬ p false 3 5) (_x24 : p true 0 3) (_x30 : p true 1 4) (_x23 : ¬ p true 0 2) (_x28 : p true 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h10 : ¬ p true 0 6 := fun t => c615 h t _x26 h7 _x29 _x30 _x41
  have h11 : ¬ p false 2 4 := fun t => c442 h h8 h0 t h9 h6 h2
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p true 0 4 := fun t => c135 h _x26 t h12 _x28 _x29 h7
  have h14 : ¬ p true 4 5 := fun t => c107 h _x26 _x24 _x29 _x28 h12 t
  have h15 : ¬ p true 2 5 := fun t => c111 h _x26 _x24 _x29 _x30 h12 t
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1099 h t _x23 h13 h10 h5 h15 h14 h1)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h19 : ¬ p false 3 4 := fun t => c714 h h8 h16 t h4 h18 h2
  have h20 : ¬ p true 3 4 := fun t => c27 h _x26 h17 _x28 h12 t h7
  exact c16 h h19 h20
theorem c8734 (_x38 : p true 3 5) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x30 : p true 1 4) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : ¬ p true 0 6 := fun t => c615 h t _x26 _x38 _x29 _x30 _x41
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h8 : ¬ p false 1 6 := fun t => c326 h h7 _x2 h3 _x17 h5 t
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p true 0 4 := fun t => c607 h _x26 t _x41 h9 _x29 _x38
  have h11 : ¬ p true 4 5 := fun t => c559 h _x26 _x24 _x29 h9 _x41 t
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h14 : ¬ p false 3 4 := fun t => c714 h h7 h12 t h3 _x14 h1
  have h15 : ¬ p false 2 4 := fun t => c706 h h7 h12 t h3 _x17 h1
  have h16 : ¬ p false 3 6 := fun t => c632 h h12 _x2 h3 t h1 h13
  have h17 : ¬ p false 2 6 := fun t => c724 h h7 h12 h13 _x17 h3 t
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h22 : ¬ p true 2 5 := fun t => c767 h h9 _x28 t _x38 h18 _x41
  exact c3835 h h19 h11 _x28 h4 h21 h20 h18 _x30 _x29 h9 _x41 h0 h22
theorem c8735 (_x4 : p false 0 4) (_x35 : ¬ p true 2 5) (_x19 : p false 4 5) (_x32 : p true 1 6) (_x6 : p false 0 6) (_x38 : ¬ p true 3 5) (_x17 : p false 3 5) (_x30 : p true 1 4) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x42 : ¬ p true 5 6) (_x12 : p false 2 3) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p false 3 4 := fun t => c622 h _x6 _x2 _x12 t _x19 h0
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : ¬ p false 2 4 := fun t => c706 h _x6 _x4 t _x12 _x17 h0
  have h4 : ¬ p false 3 6 := fun t => c632 h _x4 _x2 _x12 t h0 _x19
  have h5 : ¬ p false 2 6 := fun t => c724 h _x6 _x4 _x19 _x17 _x12 t
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  exact c3845 h h8 h6 _x28 _x35 _x38 h7 h2 _x30 _x29 _x32 _x41 _x42
theorem c8736 (_x6 : p false 0 6) (_x38 : ¬ p true 3 5) (_x30 : p true 1 4) (_x23 : ¬ p true 0 2) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c8726 h t _x30 _x23 _x7 _x41 _x26 _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c8733 h t h1 _x30 _x23 h0 _x41 _x26 _x29)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : ¬ p false 1 3 := fun t => c322 h _x6 h3 h7 t h9 h5
  have h11 : ¬ p false 1 6 := fun t => c326 h _x6 h3 h7 h2 h9 t
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c559 h _x26 h1 _x29 h12 _x41 t
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p false 3 4 := fun t => c622 h _x6 h3 h7 t h14 h5
  have h16 : ¬ p false 4 6 := fun t => c626 h _x6 h3 h7 h2 h14 t
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h18 : ¬ p true 2 5 := fun t => c123 h _x26 h1 h17 _x30 h0 t
  have h19 : ¬ p false 0 4 := fun t => c8735 h t h18 h14 h12 _x6 _x38 h2 _x30 h3 h0 h4 h7 _x41 _x29
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h21 : ¬ p true 2 6 := fun t => c229 h h20 h1 _x29 h0 t _x41
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h21)
  have h23 : p true 2 4 := Classical.byContradiction (fun t => c1542 h _x23 h6 t h21 h8 _x38 h13 h4)
  have h24 : ¬ p false 0 1 := fun t => c290 h _x6 t h9 h2 h7 h22
  have h25 : ¬ p true 3 6 := fun t => c247 h h20 h1 t h12 h0 h23
  have h26 : p false 2 4 := Classical.byContradiction (fun t => c1280 h h24 _x7 h10 h11 h19 t h15 h16)
  have h27 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h25)
  exact c638 h _x6 h3 h26 h14 h2 h27
theorem c8737 (_x36 : ¬ p true 2 6) (_x34 : ¬ p true 2 4) (_x6 : ¬ p false 0 6) (_x38 : ¬ p true 3 5) (_x17 : p false 3 5) (_x3 : ¬ p false 0 3) (_x24 : p true 0 3) (_x30 : p true 1 4) (_x23 : ¬ p true 0 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c1542 h _x23 h5 _x34 _x36 h7 _x38 t h3)
  have h11 : ¬ p true 1 6 := fun t => c559 h _x26 _x24 _x29 t _x41 h10
  have h12 : ¬ p true 3 6 := fun t => c619 h h1 _x26 h10 _x30 _x29 t
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h15 : ¬ p false 4 5 := fun t => c858 h h13 h8 t h0 h6 h14
  have h16 : ¬ p false 4 6 := fun t => c854 h h13 h8 _x17 h6 h0 t
  have h17 : ¬ p false 1 4 := fun t => c826 h h13 t h0 h6 _x17 h4
  have h18 : ¬ p false 0 5 := fun t => c328 h t h2 h6 h14 h13 h8
  have h19 : ¬ p false 0 1 := fun t => c308 h h2 t h13 h4 _x17 h6
  have h20 : ¬ p false 3 4 := fun t => c856 h h13 h8 _x17 t h0 h9
  exact c1018 h h19 _x3 h18 _x6 h17 h20 h15 h16
theorem c8738 (_x14 : p false 2 5) (_x30 : p true 1 4) (_x23 : ¬ p true 0 2) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c8726 h t _x30 _x23 _x7 _x41 _x26 _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c8733 h t h1 _x30 _x23 h0 _x41 _x26 _x29)
  have h3 : ¬ p false 0 3 := fun t => c8732 h t _x30 _x23 _x7 _x41 _x26 _x29
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h11 : ¬ p true 3 5 := fun t => c8734 h t _x14 h2 h1 _x30 h4 h0 _x41 _x26 _x29
  have h12 : ¬ p false 0 6 := fun t => c8736 h t h11 _x30 _x23 _x7 _x41 _x26 _x29
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h14 : ¬ p true 2 4 := fun t => c227 h h13 h1 _x29 h0 t _x41
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c8737 h t h14 h12 h11 h2 h3 h1 _x30 _x23 _x41 _x26 _x29)
  have h16 : ¬ p true 0 4 := fun t => c229 h t h1 _x29 h0 h15 _x41
  have h17 : ¬ p true 3 4 := fun t => c243 h h13 h1 t _x30 h0 h15
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h20 : ¬ p false 3 6 := fun t => c654 h h18 h4 _x14 h6 t h19
  have h21 : ¬ p false 2 6 := fun t => c666 h h18 h4 t h6 h2 h19
  have h22 : ¬ p false 0 1 := fun t => c58 h h18 t h10 _x14 h8 h19
  have h23 : ¬ p false 1 3 := fun t => c98 h h18 h4 _x14 h10 t h19
  have h24 : ¬ p false 4 6 := fun t => c628 h h18 h4 h8 h2 h6 t
  have h25 : ¬ p false 1 4 := fun t => c88 h h18 h4 h8 h2 h10 t
  exact c1386 h h22 _x7 h23 h25 h12 h21 h20 h24
theorem c8739 (_x30 : p true 1 4) (_x23 : ¬ p true 0 2) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c8726 h t _x30 _x23 _x7 _x41 _x26 _x29)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c8733 h t h4 _x30 _x23 h1 _x41 _x26 _x29)
  have h6 : ¬ p false 2 5 := fun t => c8738 h t _x30 _x23 _x7 _x41 _x26 _x29
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : ¬ p true 2 4 := fun t => c111 h _x26 h4 _x29 _x30 t h7
  have h9 : ¬ p true 3 4 := fun t => c123 h _x26 h4 t _x30 h1 h7
  have h10 : ¬ p true 0 6 := fun t => c495 h t _x26 h7 h1 _x30 _x41
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  exact c634 h h13 h0 h11 h12 h5 h3
theorem c8740 (_x6 : p false 0 6) (_x15 : p false 2 6) (_x17 : p false 3 5) (_x9 : p false 1 4) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : ¬ p false 4 6 := fun t => c846 h _x10 _x9 t _x15 _x12 _x17
  have h1 : ¬ p false 3 4 := fun t => c836 h _x10 _x9 t _x12 _x15 _x21
  have h2 : ¬ p false 0 4 := fun t => c88 h t _x2 _x12 _x17 _x10 _x9
  have h3 : ¬ p false 1 3 := fun t => c322 h _x6 _x2 _x12 t _x10 _x21
  have h4 : ¬ p false 1 6 := fun t => c326 h _x6 _x2 _x12 _x17 _x10 t
  have h5 : ¬ p false 2 4 := fun t => c442 h _x6 _x2 t _x9 _x10 _x21
  have h6 : ¬ p false 0 1 := fun t => c290 h _x6 t _x10 _x17 _x12 _x15
  exact c1280 h h6 _x7 h3 h4 h2 h5 h1 h0
theorem c8741 (_x17 : p false 3 5) (_x24 : p true 0 3) (_x23 : ¬ p true 0 2) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c8739 h t _x23 _x7 _x41 _x26 _x29
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c88 h t h2 h7 _x17 h9 h1
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : ¬ p true 2 6 := fun t => c229 h h11 _x24 _x29 h3 t _x41
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : ¬ p false 0 6 := fun t => c8740 h t h13 _x17 h1 h2 _x7 h5 h7 h9
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h16 : ¬ p true 2 4 := fun t => c227 h h15 _x24 _x29 h3 t _x41
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h18 : ¬ p false 1 6 := fun t => c826 h t h1 h17 h7 _x17 h5
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h20 : ¬ p true 3 5 := fun t => c607 h _x26 h11 _x41 h19 _x29 t
  have h21 : ¬ p true 4 5 := fun t => c559 h _x26 _x24 _x29 h19 _x41 t
  exact c1542 h _x23 h6 h16 h12 h8 h20 h21 h4
theorem c8742 (_x24 : p true 0 3) (_x23 : ¬ p true 0 2) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c8739 h t _x23 _x7 _x41 _x26 _x29
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : ¬ p false 3 5 := fun t => c8741 h t _x24 _x23 _x7 _x41 _x26 _x29
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h10 t _x29)
  have h13 : ¬ p false 2 4 := fun t => c442 h h12 h2 t h1 h9 h5
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p true 0 4 := fun t => c135 h _x26 t h14 h3 _x29 h11
  have h16 : ¬ p true 4 5 := fun t => c107 h _x26 _x24 _x29 h3 h14 t
  have h17 : ¬ p true 0 6 := fun t => c227 h t _x24 _x29 h3 h14 _x41
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h20 : ¬ p false 3 6 := fun t => c632 h h18 h2 h7 t h5 h19
  have h21 : ¬ p false 2 6 := fun t => c464 h h18 h2 t h5 h9 h1
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c15 h h21 t)
  have h24 : ¬ p true 2 5 := fun t => c703 h _x26 _x24 h22 _x41 h14 t
  exact c7675 h h22 _x23 h24 h17 h4 h23 _x26 h16 h15 _x24 h3 h11
theorem c8743 (_x17 : ¬ p false 3 5) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : ¬ p false 3 4 := fun t => c8418 h _x17 h1 _x28 _x3 t h3 _x29
  have h7 : ¬ p false 2 4 := fun t => c442 h h5 _x2 t _x9 h3 h1
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h10 : ¬ p true 0 1 := fun t => c27 h _x26 t _x28 h9 h8 h4
  have h11 : ¬ p true 0 4 := fun t => c135 h _x26 t h9 _x28 _x29 h4
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  exact c4881 h h13 _x3 h12 _x2
theorem c8744 (_x6 : p false 0 6) (_x23 : ¬ p true 0 2) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : ¬ p true 1 4 := fun t => c8739 h t _x23 _x7 _x41 _x26 _x29
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 0 3 := fun t => c8742 h t _x23 _x7 _x41 _x26 _x29
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c8743 h t h9 h5 h6 h7 _x41 _x26 _x29)
  have h11 : ¬ p false 0 4 := fun t => c88 h t h6 h3 h10 h1 h5
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p false 2 4 := fun t => c92 h h9 h6 t h5 h1 h10
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p true 3 5 := fun t => c135 h _x26 h12 h14 h7 _x29 t
  have h16 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p false 1 3 := fun t => c322 h _x6 h6 h3 t h1 h17
  have h19 : ¬ p false 1 6 := fun t => c326 h _x6 h6 h3 h10 h1 t
  have h20 : ¬ p false 4 6 := fun t => c570 h _x6 h9 h10 h1 h5 t
  have h21 : ¬ p false 2 6 := fun t => c8740 h _x6 t h10 h5 h6 _x7 h17 h3 h1
  have h22 : ¬ p false 3 4 := fun t => c562 h _x6 h9 t h5 h1 h17
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h24 : p true 2 6 := Classical.byContradiction (fun t => c15 h h21 t)
  have h25 : p true 3 4 := Classical.byContradiction (fun t => c16 h h22 t)
  have h26 : p false 0 1 := Classical.byContradiction (fun t => c1280 h t _x7 h18 h19 h11 h13 h22 h20)
  have h27 : ¬ p true 2 5 := fun t => c487 h _x26 h12 _x41 h23 h7 t
  have h28 : ¬ p true 0 6 := fun t => c259 h t h12 h25 _x29 h7 h24
  have h29 : ¬ p false 3 6 := fun t => c296 h h6 h26 h1 h17 t h3
  have h30 : p true 0 1 := Classical.byContradiction (fun t => c1105 h t _x23 h8 h28 h0 h27 h15 h16)
  have h31 : p true 3 6 := Classical.byContradiction (fun t => c18 h h29 t)
  exact c163 h h12 h30 _x29 h31 h24 h14
theorem c8745 (_x16 : ¬ p false 3 4) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x10 : p false 1 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c88 h t _x2 _x12 _x17 _x10 _x9
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : ¬ p false 2 4 := fun t => c92 h _x3 _x2 t _x9 _x10 _x17
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 3 6 := fun t => c255 h _x27 h1 h3 h4 _x29 t
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 0 1 := fun t => c296 h _x2 t _x10 _x21 h6 _x12
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h9 : ¬ p true 2 6 := fun t => c259 h _x27 h1 h8 _x29 h4 t
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : ¬ p false 4 6 := fun t => c846 h _x10 _x9 t h10 _x12 _x17
  have h12 : ¬ p false 1 3 := fun t => c344 h _x3 _x2 h10 _x21 _x10 t
  have h13 : ¬ p false 1 6 := fun t => c340 h _x3 _x2 h10 t _x10 _x17
  exact c1280 h h7 _x7 h12 h13 h0 h2 _x16 h11
theorem c8746 (_x23 : ¬ p true 0 2) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h8 : ¬ p true 1 4 := fun t => c8739 h t _x23 _x7 _x41 _x26 _x29
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : ¬ p true 0 3 := fun t => c8742 h t _x23 _x7 _x41 _x26 _x29
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c8743 h t h11 h9 h7 h0 _x41 _x26 _x29)
  have h13 : ¬ p false 0 4 := fun t => c88 h t h7 h4 h12 h6 h9
  have h14 : ¬ p false 2 4 := fun t => c92 h h11 h7 t h9 h6 h12
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h17 : ¬ p false 0 6 := fun t => c8744 h t _x23 _x7 _x41 _x26 _x29
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h17 t)
  have h19 : ¬ p true 3 6 := fun t => c255 h h18 h15 h16 h0 _x29 t
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h21 : ¬ p false 0 1 := fun t => c296 h h7 t h6 h2 h20 h4
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c8745 h t h18 h12 h11 h9 h7 _x7 h2 h4 h6 _x29)
  have h23 : ¬ p false 2 5 := fun t => c100 h h11 h7 t h6 h9 h22
  have h24 : ¬ p false 2 6 := fun t => c836 h h6 h9 h22 h4 t h2
  have h25 : ¬ p false 0 5 := fun t => c86 h t h7 h4 h22 h9 h6
  exact c918 h h21 h13 h25 h17 _x7 h14 h23 h24
theorem c8747 (_x9 : p false 1 4) (_x13 : ¬ p false 2 4) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x23 : p true 0 2) (_x7 : ¬ p false 1 2) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x10 : p false 1 5) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : ¬ p true 0 3 := fun t => c227 h h1 t _x29 h0 h2 _x41
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : ¬ p true 3 4 := fun t => c191 h h1 _x23 h0 _x29 t _x41
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p true 3 5 := fun t => c5792 h _x12 _x29 t _x23
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : ¬ p false 0 4 := fun t => c88 h t _x2 _x12 h8 _x10 _x9
  have h10 : ¬ p false 2 5 := fun t => c100 h h4 _x2 t _x10 _x9 h6
  have h11 : ¬ p false 2 6 := fun t => c836 h _x10 _x9 h6 _x12 t _x21
  have h12 : ¬ p false 0 5 := fun t => c86 h t _x2 _x12 h6 _x9 _x10
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c918 h t h9 h12 _x6 _x7 _x13 h10 h11)
  have h15 : ¬ p true 3 6 := fun t => c193 h h13 _x23 h0 _x29 t _x41
  have h16 : ¬ p false 3 6 := fun t => c296 h _x2 h14 _x10 _x21 t _x12
  exact c18 h h16 h15
theorem c8748 (_x13 : ¬ p false 2 4) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c8746 h t _x7 _x41 _x26 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : ¬ p true 3 4 := fun t => c191 h h2 h0 h1 _x29 t _x41
  have h4 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : ¬ p true 3 5 := fun t => c5792 h h5 _x29 t h0
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h13 : ¬ p true 0 3 := fun t => c227 h h2 t _x29 h1 h12 _x41
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p false 1 4 := fun t => c8747 h t _x13 _x6 _x2 h0 _x7 h9 h5 h11 _x41 _x29
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : ¬ p true 2 5 := fun t => c8712 h t h7 h14 h16 _x2 h1 h9 h5 h11 _x41 _x26
  have h18 : ¬ p true 3 6 := fun t => c211 h h2 h0 h12 h16 _x29 t
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c1692 h h13 h4 h3 h18 h10 h17 t h8)
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h22 : ¬ p false 1 6 := fun t => c332 h h14 _x2 h19 h11 t h21
  have h23 : ¬ p true 1 6 := fun t => c439 h _x26 h0 h1 t _x41 h20
  exact c11 h h22 h23
theorem c8749 (_x3 : p false 0 3) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p true 2 5 := fun t => c495 h h1 _x26 t h0 _x30 _x41
  have h3 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c8746 h t _x7 _x41 _x26 _x29)
  have h6 : ¬ p true 3 5 := fun t => c5792 h h4 _x29 t h5
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : ¬ p true 3 4 := fun t => c191 h h1 h5 h0 _x29 t _x41
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c8748 h t _x6 _x2 _x7 _x41 _x26 _x29)
  have h13 : ¬ p false 0 1 := fun t => c64 h _x2 t h9 h7 h11 h12
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h16 : ¬ p true 0 3 := fun t => c8730 h h11 _x3 t _x30 _x2 _x7 _x41 _x26 _x29
  have h17 : ¬ p false 0 4 := fun t => c8715 h t h7 _x3 _x30 _x2 _x7 _x41 _x26 _x29
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h19 : ¬ p true 3 6 := fun t => c193 h h18 h5 h0 _x29 t _x41
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c1692 h h16 h3 h10 h19 h8 h2 t h15)
  have h22 : ¬ p false 1 6 := fun t => c8689 h t h14 _x30 h7 h11 h20 h12 h9 _x41 _x26
  have h23 : ¬ p true 1 6 := fun t => c439 h _x26 h5 h0 t _x41 h21
  exact c11 h h22 h23
theorem c8750 (_x9 : ¬ p false 1 4) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c8746 h t _x7 _x41 _x26 _x29)
  have h3 : ¬ p true 3 5 := fun t => c5792 h h1 _x29 t h2
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : ¬ p true 3 4 := fun t => c191 h h8 h2 h7 _x29 t _x41
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c8748 h t _x6 _x2 _x7 _x41 _x26 _x29)
  have h12 : ¬ p false 0 1 := fun t => c64 h _x2 t h6 h4 h10 h11
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h12 t)
  have h14 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h17 : ¬ p true 2 5 := fun t => c495 h h8 _x26 t h7 h16 _x41
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h19 : ¬ p false 0 3 := fun t => c8749 h t h16 _x6 _x2 _x7 _x41 _x26 _x29
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h21 : ¬ p true 3 6 := fun t => c197 h h20 h2 h7 h16 _x41 t
  have h22 : ¬ p true 2 6 := fun t => c225 h h20 h2 t _x41 h16 _x29
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h21)
  have h24 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h22)
  have h25 : ¬ p false 0 4 := fun t => c654 h t _x2 h18 h15 h23 h10
  have h26 : ¬ p false 0 5 := fun t => c636 h t _x2 h11 h10 h23 h15
  have h27 : ¬ p false 1 6 := fun t => c8689 h t h13 h16 h4 h10 h23 h11 h6 _x41 _x26
  have h28 : ¬ p false 1 3 := fun t => c804 h h6 t h10 h11 h24 h15
  exact c865 h h19 h25 h26 _x6 _x7 h28 _x9 h27
theorem c8751 (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c8746 h t _x7 _x41 _x26 _x29)
  have h3 : ¬ p true 3 5 := fun t => c5792 h h1 _x29 t h2
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h11 : ¬ p true 3 4 := fun t => c191 h h10 h2 h5 _x29 t _x41
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c8748 h t _x6 _x2 _x7 _x41 _x26 _x29)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c8750 h t _x6 _x2 _x7 _x41 _x26 _x29)
  have h15 : ¬ p false 0 4 := fun t => c88 h t _x2 h1 h4 h9 h14
  have h16 : ¬ p false 2 6 := fun t => c836 h h9 h14 h12 h1 t h7
  have h17 : ¬ p false 0 3 := fun t => c92 h t _x2 h13 h14 h9 h4
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  exact c229 h h18 h20 _x29 h5 h19 _x41
theorem c8752 (_x9 : p false 1 4) (_x13 : ¬ p false 2 4) (_x20 : ¬ p false 4 6) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x11 : ¬ p false 1 6) (_x8 : ¬ p false 1 3) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : ¬ p false 0 4 := fun t => c88 h t _x2 _x12 _x17 _x10 _x9
  have h1 : ¬ p false 0 1 := fun t => c56 h _x2 t _x9 _x19 _x17 _x12
  exact c1280 h h1 _x7 _x8 _x11 h0 _x13 _x16 _x20
theorem c8753 (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c8746 h t _x7 _x41 _x26 _x29)
  have h3 : ¬ p true 3 5 := fun t => c5792 h h1 _x29 t h2
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c8751 h t _x2 _x7 _x41 _x26 _x29)
  have h11 : ¬ p false 1 3 := fun t => c322 h h10 _x2 h1 t h9 h7
  have h12 : ¬ p false 1 6 := fun t => c326 h h10 _x2 h1 h4 h9 t
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c439 h _x26 h2 h5 h13 _x41 t
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p false 3 4 := fun t => c622 h h10 _x2 h1 t h15 h7
  have h17 : ¬ p false 4 6 := fun t => c626 h h10 _x2 h1 h4 h15 t
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h19 : ¬ p true 0 3 := fun t => c201 h t h2 h5 h13 _x41 h18
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h21 : ¬ p false 2 4 := fun t => c670 h h10 h20 h1 t h15 h7
  have h22 : ¬ p false 1 4 := fun t => c8752 h t h21 h17 h16 h15 h12 h11 _x2 h4 _x7 h1 h9
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h h22 t)
  have h24 : ¬ p true 2 5 := fun t => c8712 h t h4 h20 h23 _x2 h5 h7 h1 h9 _x41 _x26
  have h25 : ¬ p false 0 4 := fun t => c8715 h t h4 h20 h23 _x2 _x7 _x41 _x26 _x29
  have h26 : ¬ p false 0 1 := fun t => c8720 h h15 t h10 h24 h3 h20 h23 _x2 h5 h6 h1 h9 _x41 _x29
  exact c1280 h h26 _x7 h11 h12 h25 h21 h16 h17
theorem c8754 (_x16 : ¬ p false 3 4) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c8746 h t _x7 _x41 _x26 _x29)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : ¬ p true 3 6 := fun t => c193 h h2 h1 h0 _x29 t _x41
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p true 3 5 := fun t => c5792 h h6 _x29 t h1
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h14 : ¬ p true 4 5 := fun t => c71 h _x26 h1 h0 _x29 h13 t
  have h15 : ¬ p true 2 5 := fun t => c139 h _x26 h2 h13 _x29 h0 t
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h18 : ¬ p false 4 6 := fun t => c674 h _x6 _x3 h6 h17 h16 t
  have h19 : ¬ p false 1 6 := fun t => c358 h _x6 _x3 h6 h17 h12 t
  have h20 : ¬ p false 0 1 := fun t => c286 h _x6 t h12 h17 h6 h4
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h22 : p false 1 3 := Classical.byContradiction (fun t => c1280 h h20 _x7 t h19 _x4 _x13 _x16 h18)
  have h23 : ¬ p true 2 6 := fun t => c219 h h2 h1 t h21 _x29 h13
  exact c5050 h h8 h19 _x6 _x3 h6 h17 h22 h10 h23
theorem c8755 (_x32 : p true 1 6) (_x16 : p false 3 4) (_x25 : p true 0 4) (_x3 : p false 0 3) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c8746 h t _x7 _x41 _x26 _x29)
  have h2 : ¬ p true 3 6 := fun t => c193 h _x25 h1 h0 _x29 t _x41
  have h3 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h4 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h5 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h6 : ¬ p true 4 5 := fun t => c439 h _x26 h1 h0 _x32 _x41 t
  have h7 : ¬ p true 0 3 := fun t => c217 h t h1 _x34 _x41 _x32 _x29
  have h8 : ¬ p true 2 5 := fun t => c487 h _x26 _x25 _x41 _x32 h0 t
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c1692 h h7 h4 t h2 h5 h8 h6 h3)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h12 : ¬ p true 2 6 := fun t => c219 h _x25 h1 t _x32 _x29 h10
  have h13 : ¬ p false 2 6 := fun t => c686 h _x6 _x3 _x16 h9 h11 t
  exact c15 h h13 h12
theorem c8756 (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : ¬ p false 0 2 := fun t => c8753 h t _x7 _x41 _x26 _x29
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c8746 h t _x7 _x41 _x26 _x29)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c8754 h t _x4 _x3 _x13 _x6 _x7 _x41 _x26 _x29)
  have h13 : ¬ p true 1 6 := fun t => c8755 h t h12 h11 _x3 h1 _x6 _x7 _x41 _x26 _x29
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p false 4 5 := fun t => c566 h _x6 _x3 h12 t h10 h14
  have h16 : ¬ p false 2 5 := fun t => c358 h _x6 _x3 h8 t h10 h14
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h19 : ¬ p true 0 3 := fun t => c107 h _x26 t _x29 h4 h1 h17
  have h20 : ¬ p true 3 4 := fun t => c71 h _x26 h3 h4 _x29 t h17
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c6870 h h7 _x26 h1 h3 h18 h10 _x6 h20 h19 _x3 t _x41 h17 h6)
  have h22 : ¬ p true 0 1 := fun t => c403 h _x26 t h0 _x41 h21 h18
  have h23 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h22)
  have h24 : ¬ p false 2 6 := fun t => c294 h _x3 h23 h10 h6 t h8
  have h25 : ¬ p false 4 6 := fun t => c536 h _x3 h23 h10 h6 t h12
  exact c1474 h h2 _x7 h16 h24 _x4 _x9 h15 h25
theorem c8757 (_x16 : p false 3 4) (_x4 : p false 0 4) (_x30 : p true 1 4) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c8746 h t _x7 _x41 _x26 _x29)
  have h3 : ¬ p true 3 5 := fun t => c5792 h h1 _x29 t h2
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : ¬ p false 2 5 := fun t => c714 h _x6 _x4 _x16 h1 t h7
  have h11 : ¬ p false 1 6 := fun t => c598 h _x6 _x4 _x16 h4 h9 t
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h14 : ¬ p true 0 6 := fun t => c495 h t _x26 h12 h5 _x30 _x41
  have h15 : ¬ p true 0 1 := fun t => c423 h _x26 t h13 _x41 _x34 h12
  have h16 : ¬ p true 4 5 := fun t => c439 h _x26 h2 h5 h13 _x41 t
  have h17 : ¬ p true 0 4 := fun t => c487 h _x26 t _x41 h13 h5 h12
  exact c3110 h h14 h15 h17 h13 h6 h3 h8 _x34 h16 _x41 _x29
theorem c8758 (_x4 : p false 0 4) (_x30 : p true 1 4) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c8746 h t _x7 _x41 _x26 _x29)
  have h3 : ¬ p true 3 5 := fun t => c5792 h h1 _x29 t h2
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h7 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h8 : ¬ p false 3 4 := fun t => c8757 h t _x4 _x30 _x34 _x6 _x7 _x41 _x26 _x29
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : ¬ p true 0 6 := fun t => c191 h t h2 h5 _x29 h9 _x41
  have h11 : ¬ p true 4 5 := fun t => c71 h _x26 h2 h5 _x29 h9 t
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : ¬ p false 2 6 := fun t => c724 h _x6 _x4 h12 h4 h1 t
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : ¬ p true 0 3 := fun t => c225 h t h2 h14 _x41 _x30 _x29
  have h16 : ¬ p true 0 1 := fun t => c161 h h2 t _x29 h9 _x41 h14
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c1093 h h16 h15 t h10 h7 h3 h11 h6)
  have h18 : ¬ p true 3 6 := fun t => c193 h h17 h2 h5 _x29 t _x41
  have h19 : ¬ p true 2 5 := fun t => c139 h _x26 h17 h9 _x29 h5 t
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  exact c722 h _x6 _x4 h12 h21 h1 h20
theorem c8759 (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c8746 h t _x7 _x41 _x26 _x29)
  have h4 : ¬ p true 3 5 := fun t => c5792 h h2 _x29 t h3
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : ¬ p false 0 4 := fun t => c8758 h t h7 h0 _x6 _x7 _x41 _x26 _x29
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p false 0 3 := fun t => c8756 h h8 t _x9 _x13 _x6 _x7 _x41 _x26 _x29
  have h11 : ¬ p true 3 6 := fun t => c193 h h9 h3 h5 _x29 t _x41
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h13 : ¬ p true 2 6 := fun t => c225 h h12 h3 t _x41 h7 _x29
  have h14 : ¬ p true 0 6 := fun t => c227 h t h12 _x29 h5 h0 _x41
  have h15 : ¬ p true 4 5 := fun t => c107 h _x26 h12 _x29 h5 h0 t
  have h16 : ¬ p true 1 6 := fun t => c217 h h12 h3 h0 _x41 t _x29
  have h17 : ¬ p true 2 5 := fun t => c111 h _x26 h12 _x29 h7 h0 t
  exact c1891 h h6 h17 h4 h15 h14 h16 h13 h11
theorem c8760 (_x3 : ¬ p false 0 3) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c8759 h t _x13 _x6 _x7 _x41 _x26 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : ¬ p false 0 2 := fun t => c8753 h t _x7 _x41 _x26 _x29
  have h3 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c8746 h t _x7 _x41 _x26 _x29)
  have h6 : ¬ p true 3 5 := fun t => c5792 h h4 _x29 t h5
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h14 : ¬ p true 4 5 := fun t => c107 h _x26 h13 _x29 h8 h1 t
  have h15 : ¬ p true 1 6 := fun t => c217 h h13 h5 h1 _x41 t _x29
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : ¬ p false 2 6 := fun t => c844 h h17 h0 h16 h7 h4 t
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h20 : ¬ p true 0 4 := fun t => c229 h t h13 _x29 h8 h19 _x41
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h20)
  have h22 : ¬ p false 3 6 := fun t => c590 h _x6 h21 h0 h12 h7 t
  have h23 : ¬ p false 1 3 := fun t => c586 h _x6 h21 h0 t h7 h10
  have h24 : ¬ p false 3 4 := fun t => c598 h _x6 h21 t h7 h12 h17
  exact c1430 h h2 _x7 _x13 h18 _x3 h23 h24 h22
theorem c8761 (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c8746 h t _x7 _x41 _x26 _x29)
  have h3 : ¬ p true 3 5 := fun t => c5792 h h1 _x29 t h2
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c8759 h t _x13 _x6 _x7 _x41 _x26 _x29)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c8760 h t _x13 _x6 _x7 _x41 _x26 _x29)
  have h13 : ¬ p false 3 4 := fun t => c562 h _x6 h12 t h11 h9 h7
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c8754 h h13 t h12 _x13 _x6 _x7 _x41 _x26 _x29)
  have h16 : ¬ p true 0 6 := fun t => c191 h t h2 h5 _x29 h14 _x41
  have h17 : ¬ p true 4 5 := fun t => c71 h _x26 h2 h5 _x29 h14 t
  have h18 : ¬ p false 3 6 := fun t => c590 h _x6 h15 h11 h9 h4 t
  have h19 : ¬ p false 1 6 := fun t => c576 h h15 h12 h4 h7 t h11
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h22 : ¬ p true 0 4 := fun t => c193 h t h2 h5 _x29 h20 _x41
  have h23 : ¬ p true 0 1 := fun t => c185 h h2 t h21 h20 h14 h10
  exact c3110 h h16 h23 h22 h21 h6 h3 h8 h10 h17 _x41 _x29
theorem c8762 (_x3 : p false 0 3) (_x6 : p false 0 6) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c8761 h t _x6 _x7 _x41 _x26 _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c8746 h t _x7 _x41 _x26 _x29)
  have h9 : ¬ p true 3 5 := fun t => c5792 h h3 _x29 t h8
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c706 h _x6 t h6 h3 h10 h1
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p true 3 6 := fun t => c193 h h12 h8 h7 _x29 t _x41
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p false 1 4 := fun t => c828 h h5 t h6 h3 h14 h1
  have h16 : ¬ p false 0 2 := fun t => c8753 h t _x7 _x41 _x26 _x29
  have h17 : ¬ p false 4 5 := fun t => c670 h _x6 _x3 h3 h6 t h1
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h19 : ¬ p true 1 6 := fun t => c439 h _x26 h8 h7 t _x41 h18
  have h20 : ¬ p true 3 4 := fun t => c71 h _x26 h8 h7 _x29 t h18
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h20)
  have h23 : ¬ p false 4 6 := fun t => c854 h h21 h5 h10 h3 h6 t
  have h24 : ¬ p false 2 5 := fun t => c358 h _x6 _x3 h3 t h5 h21
  have h25 : ¬ p false 2 6 := fun t => c856 h h21 h5 h10 h22 h6 t
  exact c1474 h h16 _x7 h24 h25 h11 h15 h17 h23
theorem c8763 (_x40 : p true 4 5) (_x6 : p false 0 6) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c8746 h t _x7 _x41 _x26 _x29)
  have h6 : ¬ p true 3 5 := fun t => c5792 h h4 _x29 t h5
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c8761 h t _x6 _x7 _x41 _x26 _x29)
  have h9 : ¬ p false 0 4 := fun t => c706 h _x6 t h8 h4 h7 h2
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p false 0 3 := fun t => c8762 h t _x6 _x7 _x41 _x26 _x29
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p true 2 6 := fun t => c229 h h10 h12 _x29 h0 t _x41
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h15 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h17 : ¬ p true 1 6 := fun t => c439 h _x26 h5 h0 t _x41 _x40
  have h18 : ¬ p true 3 4 := fun t => c71 h _x26 h5 h0 _x29 t _x40
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  exact c856 h h19 h16 h7 h20 h8 h14
theorem c8764 (_x6 : p false 0 6) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 2 := fun t => c8753 h t _x7 _x41 _x26 _x29
  have h1 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c8746 h t _x7 _x41 _x26 _x29)
  have h4 : ¬ p true 3 5 := fun t => c5792 h h2 _x29 t h3
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c8761 h t _x6 _x7 _x41 _x26 _x29)
  have h12 : ¬ p false 0 4 := fun t => c706 h _x6 t h11 h2 h5 h8
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : ¬ p true 3 6 := fun t => c193 h h13 h3 h6 _x29 t _x41
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : ¬ p false 1 4 := fun t => c828 h h10 t h11 h2 h15 h8
  have h17 : ¬ p false 0 3 := fun t => c8762 h t _x6 _x7 _x41 _x26 _x29
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h19 : ¬ p true 2 6 := fun t => c229 h h13 h18 _x29 h6 t _x41
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h21 : ¬ p true 4 5 := fun t => c8763 h t _x6 _x7 _x41 _x26 _x29
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h21)
  have h23 : ¬ p false 1 6 := fun t => c858 h t h10 h22 h11 h2 h15
  have h24 : ¬ p false 0 5 := fun t => c738 h _x6 t h22 h11 h2 h15
  have h25 : ¬ p false 1 3 := fun t => c818 h h10 t h15 h20 h11 h22
  exact c885 h h0 h17 h12 h24 _x7 h25 h16 h23
theorem c8765 (_x3 : ¬ p false 0 3) (_x15 : p false 2 6) (_x11 : ¬ p false 1 6) (_x19 : p false 4 5) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x6 : ¬ p false 0 6) (_x2 : ¬ p false 0 2) (_x23 : p true 0 2) (_x7 : ¬ p false 1 2) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : ¬ p false 1 4 := fun t => c836 h _x10 t _x16 _x12 _x15 _x21
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : ¬ p false 1 3 := fun t => c804 h _x10 t _x16 _x13 _x15 _x21
  have h3 : ¬ p false 0 5 := fun t => c5139 h _x15 _x13 _x16 _x19 _x3 t _x10 h1 _x21 _x7 _x12 _x23
  exact c875 h _x2 _x3 h3 _x6 _x7 h2 h0 _x11
theorem c8766 (_x15 : p false 2 6) (_x11 : ¬ p false 1 6) (_x19 : p false 4 5) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x6 : ¬ p false 0 6) (_x2 : ¬ p false 0 2) (_x23 : p true 0 2) (_x7 : ¬ p false 1 2) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : ¬ p false 1 4 := fun t => c836 h _x10 t _x16 _x12 _x15 _x21
  have h1 : ¬ p false 1 3 := fun t => c804 h _x10 t _x16 _x13 _x15 _x21
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c8765 h t _x15 _x11 _x19 _x13 _x16 _x6 _x2 _x23 _x7 _x21 _x12 _x10)
  have h3 : ¬ p false 0 4 := fun t => c680 h t h2 _x12 _x15 _x21 _x19
  have h4 : ¬ p false 0 5 := fun t => c684 h t h2 _x16 _x13 _x15 _x21
  exact c870 h _x2 h3 h4 _x6 _x7 h1 h0 _x11
theorem c8767 (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x15 : ¬ p false 2 6) (_x40 : ¬ p true 4 5) (_x13 : p false 2 4) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : ¬ p false 0 1 := fun t => c66 h _x3 t h1 h2 _x13 h4
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c8746 h t _x7 _x41 _x26 _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 0 6 := fun t => c8764 h t _x7 _x41 _x26 _x29
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h11 : ¬ p true 3 4 := fun t => c191 h h10 h7 h8 _x29 t _x41
  have h12 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h15 : ¬ p true 2 5 := fun t => c495 h h10 _x26 t h8 h14 _x41
  have h16 : ¬ p true 0 3 := fun t => c225 h t h7 h6 _x41 h14 _x29
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c1692 h h16 h3 h11 t h0 h15 _x40 h12)
  have h19 : ¬ p true 0 4 := fun t => c193 h t h7 h8 _x29 h18 _x41
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  have h21 : ¬ p false 3 6 := fun t => c704 h h20 _x3 t h13 h17 _x13
  have h22 : ¬ p false 1 3 := fun t => c112 h h20 _x3 t h1 h17 _x13
  have h23 : ¬ p false 4 6 := fun t => c676 h h20 _x3 h4 h17 h13 t
  exact c1386 h h5 _x7 h22 _x9 h9 _x15 h21 h23
theorem c8768 (_x3 : p false 0 3) (_x15 : ¬ p false 2 6) (_x40 : ¬ p true 4 5) (_x13 : p false 2 4) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c8764 h t _x7 _x41 _x26 _x29
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c8746 h t _x7 _x41 _x26 _x29)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c8767 h t _x3 _x15 _x40 _x13 _x7 _x41 _x26 _x29)
  have h11 : ¬ p false 3 6 := fun t => c828 h h9 h10 _x13 h7 t h5
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 0 4 := fun t => c193 h t h2 h3 _x29 h12 _x41
  have h14 : ¬ p true 2 5 := fun t => c375 h h1 _x26 t h3 _x29 h12
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  exact c120 h h15 _x3 h7 h16 h9 h10
theorem c8769 (_x11 : ¬ p false 1 6) (_x40 : ¬ p true 4 5) (_x13 : p false 2 4) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c8746 h t _x7 _x41 _x26 _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 0 6 := fun t => c8764 h t _x7 _x41 _x26 _x29
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : ¬ p true 3 4 := fun t => c191 h h4 h1 h2 _x29 t _x41
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p false 0 2 := fun t => c8753 h t _x7 _x41 _x26 _x29
  have h8 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p true 3 5 := fun t => c5792 h h9 _x29 t h1
  have h11 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h16 : ¬ p false 2 6 := fun t => c8766 h t _x11 h0 _x13 h6 h3 h7 h1 _x7 h12 h9 h14
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : ¬ p false 0 3 := fun t => c8768 h t h16 _x40 _x13 _x7 _x41 _x26 _x29
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h20 : ¬ p true 0 4 := fun t => c229 h t h19 _x29 h2 h17 _x41
  have h21 : ¬ p true 1 4 := fun t => c225 h h19 h1 h17 _x41 t _x29
  have h22 : ¬ p true 2 4 := fun t => c227 h h4 h19 _x29 h2 t _x41
  have h23 : ¬ p true 2 5 := fun t => c353 h _x26 h19 _x29 h15 h17 t
  exact c1807 h h20 h21 h22 h5 h13 h23 h10 h11
theorem c8770 (_x40 : ¬ p true 4 5) (_x13 : p false 2 4) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c8746 h t _x7 _x41 _x26 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 0 6 := fun t => c8764 h t _x7 _x41 _x26 _x29
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h4 : ¬ p true 3 4 := fun t => c191 h h3 h0 h1 _x29 t _x41
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p true 3 5 := fun t => c5792 h h7 _x29 t h0
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h10 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c8769 h t _x40 _x13 _x7 _x41 _x26 _x29)
  have h16 : ¬ p false 1 4 := fun t => c826 h h15 t _x13 h7 h9 h11
  have h17 : ¬ p false 2 6 := fun t => c860 h h15 h13 h14 h5 h7 t
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h20 : ¬ p false 0 3 := fun t => c8768 h t h17 _x40 _x13 _x7 _x41 _x26 _x29
  have h21 : ¬ p true 0 3 := fun t => c225 h t h0 h19 _x41 h18 _x29
  exact c3 h h20 h21
theorem c8771 (_x13 : p false 2 4) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c8746 h t _x7 _x41 _x26 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 0 6 := fun t => c8764 h t _x7 _x41 _x26 _x29
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h4 : ¬ p true 3 4 := fun t => c191 h h3 h0 h1 _x29 t _x41
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p true 3 5 := fun t => c5792 h h7 _x29 t h0
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h10 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c8770 h t _x13 _x7 _x41 _x26 _x29)
  have h15 : ¬ p true 1 6 := fun t => c439 h _x26 h0 h1 t _x41 h14
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : ¬ p false 1 4 := fun t => c826 h h16 t _x13 h7 h9 h11
  have h18 : ¬ p false 2 6 := fun t => c856 h h16 h13 h9 h5 _x13 t
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  exact c499 h h3 _x26 h14 h19 h1 h20
theorem c8772 (_x36 : p true 2 6) (_x32 : ¬ p true 1 6) (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x38 : ¬ p true 3 5) (_x28 : p true 1 2) (_x33 : ¬ p true 2 3) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 1 4 := fun t => c499 h _x27 _x26 _x40 t _x28 _x36
  have h1 : ¬ p true 0 1 := fun t => c391 h _x26 t _x28 _x36 _x41 _x40
  exact c1246 h h1 h0 _x31 _x32 _x24 _x33 _x37 _x38
theorem c8773 (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x13 : ¬ p false 2 4) (_x37 : ¬ p true 3 4) (_x6 : ¬ p false 0 6) (_x2 : ¬ p false 0 2) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x21 : p false 5 6) (_x33 : ¬ p true 2 3) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : ¬ p true 1 6 := fun t => c439 h _x26 _x23 _x28 t _x41 _x40
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : ¬ p true 2 6 := fun t => c8772 h t h5 _x40 _x24 _x37 h2 _x38 _x28 _x33 _x31 _x41 _x26
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : ¬ p false 1 4 := fun t => c836 h h4 t h1 h3 h8 _x21
  have h10 : ¬ p false 4 5 := fun t => c860 h h6 h4 t h1 h3 h8
  have h11 : ¬ p false 0 1 := fun t => c294 h h0 t h4 _x21 h8 h3
  have h12 : ¬ p false 0 5 := fun t => c360 h t h0 h3 h8 h6 h4
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c1024 h h11 _x2 h12 _x6 h9 _x13 h10 t)
  have h15 : ¬ p true 2 5 := fun t => c495 h h2 _x26 t _x28 h13 _x41
  have h16 : ¬ p false 2 5 := fun t => c850 h h6 h4 t h3 h1 h14
  exact c14 h h16 h15
theorem c8774 (_x30 : p true 1 4) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h1 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h2 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c8746 h t _x7 _x41 _x26 _x29)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h7 : ¬ p true 3 5 := fun t => c5792 h h6 _x29 t h5
  have h8 : ¬ p false 0 2 := fun t => c8753 h t _x7 _x41 _x26 _x29
  have h9 : ¬ p false 0 6 := fun t => c8764 h t _x7 _x41 _x26 _x29
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h11 : ¬ p true 3 4 := fun t => c191 h h10 h5 h4 _x29 t _x41
  have h12 : ¬ p false 2 4 := fun t => c8771 h t _x7 _x41 _x26 _x29
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h14 : ¬ p true 0 3 := fun t => c227 h h10 t _x29 h4 h13 _x41
  have h15 : ¬ p true 4 5 := fun t => c8773 h t h14 h12 h11 h9 h8 h7 h5 h4 h3 h1 h0 _x41 _x26
  have h16 : ¬ p true 2 5 := fun t => c495 h h10 _x26 t h4 _x30 _x41
  have h17 : ¬ p true 3 6 := fun t => c211 h h10 h5 h13 _x30 _x29 t
  exact c1692 h h14 h1 h11 h17 h0 h16 h15 h2
theorem c8775 (_x35 : ¬ p true 2 5) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c8746 h t _x7 _x41 _x26 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 0 6 := fun t => c8764 h t _x7 _x41 _x26 _x29
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h4 : ¬ p true 3 4 := fun t => c191 h h3 h0 h1 _x29 t _x41
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p true 1 4 := fun t => c8774 h t _x7 _x41 _x26 _x29
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : ¬ p false 2 6 := fun t => c836 h h7 h13 h5 h9 t h11
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h16 : ¬ p true 3 5 := fun t => c5792 h h9 _x29 t h0
  have h17 : ¬ p false 0 2 := fun t => c8753 h t _x7 _x41 _x26 _x29
  have h18 : ¬ p false 2 4 := fun t => c8771 h t _x7 _x41 _x26 _x29
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h20 : ¬ p true 0 3 := fun t => c227 h h3 t _x29 h1 h19 _x41
  have h21 : ¬ p true 4 5 := fun t => c8773 h t h20 h18 h4 h2 h17 h16 h0 h1 h11 h8 h6 _x41 _x26
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h21)
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h25 : ¬ p true 0 1 := fun t => c6827 h h19 _x41 h4 _x26 _x35 h15 t h13 h0 h10 h3 _x29
  have h26 : ¬ p false 0 1 := fun t => c54 h h23 t h13 h22 h24 h9
  exact c1 h h26 h25
theorem c8776 (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c8746 h t _x7 _x41 _x26 _x29)
  have h8 : ¬ p true 3 5 := fun t => c5792 h h3 _x29 t h7
  have h9 : ¬ p false 0 2 := fun t => c8753 h t _x7 _x41 _x26 _x29
  have h10 : ¬ p false 0 6 := fun t => c8764 h t _x7 _x41 _x26 _x29
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h12 : ¬ p true 3 4 := fun t => c191 h h11 h7 h6 _x29 t _x41
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h14 : ¬ p false 2 4 := fun t => c8771 h t _x7 _x41 _x26 _x29
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p true 0 3 := fun t => c227 h h11 t _x29 h6 h15 _x41
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h18 : ¬ p true 4 5 := fun t => c8773 h t h16 h14 h12 h10 h9 h8 h7 h6 h1 h2 h4 _x41 _x26
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h20 : ¬ p true 1 4 := fun t => c8774 h t _x7 _x41 _x26 _x29
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h22 : ¬ p false 2 6 := fun t => c836 h h5 h21 h13 h3 t h1
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c8775 h t _x7 _x41 _x26 _x29)
  have h24 : ¬ p true 3 6 := fun t => c375 h h11 _x26 h23 h6 _x29 t
  have h25 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h24)
  have h26 : ¬ p false 0 4 := fun t => c584 h t h17 h25 h1 h5 h21
  have h27 : ¬ p false 0 1 := fun t => c520 h h17 t h21 h19 h1 h25
  have h28 : p true 0 4 := Classical.byContradiction (fun t => c4 h h26 t)
  have h29 : ¬ p true 1 6 := fun t => c487 h _x26 h28 _x41 t h6 h23
  have h30 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h29)
  have h31 : ¬ p false 0 5 := fun t => c578 h t h17 h25 h30 h21 h19
  have h32 : ¬ p false 2 5 := fun t => c834 h h30 h21 h13 h3 t h1
  exact c918 h h27 h26 h31 h10 _x7 h14 h32 h22
theorem c8777 (_x19 : p false 4 5) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x34 : p true 2 4) (_x37 : ¬ p true 3 4) (_x23 : p true 0 2) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x33 : ¬ p true 2 3) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : ¬ p true 3 5 := fun t => c5792 h h0 _x29 t _x23
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p false 2 6 := fun t => c786 h _x9 _x7 t _x21 h2 h3
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h7 : ¬ p false 0 4 := fun t => c116 h t _x3 h0 _x7 h6 _x19
  have h8 : ¬ p false 3 6 := fun t => c752 h _x9 _x7 h0 t _x21 _x19
  have h9 : ¬ p false 1 6 := fun t => c742 h t _x7 h0 h3 _x19 _x21
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h13 : ¬ p true 0 3 := fun t => c233 h h10 t _x29 h12 h5 _x34
  have h14 : ¬ p true 1 2 := fun t => c193 h h10 _x23 t _x29 h11 _x41
  have h15 : ¬ p true 0 1 := fun t => c163 h h10 t _x29 h11 h5 _x34
  have h16 : ¬ p true 1 4 := fun t => c223 h h10 _x23 h5 h11 _x29 t
  exact c1261 h h15 h14 h16 _x31 h13 _x33 _x37 h1
theorem c8778 (_x24 : ¬ p true 0 3) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c1241 h _x28 _x30 _x31 t _x24 _x33 _x37 _x38)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1261 h t _x28 _x30 _x31 _x24 _x33 _x37 _x38)
  exact c423 h _x26 h1 h0 _x41 _x34 _x35
theorem c8779 (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x40 : p true 4 5) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x37 : ¬ p true 3 4) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p true 3 5 := fun t => c5792 h h1 _x29 t _x23
  have h3 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c8778 h t _x28 _x30 _x35 _x34 _x37 h2 h0 h3 _x41 _x26)
  have h5 : ¬ p true 1 6 := fun t => c217 h h4 _x23 _x34 _x41 t _x29
  have h6 : ¬ p true 3 6 := fun t => c699 h _x26 h4 t _x36 _x34 _x40
  exact c1237 h _x28 _x30 h3 h5 h0 _x37 h2 h6
theorem c8780 (_x28 : p true 1 2) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p true 3 5 := fun t => c5792 h h1 _x29 t _x23
  have h3 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h4 : ¬ p true 0 3 := fun t => c227 h _x27 t _x29 _x28 _x34 _x41
  have h5 : ¬ p true 1 6 := fun t => c439 h _x26 _x23 _x28 t _x41 _x40
  exact c8772 h _x36 h5 _x40 h4 _x37 _x27 h2 _x28 h0 h3 _x41 _x26
theorem c8781 (_x40 : p true 4 5) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p true 3 5 := fun t => c5792 h h1 _x29 t _x23
  have h3 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h4 : ¬ p true 1 2 := fun t => c8780 h t _x40 _x36 _x34 _x37 _x27 _x23 _x41 _x26 _x29
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c8779 h h4 t _x40 _x35 _x36 _x34 _x37 _x23 _x41 _x26 _x29)
  have h6 : ¬ p true 1 6 := fun t => c497 h _x27 _x26 _x35 _x34 h5 t
  have h7 : ¬ p true 0 3 := fun t => c225 h t _x23 _x36 _x41 h5 _x29
  have h8 : ¬ p true 0 1 := fun t => c403 h _x26 t h5 _x41 _x36 _x35
  exact c1251 h h8 h4 h3 h6 h7 h0 _x37 h2
theorem c8782 (_x35 : p true 2 5) (_x9 : p false 1 4) (_x34 : p true 2 4) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c8776 h t _x41 _x26 _x29)
  have h1 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : ¬ p true 3 5 := fun t => c5792 h h4 _x29 t _x23
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : ¬ p false 2 6 := fun t => c786 h _x9 h0 t h2 h6 h7
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h11 : ¬ p true 4 5 := fun t => c8781 h t _x35 h9 _x34 _x37 _x27 _x23 _x41 _x26 _x29
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : ¬ p false 3 6 := fun t => c752 h _x9 h0 h4 t h2 h12
  have h14 : ¬ p false 1 6 := fun t => c742 h t h0 h4 h7 h12 h2
  have h15 : ¬ p false 0 3 := fun t => c8777 h h12 t _x9 _x34 _x37 _x23 h0 h2 h3 h10 _x41 _x29
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c8507 h _x9 h5 t h17 h11 h1 h15 _x34 _x41 _x26 _x29)
  exact c283 h _x26 h18 _x29 h16 h9 _x35
theorem c8783 (_x9 : p false 1 4) (_x34 : p true 2 4) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : ¬ p true 3 5 := fun t => c5792 h h2 _x29 t _x23
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c8776 h t _x41 _x26 _x29)
  have h6 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : ¬ p false 2 6 := fun t => c786 h _x9 h5 t h7 h4 h0
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p true 2 5 := fun t => c8782 h t _x9 _x34 _x37 _x27 _x23 _x41 _x26 _x29
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : ¬ p true 0 1 := fun t => c6827 h _x34 _x41 _x37 _x26 h12 h11 t _x9 _x23 h6 _x27 _x29
  have h15 : ¬ p false 1 6 := fun t => c834 h t _x9 h0 h2 h13 h7
  have h16 : ¬ p false 3 6 := fun t => c774 h _x9 h5 h13 h7 t h0
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h20 : ¬ p false 0 4 := fun t => c58 h t h17 h9 h13 h2 h0
  have h21 : ¬ p true 0 3 := fun t => c217 h t _x23 _x34 _x41 h18 _x29
  have h22 : ¬ p true 1 4 := fun t => c211 h _x27 _x23 _x34 t _x29 h19
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  have h24 : p true 1 2 := Classical.byContradiction (fun t => c1261 h h14 t h22 h8 h21 h1 _x37 h3)
  exact c193 h h23 _x23 h24 _x29 h19 _x41
theorem c8784 (_x32 : p true 1 6) (_x34 : p true 2 4) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c8776 h t _x41 _x26 _x29)
  have h2 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p false 1 4 := fun t => c8783 h t _x34 _x37 _x27 _x23 _x41 _x26 _x29
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : ¬ p true 3 6 := fun t => c211 h _x27 _x23 _x34 h7 _x29 t
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 2 4 := fun t => c756 h h3 h1 t h0 h9 h5
  have h11 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h13 : ¬ p false 4 6 := fun t => c744 h h3 h1 h12 h0 t h5
  have h14 : ¬ p true 0 3 := fun t => c217 h t _x23 _x34 _x41 _x32 _x29
  have h15 : ¬ p true 2 5 := fun t => c497 h _x27 _x26 t _x34 h7 _x32
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c1692 h h14 h11 _x37 h8 h2 h15 t h4)
  have h19 : ¬ p false 0 6 := fun t => c354 h t h16 h12 h1 h3 h5
  have h20 : ¬ p false 0 1 := fun t => c268 h h16 t h1 h17 h5 h9
  have h21 : ¬ p false 0 2 := fun t => c316 h h16 t h1 h3 h5 h9
  have h22 : ¬ p true 2 6 := fun t => c459 h _x26 _x23 t _x32 h7 h18
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h22)
  have h24 : ¬ p false 4 5 := fun t => c778 h h3 h1 h23 h9 h0 t
  have h25 : ¬ p false 0 5 := fun t => c368 h t h16 h9 h23 h1 h3
  exact c1024 h h20 h21 h25 h19 h6 h10 h24 h13
theorem c8785 (_x3 : p false 0 3) (_x14 : p false 2 5) (_x19 : ¬ p false 4 5) (_x11 : p false 1 6) (_x13 : ¬ p false 2 4) (_x18 : p false 3 6) (_x9 : ¬ p false 1 4) (_x20 : ¬ p false 4 6) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c354 h t _x3 _x12 _x7 _x10 _x21
  have h1 : ¬ p false 0 1 := fun t => c268 h _x3 t _x7 _x14 _x21 _x18
  have h2 : ¬ p false 0 2 := fun t => c316 h _x3 t _x7 _x10 _x21 _x18
  have h3 : ¬ p false 0 5 := fun t => c356 h t _x3 _x12 _x7 _x11 _x21
  exact c1024 h h1 h2 h3 h0 _x9 _x13 _x19 _x20
theorem c8786 (_x6 : ¬ p false 0 6) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x19 : ¬ p false 4 5) (_x11 : p false 1 6) (_x13 : ¬ p false 2 4) (_x18 : p false 3 6) (_x9 : ¬ p false 1 4) (_x20 : ¬ p false 4 6) (_x17 : p false 3 5) (_x7 : p false 1 2) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c1019 h _x1 _x3 t _x6 _x9 _x13 _x19 _x20)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c1029 h _x1 t _x3 _x6 _x9 _x13 _x19 _x20)
  exact c318 h h0 h1 _x7 _x11 _x18 _x17
theorem c8787 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x19 : ¬ p false 4 5) (_x11 : p false 1 6) (_x13 : ¬ p false 2 4) (_x18 : p false 3 6) (_x9 : ¬ p false 1 4) (_x20 : ¬ p false 4 6) (_x17 : p false 3 5) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c8786 h t _x1 _x3 _x19 _x11 _x13 _x18 _x9 _x20 _x17 _x7)
  have h1 : ¬ p false 0 5 := fun t => c380 h h0 t _x17 _x12 _x7 _x11
  exact c6937 h _x10 _x11 h1 h0 _x1 _x17 _x12 _x7 _x9 _x20 _x3 _x19
theorem c8788 (_x3 : ¬ p false 0 3) (_x19 : ¬ p false 4 5) (_x11 : p false 1 6) (_x13 : ¬ p false 2 4) (_x18 : p false 3 6) (_x9 : ¬ p false 1 4) (_x20 : ¬ p false 4 6) (_x17 : p false 3 5) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c8787 h t _x3 _x19 _x11 _x13 _x18 _x9 _x20 _x17 _x7 _x12 _x10)
  have h1 : ¬ p false 0 2 := fun t => c296 h t h0 _x10 _x21 _x18 _x12
  have h2 : ¬ p false 0 5 := fun t => c264 h t h0 _x7 _x12 _x18 _x21
  have h3 : ¬ p false 0 6 := fun t => c262 h t h0 _x7 _x12 _x17 _x21
  exact c1014 h h1 _x3 h2 h3 _x9 _x13 _x19 _x20
theorem c8789 (_x34 : p true 2 4) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c8776 h t _x41 _x26 _x29)
  have h5 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : ¬ p false 4 6 := fun t => c744 h h3 h4 h1 h7 t h6
  have h9 : ¬ p true 3 5 := fun t => c5792 h h1 _x29 t _x23
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : ¬ p false 1 4 := fun t => c8783 h t _x34 _x37 _x27 _x23 _x41 _x26 _x29
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p true 3 6 := fun t => c211 h _x27 _x23 _x34 h12 _x29 t
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p false 2 4 := fun t => c756 h h3 h4 t h7 h14 h6
  have h16 : ¬ p true 1 6 := fun t => c8784 h t _x34 _x37 _x27 _x23 _x41 _x26 _x29
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p false 4 5 := fun t => c742 h h17 h4 h1 h7 t h6
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h18 t)
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c8788 h t h18 h17 h15 h14 h11 h8 h10 h4 h6 h1 h3)
  have h21 : ¬ p false 0 6 := fun t => c354 h t h20 h1 h4 h3 h6
  have h22 : ¬ p false 0 2 := fun t => c316 h h20 t h4 h3 h6 h14
  have h23 : ¬ p false 0 5 := fun t => c356 h t h20 h1 h4 h17 h6
  have h24 : ¬ p false 2 5 := fun t => c8785 h h20 t h18 h17 h15 h14 h11 h8 h4 h6 h1 h3
  have h25 : p false 0 1 := Classical.byContradiction (fun t => c1024 h t h22 h23 h21 h11 h15 h18 h8)
  have h26 : p true 2 5 := Classical.byContradiction (fun t => c14 h h24 t)
  have h27 : ¬ p false 2 6 := fun t => c294 h h20 h25 h3 h6 t h1
  have h28 : ¬ p true 2 6 := fun t => c8781 h h19 h26 t _x34 _x37 _x27 _x23 _x41 _x26 _x29
  exact c15 h h27 h28
theorem c8791 (_x25 : p true 0 4) (_x40 : ¬ p true 4 5) (_x30 : p true 1 4) (_x39 : p true 3 6) (_x34 : ¬ p true 2 4) (_x23 : p true 0 2) (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : ¬ p true 3 5 := fun t => c5792 h h0 _x29 t _x23
  have h2 : ¬ p true 1 2 := fun t => c193 h _x25 _x23 t _x29 _x39 _x41
  have h3 : ¬ p true 2 6 := fun t => c223 h _x25 _x23 t _x39 _x29 _x30
  exact c1537 h h2 _x33 _x34 h3 _x31 h1 _x40 _x42
theorem c8792 (_x30 : p true 1 4) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c8776 h t _x41 _x26 _x29)
  have h2 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p true 2 4 := fun t => c8789 h t _x37 _x27 _x23 _x41 _x26 _x29
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c756 h h3 h1 h7 h0 t h5
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : ¬ p true 3 5 := fun t => c5792 h h11 _x29 t _x23
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h14 : ¬ p true 4 5 := fun t => c619 h _x27 _x26 t _x30 _x29 h9
  have h15 : ¬ p true 0 4 := fun t => c8791 h t h14 _x30 h9 h6 _x23 h4 h10 h2 _x41 _x29
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h17 : ¬ p false 0 3 := fun t => c126 h h16 t h13 h3 h1 h7
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h19 : ¬ p true 2 6 := fun t => c225 h h18 _x23 t _x41 _x30 _x29
  have h20 : ¬ p true 1 2 := fun t => c197 h h18 _x23 t _x30 _x41 h9
  exact c1537 h h20 h10 h6 h19 h2 h12 h14 h4
theorem c8793 (_x25 : ¬ p true 0 4) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c8776 h t _x41 _x26 _x29)
  have h1 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : ¬ p true 3 5 := fun t => c5792 h h4 _x29 t _x23
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : ¬ p true 1 4 := fun t => c8792 h t _x37 _x27 _x23 _x41 _x26 _x29
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : ¬ p false 2 6 := fun t => c786 h h9 h0 t h2 h6 h7
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h14 : ¬ p true 2 4 := fun t => c8789 h t _x37 _x27 _x23 _x41 _x26 _x29
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h16 : ¬ p false 3 6 := fun t => c756 h h13 h0 h15 h7 t h2
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c6828 h h14 _x37 _x26 t _x25 h11 h5 h8 _x23 h1 _x27 _x29)
  have h20 : ¬ p false 0 1 := fun t => c62 h h18 t h13 h6 h4 h15
  have h21 : ¬ p true 0 1 := fun t => c283 h _x26 t _x29 h17 h11 h19
  exact c1 h h20 h21
theorem c8794 (_x4 : p false 0 4) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x18 : ¬ p false 3 6) (_x11 : ¬ p false 1 6) (_x13 : p false 2 4) (_x20 : ¬ p false 4 6) (_x17 : p false 3 5) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c88 h _x4 t _x12 _x17 _x10 _x9
  have h1 : ¬ p false 0 1 := fun t => c62 h _x4 t _x10 _x17 _x12 _x13
  have h2 : ¬ p false 0 5 := fun t => c130 h t _x4 _x9 _x7 _x12 _x17
  have h3 : ¬ p false 0 3 := fun t => c126 h _x4 t _x17 _x10 _x7 _x13
  exact c1131 h h1 h0 h3 h2 _x11 _x15 _x18 _x20
theorem c8795 (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x17 : p false 3 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c8776 h t _x41 _x26 _x29)
  have h5 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p false 4 6 := fun t => c744 h h1 h4 h3 _x16 t h6
  have h8 : ¬ p false 1 6 := fun t => c754 h t h4 _x13 _x16 _x17 h6
  have h9 : ¬ p false 3 6 := fun t => c756 h h1 h4 _x13 _x16 t h6
  have h10 : ¬ p false 2 6 := fun t => c786 h _x9 h4 t h6 _x17 _x16
  have h11 : ¬ p false 0 4 := fun t => c8794 h t h10 _x9 h9 h8 _x13 h7 _x17 h4 h3 h1
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h15 : ¬ p true 2 5 := fun t => c283 h _x26 h14 _x29 h13 h12 t
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c8665 h _x1 _x16 h16 h4 t _x9 h13 _x13 _x41 _x26 _x29)
  have h18 : ¬ p false 0 5 := fun t => c74 h t h17 h4 _x9 _x16 _x17
  have h19 : ¬ p false 0 3 := fun t => c92 h t h17 _x13 _x9 h1 _x17
  exact c1121 h _x1 h19 h11 h18 h8 h10 h9 h7
theorem c8796 (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p true 3 5 := fun t => c5792 h h1 _x29 t _x23
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c8776 h t _x41 _x26 _x29)
  have h5 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : ¬ p false 4 6 := fun t => c744 h h8 h4 h1 h9 t h6
  have h11 : ¬ p true 2 4 := fun t => c8789 h t _x37 _x27 _x23 _x41 _x26 _x29
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p false 1 6 := fun t => c754 h t h4 h12 h9 h3 h6
  have h14 : ¬ p false 3 6 := fun t => c756 h h8 h4 h12 h9 t h6
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h17 : ¬ p true 1 4 := fun t => c8792 h t _x37 _x27 _x23 _x41 _x26 _x29
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h19 : ¬ p false 2 6 := fun t => c786 h h18 h4 t h6 h3 h9
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h19 t)
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c8793 h t _x37 _x27 _x23 _x41 _x26 _x29)
  have h22 : ¬ p false 0 4 := fun t => c8794 h t h19 h18 h14 h13 h12 h10 h3 h4 h1 h8
  have h23 : p false 0 1 := Classical.byContradiction (fun t => c8795 h t h18 h12 h9 h3 _x41 _x26 _x29)
  have h24 : ¬ p false 0 2 := fun t => c64 h t h23 h8 h3 h9 h12
  have h25 : ¬ p false 0 5 := fun t => c46 h t h23 h18 h12 h1 h3
  have h26 : p false 0 3 := Classical.byContradiction (fun t => c1116 h h24 t h22 h25 h13 h19 h14 h10)
  have h27 : ¬ p true 1 2 := fun t => c193 h h21 _x23 t _x29 h16 _x41
  have h28 : ¬ p false 2 5 := fun t => c48 h h26 h23 h18 h12 t h3
  have h29 : ¬ p false 4 5 := fun t => c66 h h26 h23 h8 t h12 h1
  have h30 : p true 2 5 := Classical.byContradiction (fun t => c14 h h28 t)
  have h31 : p true 4 5 := Classical.byContradiction (fun t => c19 h h29 t)
  have h32 : ¬ p true 0 1 := fun t => c425 h _x23 t h15 _x41 h31 h30
  have h33 : ¬ p true 0 3 := fun t => c353 h _x26 t _x29 h15 h20 h30
  exact c1261 h h32 h27 h17 h7 h33 h0 _x37 h2
theorem c8797 (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c8796 h t _x27 _x23 _x41 _x26 _x29)
  have h2 : ¬ p true 1 2 := fun t => c191 h _x27 _x23 t _x29 h1 _x41
  have h3 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : ¬ p true 3 5 := fun t => c5792 h h4 _x29 t _x23
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h8 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : ¬ p true 4 5 := fun t => c621 h _x27 _x26 t h1 _x29 _x32
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c1537 h h2 h3 _x34 t h8 h5 h10 h7)
  have h12 : ¬ p true 0 4 := fun t => c219 h t _x23 h11 _x32 _x29 h1
  have h13 : ¬ p true 0 1 := fun t => c161 h _x23 t _x29 h1 _x41 h11
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  exact c62 h h14 h15 h9 h6 h4 h0
theorem c8799 (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x19 : ¬ p false 4 5) (_x1 : ¬ p false 0 1) (_x16 : ¬ p false 3 4) (_x9 : ¬ p false 1 4) (_x20 : ¬ p false 4 6) (_x11 : p false 1 6) (_x17 : p false 3 5) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c6937 h _x10 _x11 _x5 t _x1 _x17 _x12 _x7 _x9 _x20 _x3 _x19
  exact c1018 h _x1 _x3 _x5 h0 _x9 _x16 _x19 _x20
theorem c8800 (_x3 : ¬ p false 0 3) (_x19 : ¬ p false 4 5) (_x18 : p false 3 6) (_x1 : ¬ p false 0 1) (_x16 : ¬ p false 3 4) (_x9 : ¬ p false 1 4) (_x20 : ¬ p false 4 6) (_x11 : p false 1 6) (_x17 : p false 3 5) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c8799 h t _x3 _x19 _x1 _x16 _x9 _x20 _x11 _x17 _x7 _x12 _x10)
  have h1 : ¬ p false 0 2 := fun t => c318 h h0 t _x7 _x11 _x18 _x17
  have h2 : ¬ p false 0 6 := fun t => c380 h t h0 _x17 _x12 _x7 _x11
  exact c1028 h _x1 h1 _x3 h2 _x9 _x16 _x19 _x20
theorem c8801 (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : ¬ p true 3 5 := fun t => c5792 h h2 _x29 t _x23
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : ¬ p true 1 6 := fun t => c8797 h t _x34 _x27 _x23 _x41 _x26 _x29
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : ¬ p false 1 4 := fun t => c826 h h8 t h0 h2 h6 h4
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c8776 h t _x41 _x26 _x29)
  have h12 : ¬ p false 3 4 := fun t => c754 h h8 h11 h0 t h6 h4
  have h13 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c854 h h8 h14 h6 h2 h0 t
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c8796 h t _x27 _x23 _x41 _x26 _x29)
  have h17 : ¬ p true 1 2 := fun t => c191 h _x27 _x23 t _x29 h16 _x41
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h19 : ¬ p true 2 6 := fun t => c161 h _x23 h18 _x29 h16 _x41 t
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c1537 h h17 h1 _x34 h19 h13 h5 t h3)
  have h21 : ¬ p true 3 6 := fun t => c619 h _x27 _x26 h20 h10 _x29 t
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h21)
  have h23 : ¬ p false 4 5 := fun t => c858 h h8 h14 t h0 h2 h22
  have h24 : p false 0 3 := Classical.byContradiction (fun t => c8800 h t h23 h22 _x1 h12 h9 h15 h8 h6 h11 h2 h14)
  have h25 : ¬ p false 0 6 := fun t => c354 h t h24 h2 h11 h14 h4
  have h26 : ¬ p false 0 2 := fun t => c316 h h24 t h11 h14 h4 h22
  have h27 : ¬ p false 0 5 := fun t => c356 h t h24 h2 h11 h8 h4
  exact c1023 h _x1 h26 h27 h25 h9 h12 h23 h15
theorem c8802 (_x3 : p false 0 3) (_x34 : ¬ p true 2 4) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c8801 h t _x34 _x27 _x23 _x41 _x26 _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p true 3 5 := fun t => c5792 h h3 _x29 t _x23
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p true 1 6 := fun t => c8797 h t _x34 _x27 _x23 _x41 _x26 _x29
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : ¬ p false 1 4 := fun t => c826 h h9 t h1 h3 h7 h5
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c8796 h t _x27 _x23 _x41 _x26 _x29)
  have h13 : ¬ p true 1 2 := fun t => c191 h _x27 _x23 t _x29 h12 _x41
  have h14 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  have h16 : ¬ p false 4 5 := fun t => c66 h _x3 h0 h15 t h1 h3
  have h17 : ¬ p false 2 5 := fun t => c306 h _x3 h0 h9 h5 t h3
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h20 : ¬ p true 3 6 := fun t => c619 h _x27 _x26 h18 h11 _x29 t
  have h21 : ¬ p true 0 1 := fun t => c41 h _x23 t _x29 h12 h18 h19
  have h22 : ¬ p true 0 3 := fun t => c105 h t _x23 h19 h18 h11 _x29
  exact c1249 h h21 h13 h14 h8 h22 h2 h6 h20
theorem c8803 (_x34 : ¬ p true 2 4) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c8796 h t _x27 _x23 _x41 _x26 _x29)
  have h1 : ¬ p true 1 2 := fun t => c191 h _x27 _x23 t _x29 h0 _x41
  have h2 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : ¬ p true 3 5 := fun t => c5792 h h3 _x29 t _x23
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c8776 h t _x41 _x26 _x29)
  have h7 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h12 : ¬ p true 1 6 := fun t => c8797 h t _x34 _x27 _x23 _x41 _x26 _x29
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p false 4 6 := fun t => c854 h h13 h10 h5 h3 h11 t
  have h15 : ¬ p false 1 4 := fun t => c826 h h13 t h11 h3 h5 h8
  have h16 : ¬ p false 3 4 := fun t => c754 h h13 h6 h11 t h5 h8
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c8801 h t _x34 _x27 _x23 _x41 _x26 _x29)
  have h19 : ¬ p false 0 6 := fun t => c262 h t h18 h6 h3 h5 h8
  have h20 : ¬ p false 0 2 := fun t => c308 h t h18 h13 h8 h5 h3
  have h21 : ¬ p false 0 3 := fun t => c8802 h t _x34 _x27 _x23 _x41 _x26 _x29
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h21 t)
  have h23 : ¬ p true 2 6 := fun t => c225 h h22 _x23 t _x41 h17 _x29
  have h24 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h23)
  have h25 : p true 4 5 := Classical.byContradiction (fun t => c1537 h h1 h2 _x34 h23 h9 h4 t h7)
  have h26 : ¬ p false 0 5 := fun t => c298 h t h18 h13 h24 h3 h5
  have h27 : ¬ p true 3 6 := fun t => c619 h _x27 _x26 h25 h17 _x29 t
  have h28 : p false 4 5 := Classical.byContradiction (fun t => c1013 h h20 h21 h26 h19 h15 h16 t h14)
  have h29 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h27)
  exact c758 h h13 h6 h11 h28 h5 h29
theorem c8804 (_x35 : p true 2 5) (_x13 : p false 2 4) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c8796 h t _x27 _x23 _x41 _x26 _x29)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c8803 h t _x27 _x23 _x41 _x26 _x29)
  have h6 : ¬ p true 1 6 := fun t => c215 h _x27 _x23 h5 h4 _x29 t
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p true 3 5 := fun t => c5792 h h3 _x29 t _x23
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h12 : ¬ p false 1 4 := fun t => c826 h h7 t _x13 h3 h11 h9
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : ¬ p true 3 6 := fun t => c211 h _x27 _x23 h5 h13 _x29 t
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : ¬ p false 4 5 := fun t => c858 h h7 h1 t _x13 h3 h15
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h18 : ¬ p true 1 2 := fun t => c191 h _x27 _x23 t _x29 h4 _x41
  have h19 : ¬ p true 0 1 := fun t => c41 h _x23 t _x29 h4 h17 _x35
  have h20 : ¬ p true 0 3 := fun t => c111 h _x26 t _x29 h13 h5 _x35
  exact c1249 h h19 h18 h0 h6 h20 h2 h10 h14
theorem c8805 (_x3 : p false 0 3) (_x14 : p false 2 5) (_x19 : ¬ p false 4 5) (_x18 : p false 3 6) (_x16 : ¬ p false 3 4) (_x9 : ¬ p false 1 4) (_x20 : ¬ p false 4 6) (_x11 : p false 1 6) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c354 h t _x3 _x12 _x7 _x10 _x21
  have h1 : ¬ p false 0 2 := fun t => c316 h _x3 t _x7 _x10 _x21 _x18
  have h2 : ¬ p false 0 5 := fun t => c356 h t _x3 _x12 _x7 _x11 _x21
  have h3 : ¬ p false 0 1 := fun t => c306 h _x3 t _x11 _x21 _x14 _x12
  exact c1023 h h3 h1 h2 h0 _x9 _x16 _x19 _x20
theorem c8806 (_x13 : p false 2 4) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c8796 h t _x27 _x23 _x41 _x26 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c8803 h t _x27 _x23 _x41 _x26 _x29)
  have h2 : ¬ p true 1 6 := fun t => c215 h _x27 _x23 h1 h0 _x29 t
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : ¬ p true 3 5 := fun t => c5792 h h5 _x29 t _x23
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c8776 h t _x41 _x26 _x29)
  have h9 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h13 : ¬ p false 4 6 := fun t => c854 h h3 h12 h7 h5 _x13 t
  have h14 : ¬ p false 1 4 := fun t => c826 h h3 t _x13 h5 h7 h10
  have h15 : ¬ p false 3 4 := fun t => c754 h h3 h8 _x13 t h7 h10
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h17 : ¬ p true 3 6 := fun t => c211 h _x27 _x23 h1 h16 _x29 t
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h19 : ¬ p false 4 5 := fun t => c858 h h3 h12 t _x13 h5 h18
  have h20 : ¬ p true 2 5 := fun t => c8804 h t _x13 _x27 _x23 _x41 _x26 _x29
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h22 : ¬ p false 0 3 := fun t => c8805 h t h21 h19 h18 h15 h14 h13 h3 h8 h10 h5 h12
  have h23 : p false 0 1 := Classical.byContradiction (fun t => c8800 h h22 h19 h18 t h15 h14 h13 h3 h7 h8 h5 h12)
  have h24 : ¬ p false 0 6 := fun t => c262 h t h23 h8 h5 h7 h10
  have h25 : ¬ p false 0 2 := fun t => c308 h t h23 h3 h10 h7 h5
  have h26 : ¬ p false 0 5 := fun t => c264 h t h23 h8 h5 h18 h10
  exact c1013 h h25 h22 h26 h24 h14 h15 h19 h13
theorem c8807 (_x9 : ¬ p false 1 4) (_x19 : ¬ p false 4 5) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x2 : ¬ p false 0 2) (_x6 : ¬ p false 0 6) (_x13 : ¬ p false 2 4) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c1014 h _x2 _x3 _x5 _x6 _x9 _x13 _x19 t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c1016 h _x2 _x3 _x5 _x6 _x9 _x13 t _x19)
  exact c744 h _x10 _x7 _x12 h1 h0 _x21
theorem c8808 (_x19 : ¬ p false 4 5) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x2 : ¬ p false 0 2) (_x6 : ¬ p false 0 6) (_x14 : p false 2 5) (_x13 : ¬ p false 2 4) (_x11 : p false 1 6) (_x17 : p false 3 5) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c8807 h t _x19 _x3 _x5 _x2 _x6 _x13 _x7 _x21 _x12 _x10)
  have h1 : ¬ p false 4 6 := fun t => c748 h h0 _x7 _x12 _x17 _x21 t
  have h2 : ¬ p false 3 4 := fun t => c834 h _x11 h0 t _x12 _x14 _x21
  exact c1012 h _x2 _x3 _x5 _x6 _x13 h2 _x19 h1
theorem c8809 (_x1 : p false 0 1) (_x14 : p false 2 5) (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x11 : p false 1 6) (_x17 : p false 3 5) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c262 h t _x1 _x7 _x12 _x17 _x21
  have h1 : ¬ p false 0 2 := fun t => c308 h t _x1 _x11 _x21 _x17 _x12
  have h2 : ¬ p false 0 5 := fun t => c264 h t _x1 _x7 _x12 _x18 _x21
  have h3 : ¬ p false 0 3 := fun t => c268 h t _x1 _x7 _x14 _x21 _x18
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c8808 h t h3 h2 h1 h0 _x14 _x13 _x11 _x17 _x7 _x21 _x12 _x10)
  have h5 : ¬ p false 1 4 := fun t => c752 h t _x7 _x12 _x18 _x21 h4
  have h6 : ¬ p false 3 4 := fun t => c742 h _x11 _x7 _x12 t h4 _x21
  have h7 : ¬ p false 4 6 := fun t => c750 h _x10 _x7 _x12 _x18 t h4
  exact c1015 h h1 h3 h2 h0 h5 _x13 h6 h7
theorem c8810 (_x5 : ¬ p false 0 5) (_x20 : ¬ p false 4 6) (_x16 : ¬ p false 3 4) (_x9 : ¬ p false 1 4) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x17 : p false 3 5) (_x7 : p false 1 2) (_x10 : p false 1 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c1020 h _x1 _x3 _x5 t _x9 _x13 _x16 _x20)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c1035 h _x1 t _x3 _x5 _x9 _x13 _x16 _x20)
  exact c314 h h0 h1 _x7 _x10 _x17 _x18
theorem c8811 (_x19 : p false 4 5) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x11 : p false 1 6) (_x17 : p false 3 5) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : ¬ p false 1 4 := fun t => c752 h t _x7 _x12 _x18 _x21 _x19
  have h1 : ¬ p false 3 4 := fun t => c742 h _x11 _x7 _x12 t _x19 _x21
  have h2 : ¬ p false 4 6 := fun t => c750 h _x10 _x7 _x12 _x18 t _x19
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c8810 h t h2 h1 h0 _x3 _x1 _x18 _x13 _x17 _x7 _x10)
  have h4 : ¬ p false 0 2 := fun t => c318 h h3 t _x7 _x11 _x18 _x17
  have h5 : ¬ p false 0 6 := fun t => c380 h t h3 _x17 _x12 _x7 _x11
  exact c1030 h _x1 h4 _x3 h5 h0 _x13 h1 h2
theorem c8812 (_x5 : p false 0 5) (_x16 : ¬ p false 3 4) (_x9 : ¬ p false 1 4) (_x19 : ¬ p false 4 5) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x11 : p false 1 6) (_x17 : p false 3 5) (_x7 : p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 0 2 := fun t => c318 h _x5 t _x7 _x11 _x18 _x17
  have h1 : ¬ p false 0 6 := fun t => c380 h t _x5 _x17 _x12 _x7 _x11
  exact c1031 h _x1 h0 _x3 h1 _x9 _x13 _x16 _x19
theorem c8813 (_x9 : ¬ p false 1 4) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x11 : p false 1 6) (_x17 : p false 3 5) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : ¬ p false 4 5 := fun t => c8811 h t _x3 _x1 _x18 _x13 _x11 _x17 _x7 _x21 _x12 _x10
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c8787 h _x1 _x3 h0 _x11 _x13 _x18 _x9 t _x17 _x7 _x12 _x10)
  have h2 : ¬ p false 3 4 := fun t => c744 h _x10 _x7 _x12 t h1 _x21
  have h3 : ¬ p false 0 5 := fun t => c8812 h t h2 _x9 h0 _x3 _x1 _x18 _x13 _x11 _x17 _x7 _x12
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c1036 h _x1 t _x3 h3 _x9 _x13 h2 h0)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c1021 h _x1 _x3 h3 t _x9 _x13 h2 h0)
  exact c314 h h5 h4 _x7 _x10 _x17 _x18
theorem c8814 (_x5 : ¬ p false 0 5) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x17 : p false 3 5) (_x7 : p false 1 2) (_x10 : p false 1 5) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c1032 h _x1 t _x3 _x5 _x13 _x16 _x19 _x20)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c1017 h _x1 _x3 _x5 t _x13 _x16 _x19 _x20)
  exact c314 h h1 h0 _x7 _x10 _x17 _x18
theorem c8815 (_x3 : ¬ p false 0 3) (_x14 : p false 2 5) (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x11 : p false 1 6) (_x17 : p false 3 5) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : ¬ p false 0 1 := fun t => c8809 h t _x14 _x18 _x13 _x11 _x17 _x7 _x21 _x12 _x10
  have h1 : ¬ p false 4 5 := fun t => c8811 h t _x3 h0 _x18 _x13 _x11 _x17 _x7 _x21 _x12 _x10
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c8813 h t _x3 h0 _x18 _x13 _x11 _x17 _x7 _x21 _x12 _x10)
  have h3 : ¬ p false 4 6 := fun t => c748 h h2 _x7 _x12 _x17 _x21 t
  have h4 : ¬ p false 3 4 := fun t => c834 h _x11 h2 t _x12 _x14 _x21
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c8814 h t h4 h3 h1 _x3 h0 _x18 _x13 _x17 _x7 _x10)
  have h6 : ¬ p false 0 2 := fun t => c318 h h5 t _x7 _x11 _x18 _x17
  have h7 : ¬ p false 0 6 := fun t => c380 h t h5 _x17 _x12 _x7 _x11
  exact c1027 h h0 h6 _x3 h7 _x13 h4 h1 h3
theorem c8816 (_x9 : p false 1 4) (_x19 : ¬ p false 4 5) (_x5 : ¬ p false 0 5) (_x2 : ¬ p false 0 2) (_x6 : ¬ p false 0 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x13 : ¬ p false 2 4) (_x11 : p false 1 6) (_x17 : p false 3 5) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 4 6 := fun t => c748 h _x9 _x7 _x12 _x17 _x21 t
  have h1 : ¬ p false 3 4 := fun t => c834 h _x11 _x9 t _x12 _x14 _x21
  exact c1022 h _x1 _x2 _x5 _x6 _x13 h1 _x19 h0
theorem c8817 (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x11 : p false 1 6) (_x17 : p false 3 5) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c8815 h t _x14 _x18 _x13 _x11 _x17 _x7 _x21 _x12 _x10)
  have h1 : ¬ p false 0 5 := fun t => c356 h t h0 _x12 _x7 _x11 _x21
  have h2 : ¬ p false 0 2 := fun t => c316 h h0 t _x7 _x10 _x21 _x18
  have h3 : ¬ p false 0 6 := fun t => c354 h t h0 _x12 _x7 _x10 _x21
  have h4 : ¬ p false 0 1 := fun t => c8809 h t _x14 _x18 _x13 _x11 _x17 _x7 _x21 _x12 _x10
  have h5 : ¬ p false 1 4 := fun t => c8816 h t _x19 h1 h2 h3 h4 _x14 _x13 _x11 _x17 _x7 _x21 _x12
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c8785 h h0 _x14 _x19 _x11 _x13 _x18 h5 t _x7 _x21 _x12 _x10)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c1026 h h4 h2 h1 h3 h5 _x13 t _x19)
  exact c744 h _x10 _x7 _x12 h7 h6 _x21
theorem c8818 (_x14 : p false 2 5) (_x18 : p false 3 6) (_x10 : p false 1 5) (_x13 : ¬ p false 2 4) (_x11 : p false 1 6) (_x17 : p false 3 5) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 0 1 := fun t => c8809 h t _x14 _x18 _x13 _x11 _x17 _x7 _x21 _x12 _x10
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c8815 h t _x14 _x18 _x13 _x11 _x17 _x7 _x21 _x12 _x10)
  have h2 : ¬ p false 0 6 := fun t => c354 h t h1 _x12 _x7 _x10 _x21
  have h3 : ¬ p false 0 2 := fun t => c316 h h1 t _x7 _x10 _x21 _x18
  have h4 : ¬ p false 0 5 := fun t => c356 h t h1 _x12 _x7 _x11 _x21
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c8817 h t _x14 _x18 _x13 _x11 _x17 _x7 _x21 _x12 _x10)
  have h6 : ¬ p false 1 4 := fun t => c752 h t _x7 _x12 _x18 _x21 h5
  have h7 : ¬ p false 3 4 := fun t => c742 h _x11 _x7 _x12 t h5 _x21
  have h8 : ¬ p false 4 6 := fun t => c750 h _x10 _x7 _x12 _x18 t h5
  exact c1025 h h0 h3 h4 h2 h6 _x13 h7 h8
theorem c8819 (_x39 : ¬ p true 3 6) (_x13 : ¬ p false 2 4) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x28 : ¬ p true 1 2) (_x37 : p true 3 4) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c8776 h t _x41 _x26 _x29)
  have h3 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : ¬ p false 2 5 := fun t => c8818 h t h9 h8 _x13 h0 h1 h2 h4 h6
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h12 : ¬ p true 0 1 := fun t => c39 h _x26 t _x29 _x37 _x34 h11
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c1249 h h12 _x28 h7 _x32 t h5 _x38 _x39)
  have h15 : ¬ p false 0 6 := fun t => c262 h t h13 h2 h6 h1 h4
  have h16 : ¬ p false 0 2 := fun t => c308 h t h13 h0 h4 h1 h6
  have h17 : ¬ p false 0 5 := fun t => c264 h t h13 h2 h6 h9 h4
  have h18 : ¬ p true 1 4 := fun t => c111 h _x26 h14 _x29 t _x34 h11
  have h19 : ¬ p true 2 6 := fun t => c689 h _x26 h14 _x37 _x41 t h11
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h22 : ¬ p false 4 6 := fun t => c748 h h20 h2 h6 h1 h4 t
  have h23 : ¬ p false 4 5 := fun t => c844 h h0 h20 t h1 h6 h21
  have h24 : ¬ p false 3 4 := fun t => c786 h h20 h2 h21 h4 h1 t
  have h25 : ¬ p false 0 3 := fun t => c272 h t h13 h2 h21 h4 h1
  exact c1012 h h16 h25 h17 h15 _x13 h24 h23 h22
theorem c8820 (_x27 : p true 0 6) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p true 3 5 := fun t => c5792 h h1 _x29 t _x23
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c8776 h t _x41 _x26 _x29)
  have h5 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c8796 h t _x27 _x23 _x41 _x26 _x29)
  have h10 : ¬ p true 1 2 := fun t => c191 h _x27 _x23 t _x29 h9 _x41
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c8803 h t _x27 _x23 _x41 _x26 _x29)
  have h12 : ¬ p true 1 6 := fun t => c215 h _x27 _x23 h11 h9 _x29 t
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p false 2 4 := fun t => c8806 h t _x27 _x23 _x41 _x26 _x29
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c8819 h t h14 h12 h11 h10 h9 h2 _x41 _x26 _x29)
  have h16 : ¬ p true 1 4 := fun t => c211 h _x27 _x23 h11 t _x29 h15
  have h17 : ¬ p true 0 1 := fun t => c165 h _x23 t _x29 h15 _x41 h11
  have h18 : ¬ p true 2 5 := fun t => c733 h _x27 _x26 t h11 h9 h15
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h20 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h17)
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c1347 h h17 h10 h16 h12 h18 h2 t h5)
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h23 : ¬ p false 0 6 := fun t => c262 h t h20 h4 h1 h3 h6
  have h24 : ¬ p false 0 2 := fun t => c308 h t h20 h13 h6 h3 h1
  have h25 : ¬ p false 0 3 := fun t => c306 h t h20 h13 h6 h22 h1
  have h26 : ¬ p true 2 6 := fun t => c659 h _x26 _x23 t h15 h9 h21
  have h27 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h26)
  have h28 : ¬ p false 0 5 := fun t => c298 h t h20 h13 h27 h1 h3
  have h29 : ¬ p false 4 5 := fun t => c844 h h13 h19 t h3 h1 h27
  exact c8808 h h29 h25 h28 h24 h23 h22 h14 h13 h3 h4 h6 h1 h8
theorem c8821 (_x13 : ¬ p false 2 4) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c8776 h t _x41 _x26 _x29)
  have h3 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : ¬ p true 0 6 := fun t => c8820 h t _x23 _x41 _x26 _x29
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : ¬ p false 0 3 := fun t => c354 h h8 t h1 h2 h6 h4
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p true 3 5 := fun t => c5792 h h1 _x29 t _x23
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h13 : ¬ p false 0 1 := fun t => c262 h h8 t h2 h1 h12 h4
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h16 : ¬ p true 3 6 := fun t => c165 h _x23 h14 _x29 t _x41 h15
  have h17 : ¬ p true 1 6 := fun t => c217 h h10 _x23 h15 _x41 t _x29
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : ¬ p false 2 5 := fun t => c8818 h t h18 h6 _x13 h19 h12 h2 h4 h1
  have h21 : ¬ p false 4 5 := fun t => c8811 h t h9 h13 h18 _x13 h19 h12 h2 h4 h1 h6
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c14 h h20 t)
  have h23 : p true 4 5 := Classical.byContradiction (fun t => c19 h h21 t)
  have h24 : ¬ p true 3 4 := fun t => c39 h _x26 h14 _x29 t h15 h22
  have h25 : ¬ p true 1 4 := fun t => c111 h _x26 h10 _x29 t h15 h22
  have h26 : ¬ p true 1 2 := fun t => c107 h _x26 h10 _x29 t h15 h23
  exact c1237 h h26 h25 h5 h17 h0 h24 h11 h16
theorem c8822 (_x11 : p false 1 6) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c8821 h t _x23 _x41 _x26 _x29)
  have h1 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c8776 h t _x41 _x26 _x29)
  have h4 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : ¬ p true 0 6 := fun t => c8820 h t _x23 _x41 _x26 _x29
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : ¬ p false 0 3 := fun t => c354 h h9 t h2 h3 h7 h5
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 3 5 := fun t => c5792 h h2 _x29 t _x23
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h14 : ¬ p false 1 4 := fun t => c826 h _x11 t h0 h2 h13 h5
  have h15 : ¬ p false 3 4 := fun t => c754 h _x11 h3 h0 t h13 h5
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h18 : ¬ p true 2 6 := fun t => c225 h h11 _x23 t _x41 h16 _x29
  have h19 : ¬ p true 2 4 := fun t => c111 h _x26 h11 _x29 h16 t _x35
  have h20 : ¬ p true 4 5 := fun t => c105 h h11 _x23 _x35 t h16 _x29
  have h21 : ¬ p true 1 2 := fun t => c123 h _x26 h11 h17 h16 t _x35
  exact c1537 h h21 h1 h19 h18 h6 h12 h20 h4
theorem c8823 (_x35 : p true 2 5) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : ¬ p true 0 6 := fun t => c8820 h t _x23 _x41 _x26 _x29
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c8776 h t _x41 _x26 _x29)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c8821 h t _x23 _x41 _x26 _x29)
  have h8 : ¬ p false 0 4 := fun t => c474 h h5 t h7 h6 h3 h1
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : ¬ p false 0 3 := fun t => c354 h h5 t h11 h6 h3 h1
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p true 3 5 := fun t => c5792 h h11 _x29 t _x23
  have h15 : ¬ p false 1 6 := fun t => c8822 h t _x35 _x23 _x41 _x26 _x29
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : ¬ p true 2 4 := fun t => c217 h h13 _x23 t _x41 h16 _x29
  have h18 : ¬ p true 2 6 := fun t => c353 h _x26 h13 _x29 h16 t _x35
  have h19 : ¬ p true 4 5 := fun t => c559 h _x26 h13 _x29 h16 _x41 t
  have h20 : ¬ p true 1 2 := fun t => c487 h _x26 h9 _x41 h16 t _x35
  exact c1537 h h20 h10 h17 h18 h2 h14 h19 h0
theorem c8824 (_x36 : p true 2 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : ¬ p true 0 6 := fun t => c8820 h t _x23 _x41 _x26 _x29
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c8776 h t _x41 _x26 _x29)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c8821 h t _x23 _x41 _x26 _x29)
  have h8 : ¬ p false 0 4 := fun t => c474 h h5 t h7 h6 h3 h1
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : ¬ p false 0 3 := fun t => c354 h h5 t h11 h6 h3 h1
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p true 3 5 := fun t => c5792 h h11 _x29 t _x23
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h16 : ¬ p false 0 1 := fun t => c262 h h5 t h6 h11 h15 h1
  have h17 : ¬ p true 3 4 := fun t => c219 h h9 _x23 _x36 _x32 _x29 t
  have h18 : ¬ p true 1 4 := fun t => c225 h h13 _x23 _x36 _x41 t _x29
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  exact c8795 h h16 h20 h7 h19 h15 _x41 _x26 _x29
theorem c8825 (_x32 : p true 1 6) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : ¬ p true 0 6 := fun t => c8820 h t _x23 _x41 _x26 _x29
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c8776 h t _x41 _x26 _x29)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c8821 h t _x23 _x41 _x26 _x29)
  have h8 : ¬ p false 0 4 := fun t => c474 h h5 t h7 h6 h3 h1
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : ¬ p false 0 3 := fun t => c354 h h5 t h11 h6 h3 h1
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p true 3 5 := fun t => c5792 h h11 _x29 t _x23
  have h15 : ¬ p true 2 4 := fun t => c217 h h13 _x23 t _x41 _x32 _x29
  have h16 : ¬ p true 4 5 := fun t => c559 h _x26 h13 _x29 _x32 _x41 t
  have h17 : ¬ p true 2 6 := fun t => c8824 h t _x32 _x23 _x41 _x26 _x29
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c1537 h t h10 h15 h17 h2 h14 h16 h0)
  have h19 : ¬ p true 3 6 := fun t => c193 h h9 _x23 h18 _x29 t _x41
  have h20 : ¬ p true 3 4 := fun t => c201 h h13 _x23 h18 _x32 _x41 t
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h20)
  exact c756 h h3 h6 h7 h22 h21 h1
theorem c8826 (_x23 : p true 0 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c8776 h t _x41 _x26 _x29)
  have h1 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : ¬ p true 3 5 := fun t => c5792 h h4 _x29 t _x23
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : ¬ p true 0 6 := fun t => c8820 h t _x23 _x41 _x26 _x29
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : ¬ p false 0 1 := fun t => c262 h h10 t h0 h4 h8 h2
  have h12 : ¬ p false 0 3 := fun t => c354 h h10 t h4 h0 h6 h2
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c8821 h t _x23 _x41 _x26 _x29)
  have h15 : ¬ p false 0 4 := fun t => c474 h h10 t h14 h0 h6 h2
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h17 : ¬ p true 2 5 := fun t => c8823 h t _x23 _x41 _x26 _x29
  have h18 : ¬ p true 1 6 := fun t => c8825 h t _x23 _x41 _x26 _x29
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : ¬ p false 0 2 := fun t => c326 h h10 t h4 h8 h6 h19
  have h21 : ¬ p false 4 6 := fun t => c854 h h19 h6 h8 h4 h14 t
  have h22 : ¬ p false 1 4 := fun t => c826 h h19 t h14 h4 h8 h2
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c6936 h h5 h9 h0 h20 h22 h21 h12 _x29 t h17 h18)
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h22 t)
  have h25 : ¬ p false 3 6 := fun t => c758 h h19 h0 h14 h23 h8 t
  have h26 : p true 3 6 := Classical.byContradiction (fun t => c18 h h25 t)
  have h27 : ¬ p true 2 4 := fun t => c165 h _x23 h13 _x29 h26 _x41 t
  have h28 : ¬ p true 4 5 := fun t => c511 h _x26 h13 _x29 h26 _x41 t
  exact c8791 h h16 h28 h24 h26 h27 _x23 h1 h3 h5 _x41 _x29
theorem c8827 (_x34 : ¬ p true 2 4) (_x38 : ¬ p true 3 5) (_x11 : p false 1 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c8826 h t _x41 _x26 _x29
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h7 : ¬ p false 0 1 := fun t => c308 h h5 t _x11 h3 h6 h1
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c8776 h t _x41 _x26 _x29)
  have h10 : ¬ p false 0 3 := fun t => c320 h t h5 h9 _x11 h3 h6
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h14 : ¬ p false 0 6 := fun t => c326 h t h5 h1 h6 h13 _x11
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h17 : ¬ p false 4 6 := fun t => c854 h _x11 h13 h6 h1 h16 t
  have h18 : ¬ p false 1 4 := fun t => c826 h _x11 t h16 h1 h6 h3
  have h19 : ¬ p false 3 4 := fun t => c754 h _x11 h9 h16 t h6 h3
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c16 h h19 t)
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c8737 h t _x34 h14 _x38 h6 h10 h11 h20 h4 _x41 _x26 _x29)
  have h23 : p true 4 5 := Classical.byContradiction (fun t => c6759 h _x41 h11 h22 h8 t h4 h12 h21 h20 h15 _x29)
  have h24 : ¬ p false 4 5 := fun t => c6805 h h8 t h23 h12 h4 h21 h20 h14 _x29
  have h25 : ¬ p true 3 6 := fun t => c619 h h15 _x26 h23 h20 _x29 t
  have h26 : ¬ p false 3 6 := fun t => c8800 h h10 h24 t h7 h19 h18 h17 _x11 h6 h9 h1 h13
  exact c18 h h26 h25
theorem c8828 (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x18 : p false 3 6) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x17 : p false 3 5) (_x11 : p false 1 6) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : ¬ p false 4 6 := fun t => c854 h _x11 _x10 _x17 _x12 _x13 t
  have h1 : ¬ p false 1 4 := fun t => c826 h _x11 t _x13 _x12 _x17 _x21
  have h2 : ¬ p false 3 4 := fun t => c754 h _x11 _x7 _x13 t _x17 _x21
  have h3 : ¬ p false 4 5 := fun t => c858 h _x11 _x10 t _x13 _x12 _x18
  exact c1018 h _x1 _x3 _x5 _x6 h1 h2 h3 h0
theorem c8829 (_x40 : p true 4 5) (_x38 : ¬ p true 3 5) (_x11 : p false 1 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c8776 h t _x41 _x26 _x29)
  have h1 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c8826 h t _x41 _x26 _x29
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h6 : ¬ p false 0 3 := fun t => c320 h t h4 h0 _x11 h2 h5
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : ¬ p false 0 6 := fun t => c326 h t h4 h11 h5 h9 _x11
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c8827 h t _x38 _x11 _x41 _x26 _x29)
  have h15 : ¬ p true 1 2 := fun t => c227 h h13 h7 _x29 t h14 _x41
  have h16 : ¬ p false 0 1 := fun t => c308 h h4 t _x11 h2 h5 h11
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1 h h16 t)
  have h18 : ¬ p true 1 6 := fun t => c559 h _x26 h7 _x29 t _x41 _x40
  have h19 : ¬ p true 3 6 := fun t => c511 h _x26 h17 _x29 t _x41 _x40
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h21 : ¬ p false 0 5 := fun t => c328 h t h4 h11 h20 _x11 h9
  have h22 : ¬ p false 2 4 := fun t => c8828 h t h21 h20 h16 h6 h12 h5 _x11 h0 h2 h11 h9
  have h23 : ¬ p true 3 4 := fun t => c8819 h h19 h22 h18 h14 h15 t _x38 _x41 _x26 _x29
  have h24 : ¬ p false 2 5 := fun t => c8818 h t h20 h9 h22 _x11 h5 h0 h2 h11
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c1237 h h15 t h8 h18 h10 h23 _x38 h19)
  have h26 : p true 2 5 := Classical.byContradiction (fun t => c14 h h24 t)
  exact c111 h _x26 h7 _x29 h25 h14 h26
theorem c8830 (_x38 : ¬ p true 3 5) (_x11 : p false 1 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c8826 h t _x41 _x26 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c8776 h t _x41 _x26 _x29)
  have h3 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h10 : ¬ p false 0 6 := fun t => c326 h t h1 h6 h9 h8 _x11
  have h11 : ¬ p false 0 3 := fun t => c320 h t h1 h2 _x11 h4 h9
  have h12 : ¬ p false 0 1 := fun t => c308 h h1 t _x11 h4 h9 h6
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h h12 t)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c8827 h t _x38 _x11 _x41 _x26 _x29)
  have h17 : ¬ p true 1 2 := fun t => c227 h h13 h14 _x29 t h16 _x41
  have h18 : ¬ p true 4 5 := fun t => c8829 h t _x38 _x11 _x41 _x26 _x29
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c1552 h h0 h17 h5 t h7 _x38 h18 h3)
  have h21 : ¬ p false 3 4 := fun t => c742 h _x11 h2 h6 t h19 h4
  have h22 : ¬ p true 3 4 := fun t => c159 h h13 h15 _x29 t h16 h20
  exact c16 h h21 h22
theorem c8831 (_x17 : p false 3 5) (_x11 : p false 1 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c8830 h t _x11 _x41 _x26 _x29)
  have h1 : ¬ p true 0 2 := fun t => c8826 h t _x41 _x26 _x29
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c8776 h t _x41 _x26 _x29)
  have h4 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : ¬ p false 0 6 := fun t => c326 h t h2 h7 _x17 h9 _x11
  have h11 : ¬ p false 0 1 := fun t => c308 h h2 t _x11 h5 _x17 h7
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h14 : ¬ p true 1 4 := fun t => c615 h h12 _x26 h0 _x29 t _x41
  have h15 : ¬ p true 4 5 := fun t => c507 h h12 h13 _x29 h0 t _x41
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h18 : ¬ p false 2 4 := fun t => c826 h _x11 h16 t h7 _x17 h5
  have h19 : ¬ p false 3 6 := fun t => c752 h h16 h3 h7 t h5 h17
  have h20 : ¬ p false 2 6 := fun t => c844 h _x11 h16 h17 _x17 h7 t
  have h21 : ¬ p false 0 4 := fun t => c88 h t h2 h7 _x17 h9 h16
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h24 : p true 2 6 := Classical.byContradiction (fun t => c15 h h20 t)
  have h25 : p true 0 4 := Classical.byContradiction (fun t => c4 h h21 t)
  exact c713 h _x26 h25 h22 h24 h23 h0
theorem c8832 (_x40 : ¬ p true 4 5) (_x17 : ¬ p false 3 5) (_x11 : p false 1 6) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x42 : ¬ p true 5 6) (_x10 : p false 1 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p false 2 4 := fun t => c446 h h0 _x2 t h2 _x10 _x11
  have h4 : ¬ p false 1 4 := fun t => c430 h h0 _x2 _x7 t h2 h1
  exact c7455 h _x40 _x42 h3 _x29 h4 _x17
theorem c8833 (_x34 : p true 2 4) (_x39 : ¬ p true 3 6) (_x27 : ¬ p true 0 6) (_x22 : p true 0 1) (_x32 : ¬ p true 1 6) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x38 : p true 3 5) (_x11 : p false 1 6) (_x23 : ¬ p true 0 2) (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : ¬ p true 1 2 := fun t => c29 h _x24 _x22 t _x34 _x40 _x38
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c1605 h _x23 h3 _x33 t _x27 _x32 _x39 _x42)
  have h5 : ¬ p true 0 4 := fun t => c43 h t _x22 _x29 _x38 h4 _x34
  have h6 : ¬ p true 1 4 := fun t => c49 h _x24 _x22 t _x34 h4 _x38
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  exact c208 h h7 h1 h2 h0 _x11 h8
theorem c8834 (_x22 : p true 0 1) (_x11 : p false 1 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c8776 h t _x41 _x26 _x29)
  have h3 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : ¬ p false 3 5 := fun t => c8831 h t _x11 _x41 _x26 _x29
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h7 t _x29)
  have h9 : ¬ p false 0 3 := fun t => c354 h h8 t h1 h2 h6 h4
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p true 0 2 := fun t => c8826 h t _x41 _x26 _x29
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c8832 h t h7 _x11 h12 h2 h3 h6 _x29)
  have h14 : ¬ p true 1 6 := fun t => c559 h _x26 h10 _x29 t _x41 h13
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c8830 h t _x11 _x41 _x26 _x29)
  have h16 : ¬ p true 0 6 := fun t => c507 h t _x22 _x29 h15 h13 _x41
  have h17 : ¬ p true 3 6 := fun t => c511 h _x26 _x22 _x29 t _x41 h13
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h19 : ¬ p true 2 4 := fun t => c8833 h t h17 h16 _x22 h14 h13 h10 h15 _x11 h11 h3 h0 _x29
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h19)
  have h21 : p true 1 2 := Classical.byContradiction (fun t => c1610 h h11 t h0 h19 h16 h14 h17 h3)
  have h22 : ¬ p false 1 4 := fun t => c828 h h6 t h20 h1 h18 h4
  exact c7932 h h21 _x29 h22 h7
theorem c8835 (_x9 : ¬ p false 1 4) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x8 : ¬ p false 1 3) (_x3 : ¬ p false 0 3) (_x17 : ¬ p false 3 5) (_x11 : p false 1 6) (_x2 : p false 0 2) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h2 : ¬ p false 0 4 := fun t => c8501 h _x21 _x17 h0 t _x2 h1 _x10 _x29
  have h3 : ¬ p false 4 5 := fun t => c428 h _x2 _x1 _x11 _x21 t h1
  have h4 : ¬ p false 4 6 := fun t => c416 h _x2 _x1 _x10 _x21 t h1
  exact c1624 h _x3 _x8 _x17 _x18 h2 _x9 h3 h4
theorem c8836 (_x11 : p false 1 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c8826 h t _x41 _x26 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c8776 h t _x41 _x26 _x29)
  have h3 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : ¬ p false 3 5 := fun t => c8831 h t _x11 _x41 _x26 _x29
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h9 t _x29)
  have h11 : ¬ p false 0 3 := fun t => c354 h h10 t h6 h2 h8 h4
  have h12 : ¬ p false 1 3 := fun t => c322 h h10 h1 h6 t h8 h4
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c8832 h t h9 _x11 h1 h2 h3 h8 _x29)
  have h15 : ¬ p true 0 1 := fun t => c8834 h t _x11 _x41 _x26 _x29
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h17 : ¬ p false 3 6 := fun t => c296 h h1 h16 h8 h4 t h6
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c8835 h t h17 h16 h12 h11 h9 _x11 h1 h4 h8 _x29)
  have h20 : ¬ p false 2 4 := fun t => c442 h h10 h1 t h19 h8 h4
  have h21 : ¬ p false 4 5 := fun t => c430 h h10 h1 h2 h19 t h4
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h23 : ¬ p true 2 5 := fun t => c703 h _x26 h13 h18 _x41 h22 t
  have h24 : ¬ p true 2 6 := fun t => c699 h _x26 h13 h18 t h22 h14
  have h25 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h23)
  have h26 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h24)
  have h27 : ¬ p false 0 4 := fun t => c470 h h10 t h19 h8 h25 h26
  have h28 : ¬ p false 4 6 := fun t => c404 h h1 h16 h19 t h4 h25
  exact c8537 h h17 h27 h20 h28 h21 h25 h9 h10 h16 h4 h11
theorem c8837 (_x17 : ¬ p false 3 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 6 := fun t => c8836 h t _x41 _x26 _x29
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h2 : ¬ p true 0 2 := fun t => c8826 h t _x41 _x26 _x29
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c8776 h t _x41 _x26 _x29)
  have h5 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h13 : ¬ p true 0 4 := fun t => c607 h _x26 t _x41 h1 _x29 h11
  have h14 : ¬ p false 0 3 := fun t => c354 h h12 t h8 h4 h10 h6
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h17 : ¬ p false 2 4 := fun t => c8501 h h6 _x17 h12 h15 h3 t h10 _x29
  have h18 : ¬ p true 4 5 := fun t => c559 h _x26 h16 _x29 h1 _x41 t
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c7455 h h18 h5 h17 _x29 t _x17)
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  exact c430 h h12 h3 h4 h19 h20 h6
theorem c8838 (_x24 : p true 0 3) (_x34 : p true 2 4) (_x9 : p false 1 4) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 6 := fun t => c8836 h t _x41 _x26 _x29
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h2 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c8837 h t _x41 _x26 _x29)
  have h7 : ¬ p true 0 2 := fun t => c8826 h t _x41 _x26 _x29
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p false 0 4 := fun t => c88 h t h8 h5 h6 h3 _x9
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p true 3 5 := fun t => c607 h _x26 h10 _x41 h1 _x29 t
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c8776 h t _x41 _x26 _x29)
  have h13 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p true 4 5 := fun t => c559 h _x26 _x24 _x29 h1 _x41 t
  have h16 : ¬ p true 2 6 := fun t => c233 h h10 _x24 _x29 h1 t _x34
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c1552 h h7 t h4 h16 h2 h11 h15 h13)
  have h19 : ¬ p false 0 6 := fun t => c430 h t h8 h12 _x9 h17 h14
  have h20 : ¬ p true 0 6 := fun t => c227 h t _x24 _x29 h18 _x34 _x41
  exact c6 h h19 h20
theorem c8839 (_x34 : p true 2 4) (_x9 : p false 1 4) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 6 := fun t => c8836 h t _x41 _x26 _x29
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h2 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c8837 h t _x41 _x26 _x29)
  have h7 : ¬ p true 0 2 := fun t => c8826 h t _x41 _x26 _x29
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p false 0 4 := fun t => c88 h t h8 h5 h6 h3 _x9
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p true 3 5 := fun t => c607 h _x26 h10 _x41 h1 _x29 t
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c8776 h t _x41 _x26 _x29)
  have h13 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p true 0 3 := fun t => c8838 h t _x34 _x9 _x41 _x26 _x29
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : ¬ p false 0 6 := fun t => c354 h t h16 h5 h12 h3 h14
  have h18 : ¬ p false 3 6 := fun t => c316 h h16 h8 h12 h3 h14 t
  have h19 : ¬ p false 4 5 := fun t => c76 h h16 h8 h12 _x9 t h6
  have h20 : p true 0 6 := Classical.byContradiction (fun t => c6 h h17 t)
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c19 h h19 t)
  have h23 : ¬ p true 1 4 := fun t => c619 h h20 _x26 h22 t _x29 h21
  have h24 : ¬ p true 1 2 := fun t => c255 h h20 h10 _x34 t _x29 h21
  have h25 : ¬ p true 0 1 := fun t => c511 h _x26 t _x29 h21 _x41 h22
  have h26 : ¬ p true 3 4 := fun t => c621 h h20 _x26 h22 t _x29 h1
  exact c1261 h h25 h24 h23 h2 h15 h4 h26 h11
theorem c8840 (_x9 : p false 1 4) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c8837 h t _x41 _x26 _x29)
  have h1 : ¬ p false 1 6 := fun t => c8836 h t _x41 _x26 _x29
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h3 : ¬ p true 0 2 := fun t => c8826 h t _x41 _x26 _x29
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h6 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c88 h t h4 h7 h0 h9 _x9
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : ¬ p true 3 5 := fun t => c607 h _x26 h11 _x41 h2 _x29 t
  have h13 : ¬ p true 2 4 := fun t => c8839 h t _x9 _x41 _x26 _x29
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : ¬ p false 0 3 := fun t => c92 h t h4 h14 _x9 h9 h0
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h17 : ¬ p true 4 5 := fun t => c559 h _x26 h16 _x29 h2 _x41 t
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c1557 h h3 t h6 h13 h8 h12 h17 h5)
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c1542 h h3 h6 h13 t h8 h12 h17 h5)
  exact c229 h h11 h16 _x29 h18 h19 _x41
theorem c8841 (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x23 : ¬ p true 0 2) (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c1557 h _x23 t _x33 _x34 _x31 _x38 _x40 _x42)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c1542 h _x23 _x33 _x34 t _x31 _x38 _x40 _x42)
  exact c229 h _x25 _x24 _x29 h0 h1 _x41
theorem c8842 (_x25 : p true 0 4) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x17 : p false 3 5) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x7 : p false 1 2) (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c8841 h t _x25 _x38 _x40 _x24 _x23 _x42 _x33 _x31 _x41 _x29)
  have h3 : ¬ p true 2 6 := fun t => c233 h _x25 _x24 _x29 _x32 t h2
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c1552 h _x23 t _x33 h3 _x31 _x38 _x40 _x42)
  have h5 : ¬ p true 0 6 := fun t => c227 h t _x24 _x29 h4 h2 _x41
  have h6 : ¬ p true 3 6 := fun t => c247 h _x25 _x24 t _x32 h4 h2
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  exact c314 h h7 h0 _x7 h1 _x17 h8
theorem c8843 (_x4 : p false 0 4) (_x40 : ¬ p true 4 5) (_x13 : p false 2 4) (_x17 : p false 3 5) (_x23 : ¬ p true 0 2) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x31 : ¬ p true 1 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : ¬ p false 0 6 := fun t => c706 h t _x4 _x13 _x12 _x17 _x21
  have h3 : ¬ p false 3 4 := fun t => c78 h _x4 h0 _x7 h1 _x17 t
  have h4 : ¬ p true 3 4 := fun t => c8489 h _x7 _x21 _x40 h2 _x4 _x23 t _x13 _x31 _x29
  exact c16 h h3 h4
theorem c8844 (_x24 : p true 0 3) (_x13 : p false 2 4) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c8837 h t _x41 _x26 _x29)
  have h1 : ¬ p false 1 6 := fun t => c8836 h t _x41 _x26 _x29
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h3 : ¬ p true 0 2 := fun t => c8826 h t _x41 _x26 _x29
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c8776 h t _x41 _x26 _x29)
  have h5 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h10 : ¬ p true 4 5 := fun t => c559 h _x26 _x24 _x29 h2 _x41 t
  have h11 : ¬ p false 0 4 := fun t => c8843 h t h10 _x13 h0 h3 h4 h6 h8 h9 _x29
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p true 3 5 := fun t => c607 h _x26 h12 _x41 h2 _x29 t
  exact c8842 h h12 h13 h10 _x24 h0 h2 h3 h4 h5 h7 h9 _x41 _x29
theorem c8845 (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x29 : p true 1 3) (_x31 : ¬ p true 1 5) (_x30 : p true 1 4) (_x23 : ¬ p true 0 2) (_x6 : ¬ p false 0 6) (_x40 : ¬ p true 4 5) : False := by
  have h0 : ¬ p true 3 4 := fun t => c6794 h _x40 _x23 _x31 _x19 _x16 t _x30 _x6 _x29
  exact c16 h _x16 h0
theorem c8846 (_x3 : p false 0 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c8840 h t _x41 _x26 _x29
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : ¬ p true 0 2 := fun t => c8826 h t _x41 _x26 _x29
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c8776 h t _x41 _x26 _x29)
  have h5 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h11 : ¬ p false 0 6 := fun t => c354 h t _x3 h8 h4 h10 h6
  have h12 : ¬ p false 3 6 := fun t => c316 h _x3 h3 h4 h10 h6 t
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h15 : ¬ p true 4 5 := fun t => c619 h h13 _x26 t h1 _x29 h14
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : ¬ p false 3 4 := fun t => c80 h _x3 h3 h4 h10 h16 t
  exact c8845 h h16 h17 _x29 h9 h1 h2 h11 h15
theorem c8847 (_x27 : p true 0 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 3 := fun t => c8846 h t _x41 _x26 _x29
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : ¬ p false 2 4 := fun t => c8844 h h1 t _x41 _x26 _x29
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : ¬ p false 1 6 := fun t => c8836 h t _x41 _x26 _x29
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : ¬ p true 4 5 := fun t => c559 h _x26 h1 _x29 h5 _x41 t
  have h7 : ¬ p false 1 4 := fun t => c8840 h t _x41 _x26 _x29
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : ¬ p true 0 2 := fun t => c8826 h t _x41 _x26 _x29
  have h10 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h11 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h12 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h13 : ¬ p true 3 5 := fun t => c615 h _x27 _x26 t _x29 h8 _x41
  have h14 : ¬ p true 1 2 := fun t => c227 h _x27 h1 _x29 t h3 _x41
  have h15 : ¬ p true 2 6 := fun t => c231 h _x27 h1 _x29 h8 h3 t
  exact c1552 h h9 h14 h11 h15 h12 h13 h6 h10
theorem c8848 (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c8776 h t _x41 _x26 _x29)
  have h7 : ¬ p true 0 2 := fun t => c8826 h t _x41 _x26 _x29
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p false 1 6 := fun t => c8836 h t _x41 _x26 _x29
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c8837 h t _x41 _x26 _x29)
  have h12 : ¬ p false 1 4 := fun t => c8840 h t _x41 _x26 _x29
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : ¬ p false 0 3 := fun t => c8846 h t _x41 _x26 _x29
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : ¬ p true 4 5 := fun t => c559 h _x26 h15 _x29 h10 _x41 t
  have h17 : ¬ p false 2 4 := fun t => c8844 h h15 t _x41 _x26 _x29
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h19 : ¬ p true 0 6 := fun t => c8847 h t _x41 _x26 _x29
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h19)
  have h21 : ¬ p false 0 1 := fun t => c262 h h20 t h6 h3 h11 h5
  have h22 : ¬ p false 3 6 := fun t => c314 h h20 h8 h6 h1 h11 t
  have h23 : p true 0 1 := Classical.byContradiction (fun t => c1 h h21 t)
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h25 : ¬ p true 1 2 := fun t => c149 h h15 h23 t h18 _x41 h24
  have h26 : ¬ p true 2 6 := fun t => c169 h h15 h23 h13 h18 t h24
  have h27 : ¬ p true 3 5 := fun t => c523 h _x26 h23 h13 _x41 h24 t
  exact c1552 h h7 h25 h2 h26 h0 h27 h16 h4
theorem c8849 (_x12 : p false 2 3) (_x24 : p true 0 3) (_x30 : p true 1 4) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 1 2 := fun t => c434 h _x6 _x2 t _x10 _x19 h1
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : ¬ p false 3 5 := fun t => c626 h _x6 _x2 _x12 t _x19 h1
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h3 _x29 t h4)
  have h6 : ¬ p false 2 5 := fun t => c450 h _x6 _x2 t _x10 h5 h1
  have h7 : ¬ p false 1 3 := fun t => c202 h _x6 _x2 _x12 t h5 h1
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h9 : ¬ p true 2 4 := fun t => c111 h _x26 _x24 _x29 _x30 t h8
  have h10 : ¬ p true 3 4 := fun t => c123 h _x26 _x24 t _x30 h3 h8
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h13 : ¬ p false 5 6 := fun t => c442 h _x6 _x2 h11 h5 _x10 t
  have h14 : ¬ p false 1 6 := fun t => c446 h _x6 _x2 h11 _x19 _x10 t
  have h15 : ¬ p false 0 5 := fun t => c86 h t _x2 _x12 h12 h5 _x10
  have h16 : ¬ p false 0 1 := fun t => c68 h _x2 t _x10 _x19 h12 _x12
  exact c1330 h h16 h2 h7 h14 h15 h6 h4 h13
theorem c8850 (_x13 : p false 2 4) (_x12 : ¬ p false 2 3) (_x24 : p true 0 3) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 1 2 := fun t => c434 h _x6 _x2 t _x10 _x19 h2
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h5 : ¬ p false 1 6 := fun t => c446 h _x6 _x2 _x13 _x19 _x10 t
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : ¬ p true 5 6 := fun t => c357 h _x26 _x24 h0 h4 h6 t
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p false 1 4 := fun t => c442 h _x6 _x2 _x13 t _x10 h8
  have h10 : ¬ p false 0 1 := fun t => c416 h _x2 t _x10 h8 h2 _x13
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h4 _x29 h9 t)
  have h12 : ¬ p false 0 3 := fun t => c644 h t _x2 _x13 h2 h8 h11
  have h13 : ¬ p false 3 4 := fun t => c634 h _x6 _x2 _x13 t h11 h8
  have h14 : ¬ p false 3 6 := fun t => c638 h _x6 _x2 _x13 _x19 h11 t
  exact c1230 h h10 h3 h9 h5 h12 _x12 h13 h14
theorem c8851 (_x22 : p true 0 1) (_x11 : ¬ p false 1 6) (_x27 : ¬ p true 0 6) (_x16 : ¬ p false 3 4) (_x17 : p false 3 5) (_x35 : ¬ p true 2 5) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x30 : p true 1 4) (_x2 : p false 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : ¬ p true 3 5 := fun t => c47 h _x26 _x22 _x30 _x34 _x33 t
  have h6 : ¬ p true 2 6 := fun t => c181 h _x24 _x22 h0 t _x34 h1
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c1888 h _x31 _x35 h5 _x40 _x27 h6 t _x41)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h9 : ¬ p true 0 4 := fun t => c183 h t _x22 h0 h7 _x33 _x34
  have h10 : ¬ p false 0 4 := fun t => c6770 h h4 h8 _x11 t _x2 h2 h3 _x16 h1 _x30 _x17
  exact c4 h h10 h9
theorem c8852 (_x11 : ¬ p false 1 6) (_x27 : ¬ p true 0 6) (_x16 : ¬ p false 3 4) (_x17 : p false 3 5) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c111 h _x26 _x24 _x29 _x30 _x34 t
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h7 : ¬ p true 5 6 := fun t => c357 h _x26 _x24 _x33 _x28 h6 t
  have h8 : ¬ p true 0 1 := fun t => c8851 h t _x11 _x27 _x16 _x17 h0 _x34 _x33 _x24 _x30 h1 _x31 _x40 h4 _x26
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c1099 h h8 _x23 t _x27 _x31 h0 _x40 h7)
  have h11 : ¬ p false 2 6 := fun t => c412 h h1 h9 h2 h3 h5 t
  have h12 : ¬ p true 2 6 := fun t => c233 h h10 _x24 _x29 h6 t _x34
  exact c15 h h11 h12
theorem c8853 (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x27 : ¬ p true 0 6) (_x37 : p true 3 4) (_x35 : ¬ p true 2 5) (_x34 : p true 2 4) (_x24 : p true 0 3) (_x28 : p true 1 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  have h0 : ¬ p true 2 6 := fun t => c181 h _x24 _x22 _x32 t _x34 _x37
  have h1 : ¬ p true 3 6 := fun t => c247 h _x25 _x24 t _x32 _x28 _x34
  exact c1888 h _x31 _x35 _x38 _x40 _x27 h0 h1 _x41
theorem c8854 (_x27 : ¬ p true 0 6) (_x16 : ¬ p false 3 4) (_x17 : p false 3 5) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : ¬ p true 2 5 := fun t => c111 h _x26 _x24 _x29 _x30 _x34 t
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c8852 h t _x27 _x16 _x17 _x34 _x33 _x24 _x30 _x28 _x23 _x31 _x40 _x26 _x29)
  have h9 : ¬ p false 0 1 := fun t => c424 h h3 t h8 h7 h5 h2
  have h10 : ¬ p false 0 4 := fun t => c452 h t h3 h2 h4 h8 h7
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h13 : ¬ p true 3 5 := fun t => c47 h _x26 h11 _x30 _x34 _x33 t
  have h14 : ¬ p true 1 6 := fun t => c8853 h t h13 h12 h11 _x27 h0 h1 _x34 _x24 _x28 _x31 _x40 h6
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c1889 h _x31 h1 h13 _x40 _x27 h14 t h6)
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c1890 h _x31 h1 h13 _x40 _x27 h14 t h6)
  exact c249 h h12 _x24 h15 h16 _x28 _x30
theorem c8855 (_x24 : p true 0 3) (_x30 : p true 1 4) (_x6 : p false 0 6) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 1 2 := fun t => c434 h _x6 h0 t h1 h2 h4
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h5 t)
  have h7 : ¬ p false 2 3 := fun t => c8849 h t _x24 _x30 _x6 h0 h1 h2 _x26 _x29
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : ¬ p false 2 4 := fun t => c8850 h t h7 _x24 _x6 h0 h1 h2 _x26 _x29
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p true 2 5 := fun t => c111 h _x26 _x24 _x29 _x30 h10 t
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h13 : ¬ p false 1 4 := fun t => c450 h _x6 h0 h12 h1 t h4
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h6 _x29 h13 t)
  have h15 : ¬ p false 3 4 := fun t => c646 h _x6 h0 h12 h14 t h4
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c8854 h t h15 h14 h10 h8 _x24 _x30 h6 _x23 _x31 _x40 _x26 _x29)
  have h18 : ¬ p true 1 6 := fun t => c239 h h17 _x24 h8 h10 _x30 t
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : ¬ p false 0 1 := fun t => c424 h h0 t h19 h4 h2 h12
  have h21 : ¬ p false 0 4 := fun t => c452 h t h0 h12 h1 h19 h4
  have h22 : p true 0 1 := Classical.byContradiction (fun t => c1 h h20 t)
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c4 h h21 t)
  have h24 : ¬ p true 3 6 := fun t => c167 h h17 h22 _x30 h10 h8 t
  exact c6782 h h8 h24 _x24 h10 h23 h22 _x40 _x31 h16 _x30 h17 _x29
theorem c8856 (_x37 : p true 3 4) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x24 : ¬ p true 0 3) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p true 3 5 := fun t => c47 h _x26 _x22 _x30 _x34 _x33 t
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : ¬ p false 2 6 := fun t => c664 h h0 h1 t h3 _x19 h5
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : ¬ p true 5 6 := fun t => c277 h _x26 _x22 _x29 _x33 h7 t
  have h9 : ¬ p true 2 5 := fun t => c51 h _x26 _x22 _x30 _x37 _x33 t
  have h10 : ¬ p true 0 6 := fun t => c159 h t _x22 _x29 _x37 _x34 h7
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c1090 h _x23 _x24 t h10 _x31 h9 h4 h8)
  have h13 : ¬ p false 3 6 := fun t => c652 h h0 h1 h11 _x19 h3 t
  have h14 : ¬ p true 3 6 := fun t => c151 h h12 _x22 _x28 h7 t _x37
  exact c18 h h13 h14
theorem c8857 (_x1 : ¬ p false 0 1) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x24 : ¬ p true 0 3) (_x30 : p true 1 4) (_x6 : p false 0 6) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h4 : ¬ p false 1 3 := fun t => c554 h _x6 h3 t h2 _x19 h1
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h6 : ¬ p false 1 2 := fun t => c434 h _x6 h5 t h2 _x19 h1
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p true 3 5 := fun t => c47 h _x26 h8 _x30 _x34 _x33 t
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : ¬ p false 2 3 := fun t => c626 h _x6 h5 t h10 _x19 h1
  have h12 : ¬ p false 2 6 := fun t => c664 h h3 h5 t h1 _x19 h10
  have h13 : ¬ p false 1 4 := fun t => c570 h _x6 h3 h10 h2 t h1
  have h14 : ¬ p true 3 4 := fun t => c8856 h t h8 _x34 _x33 _x24 _x30 h7 _x23 _x31 _x19 _x26 _x29
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h16 : ¬ p false 2 5 := fun t => c646 h _x6 h5 t h10 h15 h1
  have h17 : ¬ p false 1 6 := fun t => c566 h _x6 h3 h15 _x19 h2 t
  exact c1177 h _x1 h4 h13 h17 h11 _x13 h16 h12
theorem c8858 (_x1 : p false 0 1) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x24 : ¬ p true 0 3) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 2 6 := fun t => c412 h h1 _x1 h2 h3 h5 t
  have h7 : ¬ p false 0 4 := fun t => c4875 h h6 t h0 h1 _x1
  have h8 : ¬ p false 3 6 := fun t => c532 h h0 _x1 h2 h3 h5 t
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h12 : ¬ p true 5 6 := fun t => c469 h _x26 h10 _x30 _x28 h9 t
  have h13 : ¬ p true 2 5 := fun t => c133 h _x26 h10 _x30 _x29 _x33 t
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c3776 h _x23 _x24 t _x31 _x40 _x30 h11 _x33 h12 h13 _x28)
  exact c163 h h10 h14 _x29 h11 h9 _x34
theorem c8859 (_x34 : p true 2 4) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x6 : p false 0 6) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c8855 h t _x30 _x6 _x23 _x31 _x40 _x26 _x29
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 1 2 := fun t => c434 h _x6 h2 t h3 h4 h6
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h h7 t)
  have h9 : ¬ p false 0 1 := fun t => c8858 h t _x34 _x33 h0 _x30 h8 _x23 _x31 _x40 _x26 _x29
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c8857 h h9 t _x34 _x33 h0 _x30 _x6 _x23 _x31 h4 _x26 _x29)
  have h12 : ¬ p true 3 5 := fun t => c47 h _x26 h10 _x30 _x34 _x33 t
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h14 : ¬ p false 5 6 := fun t => c644 h h1 h2 h11 h6 t h13
  have h15 : ¬ p false 3 6 := fun t => c638 h _x6 h2 h11 h4 h13 t
  have h16 : ¬ p false 2 5 := fun t => c690 h _x6 h1 h13 t h11 h6
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  exact c825 h _x30 _x29 h18 h17 h19 _x34
theorem c8860 (_x18 : p false 3 6) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 6 := fun t => c446 h _x6 _x2 _x13 _x19 _x10 t
  have h1 : ¬ p false 1 3 := fun t => c554 h _x6 _x3 t _x10 _x19 _x20
  have h2 : ¬ p false 1 2 := fun t => c434 h _x6 _x2 t _x10 _x19 _x20
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : ¬ p false 3 5 := fun t => c638 h _x6 _x2 _x13 _x19 t _x18
  have h5 : ¬ p false 2 5 := fun t => c652 h _x3 _x2 t _x19 _x20 _x18
  have h6 : ¬ p false 5 6 := fun t => c640 h _x3 _x2 _x13 _x19 t _x18
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h3 _x29 t h4)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c1330 h _x1 h2 h1 h0 t h5 h4 h6)
  exact c582 h h8 _x3 _x18 _x20 h7 _x10
theorem c8861 (_x14 : p false 2 5) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x20 : p false 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c450 h _x6 _x2 _x14 _x10 t _x20
  have h1 : ¬ p false 3 5 := fun t => c690 h _x6 _x3 t _x14 _x13 _x20
  exact c7932 h _x28 _x29 h0 h1
theorem c8862 (_x33 : p true 2 3) (_x30 : p true 1 4) (_x6 : p false 0 6) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c8855 h t _x30 _x6 _x23 _x31 _x40 _x26 _x29
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 1 2 := fun t => c434 h _x6 h2 t h3 h4 h6
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c8859 h t _x33 _x30 _x6 _x23 _x31 _x40 _x26 _x29
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p false 1 6 := fun t => c446 h _x6 h2 h10 h4 h3 t
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p false 2 5 := fun t => c8861 h t h10 h1 h8 _x6 h2 h3 h6 _x29
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h15 : ¬ p true 0 4 := fun t => c133 h _x26 t _x30 _x29 _x33 h14
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h17 : ¬ p false 0 1 := fun t => c4881 h h16 h1 t h2
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h h17 t)
  have h19 : ¬ p false 3 6 := fun t => c8860 h t h17 h10 h1 _x6 h2 h3 h4 h6 _x29
  have h20 : ¬ p true 3 6 := fun t => c303 h _x26 h18 h12 t _x33 h14
  exact c18 h h19 h20
theorem c8863 (_x13 : p false 2 4) (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x12 : p false 2 3) (_x8 : ¬ p false 1 3) (_x3 : p false 0 3) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c446 h _x6 _x2 _x13 _x19 _x10 t
  have h1 : ¬ p false 5 6 := fun t => c670 h _x6 _x3 _x12 _x13 _x19 t
  have h2 : ¬ p false 0 1 := fun t => c66 h _x3 t _x10 _x19 _x13 _x12
  have h3 : ¬ p false 0 5 := fun t => c118 h t _x3 _x12 _x13 _x9 _x10
  exact c1330 h h2 _x7 _x8 h0 h3 _x14 _x17 h1
theorem c8864 (_x30 : p true 1 4) (_x6 : p false 0 6) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 1 2 := fun t => c434 h _x6 h0 t h1 h2 h4
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h5 t)
  have h7 : ¬ p true 0 3 := fun t => c8855 h t _x30 _x6 _x23 _x31 _x40 _x26 _x29
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : ¬ p false 1 3 := fun t => c554 h _x6 h8 t h1 h2 h4
  have h10 : ¬ p true 2 3 := fun t => c8862 h t _x30 _x6 _x23 _x31 _x40 _x26 _x29
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : ¬ p false 3 5 := fun t => c626 h _x6 h0 h11 t h2 h4
  have h13 : ¬ p false 2 5 := fun t => c674 h _x6 h8 h11 t h2 h4
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h6 _x29 t h12)
  have h16 : ¬ p false 2 4 := fun t => c8863 h t h15 h13 h12 h11 h9 h8 h5 _x6 h0 h1 h2
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h18 : ¬ p true 0 4 := fun t => c135 h _x26 t h17 h6 _x29 h14
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h20 : ¬ p false 0 1 := fun t => c4881 h h19 h8 t h0
  have h21 : p true 0 1 := Classical.byContradiction (fun t => c1 h h20 t)
  have h22 : ¬ p true 3 4 := fun t => c27 h _x26 h21 h6 h17 t h14
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h22)
  have h24 : ¬ p false 1 6 := fun t => c206 h _x6 h0 h11 h23 h15 t
  have h25 : ¬ p false 5 6 := fun t => c8418 h h12 t h6 h8 h23 h1 _x29
  have h26 : ¬ p false 0 5 := fun t => c86 h t h0 h11 h23 h15 h1
  exact c1330 h h20 h5 h9 h24 h26 h13 h12 h25
theorem c8865 (_x3 : p false 0 3) (_x34 : p true 2 4) (_x9 : p false 1 4) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 2 5 := fun t => c450 h _x6 _x2 t _x10 _x9 h1
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : ¬ p false 1 2 := fun t => c434 h _x6 _x2 t _x10 _x19 h1
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h h4 t)
  have h6 : ¬ p false 1 3 := fun t => c554 h _x6 _x3 t _x10 _x19 h1
  have h7 : ¬ p false 3 5 := fun t => c570 h _x6 _x3 t _x10 _x9 h1
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : ¬ p true 0 4 := fun t => c135 h _x26 t _x34 h5 _x29 h8
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : ¬ p false 0 1 := fun t => c4881 h h10 _x3 t _x2
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h13 : ¬ p true 3 4 := fun t => c27 h _x26 h12 h5 _x34 t h8
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c566 h _x6 _x3 h14 _x19 _x10 t
  have h16 : ¬ p false 5 6 := fun t => c8418 h h7 t h5 _x3 h14 _x10 _x29
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c1330 h h11 h4 h6 h15 t h2 h7 h16)
  have h19 : ¬ p false 3 6 := fun t => c612 h _x6 h18 _x10 _x9 h14 t
  have h20 : ¬ p false 2 3 := fun t => c86 h h18 _x2 t h14 _x9 _x10
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  exact c303 h _x26 h12 h17 h21 h22 h3
theorem c8866 (_x21 : p false 5 6) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x10 : p false 1 5) : False := by
  have h0 : ¬ p false 2 4 := fun t => c442 h _x6 _x2 t _x9 _x10 _x21
  have h1 : ¬ p false 0 4 := fun t => c464 h t _x2 _x15 _x21 _x10 _x9
  exact c6900 h _x7 _x3 _x5 _x9 _x10 h0 _x21 _x14 h1 _x1 _x16
theorem c8867 (_x11 : ¬ p false 1 6) (_x1 : ¬ p false 0 1) (_x34 : p true 2 4) (_x9 : p false 1 4) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 2 5 := fun t => c450 h _x6 _x2 t _x10 _x9 h1
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p true 3 4 := fun t => c39 h _x26 h4 _x29 t _x34 h3
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c8865 h t _x34 _x9 _x6 _x2 _x10 _x19 _x26 _x29
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p false 1 2 := fun t => c434 h _x6 _x2 t _x10 _x19 h1
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h h9 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h12 : ¬ p true 2 6 := fun t => c353 h _x26 h8 _x29 h11 t h3
  have h13 : ¬ p true 3 6 := fun t => c367 h _x26 h8 t h11 h10 h3
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h16 : ¬ p false 0 5 := fun t => c462 h t _x2 h14 h1 _x9 _x10
  have h17 : ¬ p false 5 6 := fun t => c8866 h t h16 h14 h6 _x1 h7 h2 _x9 h9 _x6 _x2 _x10
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h19 : ¬ p true 0 4 := fun t => c477 h _x26 t _x34 h10 h11 h18
  have h20 : ¬ p true 2 3 := fun t => c307 h h8 h4 h11 h18 h3 t
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h23 : ¬ p false 1 3 := fun t => c602 h _x6 h21 _x19 _x10 t h15
  have h24 : ¬ p false 3 5 := fun t => c724 h _x6 h21 _x19 t h22 h14
  exact c1330 h _x1 h9 h23 _x11 h16 h2 h24 h17
theorem c8868 (_x15 : p false 2 6) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x11 : p false 1 6) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) : False := by
  have h0 : ¬ p false 0 5 := fun t => c458 h t _x2 _x15 _x11 _x9 _x19
  have h1 : ¬ p false 0 4 := fun t => c460 h t _x2 _x15 _x11 _x10 _x19
  exact c936 h _x1 _x3 h1 h0 _x7 _x12 _x13 _x14
theorem c8869 (_x1 : ¬ p false 0 1) (_x34 : p true 2 4) (_x30 : ¬ p true 1 4) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p false 0 3 := fun t => c8865 h t _x34 h1 _x6 _x2 _x10 h0 _x26 _x29
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 2 5 := fun t => c450 h _x6 _x2 t _x10 h1 h5
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : ¬ p false 1 2 := fun t => c434 h _x6 _x2 t _x10 h0 h5
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p true 3 4 := fun t => c39 h _x26 h10 _x29 t _x34 h7
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c8867 h t _x1 _x34 h1 _x6 _x2 _x10 h0 _x26 _x29)
  have h14 : ¬ p false 2 4 := fun t => c446 h _x6 _x2 t h0 _x10 h13
  have h15 : ¬ p false 2 3 := fun t => c206 h _x6 _x2 t h12 h1 h13
  have h16 : ¬ p false 2 6 := fun t => c8868 h t h15 h14 h13 _x1 h2 h6 h1 h8 _x2 _x10 h0
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : ¬ p true 5 6 := fun t => c349 h _x26 h3 _x29 h9 h17 t
  have h19 : ¬ p true 1 6 := fun t => c353 h _x26 h3 _x29 t h17 h7
  have h20 : ¬ p true 3 6 := fun t => c283 h _x26 h10 _x29 t h17 h7
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h20)
  have h22 : ¬ p false 0 5 := fun t => c612 h _x6 t _x10 h1 h12 h21
  have h23 : p false 0 4 := Classical.byContradiction (fun t => c932 h _x1 h2 t h22 h15 h14 h6 h16)
  have h24 : ¬ p false 3 5 := fun t => c598 h _x6 h23 h12 t _x10 h13
  have h25 : p true 3 5 := Classical.byContradiction (fun t => c17 h h24 t)
  have h26 : ¬ p true 0 4 := fun t => c135 h _x26 t _x34 h9 _x29 h25
  have h27 : ¬ p true 0 6 := fun t => c379 h t _x26 h25 _x29 h9 h17
  exact c1849 h h26 _x30 h11 _x40 h27 h19 h20 h18
theorem c8870 (_x16 : p false 3 4) (_x4 : p false 0 4) (_x13 : ¬ p false 2 4) (_x21 : p false 5 6) (_x15 : ¬ p false 2 6) (_x1 : p false 0 1) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 3 5 := fun t => c526 h _x6 _x1 _x10 t _x16 _x20
  have h1 : ¬ p false 3 6 := fun t => c530 h _x6 _x1 _x10 _x19 _x16 t
  exact c7391 h _x15 _x7 _x10 _x4 _x21 _x14 _x3 h1 _x13 _x6 h0
theorem c8871 (_x4 : p false 0 4) (_x13 : ¬ p false 2 4) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x15 : ¬ p false 2 6) (_x1 : p false 0 1) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 3 4 := fun t => c8870 h t _x4 _x13 _x21 _x15 _x1 _x3 _x14 _x7 _x6 _x10 _x19 _x20
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c5246 h t _x13 _x14 _x10 _x4 _x3 _x6 h0 _x15 _x9 _x7)
  have h2 : ¬ p false 3 6 := fun t => c602 h _x6 _x4 _x19 _x10 h1 t
  have h3 : ¬ p false 3 5 := fun t => c604 h _x6 _x4 _x19 t h1 _x11
  exact c7391 h _x15 _x7 _x10 _x4 _x21 _x14 _x3 h2 _x13 _x6 h3
theorem c8872 (_x34 : p true 2 4) (_x30 : ¬ p true 1 4) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p false 2 5 := fun t => c450 h _x6 _x2 t _x10 h2 h1
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p false 1 2 := fun t => c434 h _x6 _x2 t _x10 h5 h1
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h8 : ¬ p false 0 3 := fun t => c8865 h t _x34 h2 _x6 _x2 _x10 h5 _x26 _x29
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c8869 h t _x34 _x30 _x6 _x2 _x10 _x40 _x26 _x29)
  have h11 : ¬ p false 2 6 := fun t => c412 h _x2 h10 _x10 h5 h1 t
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c349 h _x26 h9 _x29 h7 h12 t
  have h14 : ¬ p true 1 6 := fun t => c353 h _x26 h9 _x29 t h12 h4
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h17 : ¬ p false 2 4 := fun t => c442 h _x6 _x2 t h2 _x10 h15
  have h18 : ¬ p false 0 4 := fun t => c8871 h t h17 h16 h15 h11 h10 h8 h3 h2 h6 _x6 _x10 h5 h1
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h20 : ¬ p true 3 5 := fun t => c135 h _x26 h19 _x34 h7 _x29 t
  have h21 : ¬ p true 3 4 := fun t => c139 h _x26 h19 t _x29 h7 h4
  have h22 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h20)
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h21)
  exact c514 h _x6 h10 h2 h23 h22 h15
theorem c8873 (_x24 : p true 0 3) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 6 := fun t => c446 h _x6 _x2 _x13 _x19 _x10 t
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h2 : ¬ p false 5 6 := fun t => c442 h _x6 _x2 _x13 _x9 _x10 t
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 2 5 := fun t => c450 h _x6 _x2 t _x10 _x9 h4
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : ¬ p false 1 2 := fun t => c434 h _x6 _x2 t _x10 _x19 h4
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c8850 h _x13 t _x24 _x6 _x2 _x10 _x19 _x26 _x29)
  have h9 : ¬ p true 2 6 := fun t => c353 h _x26 _x24 _x29 h1 t h6
  have h10 : ¬ p false 3 5 := fun t => c626 h _x6 _x2 h8 t _x19 h4
  have h11 : ¬ p false 1 3 := fun t => c202 h _x6 _x2 h8 t _x9 h4
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h13 : ¬ p false 0 1 := fun t => c412 h _x2 t _x10 _x19 h4 h12
  have h14 : ¬ p false 0 5 := fun t => c462 h t _x2 h12 h4 _x9 _x10
  exact c1330 h h13 h7 h11 h0 h14 h5 h10 h2
theorem c8874 (_x6 : p false 0 6) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 1 2 := fun t => c434 h _x6 h0 t h1 h2 h4
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h5 t)
  have h7 : ¬ p true 1 4 := fun t => c8864 h t _x6 _x23 _x31 _x40 _x26 _x29
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : ¬ p false 2 5 := fun t => c450 h _x6 h0 t h1 h8 h4
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h11 : ¬ p true 2 4 := fun t => c8872 h t h7 _x6 h0 h1 _x40 _x26 _x29
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p false 1 6 := fun t => c446 h _x6 h0 h12 h2 h1 t
  have h14 : ¬ p false 5 6 := fun t => c442 h _x6 h0 h12 h8 h1 t
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h17 : ¬ p true 0 3 := fun t => c8873 h t h12 h8 _x6 h0 h1 h2 _x26 _x29
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h19 : ¬ p false 1 3 := fun t => c554 h _x6 h18 t h1 h2 h4
  have h20 : ¬ p false 3 5 := fun t => c570 h _x6 h18 t h1 h8 h4
  have h21 : ¬ p false 2 3 := fun t => c8863 h h12 h8 h9 h20 t h19 h18 h5 _x6 h0 h1 h2
  have h22 : p true 3 5 := Classical.byContradiction (fun t => c17 h h20 t)
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h24 : ¬ p true 0 6 := fun t => c381 h t _x26 h22 h23 h6 h15
  have h25 : p true 0 1 := Classical.byContradiction (fun t => c1054 h t _x23 h17 h24 h7 h11 _x40 h3)
  have h26 : ¬ p true 2 6 := fun t => c299 h _x26 h25 h15 t h23 h22
  have h27 : ¬ p true 3 6 := fun t => c303 h _x26 h25 h15 t h23 h10
  have h28 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h26)
  have h29 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h27)
  have h30 : ¬ p false 0 1 := fun t => c3752 h h8 h29 h15 _x29 h16 h28 h10 h18 h0 t
  exact c8860 h h29 h30 h12 h18 _x6 h0 h1 h2 h4 _x29
theorem c8875 (_x3 : p false 0 3) (_x34 : ¬ p true 2 4) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p false 0 6 := fun t => c8874 h t _x23 _x31 _x40 _x26 _x29
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h1 _x29)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 1 3 := fun t => c96 h _x3 h4 h0 h6 h5 t
  have h10 : ¬ p false 1 4 := fun t => c92 h _x3 h4 h0 t h5 h2
  have h11 : ¬ p false 2 6 := fun t => c664 h _x3 h4 t h8 h6 h2
  have h12 : ¬ p false 5 6 := fun t => c644 h _x3 h4 h0 h8 t h2
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c8845 h h6 t _x29 _x31 h13 _x23 h1 _x40)
  have h17 : ¬ p false 0 1 := fun t => c64 h h4 t h5 h2 h16 h0
  have h18 : ¬ p false 1 2 := fun t => c80 h _x3 h4 t h5 h6 h16
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h h17 t)
  have h20 : p true 1 2 := Classical.byContradiction (fun t => c7 h h18 t)
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c1385 h h17 h18 h9 h10 h1 h11 t h12)
  have h22 : ¬ p true 2 3 := fun t => c277 h _x26 h19 _x29 t h14 h15
  have h23 : ¬ p true 0 3 := fun t => c349 h _x26 t _x29 h20 h14 h15
  have h24 : ¬ p true 0 4 := fun t => c469 h _x26 t h13 h20 h14 h15
  have h25 : ¬ p true 3 5 := fun t => c379 h h3 _x26 t _x29 h20 h14
  have h26 : ¬ p false 2 5 := fun t => c652 h _x3 h4 t h6 h8 h21
  have h27 : p true 3 6 := Classical.byContradiction (fun t => c1643 h h23 h22 h25 t h24 _x34 _x40 h7)
  have h28 : p true 2 5 := Classical.byContradiction (fun t => c14 h h26 t)
  exact c283 h _x26 h19 _x29 h27 h14 h28
theorem c8876 (_x15 : ¬ p false 2 6) (_x5 : ¬ p false 0 5) (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x6 : ¬ p false 0 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 3 6 := fun t => c375 h h1 _x26 h0 h2 _x29 t
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c924 h _x1 _x3 _x5 _x6 _x7 t _x14 _x15)
  have h8 : ¬ p true 1 6 := fun t => c353 h _x26 h5 _x29 t h6 h0
  have h9 : ¬ p false 1 6 := fun t => c858 h t _x10 _x19 _x13 h7 h4
  exact c11 h h9 h8
theorem c8877 (_x9 : ¬ p false 1 4) (_x8 : ¬ p false 1 3) (_x15 : p false 2 6) (_x5 : ¬ p false 0 5) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x6 : ¬ p false 0 6) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c8845 h h3 t _x29 _x31 h4 _x23 _x6 _x40)
  have h6 : ¬ p false 1 6 := fun t => c856 h t h2 h0 h5 _x13 _x15
  have h7 : ¬ p false 0 4 := fun t => c666 h t h1 _x15 _x21 h0 h5
  exact c865 h _x3 h7 _x5 _x6 _x7 _x8 _x9 h6
theorem c8878 (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p false 0 3 := fun t => c8875 h t _x34 _x23 _x31 _x40 _x26 _x29
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p false 0 6 := fun t => c8874 h t _x23 _x31 _x40 _x26 _x29
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h4 _x29)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p true 3 6 := fun t => c375 h h6 _x26 h0 h12 _x29 t
  have h14 : ¬ p true 5 6 := fun t => c347 h h6 h2 _x29 h12 h0 t
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : ¬ p false 0 5 := fun t => c642 h t h7 h3 h11 h15 h5
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c8876 h t h17 _x7 _x1 _x14 h1 h3 h4 h8 h9 _x26 _x29)
  have h19 : ¬ p false 1 3 := fun t => c818 h h8 t h15 h18 h3 h9
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c8877 h t h19 h18 h17 h16 _x7 h1 h3 h4 _x23 _x31 _x40 _x29)
  exact c832 h h8 h20 h3 h18 h15 h5
theorem c8879 (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p false 0 6 := fun t => c8874 h t _x23 _x31 _x40 _x26 _x29
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h2 _x29)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c8878 h t _x1 _x14 _x34 _x23 _x31 _x40 _x26 _x29)
  have h12 : ¬ p false 3 6 := fun t => c762 h h6 h11 h1 h9 t h3
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p true 2 6 := fun t => c283 h _x26 h10 _x29 h13 t h0
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h16 : ¬ p false 3 4 := fun t => c782 h h6 h11 h15 h9 t h3
  have h17 : ¬ p false 1 3 := fun t => c784 h t h11 h15 h9 h7 h3
  have h18 : ¬ p true 1 4 := fun t => c8845 h h7 h16 _x29 _x31 t _x23 h2 _x40
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h20 : ¬ p false 0 5 := fun t => c462 h t h5 h15 h9 h19 h6
  have h21 : ¬ p false 2 3 := fun t => c846 h h6 h19 h9 h15 t h3
  have h22 : p false 0 4 := Classical.byContradiction (fun t => c970 h _x1 t h20 h2 h17 h21 h16 h12)
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h24 : ¬ p false 5 6 := fun t => c436 h h22 h5 h11 h6 t h9
  have h25 : ¬ p true 5 6 := fun t => c275 h h4 h10 _x29 h23 h0 t
  exact c21 h h24 h25
theorem c8880 (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 3 := fun t => c8875 h t _x34 _x23 _x31 _x40 _x26 _x29
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p false 0 6 := fun t => c8874 h t _x23 _x31 _x40 _x26 _x29
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h3 _x29)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c8879 h t _x14 _x34 _x23 _x31 _x40 _x26 _x29)
  have h13 : ¬ p false 2 6 := fun t => c412 h h6 h12 h7 h8 h10 t
  have h14 : ¬ p false 1 3 := fun t => c44 h h6 h12 t h4 h8 h2
  have h15 : ¬ p false 3 4 := fun t => c64 h h6 h12 h7 h4 t h2
  have h16 : ¬ p false 5 6 := fun t => c416 h h6 h12 h7 t h10 h2
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h19 : ¬ p true 1 4 := fun t => c8845 h h8 h15 _x29 _x31 t _x23 h3 _x40
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h21 : ¬ p true 1 6 := fun t => c353 h _x26 h1 _x29 t h17 h11
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h23 : ¬ p true 1 2 := fun t => c347 h h5 h1 _x29 t h11 h20
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h25 : ¬ p false 2 3 := fun t => c56 h h6 h12 h22 h8 h4 t
  have h26 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h23)
  have h27 : ¬ p false 3 6 := fun t => c758 h h24 h26 h2 h8 h4 t
  have h28 : ¬ p false 0 5 := fun t => c448 h t h6 h2 h10 h24 h7
  have h29 : ¬ p false 0 4 := fun t => c4574 h h25 h15 h6 h24 h27 h9 h26 _x14 h14 _x34 h18 h28 t
  have h30 : p true 2 3 := Classical.byContradiction (fun t => c12 h h25 t)
  have h31 : p true 0 4 := Classical.byContradiction (fun t => c4 h h29 t)
  exact c717 h _x26 h31 h18 h30 h17 h20
theorem c8881 (_x1 : p false 0 1) (_x14 : p false 2 5) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x6 : ¬ p false 0 6) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x20 : p false 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p false 2 6 := fun t => c412 h h1 _x1 h2 h3 _x20 t
  have h5 : ¬ p false 1 3 := fun t => c44 h h1 _x1 t h0 h3 _x13
  have h6 : ¬ p false 3 4 := fun t => c64 h h1 _x1 h2 h0 t _x13
  have h7 : ¬ p false 5 6 := fun t => c416 h h1 _x1 h2 t _x20 _x13
  have h8 : ¬ p false 1 6 := fun t => c424 h h1 _x1 t _x20 h3 _x14
  have h9 : ¬ p true 1 4 := fun t => c8845 h h3 h6 _x29 _x31 t _x23 _x6 _x40
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c1735 h _x3 h5 t h6 _x6 h8 h4 h7)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  exact c56 h h1 _x1 h11 h3 h0 h10
theorem c8882 (_x42 : p true 5 6) (_x9 : p false 1 4) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x13 : p false 2 4) (_x17 : p false 3 5) (_x23 : ¬ p true 0 2) (_x10 : p false 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p true 1 2 := fun t => c349 h _x26 _x24 _x29 t _x36 _x42
  have h4 : ¬ p true 2 3 := fun t => c277 h _x26 _x22 _x29 t _x36 _x42
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h3)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h7 : ¬ p false 3 6 := fun t => c762 h _x10 h5 _x13 h2 t _x17
  have h8 : ¬ p false 0 4 := fun t => c88 h t h0 h6 _x17 _x10 _x9
  have h9 : ¬ p false 1 6 := fun t => c854 h t _x10 _x17 h6 _x13 h2
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h13 : ¬ p true 2 5 := fun t => c283 h _x26 _x22 _x29 h10 _x36 t
  have h14 : ¬ p true 1 4 := fun t => c589 h _x26 h11 t _x29 h10 _x42
  have h15 : ¬ p true 3 4 := fun t => c597 h _x26 h11 t _x29 h12 _x42
  exact c1507 h _x23 h3 h4 h13 h14 h15 _x40 h1
theorem c8883 (_x12 : p false 2 3) (_x30 : ¬ p true 1 4) (_x42 : ¬ p true 5 6) (_x9 : p false 1 4) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x31 : ¬ p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 0 4 := fun t => c628 h t _x2 _x12 _x17 h0 h4
  have h6 : ¬ p false 3 6 := fun t => c828 h h2 _x9 h1 _x12 t h0
  have h7 : ¬ p false 1 2 := fun t => c748 h _x9 t _x12 _x17 h0 h4
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h h7 t)
  have h11 : ¬ p true 2 5 := fun t => c283 h _x26 _x22 _x29 h9 _x36 t
  have h12 : ¬ p true 3 5 := fun t => c271 h _x26 _x22 h10 _x36 h9 t
  have h13 : ¬ p true 3 4 := fun t => c259 h _x27 h8 t _x29 h10 _x36
  exact c1787 h _x30 _x34 h13 h3 _x31 h11 h12 _x42
theorem c8884 (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x28 : p true 1 2) (_x30 : ¬ p true 1 4) (_x42 : ¬ p true 5 6) (_x36 : p true 2 6) (_x34 : ¬ p true 2 4) (_x27 : p true 0 6) (_x31 : ¬ p true 1 5) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c1787 h _x30 _x34 t _x41 _x31 _x35 _x38 _x42)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c1802 h t _x30 _x34 _x41 _x31 _x35 _x38 _x42)
  exact c259 h _x27 h1 h0 _x29 _x28 _x36
theorem c8885 (_x35 : p true 2 5) (_x21 : p false 5 6) (_x9 : p false 1 4) (_x36 : p true 2 6) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p true 1 6 := fun t => c353 h _x26 h1 _x29 t _x36 _x35
  have h6 : ¬ p true 3 6 := fun t => c283 h _x26 h0 _x29 t _x36 _x35
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h9 : ¬ p false 0 5 := fun t => c448 h t _x2 _x13 h4 h7 _x10
  exact c6833 h _x13 h9 h7 _x1 _x3 _x6 _x10 h4 h8 h2 _x9 _x21
theorem c8886 (_x28 : p true 1 2) (_x30 : ¬ p true 1 4) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) (_x36 : p true 2 6) (_x34 : ¬ p true 2 4) (_x27 : p true 0 6) (_x31 : ¬ p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : ¬ p true 3 5 := fun t => c379 h _x27 _x26 t _x29 _x28 _x36
  exact c8884 h _x35 h1 _x28 _x30 _x42 _x36 _x34 _x27 _x31 h0 _x29
theorem c8887 (_x30 : ¬ p true 1 4) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) (_x9 : p false 1 4) (_x36 : p true 2 6) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x31 : ¬ p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 2 3 := fun t => c8883 h t _x30 _x42 _x9 _x36 h1 _x34 h3 h4 _x2 _x31 _x26 _x29
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : ¬ p true 1 2 := fun t => c8886 h t _x30 _x35 _x42 _x36 _x34 h4 _x31 _x26 _x29
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c762 h h5 h11 h2 h7 t h3
  have h13 : ¬ p false 0 4 := fun t => c436 h t _x2 h11 h5 h0 h7
  have h14 : ¬ p false 1 3 := fun t => c764 h t h11 h2 h7 h0 h3
  have h15 : ¬ p false 0 5 := fun t => c432 h t _x2 h11 _x9 h7 h0
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c970 h _x1 h13 h15 _x6 h14 h8 t h12)
  have h18 : ¬ p false 1 6 := fun t => c754 h t h11 h2 h17 h3 h0
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h20 : ¬ p true 3 4 := fun t => c179 h h16 h1 h19 _x36 h9 t
  have h21 : ¬ p true 3 5 := fun t => c299 h _x26 h1 h19 _x36 h9 t
  exact c1787 h _x30 _x34 h20 h6 _x31 _x35 h21 _x42
theorem c8888 (_x7 : p false 1 2) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x9 : p false 1 4) (_x36 : p true 2 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x20 : p false 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c436 h t _x2 _x7 _x10 _x21 _x20
  have h1 : ¬ p false 2 3 := fun t => c748 h _x9 _x7 t _x17 _x21 _x20
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  exact c253 h _x27 h2 _x30 _x29 h3 _x36
theorem c8889 (_x9 : p false 1 4) (_x36 : p true 2 6) (_x34 : ¬ p true 2 4) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 0 6 := fun t => c8874 h t _x23 _x31 _x40 _x26 _x29
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p false 0 3 := fun t => c8875 h t _x34 _x23 _x31 _x40 _x26 _x29
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c8880 h t _x34 _x23 _x31 _x40 _x26 _x29)
  have h6 : ¬ p false 0 1 := fun t => c8881 h t h5 h4 h3 h2 _x23 _x31 _x40 h1 _x29
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h2 _x29)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h13 : ¬ p true 5 6 := fun t => c8882 h t _x9 _x36 h7 h8 h3 h9 _x23 h12 _x40 _x26 _x29
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p true 2 5 := fun t => c8885 h t h14 _x9 _x36 h6 h4 h3 h2 h11 h12 _x26 _x29
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c8887 h t h15 h13 _x9 _x36 h6 _x34 h2 h11 _x31 _x26 _x29)
  have h17 : ¬ p false 1 2 := fun t => c8888 h t h16 h14 _x9 _x36 h9 h10 h11 h12 h1 _x29
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c7 h h17 t)
  have h19 : ¬ p true 3 5 := fun t => c379 h h10 _x26 t _x29 h18 _x36
  have h20 : ¬ p true 3 4 := fun t => c243 h h10 h8 t h16 h18 _x36
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c1792 h t _x34 h20 h0 _x31 h15 h19 h13)
  have h22 : ¬ p true 2 3 := fun t => c253 h h10 h21 h16 _x29 t _x36
  have h23 : ¬ p true 3 6 := fun t => c249 h h21 h8 t _x36 h18 h16
  have h24 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h22)
  have h25 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h23)
  exact c828 h h12 _x9 h3 h24 h25 h14
theorem c8890 (_x28 : p true 1 2) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) (_x16 : p false 3 4) (_x9 : ¬ p false 1 4) (_x36 : p true 2 6) (_x3 : ¬ p false 0 3) (_x34 : ¬ p true 2 4) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p true 3 5 := fun t => c379 h _x27 _x26 t _x29 _x28 _x36
  have h8 : ¬ p true 3 4 := fun t => c243 h _x27 h2 t h1 _x28 _x36
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c1792 h t _x34 h8 h5 _x31 _x35 h7 _x42)
  have h10 : ¬ p true 2 3 := fun t => c253 h _x27 h9 h1 _x29 t _x36
  have h11 : ¬ p true 3 6 := fun t => c249 h h9 h2 t _x36 _x28 h1
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h14 : ¬ p false 0 4 := fun t => c628 h t _x2 h12 _x17 h0 h6
  have h15 : ¬ p false 1 6 := fun t => c858 h t h4 _x19 h3 h12 h13
  have h16 : ¬ p false 1 3 := fun t => c792 h h4 t h12 h3 h6 h0
  have h17 : ¬ p false 1 2 := fun t => c744 h h4 t h12 _x16 h6 h0
  have h18 : ¬ p false 0 5 := fun t => c630 h t _x2 h12 h13 h6 _x19
  exact c5129 h _x3 h15 _x19 h14 _x9 h16 _x16 h18 h0 h17 h12
theorem c8891 (_x7 : p false 1 2) (_x21 : p false 5 6) (_x16 : p false 3 4) (_x30 : p true 1 4) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x20 : p false 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c436 h t _x2 _x7 _x10 _x21 _x20
  have h1 : ¬ p false 2 3 := fun t => c744 h _x10 _x7 t _x16 _x20 _x21
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  exact c253 h _x27 h2 _x30 _x29 h3 _x36
theorem c8892 (_x35 : p true 2 5) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x24 : p true 0 3) (_x13 : p false 2 4) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c353 h _x26 _x24 _x29 t _x36 _x35
  have h1 : ¬ p true 3 6 := fun t => c283 h _x26 _x22 _x29 t _x36 _x35
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  exact c852 h h2 _x10 _x14 _x13 _x16 h3
theorem c8893 (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x16 : p false 3 4) (_x9 : ¬ p false 1 4) (_x36 : p true 2 6) (_x3 : ¬ p false 0 3) (_x34 : ¬ p true 2 4) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : ¬ p true 1 2 := fun t => c8890 h t _x35 _x42 _x16 _x9 _x36 _x3 _x34 _x17 _x27 _x2 _x31 _x19 _x26 _x29
  have h6 : ¬ p false 1 2 := fun t => c8891 h t h4 _x16 h0 _x36 _x27 _x2 h1 h3 _x29
  exact c7 h h6 h5
theorem c8894 (_x36 : p true 2 6) (_x34 : ¬ p true 2 4) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 0 6 := fun t => c8874 h t _x23 _x31 _x40 _x26 _x29
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p false 0 3 := fun t => c8875 h t _x34 _x23 _x31 _x40 _x26 _x29
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c8880 h t _x34 _x23 _x31 _x40 _x26 _x29)
  have h6 : ¬ p false 0 1 := fun t => c8881 h t h5 h4 h3 h2 _x23 _x31 _x40 h1 _x29
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h2 _x29)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h14 : ¬ p false 1 4 := fun t => c8889 h t _x36 _x34 _x23 _x31 _x40 _x26 _x29
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c8845 h h13 t _x29 _x31 h15 _x23 h2 _x40)
  have h17 : ¬ p true 2 5 := fun t => c8892 h t h16 _x36 h7 h5 h8 h3 h12 _x26 _x29
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c8893 h t h17 h16 h14 _x36 h4 _x34 h9 h10 h11 _x31 h13 _x26 _x29)
  have h19 : ¬ p true 1 2 := fun t => c349 h _x26 h8 _x29 t _x36 h18
  have h20 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h19)
  have h21 : ¬ p false 3 6 := fun t => c762 h h12 h20 h3 h1 t h9
  have h22 : ¬ p false 0 4 := fun t => c78 h t h11 h20 h12 h9 h16
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  have h24 : p true 0 4 := Classical.byContradiction (fun t => c4 h h22 t)
  exact c589 h _x26 h24 h15 _x29 h23 h18
theorem c8895 (_x9 : ¬ p false 1 4) (_x34 : ¬ p true 2 4) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c8894 h t _x34 _x23 _x31 _x40 _x26 _x29
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c8880 h t _x34 _x23 _x31 _x40 _x26 _x29)
  have h3 : ¬ p false 0 3 := fun t => c8875 h t _x34 _x23 _x31 _x40 _x26 _x29
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : ¬ p false 0 6 := fun t => c8874 h t _x23 _x31 _x40 _x26 _x29
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h6 _x29)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h12 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c8845 h h11 t _x29 _x31 h14 _x23 h6 _x40)
  have h16 : ¬ p false 1 3 := fun t => c808 h h10 t h15 h13 h1 h2
  have h17 : ¬ p false 1 6 := fun t => c856 h t h10 h7 h15 h5 h1
  have h18 : ¬ p false 1 2 := fun t => c782 h h10 t h1 h13 h15 h7
  have h19 : ¬ p false 0 5 := fun t => c662 h t h9 h1 h13 h15 h7
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h21 : p true 1 2 := Classical.byContradiction (fun t => c7 h h18 t)
  have h22 : ¬ p false 5 6 := fun t => c8877 h _x9 h16 h1 h19 t h18 h3 h5 h6 _x23 _x31 _x40 _x29
  have h23 : p false 0 4 := Classical.byContradiction (fun t => c865 h h3 t h19 h6 h18 h16 _x9 h17)
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h25 : ¬ p false 3 6 := fun t => c648 h h23 h9 h2 h7 t h13
  have h26 : ¬ p true 3 4 := fun t => c565 h _x26 h4 t h14 h20 h24
  have h27 : ¬ p true 2 5 := fun t => c347 h h8 h4 _x29 h21 t h24
  have h28 : ¬ p true 2 3 := fun t => c357 h _x26 h4 t h21 h20 h24
  have h29 : p true 3 6 := Classical.byContradiction (fun t => c18 h h25 t)
  have h30 : p true 0 4 := Classical.byContradiction (fun t => c1493 h _x23 h28 h27 h0 t h26 _x40 h12)
  exact c589 h _x26 h30 h14 _x29 h29 h24
theorem c8896 (_x30 : p true 1 4) (_x34 : ¬ p true 2 4) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c8894 h t _x34 _x23 _x31 _x40 _x26 _x29
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : ¬ p false 0 6 := fun t => c8874 h t _x23 _x31 _x40 _x26 _x29
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h2 _x29)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c8895 h t _x34 _x23 _x31 _x40 _x26 _x29)
  have h8 : ¬ p false 2 3 := fun t => c846 h h6 h7 h5 h1 t h3
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h11 : ¬ p false 3 6 := fun t => c832 h h6 h7 h10 h1 t h3
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p false 0 3 := fun t => c8875 h t _x34 _x23 _x31 _x40 _x26 _x29
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c8845 h h17 t _x29 _x31 _x30 _x23 h2 _x40)
  have h19 : ¬ p false 1 6 := fun t => c856 h t h6 h3 h18 h10 h1
  have h20 : ¬ p false 1 2 := fun t => c782 h h6 t h1 h5 h18 h3
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h22 : p true 1 2 := Classical.byContradiction (fun t => c7 h h20 t)
  have h23 : ¬ p true 5 6 := fun t => c357 h _x26 h14 h9 h22 h21 t
  have h24 : ¬ p true 0 4 := fun t => c251 h h15 t _x30 h22 h9 h12
  have h25 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h23)
  have h26 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h24)
  exact c464 h h26 h16 h1 h25 h6 h7
theorem c8897 (_x42 : ¬ p true 5 6) (_x30 : ¬ p true 1 4) (_x8 : ¬ p false 1 3) (_x9 : p false 1 4) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x31 : ¬ p true 1 5) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : ¬ p false 2 3 := fun t => c846 h h1 _x9 h0 _x15 t _x17
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p false 3 6 := fun t => c832 h h1 _x9 h4 _x15 t _x17
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : ¬ p false 0 5 := fun t => c462 h t _x2 _x15 h0 _x9 h1
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h11 : ¬ p false 0 4 := fun t => c464 h t _x2 _x15 h10 h1 _x9
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c970 h _x1 h11 h7 _x6 _x8 h2 t h5)
  have h14 : ¬ p false 1 6 := fun t => c856 h t h1 _x17 h13 h4 _x15
  have h15 : ¬ p false 1 2 := fun t => c782 h h1 t _x15 h0 h13 _x17
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c7 h h15 t)
  have h18 : ¬ p true 2 5 := fun t => c303 h _x26 h8 h16 h6 h3 t
  have h19 : ¬ p true 3 5 := fun t => c381 h h9 _x26 t h3 h17 h16
  have h20 : ¬ p true 3 4 := fun t => c261 h h9 h12 t h3 h17 h16
  exact c1787 h _x30 _x34 h20 _x41 _x31 h18 h19 _x42
theorem c8898 (_x34 : ¬ p true 2 4) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c8874 h t _x23 _x31 _x40 _x26 _x29
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h0 _x29)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : ¬ p false 0 3 := fun t => c8875 h t _x34 _x23 _x31 _x40 _x26 _x29
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c8880 h t _x34 _x23 _x31 _x40 _x26 _x29)
  have h10 : ¬ p false 0 1 := fun t => c8881 h t h9 h8 h7 h0 _x23 _x31 _x40 h6 _x29
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h12 : ¬ p true 2 6 := fun t => c8894 h t _x34 _x23 _x31 _x40 _x26 _x29
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c8895 h t _x34 _x23 _x31 _x40 _x26 _x29)
  have h15 : ¬ p false 3 6 := fun t => c832 h h4 h14 h7 h13 t h1
  have h16 : ¬ p false 0 5 := fun t => c462 h t h3 h13 h6 h14 h4
  have h17 : ¬ p false 2 3 := fun t => c846 h h4 h14 h6 h13 t h1
  have h18 : ¬ p false 1 3 := fun t => c812 h h14 t h1 h9 h13 h6
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h21 : ¬ p true 1 4 := fun t => c8896 h t _x34 _x23 _x31 _x40 _x26 _x29
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c8897 h t h21 h18 h14 h13 h10 _x34 h1 h0 h3 _x31 h5 _x26)
  have h23 : ¬ p true 1 2 := fun t => c265 h _x26 h11 t h20 h19 h22
  have h24 : ¬ p true 2 5 := fun t => c275 h h2 h11 _x29 h20 t h22
  have h25 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h23)
  have h26 : p true 3 4 := Classical.byContradiction (fun t => c1497 h _x23 h23 h24 h12 h21 t _x40 h5)
  have h27 : p true 0 4 := Classical.byContradiction (fun t => c1499 h _x23 h23 h24 h12 t h21 _x40 h5)
  have h28 : ¬ p false 3 4 := fun t => c782 h h4 h25 h13 h6 t h1
  have h29 : ¬ p true 1 6 := fun t => c597 h _x26 h27 h26 _x29 t h22
  have h30 : p false 0 4 := Classical.byContradiction (fun t => c970 h h10 t h16 h0 h18 h17 h28 h15)
  have h31 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h29)
  exact c452 h h30 h3 h9 h4 h31 h6
theorem c8899 (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x33 : p true 2 3) (_x9 : p false 1 4) (_x34 : p true 2 4) (_x17 : p false 3 5) (_x23 : ¬ p true 0 2) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c1499 h _x23 _x28 _x35 _x36 t _x30 _x40 _x41)
  have h4 : ¬ p false 3 6 := fun t => c768 h _x9 h2 h0 _x17 t h1
  have h5 : ¬ p true 3 6 := fun t => c709 h _x26 h3 _x34 _x33 t _x42
  exact c18 h h4 h5
theorem c8900 (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x9 : p false 1 4) (_x15 : p false 2 6) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c8874 h t _x23 _x31 _x40 _x26 _x29
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h0 _x29)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : ¬ p false 2 3 := fun t => c846 h h4 _x9 h3 _x15 t h1
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h9 : ¬ p false 0 3 := fun t => c664 h t h8 _x15 h3 h7 h1
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p false 0 1 := fun t => c412 h h8 t h4 h7 h3 _x15
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c8898 h t _x23 _x31 _x40 _x26 _x29)
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h15 : ¬ p true 2 6 := fun t => c277 h _x26 h12 _x29 h6 t _x42
  have h16 : ¬ p true 2 5 := fun t => c275 h h14 h12 _x29 h6 t _x42
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c8899 h t h16 h15 _x42 _x30 h6 _x9 h13 h1 _x23 _x40 h2 _x26)
  have h18 : ¬ p true 1 6 := fun t => c357 h _x26 h10 h6 h17 t _x42
  have h19 : ¬ p true 3 6 := fun t => c265 h _x26 h12 h17 h6 t _x42
  have h20 : ¬ p true 3 5 := fun t => c263 h h14 h12 h17 h6 t _x42
  exact c1887 h _x31 h16 h20 _x40 h18 h15 h19 h2
theorem c8901 (_x28 : p true 1 2) (_x30 : ¬ p true 1 4) (_x9 : p false 1 4) (_x15 : p false 2 6) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c8898 h t _x23 _x31 _x40 _x26 _x29)
  have h1 : ¬ p false 0 6 := fun t => c8874 h t _x23 _x31 _x40 _x26 _x29
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h1 _x29)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h6 : ¬ p false 2 3 := fun t => c846 h h5 _x9 h4 _x15 t h2
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h10 : ¬ p true 5 6 := fun t => c8900 h t _x30 _x9 _x15 _x23 _x31 _x40 _x26 _x29
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p false 0 4 := fun t => c464 h t h9 _x15 h11 h5 _x9
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : ¬ p true 1 6 := fun t => c257 h h8 h13 h0 h7 _x29 t
  have h15 : ¬ p false 0 5 := fun t => c462 h t h9 _x15 h4 _x9 h5
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h17 : ¬ p false 0 3 := fun t => c664 h t h9 _x15 h4 h16 h2
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h19 : ¬ p false 0 1 := fun t => c412 h h9 t h5 h16 h4 _x15
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c1 h h19 t)
  have h21 : ¬ p true 3 5 := fun t => c135 h _x26 h13 h0 _x28 _x29 t
  have h22 : ¬ p true 3 6 := fun t => c255 h h8 h13 h0 _x28 _x29 t
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h22)
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c6842 h h2 h1 h15 h17 h12 h6 t h10 _x31 h22 h3 _x30)
  have h25 : ¬ p false 3 4 := fun t => c840 h h5 _x9 t h23 _x15 h24
  have h26 : p true 3 4 := Classical.byContradiction (fun t => c16 h h25 t)
  have h27 : ¬ p true 2 5 := fun t => c39 h _x26 h20 _x29 h26 h0 t
  exact c6774 h _x28 h14 h18 h27 h21 h0 h20 _x40 _x31 h26 h8 _x29
theorem c8902 (_x30 : ¬ p true 1 4) (_x9 : p false 1 4) (_x15 : p false 2 6) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c8874 h t _x23 _x31 _x40 _x26 _x29
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h0 _x29)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : ¬ p false 2 3 := fun t => c846 h h4 _x9 h3 _x15 t h1
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h9 : ¬ p false 0 1 := fun t => c412 h h8 t h4 h7 h3 _x15
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c8898 h t _x23 _x31 _x40 _x26 _x29)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h12 : ¬ p true 5 6 := fun t => c8900 h t _x30 _x9 _x15 _x23 _x31 _x40 _x26 _x29
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 0 4 := fun t => c464 h t h8 _x15 h13 h4 _x9
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h16 : ¬ p true 1 6 := fun t => c257 h h11 h15 h10 h6 _x29 t
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p true 1 2 := fun t => c8901 h t _x30 _x9 _x15 _x23 _x31 _x40 _x26 _x29
  have h19 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h18)
  have h20 : ¬ p false 3 6 := fun t => c780 h _x9 h19 _x15 t h1 h7
  have h21 : ¬ p false 3 4 := fun t => c782 h h4 h19 _x15 h3 t h1
  have h22 : ¬ p false 1 3 := fun t => c784 h t h19 _x15 h3 h7 h1
  exact c8452 h h9 h0 h5 h22 _x9 h7 h20 h14 h21 _x15 h17
theorem c8903 (_x9 : p false 1 4) (_x15 : p false 2 6) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p false 0 6 := fun t => c8874 h t _x23 _x31 _x40 _x26 _x29
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h1 _x29)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 0 3 := fun t => c664 h t h3 _x15 h5 h0 h2
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h9 : ¬ p false 0 1 := fun t => c412 h h3 t h8 h0 h5 _x15
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c8898 h t _x23 _x31 _x40 _x26 _x29)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h13 : ¬ p false 2 3 := fun t => c846 h h8 _x9 h5 _x15 t h2
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c8902 h t _x9 _x15 _x23 _x31 _x40 _x26 _x29)
  have h16 : ¬ p true 2 5 := fun t => c111 h _x26 h7 _x29 h15 h11 t
  have h17 : ¬ p true 2 6 := fun t => c231 h h12 h7 _x29 h15 h11 t
  have h18 : ¬ p true 3 5 := fun t => c47 h _x26 h10 h15 h11 h14 t
  have h19 : ¬ p true 1 6 := fun t => c239 h h12 h7 h14 h11 h15 t
  have h20 : ¬ p true 3 6 := fun t => c167 h h12 h10 h15 h11 h14 t
  exact c1887 h _x31 h16 h18 _x40 h19 h17 h20 h4
theorem c8904 (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x35 : ¬ p true 2 5) (_x16 : p false 3 4) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : ¬ p false 2 3 := fun t => c850 h h3 h1 h0 t _x16 h2
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p true 3 5 := fun t => c47 h _x26 _x22 _x30 _x34 h5 t
  have h7 : ¬ p true 3 6 := fun t => c167 h _x27 _x22 _x30 _x34 h5 t
  exact c1887 h _x31 _x35 h6 _x40 _x32 _x36 h7 _x41
theorem c8905 (_x15 : p false 2 6) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c8898 h t _x23 _x31 _x40 _x26 _x29)
  have h1 : ¬ p false 0 6 := fun t => c8874 h t _x23 _x31 _x40 _x26 _x29
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h1 _x29)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 0 1 := fun t => c412 h h4 t h5 h6 h8 _x15
  have h10 : ¬ p false 0 3 := fun t => c664 h t h4 _x15 h8 h6 h2
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h13 : ¬ p false 1 4 := fun t => c8903 h t _x15 _x23 _x31 _x40 _x26 _x29
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c8845 h h6 t _x29 _x31 h14 _x23 h1 _x40)
  have h16 : ¬ p true 2 5 := fun t => c111 h _x26 h12 _x29 h14 h0 t
  have h17 : ¬ p true 2 6 := fun t => c231 h h3 h12 _x29 h14 h0 t
  have h18 : ¬ p false 1 2 := fun t => c782 h h5 t _x15 h8 h15 h2
  have h19 : ¬ p false 0 5 := fun t => c662 h t h4 _x15 h8 h15 h2
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h21 : p true 1 2 := Classical.byContradiction (fun t => c7 h h18 t)
  have h22 : ¬ p false 1 3 := fun t => c808 h h5 t h15 h8 _x15 h20
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c8904 h t h17 h16 h15 h14 h11 h0 h3 _x31 _x40 h7 _x26)
  have h24 : ¬ p true 3 4 := fun t => c245 h h3 h12 t h0 h21 h23
  have h25 : ¬ p true 2 3 := fun t => c239 h h3 h12 t h0 h14 h23
  have h26 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h25)
  have h27 : p true 0 4 := Classical.byContradiction (fun t => c1493 h _x23 h25 h16 h17 t h24 _x40 h7)
  have h28 : ¬ p false 1 6 := fun t => c860 h t h5 h6 h15 h26 _x15
  have h29 : ¬ p true 5 6 := fun t => c477 h _x26 h27 h0 h21 h23 t
  have h30 : ¬ p true 3 6 := fun t => c255 h h3 h27 h0 h21 _x29 t
  have h31 : p false 0 4 := Classical.byContradiction (fun t => c865 h h10 t h19 h1 h18 h22 h13 h28)
  have h32 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h29)
  have h33 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h30)
  exact c654 h h31 h4 h20 h32 h33 h15
theorem c8906 (_x35 : ¬ p true 2 5) (_x30 : p true 1 4) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c8874 h t _x23 _x31 _x40 _x26 _x29
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h2 : ¬ p false 2 6 := fun t => c8905 h t _x23 _x31 _x40 _x26 _x29
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c8845 h h5 t _x29 _x31 _x30 _x23 h0 _x40)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c8898 h t _x23 _x31 _x40 _x26 _x29)
  have h9 : ¬ p true 0 3 := fun t => c231 h h1 t _x29 _x30 h8 h3
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p false 1 2 := fun t => c80 h h10 h4 t h7 h5 h6
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h h11 t)
  have h13 : ¬ p true 3 5 := fun t => c379 h h1 _x26 t _x29 h12 h3
  have h14 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h17 : ¬ p false 3 6 := fun t => c652 h h10 h4 h16 h5 h15 t
  have h18 : ¬ p false 5 6 := fun t => c656 h h10 h4 h16 t h15 h6
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h21 : ¬ p true 0 4 := fun t => c255 h h1 t h8 h12 _x29 h19
  have h22 : ¬ p true 0 1 := fun t => c397 h _x26 t _x30 h8 h3 h20
  exact c1111 h h22 _x23 h9 h21 _x31 _x35 h13 _x40
theorem c8907 (_x30 : p true 1 4) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 6 := fun t => c8905 h t _x23 _x31 _x40 _x26 _x29
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c8898 h t _x23 _x31 _x40 _x26 _x29)
  have h3 : ¬ p false 0 6 := fun t => c8874 h t _x23 _x31 _x40 _x26 _x29
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h3 _x29)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c8845 h h8 t _x29 _x31 _x30 _x23 h3 _x40)
  have h12 : ¬ p true 0 3 := fun t => c231 h h5 t _x29 _x30 h2 h1
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p false 1 2 := fun t => c80 h h13 h6 t h7 h8 h11
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h h14 t)
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c8906 h t _x30 _x23 _x31 _x40 _x26 _x29)
  have h17 : ¬ p true 3 6 := fun t => c375 h h5 _x26 h16 h15 _x29 t
  have h18 : ¬ p true 1 6 := fun t => c497 h h5 _x26 h16 h2 _x30 t
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h21 : ¬ p false 2 5 := fun t => c652 h h13 h6 t h8 h10 h19
  have h22 : ¬ p false 0 1 := fun t => c532 h h13 t h7 h8 h10 h19
  have h23 : ¬ p false 0 4 := fun t => c572 h t h13 h4 h7 h20 h10
  have h24 : ¬ p false 0 5 := fun t => c568 h t h13 h11 h10 h20 h7
  have h25 : p false 2 4 := Classical.byContradiction (fun t => c918 h h22 h23 h24 h3 h14 t h21 h0)
  have h26 : p false 2 3 := Classical.byContradiction (fun t => c919 h h22 h23 h24 h3 h14 t h21 h0)
  exact c854 h h20 h7 h4 h26 h25 h10
theorem c8908 (_x3 : p false 0 3) (_x18 : p false 3 6) (_x11 : p false 1 6) (_x9 : p false 1 4) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 2 4 := fun t => c92 h _x3 _x2 t _x9 _x10 _x17
  have h1 : ¬ p false 1 2 := fun t => c76 h _x3 _x2 t _x9 _x19 _x17
  have h2 : ¬ p false 0 1 := fun t => c544 h _x3 t _x11 _x20 _x19 _x17
  have h3 : ¬ p false 0 4 := fun t => c572 h t _x3 _x17 _x10 _x11 _x20
  have h4 : ¬ p false 2 5 := fun t => c652 h _x3 _x2 t _x19 _x20 _x18
  have h5 : ¬ p false 0 5 := fun t => c582 h t _x3 _x18 _x20 _x9 _x10
  exact c918 h h2 h3 h5 _x6 h1 h0 h4 _x15
theorem c8909 (_x7 : ¬ p false 1 2) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x3 : ¬ p false 0 3) (_x18 : p false 3 6) (_x11 : p false 1 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x10 : p false 1 5) (_x19 : p false 4 5) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c929 h _x1 _x3 _x4 _x6 _x7 t _x14 _x15)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c928 h _x1 _x3 _x4 _x6 _x7 t _x14 _x15)
  exact c858 h _x11 _x10 _x19 h1 h0 _x18
theorem c8910 (_x4 : ¬ p false 0 4) (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x18 : p false 3 6) (_x11 : p false 1 6) (_x9 : p false 1 4) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c8908 h t _x18 _x11 _x9 _x15 _x17 _x6 _x2 _x10 _x19 _x20
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c8909 h t _x4 _x1 _x14 h0 _x18 _x11 _x15 _x6 _x10 _x19)
  have h2 : ¬ p false 0 5 := fun t => c74 h t _x2 h1 _x9 _x16 _x17
  have h3 : ¬ p false 2 4 := fun t => c758 h _x11 h1 t _x19 _x17 _x18
  have h4 : ¬ p false 2 3 := fun t => c746 h _x11 h1 t _x17 _x19 _x20
  exact c932 h _x1 h0 _x4 h2 h4 h3 _x14 _x15
theorem c8911 (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x18 : p false 3 6) (_x11 : p false 1 6) (_x9 : p false 1 4) (_x15 : ¬ p false 2 6) (_x34 : p true 2 4) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h1 : ¬ p false 0 3 := fun t => c8908 h t _x18 _x11 _x9 _x15 h0 _x6 _x2 _x10 _x19 _x20
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p true 3 4 := fun t => c159 h h3 h4 _x29 t _x34 h2
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c8910 h t h6 _x1 _x14 _x18 _x11 _x9 _x15 h0 _x6 _x2 _x10 _x19 _x20)
  have h8 : ¬ p false 1 2 := fun t => c78 h h7 _x2 t _x10 h0 h6
  have h9 : ¬ p false 0 5 := fun t => c592 h t h7 _x9 _x11 _x18 h0
  have h10 : ¬ p false 2 3 := fun t => c208 h h7 _x2 t _x18 _x11 _x9
  exact c924 h _x1 h1 h9 _x6 h8 h10 _x14 _x15
theorem c8912 (_x14 : ¬ p false 2 5) (_x18 : p false 3 6) (_x11 : p false 1 6) (_x9 : p false 1 4) (_x15 : ¬ p false 2 6) (_x34 : p true 2 4) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h1 : ¬ p false 0 3 := fun t => c8908 h t _x18 _x11 _x9 _x15 h0 _x6 _x2 _x10 _x19 _x20
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c8911 h t _x14 _x18 _x11 _x9 _x15 _x34 _x6 _x2 _x10 _x19 _x20 _x29)
  have h3 : ¬ p false 2 3 := fun t => c176 h _x2 h2 _x9 _x20 _x18 t
  have h4 : ¬ p false 0 4 := fun t => c540 h t h2 _x11 _x18 h0 _x19
  have h5 : ¬ p false 0 5 := fun t => c522 h t h2 _x9 _x20 _x18 h0
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c914 h h1 h4 h5 _x6 t h3 _x14 _x15)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c912 h h1 h4 h5 _x6 h3 t _x14 _x15)
  exact c758 h _x11 h6 h7 _x19 h0 _x18
theorem c8913 (_x18 : p false 3 6) (_x11 : p false 1 6) (_x9 : p false 1 4) (_x15 : ¬ p false 2 6) (_x34 : p true 2 4) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h1 : ¬ p false 0 3 := fun t => c8908 h t _x18 _x11 _x9 _x15 h0 _x6 _x2 _x10 _x19 _x20
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c8912 h t _x18 _x11 _x9 _x15 _x34 _x6 _x2 _x10 _x19 _x20 _x29)
  have h3 : ¬ p false 0 1 := fun t => c304 h _x2 t _x11 _x18 h0 h2
  have h4 : ¬ p false 1 2 := fun t => c768 h _x9 t h2 h0 _x18 _x20
  have h5 : ¬ p false 0 4 := fun t => c452 h t _x2 h2 _x10 _x11 _x20
  have h6 : ¬ p false 2 3 := fun t => c848 h _x10 _x9 _x20 _x18 t h2
  have h7 : ¬ p false 2 4 := fun t => c830 h _x11 _x9 t h2 h0 _x18
  exact c930 h h3 h1 h5 _x6 h4 h6 h7 _x15
theorem c8914 (_x14 : p false 2 5) (_x39 : p true 3 6) (_x11 : p false 1 6) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 1 := fun t => c424 h _x2 t _x11 _x20 _x19 _x14
  have h1 : ¬ p false 0 4 := fun t => c452 h t _x2 _x14 _x10 _x11 _x20
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h0 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  exact c163 h h3 h2 _x29 _x39 _x36 _x34
theorem c8915 (_x11 : p false 1 6) (_x9 : p false 1 4) (_x15 : ¬ p false 2 6) (_x34 : p true 2 4) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 3 6 := fun t => c8913 h t _x11 _x9 _x15 _x34 _x6 _x2 _x10 _x19 h4 _x29
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : ¬ p false 2 5 := fun t => c8914 h t h6 _x11 h0 _x34 _x2 _x10 _x19 h4 _x29
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : ¬ p true 1 2 := fun t => c375 h h2 _x26 h8 t _x29 h6
  have h10 : ¬ p true 0 1 := fun t => c283 h _x26 t _x29 h6 h0 h8
  have h11 : ¬ p true 3 4 := fun t => c733 h h2 _x26 h8 _x34 t h6
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h15 : ¬ p false 0 3 := fun t => c76 h t _x2 h12 _x9 _x19 h1
  have h16 : ¬ p false 0 5 := fun t => c74 h t _x2 h12 _x9 h14 h1
  have h17 : ¬ p false 0 4 := fun t => c78 h t _x2 h12 _x10 h1 h14
  have h18 : ¬ p false 2 3 := fun t => c746 h _x11 h12 t h1 _x19 h4
  have h19 : ¬ p false 2 4 := fun t => c64 h _x2 h13 _x10 h1 h14 t
  exact c912 h h15 h17 h16 _x6 h18 h19 h7 _x15
theorem c8916 (_x35 : p true 2 5) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x9 : p false 1 4) (_x36 : p true 2 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c353 h _x26 t _x29 _x32 _x36 _x35
  have h1 : ¬ p true 1 2 := fun t => c375 h _x27 _x26 _x35 t _x29 _x39
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  exact c76 h h2 _x2 h3 _x9 _x19 _x17
theorem c8917 (_x3 : p false 0 3) (_x39 : p true 3 6) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : ¬ p false 0 6 := fun t => c8874 h t _x23 _x31 _x40 _x26 _x29
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h2 _x29)
  have h5 : ¬ p false 2 6 := fun t => c8905 h t _x23 _x31 _x40 _x26 _x29
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : ¬ p true 1 4 := fun t => c8907 h t _x23 _x31 _x40 _x26 _x29
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c8898 h t _x23 _x31 _x40 _x26 _x29)
  have h11 : ¬ p false 1 6 := fun t => c8915 h t h8 h5 h10 h2 h1 h9 h0 _x26 _x29
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p true 2 5 := fun t => c8916 h t _x39 h12 h8 h6 h4 h3 h1 h0 _x26 _x29
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h15 : ¬ p false 1 2 := fun t => c76 h _x3 h1 t h8 h0 h4
  have h16 : ¬ p false 3 4 := fun t => c100 h _x3 h1 h14 h9 h8 t
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c7 h h15 t)
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h19 : ¬ p true 3 5 := fun t => c379 h h3 _x26 t _x29 h17 h6
  have h20 : ¬ p true 0 1 := fun t => c159 h h3 t _x29 h18 h10 h6
  have h21 : ¬ p true 0 3 := fun t => c245 h h3 t h18 h10 h17 h12
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c4482 h _x39 _x23 _x29 _x40 h21 _x31 h3 h13 h17 t h10 h18)
  exact c4346 h _x29 _x40 h12 h20 _x31 h17 h10 h18 h6 h19 h22 h3
theorem c8918 (_x28 : p true 1 2) (_x24 : p true 0 3) (_x35 : ¬ p true 2 5) (_x32 : p true 1 6) (_x30 : ¬ p true 1 4) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x31 : ¬ p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c233 h t _x24 _x29 _x32 _x36 _x34
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : ¬ p true 3 5 := fun t => c379 h _x27 _x26 t _x29 _x28 _x36
  have h3 : ¬ p true 3 4 := fun t => c245 h _x27 _x24 t _x34 _x28 _x32
  have h4 : ¬ p true 5 6 := fun t => c349 h _x26 _x24 _x29 _x28 _x36 t
  exact c1797 h h0 _x30 h3 h1 _x31 _x35 h2 h4
theorem c8919 (_x39 : p true 3 6) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : ¬ p false 0 6 := fun t => c8874 h t _x23 _x31 _x40 _x26 _x29
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c8898 h t _x23 _x31 _x40 _x26 _x29)
  have h5 : ¬ p false 2 6 := fun t => c8905 h t _x23 _x31 _x40 _x26 _x29
  have h6 : ¬ p true 1 4 := fun t => c8907 h t _x23 _x31 _x40 _x26 _x29
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : ¬ p false 1 6 := fun t => c8915 h t h7 h5 h4 h3 h2 h1 h0 _x26 _x29
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h3 _x29)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h13 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h15 : ¬ p true 2 5 := fun t => c8916 h t _x39 h9 h7 h10 h11 h12 h2 h0 _x26 _x29
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 0 3 := fun t => c8917 h t _x39 _x23 _x31 _x40 _x26 _x29
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h19 : ¬ p true 0 4 := fun t => c233 h t h18 _x29 h9 h10 h4
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  have h21 : ¬ p false 1 3 := fun t => c102 h h20 h2 h16 h11 t h7
  have h22 : ¬ p false 2 3 := fun t => c88 h h20 h2 t h11 h1 h7
  have h23 : ¬ p true 1 2 := fun t => c8918 h t h18 h15 h9 h6 h10 h4 h12 _x31 _x26 _x29
  have h24 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h23)
  have h25 : ¬ p false 3 4 := fun t => c78 h h20 h2 h24 h1 h11 t
  have h26 : ¬ p false 5 6 := fun t => c436 h h20 h2 h24 h1 t h14
  exact c1735 h h17 h21 h22 h25 h3 h8 h5 h26
end A5.SevenCert
