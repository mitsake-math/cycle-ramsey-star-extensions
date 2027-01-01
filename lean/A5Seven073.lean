import A5Seven072
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c15864 (_x24 : p true 0 3) (_x23 : ¬ p true 0 2) (_x40 : ¬ p true 4 5) (_x34 : ¬ p true 2 4) (_x41 : p true 4 6) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 1 5 := fun t => c557 h _x25 _x24 h0 t _x42 _x41
  have h4 : ¬ p true 2 6 := fun t => c229 h _x25 _x24 h0 h2 t _x41
  exact c1546 h _x23 _x33 _x34 h4 h1 h3 _x38 _x40
theorem c15865 (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c15852 h t _x13 _x1 _x27 _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 1 4 := fun t => c15821 h t _x13 _x1 _x27 _x7
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h2 h1 h3 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p true 3 5 := fun t => c587 h _x27 h0 h5 h1 t _x42
  have h11 : ¬ p false 4 6 := fun t => c15856 h t _x42 _x33 _x13 _x1 _x27 _x7
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15861 h t _x42 _x33 _x13 _x1 _x27 _x7)
  have h14 : ¬ p false 3 6 := fun t => c15863 h t h13 h12 _x42 _x33 h0 h3 _x13 h6 _x27 _x7
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 2 4 := fun t => c255 h _x27 h0 t h2 h1 h15
  have h17 : ¬ p true 4 5 := fun t => c513 h h0 h6 h1 h15 _x42 t
  have h18 : ¬ p true 0 2 := fun t => c193 h h0 t h2 h1 h15 h12
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h18)
  have h21 : ¬ p true 0 3 := fun t => c15864 h t h18 h17 h16 h12 h10 _x42 _x33 h0 _x7
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h21)
  have h23 : ¬ p false 0 6 := fun t => c694 h t h22 h4 h19 _x13 h13
  have h24 : ¬ p false 1 3 := fun t => c96 h h22 h20 _x13 h19 h7 t
  have h25 : p false 5 6 := Classical.byContradiction (fun t => c1383 h _x1 _x7 h24 h3 h23 h14 h11 t)
  have h26 : ¬ p false 3 4 := fun t => c684 h h9 h22 t _x13 h13 h25
  have h27 : p true 3 4 := Classical.byContradiction (fun t => c16 h h26 t)
  have h28 : p true 1 5 := Classical.byContradiction (fun t => c13066 h h23 h1 h18 h5 h26 t h17)
  exact c535 h h0 h6 h28 _x42 h15 h27
theorem c15866 (_x20 : p false 4 6) (_x18 : p false 3 6) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 0 4 := fun t => c708 h h2 t _x13 _x12 _x18 _x21
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h4 h0 _x9 t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h7 : ¬ p false 0 6 := fun t => c734 h t h2 h5 _x12 _x13 _x20
  have h8 : ¬ p false 1 6 := fun t => c854 h t h6 h5 _x12 _x13 _x20
  have h9 : ¬ p false 0 3 := fun t => c672 h h2 t _x12 _x13 _x20 _x21
  have h10 : ¬ p false 1 3 := fun t => c792 h h6 t _x12 _x13 _x20 _x21
  have h11 : ¬ p false 0 2 := fun t => c642 h h2 t _x13 _x20 _x18 h5
  exact c880 h h11 h9 h3 h7 _x7 h10 _x9 h8
theorem c15867 (_x35 : p true 2 5) (_x39 : ¬ p true 3 6) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 0 3 := fun t => c229 h _x25 t h0 h1 _x36 _x41
  have h3 : ¬ p true 3 4 := fun t => c259 h _x27 _x25 t h0 h1 _x36
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h5 : ¬ p true 1 5 := fun t => c471 h _x27 _x25 _x30 t _x35 _x36
  have h6 : ¬ p true 4 5 := fun t => c387 h _x27 _x22 h1 _x35 t _x41
  exact c1694 h h2 _x33 h3 _x39 h4 h5 h6 _x42
theorem c15868 (_x36 : p true 2 6) (_x41 : p true 4 6) (_x18 : p false 3 6) (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x13 : p false 2 4) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 3 4 := fun t => c259 h _x27 _x25 t h1 h4 _x36
  have h6 : ¬ p true 0 3 := fun t => c229 h _x25 t h1 h4 _x36 _x41
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h8 : ¬ p false 0 2 := fun t => c636 h h3 t _x13 h7 _x18 h0
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p true 3 6 := fun t => c223 h _x25 h9 _x36 t h1 _x30
  have h11 : ¬ p true 2 5 := fun t => c15867 h t h10 _x36 _x41 _x42 _x33 _x25 _x30 _x22 _x27 _x7
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c1693 h h6 _x33 h5 h10 h2 h11 t _x42)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c1695 h h6 _x33 h5 h10 h2 t h11 _x42)
  exact c483 h _x27 _x25 h12 h13 h4 _x36
theorem c15869 (_x23 : ¬ p true 0 2) (_x24 : p true 0 3) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 2 4 := fun t => c227 h _x27 _x24 h0 h1 t _x41
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c15847 h t _x36 _x23 _x24 _x42 _x33 _x41 _x27 _x7)
  have h5 : ¬ p true 1 5 := fun t => c571 h _x27 _x24 h4 t _x30 _x41
  have h6 : ¬ p true 4 5 := fun t => c507 h _x27 _x22 h0 h4 t _x41
  exact c1544 h _x23 _x33 h2 _x36 h3 h5 h6 _x42
theorem c15870 (_x16 : p false 3 4) (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x18 : p false 3 6) (_x21 : p false 5 6) (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h1 h0 _x9 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 1 3 := fun t => c804 h h3 t _x16 _x13 _x15 _x21
  have h7 : ¬ p false 1 6 := fun t => c856 h t h3 h2 _x16 _x13 _x15
  have h8 : ¬ p false 0 6 := fun t => c736 h t h5 h2 _x16 _x13 _x15
  have h9 : ¬ p false 0 3 := fun t => c684 h h5 t _x16 _x13 _x15 _x21
  have h10 : ¬ p false 0 2 := fun t => c636 h h5 t _x13 _x16 _x18 _x21
  exact c880 h h10 h9 _x4 h8 _x7 h6 _x9 h7
theorem c15871 (_x18 : p false 3 6) (_x33 : ¬ p true 2 3) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c15865 h t _x33 _x13 _x1 _x27 _x7
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c15852 h t _x13 _x1 _x27 _x7)
  have h4 : ¬ p false 1 4 := fun t => c15821 h t _x13 _x1 _x27 _x7
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h8
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p false 0 4 := fun t => c708 h h10 t _x13 h2 _x18 h1
  have h13 : ¬ p false 4 6 := fun t => c15866 h t _x18 h1 h2 h4 _x13 _x7
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : ¬ p true 2 6 := fun t => c15868 h t h14 _x18 h0 _x33 h3 h5 _x13 h6 _x27 _x7
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h17 : ¬ p false 3 4 := fun t => c15870 h t h16 h12 _x18 h1 h4 _x13 _x7
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h19 : ¬ p true 0 2 := fun t => c191 h _x27 t h11 h8 h18 h14
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h19)
  have h21 : ¬ p true 0 3 := fun t => c15869 h h19 t h15 h14 h0 _x33 h5 h6 _x27 _x7
  have h22 : ¬ p false 1 3 := fun t => c342 h h10 h20 h16 _x18 t h7
  have h23 : ¬ p false 1 6 := fun t => c328 h h10 h20 h2 _x18 t h7
  have h24 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h21)
  have h25 : p false 4 5 := Classical.byContradiction (fun t => c1278 h _x1 _x7 h22 h23 h12 h17 t h13)
  exact c6777 h _x18 _x1 h22 h13 h23 h24 h1 h12 h20 h7 h25 h17
theorem c15872 (_x41 : ¬ p true 4 6) (_x39 : p true 3 6) (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 2 4 := fun t => c255 h _x27 _x25 t h1 h0 _x39
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h1 h0 _x9 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h11 : ¬ p false 0 6 := fun t => c734 h t h9 h5 h4 _x13 h10
  have h12 : ¬ p false 1 6 := fun t => c854 h t h7 h5 h4 _x13 h10
  have h13 : ¬ p false 0 3 := fun t => c672 h h9 t h4 _x13 h10 h3
  have h14 : ¬ p false 1 3 := fun t => c792 h h7 t h4 _x13 h10 h3
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h17 : ¬ p true 2 6 := fun t => c249 h _x25 h16 _x39 t h1 h6
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h19 : ¬ p false 0 4 := fun t => c726 h h9 t h10 h18 h4 h5
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c880 h t h13 h19 h11 _x7 h14 _x9 h12)
  have h21 : ¬ p false 3 4 := fun t => c662 h h9 h20 h18 h10 t h5
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c16 h h21 t)
  have h23 : ¬ p true 0 2 := fun t => c199 h _x25 t h1 h15 _x39 h22
  have h24 : ¬ p true 1 5 := fun t => c15527 h h15 h22 _x25 _x39 _x27 t _x7
  have h25 : p true 3 5 := Classical.byContradiction (fun t => c1545 h h23 _x33 h2 h17 h8 h24 t _x42)
  have h26 : p true 4 5 := Classical.byContradiction (fun t => c1544 h h23 _x33 h2 h17 h8 h24 t _x42)
  exact c13201 h h6 _x27 _x22 h23 h4 h22 h25 _x41 h26 h9 h16
theorem c15873 (_x24 : p true 0 3) (_x23 : ¬ p true 0 2) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 2 6 := fun t => c229 h _x25 _x24 h0 h1 t _x41
  exact c15869 h _x23 _x24 h2 _x41 _x42 _x33 _x30 _x22 _x27 _x7
theorem c15874 (_x15 : ¬ p false 2 6) (_x33 : ¬ p true 2 3) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c15865 h t _x33 _x13 _x1 _x27 _x7
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p false 1 4 := fun t => c15821 h t _x13 _x1 _x27 _x7
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c15852 h t _x13 _x1 _x27 _x7)
  have h10 : ¬ p false 3 6 := fun t => c15871 h t _x33 _x13 _x1 _x27 _x7
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c15872 h t h11 h0 _x33 h9 h7 _x13 h6 _x27 _x7)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : ¬ p true 0 2 := fun t => c193 h h9 t h13 h2 h11 h12
  have h15 : ¬ p true 0 3 := fun t => c15873 h t h14 h12 h0 _x33 h9 h8 h6 _x27 _x7
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : ¬ p false 4 6 := fun t => c672 h h4 h16 h5 _x13 t h1
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h13 h2 h7 t)
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h22 : ¬ p true 3 4 := fun t => c259 h _x27 h9 t h2 h13 h21
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h22)
  have h24 : ¬ p false 0 6 := fun t => c634 h t h18 _x13 h23 h19 h1
  have h25 : ¬ p false 1 3 := fun t => c94 h h4 h18 _x13 h23 t h20
  exact c1386 h _x1 _x7 h25 h7 h24 _x15 h10 h17
theorem c15875 (_x33 : ¬ p true 2 3) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c15852 h t _x13 _x1 _x27 _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 1 4 := fun t => c15821 h t _x13 _x1 _x27 _x7
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h2 h1 h3 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h11 : ¬ p true 5 6 := fun t => c15865 h t _x33 _x13 _x1 _x27 _x7
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 3 6 := fun t => c15871 h t _x33 _x13 _x1 _x27 _x7
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : ¬ p true 2 4 := fun t => c255 h _x27 h0 t h2 h1 h14
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c15872 h t h14 h11 _x33 h0 h3 _x13 h6 _x27 _x7)
  have h17 : ¬ p true 0 2 := fun t => c193 h h0 t h2 h1 h14 h16
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h19 : ¬ p true 0 3 := fun t => c15873 h t h17 h16 h11 _x33 h0 h5 h6 _x27 _x7
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h21 : ¬ p false 4 6 := fun t => c672 h h9 h20 h10 _x13 t h12
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c15874 h t _x33 _x13 _x1 _x27 _x7)
  have h23 : ¬ p false 1 3 := fun t => c344 h h20 h18 h22 h12 h7 t
  have h24 : ¬ p false 1 6 := fun t => c360 h h9 h20 h10 h22 t h7
  have h25 : ¬ p false 0 4 := fun t => c696 h t h20 h4 h12 h22 _x13
  have h26 : ¬ p false 3 4 := fun t => c684 h h9 h20 t _x13 h22 h12
  have h27 : p true 1 6 := Classical.byContradiction (fun t => c11 h h24 t)
  have h28 : p true 3 4 := Classical.byContradiction (fun t => c16 h h26 t)
  have h29 : p false 4 5 := Classical.byContradiction (fun t => c1278 h _x1 _x7 h23 h24 h25 h26 t h21)
  have h30 : ¬ p true 2 6 := fun t => c259 h _x27 h0 h28 h1 h2 t
  have h31 : ¬ p true 1 5 := fun t => c15527 h h27 h28 h0 h14 _x27 t _x7
  have h32 : ¬ p false 0 6 := fun t => c670 h t h20 h10 _x13 h29 h12
  have h33 : p true 4 5 := Classical.byContradiction (fun t => c1544 h h17 _x33 h15 h30 h8 h31 t h11)
  exact c6805 h h6 h29 h33 h31 h17 h28 h5 h32 h1
theorem c15876 (_x41 : ¬ p true 4 6) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 3 6 := fun t => c251 h _x27 _x25 h1 h2 _x33 t
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h2 h5 _x9 t)
  have h9 : ¬ p true 2 6 := fun t => c253 h _x27 _x25 h1 h5 _x33 t
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c712 h h7 t _x13 h10 h4 h8
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h14 : ¬ p false 0 3 := fun t => c702 h h7 t h4 h13 _x13 h0
  have h15 : ¬ p false 0 2 := fun t => c642 h h7 t _x13 h13 h4 h8
  have h16 : ¬ p false 1 3 := fun t => c822 h h12 t h4 h13 _x13 h0
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h18 : ¬ p false 3 4 := fun t => c8946 h t h15 h8 _x9 h11 h14 _x7 h0 h16 _x13 h10 h4 h12 h13
  have h19 : ¬ p true 4 5 := fun t => c551 h _x27 h17 h5 h1 t _x42
  have h20 : ¬ p true 1 5 := fun t => c355 h _x27 h17 _x33 h2 t _x42
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c9074 h h3 _x38 h1 _x33 _x25 _x35 t h20 h19 _x41 h5)
  exact c261 h _x27 _x25 h21 _x33 h2 h22
theorem c15877 (_x42 : p true 5 6) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 3 6 := fun t => c251 h _x27 _x25 h0 h1 _x33 t
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : ¬ p true 2 6 := fun t => c253 h _x27 _x25 h0 h3 _x33 t
  have h5 : ¬ p true 3 5 := fun t => c263 h _x27 _x22 h1 _x33 t _x42
  have h6 : ¬ p true 2 5 := fun t => c275 h _x27 _x22 h3 _x33 t _x42
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c15876 h t h6 h5 _x42 _x33 _x25 _x9 _x13 _x27 _x7)
  have h8 : ¬ p true 0 3 := fun t => c235 h _x27 t _x33 h1 h0 h7
  have h9 : ¬ p true 2 4 := fun t => c155 h _x27 _x22 h3 _x33 t h7
  have h10 : ¬ p true 3 4 := fun t => c143 h _x27 _x22 h1 _x33 t h7
  have h11 : ¬ p true 0 2 := fun t => c203 h _x27 t _x33 h3 h0 h7
  exact c1443 h h11 h9 h6 h4 h8 h10 h5 h2
theorem c15879 (_x40 : p true 4 5) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 2 5 := fun t => c55 h _x24 _x22 _x30 _x40 t _x33
  have h4 : ¬ p true 1 5 := fun t => c117 h _x25 _x24 _x33 h2 t _x40
  have h5 : ¬ p true 3 5 := fun t => c57 h _x23 _x22 _x30 _x40 t _x33
  exact c1907 h h1 h4 h3 h5 _x32 _x36 _x39 _x41
theorem c15880 (_x35 : p true 2 5) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 3 5 := fun t => c129 h _x25 _x24 t _x35 h2 _x30
  have h4 : ¬ p true 1 5 := fun t => c121 h _x25 _x24 _x33 _x35 t _x30
  exact c1897 h h1 h4 h3 _x40 _x32 _x36 _x39 _x41
theorem c15881 (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 1 4 := fun t => c15821 h t _x13 _x1 _x27 _x7
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h4 h1 h5 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c15852 h t _x13 _x1 _x27 _x7)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c15875 h t _x13 _x1 _x27 _x7)
  have h10 : ¬ p true 2 6 := fun t => c253 h _x27 h8 h6 h1 h9 t
  have h11 : ¬ p true 3 6 := fun t => c251 h _x27 h8 h6 h4 h9 t
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h14 : ¬ p false 0 4 := fun t => c712 h h3 t _x13 h12 h13 h7
  have h15 : ¬ p true 5 6 := fun t => c15877 h t h9 h8 h5 _x13 h0 _x27 _x7
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p false 3 4 := fun t => c15870 h t h12 h14 h13 h16 h5 _x13 _x7
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h19 : ¬ p true 4 6 := fun t => c143 h _x27 h0 h4 h9 h18 t
  have h20 : ¬ p true 1 6 := fun t => c261 h _x27 h8 h18 h9 h4 t
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h19)
  have h22 : ¬ p false 0 2 := fun t => c642 h h3 t _x13 h21 h13 h7
  have h23 : ¬ p false 0 3 := fun t => c15017 h h21 h12 h13 h7 h16 h3 h5 _x13 t _x7
  have h24 : p true 0 2 := Classical.byContradiction (fun t => c2 h h22 t)
  have h25 : p true 0 3 := Classical.byContradiction (fun t => c3 h h23 t)
  have h26 : ¬ p true 4 5 := fun t => c15879 h t h25 h24 h20 h19 h11 h10 h9 h8 h6 h0 _x7
  have h27 : ¬ p true 2 5 := fun t => c15880 h t h26 h25 h20 h19 h11 h10 h9 h8 h6 _x7
  have h28 : p true 3 5 := Classical.byContradiction (fun t => c1892 h h2 h27 t h26 h20 h10 h11 h19)
  have h29 : p true 1 5 := Classical.byContradiction (fun t => c1902 h h2 t h27 h26 h20 h10 h11 h19)
  exact c89 h h8 h24 h9 h28 h29 h6
theorem c15882 (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x42 : ¬ p true 5 6) (_x35 : p true 2 5) (_x24 : p true 0 3) (_x41 : ¬ p true 4 6) (_x25 : ¬ p true 0 4) (_x34 : p true 2 4) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 3 4 := fun t => c159 h _x27 _x22 _x29 t _x34 _x36
  have h2 : ¬ p true 3 5 := fun t => c279 h _x27 _x22 _x29 t _x35 _x36
  have h3 : ¬ p true 1 5 := fun t => c351 h _x27 _x24 _x29 t _x35 _x36
  exact c1799 h _x25 _x30 h1 _x41 h0 h3 h2 _x42
theorem c15883 (_x15 : p false 2 6) (_x21 : p false 5 6) (_x8 : ¬ p false 1 3) (_x14 : ¬ p false 2 5) (_x3 : ¬ p false 0 3) (_x20 : p false 4 6) (_x9 : p false 1 4) (_x12 : p false 2 3) (_x13 : ¬ p false 2 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 3 5 := fun t => c846 h h0 _x9 _x20 _x15 _x12 t
  have h5 : ¬ p false 0 2 := fun t => c462 h h3 t _x15 _x20 _x9 h0
  have h6 : ¬ p false 3 4 := fun t => c836 h h0 _x9 t _x12 _x15 _x21
  exact c1436 h h5 _x7 _x13 _x14 _x3 _x8 h6 h4
theorem c15884 (_x18 : p false 3 6) (_x41 : ¬ p true 4 6) (_x9 : p false 1 4) (_x25 : ¬ p true 0 4) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p false 2 4 := fun t => c15881 h t _x1 _x27 _x7
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h6
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p false 0 3 := fun t => c582 h h8 t _x18 h0 _x9 h5
  have h11 : ¬ p false 2 5 := fun t => c848 h h5 _x9 h0 _x18 _x12 t
  have h12 : ¬ p false 1 3 := fun t => c608 h h8 h1 h0 _x18 t h5
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h15 : ¬ p true 5 6 := fun t => c347 h _x27 h13 h6 h9 h14 t
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p false 2 6 := fun t => c15883 h t h16 h12 h11 h10 h0 _x9 _x12 h2 _x7
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h19 : ¬ p true 1 4 := fun t => c231 h _x27 h13 h6 t h3 h18
  exact c15882 h h18 h19 h15 h14 h13 _x41 _x25 h3 h4 _x27 h6
theorem c15885 (_x41 : ¬ p true 4 6) (_x9 : p false 1 4) (_x25 : ¬ p true 0 4) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : ¬ p false 2 4 := fun t => c15881 h t _x1 _x27 _x7
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h10 : ¬ p false 3 6 := fun t => c15884 h t _x41 _x9 _x25 _x12 _x1 _x27 _x7
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p true 3 4 := fun t => c147 h _x27 h3 h8 h2 t h11
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h14 : ¬ p false 0 2 := fun t => c86 h h7 t _x12 h13 _x9 h4
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : ¬ p true 3 5 := fun t => c5792 h _x12 h5 t h15
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  have h18 : ¬ p false 2 6 := fun t => c726 h h7 h0 h9 t _x12 h17
  have h19 : ¬ p true 0 3 := fun t => c15784 h h11 h15 h0 _x12 h17 t h3 _x27 _x7
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h22 : ¬ p false 2 5 := fun t => c120 h h0 h21 _x12 t h4 _x9
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c14 h h22 t)
  have h24 : ¬ p true 5 6 := fun t => c285 h h15 h3 h5 h11 t h23
  have h25 : ¬ p true 1 5 := fun t => c331 h _x27 h15 h23 t h5 h11
  exact c15760 h h12 _x41 h25 h16 h20 h11 h24 h15 _x27 _x7
theorem c15886 (_x18 : p false 3 6) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x13 : ¬ p false 2 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : ¬ p false 2 5 := fun t => c120 h _x4 _x3 _x12 t h0 _x9
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 4 6 := fun t => c582 h h6 _x3 _x18 t _x9 h0
  have h8 : ¬ p false 5 6 := fun t => c584 h _x4 _x3 _x18 t h0 _x9
  have h9 : ¬ p false 1 6 := fun t => c578 h h6 _x3 _x18 t _x9 _x19
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h12 : ¬ p true 3 4 := fun t => c803 h h11 h4 t h3 h2 h10
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h14 : ¬ p false 0 2 := fun t => c86 h h6 t _x12 h13 _x9 h0
  have h15 : ¬ p false 0 6 := fun t => c612 h t h6 h0 _x9 h13 _x18
  exact c1574 h h14 _x7 _x13 h1 h15 h9 h7 h8
theorem c15887 (_x9 : p false 1 4) (_x25 : ¬ p true 0 4) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : ¬ p false 2 4 := fun t => c15881 h t _x1 _x27 _x7
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c15885 h t _x9 _x25 _x12 _x1 _x27 _x7)
  have h10 : ¬ p true 0 3 := fun t => c227 h _x27 t h5 h8 h2 h9
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : ¬ p false 2 5 := fun t => c120 h h0 h11 _x12 t h4 _x9
  have h13 : ¬ p true 4 5 := fun t => c15503 h h12 h9 t h3 _x7
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p false 3 6 := fun t => c15886 h t h14 h11 _x9 h0 _x12 h1 _x7
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : ¬ p true 3 4 := fun t => c147 h _x27 h3 h8 h2 t h16
  have h18 : ¬ p true 0 2 := fun t => c165 h t h3 h5 h16 h9 h2
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h18)
  exact c86 h h7 h20 _x12 h19 _x9 h4
theorem c15888 (_x18 : p false 3 6) (_x20 : p false 4 6) (_x25 : ¬ p true 0 4) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 1 4 := fun t => c15887 h t _x25 _x12 _x1 _x27 _x7
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h1 h0 h2 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h6 : ¬ p false 2 4 := fun t => c15881 h t _x1 _x27 _x7
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 2 6 := fun t => c726 h h10 h4 _x20 t _x12 h3
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c231 h _x27 t h0 h8 h7 h12
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c572 h h4 h14 h3 h5 t _x20
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h17 : ¬ p false 2 5 := fun t => c728 h h10 h4 _x20 _x18 _x12 t
  have h18 : ¬ p false 1 3 := fun t => c608 h h10 h4 _x20 _x18 t h5
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c1178 h _x1 h18 h2 h15 t h6 h17 h11)
  have h21 : ¬ p true 5 6 := fun t => c395 h _x27 h16 h8 h7 h19 t
  have h22 : ¬ p false 5 6 := fun t => c628 h h4 h20 _x12 h3 t _x20
  exact c21 h h22 h21
theorem c15889 (_x20 : p false 4 6) (_x25 : ¬ p true 0 4) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 1 4 := fun t => c15887 h t _x25 _x12 _x1 _x27 _x7
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h1 h0 h2 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 2 4 := fun t => c15881 h t _x1 _x27 _x7
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 2 6 := fun t => c726 h h10 h5 _x20 t _x12 h3
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c231 h _x27 t h0 h4 h7 h12
  have h14 : ¬ p true 3 4 := fun t => c159 h _x27 h8 h0 t h7 h12
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h17 : ¬ p false 3 6 := fun t => c15888 h t _x20 _x25 _x12 _x1 _x27 _x7
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : ¬ p true 0 2 := fun t => c211 h _x27 t h7 h4 h0 h18
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h19)
  have h21 : ¬ p false 5 6 := fun t => c628 h h5 h20 _x12 h3 t _x20
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  have h23 : ¬ p true 2 5 := fun t => c395 h _x27 h8 h4 h7 t h22
  have h24 : ¬ p true 4 5 := fun t => c761 h h0 h1 h7 t h22 h18
  have h25 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h23)
  have h26 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h24)
  exact c8335 h h2 h3 h11 h21 _x12 h15 h17 h16 h26 h20 h25 h5
theorem c15890 (_x2 : p false 0 2) (_x16 : p false 3 4) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x14 : p false 2 5) (_x18 : p false 3 6) (_x20 : ¬ p false 4 6) (_x9 : ¬ p false 1 4) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : ¬ p false 5 6 := fun t => c654 h _x4 _x2 _x14 t _x18 _x16
  have h2 : ¬ p false 1 3 := fun t => c98 h _x4 _x2 _x14 h0 t _x16
  exact c1384 h _x1 _x7 h2 _x9 _x6 _x15 _x20 h1
theorem c15891 (_x42 : p true 5 6) (_x18 : p false 3 6) (_x25 : ¬ p true 0 4) (_x33 : ¬ p true 2 3) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 2 4 := fun t => c15881 h t _x1 _x27 _x7
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h5 : ¬ p false 4 6 := fun t => c15889 h t _x25 h4 _x1 _x27 _x7
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : ¬ p true 0 3 := fun t => c227 h _x27 t h0 h1 h3 h6
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : ¬ p false 1 4 := fun t => c15887 h t _x25 h4 _x1 _x27 _x7
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h14 : ¬ p true 2 5 := fun t => c395 h _x27 h12 h10 h3 t _x42
  have h15 : ¬ p true 4 5 := fun t => c383 h _x27 h12 h1 h3 t _x42
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h18 : ¬ p false 0 6 := fun t => c722 h t h11 h17 h16 h4 _x18
  have h19 : ¬ p false 2 6 := fun t => c700 h h11 h8 _x18 t h16 h17
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h19 t)
  have h21 : ¬ p true 3 4 := fun t => c159 h _x27 h12 h0 t h3 h20
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h21)
  have h23 : ¬ p false 0 2 := fun t => c15890 h t h22 h19 h18 h16 _x18 h5 h9 h11 _x1 _x7
  have h24 : p true 0 2 := Classical.byContradiction (fun t => c2 h h23 t)
  have h25 : ¬ p true 3 6 := fun t => c165 h h24 h12 h0 t h6 h3
  have h26 : ¬ p true 1 5 := fun t => c15571 h h3 h24 _x27 h6 h12 t _x7
  exact c1696 h h7 _x33 h21 h25 h13 h26 h14 h15
theorem c15892 (_x2 : p false 0 2) (_x16 : p false 3 4) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x41 : p true 4 6) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x22 : p true 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 5 := fun t => c654 h _x4 _x2 t _x21 _x18 _x16
  have h1 : ¬ p false 4 5 := fun t => c632 h _x4 _x2 _x12 _x18 _x21 t
  have h2 : ¬ p true 4 5 := fun t => c15503 h h0 _x41 t _x22 _x7
  exact c19 h h1 h2
theorem c15893 (_x37 : ¬ p true 3 4) (_x18 : p false 3 6) (_x25 : ¬ p true 0 4) (_x33 : ¬ p true 2 3) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c15891 h t _x18 _x25 _x33 _x1 _x27 _x7
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 2 4 := fun t => c15881 h t _x1 _x27 _x7
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h7 : ¬ p false 4 6 := fun t => c15889 h t _x25 h6 _x1 _x27 _x7
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p true 0 3 := fun t => c227 h _x27 t h2 h3 h5 h8
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h14 : ¬ p false 0 2 := fun t => c15892 h t h13 h1 _x18 h8 h10 h6 h11 _x7
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : ¬ p true 3 6 := fun t => c165 h h15 h11 h2 t h8 h5
  have h17 : ¬ p true 1 5 := fun t => c15571 h h5 h15 _x27 h8 h11 t _x7
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c1694 h h9 _x33 _x37 h16 h12 h17 t h0)
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c1695 h h9 _x33 _x37 h16 h12 h17 t h0)
  exact c387 h _x27 h11 h3 h19 h18 h8
theorem c15894 (_x18 : p false 3 6) (_x25 : ¬ p true 0 4) (_x33 : ¬ p true 2 3) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 2 4 := fun t => c15881 h t _x1 _x27 _x7
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h5 : ¬ p false 4 6 := fun t => c15889 h t _x25 h4 _x1 _x27 _x7
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : ¬ p true 0 3 := fun t => c227 h _x27 t h0 h1 h3 h6
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : ¬ p false 1 4 := fun t => c15887 h t _x25 h4 _x1 _x27 _x7
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h1 h0 h9 t)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h14 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : ¬ p true 5 6 := fun t => c15891 h t _x18 _x25 _x33 _x1 _x27 _x7
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c15893 h t _x18 _x25 _x33 _x1 _x27 _x7)
  have h19 : ¬ p true 2 6 := fun t => c159 h _x27 h12 h0 h18 h3 t
  have h20 : ¬ p true 0 2 := fun t => c191 h _x27 t h1 h0 h18 h6
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h22 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h20)
  have h23 : ¬ p false 4 5 := fun t => c680 h h11 h8 h4 h21 h17 t
  have h24 : ¬ p false 3 4 := fun t => c666 h h11 h22 h21 h17 h10 t
  have h25 : ¬ p false 1 6 := fun t => c360 h h15 h8 h4 h21 t h13
  have h26 : ¬ p false 1 3 := fun t => c342 h h15 h22 h21 _x18 t h13
  exact c1277 h _x1 _x7 h26 h25 h2 h24 h23 h5
theorem c15895 (_x15 : ¬ p false 2 6) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x18 : ¬ p false 3 6) (_x3 : p false 0 3) (_x20 : ¬ p false 4 6) (_x9 : ¬ p false 1 4) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : ¬ p false 1 3 := fun t => c98 h _x4 _x2 _x14 h0 t _x16
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h3 h2 _x9 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c1386 h _x1 _x7 h1 _x9 t _x15 _x18 _x20)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c8335 h _x9 h4 _x15 t _x12 _x3 _x18 _x16 _x19 _x2 _x14 _x4)
  exact c714 h h5 _x4 _x16 _x12 _x14 h6
theorem c15896 (_x42 : p true 5 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x9 : ¬ p false 1 4) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p false 2 4 := fun t => c15881 h t _x1 _x27 _x7
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h6 : ¬ p true 0 2 := fun t => c165 h t h0 h1 h5 h4 h3
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 3 4 := fun t => c147 h _x27 h0 h8 h3 t h5
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : ¬ p true 0 3 := fun t => c227 h _x27 t h1 h8 h3 h4
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h8 h1 _x9 t)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h16 : ¬ p true 2 5 := fun t => c395 h _x27 h0 h14 h3 t _x42
  have h17 : ¬ p true 4 5 := fun t => c383 h _x27 h0 h8 h3 t _x42
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h20 : ¬ p false 1 3 := fun t => c98 h _x4 h7 h18 h15 t h10
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15895 h t h19 h18 h7 h10 _x18 h12 _x20 _x9 _x4 _x12 _x1 _x7)
  have h22 : ¬ p false 5 6 := fun t => c680 h _x4 h12 _x12 h21 t h19
  have h23 : ¬ p false 0 6 := fun t => c718 h t _x4 h10 h13 h18 h21
  exact c1383 h _x1 _x7 h20 _x9 h23 _x18 _x20 h22
theorem c15897 (_x19 : p false 4 5) (_x21 : p false 5 6) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x3 : p false 0 3) (_x20 : ¬ p false 4 6) (_x9 : ¬ p false 1 4) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : ¬ p false 0 6 := fun t => c622 h t _x2 _x12 _x16 _x19 _x21
  exact c8714 h _x19 h1 _x9 _x20 _x4 _x3 _x2 _x7 _x21 _x12 h0
theorem c15898 (_x25 : ¬ p true 0 4) (_x33 : ¬ p true 2 3) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : ¬ p false 2 4 := fun t => c15881 h t _x1 _x27 _x7
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : ¬ p false 1 4 := fun t => c15887 h t _x25 h0 _x1 _x27 _x7
  have h11 : ¬ p false 4 6 := fun t => c15889 h t _x25 h0 _x1 _x27 _x7
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c227 h _x27 t h5 h8 h2 h12
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p false 3 6 := fun t => c15894 h t _x25 _x33 _x1 _x27 _x7
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : ¬ p true 3 4 := fun t => c147 h _x27 h3 h8 h2 t h16
  have h18 : ¬ p true 0 2 := fun t => c165 h t h3 h5 h16 h12 h2
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h18)
  have h21 : ¬ p true 5 6 := fun t => c15896 h t h15 h11 h10 h9 h0 _x1 _x27 _x7
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h23 : ¬ p false 2 6 := fun t => c716 h h7 h9 h19 h0 t h22
  have h24 : ¬ p false 4 5 := fun t => c15897 h t h22 h20 h19 h14 h11 h10 h9 h0 _x7
  have h25 : p true 4 5 := Classical.byContradiction (fun t => c19 h h24 t)
  have h26 : p false 2 5 := Classical.byContradiction (fun t => c15503 h t h12 h25 h3 _x7)
  have h27 : ¬ p false 1 3 := fun t => c98 h h9 h20 h26 h4 t h19
  have h28 : ¬ p false 0 6 := fun t => c714 h t h9 h19 h0 h26 h22
  exact c1386 h _x1 _x7 h27 h10 h28 h23 h15 h11
theorem c15899 (_x9 : p false 1 4) (_x20 : p false 4 6) (_x42 : p true 5 6) (_x18 : p false 3 6) (_x12 : p false 2 3) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 0 3 := fun t => c582 h h3 t _x18 _x20 _x9 h0
  have h6 : ¬ p false 2 5 := fun t => c848 h h0 _x9 _x20 _x18 _x12 t
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  exact c347 h _x27 h7 h1 h4 h8 _x42
theorem c15900 (_x36 : p true 2 6) (_x35 : ¬ p true 2 5) (_x30 : p true 1 4) (_x40 : ¬ p true 4 5) (_x31 : ¬ p true 1 5) (_x25 : p true 0 4) (_x33 : ¬ p true 2 3) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 3 6 := fun t => c255 h _x27 _x25 _x34 h1 h0 t
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h4 : ¬ p true 3 4 := fun t => c259 h _x27 _x25 t h0 h1 _x36
  have h5 : ¬ p true 0 3 := fun t => c231 h _x27 t h0 _x30 _x34 _x36
  exact c1696 h h5 _x33 h4 h2 h3 _x31 _x35 _x40
theorem c15901 (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x33 : ¬ p true 2 3) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 1 5 := fun t => c475 h _x27 _x25 _x34 h1 t _x42
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : ¬ p true 3 6 := fun t => c255 h _x27 _x25 _x34 h1 h3 t
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h11 : ¬ p false 0 2 := fun t => c630 h h9 t h6 h5 h10 h0
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p false 1 4 := fun t => c15899 h t h10 _x42 h5 h6 _x27 _x7
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p true 2 5 := fun t => c467 h _x27 _x25 h14 h1 t _x42
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 0 4 := fun t => c728 h h9 t h10 h5 h6 h16
  have h18 : ¬ p true 2 6 := fun t => c15900 h t h15 h14 _x40 h2 _x25 _x33 _x34 _x27 _x7
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c1902 h h8 h2 h15 _x40 t h18 h4 _x41)
  have h21 : ¬ p false 0 3 := fun t => c678 h h9 t h6 h19 h10 h0
  have h22 : ¬ p false 1 3 := fun t => c798 h h7 t h6 h19 h10 h0
  have h23 : ¬ p true 3 4 := fun t => c215 h _x27 h12 _x34 t h3 h20
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h23)
  have h25 : ¬ p false 0 6 := fun t => c730 h t h9 h16 h6 h24 h10
  have h26 : ¬ p false 1 6 := fun t => c850 h t h7 h16 h6 h24 h10
  exact c880 h h11 h21 h17 h25 _x7 h22 h13 h26
theorem c15902 (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 2 4 := fun t => c15881 h t _x1 _x27 _x7
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c15898 h t _x33 _x1 _x27 _x7)
  have h5 : ¬ p true 3 6 := fun t => c255 h _x27 h4 h3 h1 h0 t
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p true 1 5 := fun t => c475 h _x27 h4 h3 h1 t _x42
  have h13 : ¬ p true 4 5 := fun t => c383 h _x27 h8 h1 h3 t _x42
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c15901 h t h13 _x42 h4 _x33 h3 _x27 _x7)
  have h16 : ¬ p true 0 3 := fun t => c227 h _x27 t h0 h1 h3 h15
  have h17 : ¬ p true 2 5 := fun t => c389 h h4 h8 h1 t _x42 h15
  have h18 : ¬ p true 3 5 := fun t => c509 h h4 h8 h0 t _x42 h15
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c1696 h h16 _x33 t h5 h10 h12 h17 h13)
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h18)
  have h22 : ¬ p true 2 6 := fun t => c159 h _x27 h8 h0 h20 h3 t
  have h23 : ¬ p true 0 2 := fun t => c191 h _x27 t h1 h0 h20 h15
  have h24 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h22)
  have h25 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h23)
  have h26 : ¬ p false 4 6 := fun t => c678 h h11 h19 h7 h24 t h14
  have h27 : ¬ p false 1 6 := fun t => c360 h h11 h19 h7 h24 t h9
  exact c11642 h h6 h27 h26 h24 _x1 h25 _x7 h14 h21 h2 h11
theorem c15903 (_x9 : p false 1 4) (_x20 : p false 4 6) (_x33 : ¬ p true 2 3) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 2 4 := fun t => c15881 h t _x1 _x27 _x7
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c15898 h t _x33 _x1 _x27 _x7)
  have h5 : ¬ p true 3 6 := fun t => c255 h _x27 h4 h3 h1 h0 t
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 0 3 := fun t => c582 h h11 t h6 _x20 _x9 h9
  have h13 : ¬ p false 2 5 := fun t => c848 h h9 _x9 _x20 h6 h7 t
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h16 : ¬ p true 3 5 := fun t => c43 h h4 h8 h0 t h15 h3
  have h17 : ¬ p true 4 5 := fun t => c109 h h4 h14 h0 h1 h15 t
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h20 : ¬ p false 2 6 := fun t => c846 h h9 _x9 _x20 t h7 h18
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c15 h h20 t)
  have h22 : ¬ p true 3 4 := fun t => c259 h _x27 h4 t h0 h1 h21
  have h23 : ¬ p true 1 6 := fun t => c233 h h4 h14 h0 t h21 h3
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h22)
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  have h26 : ¬ p false 0 6 := fun t => c612 h t h11 h9 _x9 h24 h6
  exact c9127 h h2 h24 _x20 h26 h6 _x1 h18 h13 h20 h25 h9 h19
theorem c15904 (_x35 : p true 2 5) (_x36 : p true 2 6) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x33 : ¬ p true 2 3) (_x34 : p true 2 4) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c231 h _x27 t _x29 _x30 _x34 _x36
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : ¬ p true 4 5 := fun t => c399 h _x27 _x22 _x30 t _x35 _x36
  have h3 : ¬ p true 1 5 := fun t => c15688 h _x35 _x34 _x25 _x33 _x30 _x42 _x27 _x23 t _x29
  exact c1694 h h0 _x33 _x37 _x39 h1 h3 h2 _x42
theorem c15905 (_x36 : p true 2 6) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c15902 h t _x33 _x1 _x27 _x7
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 2 4 := fun t => c15881 h t _x1 _x27 _x7
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c15898 h t _x33 _x1 _x27 _x7)
  have h6 : ¬ p true 3 6 := fun t => c255 h _x27 h5 h4 h2 h1 t
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h9 : ¬ p true 0 3 := fun t => c231 h _x27 t h1 _x30 h4 _x36
  have h10 : ¬ p true 2 5 := fun t => c15904 h t _x36 _x23 _x37 _x30 h0 h6 h5 _x33 h4 h7 _x27 h1
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c1693 h h9 _x33 _x37 h6 h8 h10 t h0)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c1695 h h9 _x33 _x37 h6 h8 t h10 h0)
  exact c483 h _x27 h5 h11 h12 h2 _x36
theorem c15906 (_x37 : ¬ p true 3 4) (_x3 : p false 0 3) (_x20 : p false 4 6) (_x33 : ¬ p true 2 3) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 4 := fun t => c15903 h t _x20 _x33 _x1 _x27 _x7
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : ¬ p true 5 6 := fun t => c15902 h t _x33 _x1 _x27 _x7
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h6
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : ¬ p false 1 6 := fun t => c568 h h8 _x3 h9 _x20 t h5
  have h11 : ¬ p false 0 2 := fun t => c624 h h8 t h4 h9 _x20 h3
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h14 : ¬ p true 2 6 := fun t => c15905 h t h13 _x37 h1 _x33 _x1 _x27 _x7
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h16 : ¬ p false 4 5 := fun t => c678 h h8 _x3 h4 h15 _x20 t
  have h17 : ¬ p false 2 5 := fun t => c688 h h8 _x3 h9 _x20 h15 t
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  exact c455 h _x27 h13 h19 h18 h1 h12
theorem c15907 (_x3 : p false 0 3) (_x20 : p false 4 6) (_x33 : ¬ p true 2 3) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 1 4 := fun t => c15903 h t _x20 _x33 _x1 _x27 _x7
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h1 h0 h2 t)
  have h4 : ¬ p false 2 4 := fun t => c15881 h t _x1 _x27 _x7
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c15898 h t _x33 _x1 _x27 _x7)
  have h7 : ¬ p true 3 6 := fun t => c255 h _x27 h6 h5 h1 h0 t
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c15906 h t _x3 _x20 _x33 _x1 _x27 _x7)
  have h15 : ¬ p true 2 6 := fun t => c159 h _x27 h10 h0 h14 h5 t
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h17 : ¬ p false 4 5 := fun t => c678 h h13 _x3 h9 h16 _x20 t
  have h18 : ¬ p false 1 6 := fun t => c360 h h13 _x3 h9 h16 t h11
  have h19 : ¬ p false 0 4 := fun t => c726 h h13 t _x20 h16 h9 h3
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h22 : ¬ p true 2 5 := fun t => c485 h _x27 h6 h20 t h1 h21
  have h23 : ¬ p true 0 2 := fun t => c215 h _x27 t h5 h14 h0 h21
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h22)
  have h25 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h23)
  have h26 : ¬ p false 3 4 := fun t => c688 h h13 _x3 t _x20 h16 h24
  have h27 : p false 1 3 := Classical.byContradiction (fun t => c12013 h h25 t h11 h26 h19 h16 _x1 _x20 _x7 _x3 h3 h4)
  exact c342 h h13 h25 h16 h8 h27 h11
theorem c15908 (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x9 : ¬ p false 1 4) (_x20 : p false 4 6) (_x12 : p false 2 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h3 h0 _x9 t)
  have h5 : ¬ p false 0 4 := fun t => c726 h h2 t _x20 _x15 _x12 h4
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h7 : ¬ p false 1 3 := fun t => c798 h h6 t _x12 _x15 _x20 _x19
  have h8 : ¬ p false 0 6 := fun t => c740 h t h2 _x19 _x16 _x12 _x15
  have h9 : ¬ p false 1 6 := fun t => c860 h t h6 _x19 _x16 _x12 _x15
  exact c880 h _x2 _x3 h5 h8 _x7 h7 _x9 h9
theorem c15909 (_x16 : p false 3 4) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x9 : ¬ p false 1 4) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x25 : p true 0 4) (_x12 : p false 2 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h3 h0 _x9 t)
  have h5 : ¬ p false 0 4 := fun t => c726 h h2 t _x20 _x15 _x12 h4
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h8 : ¬ p false 0 2 := fun t => c624 h h2 t _x12 _x16 _x20 _x21
  have h9 : ¬ p false 4 5 := fun t => c15908 h t h8 _x16 _x15 _x3 _x9 _x20 _x12 _x7
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : ¬ p true 2 5 := fun t => c109 h _x25 h6 h0 h3 t h10
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h13 : ¬ p false 0 6 := fun t => c730 h t h2 h12 _x12 _x16 _x20
  have h14 : ¬ p false 1 3 := fun t => c808 h h7 t _x16 _x20 _x15 h12
  have h15 : ¬ p false 1 6 := fun t => c850 h t h7 h12 _x12 _x16 _x20
  exact c5094 h h14 h15 h5 h8 _x18 _x20 h13 _x3 h12 _x7 _x12
theorem c15910 (_x35 : p true 2 5) (_x41 : ¬ p true 4 6) (_x38 : ¬ p true 3 5) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 4 5 := fun t => c109 h _x25 _x24 h0 h2 _x35 t
  have h4 : ¬ p true 1 5 := fun t => c113 h _x25 _x24 h0 t _x35 _x34
  exact c1897 h h1 h4 _x38 h3 _x32 _x36 _x39 _x41
theorem c15911 (_x41 : ¬ p true 4 6) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x32 : ¬ p true 1 6) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 2 5 := fun t => c15910 h t _x41 _x38 _x32 _x36 _x24 _x39 _x25 _x34 _x7
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c1907 h h1 t h3 _x38 _x32 _x36 _x39 _x41)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c1892 h h1 h3 _x38 t _x32 _x36 _x39 _x41)
  exact c81 h _x24 _x23 h2 h4 h5 _x37
theorem c15912 (_x20 : p false 4 6) (_x33 : ¬ p true 2 3) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c15902 h t _x33 _x1 _x27 _x7
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 2 4 := fun t => c15881 h t _x1 _x27 _x7
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c15898 h t _x33 _x1 _x27 _x7)
  have h7 : ¬ p true 3 6 := fun t => c255 h _x27 h6 h5 h3 h2 t
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 1 4 := fun t => c15903 h t _x20 _x33 _x1 _x27 _x7
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p false 0 3 := fun t => c15907 h t _x20 _x33 _x1 _x27 _x7
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h17 : ¬ p true 2 6 := fun t => c231 h _x27 h16 h2 h14 h5 t
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h19 : ¬ p false 3 4 := fun t => c15909 h t h18 h15 h13 _x20 h1 h8 h6 h9 _x7
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h19 t)
  have h21 : ¬ p true 1 6 := fun t => c245 h _x27 h16 h20 h5 h3 t
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : ¬ p false 0 2 := fun t => c328 h h12 t h9 h8 h22 h10
  have h24 : p true 0 2 := Classical.byContradiction (fun t => c2 h h23 t)
  have h25 : ¬ p true 3 5 := fun t => c5792 h h9 h2 t h24
  have h26 : p true 4 6 := Classical.byContradiction (fun t => c15911 h t h25 h24 h21 h20 h17 h16 h7 h6 h5 _x7)
  exact c227 h _x27 h16 h2 h3 h5 h26
theorem c15913 (_x36 : p true 2 6) (_x30 : p true 1 4) (_x37 : ¬ p true 3 4) (_x24 : ¬ p true 0 3) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x33 : ¬ p true 2 3) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 2 5 := fun t => c15867 h t _x39 _x36 _x41 _x42 _x33 _x25 _x30 _x22 _x27 _x7
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c1693 h _x24 _x33 _x37 _x39 h1 h3 t _x42)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c1695 h _x24 _x33 _x37 _x39 h1 t h3 _x42)
  exact c483 h _x27 _x25 h4 h5 h2 _x36
theorem c15914 (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x33 : ¬ p true 2 3) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 2 4 := fun t => c15881 h t _x1 _x27 _x7
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : ¬ p false 4 6 := fun t => c15912 h t _x33 _x1 _x27 _x7
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : ¬ p true 0 3 := fun t => c227 h _x27 t h1 h2 h4 h6
  have h8 : ¬ p true 5 6 := fun t => c15902 h t _x33 _x1 _x27 _x7
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c15898 h t _x33 _x1 _x27 _x7)
  have h11 : ¬ p true 3 6 := fun t => c255 h _x27 h10 h4 h2 h1 t
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h16 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : ¬ p false 1 4 := fun t => c86 h h17 _x2 h13 h0 t h15
  have h19 : ¬ p false 1 6 := fun t => c328 h h17 _x2 h13 h12 t h15
  have h20 : ¬ p false 0 4 := fun t => c15892 h _x2 h0 h9 h12 h6 t h13 h14 _x7
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h22 : ¬ p true 2 6 := fun t => c15913 h t h21 _x37 h7 h6 h8 h11 h10 _x33 h14 _x27 _x7
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h22)
  have h24 : ¬ p false 4 5 := fun t => c658 h h17 _x2 h23 h12 h0 t
  have h25 : ¬ p false 1 3 := fun t => c342 h h17 _x2 h23 h12 t h15
  exact c1279 h _x1 _x7 h25 h19 h20 h3 h24 h5
theorem c15915 (_x37 : ¬ p true 3 4) (_x33 : ¬ p true 2 3) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 2 4 := fun t => c15881 h t _x1 _x27 _x7
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : ¬ p false 4 6 := fun t => c15912 h t _x33 _x1 _x27 _x7
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : ¬ p true 0 3 := fun t => c227 h _x27 t h0 h1 h3 h5
  have h7 : ¬ p true 5 6 := fun t => c15902 h t _x33 _x1 _x27 _x7
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c15898 h t _x33 _x1 _x27 _x7)
  have h9 : ¬ p true 3 6 := fun t => c255 h _x27 h8 h3 h1 h0 t
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h12 : ¬ p false 0 2 := fun t => c15914 h t _x37 _x33 _x1 _x27 _x7
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p true 1 5 := fun t => c15571 h h3 h13 _x27 h5 h10 t _x7
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c1694 h h6 _x33 _x37 h9 h11 h14 t h7)
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c1695 h h6 _x33 _x37 h9 h11 h14 t h7)
  exact c387 h _x27 h10 h1 h16 h15 h5
theorem c15916 (_x9 : p false 1 4) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x3 : p false 0 3) (_x20 : ¬ p false 4 6) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x12 : p false 2 3) (_x13 : ¬ p false 2 4) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 1 6 := fun t => c360 h h3 _x3 _x12 _x15 t h0
  have h5 : ¬ p false 0 4 := fun t => c584 h t _x3 _x18 _x21 h0 _x9
  have h6 : ¬ p false 3 4 := fun t => c86 h h3 _x2 _x12 t _x9 h0
  exact c11586 h h4 _x20 h5 _x15 h6 _x18 _x1 _x2 _x7 _x13 h3
theorem c15917 (_x33 : ¬ p true 2 3) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 4 := fun t => c15881 h t _x1 _x27 _x7
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h h0 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c15898 h t _x33 _x1 _x27 _x7)
  have h10 : ¬ p true 3 6 := fun t => c255 h _x27 h9 h1 h7 h4 t
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p true 5 6 := fun t => c15902 h t _x33 _x1 _x27 _x7
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 4 6 := fun t => c15912 h t _x33 _x1 _x27 _x7
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : ¬ p true 0 3 := fun t => c227 h _x27 t h4 h7 h1 h15
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c15915 h t _x33 _x1 _x27 _x7)
  have h19 : ¬ p true 2 6 := fun t => c159 h _x27 h2 h4 h18 h1 t
  have h20 : ¬ p true 0 2 := fun t => c191 h _x27 t h7 h4 h18 h15
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h22 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h20)
  have h23 : ¬ p false 1 6 := fun t => c360 h h6 h17 h8 h21 t h3
  have h24 : ¬ p false 1 3 := fun t => c342 h h6 h22 h21 h11 t h3
  have h25 : ¬ p false 1 4 := fun t => c15916 h t h22 h21 h17 h14 h13 h11 h8 h0 _x1 _x7
  have h26 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h7 h4 h25 t)
  have h27 : ¬ p false 4 5 := fun t => c15578 h h17 h11 h22 _x7 h21 h6 h26 t _x1
  have h28 : p true 4 5 := Classical.byContradiction (fun t => c19 h h27 t)
  have h29 : p false 3 4 := Classical.byContradiction (fun t => c1277 h _x1 _x7 h24 h23 h0 t h27 h14)
  have h30 : p false 0 4 := Classical.byContradiction (fun t => c1279 h _x1 _x7 h24 h23 t h0 h27 h14)
  have h31 : p false 2 5 := Classical.byContradiction (fun t => c15503 h t h15 h28 h2 _x7)
  exact c720 h h6 h30 h29 h11 h21 h31
theorem c15918 (_x9 : p false 1 4) (_x24 : p true 0 3) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 2 4 := fun t => c15881 h t _x1 _x27 _x7
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c15917 h t _x1 _x27 _x7)
  have h6 : ¬ p true 4 6 := fun t => c155 h _x27 h2 h1 h5 h4 t
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 2 6 := fun t => c462 h h10 _x2 t h7 _x9 h8
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p true 1 6 := fun t => c15814 h h6 t _x25 h12 h5 _x24 h2 _x27 _x7
  have h14 : ¬ p true 1 4 := fun t => c231 h _x27 _x24 h1 t h4 h12
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h16 : ¬ p false 3 6 := fun t => c600 h h10 h0 _x16 t h15 h8
  have h17 : ¬ p false 2 5 := fun t => c452 h h0 _x2 t h8 h15 h7
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h20 : ¬ p true 5 6 := fun t => c15791 h t h6 _x25 h18 h5 _x24 _x9 h2 _x27 _x7
  exact c15882 h h12 h14 h20 h19 _x24 h6 _x25 h4 h2 _x27 h1
theorem c15919 (_x24 : p true 0 3) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 2 4 := fun t => c15881 h t _x1 _x27 _x7
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c15917 h t _x1 _x27 _x7)
  have h5 : ¬ p true 4 6 := fun t => c155 h _x27 h1 h0 h4 h3 t
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p false 1 4 := fun t => c15918 h t _x24 _x2 _x16 _x25 _x1 _x27 _x7
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h9 h0 h10 t)
  have h13 : ¬ p true 2 6 := fun t => c231 h _x27 _x24 h0 h11 h3 t
  have h14 : ¬ p false 2 6 := fun t => c662 h h8 _x2 t h6 _x16 h12
  exact c15 h h14 h13
theorem c15920 (_x9 : p false 1 4) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p true 0 3 := fun t => c15919 h t _x2 h0 _x25 _x1 _x27 _x7
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 2 4 := fun t => c15881 h t _x1 _x27 _x7
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c15917 h t _x1 _x27 _x7)
  have h8 : ¬ p true 4 6 := fun t => c155 h _x27 h4 h3 h7 h6 t
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 2 6 := fun t => c462 h h12 _x2 t h9 _x9 h10
  have h14 : ¬ p false 3 6 := fun t => c582 h h12 h2 t h9 _x9 h10
  have h15 : ¬ p false 2 5 := fun t => c100 h h2 _x2 t h10 _x9 h0
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h19 : ¬ p true 1 4 := fun t => c167 h _x27 h4 t h6 h7 h17
  have h20 : ¬ p true 5 6 := fun t => c275 h _x27 h4 h3 h7 h18 t
  have h21 : ¬ p true 1 5 := fun t => c287 h _x27 h4 t h18 h7 h17
  have h22 : ¬ p true 3 5 := fun t => c279 h _x27 h4 h3 t h18 h16
  exact c1799 h _x25 h19 _x37 h8 h11 h21 h22 h20
theorem c15921 (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 2 4 := fun t => c15881 h t _x1 _x27 _x7
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c15917 h t _x1 _x27 _x7)
  have h6 : ¬ p true 4 6 := fun t => c155 h _x27 h2 h1 h5 h4 t
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 2 3 := fun t => c15889 h h7 _x25 t _x1 _x27 _x7
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : ¬ p true 0 3 := fun t => c15919 h t _x2 h0 _x25 _x1 _x27 _x7
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : ¬ p false 1 6 := fun t => c568 h h12 h15 h0 h7 t h10
  have h17 : ¬ p false 1 4 := fun t => c15920 h t _x2 _x37 _x25 _x1 _x27 _x7
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h13 h1 h17 t)
  have h20 : ¬ p true 3 6 := fun t => c167 h _x27 h2 h18 h4 h5 t
  have h21 : ¬ p false 2 6 := fun t => c662 h h12 _x2 t h7 h0 h19
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h20)
  have h23 : ¬ p false 1 3 := fun t => c608 h h12 h9 h7 h22 t h10
  have h24 : ¬ p false 2 5 := fun t => c648 h h9 _x2 t h19 h22 h7
  exact c1177 h _x1 h23 h17 h16 h8 h3 h24 h21
theorem c15922 (_x24 : p true 0 3) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c15921 h t _x37 _x25 _x1 _x27 _x7
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 2 4 := fun t => c15881 h t _x1 _x27 _x7
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c15917 h t _x1 _x27 _x7)
  have h9 : ¬ p true 4 6 := fun t => c155 h _x27 h5 h4 h8 h7 t
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : ¬ p true 1 6 := fun t => c15814 h h9 t _x25 _x36 h8 _x24 h5 _x27 _x7
  have h15 : ¬ p true 1 4 := fun t => c231 h _x27 _x24 h4 t h7 _x36
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h17 : ¬ p false 3 6 := fun t => c600 h h12 h3 h2 t h16 h10
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : ¬ p true 5 6 := fun t => c15791 h t h9 _x25 h18 h8 _x24 _x9 h5 _x27 _x7
  have h20 : ¬ p true 2 5 := fun t => c15882 h _x36 h15 h19 t _x24 h9 _x25 h7 h5 _x27 h4
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c15796 h t h15 h1 _x37 h19 h9 _x25 h18 h8 h5 _x27 h4)
  have h22 : p true 1 5 := Classical.byContradiction (fun t => c1800 h _x25 h15 _x37 h9 h11 t h20 h19)
  exact c363 h _x27 _x24 h21 h22 h13 _x36
theorem c15923 (_x42 : p true 5 6) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c15921 h t _x37 _x25 _x1 _x27 _x7
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p false 2 4 := fun t => c15881 h t _x1 _x27 _x7
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c15917 h t _x1 _x27 _x7)
  have h7 : ¬ p true 4 6 := fun t => c155 h _x27 h3 h2 h6 h5 t
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 3 5 := fun t => c263 h _x27 h3 h8 h6 t _x42
  have h10 : ¬ p true 2 5 := fun t => c275 h _x27 h3 h2 h6 t _x42
  have h11 : ¬ p true 1 5 := fun t => c323 h _x27 h1 h6 h2 t _x42
  exact c15763 h _x25 _x36 h7 h11 h9 _x37 _x39 h10 h1 h3 _x27 h2
theorem c15924 (_x36 : p true 2 6) (_x9 : p false 1 4) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c15921 h t _x37 _x25 _x1 _x27 _x7
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 2 4 := fun t => c15881 h t _x1 _x27 _x7
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c15917 h t _x1 _x27 _x7)
  have h8 : ¬ p true 4 6 := fun t => c155 h _x27 h4 h3 h7 h6 t
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p true 0 3 := fun t => c15922 h t _x36 _x9 _x37 _x25 _x1 _x27 _x7
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c568 h h12 h14 h2 h9 t h10
  have h16 : ¬ p false 3 6 := fun t => c582 h h12 h14 t h9 _x9 h10
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h19 : ¬ p true 1 4 := fun t => c167 h _x27 h4 t h6 h7 h18
  have h20 : ¬ p true 5 6 := fun t => c15923 h t h18 _x36 _x37 _x25 _x1 _x27 _x7
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c15766 h h8 _x36 h17 h20 _x37 h18 t h1 h7 h4 _x27 _x7)
  have h22 : p true 3 5 := Classical.byContradiction (fun t => c15796 h t h19 h1 _x37 h20 h8 _x25 h18 h7 h4 _x27 h3)
  exact c279 h _x27 h4 h3 h22 h21 _x36
theorem c15925 (_x18 : p false 3 6) (_x24 : p true 0 3) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c15917 h t _x1 _x27 _x7)
  have h3 : ¬ p false 2 4 := fun t => c15881 h t _x1 _x27 _x7
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h7
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 2 5 := fun t => c720 h h9 h1 h0 _x18 _x15 t
  have h12 : ¬ p false 1 6 := fun t => c600 h h9 h1 h0 _x18 t h6
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h15 : ¬ p true 5 6 := fun t => c275 h _x27 h5 h7 h2 h13 t
  have h16 : ¬ p true 3 5 := fun t => c365 h _x27 _x24 t h13 h10 h14
  have h17 : ¬ p true 1 5 := fun t => c359 h _x27 _x24 h2 h13 t h14
  have h18 : ¬ p true 1 4 := fun t => c239 h _x27 _x24 h2 h4 t h14
  exact c14367 h h18 h8 h16 h17 h14 h15 _x25 h2 h5 _x24 _x37
theorem c15926 (_x24 : p true 0 3) (_x9 : p false 1 4) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 2 6 := fun t => c15924 h t _x9 _x37 _x25 _x1 _x27 _x7
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : ¬ p false 0 2 := fun t => c15921 h t _x37 _x25 _x1 _x27 _x7
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 2 4 := fun t => c15881 h t _x1 _x27 _x7
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c15917 h t _x1 _x27 _x7)
  have h9 : ¬ p true 4 6 := fun t => c155 h _x27 h5 h4 h8 h7 t
  have h10 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p false 3 6 := fun t => c15925 h t _x24 h1 _x37 _x25 _x1 _x27 _x7
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p true 1 4 := fun t => c167 h _x27 h5 t h7 h8 h13
  have h15 : ¬ p true 5 6 := fun t => c15791 h t h9 _x25 h13 h8 _x24 _x9 h5 _x27 _x7
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c15796 h t h14 h3 _x37 h15 h9 _x25 h13 h8 h5 _x27 h4)
  have h17 : ¬ p true 2 5 := fun t => c267 h _x27 h5 h11 t h16 h13
  have h18 : ¬ p true 1 5 := fun t => c315 h _x27 h3 h11 t h16 h13
  exact c1800 h _x25 h14 _x37 h9 h10 h18 h17 h15
theorem c15927 (_x9 : p false 1 4) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c15921 h t _x37 _x25 _x1 _x27 _x7
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 2 4 := fun t => c15881 h t _x1 _x27 _x7
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c15917 h t _x1 _x27 _x7)
  have h8 : ¬ p true 4 6 := fun t => c155 h _x27 h4 h3 h7 h6 t
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p true 2 6 := fun t => c15924 h t _x9 _x37 _x25 _x1 _x27 _x7
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h15 : ¬ p true 0 3 := fun t => c15926 h t _x9 _x37 _x25 _x1 _x27 _x7
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c568 h h12 h16 h2 h9 t h10
  have h18 : ¬ p false 3 6 := fun t => c582 h h12 h16 t h9 _x9 h10
  have h19 : ¬ p false 2 5 := fun t => c688 h h12 h16 h2 h9 h14 t
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h23 : ¬ p true 1 4 := fun t => c167 h _x27 h4 t h6 h7 h21
  have h24 : ¬ p true 5 6 := fun t => c275 h _x27 h4 h3 h7 h22 t
  have h25 : ¬ p true 3 5 := fun t => c335 h _x27 h1 h22 t h3 h20
  exact c15796 h h25 h23 h1 _x37 h24 h8 _x25 h21 h7 h4 _x27 h3
theorem c15928 (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 2 4 := fun t => c15881 h t _x1 _x27 _x7
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c15917 h t _x1 _x27 _x7)
  have h5 : ¬ p true 4 6 := fun t => c155 h _x27 h1 h0 h4 h3 t
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 2 3 := fun t => c15889 h h6 _x25 t _x1 _x27 _x7
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h13 : ¬ p false 0 2 := fun t => c15921 h t _x37 _x25 _x1 _x27 _x7
  have h14 : ¬ p false 1 4 := fun t => c15927 h t _x37 _x25 _x1 _x27 _x7
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : ¬ p true 3 6 := fun t => c167 h _x27 h1 h15 h3 h4 t
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h18 : ¬ p false 1 3 := fun t => c608 h h11 h8 h6 h17 t h9
  have h19 : ¬ p false 1 6 := fun t => c600 h h11 h8 h12 h17 t h9
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c1181 h _x1 h18 h14 h19 h13 h7 h2 t)
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c1180 h _x1 h18 h14 h19 h13 h7 h2 t)
  exact c720 h h11 h8 h12 h17 h21 h20
theorem c15929 (_x9 : p false 1 4) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 2 4 := fun t => c15881 h t _x1 _x27 _x7
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c15917 h t _x1 _x27 _x7)
  have h8 : ¬ p true 4 6 := fun t => c155 h _x27 h4 h1 h7 h6 t
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c15928 h t _x25 _x1 _x27 _x7)
  have h13 : ¬ p true 3 6 := fun t => c147 h _x27 h4 h11 h6 h12 t
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p false 1 3 := fun t => c608 h h3 h10 h9 h14 t h0
  have h16 : ¬ p true 2 6 := fun t => c159 h _x27 h4 h1 h12 h6 t
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h18 : ¬ p false 0 2 := fun t => c462 h h3 t h17 h9 _x9 h0
  have h19 : ¬ p false 0 3 := fun t => c582 h h3 t h14 h9 _x9 h0
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h18 t)
  have h21 : ¬ p true 1 6 := fun t => c215 h _x27 h20 h6 h12 h1 t
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : ¬ p false 3 4 := fun t => c600 h h3 h10 t h14 h22 h0
  have h24 : ¬ p false 3 5 := fun t => c592 h h3 h10 _x9 h22 h14 t
  have h25 : ¬ p false 2 5 := fun t => c472 h h3 h10 _x9 h22 h17 t
  exact c1436 h h18 _x7 h5 h25 h19 h15 h23 h24
theorem c15931 (_x2 : p false 0 2) (_x17 : p false 3 5) (_x30 : p true 1 4) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x25 : ¬ p true 0 4) (_x41 : ¬ p true 4 6) (_x33 : p true 2 3) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : ¬ p false 2 5 := fun t => c648 h h2 _x2 t _x17 h0 h3
  have h6 : ¬ p false 4 5 := fun t => c660 h h2 _x2 h1 h0 _x17 t
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h9 : ¬ p true 5 6 := fun t => c275 h _x27 _x22 _x29 _x33 h7 t
  have h10 : ¬ p true 0 3 := fun t => c55 h t _x22 _x30 h8 h7 _x33
  have h11 : ¬ p true 0 2 := fun t => c41 h t _x22 _x29 _x37 h8 h7
  exact c1137 h h11 h10 _x25 h4 _x36 _x39 _x41 h9
theorem c15933 (_x35 : p true 2 5) (_x24 : p true 0 3) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x30 : p true 1 4) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x41 : ¬ p true 4 6) (_x22 : p true 0 1) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 1 5 := fun t => c101 h _x24 _x23 _x35 t _x30 _x37
  have h2 : ¬ p true 3 5 := fun t => c53 h _x23 _x22 _x30 _x37 t _x35
  have h3 : ¬ p true 4 5 := fun t => c41 h _x23 _x22 _x29 _x37 t _x35
  exact c1897 h h0 h1 h2 h3 _x32 _x36 _x39 _x41
theorem c15934 (_x38 : ¬ p true 3 5) (_x35 : ¬ p true 2 5) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x41 : ¬ p true 4 6) (_x33 : p true 2 3) (_x22 : p true 0 1) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c1907 h _x26 t _x35 _x38 _x32 _x36 _x39 _x41)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c1892 h _x26 _x35 _x38 t _x32 _x36 _x39 _x41)
  exact c69 h _x23 _x22 h0 h1 _x37 _x33
theorem c15935 (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 2 4 := fun t => c15881 h t _x1 _x27 _x7
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c15917 h t _x1 _x27 _x7)
  have h5 : ¬ p true 4 6 := fun t => c155 h _x27 h1 h0 h4 h3 t
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c15928 h t _x25 _x1 _x27 _x7)
  have h12 : ¬ p true 2 6 := fun t => c159 h _x27 h1 h0 h11 h3 t
  have h13 : ¬ p true 3 6 := fun t => c147 h _x27 h1 h9 h3 h11 t
  have h14 : ¬ p false 1 4 := fun t => c15929 h t _x25 _x1 _x27 _x7
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h9 h0 h14 t)
  have h17 : ¬ p false 0 2 := fun t => c15931 h t h16 h15 h13 h12 h11 _x25 h5 h4 h1 _x27 h0
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h19 : ¬ p true 1 6 := fun t => c215 h _x27 h18 h3 h11 h0 t
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h21 : ¬ p false 0 3 := fun t => c572 h h10 t h16 h7 h20 h6
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h21 t)
  have h23 : ¬ p true 2 5 := fun t => c15933 h t h22 h19 h18 h15 h13 h12 h11 h5 h1 h0
  have h24 : p true 3 5 := Classical.byContradiction (fun t => c15934 h t h23 h19 h18 h13 h12 h11 h5 h4 h1 h8)
  have h25 : ¬ p true 4 5 := fun t => c77 h h22 h18 h9 h15 t h24
  have h26 : ¬ p true 1 5 := fun t => c93 h h22 h18 h3 h15 t h24
  exact c1902 h h8 h26 h23 h25 h19 h12 h13 h5
theorem c15936 (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x16 : p false 3 4) (_x11 : p false 1 6) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x13 : ¬ p false 2 4) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 h0)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h5 : ¬ p false 0 3 := fun t => c568 h h3 t _x16 _x20 _x11 h4
  have h6 : ¬ p false 0 4 := fun t => c600 h h3 t _x16 _x18 _x11 h4
  have h7 : ¬ p false 2 5 := fun t => c9157 h _x18 _x16 _x6 _x1 h1 t _x15 _x11 h4 _x20
  exact c928 h _x1 h5 h6 _x6 _x7 _x13 h7 _x15
theorem c15937 (_x9 : p false 1 4) (_x16 : p false 3 4) (_x11 : p false 1 6) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x13 : ¬ p false 2 4) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h4 : ¬ p false 0 3 := fun t => c568 h h2 t _x16 _x20 _x11 h3
  have h5 : ¬ p false 0 4 := fun t => c600 h h2 t _x16 _x18 _x11 h3
  have h6 : ¬ p false 0 6 := fun t => c612 h t h2 h3 _x9 _x16 _x18
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h6 h0)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15936 h t h6 _x16 _x11 _x18 _x20 _x13 _x1 _x7)
  have h9 : ¬ p false 2 5 := fun t => c840 h h3 _x9 _x16 _x18 h8 t
  have h10 : ¬ p false 2 3 := fun t => c846 h h3 _x9 _x20 h8 t h7
  exact c931 h _x1 h4 h5 h6 _x7 h10 _x13 h9
theorem c15938 (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c15917 h t _x1 _x27 _x7)
  have h2 : ¬ p false 2 4 := fun t => c15881 h t _x1 _x27 _x7
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c15935 h t _x1 _x27 _x7)
  have h5 : ¬ p true 1 6 := fun t => c257 h _x27 h4 h3 h1 h0 t
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 3 6 := fun t => c255 h _x27 h4 h3 h7 h0 t
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p true 4 6 := fun t => c155 h _x27 h10 h0 h1 h3 t
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h14 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : ¬ p false 0 3 := fun t => c568 h h15 t _x16 h12 h6 h13
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : ¬ p false 1 4 := fun t => c15937 h t _x16 h6 h9 h12 h2 _x1 _x7
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h7 h0 h18 t)
  have h21 : ¬ p true 2 6 := fun t => c253 h _x27 h4 h19 h0 h1 t
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h21)
  have h23 : ¬ p false 0 2 := fun t => c662 h h15 t h22 h12 _x16 h20
  have h24 : p true 0 2 := Classical.byContradiction (fun t => c2 h h23 t)
  have h25 : ¬ p true 4 5 := fun t => c15879 h t h17 h24 h5 h11 h8 h21 h1 h4 h19 h10 _x7
  have h26 : ¬ p true 3 5 := fun t => c7536 h h24 h4 h21 t h25 h7 h3 h0 h19
  have h27 : ¬ p true 2 5 := fun t => c15880 h t h25 h17 h5 h11 h8 h21 h1 h4 h19 _x7
  exact c1892 h h14 h27 h26 h25 h5 h21 h8 h11
theorem c15939 (_x9 : p false 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x41 : ¬ p true 4 6) (_x34 : p true 2 4) (_x22 : p true 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p false 0 3 := fun t => c582 h h6 t h1 h2 _x9 h3
  have h9 : ¬ p false 0 2 := fun t => c462 h h6 t h0 h2 _x9 h3
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c15911 h _x41 t h11 _x32 _x37 _x36 h10 _x39 _x25 _x34 _x7)
  have h13 : ¬ p true 2 5 := fun t => c31 h _x25 _x22 h7 t h12 _x37
  have h14 : ¬ p true 1 5 := fun t => c127 h _x25 h10 h12 t h7 _x34
  have h15 : ¬ p true 4 5 := fun t => c29 h h10 _x22 h7 _x34 t h12
  exact c1902 h h5 h14 h13 h15 _x32 _x36 _x39 _x41
theorem c15940 (_x35 : p true 2 5) (_x24 : p true 0 3) (_x36 : ¬ p true 2 6) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x41 : ¬ p true 4 6) (_x34 : p true 2 4) (_x22 : p true 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 3 5 := fun t => c43 h _x25 _x22 h0 t _x35 _x34
  exact c15910 h _x35 _x41 h1 _x32 _x36 _x24 _x39 _x25 _x34 _x7
theorem c15941 (_x38 : ¬ p true 3 5) (_x35 : ¬ p true 2 5) (_x24 : p true 0 3) (_x36 : ¬ p true 2 6) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x41 : ¬ p true 4 6) (_x33 : p true 2 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c1907 h h1 t _x35 _x38 _x32 _x36 _x39 _x41)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c1892 h h1 _x35 _x38 t _x32 _x36 _x39 _x41)
  exact c117 h _x25 _x24 _x33 h2 h3 h4
theorem c15942 (_x24 : p true 0 3) (_x36 : ¬ p true 2 6) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x41 : ¬ p true 4 6) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x22 : p true 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 2 5 := fun t => c15940 h t _x24 _x36 _x32 _x39 _x25 _x41 _x34 _x22 _x7
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c15941 h t h3 _x24 _x36 _x32 _x39 _x25 _x41 _x33 _x7)
  have h5 : ¬ p true 1 5 := fun t => c127 h _x25 _x24 h4 t h2 _x34
  have h6 : ¬ p true 4 5 := fun t => c29 h _x24 _x22 h2 _x34 t h4
  exact c1902 h h1 h5 h3 h6 _x32 _x36 _x39 _x41
theorem c15943 (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 2 4 := fun t => c15881 h t _x1 _x27 _x7
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c15917 h t _x1 _x27 _x7)
  have h8 : ¬ p true 4 6 := fun t => c155 h _x27 h4 h1 h7 h6 t
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c15935 h t _x1 _x27 _x7)
  have h10 : ¬ p true 3 6 := fun t => c255 h _x27 h9 h6 h3 h1 t
  have h11 : ¬ p true 1 6 := fun t => c257 h _x27 h9 h6 h7 h1 t
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p false 3 4 := fun t => c15938 h t _x1 _x27 _x7
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : ¬ p true 2 6 := fun t => c159 h _x27 h4 h1 h14 h6 t
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h17 : ¬ p false 1 4 := fun t => c15939 h t h15 h14 h11 h10 h9 h8 h6 h4 _x7
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h3 h1 h17 t)
  have h19 : ¬ p true 0 3 := fun t => c15942 h t h15 h11 h10 h9 h8 h7 h6 h4 _x7
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h21 : ¬ p false 0 2 := fun t => c340 h h20 t h16 h12 h0 h18
  have h22 : p true 0 2 := Classical.byContradiction (fun t => c2 h h21 t)
  have h23 : ¬ p true 3 5 := fun t => c5844 h h20 h11 h9 h14 _x27 h1 h22 t
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c15934 h h23 t h11 h22 h10 h15 h14 h8 h7 h4 h2)
  have h25 : ¬ p true 4 5 := fun t => c37 h h9 h4 h1 h7 h24 t
  have h26 : ¬ p true 1 5 := fun t => c59 h h9 h4 t h24 h7 h14
  exact c1897 h h2 h26 h23 h25 h11 h15 h10 h8
theorem c15944 (_x17 : ¬ p false 3 5) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h4 h1 t _x17)
  have h7 : ¬ p true 0 2 := fun t => c5792 h _x12 h1 h5 t
  have h8 : ¬ p false 0 2 := fun t => c86 h h3 t _x12 _x16 h6 h0
  exact c2 h h8 h7
theorem c15945 (_x23 : p true 0 2) (_x38 : ¬ p true 3 5) (_x39 : p true 3 6) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c165 h _x23 _x22 _x29 _x39 t _x34
  have h1 : ¬ p true 5 6 := fun t => c285 h _x23 _x22 _x29 _x39 t _x35
  have h2 : ¬ p true 1 5 := fun t => c331 h _x27 _x23 _x35 t _x29 _x39
  exact c15759 h _x25 _x37 h0 h2 _x38 _x39 h1 _x23 _x27 _x29
theorem c15948 (_x41 : ¬ p true 4 6) (_x38 : ¬ p true 3 5) (_x2 : ¬ p false 0 2) (_x39 : p true 3 6) (_x13 : ¬ p false 2 4) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p true 1 5 := fun t => c331 h _x27 h2 h1 t h0 _x39
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c15759 h _x25 _x37 _x41 h3 _x38 _x39 t h2 _x27 h0)
  have h13 : ¬ p false 3 6 := fun t => c528 h h5 h6 h7 _x17 t h11
  have h14 : ¬ p false 1 6 := fun t => c542 h h9 h6 t h11 h4 _x17
  have h15 : ¬ p false 0 6 := fun t => c526 h t h6 h7 _x17 h4 h11
  have h16 : ¬ p true 0 3 := fun t => c347 h _x27 t h0 h10 h1 h12
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c1575 h _x2 _x7 _x13 _x14 h15 h14 h13 t)
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  exact c536 h h18 h6 h7 h17 h11 h4
theorem c15949 (_x20 : p false 4 6) (_x18 : ¬ p false 3 6) (_x3 : p false 0 3) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x13 : ¬ p false 2 4) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x1 : p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 1 6 := fun t => c542 h h3 _x1 t _x20 _x16 _x17
  have h5 : ¬ p false 0 6 := fun t => c526 h t _x1 h0 _x17 _x16 _x20
  have h6 : ¬ p false 5 6 := fun t => c524 h _x3 _x1 _x9 _x20 t _x17
  exact c1575 h _x2 _x7 _x13 _x14 h5 h4 _x18 h6
theorem c15950 (_x9 : p false 1 4) (_x39 : p true 3 6) (_x37 : ¬ p true 3 4) (_x12 : p false 2 3) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c15944 h t h3 _x12 _x7)
  have h5 : ¬ p false 2 4 := fun t => c62 h h1 h2 h0 h4 _x12 t
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : ¬ p false 2 5 := fun t => c58 h h1 h2 h0 t _x12 h3
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t h9
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p false 0 2 := fun t => c86 h h11 t _x12 h3 _x9 h0
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 3 5 := fun t => c5792 h _x12 h9 t h14
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c15948 h t h15 h13 _x39 h5 h4 h7 _x37 _x25 _x27 _x7)
  have h17 : ¬ p true 0 3 := fun t => c227 h _x27 t h9 h12 h6 h16
  have h18 : ¬ p true 4 5 := fun t => c773 h h9 h12 h8 t h16 _x39
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h21 : ¬ p false 3 6 := fun t => c15886 h t h20 h19 _x9 h1 _x12 h5 _x7
  have h22 : ¬ p false 4 6 := fun t => c15949 h t h21 h19 h13 _x9 h5 h4 h7 h3 h2 _x7
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c14163 h h21 h7 h20 h5 h13 h19 h22 t h0 h3 _x7)
  have h24 : ¬ p false 1 6 := fun t => c546 h h1 h2 t h23 h4 h3
  have h25 : ¬ p false 0 6 := fun t => c562 h t h19 h3 _x9 h0 h23
  exact c14411 h h7 h21 _x9 h25 h24 h5 h22 h11 h0 h3 _x7
theorem c15951 (_x39 : p true 3 6) (_x37 : ¬ p true 3 4) (_x12 : p false 2 3) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c15944 h t h3 _x12 _x7)
  have h5 : ¬ p false 2 4 := fun t => c62 h h1 h2 h0 h4 _x12 t
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : ¬ p false 2 5 := fun t => c58 h h1 h2 h0 t _x12 h3
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t h9
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p false 1 4 := fun t => c15950 h t _x39 _x37 _x12 _x25 _x27 _x7
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p true 0 2 := fun t => c211 h _x27 t h6 h14 h9 _x39
  have h16 : ¬ p true 5 6 := fun t => c825 h h14 h9 _x39 t h8 h6
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h19 : ¬ p false 0 3 := fun t => c4881 h h1 t h2 h17
  have h20 : ¬ p false 4 6 := fun t => c624 h h11 h17 _x12 h3 t h18
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c20 h h20 t)
  exact c227 h _x27 h21 h9 h12 h6 h22
theorem c15952 (_x37 : ¬ p true 3 4) (_x12 : p false 2 3) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : ¬ p false 2 5 := fun t => c58 h h0 h1 h2 t _x12 h7
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c15944 h t h7 _x12 _x7)
  have h11 : ¬ p false 2 4 := fun t => c62 h h0 h1 h2 h10 _x12 t
  have h12 : ¬ p true 3 6 := fun t => c15951 h t _x37 _x12 _x25 _x27 _x7
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p false 5 6 := fun t => c534 h h0 h1 h2 t h13 h7
  have h15 : ¬ p false 4 6 := fun t => c528 h h0 h1 h2 h10 h13 t
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c14188 h h13 t h15 h8 h11 h1 h5 h0 h14 h2 _x27 h7 _x7)
  have h18 : ¬ p true 0 3 := fun t => c347 h _x27 t h3 h6 h9 h16
  have h19 : ¬ p false 0 3 := fun t => c4881 h h0 t h1 h17
  exact c3 h h19 h18
theorem c15953 (_x13 : p false 2 4) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 3 5 := fun t => c62 h _x4 h0 h1 t _x12 _x13
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h6 t h2)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h5 h2 t h6)
  have h10 : ¬ p false 3 4 := fun t => c15944 h h6 t _x12 _x7
  have h11 : ¬ p true 0 2 := fun t => c5792 h _x12 h2 h7 t
  have h12 : ¬ p false 2 6 := fun t => c492 h h8 h4 h1 h9 _x13 t
  have h13 : ¬ p false 0 3 := fun t => c118 h h4 t _x12 _x13 h9 h1
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h16 : ¬ p false 5 6 := fun t => c13067 h _x4 _x13 h6 h14 t h1 h2
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : ¬ p true 2 5 := fun t => c347 h _x27 h15 h2 h5 t h17
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h20 : ¬ p false 4 6 := fun t => c406 h h8 h0 h1 h19 _x13 t
  have h21 : ¬ p false 1 6 := fun t => c478 h h8 _x4 _x13 h19 h1 t
  exact c8008 h h10 h12 h20 h1 h16 h21 h13 _x4 h4 _x13 h6
theorem c15954 (_x23 : p true 0 2) (_x17 : p false 3 5) (_x16 : p false 3 4) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 4 6 := fun t => c191 h _x27 _x23 h4 h1 _x37 t
  have h6 : ¬ p true 1 6 := fun t => c215 h _x27 _x23 _x34 _x37 h1 t
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  exact c542 h h3 h0 h8 h7 _x16 _x17
theorem c15955 (_x16 : p false 3 4) (_x12 : p false 2 3) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : ¬ p false 2 4 := fun t => c15953 h t _x12 h0 _x27 _x7
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c15952 h t _x12 _x25 _x27 _x7)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h6
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p false 2 5 := fun t => c58 h h0 h4 h5 t _x12 _x16
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c15944 h t _x16 _x12 _x7)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h13 : ¬ p true 0 2 := fun t => c15954 h t h11 _x16 h2 h3 _x27 _x7
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h15 : ¬ p false 0 3 := fun t => c4881 h h0 t h4 h14
  have h16 : ¬ p false 1 4 := fun t => c86 h h8 h14 _x12 _x16 t h5
  have h17 : ¬ p false 4 5 := fun t => c68 h h14 h4 h5 t _x16 _x12
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h21 : ¬ p true 4 6 := fun t => c227 h _x27 h18 h6 h9 h2 t
  have h22 : ¬ p true 1 6 := fun t => c245 h _x27 h18 h3 h2 h9 t
  have h23 : ¬ p true 2 6 := fun t => c231 h _x27 h18 h6 h19 h2 t
  have h24 : ¬ p true 5 6 := fun t => c347 h _x27 h18 h6 h9 h12 t
  have h25 : p true 0 1 := Classical.byContradiction (fun t => c1149 h t h13 _x25 h7 h22 h23 h21 h24)
  exact c33 h h18 h25 h9 h12 h20 h3
theorem c15956 (_x2 : p false 0 2) (_x9 : p false 1 4) (_x16 : ¬ p false 3 4) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 4 := fun t => c15953 h t _x12 _x4 _x27 _x7
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h h0 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 0 3 := fun t => c4881 h _x4 t h2 _x2
  have h7 : ¬ p false 3 5 := fun t => c88 h _x4 _x2 _x12 t h3 _x9
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h7 t h4)
  have h10 : ¬ p true 4 6 := fun t => c227 h _x27 h8 h4 h5 h1 t
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c176 h _x2 h2 _x9 h11 t _x12
  have h13 : ¬ p false 2 6 := fun t => c13325 h t h11 h0 _x4 _x12 h2 _x7
  have h14 : ¬ p false 2 5 := fun t => c450 h h9 _x2 t h3 _x9 h11
  have h15 : ¬ p false 1 3 := fun t => c202 h h9 _x2 _x12 t _x9 h11
  exact c1415 h _x7 h0 h14 h13 h6 h15 _x16 h12
theorem c15957 (_x2 : ¬ p false 0 2) (_x16 : ¬ p false 3 4) (_x37 : p true 3 4) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 4 := fun t => c15953 h t _x12 _x4 _x27 _x7
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h h0 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h9 : ¬ p true 4 6 := fun t => c191 h _x27 h8 h7 h4 _x37 t
  have h10 : ¬ p true 1 6 := fun t => c215 h _x27 h8 h1 _x37 h4 t
  have h11 : ¬ p true 3 5 := fun t => c5792 h _x12 h4 t h8
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h15 : ¬ p false 3 6 := fun t => c528 h _x4 h2 h3 h14 t h12
  have h16 : ¬ p false 2 6 := fun t => c13325 h t h12 h0 _x4 _x12 h2 _x7
  have h17 : ¬ p false 1 3 := fun t => c606 h h6 _x4 h12 h13 t h14
  have h18 : ¬ p false 0 3 := fun t => c572 h _x4 t h14 h3 h13 h12
  exact c1430 h _x2 _x7 h0 h16 h18 h17 _x16 h15
theorem c15958 (_x12 : p false 2 3) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c15952 h t _x12 _x25 _x27 _x7)
  have h5 : ¬ p false 2 4 := fun t => c15953 h t _x12 h0 _x27 _x7
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : ¬ p false 3 4 := fun t => c15955 h t _x12 _x25 _x27 _x7
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c15957 h t h7 h4 _x12 h0 _x27 _x7)
  have h9 : ¬ p false 0 3 := fun t => c4881 h h0 t h1 h8
  have h10 : ¬ p false 1 4 := fun t => c15956 h h8 t h7 _x12 h0 _x27 _x7
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h13 : ¬ p true 4 6 := fun t => c227 h _x27 h11 h2 h3 h6 t
  have h14 : ¬ p true 2 6 := fun t => c243 h _x27 h11 h4 h12 h3 t
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  exact c13325 h h16 h15 h5 h0 _x12 h1 _x7
theorem c15959 (_x2 : p false 0 2) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c15958 h t _x25 _x27 _x7
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p false 3 5 := fun t => c64 h _x2 h2 h3 t _x16 _x13
  have h9 : ¬ p false 0 3 := fun t => c4881 h h1 t h2 _x2
  have h10 : ¬ p false 5 6 := fun t => c13067 h h1 _x13 h8 _x2 t h3 h4
  have h11 : ¬ p false 1 3 := fun t => c94 h h6 _x2 _x13 _x16 t h3
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h8 t h4)
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h15 : ¬ p false 2 6 := fun t => c492 h h12 h6 h3 _x9 _x13 t
  have h16 : ¬ p true 2 5 := fun t => c347 h _x27 h13 h4 h7 t h14
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h18 : ¬ p false 4 6 := fun t => c406 h h12 h2 h3 h17 _x13 t
  have h19 : ¬ p false 1 6 := fun t => c478 h h12 h1 _x13 h17 h3 t
  exact c1727 h h9 h11 h0 h8 h19 h15 h18 h10
theorem c15960 (_x3 : p false 0 3) (_x24 : p true 0 3) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 2 5 := fun t => c60 h _x3 h0 h1 t _x13 _x16
  have h5 : ¬ p false 5 6 := fun t => c536 h _x3 h0 h1 t _x20 _x16
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  exact c347 h _x27 _x24 h2 h3 h6 h7
theorem c15961 (_x35 : p true 2 5) (_x24 : p true 0 3) (_x41 : ¬ p true 4 6) (_x20 : p false 4 6) (_x2 : ¬ p false 0 2) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p false 0 3 := fun t => c15960 h t _x24 _x20 h1 h0 _x27 _x7
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h7
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p true 5 6 := fun t => c347 h _x27 _x24 h7 h10 _x35 t
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 1 3 := fun t => c504 h h9 h5 t h0 _x20 h12
  have h14 : ¬ p false 3 6 := fun t => c534 h h4 h5 h6 h12 t h0
  have h15 : ¬ p false 2 6 := fun t => c414 h h4 h5 h6 h12 t h1
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c15810 h t _x34 _x37 h11 _x41 _x25 h16 _x24 _x27 h7)
  have h18 : ¬ p true 1 6 := fun t => c335 h _x27 h3 _x35 h17 h7 t
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : ¬ p false 2 5 := fun t => c422 h h9 h5 h19 _x20 h1 t
  have h21 : ¬ p false 3 5 := fun t => c546 h h4 h5 h19 h12 t h0
  exact c1424 h _x2 _x7 h20 h15 h2 h13 h21 h14
theorem c15962 (_x42 : p true 5 6) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x24 : p true 0 3) (_x41 : ¬ p true 4 6) (_x23 : p true 0 2) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c15958 h t _x25 _x27 _x7
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 3 5 := fun t => c321 h _x24 _x23 h4 _x32 _x42 t
  have h6 : ¬ p true 1 5 := fun t => c355 h _x27 _x24 h1 h4 t _x42
  exact c1796 h _x25 _x34 _x37 _x41 h3 h6 _x35 h5
theorem c15963 (_x24 : p true 0 3) (_x41 : ¬ p true 4 6) (_x20 : p false 4 6) (_x2 : ¬ p false 0 2) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 2 5 := fun t => c15961 h t _x24 _x41 _x20 _x2 _x34 _x37 _x25 _x27 _x7
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : ¬ p false 0 6 := fun t => c406 h t h3 h4 h10 h1 _x20
  have h12 : ¬ p false 1 6 := fun t => c422 h h7 h3 t _x20 h1 h10
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h11 h5)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h15 : ¬ p false 3 6 := fun t => c528 h h2 h3 h4 h13 t _x20
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : ¬ p true 5 6 := fun t => c15962 h t h14 h9 _x24 _x41 h0 _x34 _x37 _x25 _x27 _x7
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c1795 h _x25 _x34 _x37 _x41 h6 t h9 h17)
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c13572 h _x34 h6 h16 _x25 h9 t h17 _x24 h0 _x37 h8)
  exact c315 h _x27 h0 h8 h18 h19 h16
theorem c15964 (_x3 : p false 0 3) (_x20 : p false 4 6) (_x23 : p true 0 2) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 2 5 := fun t => c60 h _x3 h0 h1 t _x13 _x16
  have h6 : ¬ p false 1 6 := fun t => c568 h h4 _x3 _x16 _x20 t h1
  have h7 : ¬ p false 5 6 := fun t => c536 h _x3 h0 h1 t _x20 _x16
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h10 : ¬ p false 3 5 := fun t => c14135 h t h5 _x3 _x13 h0 _x20 _x4 h7 h1 _x16 _x7
  have h11 : ¬ p true 3 5 := fun t => c335 h _x27 _x23 h8 t h2 h9
  exact c17 h h10 h11
theorem c15965 (_x35 : p true 2 5) (_x30 : ¬ p true 1 4) (_x20 : p false 4 6) (_x2 : ¬ p false 0 2) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x4 : p false 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p false 0 3 := fun t => c15964 h t _x20 h2 h1 h0 _x4 _x27 _x7
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h7
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p true 5 6 := fun t => c347 h _x27 h4 h7 h10 _x35 t
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 1 3 := fun t => c504 h h9 h5 t h0 _x20 h12
  have h14 : ¬ p false 3 6 := fun t => c534 h _x4 h5 h6 h12 t h0
  have h15 : ¬ p false 2 6 := fun t => c414 h _x4 h5 h6 h12 t h1
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h17 : ¬ p true 1 5 := fun t => c331 h _x27 h2 _x35 t h7 h16
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c10370 h _x37 _x30 h17 t h11 h2 h16 h10 _x34 h7)
  have h19 : ¬ p true 1 6 := fun t => c335 h _x27 h2 _x35 h18 h7 t
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h21 : ¬ p false 2 5 := fun t => c422 h h9 h5 h20 _x20 h1 t
  have h22 : ¬ p false 3 5 := fun t => c546 h _x4 h5 h20 h12 t h0
  exact c1424 h _x2 _x7 h21 h15 h3 h13 h22 h14
theorem c15966 (_x20 : p false 4 6) (_x2 : ¬ p false 0 2) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 2 3 := fun t => c15958 h t _x25 _x27 _x7
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h8
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p false 0 3 := fun t => c15964 h t _x20 h0 h1 h2 h5 _x27 _x7
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c15963 h h13 t _x20 _x2 _x34 _x37 _x25 _x27 _x7)
  have h15 : ¬ p true 1 4 := fun t => c235 h _x27 h13 h4 h11 t h14
  have h16 : ¬ p true 2 5 := fun t => c15965 h t h15 _x20 _x2 _x34 _x37 h5 _x27 _x7
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h18 : ¬ p false 2 6 := fun t => c408 h h5 h6 h7 h17 t _x20
  have h19 : ¬ p false 1 6 := fun t => c422 h h10 h6 t _x20 h1 h17
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c14382 h _x34 h15 h16 t _x25 h9 h13 h20 _x27 _x37 h11)
  have h23 : ¬ p true 3 5 := fun t => c321 h h13 h0 h11 h21 h22 t
  have h24 : ¬ p true 1 5 := fun t => c355 h _x27 h13 h4 h11 t h22
  exact c1811 h _x25 h15 _x34 _x37 h9 h24 h16 h23
theorem c15967 (_x35 : p true 2 5) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p false 0 2 := fun t => c15959 h t _x9 h2 h1 _x25 _x27 _x7
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p false 2 3 := fun t => c15958 h t _x25 _x27 _x7
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : ¬ p false 4 6 := fun t => c15966 h t h3 _x34 _x37 _x25 _x27 _x7
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p true 1 4 := fun t => c203 h _x27 h4 h6 h0 t h8
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h16 : ¬ p true 5 6 := fun t => c347 h _x27 _x24 h0 h15 _x35 t
  have h17 : ¬ p true 4 5 := fun t => c675 h _x27 _x24 h6 _x35 t h8
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h20 : ¬ p false 3 6 := fun t => c534 h h10 h11 h12 h18 t h1
  have h21 : ¬ p false 2 6 := fun t => c414 h h10 h11 h12 h18 t h2
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h23 : ¬ p true 1 5 := fun t => c331 h _x27 h4 _x35 t h0 h22
  have h24 : p true 3 5 := Classical.byContradiction (fun t => c10370 h _x37 h9 h23 t h16 h4 h22 h15 _x34 h0)
  have h25 : ¬ p true 1 6 := fun t => c335 h _x27 h4 _x35 h24 h0 t
  have h26 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h25)
  have h27 : ¬ p false 3 5 := fun t => c546 h h10 h11 h26 h18 t h1
  have h28 : ¬ p false 0 6 := fun t => c10968 h h26 h12 h1 h20 h19 _x7 _x9 h27 h21 h2 t h14
  exact c6727 h h27 h28 h0
theorem c15968 (_x38 : ¬ p true 3 5) (_x35 : ¬ p true 2 5) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c15958 h t _x25 _x27 _x7
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c1808 h _x25 _x30 _x34 _x37 h3 _x35 _x38 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c1811 h _x25 _x30 _x34 _x37 h3 t _x35 _x38)
  exact c355 h _x27 _x24 h1 h4 h6 h5
theorem c15969 (_x24 : p true 0 3) (_x9 : p false 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p false 0 2 := fun t => c15959 h t _x9 h2 h1 _x25 _x27 _x7
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p false 2 3 := fun t => c15958 h t _x25 _x27 _x7
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : ¬ p false 4 6 := fun t => c15966 h t h3 _x34 _x37 _x25 _x27 _x7
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p true 1 4 := fun t => c203 h _x27 h4 h6 h0 t h8
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h15 : ¬ p true 2 5 := fun t => c15967 h t _x24 _x9 _x34 _x37 _x25 _x27 _x7
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c15968 h t h15 _x24 h9 _x34 _x37 _x25 _x27 _x7)
  have h17 : ¬ p true 5 6 := fun t => c311 h _x27 h4 h14 h0 h16 t
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h19 : ¬ p true 2 6 := fun t => c14382 h _x34 h9 h15 h17 _x25 h13 _x24 t _x27 _x37 h14
  have h20 : ¬ p false 2 6 := fun t => c414 h h10 h11 h12 h18 t h2
  exact c15 h h20 h19
theorem c15970 (_x11 : ¬ p false 1 6) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x3 : p false 0 3) (_x20 : ¬ p false 4 6) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h6 : ¬ p true 4 5 := fun t => c795 h h5 h4 h2 h0 t h1
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c14815 h t _x11 _x12 _x20 h7 _x2 _x14 _x1 _x3 _x9 _x7)
  have h9 : ¬ p false 5 6 := fun t => c514 h h8 _x1 _x9 _x16 _x17 t
  have h10 : ¬ p false 3 6 := fun t => c590 h h8 _x4 _x9 h3 _x17 t
  exact c1577 h _x2 _x7 _x12 _x14 _x11 h10 _x20 h9
theorem c15971 (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x3 : p false 0 3) (_x20 : ¬ p false 4 6) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c15970 h t _x17 _x14 _x3 _x20 _x2 _x9 _x16 _x12 _x4 _x1 _x7)
  have h5 : ¬ p false 5 6 := fun t => c546 h _x4 _x1 h4 t _x17 _x16
  have h6 : ¬ p false 3 6 := fun t => c600 h h3 _x4 _x16 t h4 h0
  have h7 : ¬ p false 0 6 := fun t => c598 h t _x4 _x16 _x17 h0 h4
  exact c1578 h _x2 _x7 _x12 _x14 h7 h6 _x20 h5
theorem c15972 (_x9 : p false 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p false 2 3 := fun t => c15958 h t _x25 _x27 _x7
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p false 0 2 := fun t => c15959 h t _x9 h0 h1 _x25 _x27 _x7
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p false 4 6 := fun t => c15966 h t h8 _x34 _x37 _x25 _x27 _x7
  have h11 : ¬ p true 0 3 := fun t => c15969 h t _x9 _x34 _x37 _x25 _x27 _x7
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : ¬ p false 2 5 := fun t => c60 h h12 h4 h5 t h0 h1
  have h14 : ¬ p false 3 5 := fun t => c15971 h t h13 h12 h10 h8 _x9 h1 h2 h3 h4 _x7
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h16 : ¬ p false 5 6 := fun t => c8418 h h14 t h7 h12 h1 h5 h6
  have h17 : ¬ p true 5 6 := fun t => c311 h _x27 h9 h7 h6 h15 t
  exact c21 h h16 h17
theorem c15973 (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p false 2 3 := fun t => c15958 h t _x25 _x27 _x7
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : ¬ p false 1 4 := fun t => c15972 h t _x34 _x37 _x25 _x27 _x7
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h6 h5 h8 t)
  have h11 : ¬ p false 0 2 := fun t => c64 h t h3 h4 h10 h0 h7
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p false 4 6 := fun t => c15966 h t h11 _x34 _x37 _x25 _x27 _x7
  have h14 : ¬ p true 4 6 := fun t => c203 h _x27 h12 h2 h5 h9 t
  exact c20 h h13 h14
theorem c15974 (_x35 : p true 2 5) (_x24 : p true 0 3) (_x2 : ¬ p false 0 2) (_x13 : p false 2 4) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c15973 h t _x37 _x25 _x27 _x7)
  have h6 : ¬ p true 4 6 := fun t => c227 h _x27 _x24 h3 h4 h5 t
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 0 3 := fun t => c15964 h t h7 h2 _x13 h1 h0 _x27 _x7
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p true 5 6 := fun t => c347 h _x27 _x24 h3 h4 _x35 t
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p false 1 3 := fun t => c504 h h12 h9 t h1 h7 h14
  have h16 : ¬ p false 3 6 := fun t => c534 h h0 h9 h10 h14 t h1
  have h17 : ¬ p false 2 6 := fun t => c414 h h0 h9 h10 h14 t _x13
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h19 : ¬ p true 1 5 := fun t => c331 h _x27 h2 _x35 t h3 h18
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c15759 h _x25 _x37 h6 h19 t h18 h13 h2 _x27 h3)
  have h21 : ¬ p true 1 6 := fun t => c335 h _x27 h2 _x35 h20 h3 t
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : ¬ p false 2 5 := fun t => c422 h h12 h9 h22 h7 _x13 t
  have h24 : ¬ p false 3 5 := fun t => c546 h h0 h9 h22 h14 t h1
  exact c1424 h _x2 _x7 h23 h17 h8 h15 h24 h16
theorem c15975 (_x38 : ¬ p true 3 5) (_x35 : ¬ p true 2 5) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c15973 h t _x37 _x25 _x27 _x7)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 4 6 := fun t => c227 h _x27 _x24 h0 h3 h1 t
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h9 : ¬ p false 2 6 := fun t => c408 h h7 h2 h6 h8 t h5
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : ¬ p true 1 4 := fun t => c231 h _x27 _x24 h0 t h1 h10
  have h12 : ¬ p false 2 3 := fun t => c15958 h t _x25 _x27 _x7
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c1798 h _x25 h11 _x37 h4 h14 _x35 _x38 t)
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c1801 h _x25 h11 _x37 h4 h14 t _x35 _x38)
  exact c355 h _x27 _x24 h13 h3 h16 h15
theorem c15976 (_x24 : p true 0 3) (_x2 : ¬ p false 0 2) (_x13 : p false 2 4) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c15973 h t _x37 _x25 _x27 _x7)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 4 6 := fun t => c227 h _x27 _x24 h5 h7 h1 t
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p true 2 5 := fun t => c15974 h t _x24 _x2 _x13 _x37 _x25 _x27 _x7
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : ¬ p false 2 6 := fun t => c408 h h2 h3 h4 h11 t h9
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p true 1 4 := fun t => c231 h _x27 _x24 h5 t h1 h13
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c15975 h t h10 _x24 _x37 _x25 _x27 _x7)
  have h16 : ¬ p true 5 6 := fun t => c311 h _x27 h0 h7 h5 h15 t
  have h17 : ¬ p true 1 5 := fun t => c363 h _x27 _x24 h15 t h7 h13
  exact c1800 h _x25 h14 _x37 h8 h6 h17 h10 h16
theorem c15977 (_x13 : p false 2 4) (_x9 : p false 1 4) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c15973 h t _x37 _x25 _x27 _x7)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p false 2 3 := fun t => c15958 h t _x25 _x27 _x7
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p false 0 2 := fun t => c15959 h t _x9 _x13 h1 _x25 _x27 _x7
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p true 0 3 := fun t => c15976 h t h8 _x13 _x37 _x25 _x27 _x7
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : ¬ p false 2 5 := fun t => c60 h h11 h4 h5 t _x13 h1
  have h13 : ¬ p false 4 6 := fun t => c15964 h h11 t h9 _x13 h1 h3 _x27 _x7
  have h14 : ¬ p false 3 5 := fun t => c15971 h t h12 h11 h13 h8 _x9 h1 h2 h3 h4 _x7
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h17 : ¬ p false 5 6 := fun t => c8418 h h14 t h7 h11 h1 h5 h6
  have h18 : ¬ p true 5 6 := fun t => c765 h h6 h7 h0 h15 t h16
  exact c21 h h17 h18
theorem c15978 (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c15973 h t _x37 _x25 _x27 _x7)
  have h2 : ¬ p true 1 4 := fun t => c231 h _x27 _x24 h0 t h1 _x36
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 4 6 := fun t => c227 h _x27 _x24 h0 h3 h1 t
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c15975 h _x38 t _x24 _x37 _x25 _x27 _x7)
  have h7 : ¬ p true 5 6 := fun t => c347 h _x27 _x24 h0 h3 h6 t
  have h8 : ¬ p true 1 5 := fun t => c351 h _x27 _x24 h0 t h6 _x36
  exact c1799 h _x25 h2 _x37 h4 h5 h8 _x38 h7
theorem c15979 (_x35 : p true 2 5) (_x38 : p true 3 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x24 : p true 0 3) (_x13 : ¬ p false 2 4) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h4 : ¬ p false 2 6 := fun t => c462 h h2 _x2 t _x20 _x9 h3
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h6 : ¬ p false 0 3 := fun t => c4881 h _x4 t h5 _x2
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 5 6 := fun t => c347 h _x27 _x24 h0 h7 _x35 t
  have h9 : ¬ p true 1 6 := fun t => c365 h _x27 _x24 _x38 _x35 h7 t
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h12 : ¬ p false 2 5 := fun t => c404 h _x2 h5 _x9 _x20 h10 t
  have h13 : ¬ p false 1 3 := fun t => c504 h h2 h5 t _x16 _x20 h10
  have h14 : ¬ p false 3 6 := fun t => c534 h _x4 h5 h3 h10 t _x16
  have h15 : ¬ p false 3 5 := fun t => c546 h _x4 h5 h11 h10 t _x16
  exact c1414 h _x7 _x13 h12 h4 h6 h13 h15 h14
theorem c15980 (_x2 : p false 0 2) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c15973 h t _x37 _x25 _x27 _x7)
  have h3 : ¬ p true 4 6 := fun t => c227 h _x27 _x24 h0 h1 h2 t
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 2 4 := fun t => c15977 h t _x9 _x37 _x25 _x27 _x7
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 2 6 := fun t => c462 h h11 _x2 t h4 _x9 h9
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c15978 h t h13 _x24 _x37 _x25 _x27 _x7)
  have h15 : ¬ p true 2 5 := fun t => c15979 h t h14 _x2 h4 _x24 h5 _x9 h6 h7 _x27 _x7
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 0 6 := fun t => c450 h t _x2 h16 h9 _x9 h4
  have h18 : ¬ p false 3 5 := fun t => c52 h _x2 h8 _x9 h6 t h16
  exact c6727 h h18 h17 h0
theorem c15981 (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c15973 h t _x37 _x25 _x27 _x7)
  have h3 : ¬ p true 4 6 := fun t => c227 h _x27 _x24 h0 h1 h2 t
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 2 3 := fun t => c15958 h t _x25 _x27 _x7
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c15975 h _x38 t _x24 _x37 _x25 _x27 _x7)
  have h12 : ¬ p false 3 6 := fun t => c528 h h7 h8 h9 h10 t h4
  have h13 : ¬ p true 5 6 := fun t => c347 h _x27 _x24 h0 h1 h11 t
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h15 : ¬ p true 1 5 := fun t => c15743 h h11 h3 _x24 _x25 h6 h13 _x27 h14 t h0
  exact c15759 h _x25 _x37 h3 h15 _x38 h14 h13 _x23 _x27 h0
theorem c15982 (_x24 : p true 0 3) (_x9 : p false 1 4) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 4 := fun t => c15977 h t _x9 _x37 _x25 _x27 _x7
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c15973 h t _x37 _x25 _x27 _x7)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 2 3 := fun t => c15958 h t _x25 _x27 _x7
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h7
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p true 4 6 := fun t => c227 h _x27 _x24 h7 h10 h1 t
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p false 0 2 := fun t => c15980 h t _x24 _x9 _x37 _x25 _x27 _x7
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c15981 h t h14 _x24 _x37 _x25 _x27 _x7)
  have h16 : ¬ p true 5 6 := fun t => c311 h _x27 h14 h10 h7 h15 t
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p false 0 3 := fun t => c536 h t h5 h6 h17 h12 h2
  have h19 : ¬ p false 1 3 := fun t => c504 h h9 h5 t h2 h12 h17
  have h20 : ¬ p false 3 6 := fun t => c534 h h4 h5 h6 h17 t h2
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h22 : ¬ p true 1 4 := fun t => c211 h _x27 h14 h1 t h7 h21
  have h23 : ¬ p true 1 5 := fun t => c315 h _x27 h14 h10 t h15 h21
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c1800 h _x25 h22 _x37 h11 h8 h23 t h16)
  have h25 : ¬ p true 1 6 := fun t => c365 h _x27 _x24 h15 h24 h10 t
  have h26 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h25)
  have h27 : ¬ p false 3 5 := fun t => c546 h h4 h5 h26 h17 t h2
  have h28 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h27 t h7)
  have h29 : p false 2 5 := Classical.byContradiction (fun t => c1434 h h13 _x7 h0 t h18 h19 h27 h20)
  have h30 : ¬ p false 2 6 := fun t => c14622 h h29 h3 t h18 h20 h27 h9 h12 h28 h4 _x9 _x7
  exact c1429 h h13 _x7 h0 h30 h18 h19 h27 h20
theorem c15983 (_x20 : p false 4 6) (_x2 : ¬ p false 0 2) (_x3 : p false 0 3) (_x13 : ¬ p false 2 4) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x12 : ¬ p false 2 3) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p false 1 6 := fun t => c568 h h5 _x3 _x16 _x20 t h2
  have h8 : ¬ p false 5 6 := fun t => c536 h _x3 h1 h2 t _x20 _x16
  have h9 : ¬ p false 3 6 := fun t => c582 h h5 _x3 t _x20 _x9 h2
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c1585 h _x2 _x7 _x12 _x13 t h7 h9 h8)
  have h12 : ¬ p true 3 5 := fun t => c311 h _x27 h0 h6 h3 t h10
  have h13 : ¬ p false 3 5 := fun t => c570 h h11 _x3 t h2 _x9 _x20
  exact c17 h h13 h12
theorem c15984 (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x3 : p false 0 3) (_x13 : ¬ p false 2 4) (_x16 : p false 3 4) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h2 : ¬ p false 0 2 := fun t => c4881 h h0 _x3 h1 t
  have h3 : ¬ p false 2 3 := fun t => c15958 h t _x25 _x27 _x7
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c14205 h t h3 _x20 _x13 _x3 h1 h7 h0 _x21 h4 _x27 _x16 _x7
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c1582 h h2 _x7 h3 _x13 t h8 _x20 _x21)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c1583 h h2 _x7 h3 _x13 t h8 _x20 _x21)
  exact c598 h h10 h0 _x16 _x17 h4 h9
theorem c15985 (_x17 : p false 3 5) (_x3 : p false 0 3) (_x13 : ¬ p false 2 4) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c15958 h t _x25 _x27 _x7
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h3 : ¬ p false 0 2 := fun t => c4881 h h1 _x3 h2 t
  have h4 : ¬ p false 4 6 := fun t => c15983 h t h3 _x3 _x13 _x9 _x16 h0 _x27 _x7
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c15971 h _x17 t _x3 h4 h3 _x9 _x16 h0 h1 h2 _x7)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c15984 h t _x17 h4 _x3 _x13 _x16 _x25 _x27 _x7)
  have h8 : ¬ p false 3 6 := fun t => c534 h h1 h2 h5 h7 t _x16
  have h9 : ¬ p false 0 6 := fun t => c562 h t _x3 _x16 _x9 h5 h7
  exact c8548 h h1 h0 _x9 h7 h8 h6 h2 _x17 h9 _x3
theorem c15986 (_x9 : p false 1 4) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 2 4 := fun t => c15977 h t _x9 _x37 _x25 _x27 _x7
  have h7 : ¬ p true 0 3 := fun t => c15982 h t _x9 _x37 _x25 _x27 _x7
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : ¬ p false 0 2 := fun t => c4881 h h1 h8 h2 t
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : ¬ p false 3 5 := fun t => c15985 h t h8 h6 _x9 h0 _x25 _x27 _x7
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : ¬ p false 5 6 := fun t => c8418 h h11 t h5 h8 h0 h3 h4
  have h14 : ¬ p true 5 6 := fun t => c311 h _x27 h10 h5 h4 h12 t
  exact c21 h h13 h14
theorem c15987 (_x24 : p true 0 3) (_x17 : p false 3 5) (_x30 : p true 1 4) (_x34 : p true 2 4) (_x16 : p false 3 4) (_x33 : p true 2 3) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 4 6 := fun t => c227 h _x27 _x24 h1 h4 _x34 t
  have h6 : ¬ p true 1 6 := fun t => c239 h _x27 _x24 _x33 _x34 _x30 t
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  exact c542 h h3 h0 h8 h7 _x16 _x17
theorem c15988 (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c15958 h t _x25 _x27 _x7
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c15973 h t _x37 _x25 _x27 _x7)
  have h9 : ¬ p false 1 4 := fun t => c15986 h t _x37 _x25 _x27 _x7
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h6 h5 h9 t)
  have h12 : ¬ p true 0 3 := fun t => c15987 h t h11 h10 h8 h7 h1 _x27 _x7
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p false 0 2 := fun t => c4881 h h2 h13 h3 t
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : ¬ p true 3 6 := fun t => c211 h _x27 h15 h8 h10 h5 t
  have h17 : ¬ p true 4 6 := fun t => c203 h _x27 h15 h1 h5 h10 t
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  exact c528 h h2 h3 h4 h11 h18 h19
theorem c15989 (_x2 : p false 0 2) (_x16 : p false 3 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c15988 h t _x25 _x27 _x7)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p false 2 4 := fun t => c15959 h _x2 _x9 t _x16 _x25 _x27 _x7
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h10 : ¬ p true 4 6 := fun t => c227 h _x27 _x24 h4 h7 h9 t
  have h11 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 h0 h9 h7 t
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h14 : ¬ p false 2 6 := fun t => c462 h h6 _x2 t h12 _x9 h3
  have h15 : ¬ p false 3 5 := fun t => c542 h h6 h2 h13 h12 _x16 t
  have h16 : ¬ p false 3 6 := fun t => c600 h h6 h1 _x16 t h13 h3
  have h17 : ¬ p false 2 5 := fun t => c452 h h1 _x2 t h3 h13 h12
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h15 t h4)
  exact c11409 h _x16 h17 h12 _x7 h3 h13 h16 h14 h15 h8 h18 h6
theorem c15990 (_x38 : ¬ p true 3 5) (_x30 : ¬ p true 1 4) (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c15958 h t _x25 _x27 _x7
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c15813 h _x38 _x30 _x34 t _x41 _x32 _x25 h1 _x24 _x27 h3)
  have h6 : ¬ p true 2 5 := fun t => c347 h _x27 _x24 h2 h4 t h5
  have h7 : ¬ p true 1 5 := fun t => c355 h _x27 _x24 h1 h4 t h5
  exact c1806 h _x25 _x30 _x34 _x41 h3 h7 h6 _x38
theorem c15991 (_x17 : p false 3 5) (_x23 : p true 0 2) (_x16 : p false 3 4) (_x24 : p true 0 3) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c15988 h t _x25 _x27 _x7)
  have h3 : ¬ p true 4 6 := fun t => c191 h _x27 _x23 h1 h0 h2 t
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p true 2 4 := fun t => c15954 h _x23 _x17 _x16 t h2 _x27 _x7
  have h11 : ¬ p false 3 6 := fun t => c528 h h5 h6 h7 _x17 t h4
  have h12 : ¬ p false 1 6 := fun t => c542 h h9 h6 t h4 _x16 _x17
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h15 : ¬ p true 1 4 := fun t => c195 h _x27 _x23 h1 t h2 h13
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c15990 h t h15 h14 h10 h3 _x24 _x25 _x27 _x7)
  have h17 : ¬ p true 5 6 := fun t => c311 h _x27 _x23 h1 h0 h16 t
  have h18 : ¬ p true 1 5 := fun t => c315 h _x27 _x23 h1 t h16 h13
  have h19 : ¬ p true 2 5 := fun t => c335 h _x27 _x23 t h16 h0 h14
  exact c1805 h _x25 h15 h10 h3 h8 h18 h19 h17
theorem c15992 (_x34 : ¬ p true 2 4) (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x18 : ¬ p false 3 6) (_x17 : ¬ p false 3 5) (_x41 : ¬ p true 4 6) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x33 : p true 2 3) (_x1 : p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t h1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : ¬ p false 2 5 := fun t => c10658 h _x41 _x1 _x33 h0 _x17 t _x34 h2 h1
  have h8 : ¬ p false 2 6 := fun t => c492 h h2 h5 h3 _x9 h6 t
  exact c1424 h _x2 _x7 h7 h8 _x3 _x8 _x17 _x18
theorem c15993 (_x13 : p false 2 4) (_x19 : p false 4 5) (_x11 : p false 1 6) (_x17 : ¬ p false 3 5) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t h1)
  have h5 : ¬ p false 3 6 := fun t => c612 h h4 h3 h0 _x9 _x16 t
  have h6 : ¬ p false 2 6 := fun t => c492 h h4 h3 h0 _x9 _x13 t
  exact c10968 h _x11 h0 _x16 h5 _x19 _x7 _x9 _x17 h6 _x13 h4 h3
theorem c15994 (_x16 : p false 3 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c15988 h t _x25 _x27 _x7)
  have h1 : ¬ p false 2 3 := fun t => c15958 h t _x25 _x27 _x7
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h6
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p false 0 2 := fun t => c15989 h t _x16 _x24 _x9 _x25 _x27 _x7
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p true 4 6 := fun t => c191 h _x27 h11 h9 h6 h0 t
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p false 3 5 := fun t => c15991 h t h11 _x16 _x24 _x25 _x27 _x7
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h14 t h6)
  have h17 : ¬ p true 5 6 := fun t => c311 h _x27 h11 h9 h6 h15 t
  have h18 : ¬ p false 3 6 := fun t => c612 h h16 h8 h5 _x9 _x16 t
  have h19 : ¬ p false 1 3 := fun t => c610 h h16 h8 h5 t _x16 h13
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h22 : ¬ p false 0 3 := fun t => c536 h t h4 h5 h20 h13 _x16
  have h23 : p true 2 4 := Classical.byContradiction (fun t => c15992 h t h22 h19 h18 h14 h12 h10 _x9 h2 h4 _x7)
  have h24 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 h0 h23 h9 t
  have h25 : ¬ p true 4 5 := fun t => c639 h _x27 h11 h23 t h15 h21
  have h26 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h24)
  have h27 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h25)
  have h28 : ¬ p false 2 4 := fun t => c15993 h t h27 h26 h14 _x16 _x9 _x7
  have h29 : p false 2 6 := Classical.byContradiction (fun t => c1429 h h10 _x7 h28 t h22 h19 h14 h18)
  have h30 : p false 2 5 := Classical.byContradiction (fun t => c1434 h h10 _x7 h28 t h22 h19 h14 h18)
  exact c408 h h3 h4 h5 h30 h29 h13
theorem c15995 (_x13 : p false 2 4) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x16 : ¬ p false 3 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h4 : ¬ p false 2 6 := fun t => c462 h h2 _x2 t _x20 _x9 h3
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p false 5 6 := fun t => c416 h _x2 h5 h3 t _x20 _x13
  have h8 : ¬ p false 1 6 := fun t => c448 h h2 _x2 _x13 _x20 t h3
  have h9 : ¬ p false 1 3 := fun t => c90 h h2 _x2 _x13 _x9 t _x17
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c1735 h _x3 h9 _x12 _x16 t h8 h4 h7)
  have h12 : ¬ p true 2 5 := fun t => c347 h _x27 _x24 h0 h6 t h10
  have h13 : ¬ p false 2 5 := fun t => c450 h h11 _x2 t h3 _x9 _x20
  exact c14 h h13 h12
theorem c15996 (_x17 : p false 3 5) (_x20 : p false 4 6) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h4 : ¬ p false 2 6 := fun t => c462 h h2 _x2 t _x20 _x9 h3
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h7 : ¬ p false 0 3 := fun t => c4881 h h5 t h6 _x2
  have h8 : ¬ p false 3 4 := fun t => c15994 h t _x24 _x9 _x25 _x27 _x7
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c15988 h t _x25 _x27 _x7)
  have h10 : ¬ p false 2 3 := fun t => c15958 h t _x25 _x27 _x7
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p false 3 6 := fun t => c528 h h5 h6 h3 _x17 t _x20
  have h13 : ¬ p false 2 4 := fun t => c15995 h t _x17 _x20 h7 _x2 h8 _x24 _x9 h10 _x27 _x7
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 h9 h14 h11 t
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : ¬ p false 2 5 := fun t => c452 h h5 _x2 t h3 h16 _x20
  have h18 : ¬ p false 1 3 := fun t => c606 h h2 h5 _x20 h16 t _x17
  exact c1415 h _x7 h13 h17 h4 h7 h18 h8 h12
theorem c15997 (_x20 : p false 4 6) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h2 : ¬ p false 0 3 := fun t => c4881 h h0 t h1 _x2
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c15988 h t _x25 _x27 _x7)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 2 6 := fun t => c462 h h7 _x2 t _x20 _x9 h4
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : ¬ p false 3 5 := fun t => c15996 h t _x20 _x2 _x24 _x9 _x25 _x27 _x7
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h11 t h5)
  have h14 : ¬ p false 2 5 := fun t => c450 h h13 _x2 t h4 _x9 _x20
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c347 h _x27 _x24 h5 h8 h15 t
  have h17 : ¬ p true 1 6 := fun t => c365 h _x27 _x24 h12 h15 h8 t
  have h18 : ¬ p true 4 5 := fun t => c687 h _x27 _x24 h3 t h15 h10
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h22 : ¬ p false 2 4 := fun t => c416 h _x2 h1 h4 h19 _x20 t
  exact c8871 h h0 h22 h20 h19 h9 h1 h2 h14 _x9 _x7 h13 h4 h21 _x20
theorem c15998 (_x18 : p false 3 6) (_x11 : ¬ p false 1 6) (_x8 : ¬ p false 1 3) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x2 : p false 0 2) (_x16 : ¬ p false 3 4) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x10 : p false 1 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h1 : ¬ p false 0 6 := fun t => c590 h t _x4 _x9 _x10 _x17 _x18
  have h2 : ¬ p false 2 6 := fun t => c292 h _x2 _x1 _x10 _x17 _x18 t
  exact c6756 h _x11 _x12 h0 _x8 _x13 h2 _x1 _x2 _x10 _x16 h1
theorem c15999 (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x8 : ¬ p false 1 3) (_x13 : p false 2 4) (_x20 : ¬ p false 4 6) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x16 : ¬ p false 3 4) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x1 : p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c6756 h _x11 _x12 _x3 _x8 _x13 t _x1 _x2 h0 _x16 _x6)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c1734 h _x3 _x8 _x12 _x16 _x6 _x11 _x20 t)
  exact c396 h h3 _x1 _x9 _x13 h4 h5
theorem c16000 (_x11 : ¬ p false 1 6) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x20 : ¬ p false 4 6) (_x2 : p false 0 2) (_x16 : ¬ p false 3 4) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 1 3 := fun t => c90 h h2 _x2 _x13 _x9 t _x17
  have h4 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h6 : ¬ p false 3 6 := fun t => c15998 h t _x11 h3 _x17 _x13 _x2 _x16 _x9 _x12 _x4 _x1 h5
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c15999 h t _x11 h3 _x13 _x20 h4 _x2 _x16 _x9 _x12 _x1 _x7)
  have h8 : ¬ p false 2 6 := fun t => c13225 h h6 _x9 h5 _x16 _x13 _x12 h4 _x4 t _x1 h7
  have h9 : ¬ p false 5 6 := fun t => c442 h h7 _x2 _x13 _x9 h5 t
  exact c1732 h h4 h3 _x12 _x16 _x11 h8 _x20 h9
theorem c16001 (_x17 : p false 3 5) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 4 6 := fun t => c15997 h t _x2 _x24 _x9 _x25 _x27 _x7
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : ¬ p true 2 4 := fun t => c227 h _x27 _x24 h0 h1 t h3
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h8 : ¬ p false 0 3 := fun t => c4881 h h6 t h7 _x2
  have h9 : ¬ p false 3 4 := fun t => c15994 h t _x24 _x9 _x25 _x27 _x7
  have h10 : ¬ p false 2 3 := fun t => c15958 h t _x25 _x27 _x7
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 1 3 := fun t => c90 h h13 _x2 h5 _x9 t _x17
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c16000 h t _x17 h5 h2 _x2 h9 _x9 h10 h6 h7 _x7)
  have h16 : ¬ p false 5 6 := fun t => c444 h h13 _x2 h5 _x9 h15 t
  have h17 : ¬ p false 3 6 := fun t => c592 h h13 h6 _x9 h15 t _x17
  have h18 : ¬ p false 2 6 := fun t => c480 h h13 h6 h5 t h15 h11
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c1733 h h8 h14 h10 h9 t h18 h2 h16)
  have h22 : ¬ p true 2 5 := fun t => c347 h _x27 _x24 h0 h1 t h19
  have h23 : ¬ p false 2 5 := fun t => c10792 h _x9 h20 h1 h3 h7 h10 _x17 t h4 h21 h0
  exact c14 h h23 h22
theorem c16002 (_x2 : p false 0 2) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 3 4 := fun t => c15994 h t _x24 _x9 _x25 _x27 _x7
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p false 0 3 := fun t => c4881 h h1 t h2 _x2
  have h9 : ¬ p false 4 6 := fun t => c15997 h t _x2 _x24 _x9 _x25 _x27 _x7
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p true 2 4 := fun t => c227 h _x27 _x24 h4 h7 t h10
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p false 3 5 := fun t => c16001 h t _x2 _x24 _x9 _x25 _x27 _x7
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h13 t h4)
  have h15 : ¬ p false 5 6 := fun t => c13067 h h1 h12 h13 _x2 t h3 h4
  have h16 : ¬ p false 2 6 := fun t => c492 h h14 h6 h3 _x9 h12 t
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c8008 h h0 h16 h9 h3 h15 t h8 h1 h6 h12 h13)
  have h19 : ¬ p true 2 5 := fun t => c347 h _x27 _x24 h4 h7 t h17
  have h20 : ¬ p false 2 5 := fun t => c478 h h14 h1 h12 t h3 h18
  exact c14 h h20 h19
theorem c16003 (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c15988 h t _x25 _x27 _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 1 4 := fun t => c195 h _x27 _x23 h1 t h0 _x39
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : ¬ p true 4 6 := fun t => c191 h _x27 _x23 h1 h3 h0 t
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c15990 h t h2 _x32 _x34 h4 _x24 _x25 _x27 _x7)
  have h7 : ¬ p true 5 6 := fun t => c311 h _x27 _x23 h1 h3 h6 t
  have h8 : ¬ p true 1 5 := fun t => c315 h _x27 _x23 h1 t h6 _x39
  have h9 : ¬ p true 2 5 := fun t => c335 h _x27 _x23 t h6 h3 _x32
  exact c1805 h _x25 h2 _x34 h4 h5 h8 h9 h7
theorem c16004 (_x11 : p false 1 6) (_x13 : p false 2 4) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x2 : ¬ p false 0 2) (_x16 : ¬ p false 3 4) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : ¬ p false 3 6 := fun t => c528 h _x4 _x1 h0 _x17 t _x20
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 0 3 := fun t => c572 h _x4 t _x17 h0 _x11 _x20
  have h6 : ¬ p false 1 3 := fun t => c606 h h4 _x4 _x20 _x11 t _x17
  have h7 : ¬ p false 2 5 := fun t => c422 h h4 _x1 _x11 _x20 _x13 t
  have h8 : ¬ p false 2 6 := fun t => c480 h h4 _x4 _x13 t _x11 h0
  exact c1425 h _x2 _x7 h7 h8 h5 h6 _x16 h1
theorem c16005 (_x32 : p true 1 6) (_x39 : p true 3 6) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c15988 h t _x25 _x27 _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 2 4 := fun t => c215 h _x27 _x23 t h0 h1 _x32
  exact c16003 h _x32 h2 _x39 _x23 _x24 _x25 _x27 _x7
theorem c16006 (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x16 : ¬ p false 3 4) (_x24 : p true 0 3) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c15988 h t _x25 _x27 _x7)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : ¬ p true 4 6 := fun t => c191 h _x27 h3 h1 h0 h2 t
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 3 6 := fun t => c528 h h6 h7 h8 _x17 t h5
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 1 6 := fun t => c16005 h t h12 h3 _x24 _x25 _x27 _x7
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p false 0 3 := fun t => c572 h h6 t _x17 h8 h14 h5
  have h16 : ¬ p false 1 3 := fun t => c606 h h10 h6 h5 h14 t _x17
  have h17 : ¬ p false 2 4 := fun t => c16004 h h14 t _x17 h5 _x2 _x16 h6 h7 _x7
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c1435 h _x2 _x7 h17 t h15 h16 _x16 h11)
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c1430 h _x2 _x7 h17 t h15 h16 _x16 h11)
  exact c408 h h6 h7 h8 h18 h19 h5
theorem c16007 (_x13 : p false 2 4) (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x20 : p false 4 6) (_x2 : ¬ p false 0 2) (_x16 : ¬ p false 3 4) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x1 : p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t h0)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c15706 h _x13 t _x2 _x12 _x17 _x1 _x7)
  have h6 : ¬ p false 2 5 := fun t => c406 h h1 _x1 h2 t _x13 _x20
  have h7 : ¬ p false 2 6 := fun t => c492 h h1 h4 h2 _x9 _x13 t
  have h8 : ¬ p true 4 5 := fun t => c10434 h _x21 _x16 _x1 t _x9 h5 _x7 h6 _x13 h1 h0
  have h9 : ¬ p false 4 5 := fun t => c10409 h _x2 _x17 h7 _x21 _x1 _x16 t _x9 _x7 h6 h1 h4
  exact c19 h h9 h8
theorem c16008 (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x20 : p false 4 6) (_x2 : ¬ p false 0 2) (_x16 : ¬ p false 3 4) (_x9 : p false 1 4) (_x4 : p false 0 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t h0)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 1 3 := fun t => c608 h h4 _x4 _x20 _x18 t h2
  have h6 : ¬ p false 0 3 := fun t => c582 h h4 t _x18 _x20 _x9 h2
  have h7 : ¬ p false 2 6 := fun t => c11252 h _x18 h2 _x4 _x21 _x7 t _x9 _x17 _x13 h1 h4
  exact c1431 h _x2 _x7 _x13 h7 h6 h5 _x16 _x17
theorem c16009 (_x24 : p true 0 3) (_x9 : p false 1 4) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c15988 h t _x25 _x27 _x7)
  have h1 : ¬ p false 2 3 := fun t => c15958 h t _x25 _x27 _x7
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 3 4 := fun t => c15994 h t _x24 _x9 _x25 _x27 _x7
  have h10 : ¬ p false 0 2 := fun t => c16002 h t _x24 _x9 _x25 _x27 _x7
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p true 4 6 := fun t => c191 h _x27 h11 h8 h5 h0 t
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p false 3 5 := fun t => c16006 h t h10 h9 _x24 _x25 _x27 _x7
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c311 h _x27 h11 h8 h5 h15 t
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p false 2 4 := fun t => c16007 h t h17 h14 h13 h10 h9 _x9 h1 h3 _x7
  have h19 : ¬ p false 3 6 := fun t => c16008 h t h18 h17 h14 h13 h10 h9 _x9 h2 _x7
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c5964 h h18 t h10 _x9 h19 _x7 h3 h7 h13 h9 h14)
  have h21 : ¬ p false 1 3 := fun t => c556 h h2 h20 t h4 h17 h13
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c1432 h h10 _x7 h18 t h21 h9 h14 h19)
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c1427 h h10 _x7 h18 t h21 h9 h14 h19)
  exact c408 h h2 h3 h4 h22 h23 h13
theorem c16010 (_x17 : p false 3 5) (_x20 : p false 4 6) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 3 6 := fun t => c582 h h3 _x3 t _x20 _x9 h0
  have h5 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h6 : ¬ p false 1 6 := fun t => c572 h _x4 _x3 _x17 h0 t _x20
  have h7 : ¬ p false 0 6 := fun t => c570 h t _x3 _x17 h0 _x9 _x20
  have h8 : ¬ p false 5 6 := fun t => c524 h _x3 _x1 _x9 _x20 t _x17
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c1580 h h5 _x7 _x12 t h7 h6 h4 h8)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c1585 h h5 _x7 _x12 t h7 h6 h4 h8)
  exact c48 h _x3 _x1 _x9 h10 h9 _x17
theorem c16011 (_x9 : p false 1 4) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c15988 h t _x25 _x27 _x7)
  have h1 : ¬ p false 2 3 := fun t => c15958 h t _x25 _x27 _x7
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 0 3 := fun t => c16009 h t _x9 _x25 _x27 _x7
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p false 0 2 := fun t => c4881 h h2 h10 h3 t
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 4 6 := fun t => c191 h _x27 h12 h8 h5 h0 t
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h15 : ¬ p false 3 6 := fun t => c582 h h7 h10 t h14 _x9 h4
  have h16 : ¬ p false 3 5 := fun t => c16010 h t h14 h10 _x9 h1 h2 h3 _x7
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h18 : ¬ p true 5 6 := fun t => c311 h _x27 h12 h8 h5 h17 t
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h20 : ¬ p false 3 4 := fun t => c536 h h10 h3 h4 h19 h14 t
  have h21 : ¬ p false 2 4 := fun t => c16007 h t h19 h16 h14 h11 h20 _x9 h1 h3 _x7
  have h22 : ¬ p false 1 3 := fun t => c556 h h2 h10 t h4 h19 h14
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c1432 h h11 _x7 h21 t h22 h20 h16 h15)
  have h24 : p false 2 6 := Classical.byContradiction (fun t => c1427 h h11 _x7 h21 t h22 h20 h16 h15)
  exact c408 h h2 h3 h4 h23 h24 h14
theorem c16012 (_x24 : p true 0 3) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 1 4 := fun t => c16011 h t _x25 _x27 _x7
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h1 h0 h2 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c15988 h t _x25 _x27 _x7)
  have h6 : ¬ p false 2 3 := fun t => c15958 h t _x25 _x27 _x7
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h12 : ¬ p true 2 6 := fun t => c243 h _x27 _x24 h5 h4 h1 t
  have h13 : ¬ p true 4 6 := fun t => c235 h _x27 _x24 h7 h1 h4 t
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h16 : ¬ p false 2 5 := fun t => c408 h h8 h9 h10 t h14 h15
  have h17 : ¬ p false 3 6 := fun t => c528 h h8 h9 h10 h3 t h15
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h20 : ¬ p true 5 6 := fun t => c347 h _x27 _x24 h0 h1 h18 t
  have h21 : ¬ p true 0 2 := fun t => c195 h _x27 t h1 h4 h5 h19
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h23 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h21)
  have h24 : ¬ p false 2 4 := fun t => c416 h h23 h9 h10 h22 h15 t
  have h25 : ¬ p false 4 5 := fun t => c412 h h23 h9 h10 t h15 h14
  have h26 : p true 2 4 := Classical.byContradiction (fun t => c13 h h24 t)
  have h27 : p true 4 5 := Classical.byContradiction (fun t => c19 h h25 t)
  have h28 : ¬ p true 0 1 := fun t => c147 h _x27 t h1 h26 h5 h19
  exact c7724 h h19 h28 h11 h7 h12 h18 h13 h21 h27 _x25 h1 h4
theorem c16013 (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c15988 h t _x25 _x27 _x7)
  have h6 : ¬ p false 1 4 := fun t => c16011 h t _x25 _x27 _x7
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h3 h2 h6 t)
  have h9 : ¬ p true 0 3 := fun t => c16012 h t _x25 _x27 _x7
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p false 0 2 := fun t => c4881 h h4 h10 h0 t
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 4 6 := fun t => c191 h _x27 h12 h3 h2 h5 t
  have h14 : ¬ p true 3 6 := fun t => c195 h _x27 h12 h3 h7 h5 t
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  exact c528 h h4 h0 h1 h8 h16 h15
theorem c16014 (_x9 : p false 1 4) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p false 2 6 := fun t => c462 h h5 _x2 t _x20 _x9 h2
  have h8 : ¬ p false 3 6 := fun t => c522 h h5 h1 _x9 _x20 t _x17
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h11 : ¬ p true 3 4 := fun t => c259 h _x27 h0 t h3 h6 h9
  have h12 : ¬ p true 2 4 := fun t => c255 h _x27 h0 t h6 h3 h10
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  exact c64 h _x2 h1 h2 _x17 h13 h14
theorem c16015 (_x13 : p false 2 4) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 4 := fun t => c16014 h t _x20 _x17 _x2 _x27 _x7
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 3 4 := fun t => c64 h _x2 h3 h4 _x17 t _x13
  have h10 : ¬ p false 5 6 := fun t => c416 h _x2 h3 h4 t _x20 _x13
  have h11 : ¬ p false 1 6 := fun t => c448 h h7 _x2 _x13 _x20 t h4
  have h12 : ¬ p false 3 6 := fun t => c642 h h7 _x2 _x13 _x20 t _x17
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h17 : ¬ p true 2 6 := fun t => c259 h _x27 h2 h13 h5 h8 t
  have h18 : ¬ p true 1 5 := fun t => c595 h _x27 h2 h13 h5 t h14
  have h19 : ¬ p true 3 5 := fun t => c587 h _x27 h2 h1 h5 t h14
  have h20 : ¬ p true 4 5 := fun t => c561 h h2 _x24 h5 h15 h14 t
  have h21 : ¬ p true 2 3 := fun t => c261 h _x27 h2 h13 t h8 h15
  have h22 : ¬ p true 2 4 := fun t => c245 h _x27 _x24 h13 t h8 h15
  have h23 : ¬ p true 0 2 := fun t => c199 h h2 t h8 h15 h16 h13
  exact c1546 h h23 h21 h22 h17 h6 h18 h19 h20
theorem c16016 (_x20 : p false 4 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 1 4 := fun t => c16014 h t _x20 _x17 _x2 _x27 _x7
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : ¬ p false 2 4 := fun t => c16015 h t _x20 _x17 _x2 _x24 _x27 _x7
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : ¬ p true 3 6 := fun t => c255 h _x27 h0 h8 h4 h3 t
  have h10 : ¬ p true 2 6 := fun t => c231 h _x27 _x24 h3 h6 h8 t
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  exact c292 h _x2 h1 h2 _x17 h11 h12
theorem c16017 (_x9 : p false 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 0 2 := fun t => c191 h _x27 t h1 h0 _x37 _x41
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h4 : ¬ p true 2 6 := fun t => c229 h h3 _x24 h0 h1 t _x41
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p true 2 4 := fun t => c227 h _x27 _x24 h0 h1 t _x41
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c396 h h10 h8 _x9 h7 h5 t
  have h12 : ¬ p false 2 3 := fun t => c46 h h10 h8 _x9 h7 t _x17
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h15 : ¬ p true 2 5 := fun t => c347 h _x27 _x24 h0 h1 t h13
  have h16 : ¬ p true 1 5 := fun t => c595 h _x27 h3 _x37 h0 t h13
  have h17 : ¬ p true 1 4 := fun t => c251 h _x27 h3 t h1 h14 _x39
  have h18 : ¬ p true 1 6 := fun t => c261 h _x27 h3 _x37 h14 h1 t
  have h19 : ¬ p true 0 1 := fun t => c143 h _x27 t h1 h14 _x37 _x41
  exact c1193 h h19 h17 h16 h18 h2 h6 h15 h4
theorem c16018 (_x17 : p false 3 5) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p false 4 6 := fun t => c16016 h t _x17 _x2 _x24 _x27 _x7
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c227 h _x27 _x24 h3 h6 t h8
  have h10 : ¬ p true 2 6 := fun t => c229 h h0 _x24 h3 h6 t h8
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h13 : ¬ p false 3 4 := fun t => c64 h _x2 h1 h2 _x17 t h11
  have h14 : ¬ p false 3 6 := fun t => c292 h _x2 h1 h2 _x17 t h12
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h17 : ¬ p true 0 2 := fun t => c191 h _x27 t h6 h3 h15 h8
  have h18 : ¬ p false 1 4 := fun t => c16017 h t h16 h15 h8 _x17 _x24 _x27 _x7
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h20 : ¬ p true 2 3 := fun t => c235 h _x27 _x24 t h6 h19 h8
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h22 : ¬ p false 1 6 := fun t => c298 h h5 h1 t h12 h21 _x17
  have h23 : ¬ p false 0 6 := fun t => c290 h t h1 h2 _x17 h21 h12
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  have h25 : ¬ p true 1 5 := fun t => c15527 h h24 h15 h0 h16 _x27 t _x7
  have h26 : p true 4 5 := Classical.byContradiction (fun t => c13066 h h23 h3 h17 h19 h13 h25 t)
  have h27 : ¬ p true 5 6 := fun t => c551 h _x27 _x24 h3 h19 h26 t
  have h28 : ¬ p true 3 5 := fun t => c605 h _x27 h0 h26 t h3 h24
  exact c1545 h h17 h20 h9 h10 h4 h25 h28 h27
theorem c16019 (_x20 : p false 4 6) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 3 5 := fun t => c16018 h t _x2 _x24 _x27 _x7
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h1 h0 t h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h2 t h0)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 2 5 := fun t => c450 h h4 _x2 t h8 h3 _x20
  have h12 : ¬ p false 2 6 := fun t => c462 h h10 _x2 t _x20 h3 h8
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h15 : ¬ p true 4 5 := fun t => c109 h h6 _x24 h0 h1 h13 t
  have h16 : ¬ p true 5 6 := fun t => c347 h _x27 _x24 h0 h1 h13 t
  have h17 : ¬ p true 1 6 := fun t => c365 h _x27 _x24 h5 h13 h1 t
  have h18 : ¬ p true 3 4 := fun t => c259 h _x27 h6 t h0 h1 h14
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  have h23 : ¬ p false 3 6 := fun t => c530 h h4 h7 h8 h19 h22 t
  have h24 : ¬ p false 2 4 := fun t => c416 h _x2 h7 h8 h20 _x20 t
  exact c11409 h h22 h11 _x20 _x7 h8 h21 h23 h12 h2 h24 h4 h10
theorem c16020 (_x2 : p false 0 2) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 3 5 := fun t => c16018 h t _x2 _x24 _x27 _x7
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h6 t h2)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h5 h2 t h6)
  have h9 : ¬ p false 4 6 := fun t => c16019 h t _x2 _x24 _x27 _x7
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p true 2 4 := fun t => c227 h _x27 _x24 h2 h5 t h10
  have h12 : ¬ p true 2 6 := fun t => c229 h h0 _x24 h2 h5 t h10
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  exact c492 h h7 h4 h1 h8 h13 h14
theorem c16021 (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x33 : p true 2 3) (_x41 : ¬ p true 4 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c16020 h t _x24 _x27 _x7
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 1 5 := fun t => c355 h _x27 _x24 _x33 h4 t _x42
  have h6 : ¬ p true 3 5 := fun t => c311 h _x27 h1 h4 h2 t _x42
  exact c1791 h _x30 _x34 _x37 _x41 h3 h5 _x35 h6
theorem c16022 (_x35 : ¬ p true 2 5) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h2 : ¬ p true 1 4 := fun t => c251 h _x27 h1 t h0 _x33 _x39
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : ¬ p false 0 2 := fun t => c16020 h t _x24 _x27 _x7
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p true 4 6 := fun t => c193 h h1 h5 h0 h3 _x39 t
  have h7 : ¬ p true 2 4 := fun t => c255 h _x27 h1 t h0 h3 _x39
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h9 : ¬ p true 5 6 := fun t => c16021 h t _x35 _x37 h2 _x33 h6 h7 _x24 _x27 _x7
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c15546 h _x39 h6 _x35 h9 _x36 h1 t h5 _x27 _x7)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c1790 h h2 h7 _x37 h6 h8 t _x35 h9)
  exact c315 h _x27 h5 h0 h11 h10 _x39
theorem c16023 (_x36 : p true 2 6) (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 0 2 := fun t => c16020 h t _x24 _x27 _x7
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h5 : ¬ p true 4 6 := fun t => c193 h h4 h3 h1 h0 _x39 t
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c16022 h t _x36 _x37 _x33 _x39 _x24 _x27 _x7)
  have h7 : ¬ p true 5 6 := fun t => c347 h _x27 _x24 h0 h1 h6 t
  have h8 : ¬ p true 1 5 := fun t => c351 h _x27 _x24 h0 t h6 _x36
  have h9 : ¬ p true 3 5 := fun t => c365 h _x27 _x24 t h6 h1 _x32
  exact c15760 h _x37 h5 h8 h9 _x36 _x39 h7 h3 _x27 _x7
theorem c16024 (_x37 : ¬ p true 3 4) (_x9 : p false 1 4) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h6 : ¬ p false 3 6 := fun t => c522 h h3 h0 _x9 _x20 t _x17
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : ¬ p true 2 4 := fun t => c255 h _x27 h5 t h4 h1 h7
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p false 2 3 := fun t => c46 h h3 h0 _x9 h9 t _x17
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p false 0 2 := fun t => c16020 h t _x24 _x27 _x7
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h15 : ¬ p false 1 6 := fun t => c542 h h3 h0 t _x20 h14 _x17
  have h16 : ¬ p false 0 6 := fun t => c526 h t h0 h13 _x17 h14 _x20
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h18 : ¬ p true 2 6 := fun t => c16023 h t h17 _x37 h11 h7 _x24 _x27 _x7
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h20 : ¬ p false 2 5 := fun t => c402 h h3 h0 _x9 _x20 h19 t
  have h21 : ¬ p false 5 6 := fun t => c396 h h3 h0 _x9 h9 h19 t
  exact c1580 h h12 _x7 h10 h20 h16 h15 h6 h21
theorem c16025 (_x9 : p false 1 4) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c16020 h t _x24 _x27 _x7
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p false 3 6 := fun t => c522 h h6 h3 _x9 _x20 t _x17
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p true 2 4 := fun t => c255 h _x27 h2 t h7 h4 h9
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16024 h t _x9 _x20 _x17 _x24 _x27 _x7)
  have h13 : ¬ p true 2 6 := fun t => c259 h _x27 h2 h12 h4 h7 t
  have h14 : ¬ p true 1 6 := fun t => c199 h h2 h1 h7 t h9 h12
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h17 : ¬ p false 2 5 := fun t => c402 h h6 h3 _x9 _x20 h15 t
  have h18 : ¬ p false 4 5 := fun t => c418 h h6 h3 h16 h15 h11 t
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h18 t)
  exact c109 h h2 _x24 h4 h7 h19 h20
theorem c16026 (_x16 : p false 3 4) (_x18 : p false 3 6) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h2 : ¬ p false 0 4 := fun t => c528 h t h0 h1 _x17 _x18 _x20
  have h3 : ¬ p false 1 4 := fun t => c16025 h t _x20 _x17 _x24 _x27 _x7
  have h4 : ¬ p false 0 2 := fun t => c16020 h t _x24 _x27 _x7
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h6
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 1 6 := fun t => c542 h h8 h0 t _x20 _x16 _x17
  have h10 : ¬ p false 0 6 := fun t => c526 h t h0 h1 _x17 _x16 _x20
  have h11 : ¬ p false 0 3 := fun t => c15960 h t _x24 _x20 _x13 _x16 _x27 _x7
  have h12 : ¬ p false 2 5 := fun t => c15854 h _x18 h2 h9 h10 _x20 t h3 _x13 _x7
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c880 h h4 h11 h2 h10 _x7 t h3 h9)
  have h14 : ¬ p false 5 6 := fun t => c504 h h8 h0 h13 _x16 _x20 t
  exact c14271 h h9 h0 h12 h10 _x20 h4 _x13 h8 h5 h14 _x27 h13 _x7
theorem c16027 (_x11 : ¬ p false 1 6) (_x18 : p false 3 6) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 3 4 := fun t => c16026 h t _x18 _x13 _x20 _x17 _x24 _x27 _x7
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h4 : ¬ p false 0 4 := fun t => c528 h t h2 h3 _x17 _x18 _x20
  have h5 : ¬ p false 1 4 := fun t => c16025 h t _x20 _x17 _x24 _x27 _x7
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h7
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h12 : ¬ p true 2 3 := fun t => c261 h _x27 h6 h1 t h10 h11
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p false 0 6 := fun t => c734 h t h9 _x17 h13 _x13 _x20
  have h15 : ¬ p false 5 6 := fun t => c15866 h _x20 _x18 t h13 h5 _x13 _x7
  have h16 : ¬ p false 2 5 := fun t => c15854 h _x18 h4 _x11 h14 _x20 t h5 _x13 _x7
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  exact c347 h _x27 _x24 h7 h10 h18 h17
theorem c16028 (_x18 : p false 3 6) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 4 := fun t => c16025 h t _x20 _x17 _x24 _x27 _x7
  have h1 : ¬ p false 0 2 := fun t => c16020 h t _x24 _x27 _x7
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 0 4 := fun t => c528 h t h3 h4 _x17 _x18 _x20
  have h10 : ¬ p false 3 4 := fun t => c16026 h t _x18 _x13 _x20 _x17 _x24 _x27 _x7
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p true 2 6 := fun t => c259 h _x27 h2 h11 h5 h8 t
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c16027 h t _x18 _x13 _x20 _x17 _x24 _x27 _x7)
  have h15 : ¬ p false 2 3 := fun t => c854 h h14 h4 _x17 t _x13 _x20
  have h16 : ¬ p false 2 5 := fun t => c422 h h7 h3 h14 _x20 _x13 t
  have h17 : ¬ p false 4 5 := fun t => c418 h h7 h3 h14 h13 _x13 t
  exact c1486 h h1 _x7 h15 h16 h9 h0 h10 h17
theorem c16029 (_x13 : p false 2 4) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 4 := fun t => c16025 h t _x20 _x17 _x24 _x27 _x7
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : ¬ p false 0 2 := fun t => c16020 h t _x24 _x27 _x7
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h7
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 3 6 := fun t => c16028 h t _x13 _x20 _x17 _x24 _x27 _x7
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 2 3 := fun t => c251 h _x27 h4 h1 h10 t h12
  have h14 : ¬ p true 3 4 := fun t => c195 h _x27 h3 h10 h1 t h12
  have h15 : ¬ p true 2 6 := fun t => c249 h h4 _x24 h12 t h10 h1
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h19 : ¬ p false 0 4 := fun t => c15953 h _x13 h16 t _x27 _x7
  have h20 : ¬ p false 0 6 := fun t => c734 h t h9 _x17 h16 _x13 _x20
  have h21 : ¬ p false 1 6 := fun t => c854 h t h6 _x17 h16 _x13 _x20
  have h22 : ¬ p false 0 3 := fun t => c15960 h t _x24 _x20 _x13 h17 _x27 _x7
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h24 : p false 1 3 := Classical.byContradiction (fun t => c880 h h2 h22 h19 h20 _x7 t h0 h21)
  exact c13705 h h4 h6 h9 _x24 h5 h23 h18 _x27 h17 h24 _x7
theorem c16030 (_x16 : p false 3 4) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h5 : ¬ p false 2 4 := fun t => c16029 h t _x20 _x17 _x24 _x27 _x7
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : ¬ p true 3 6 := fun t => c255 h _x27 h4 h6 h3 h2 t
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p false 0 4 := fun t => c528 h t h0 h1 _x17 h8 _x20
  have h10 : ¬ p false 1 4 := fun t => c16025 h t _x20 _x17 _x24 _x27 _x7
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : ¬ p true 2 6 := fun t => c231 h _x27 _x24 h2 h11 h6 t
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : ¬ p false 0 2 := fun t => c16020 h t _x24 _x27 _x7
  have h15 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c542 h h16 h0 t _x20 _x16 _x17
  have h18 : ¬ p false 0 6 := fun t => c526 h t h0 h1 _x17 _x16 _x20
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h20 : ¬ p false 1 3 := fun t => c13704 h h8 h1 h16 _x24 h0 h19 h13 _x27 _x16 t _x7
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c880 h h14 t h9 h18 _x7 h20 h10 h17)
  have h22 : ¬ p false 5 6 := fun t => c536 h h21 h0 h1 t _x20 _x16
  have h23 : ¬ p false 2 5 := fun t => c288 h h21 h0 h1 t h13 h8
  exact c14290 h h23 h21 h18 _x20 h5 h16 h4 h22 h1 _x27 _x16 _x7
theorem c16031 (_x20 : p false 4 6) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c16020 h t _x24 _x27 _x7
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 1 4 := fun t => c16025 h t _x20 _x17 _x24 _x27 _x7
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : ¬ p false 2 4 := fun t => c16029 h t _x20 _x17 _x24 _x27 _x7
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : ¬ p true 4 6 := fun t => c227 h _x27 _x24 h3 h4 h8 t
  have h10 : ¬ p true 3 6 := fun t => c255 h _x27 h2 h8 h4 h3 t
  have h11 : ¬ p true 2 6 := fun t => c231 h _x27 _x24 h3 h6 h8 t
  have h12 : ¬ p false 3 4 := fun t => c16030 h t _x20 _x17 _x24 _x27 _x7
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 1 6 := fun t => c215 h _x27 h1 h8 h13 h3 t
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c15911 h h9 t h1 h14 h13 h11 _x24 h10 h2 h8 _x7)
  have h16 : ¬ p true 4 5 := fun t => c73 h h2 h1 h4 h3 h15 t
  exact c7536 h h1 h2 h11 h15 h16 h4 h8 h3 h6
theorem c16032 (_x17 : p false 3 5) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c16020 h t _x24 _x27 _x7
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p false 4 6 := fun t => c16031 h t _x17 _x24 _x27 _x7
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p true 2 4 := fun t => c227 h _x27 _x24 h4 h7 t h9
  have h11 : ¬ p true 2 6 := fun t => c229 h h2 _x24 h4 h7 t h9
  have h12 : ¬ p true 3 4 := fun t => c191 h _x27 h1 h7 h4 t h9
  have h13 : ¬ p true 3 6 := fun t => c193 h h2 h1 h7 h4 t h9
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h18 : ¬ p false 1 6 := fun t => c856 h t h3 _x17 h16 h14 h15
  have h19 : ¬ p false 1 4 := fun t => c832 h h3 t h14 h15 h17 _x17
  have h20 : ¬ p false 0 4 := fun t => c712 h h6 t h14 h15 h17 _x17
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h22 : ¬ p false 5 6 := fun t => c15870 h h16 h15 h20 h17 t h19 h14 _x7
  have h23 : ¬ p true 2 3 := fun t => c205 h h2 h1 t h4 h21 h9
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  exact c15862 h _x24 h17 h15 h9 h24 h23 h2 h19 h14 _x27 _x7
theorem c16033 (_x13 : p false 2 4) (_x20 : p false 4 6) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c16020 h t _x24 _x27 _x7
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 3 5 := fun t => c16032 h t _x24 _x27 _x7
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p true 5 6 := fun t => c311 h _x27 h1 h3 h2 h5 t
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h9 : ¬ p true 4 5 := fun t => c73 h h8 h1 h3 h2 h5 t
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p false 2 3 := fun t => c5792 h t h2 h5 h1
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h3 h2 t h4)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h4 t h2)
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h17 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c15706 h _x13 t h0 h11 h4 h15 _x7)
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16007 h _x13 h7 h4 _x20 h0 t h13 h11 h15 _x7)
  have h21 : ¬ p true 2 4 := fun t => c255 h _x27 h8 t h3 h2 h19
  have h22 : ¬ p true 4 6 := fun t => c193 h h8 h1 h3 h2 h19 t
  have h23 : ¬ p false 0 3 := fun t => c15960 h t _x24 _x20 _x13 h20 _x27 _x7
  have h24 : ¬ p false 3 6 := fun t => c530 h h14 h15 h16 h10 h20 t
  have h25 : ¬ p false 1 3 := fun t => c610 h h14 h18 h16 t h20 _x20
  exact c15992 h h21 h23 h25 h24 h4 h22 h0 h13 h12 h15 _x7
theorem c16034 (_x20 : p false 4 6) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c16020 h t _x24 _x27 _x7
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 3 5 := fun t => c16032 h t _x24 _x27 _x7
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p true 5 6 := fun t => c311 h _x27 h1 h3 h2 h5 t
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h9 : ¬ p true 4 5 := fun t => c73 h h8 h1 h3 h2 h5 t
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h3 h2 t h4)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h4 t h2)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h15 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : ¬ p false 2 4 := fun t => c16033 h t _x20 _x24 _x27 _x7
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h19 : ¬ p true 3 6 := fun t => c255 h _x27 h8 h18 h3 h2 t
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h21 : ¬ p false 1 3 := fun t => c618 h h12 h16 h10 h11 t h20
  have h22 : ¬ p false 3 4 := fun t => c612 h h12 h16 h14 h11 t h20
  have h23 : ¬ p false 0 3 := fun t => c582 h h16 t h20 _x20 h11 h14
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c11232 h h20 h0 h7 t h10 h13 _x7 h11 h4 h17 h12 h16)
  have h25 : p false 2 6 := Classical.byContradiction (fun t => c1431 h h0 _x7 h17 t h23 h21 h22 h4)
  exact c402 h h16 h13 h11 _x20 h25 h24
theorem c16035 (_x24 : p true 0 3) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 0 2 := fun t => c16020 h t _x24 _x27 _x7
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p false 3 5 := fun t => c16032 h t _x24 _x27 _x7
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p false 2 3 := fun t => c5792 h t h1 h6 h4
  have h8 : ¬ p true 4 5 := fun t => c73 h h0 h4 h2 h1 h6 t
  have h9 : ¬ p true 5 6 := fun t => c311 h _x27 h4 h2 h1 h6 t
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h11 : ¬ p false 4 6 := fun t => c16034 h t _x24 _x27 _x7
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p true 2 4 := fun t => c227 h _x27 _x24 h1 h2 t h12
  have h14 : ¬ p true 2 6 := fun t => c229 h h0 _x24 h1 h2 t h12
  have h15 : ¬ p true 3 4 := fun t => c191 h _x27 h4 h2 h1 t h12
  have h16 : ¬ p true 3 6 := fun t => c193 h h0 h4 h2 h1 t h12
  have h17 : ¬ p true 1 4 := fun t => c235 h _x27 _x24 h10 h2 t h12
  have h18 : ¬ p true 1 6 := fun t => c237 h h0 _x24 h10 h2 t h12
  exact c1837 h h17 h13 h15 h8 h18 h14 h16 h9
theorem c16036 (_x9 : p false 1 4) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c16035 h t _x27 _x7
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 0 2 := fun t => c16014 h _x9 _x20 _x17 t _x27 _x7
  have h10 : ¬ p false 0 6 := fun t => c570 h t h1 _x17 h4 _x9 _x20
  have h11 : ¬ p false 3 6 := fun t => c582 h h7 h1 t _x20 _x9 h4
  have h12 : ¬ p false 5 6 := fun t => c524 h h1 h3 _x9 _x20 t _x17
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h16 : ¬ p true 2 4 := fun t => c255 h _x27 h2 t h8 h5 h14
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h18 : ¬ p false 2 3 := fun t => c46 h h7 h3 _x9 h17 t _x17
  have h19 : ¬ p false 2 5 := fun t => c48 h h1 h3 _x9 h17 t _x17
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c14274 h h19 t h1 h10 _x20 h9 h17 h7 h2 h12 h4 _x27 _x7)
  have h22 : ¬ p true 4 5 := fun t => c633 h h2 h13 h20 h14 h15 t
  have h23 : ¬ p false 4 5 := fun t => c544 h h1 h3 h21 _x20 t _x17
  exact c19 h h23 h22
theorem c16037 (_x2 : p false 0 2) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 4 := fun t => c16036 h t _x20 _x17 _x27 _x7
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : ¬ p true 0 3 := fun t => c16035 h t _x27 _x7
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h7
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 0 4 := fun t => c4881 h t h3 h5 _x2
  have h12 : ¬ p false 5 6 := fun t => c644 h h3 _x2 _x13 _x20 t _x17
  have h13 : ¬ p false 3 4 := fun t => c64 h _x2 h5 h6 _x17 t _x13
  have h14 : ¬ p false 1 6 := fun t => c448 h h9 _x2 _x13 _x20 t h6
  have h15 : ¬ p false 3 6 := fun t => c642 h h9 _x2 _x13 _x20 t _x17
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h18 : ¬ p true 2 5 := fun t => c467 h _x27 h4 h1 h10 t h16
  have h19 : ¬ p true 2 6 := fun t => c259 h _x27 h4 h17 h7 h10 t
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h22 : ¬ p false 0 6 := fun t => c406 h t h5 h6 h20 _x13 _x20
  have h23 : ¬ p false 4 5 := fun t => c412 h _x2 h5 h6 t _x20 h21
  exact c1824 h h11 h0 h13 h23 h22 h14 h15 h12
theorem c16038 (_x18 : p false 3 6) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c16037 h t _x13 _x20 _x17 _x27 _x7
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : ¬ p false 1 4 := fun t => c16036 h t _x20 _x17 _x27 _x7
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : ¬ p true 0 3 := fun t => c16035 h t _x27 _x7
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h8
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p false 0 4 := fun t => c528 h t h6 h7 _x17 _x18 _x20
  have h13 : ¬ p false 4 5 := fun t => c532 h h5 h6 h7 t _x20 _x18
  have h14 : ¬ p false 2 5 := fun t => c702 h h10 h5 _x18 _x20 _x13 t
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h16 : ¬ p true 5 6 := fun t => c431 h _x27 h1 h11 h3 h15 t
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p false 2 3 := fun t => c15866 h _x20 _x18 h17 t h2 _x13 _x7
  have h19 : ¬ p false 3 4 := fun t => c536 h h5 h6 h7 h17 _x20 t
  exact c1486 h h0 _x7 h18 h14 h12 h2 h19 h13
theorem c16039 (_x13 : p false 2 4) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 4 := fun t => c16036 h t _x20 _x17 _x27 _x7
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : ¬ p true 0 3 := fun t => c16035 h t _x27 _x7
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h7
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 0 2 := fun t => c16037 h t _x13 _x20 _x17 _x27 _x7
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p false 3 6 := fun t => c16038 h t _x13 _x20 _x17 _x27 _x7
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : ¬ p true 2 3 := fun t => c251 h _x27 h4 h1 h10 t h14
  have h16 : ¬ p true 3 4 := fun t => c195 h _x27 h12 h10 h1 t h14
  have h17 : ¬ p true 2 6 := fun t => c223 h h4 h12 t h14 h7 h1
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h21 : ¬ p false 0 6 := fun t => c734 h t h9 _x17 h18 _x13 _x20
  have h22 : ¬ p false 1 6 := fun t => c854 h t h6 _x17 h18 _x13 _x20
  have h23 : ¬ p false 5 6 := fun t => c294 h h3 h5 h6 t h20 h18
  have h24 : ¬ p false 2 5 := fun t => c60 h h3 h5 h6 t _x13 h19
  exact c14274 h h24 h22 h3 h21 _x20 h11 _x13 h9 h4 h23 h6 _x27 _x7
theorem c16040 (_x15 : ¬ p false 2 6) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h2 : ¬ p true 0 3 := fun t => c16035 h t _x27 _x7
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h7 : ¬ p false 2 4 := fun t => c16039 h t _x20 _x17 _x27 _x7
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : ¬ p true 3 6 := fun t => c255 h _x27 h6 h8 h5 h4 t
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 4 5 := fun t => c532 h h3 h0 h1 t _x20 h10
  have h12 : ¬ p false 0 4 := fun t => c528 h t h0 h1 _x17 h10 _x20
  have h13 : ¬ p false 1 4 := fun t => c16036 h t _x20 _x17 _x27 _x7
  have h14 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h17 : ¬ p true 3 4 := fun t => c259 h _x27 h6 t h4 h5 h16
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h19 : ¬ p false 1 6 := fun t => c542 h h15 h0 t _x20 h18 _x17
  have h20 : ¬ p false 0 6 := fun t => c526 h t h0 h1 _x17 h18 _x20
  have h21 : ¬ p false 5 6 := fun t => c536 h h3 h0 h1 t _x20 h18
  exact c1830 h h12 h13 h7 h11 h20 h19 _x15 h21
theorem c16041 (_x20 : p false 4 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c16035 h t _x27 _x7
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p false 1 4 := fun t => c16036 h t _x20 _x17 _x27 _x7
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : ¬ p false 2 4 := fun t => c16039 h t _x20 _x17 _x27 _x7
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p true 3 6 := fun t => c255 h _x27 h2 h10 h6 h5 t
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c528 h t h3 h4 _x17 h12 _x20
  have h14 : ¬ p false 4 5 := fun t => c532 h h1 h3 h4 t _x20 h12
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c16040 h t _x20 _x17 _x27 _x7)
  have h17 : ¬ p false 0 2 := fun t => c292 h t h3 h4 _x17 h12 h16
  have h18 : ¬ p false 2 5 := fun t => c288 h h1 h3 h4 t h16 h12
  have h19 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h20 : ¬ p true 5 6 := fun t => c431 h _x27 h19 h6 h8 h15 t
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h22 : ¬ p false 2 3 := fun t => c294 h h1 h3 h4 h21 h16 t
  have h23 : ¬ p false 3 4 := fun t => c536 h h1 h3 h4 h21 _x20 t
  exact c1486 h h17 _x7 h22 h18 h13 h7 h23 h14
theorem c16042 (_x9 : p false 1 4) (_x13 : p false 2 4) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c16041 h t _x17 _x27 _x7
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h2 : ¬ p true 0 3 := fun t => c16035 h t _x27 _x7
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h7
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 0 2 := fun t => c92 h h3 t _x13 _x9 h6 _x17
  have h12 : ¬ p false 2 3 := fun t => c46 h h9 h5 _x9 _x13 t _x17
  have h13 : ¬ p false 2 5 := fun t => c48 h h3 h5 _x9 _x13 t _x17
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h17 : ¬ p true 3 4 := fun t => c191 h _x27 h14 h10 h7 t h1
  have h18 : ¬ p true 3 6 := fun t => c193 h h4 h14 h10 h7 t h1
  have h19 : ¬ p true 1 4 := fun t => c203 h _x27 h14 h15 h7 t h1
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h22 : ¬ p false 5 6 := fun t => c516 h h9 h5 _x9 h20 h21 t
  have h23 : ¬ p false 2 6 := fun t => c832 h h6 _x9 _x13 t h21 _x17
  have h24 : ¬ p false 4 5 := fun t => c14085 h h21 _x17 _x9 h12 h13 t h0 h11 h5 h22 h3 h9 _x7
  have h25 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h26 : p true 2 6 := Classical.byContradiction (fun t => c15 h h23 t)
  have h27 : p true 4 5 := Classical.byContradiction (fun t => c19 h h24 t)
  have h28 : ¬ p true 0 1 := fun t => c393 h h4 t h10 h26 h25 h27
  exact c14243 h h27 h14 h15 h28 h16 h2 h19 h4 h25 h26 _x27 h17 h10
theorem c16043 (_x2 : p false 0 2) (_x13 : p false 2 4) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 4 := fun t => c16042 h t _x13 _x17 _x27 _x7
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : ¬ p true 0 3 := fun t => c16035 h t _x27 _x7
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 0 4 := fun t => c4881 h t h3 h5 _x2
  have h10 : ¬ p false 3 4 := fun t => c64 h _x2 h5 h6 _x17 t _x13
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p true 2 6 := fun t => c259 h _x27 h4 h11 h7 h8 t
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : ¬ p false 3 6 := fun t => c292 h _x2 h5 h6 _x17 t h13
  have h15 : ¬ p false 1 6 := fun t => c340 h h3 _x2 h13 t h6 _x17
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h17 : ¬ p true 2 3 := fun t => c251 h _x27 h4 h1 h8 t h16
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h19 : ¬ p false 0 6 := fun t => c290 h t h5 h6 _x17 h18 h13
  have h20 : ¬ p false 5 6 := fun t => c294 h h3 h5 h6 t h13 h18
  have h21 : ¬ p false 4 5 := fun t => c66 h h3 h5 h6 t _x13 h18
  exact c1824 h h9 h0 h10 h21 h19 h15 h14 h20
theorem c16044 (_x13 : p false 2 4) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c16041 h t _x17 _x27 _x7
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h2 : ¬ p true 0 3 := fun t => c16035 h t _x27 _x7
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 1 4 := fun t => c16042 h t _x13 _x17 _x27 _x7
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : ¬ p false 0 2 := fun t => c16043 h t _x13 _x17 _x27 _x7
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 3 4 := fun t => c191 h _x27 h12 h8 h7 t h1
  have h14 : ¬ p true 3 6 := fun t => c193 h h4 h12 h8 h7 t h1
  have h15 : ¬ p true 2 3 := fun t => c203 h _x27 h12 t h7 h10 h1
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h19 : ¬ p false 2 5 := fun t => c60 h h3 h5 h6 t _x13 h16
  have h20 : ¬ p false 0 4 := fun t => c15953 h _x13 h18 t _x27 _x7
  have h21 : ¬ p false 4 5 := fun t => c66 h h3 h5 h6 t _x13 h18
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c1474 h h11 _x7 h19 t h20 h9 h21 h0)
  have h24 : ¬ p true 5 6 := fun t => c467 h _x27 h4 h10 h8 h22 t
  have h25 : ¬ p false 5 6 := fun t => c15870 h h16 h23 h20 h17 t h9 _x13 _x7
  exact c21 h h25 h24
theorem c16045 (_x2 : p false 0 2) (_x9 : p false 1 4) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h3 : ¬ p false 2 4 := fun t => c16044 h t _x17 _x27 _x7
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c255 h _x27 h2 h4 h1 h0 t
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 4 6 := fun t => c16041 h t _x17 _x27 _x7
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p true 0 3 := fun t => c16035 h t _x27 _x7
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 2 6 := fun t => c292 h _x2 h10 h11 _x17 h6 t
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h16 : ¬ p true 3 4 := fun t => c259 h _x27 h2 t h0 h1 h15
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h18 : ¬ p false 2 5 := fun t => c52 h _x2 h10 _x9 h17 _x17 t
  have h19 : ¬ p false 5 6 := fun t => c516 h h13 h10 _x9 h17 h6 t
  have h20 : ¬ p false 2 3 := fun t => c86 h h13 _x2 t h17 _x9 h11
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  have h22 : ¬ p true 3 5 := fun t => c12544 h t h18 h14 h2 _x2 h10 h7
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h25 : ¬ p true 1 4 := fun t => c467 h _x27 h2 t h1 h21 h23
  have h26 : ¬ p true 0 1 := fun t => c389 h h2 t h1 h21 h23 h8
  have h27 : ¬ p true 1 5 := fun t => c793 h t h0 h24 h4 h8 h23
  have h28 : ¬ p true 1 6 := fun t => c257 h _x27 h2 h4 h24 h0 t
  exact c1243 h h26 h25 h27 h28 h9 h16 h22 h5
theorem c16046 (_x14 : ¬ p false 2 5) (_x9 : p false 1 4) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h3 : ¬ p false 2 4 := fun t => c16044 h t _x17 _x27 _x7
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c255 h _x27 h2 h4 h1 h0 t
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 4 6 := fun t => c16041 h t _x17 _x27 _x7
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : ¬ p false 0 2 := fun t => c16045 h t _x9 _x17 _x27 _x7
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p true 3 4 := fun t => c191 h _x27 h13 h1 h0 t h11
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h16 : ¬ p false 5 6 := fun t => c516 h h9 h7 _x9 h15 h6 t
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h19 : ¬ p false 0 6 := fun t => c612 h t h9 h18 _x9 h15 h6
  have h20 : ¬ p true 0 3 := fun t => c16035 h t _x27 _x7
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c1574 h h12 _x7 h3 _x14 h19 t h10 h16)
  have h23 : ¬ p true 0 1 := fun t => c389 h h2 t h1 h21 h17 h11
  have h24 : ¬ p false 4 5 := fun t => c538 h h9 h7 h22 h6 h15 t
  have h25 : ¬ p true 4 5 := fun t => c14304 h t h21 h23 h20 h11 h4 h2 h17 _x27 h14 h1
  exact c19 h h24 h25
theorem c16047 (_x9 : p false 1 4) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h3 : ¬ p false 2 4 := fun t => c16044 h t _x17 _x27 _x7
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c255 h _x27 h2 h4 h1 h0 t
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 4 6 := fun t => c16041 h t _x17 _x27 _x7
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p true 0 3 := fun t => c16035 h t _x27 _x7
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 0 2 := fun t => c16045 h t _x9 _x17 _x27 _x7
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 3 4 := fun t => c191 h _x27 h14 h1 h0 t h8
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h17 : ¬ p false 5 6 := fun t => c516 h h12 h10 _x9 h16 h6 t
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h19 : ¬ p true 3 5 := fun t => c311 h _x27 h14 h1 h0 t h18
  have h20 : ¬ p true 1 5 := fun t => c475 h _x27 h2 h4 h1 t h18
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c16046 h t _x9 _x17 _x27 _x7)
  have h22 : ¬ p false 2 3 := fun t => c50 h h12 h10 _x9 h16 t h21
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h24 : ¬ p true 1 4 := fun t => c203 h _x27 h14 h23 h0 t h8
  have h25 : ¬ p true 0 1 := fun t => c155 h _x27 t h0 h23 h4 h8
  have h26 : ¬ p true 1 6 := fun t => c257 h _x27 h2 h4 h23 h0 t
  exact c1243 h h25 h24 h20 h26 h9 h15 h19 h5
theorem c16048 (_x2 : p false 0 2) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 4 := fun t => c16047 h t _x17 _x27 _x7
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h5 : ¬ p false 2 4 := fun t => c16044 h t _x17 _x27 _x7
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : ¬ p true 3 6 := fun t => c255 h _x27 h4 h6 h3 h2 t
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p true 0 3 := fun t => c16035 h t _x27 _x7
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 0 4 := fun t => c4881 h t h10 h11 _x2
  have h16 : ¬ p false 2 6 := fun t => c292 h _x2 h11 h12 _x17 h8 t
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : ¬ p true 3 4 := fun t => c259 h _x27 h4 t h2 h3 h17
  have h19 : ¬ p true 2 3 := fun t => c253 h _x27 h4 h1 h2 t h17
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h22 : ¬ p false 4 5 := fun t => c68 h _x2 h11 h12 t h20 h21
  have h23 : ¬ p false 5 6 := fun t => c296 h _x2 h11 h12 t h8 h21
  have h24 : ¬ p false 1 6 := fun t => c328 h h14 _x2 h21 h8 t h12
  have h25 : p true 5 6 := Classical.byContradiction (fun t => c21 h h23 t)
  have h26 : p false 0 6 := Classical.byContradiction (fun t => c1830 h h15 h0 h5 h22 t h24 h16 h23)
  have h27 : ¬ p true 2 5 := fun t => c467 h _x27 h4 h1 h3 t h25
  have h28 : ¬ p false 2 5 := fun t => c286 h h26 h11 h12 t h21 h8
  exact c14 h h28 h27
theorem c16049 (_x42 : p true 5 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p false 1 4 := fun t => c16047 h t _x17 _x27 _x7
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : ¬ p false 4 6 := fun t => c16041 h t _x17 _x27 _x7
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : ¬ p false 0 2 := fun t => c16048 h t _x17 _x27 _x7
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : ¬ p true 2 3 := fun t => c203 h _x27 h6 t h0 h2 h4
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 3 4 := fun t => c191 h _x27 h6 h8 h0 t h4
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h11 : ¬ p false 2 4 := fun t => c16044 h t _x17 _x27 _x7
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p true 3 6 := fun t => c255 h _x27 h10 h12 h8 h0 t
  have h14 : ¬ p true 0 3 := fun t => c16035 h t _x27 _x7
  have h15 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h16 : ¬ p true 1 5 := fun t => c475 h _x27 h10 h12 h8 t _x42
  have h17 : ¬ p true 2 5 := fun t => c467 h _x27 h10 h2 h8 t _x42
  have h18 : ¬ p true 4 5 := fun t => c431 h _x27 h6 h8 h2 t _x42
  exact c1696 h h14 h7 h9 h13 h15 h16 h17 h18
theorem c16050 (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h4 : ¬ p false 2 4 := fun t => c16044 h t _x17 _x27 _x7
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : ¬ p true 3 6 := fun t => c255 h _x27 h3 h5 h2 h1 t
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p false 4 6 := fun t => c16041 h t _x17 _x27 _x7
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p false 0 2 := fun t => c16048 h t _x17 _x27 _x7
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p true 3 4 := fun t => c191 h _x27 h11 h2 h1 t h9
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h15 : ¬ p true 5 6 := fun t => c16049 h t _x17 _x27 _x7
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p false 0 4 := fun t => c534 h t h0 h14 h16 h7 h13
  have h18 : ¬ p false 1 4 := fun t => c16047 h t _x17 _x27 _x7
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h20 : ¬ p true 2 3 := fun t => c203 h _x27 h11 t h1 h19 h9
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h22 : ¬ p true 0 3 := fun t => c16035 h t _x27 _x7
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h22)
  have h24 : ¬ p false 2 6 := fun t => c294 h h23 h0 h14 h16 t h21
  have h25 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h26 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h25)
  have h27 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h28 : ¬ p false 1 6 := fun t => c14466 h t h10 h0 h8 _x14 h17 h26 h23 h16 h24 h13 _x7
  have h29 : ¬ p true 1 5 := fun t => c15688 h h27 h5 h3 h20 h19 h15 _x27 h11 t h1
  have h30 : p true 1 6 := Classical.byContradiction (fun t => c11 h h28 t)
  have h31 : p true 4 5 := Classical.byContradiction (fun t => c1694 h h22 h20 h12 h6 h25 h29 t h15)
  exact c485 h _x27 h3 h31 h27 h2 h30
theorem c16051 (_x35 : p true 2 5) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 1 4 := fun t => c16047 h t _x17 _x27 _x7
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h5 : ¬ p false 4 6 := fun t => c16041 h t _x17 _x27 _x7
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : ¬ p false 0 2 := fun t => c16048 h t _x17 _x27 _x7
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p true 2 3 := fun t => c203 h _x27 h8 t h0 h4 h6
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h13 : ¬ p false 2 4 := fun t => c16044 h t _x17 _x27 _x7
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p true 3 6 := fun t => c255 h _x27 h12 h14 h11 h0 t
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c16050 h t _x17 _x27 _x7)
  have h19 : ¬ p false 1 6 := fun t => c302 h h2 h17 t h16 h10 h18
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h21 : ¬ p true 5 6 := fun t => c16049 h t _x17 _x27 _x7
  have h22 : ¬ p true 3 4 := fun t => c191 h _x27 h8 h11 h0 t h6
  have h23 : ¬ p true 0 3 := fun t => c16035 h t _x27 _x7
  have h24 : ¬ p true 1 5 := fun t => c15688 h _x35 h14 h12 h9 h4 h21 _x27 h8 t h0
  have h25 : ¬ p true 4 5 := fun t => c485 h _x27 h12 t _x35 h11 h20
  exact c1694 h h23 h9 h22 h15 h1 h24 h25 h21
theorem c16052 (_x17 : p false 3 5) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c16035 h t _x27 _x7
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p false 4 6 := fun t => c16041 h t _x17 _x27 _x7
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p false 2 4 := fun t => c16044 h t _x17 _x27 _x7
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p true 3 6 := fun t => c255 h _x27 h2 h11 h7 h5 t
  have h13 : ¬ p false 1 4 := fun t => c16047 h t _x17 _x27 _x7
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p false 0 2 := fun t => c16048 h t _x17 _x27 _x7
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : ¬ p true 3 4 := fun t => c191 h _x27 h16 h7 h5 t h9
  have h18 : ¬ p true 2 3 := fun t => c203 h _x27 h16 t h5 h14 h9
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h20 : ¬ p true 5 6 := fun t => c16049 h t _x17 _x27 _x7
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h22 : ¬ p false 2 6 := fun t => c294 h h1 h3 h4 h21 t h19
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c15 h h22 t)
  have h24 : ¬ p true 2 5 := fun t => c16051 h t _x17 _x27 _x7
  have h25 : p true 4 5 := Classical.byContradiction (fun t => c1693 h h0 h18 h17 h12 h6 h24 t h20)
  have h26 : p true 1 5 := Classical.byContradiction (fun t => c1695 h h0 h18 h17 h12 h6 t h24 h20)
  exact c483 h _x27 h2 h25 h26 h7 h23
theorem c16053 (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 3 5 := fun t => c16052 h t _x27 _x7
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h1 h0 t h2)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h5 : ¬ p true 0 3 := fun t => c16035 h t _x27 _x7
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : ¬ p false 2 3 := fun t => c15944 h h2 h10 t _x7
  have h12 : ¬ p false 5 6 := fun t => c8418 h h2 t h1 h6 h10 h8 h0
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h15 : ¬ p true 0 2 := fun t => c311 h _x27 t h1 h0 h4 h14
  have h16 : ¬ p true 2 4 := fun t => c707 h _x27 h7 t h13 h4 h14
  have h17 : ¬ p true 1 4 := fun t => c587 h _x27 h7 t h0 h4 h14
  have h18 : ¬ p true 0 1 := fun t => c263 h _x27 t h1 h13 h4 h14
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c1061 h h18 h15 h5 h9 h17 h16 _x37 t)
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c6382 h h18 h6 h20 t h13 h15 h4 _x27 h0)
  exact c100 h h6 h19 h21 h8 h3 h10
theorem c16054 (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c15943 h t _x27 _x7)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16013 h t _x27 _x7)
  have h7 : ¬ p true 0 3 := fun t => c16035 h t _x27 _x7
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : ¬ p false 3 5 := fun t => c16052 h t _x27 _x7
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h9 t h1)
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h4 h1 t h9)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16053 h t _x27 _x7)
  have h14 : ¬ p true 2 6 := fun t => c259 h _x27 h6 h13 h1 h4 t
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h16 : ¬ p false 2 4 := fun t => c492 h h11 h3 h0 h12 t h15
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h18 : ¬ p true 3 6 := fun t => c255 h _x27 h6 h17 h4 h1 t
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h20 : ¬ p false 4 6 := fun t => c582 h h3 h8 h19 t h12 h0
  have h21 : ¬ p false 2 5 := fun t => c288 h h8 h5 h0 t h15 h19
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c20 h h20 t)
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c14 h h21 t)
  have h24 : ¬ p true 5 6 := fun t => c765 h h1 h4 h17 h22 t h10
  have h25 : ¬ p true 0 2 := fun t => c191 h _x27 t h4 h1 h13 h22
  have h26 : ¬ p true 1 6 := fun t => c767 h t h4 h23 h10 h13 h22
  have h27 : ¬ p true 0 1 := fun t => c31 h h6 t h4 h23 h10 h13
  exact c1155 h h27 h25 h7 h2 h26 h14 h18 h24
theorem c16055 (_x9 : p false 1 4) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h1 h0)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h5 : ¬ p false 1 6 := fun t => c598 h h4 _x4 _x16 h2 h3 t
  have h6 : ¬ p false 4 6 := fun t => c12029 h _x4 h3 t _x7 h1 h0
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h1 h0)
  have h8 : ¬ p false 2 4 := fun t => c11192 h t h1 h0
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h1 h0)
  have h10 : ¬ p false 3 6 := fun t => c590 h h4 _x4 _x9 h3 h2 t
  have h11 : ¬ p false 2 3 := fun t => c120 h _x4 h7 t h9 h3 _x9
  have h12 : ¬ p false 5 6 := fun t => c562 h h4 h7 _x16 _x9 h3 t
  have h13 : ¬ p false 0 2 := fun t => c100 h h7 t h9 h3 _x9 _x16
  exact c1582 h h13 _x7 h11 h8 h5 h10 h6 h12
theorem c16056 (_x42 : p true 5 6) (_x22 : p true 0 1) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p false 1 4 := fun t => c16055 h t h1 h0 _x7
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h6 h5)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h9 : ¬ p false 4 6 := fun t => c12029 h h0 h8 t _x7 h6 h5
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h6 h5)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h6 h5)
  have h14 : ¬ p false 2 6 := fun t => c718 h h12 h0 h1 h11 h13 t
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h16 : ¬ p true 3 5 := fun t => c785 h h5 h4 h15 h10 h7 t
  have h17 : ¬ p false 1 6 := fun t => c598 h h12 h0 h1 h11 h8 t
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h6 h5)
  have h20 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h21 : ¬ p true 3 6 := fun t => c761 h h5 h4 h19 h7 _x42 t
  have h22 : ¬ p true 0 2 := fun t => c401 h t _x22 h3 h7 _x42 h15
  have h23 : ¬ p true 2 3 := fun t => c791 h h18 h5 t h19 h7 _x42
  exact c987 h h22 _x25 h20 h6 h23 _x37 h16 h21
theorem c16057 (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p false 1 4 := fun t => c16055 h t h1 h0 _x7
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h5 h4)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h5 h4)
  have h9 : ¬ p false 2 6 := fun t => c718 h h7 h0 h1 h6 h8 t
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h12 : ¬ p false 1 6 := fun t => c598 h h7 h0 h1 h6 h11 t
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p false 4 6 := fun t => c12029 h h0 h11 t _x7 h5 h4
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h5 h4)
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h5 h4)
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h5 h4)
  have h19 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h20 : ¬ p false 0 1 := fun t => c4881 h h0 h17 t _x2
  have h21 : p true 0 1 := Classical.byContradiction (fun t => c1 h h20 t)
  have h22 : ¬ p true 5 6 := fun t => c16056 h t h21 _x37 _x25 _x7
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h22)
  have h24 : ¬ p false 2 3 := fun t => c714 h h7 h0 h1 t h8 h23
  have h25 : ¬ p false 3 6 := fun t => c654 h h0 _x2 h8 h23 t h1
  have h26 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  have h27 : p true 3 6 := Classical.byContradiction (fun t => c18 h h25 t)
  have h28 : ¬ p true 1 5 := fun t => c799 h t h4 h26 h10 h15 h18
  have h29 : ¬ p true 2 5 := fun t => c795 h h13 h4 h26 t h18 h15
  exact c3815 h h28 h27 h16 h26 h3 h4 h13 h15 h22 h29 h19
theorem c16058 (_x1 : ¬ p false 0 1) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c16057 h t _x37 _x25 _x7
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 1 4 := fun t => c16055 h t h2 h1 _x7
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h5 h4)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h5 h4)
  have h9 : ¬ p false 2 6 := fun t => c718 h h7 h1 h2 h6 h8 t
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h11 : ¬ p false 1 6 := fun t => c598 h h7 h1 h2 h6 h10 t
  have h12 : ¬ p false 2 4 := fun t => c11192 h t h5 h4
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h14 : ¬ p true 5 6 := fun t => c16056 h t h13 _x37 _x25 _x7
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : ¬ p false 2 3 := fun t => c714 h h7 h1 h2 t h8 h15
  have h17 : ¬ p false 1 3 := fun t => c594 h h7 h1 h2 t h10 h15
  exact c1180 h _x1 h17 h3 h11 h0 h16 h12 h9
theorem c16059 (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p false 4 6 := fun t => c12029 h h3 h0 t _x7 h2 h1
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h2 h1)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h2 h1)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h2 h1)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : ¬ p false 2 6 := fun t => c718 h h8 h3 h9 h6 h7 t
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p false 1 4 := fun t => c16055 h t h9 h3 _x7
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : ¬ p false 0 2 := fun t => c16057 h t _x37 _x25 _x7
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c16058 h t _x37 _x25 _x7)
  have h17 : ¬ p false 2 3 := fun t => c58 h h3 h16 h0 h7 t h9
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c12669 h h12 t h9 h17 h15 h0 h16 h4 _x7 h8)
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h20 : ¬ p false 5 6 := fun t => c534 h h3 h16 h0 t h18 h9
  have h21 : ¬ p true 5 6 := fun t => c801 h h13 h1 h19 h11 t h5
  exact c21 h h20 h21
theorem c16060 (_x42 : p true 5 6) (_x2 : p false 0 2) (_x25 : ¬ p true 0 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h1 h0)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p false 0 1 := fun t => c4881 h h3 h2 t _x2
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16059 h t _x25 _x7)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h7 : ¬ p false 4 6 := fun t => c12029 h h3 h6 t _x7 h1 h0
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h1 h0)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h1 h0)
  have h10 : ¬ p false 2 4 := fun t => c11192 h t h1 h0
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h1 h0)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h1 h0)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h14 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h17 : ¬ p true 3 6 := fun t => c761 h h0 h16 h8 h9 _x42 t
  have h18 : ¬ p true 2 6 := fun t => c789 h h0 h16 t _x42 h9 h5
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h21 : ¬ p false 1 3 := fun t => c330 h h13 _x2 h12 h6 t h19
  have h22 : ¬ p false 1 6 := fun t => c332 h h2 _x2 h12 h6 t h19
  have h23 : ¬ p false 4 5 := fun t => c15578 h h2 h19 _x2 _x7 h20 h15 h11 t h4
  have h24 : ¬ p false 3 4 := fun t => c718 h h13 h3 t h11 h12 h20
  exact c1277 h h4 _x7 h21 h22 h10 h24 h23 h7
theorem c16061 (_x16 : p false 3 4) (_x2 : p false 0 2) (_x25 : ¬ p true 0 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c16060 h t _x2 _x25 _x7
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16059 h t _x25 _x7)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p false 4 6 := fun t => c12029 h h6 h3 t _x7 h5 h4
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h5 h4)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h5 h4)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h5 h4)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h5 h4)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h15 : ¬ p false 1 6 := fun t => c598 h h13 h6 _x16 h11 h3 t
  have h16 : ¬ p false 2 6 := fun t => c718 h h13 h6 _x16 h11 h12 t
  have h17 : ¬ p false 1 4 := fun t => c16055 h t _x16 h6 _x7
  have h18 : ¬ p false 2 3 := fun t => c714 h h13 h6 _x16 t h12 h1
  have h19 : ¬ p false 3 6 := fun t => c654 h h6 _x2 h12 h1 t _x16
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  exact c13157 h h21 h20 h23 h22 h10 h2 h24 h9 h8 h14
theorem c16062 (_x9 : p false 1 4) (_x2 : p false 0 2) (_x25 : ¬ p true 0 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c16060 h t _x2 _x25 _x7
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16059 h t _x25 _x7)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p false 4 6 := fun t => c12029 h h6 h3 t _x7 h5 h4
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h5 h4)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h5 h4)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h5 h4)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h5 h4)
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h5 h4)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h16 : ¬ p false 3 6 := fun t => c590 h h14 h6 _x9 h3 h12 t
  have h17 : ¬ p false 1 6 := fun t => c456 h h6 _x2 h13 h1 t _x9
  have h18 : ¬ p false 2 3 := fun t => c120 h h6 h10 t h13 h3 _x9
  have h19 : ¬ p false 2 6 := fun t => c470 h h14 h6 _x9 h3 h13 t
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c15 h h19 t)
  have h24 : ¬ p true 2 5 := fun t => c773 h h4 h15 t h11 h8 h20
  exact c13318 h h0 h24 h22 h21 h9 h23 h2 h8 h15 h4
theorem c16063 (_x18 : p false 3 6) (_x2 : p false 0 2) (_x25 : ¬ p true 0 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 3 4 := fun t => c16061 h t _x2 _x25 _x7
  have h1 : ¬ p true 5 6 := fun t => c16060 h t _x2 _x25 _x7
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h4 h3)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p false 0 1 := fun t => c4881 h h6 h5 t _x2
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16059 h t _x25 _x7)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h10 : ¬ p false 4 6 := fun t => c12029 h h6 h9 t _x7 h4 h3
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h4 h3)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h4 h3)
  have h14 : ¬ p false 2 4 := fun t => c11192 h t h4 h3
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h4 h3)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h4 h3)
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h18 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h20 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h21 : ¬ p false 1 3 := fun t => c330 h h17 _x2 h16 h9 t _x18
  have h22 : ¬ p false 1 6 := fun t => c332 h h5 _x2 h16 h9 t _x18
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  have h24 : p false 4 5 := Classical.byContradiction (fun t => c1277 h h7 _x7 h21 h22 h14 h0 t h10)
  have h25 : ¬ p false 2 6 := fun t => c11642 h _x18 h22 h10 t h7 _x2 _x7 h24 h15 h14 h19
  have h26 : ¬ p false 2 3 := fun t => c11224 h _x18 h2 h22 h0 h21 h24 _x2 t h7 _x7 h14 h19
  have h27 : p true 2 6 := Classical.byContradiction (fun t => c15 h h25 t)
  have h28 : p true 2 3 := Classical.byContradiction (fun t => c12 h h26 t)
  have h29 : ¬ p true 2 5 := fun t => c807 h h23 h3 h8 h13 t h27
  exact c13318 h h1 h29 h28 h23 h12 h27 h8 h11 h20 h3
theorem c16064 (_x12 : p false 2 3) (_x2 : p false 0 2) (_x25 : ¬ p true 0 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p false 4 6 := fun t => c12029 h h3 h0 t _x7 h2 h1
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h2 h1)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h2 h1)
  have h9 : ¬ p false 0 1 := fun t => c4881 h h3 h8 t _x2
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h11 : ¬ p false 3 6 := fun t => c16063 h t _x2 _x25 _x7
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c149 h t h10 h7 h6 h5 h12
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h2 h1)
  have h15 : ¬ p true 2 5 := fun t => c773 h h1 h7 t h14 h5 h12
  have h16 : ¬ p true 0 2 := fun t => c165 h t h10 h1 h12 h5 h6
  have h17 : ¬ p false 3 4 := fun t => c16061 h t _x2 _x25 _x7
  have h18 : ¬ p true 5 6 := fun t => c16060 h t _x2 _x25 _x7
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h20 : ¬ p false 2 4 := fun t => c11192 h t h2 h1
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h2 h1)
  have h22 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h23 : ¬ p false 1 6 := fun t => c326 h h22 _x2 _x12 h21 h0 t
  have h24 : ¬ p false 1 3 := fun t => c322 h h22 _x2 _x12 t h0 h19
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c11 h h23 t)
  have h26 : p false 4 5 := Classical.byContradiction (fun t => c1277 h h9 _x7 h24 h23 h20 h17 t h4)
  have h27 : ¬ p true 3 5 := fun t => c759 h h25 h7 h6 h14 t h12
  have h28 : ¬ p true 1 5 := fun t => c15569 h h2 h3 h5 h26 h21 _x12 h10 t _x7
  exact c1090 h h16 h13 _x25 h2 h28 h15 h27 h18
theorem c16065 (_x2 : p false 0 2) (_x25 : ¬ p true 0 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p false 4 6 := fun t => c12029 h h3 h0 t _x7 h2 h1
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h2 h1)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h2 h1)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h2 h1)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h2 h1)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 0 1 := fun t => c4881 h h3 h7 t _x2
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c16060 h t _x2 _x25 _x7
  have h14 : ¬ p false 1 4 := fun t => c16062 h t _x2 _x25 _x7
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : ¬ p false 3 6 := fun t => c16063 h t _x2 _x25 _x7
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h18 : ¬ p true 0 2 := fun t => c165 h t h12 h1 h17 h5 h6
  have h19 : ¬ p true 2 5 := fun t => c773 h h1 h10 t h8 h5 h17
  have h20 : ¬ p true 0 3 := fun t => c149 h t h12 h10 h6 h5 h17
  have h21 : ¬ p false 2 3 := fun t => c16064 h t _x2 _x25 _x7
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h23 : ¬ p true 1 5 := fun t => c751 h t h10 h22 h17 h5 h8
  have h24 : p true 3 5 := Classical.byContradiction (fun t => c1090 h h18 h20 _x25 h2 h23 h19 t h13)
  have h25 : ¬ p true 1 6 := fun t => c3815 h h23 h17 h6 h22 h15 h1 t h5 h13 h19 h10
  have h26 : ¬ p true 2 6 := fun t => c785 h h1 h10 t h5 h8 h24
  have h27 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h25)
  have h28 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h26)
  exact c340 h h7 _x2 h28 h27 h0 h9
theorem c16066 (_x42 : p true 5 6) (_x25 : ¬ p true 0 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c16065 h t _x25 _x7
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16059 h t _x25 _x7)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p false 4 6 := fun t => c12029 h h6 h3 t _x7 h5 h4
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h5 h4)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h5 h4)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h5 h4)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h5 h4)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h15 : ¬ p true 2 5 := fun t => c777 h h4 h14 t _x42 h8 h2
  have h16 : ¬ p true 3 5 := fun t => c765 h h4 h14 h9 h8 _x42 t
  have h17 : ¬ p true 3 6 := fun t => c761 h h4 h14 h9 h11 _x42 t
  have h18 : ¬ p true 2 6 := fun t => c789 h h4 h14 t _x42 h11 h2
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h21 : ¬ p false 0 1 := fun t => c288 h h10 t h3 h12 h20 h19
  have h22 : p true 0 1 := Classical.byContradiction (fun t => c1 h h21 t)
  have h23 : ¬ p true 1 6 := fun t => c429 h h1 h22 t _x42 h11 h9
  have h24 : ¬ p true 1 5 := fun t => c417 h h1 h22 t _x42 h8 h9
  exact c1911 h h13 h24 h15 h16 h5 h23 h18 h17
theorem c16067 (_x1 : ¬ p false 0 1) (_x25 : ¬ p true 0 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c16065 h t _x25 _x7
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16059 h t _x25 _x7)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p false 4 6 := fun t => c12029 h h6 h3 t _x7 h5 h4
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h5 h4)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h5 h4)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h5 h4)
  have h12 : ¬ p false 2 4 := fun t => c11192 h t h5 h4
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h5 h4)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h5 h4)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h16 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h19 : ¬ p true 2 5 := fun t => c41 h h1 h18 h4 h2 h11 t
  have h20 : ¬ p true 2 6 := fun t => c161 h h1 h18 h4 h2 h8 t
  have h21 : ¬ p true 3 5 := fun t => c45 h h1 h18 h4 t h11 h9
  have h22 : ¬ p true 3 6 := fun t => c165 h h1 h18 h4 t h8 h9
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h20)
  have h24 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h22)
  have h25 : ¬ p false 3 4 := fun t => c718 h h15 h6 t h13 h14 h23
  have h26 : ¬ p false 1 3 := fun t => c350 h h15 h10 t h3 h14 h23
  have h27 : ¬ p false 4 5 := fun t => c700 h h6 h10 h24 h23 h14 t
  have h28 : p false 1 6 := Classical.byContradiction (fun t => c1277 h _x1 _x7 h26 t h12 h25 h27 h7)
  have h29 : ¬ p false 2 3 := fun t => c360 h h17 h10 t h23 h28 h3
  have h30 : p true 2 3 := Classical.byContradiction (fun t => c12 h h29 t)
  have h31 : ¬ p true 1 5 := fun t => c69 h h1 h18 t h11 h2 h30
  have h32 : ¬ p true 1 6 := fun t => c189 h h1 h18 t h8 h2 h30
  exact c1911 h h16 h31 h19 h21 h5 h32 h20 h22
theorem c16068 (_x18 : p false 3 6) (_x25 : ¬ p true 0 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c16067 h t _x25 _x7)
  have h1 : ¬ p true 5 6 := fun t => c16066 h t _x25 _x7
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : ¬ p false 0 2 := fun t => c16065 h t _x25 _x7
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16059 h t _x25 _x7)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h8 : ¬ p true 0 6 := fun t => c16054 h t _x7
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : ¬ p false 4 6 := fun t => c12029 h h9 h6 t _x7 h8 h7
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h8 h7)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h8 h7)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h8 h7)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h8 h7)
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h18 : ¬ p false 1 4 := fun t => c590 h h16 h9 t h6 h14 _x18
  have h19 : ¬ p false 3 4 := fun t => c534 h h9 h0 h6 h2 _x18 t
  have h20 : ¬ p false 2 3 := fun t => c13331 h h15 t h2 h9 h12 h16 h0 _x18
  have h21 : ¬ p true 0 3 := fun t => c11841 h _x18 h9 h4 h11 h17 t h8 h7
  have h22 : ¬ p false 2 6 := fun t => c288 h h12 h0 h6 h15 t _x18
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h24 : p true 2 6 := Classical.byContradiction (fun t => c15 h h22 t)
  have h25 : p false 4 5 := Classical.byContradiction (fun t => c1477 h h3 _x7 h20 h22 h18 h19 t h10)
  have h26 : ¬ p true 0 1 := fun t => c161 h h4 t h7 h5 h11 h24
  have h27 : ¬ p true 3 5 := fun t => c785 h h7 h17 h24 h11 h13 t
  have h28 : ¬ p true 1 5 := fun t => c799 h t h7 h23 h24 h11 h13
  have h29 : ¬ p false 1 6 := fun t => c580 h h9 h12 _x18 t h6 h25
  have h30 : p true 2 5 := Classical.byContradiction (fun t => c1095 h h26 h21 _x25 h8 h28 t h27 h1)
  have h31 : p true 1 6 := Classical.byContradiction (fun t => c11 h h29 t)
  exact c807 h h31 h7 h5 h13 h30 h24
end A5.SevenCert
