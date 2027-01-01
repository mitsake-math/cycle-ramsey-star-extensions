import A5Seven088
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c19298 (_x11 : p false 1 6) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x21 : p false 5 6) (_x1 : p false 0 1) (_x27 : p true 0 6) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c19297 h t _x41 _x31
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h h0 t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h7 : ¬ p false 3 4 := fun t => c548 h _x3 _x1 _x11 _x21 h6 t
  have h8 : ¬ p false 2 3 := fun t => c18920 h _x21 _x3 _x11 t h3
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h11 : ¬ p true 1 6 := fun t => c215 h _x27 h5 _x34 h9 h1 t
  have h12 : ¬ p true 1 2 := fun t => c191 h _x27 h5 t h1 h9 _x41
  have h13 : ¬ p true 2 5 := fun t => c809 h _x31 h1 h9 _x41 _x36 t
  have h14 : ¬ p true 5 6 := fun t => c805 h _x31 h1 h9 _x34 _x36 t
  have h15 : ¬ p true 0 1 := fun t => c159 h _x27 t h1 h9 _x34 _x36
  have h16 : ¬ p true 4 5 := fun t => c799 h _x31 h1 h10 _x36 _x41 t
  have h17 : ¬ p true 1 4 := fun t => c203 h _x27 h5 h10 h1 t _x41
  exact c1349 h h15 h12 h17 h11 h2 h13 h16 h14
theorem c19299 (_x3 : p false 0 3) (_x21 : p false 5 6) (_x1 : p false 0 1) (_x6 : ¬ p false 0 6) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c19297 h t _x41 _x31
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h h0 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 h1)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h9 : ¬ p false 2 4 := fun t => c19026 h _x1 _x3 h8 t h2
  have h10 : ¬ p false 2 6 := fun t => c18985 h _x21 _x3 _x1 t h2
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h13 : ¬ p false 1 6 := fun t => c19298 h t h12 h11 _x3 _x21 _x1 h3 _x41 _x31
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p true 3 4 := fun t => c215 h h3 h7 h11 t h1 h14
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h17 : ¬ p false 2 3 := fun t => c18939 h t h16 h5 h8 _x1
  have h18 : ¬ p false 2 5 := fun t => c18898 h _x1 h16 _x3 t h8
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  have h21 : ¬ p true 1 4 := fun t => c203 h h3 h7 h19 h1 t _x41
  have h22 : ¬ p true 3 6 := fun t => c823 h _x31 h1 t _x41 h11 h20
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h24 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h22)
  exact c520 h _x3 _x1 h23 h8 _x21 h24
theorem c19300 (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x11 : ¬ p false 1 6) (_x3 : ¬ p false 0 3) (_x1 : p false 0 1) (_x6 : ¬ p false 0 6) (_x8 : ¬ p false 1 3) (_x41 : p true 4 6) (_x23 : p true 0 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 h0)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h6 : ¬ p true 2 4 := fun t => c217 h h4 _x23 t _x41 h5 h0
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p false 3 4 := fun t => c18931 h t _x1 h3 h7 h2
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c1736 h _x3 _x8 t h8 _x6 _x11 _x15 _x20)
  have h11 : ¬ p true 1 4 := fun t => c225 h h4 _x23 h9 _x41 t h0
  have h12 : ¬ p false 1 4 := fun t => c46 h h2 _x1 t h7 h10 h3
  exact c9 h h12 h11
theorem c19301 (_x11 : ¬ p false 1 6) (_x21 : p false 5 6) (_x1 : p false 0 1) (_x6 : ¬ p false 0 6) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p false 1 3 := fun t => c19297 h t _x41 _x31
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h h1 t)
  have h3 : ¬ p false 0 3 := fun t => c19299 h t _x21 _x1 _x6 _x41 _x31
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p true 4 5 := fun t => c555 h h0 h4 h2 _x31 t _x41
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 h2)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h13 : ¬ p true 2 4 := fun t => c217 h h4 h10 t _x41 h12 h2
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : ¬ p false 3 4 := fun t => c18931 h t _x1 h6 h14 h8
  have h16 : ¬ p false 4 6 := fun t => c18906 h t _x21 h8 h14 _x1
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c19300 h t h16 _x11 h3 _x1 _x6 h1 _x41 h10)
  have h19 : ¬ p false 1 4 := fun t => c396 h h8 _x1 t h14 h18 _x21
  have h20 : ¬ p false 3 6 := fun t => c18908 h t h18 h6 h8 _x1
  have h21 : ¬ p false 0 4 := fun t => c18973 h _x21 h18 h11 t _x1
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h24 : p true 0 4 := Classical.byContradiction (fun t => c4 h h21 t)
  have h25 : ¬ p true 3 5 := fun t => c571 h h0 h4 t _x31 h22 _x41
  have h26 : ¬ p true 5 6 := fun t => c563 h h0 h4 h17 h22 _x31 t
  exact c18705 h h13 h23 h22 h5 h12 _x41 h25 h26 h24 h17 h0 h2 h4
theorem c19302 (_x15 : p false 2 6) (_x21 : p false 5 6) (_x1 : p false 0 1) (_x6 : ¬ p false 0 6) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c19301 h t _x21 _x1 _x6 _x41 _x31)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p false 1 3 := fun t => c19297 h t _x41 _x31
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h h2 t)
  have h4 : ¬ p false 0 3 := fun t => c19299 h t _x21 _x1 _x6 _x41 _x31
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p true 4 5 := fun t => c555 h h1 h5 h3 _x31 t _x41
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 h3)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h13 : ¬ p false 3 6 := fun t => c18908 h t _x15 h7 h9 _x1
  have h14 : ¬ p false 2 4 := fun t => c418 h h9 _x1 h0 _x15 t h12
  have h15 : ¬ p false 0 4 := fun t => c18973 h _x21 _x15 h12 t _x1
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h19 : ¬ p true 1 4 := fun t => c211 h h1 h11 h17 t h3 h16
  have h20 : ¬ p true 0 1 := fun t => c165 h h11 t h3 h16 _x41 h17
  have h21 : ¬ p true 1 6 := fun t => c217 h h5 h11 h17 _x41 t h3
  have h22 : ¬ p true 1 2 := fun t => c227 h h1 h5 h3 t h17 _x41
  exact c11759 h h19 h22 h8 h18 h20 h21 h11 h5 h16 _x41 h6 h17
theorem c19303 (_x34 : p true 2 4) (_x35 : ¬ p true 2 5) (_x36 : p true 2 6) (_x24 : p true 0 3) (_x1 : p false 0 1) (_x27 : p true 0 6) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c19297 h t _x41 _x31
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h h0 t)
  have h2 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : ¬ p true 1 4 := fun t => c225 h _x24 h3 _x36 _x41 t h1
  have h5 : ¬ p true 5 6 := fun t => c345 h _x24 h3 _x36 t _x31 h1
  have h6 : ¬ p true 4 5 := fun t => c555 h _x27 _x24 h1 _x31 t _x41
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h10 : ¬ p true 1 6 := fun t => c217 h _x24 h3 _x34 _x41 t h1
  have h11 : ¬ p true 1 2 := fun t => c227 h _x27 _x24 h1 t _x34 _x41
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1349 h t h11 h4 h10 h7 _x35 h6 h5)
  have h13 : ¬ p true 3 4 := fun t => c159 h _x27 h12 h1 t _x34 _x36
  have h14 : ¬ p true 2 3 := fun t => c155 h _x27 h12 h1 t _x34 _x41
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  exact c18939 h h16 h15 h8 h9 _x1
theorem c19304 (_x21 : p false 5 6) (_x1 : p false 0 1) (_x6 : ¬ p false 0 6) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c19297 h t _x41 _x31
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h h0 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 h1)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p false 0 3 := fun t => c19299 h t _x21 _x1 _x6 _x41 _x31
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p true 4 5 := fun t => c555 h h3 h9 h1 _x31 t _x41
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c19301 h t _x21 _x1 _x6 _x41 _x31)
  have h12 : ¬ p false 2 6 := fun t => c19302 h t _x21 _x1 _x6 _x41 _x31
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p true 2 5 := fun t => c18112 h h1 h8 t h13 _x31
  have h15 : ¬ p true 5 6 := fun t => c345 h h9 h7 h13 t _x31 h1
  have h16 : ¬ p true 1 4 := fun t => c225 h h9 h7 h13 _x41 t h1
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h18 : ¬ p true 2 4 := fun t => c19303 h t h14 h13 h9 _x1 h3 _x41 _x31
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h20 : ¬ p false 0 4 := fun t => c18929 h _x21 h19 h5 h11 t
  have h21 : ¬ p false 3 4 := fun t => c18979 h _x21 t h11 h19 h2
  have h22 : ¬ p false 2 3 := fun t => c826 h h11 h17 h19 t h2 _x21
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c16 h h21 t)
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h26 : ¬ p true 1 6 := fun t => c205 h h23 h7 h25 h1 t _x41
  have h27 : ¬ p true 1 2 := fun t => c229 h h23 h9 h1 t h13 _x41
  have h28 : ¬ p true 0 1 := fun t => c161 h h7 t h1 h24 _x41 h13
  exact c1349 h h28 h27 h16 h26 h4 h14 h10 h15
theorem c19305 (_x1 : p false 0 1) (_x6 : ¬ p false 0 6) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c19297 h t _x41 _x31
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h h0 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 h1)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h9 : ¬ p false 5 6 := fun t => c19304 h t _x1 _x6 _x41 _x31
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p true 2 3 := fun t => c323 h h3 h7 t h1 _x31 h10
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c18899 h h12 t _x1 h2 h8
  have h14 : ¬ p false 3 4 := fun t => c18939 h h12 t h5 h8 _x1
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  exact c595 h h3 h15 h16 h1 _x31 h10
theorem c19306 (_x9 : p false 1 4) (_x12 : p false 2 3) (_x37 : p true 3 4) (_x6 : ¬ p false 0 6) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : ¬ p false 1 3 := fun t => c19297 h t _x41 _x31
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h h2 t)
  have h4 : ¬ p false 0 1 := fun t => c19305 h t _x6 _x41 _x31
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h6 : ¬ p true 2 6 := fun t => c161 h h1 h5 h3 _x37 _x41 t
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h4)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : ¬ p true 5 6 := fun t => c595 h h9 h8 _x37 h3 _x31 t
  have h11 : ¬ p true 3 5 := fun t => c527 h h9 h5 _x31 t _x37 _x41
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 h3)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h16 : ¬ p false 0 3 := fun t => c18919 h _x9 _x12 t h14 h15
  have h17 : ¬ p false 3 6 := fun t => c19022 h _x9 t h7 h15 h12
  have h18 : ¬ p false 1 6 := fun t => c844 h t _x9 h15 h12 _x12 h7
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h22 : ¬ p true 4 5 := fun t => c555 h h9 h19 h3 _x31 t _x41
  have h23 : p true 2 4 := Classical.byContradiction (fun t => c18689 h h6 t h20 h11 h21 h22 h10 _x41 h4 h3)
  exact c165 h h1 h5 h3 h20 _x41 h23
theorem c19307 (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x12 : p false 2 3) (_x16 : ¬ p false 3 4) (_x6 : ¬ p false 0 6) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 1 := fun t => c19305 h t _x6 _x41 _x31
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h0)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : ¬ p false 1 3 := fun t => c19297 h t _x41 _x31
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h h3 t)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h6 : ¬ p true 5 6 := fun t => c595 h h2 h1 h5 h4 _x31 t
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h h0 t)
  have h11 : ¬ p true 2 6 := fun t => c161 h h9 h10 h4 h5 _x41 t
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : ¬ p true 3 5 := fun t => c527 h h2 h10 _x31 t h5 _x41
  have h14 : ¬ p true 1 2 := fun t => c191 h h2 h9 t h4 h5 _x41
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 h4)
  have h16 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h19 : ¬ p true 4 5 := fun t => c555 h h2 _x24 h4 _x31 t _x41
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c1538 h h14 _x33 t h11 h16 h13 h19 h6)
  have h21 : ¬ p true 1 6 := fun t => c217 h _x24 h9 h20 _x41 t h4
  have h22 : ¬ p true 3 6 := fun t => c165 h h9 h10 h4 t _x41 h20
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h24 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h22)
  have h25 : ¬ p false 0 3 := fun t => c18920 h h7 t h23 _x12 h17
  have h26 : ¬ p false 4 6 := fun t => c19023 h t _x12 h18 h15 h23
  have h27 : p false 2 4 := Classical.byContradiction (fun t => c19239 h h12 h25 _x6 h17 _x16 t h26 _x12 h23 h15 _x31)
  exact c18955 h h24 h27 h18 h23 h15
theorem c19308 (_x33 : ¬ p true 2 3) (_x12 : p false 2 3) (_x16 : ¬ p false 3 4) (_x6 : ¬ p false 0 6) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 1 := fun t => c19305 h t _x6 _x41 _x31
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h0)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : ¬ p false 1 3 := fun t => c19297 h t _x41 _x31
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h h3 t)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h6 : ¬ p true 5 6 := fun t => c595 h h2 h1 h5 h4 _x31 t
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h h0 t)
  have h11 : ¬ p true 2 6 := fun t => c161 h h9 h10 h4 h5 _x41 t
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : ¬ p true 3 5 := fun t => c527 h h2 h10 _x31 t h5 _x41
  have h14 : ¬ p true 1 2 := fun t => c191 h h2 h9 t h4 h5 _x41
  have h15 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h18 : ¬ p true 0 3 := fun t => c19307 h t _x33 _x12 _x16 _x6 _x41 _x31
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h20 : ¬ p false 1 6 := fun t => c18920 h h7 h19 t _x12 h16
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h22 : ¬ p true 2 4 := fun t => c215 h h2 h9 t h5 h4 h21
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h22)
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c1538 h h14 _x33 h22 h11 h15 h13 t h6)
  have h25 : ¬ p false 3 6 := fun t => c698 h h16 h19 t h12 h23 h17
  have h26 : ¬ p true 3 6 := fun t => c603 h h2 h1 h24 _x31 h4 t
  exact c18 h h25 h26
theorem c19309 (_x12 : p false 2 3) (_x16 : ¬ p false 3 4) (_x6 : ¬ p false 0 6) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p false 1 3 := fun t => c19297 h t _x41 _x31
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h h2 t)
  have h4 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p false 1 4 := fun t => c19306 h t _x12 h0 _x6 _x41 _x31
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c19308 h t _x12 _x16 _x6 _x41 _x31)
  exact c203 h h1 h5 h8 h3 h7 _x41
theorem c19310 (_x16 : ¬ p false 3 4) (_x6 : ¬ p false 0 6) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 1 := fun t => c19305 h t _x6 _x41 _x31
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h0)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h0 t)
  have h3 : ¬ p false 1 3 := fun t => c19297 h t _x41 _x31
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h h3 t)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 h4)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h13 : ¬ p true 2 6 := fun t => c161 h h10 h2 h4 h12 _x41 t
  have h14 : ¬ p true 5 6 := fun t => c595 h h6 h1 h12 h4 _x31 t
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : ¬ p false 2 3 := fun t => c19309 h t _x16 _x6 _x41 _x31
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h19 : ¬ p true 2 4 := fun t => c155 h h6 h2 h4 h18 t _x41
  have h20 : ¬ p true 1 4 := fun t => c203 h h6 h10 h18 h4 t _x41
  have h21 : ¬ p true 1 6 := fun t => c189 h h10 h2 t _x41 h12 h18
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h19)
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h25 : ¬ p false 0 4 := fun t => c18929 h h16 h22 h8 h24 t
  have h26 : ¬ p false 3 6 := fun t => c18955 h t h22 h11 h24 h5
  exact c8453 h _x6 h17 h3 h23 h11 h26 h25 _x16 h15 h16 h24 h22
theorem c19311 (_x33 : p true 2 3) (_x6 : ¬ p false 0 6) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c19310 h t _x6 _x41 _x31)
  have h1 : ¬ p false 0 1 := fun t => c19305 h t _x6 _x41 _x31
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h4 : ¬ p false 1 3 := fun t => c19297 h t _x41 _x31
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c8 h h4 t)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 h5)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p true 5 6 := fun t => c323 h h7 h9 _x33 h5 _x31 t
  have h11 : ¬ p true 2 4 := fun t => c155 h h7 h3 h5 _x33 t _x41
  have h12 : ¬ p true 1 6 := fun t => c205 h h2 h9 _x33 h5 t _x41
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  exact c18979 h h13 h0 h15 h14 h6
theorem c19312 (_x37 : p true 3 4) (_x34 : ¬ p true 2 4) (_x42 : ¬ p true 5 6) (_x6 : ¬ p false 0 6) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : ¬ p false 1 3 := fun t => c19297 h t _x41 _x31
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c8 h h4 t)
  have h6 : ¬ p true 2 3 := fun t => c19311 h t _x6 _x41 _x31
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p true 3 5 := fun t => c5792 h h7 h5 t h3
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c19310 h t _x6 _x41 _x31)
  have h10 : ¬ p false 0 1 := fun t => c19305 h t _x6 _x41 _x31
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p true 1 2 := fun t => c191 h h12 h3 t h5 _x37 _x41
  have h16 : ¬ p true 2 6 := fun t => c161 h h3 h11 h5 _x37 _x41 t
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c1538 h h15 h6 _x34 h16 h13 h8 t _x42)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h19 : ¬ p true 0 3 := fun t => c555 h h12 t h5 _x31 h17 _x41
  have h20 : ¬ p false 0 3 := fun t => c684 h h14 t h9 h0 h18 h1
  exact c3 h h20 h19
theorem c19313 (_x15 : p false 2 6) (_x34 : ¬ p true 2 4) (_x42 : ¬ p true 5 6) (_x6 : ¬ p false 0 6) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c19310 h t _x6 _x41 _x31)
  have h3 : ¬ p true 2 3 := fun t => c19311 h t _x6 _x41 _x31
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : ¬ p false 1 6 := fun t => c18986 h h4 h5 t h2 h1
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p false 1 3 := fun t => c19297 h t _x41 _x31
  have h11 : p true 1 3 := Classical.byContradiction (fun t => c8 h h10 t)
  have h12 : ¬ p true 3 5 := fun t => c5792 h h4 h11 t h9
  have h13 : ¬ p false 0 1 := fun t => c19305 h t _x6 _x41 _x31
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 h11)
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h16 : ¬ p true 0 5 := fun t => c10284 h t h11
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : ¬ p false 0 3 := fun t => c684 h h17 t h2 h0 _x15 h5
  have h19 : ¬ p false 1 4 := fun t => c18981 h h5 h2 h14 _x15 t
  have h20 : ¬ p false 0 4 := fun t => c716 h h17 t h2 h4 _x15 h5
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c877 h h8 h18 h20 _x6 h10 h19 t h6)
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h24 : ¬ p true 4 5 := fun t => c555 h h15 h21 h11 _x31 t _x41
  have h25 : ¬ p false 3 6 := fun t => c18891 h h22 t h5 h0 h2
  have h26 : ¬ p true 2 6 := fun t => c225 h h21 h9 t _x41 h23 h11
  have h27 : ¬ p true 3 6 := fun t => c18689 h h26 _x34 t h12 h7 h24 _x42 _x41 h13 h11
  exact c18 h h25 h27
theorem c19314 (_x9 : p false 1 4) (_x15 : ¬ p false 2 6) (_x11 : ¬ p false 1 6) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x5 : p false 0 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : ¬ p false 0 3 := fun t => c18919 h _x9 _x12 t _x5 h1
  have h3 : ¬ p false 3 6 := fun t => c18895 h t _x21 _x9 h1 _x12
  have h4 : ¬ p false 4 6 := fun t => c19021 h t _x21 _x12 _x17 _x9
  have h5 : ¬ p false 0 4 := fun t => c18926 h _x12 t _x9 _x5 _x17
  exact c1136 h _x1 h0 h2 h5 _x11 _x15 h3 h4
theorem c19315 (_x34 : ¬ p true 2 4) (_x42 : ¬ p true 5 6) (_x6 : ¬ p false 0 6) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : ¬ p false 0 1 := fun t => c19305 h t _x6 _x41 _x31
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c19310 h t _x6 _x41 _x31)
  have h6 : ¬ p true 2 3 := fun t => c19311 h t _x6 _x41 _x31
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h9 : ¬ p false 1 6 := fun t => c18986 h h7 h8 t h5 h4
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p true 2 5 := fun t => c453 h h3 h1 t _x31 h10 _x41
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h13 : ¬ p false 1 3 := fun t => c19297 h t _x41 _x31
  have h14 : p true 1 3 := Classical.byContradiction (fun t => c8 h h13 t)
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 h14)
  have h16 : ¬ p true 0 5 := fun t => c10284 h t h14
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : ¬ p true 3 4 := fun t => c19312 h t _x34 _x42 _x6 _x41 _x31
  have h19 : ¬ p false 2 6 := fun t => c19313 h t _x34 _x42 _x6 _x41 _x31
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h19 t)
  have h21 : ¬ p true 4 5 := fun t => c413 h h1 h12 _x31 t _x41 h20
  have h22 : ¬ p false 1 4 := fun t => c19314 h t h19 h9 h8 h7 h2 h15 h17 _x31
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h h22 t)
  have h24 : ¬ p true 0 3 := fun t => c225 h t h1 h20 _x41 h23 h14
  have h25 : ¬ p true 3 6 := fun t => c223 h h3 h1 h20 t h14 h23
  exact c1693 h h24 h6 h18 h25 h16 h11 h21 _x42
theorem c19316 (_x42 : ¬ p true 5 6) (_x6 : ¬ p false 0 6) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 2 3 := fun t => c19311 h t _x6 _x41 _x31
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c19310 h t _x6 _x41 _x31)
  have h3 : ¬ p false 0 1 := fun t => c19305 h t _x6 _x41 _x31
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h3)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p false 1 3 := fun t => c19297 h t _x41 _x31
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c8 h h7 t)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h8
  have h10 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h14 : ¬ p false 1 6 := fun t => c18986 h h1 h13 t h2 h12
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : ¬ p true 2 5 := fun t => c453 h h4 h11 t _x31 h15 _x41
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c19315 h t _x42 _x6 _x41 _x31)
  have h18 : ¬ p true 0 3 := fun t => c217 h t h11 h17 _x41 h15 h8
  have h19 : ¬ p true 3 6 := fun t => c165 h h11 h5 h8 t _x41 h17
  have h20 : ¬ p true 3 4 := fun t => c215 h h6 h11 h17 t h8 h15
  have h21 : ¬ p true 4 5 := fun t => c447 h h6 h11 h17 t _x31 h15
  exact c1693 h h18 h0 h20 h19 h9 h16 h21 _x42
theorem c19317 (_x6 : ¬ p false 0 6) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c19297 h t _x41 _x31
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h h0 t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : ¬ p false 0 1 := fun t => c19305 h t _x6 _x41 _x31
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h8)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c19310 h t _x6 _x41 _x31)
  have h12 : ¬ p true 2 3 := fun t => c19311 h t _x6 _x41 _x31
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c19316 h t _x6 _x41 _x31)
  have h15 : ¬ p true 2 4 := fun t => c417 h h5 h9 _x31 h14 _x41 t
  have h16 : ¬ p true 0 3 := fun t => c557 h h10 t h1 _x31 h14 _x41
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h19 : ¬ p false 1 4 := fun t => c18919 h t h13 h18 h3 h6
  have h20 : ¬ p false 1 5 := fun t => c18922 h t h11 h17 h18 h3
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h22 : ¬ p true 2 5 := fun t => c451 h h7 h5 t _x31 h21 _x41
  have h23 : ¬ p true 2 6 := fun t => c465 h h10 h5 t h14 _x31 h21
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h22)
  have h25 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h23)
  have h26 : ¬ p false 5 6 := fun t => c684 h h3 h18 h11 h17 h25 t
  have h27 : ¬ p false 4 6 := fun t => c688 h h3 h18 h11 t h25 h24
  have h28 : ¬ p false 3 6 := fun t => c698 h h3 h18 t h25 h17 h6
  exact c1368 h h8 h0 h19 h20 _x6 h28 h27 h26
theorem c19318 (_x3 : p false 0 3) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : ¬ p false 1 3 := fun t => c19297 h t _x41 _x31
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h h2 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c10884 h _x34 t h3)
  have h5 : ¬ p true 2 3 := fun t => c323 h h4 h1 t h3 _x31 _x42
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p true 3 5 := fun t => c5792 h h6 h3 t h1
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c19317 h t _x41 _x31)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h14 : ¬ p false 0 1 := fun t => c19026 h t _x3 h13 h9 h8
  have h15 : ¬ p false 1 4 := fun t => c18919 h t h6 _x3 h12 h13
  have h16 : ¬ p false 2 6 := fun t => c694 h h10 _x3 h8 h13 h9 t
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h14)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  exact c465 h h17 h1 h19 _x42 _x31 h18
theorem c19319 (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c19317 h t _x41 _x31)
  have h1 : ¬ p false 1 3 := fun t => c19297 h t _x41 _x31
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h h1 t)
  have h3 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c10884 h _x34 t h2)
  have h7 : ¬ p true 2 3 := fun t => c323 h h6 h4 t h2 _x31 _x42
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p true 3 5 := fun t => c5792 h h8 h2 t h4
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : ¬ p false 0 3 := fun t => c19318 h t _x34 _x42 _x41 _x31
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p true 2 6 := fun t => c345 h h12 h4 t _x42 _x31 h2
  have h14 : ¬ p true 0 4 := fun t => c557 h t h12 h2 _x31 _x42 _x41
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  exact c724 h h0 h16 h5 h10 h8 h15
theorem c19320 (_x42 : p true 5 6) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c19317 h t _x41 _x31)
  have h1 : ¬ p false 1 3 := fun t => c19297 h t _x41 _x31
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h h1 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c19319 h t _x42 _x41 _x31)
  have h9 : ¬ p true 0 1 := fun t => c417 h h6 t _x31 _x42 _x41 h8
  have h10 : ¬ p true 2 3 := fun t => c793 h _x31 h2 t h8 _x41 _x42
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h13 : ¬ p false 3 4 := fun t => c18939 h h12 t h4 h7 h11
  have h14 : ¬ p true 3 5 := fun t => c5792 h h12 h2 t h6
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h17 : ¬ p true 2 6 := fun t => c805 h _x31 h2 h15 h8 t _x42
  have h18 : ¬ p false 1 6 := fun t => c18887 h h0 h12 t h4 h16
  have h19 : ¬ p false 0 4 := fun t => c18899 h h12 t h11 h16 h7
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h23 : ¬ p false 3 6 := fun t => c18908 h t h20 h16 h4 h11
  have h24 : ¬ p true 0 3 := fun t => c217 h t h6 h8 _x41 h21 h2
  have h25 : ¬ p true 0 6 := fun t => c215 h t h6 h8 h15 h2 h21
  have h26 : ¬ p true 2 5 := fun t => c803 h h21 h2 h15 h8 t _x42
  have h27 : p true 3 6 := Classical.byContradiction (fun t => c18 h h23 t)
  exact c17426 h h27 h26 _x41 h10 h22 h24 h25 h6 h2 h17
theorem c19321 (_x12 : p false 2 3) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 5 6 := fun t => c19320 h t _x41 _x31
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c19317 h t _x41 _x31)
  have h3 : ¬ p false 1 3 := fun t => c19297 h t _x41 _x31
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h h3 t)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h10 : ¬ p true 3 5 := fun t => c5792 h _x12 h4 t h8
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h12 : ¬ p false 1 6 := fun t => c18887 h h2 _x12 t h6 h11
  have h13 : ¬ p false 0 1 := fun t => c18975 h h2 h1 _x12 h11 t
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h13)
  have h17 : ¬ p true 2 3 := fun t => c205 h h16 h8 t h4 h14 _x41
  have h18 : ¬ p true 0 3 := fun t => c217 h t h8 _x34 _x41 h14 h4
  have h19 : ¬ p true 3 6 := fun t => c165 h h8 h15 h4 t _x41 _x34
  have h20 : ¬ p true 2 5 := fun t => c453 h h16 h8 t _x31 h14 _x41
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h24 : ¬ p false 2 4 := fun t => c670 h h2 h21 _x12 t h9 h1
  have h25 : ¬ p false 1 5 := fun t => c18977 h t h1 h2 h21 _x12
  have h26 : ¬ p false 0 4 := fun t => c722 h h2 t h9 h23 _x12 h22
  have h27 : ¬ p false 4 6 := fun t => c674 h h2 h21 _x12 h23 h9 t
  have h28 : p false 3 4 := Classical.byContradiction (fun t => c1270 h h13 h3 h25 h12 h26 h24 t h27)
  have h29 : ¬ p false 2 6 := fun t => c686 h h2 h21 h28 h9 h23 t
  have h30 : p true 2 6 := Classical.byContradiction (fun t => c15 h h29 t)
  have h31 : ¬ p true 3 4 := fun t => c161 h h8 h15 h4 t _x41 h30
  have h32 : ¬ p true 4 5 := fun t => c413 h h8 h15 _x31 t _x41 h30
  exact c1693 h h18 h17 h31 h19 h5 h20 h32 h0
theorem c19322 (_x25 : p true 0 4) (_x3 : p false 0 3) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c19321 h t _x34 _x41 _x31
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p true 5 6 := fun t => c19320 h t _x41 _x31
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c19317 h t _x41 _x31)
  have h5 : ¬ p false 1 3 := fun t => c19297 h t _x41 _x31
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c8 h h5 t)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h6
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h12 : ¬ p true 1 6 := fun t => c205 h _x25 h10 h1 h6 t _x41
  have h13 : ¬ p true 4 5 := fun t => c85 h _x25 h10 h1 h6 _x31 t
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c11779 h h13 t h6)
  have h16 : ¬ p true 0 1 := fun t => c155 h h15 t h6 h1 _x34 _x41
  have h17 : ¬ p true 1 4 := fun t => c203 h h15 h10 h1 h6 t _x41
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h20 : ¬ p true 2 6 := fun t => c19298 h h14 t _x34 _x3 h3 h18 h15 _x41 _x31
  have h21 : ¬ p false 2 6 := fun t => c18912 h h19 h4 t h11 h8
  exact c15 h h21 h20
theorem c19323 (_x3 : p false 0 3) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c19321 h t _x34 _x41 _x31
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p true 5 6 := fun t => c19320 h t _x41 _x31
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c19317 h t _x41 _x31)
  have h5 : ¬ p false 1 3 := fun t => c19297 h t _x41 _x31
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c8 h h5 t)
  have h7 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h10 : ¬ p true 0 4 := fun t => c19322 h t _x3 _x34 _x41 _x31
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h10 t)
  have h13 : ¬ p false 2 6 := fun t => c18973 h h3 t h9 h11 h12
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : ¬ p true 4 5 := fun t => c799 h _x31 h6 h1 h14 _x41 t
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c11779 h h15 t h6)
  have h17 : ¬ p true 1 4 := fun t => c203 h h16 h8 h1 h6 t _x41
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h19 : ¬ p false 3 6 := fun t => c520 h _x3 h12 h18 h9 h3 t
  have h20 : ¬ p false 2 5 := fun t => c18943 h h18 h3 h11 h4 t
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c14 h h20 t)
  exact c823 h _x31 h6 h21 _x41 _x34 h22
theorem c19324 (_x34 : p true 2 4) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 5 6 := fun t => c19320 h t _x41 _x31
  have h1 : ¬ p false 1 3 := fun t => c19297 h t _x41 _x31
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h h1 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p false 2 3 := fun t => c19321 h t _x34 _x41 _x31
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : ¬ p false 0 3 := fun t => c19323 h t _x34 _x41 _x31
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c11931 h h8 t h2)
  have h11 : ¬ p true 4 5 := fun t => c555 h h10 h9 h2 _x31 t _x41
  have h12 : ¬ p true 1 6 := fun t => c217 h h9 h5 _x34 _x41 t h2
  have h13 : ¬ p true 1 2 := fun t => c227 h h10 h9 h2 t _x34 _x41
  have h14 : ¬ p true 0 1 := fun t => c155 h h10 t h2 h7 _x34 _x41
  have h15 : ¬ p true 1 4 := fun t => c203 h h10 h5 h7 h2 t _x41
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c1348 h h14 h13 h15 h12 h3 t h11 h0)
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c1349 h h14 h13 h15 h12 h3 t h11 h0)
  exact c691 h h10 h9 h16 h17 _x34 _x41
theorem c19325 (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : ¬ p false 1 3 := fun t => c19297 h t _x41 _x31
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h h3 t)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c19317 h t _x41 _x31)
  have h8 : ¬ p true 5 6 := fun t => c19320 h t _x41 _x31
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p true 2 4 := fun t => c19324 h t _x41 _x31
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c10884 h h10 t h4)
  have h13 : ¬ p false 1 6 := fun t => c18930 h h7 h11 t h2 h6
  have h14 : ¬ p false 0 1 := fun t => c18949 h h7 h9 t h2 h11
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h14)
  have h17 : ¬ p true 2 3 := fun t => c205 h h16 h1 t h4 h15 _x41
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h19 : ¬ p true 3 5 := fun t => c5792 h h18 h4 t h1
  have h20 : ¬ p false 3 6 := fun t => c738 h h7 h6 h2 h11 h18 t
  have h21 : ¬ p false 0 3 := fun t => c670 h h7 t h18 h11 h2 h9
  have h22 : p false 3 5 := Classical.byContradiction (fun t => c19176 h h4 h9 h7 h11 h18 h14 h2 t)
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h24 : p true 0 3 := Classical.byContradiction (fun t => c3 h h21 t)
  have h25 : ¬ p false 4 6 := fun t => c734 h h7 h6 h22 h18 h11 t
  have h26 : ¬ p false 0 4 := fun t => c706 h h7 t h11 h18 h22 h9
  have h27 : ¬ p true 4 5 := fun t => c603 h h12 h16 t _x31 h4 h23
  have h28 : p false 2 6 := Classical.byContradiction (fun t => c1136 h h14 h0 h21 h26 h13 t h20 h25)
  have h29 : p true 2 6 := Classical.byContradiction (fun t => c18689 h t h10 h23 h19 h15 h27 h8 _x41 h14 h4)
  have h30 : ¬ p false 1 4 := fun t => c18912 h t h7 h28 h2 h6
  have h31 : ¬ p true 1 4 := fun t => c225 h h24 h1 h29 _x41 t h4
  exact c9 h h30 h31
theorem c19326 (_x9 : p false 1 4) (_x40 : ¬ p true 4 5) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x24 : p true 0 3) (_x13 : p false 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p true 3 5 := fun t => c5792 h _x12 _x29 t h4
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : ¬ p false 1 6 := fun t => c19023 h h1 _x12 h2 h6 t
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 0 1 := fun t => c46 h h10 t _x9 _x13 _x12 h6
  have h12 : ¬ p false 5 6 := fun t => c19021 h h1 t _x12 h6 _x9
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h11)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h16 : ¬ p true 2 5 := fun t => c337 h _x24 h4 t h15 h8 _x29
  have h17 : ¬ p true 2 6 := fun t => c345 h _x24 h4 t h15 _x31 _x29
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h19 : ¬ p true 3 6 := fun t => c13180 h h16 t _x31 h13 h17 h4 h0 _x24 h14 h15 _x40
  have h20 : ¬ p false 3 6 := fun t => c19020 h h1 t _x9 h6 h18
  exact c18 h h20 h19
theorem c19327 (_x42 : p true 5 6) (_x9 : ¬ p false 1 4) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x12 : p false 2 3) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x24 : p true 0 3) (_x31 : p true 1 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p true 3 5 := fun t => c5792 h _x12 _x29 t h5
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p false 1 6 := fun t => c19023 h h2 _x12 h3 h7 t
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p true 2 6 := fun t => c345 h _x24 h5 t _x42 _x31 _x29
  have h12 : ¬ p true 3 4 := fun t => c563 h _x27 _x24 t h0 _x31 _x42
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h15 : ¬ p false 1 3 := fun t => c19024 h h2 h13 h7 h3 t
  have h16 : ¬ p false 0 4 := fun t => c726 h h10 t h2 h13 _x12 h7
  have h17 : ¬ p false 1 5 := fun t => c19018 h t h2 h13 h7 h14
  exact c877 h h4 _x3 h16 _x6 h15 _x9 h17 h8
theorem c19328 (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x9 : ¬ p false 1 4) (_x40 : ¬ p true 4 5) (_x3 : ¬ p false 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : ¬ p false 0 1 := fun t => c18906 h h1 h5 h3 h4 t
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h6)
  have h8 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p true 3 5 := fun t => c5792 h _x12 _x29 t h9
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h12 : ¬ p false 1 3 := fun t => c18980 h h1 h5 t h4 h11
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h15 : ¬ p false 1 6 := fun t => c19023 h h1 _x12 h14 h11 t
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : ¬ p false 0 6 := fun t => c734 h t h3 h11 _x12 h4 h1
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c10884 h _x34 t _x29)
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h20 : ¬ p false 0 4 := fun t => c726 h h3 t h1 h19 _x12 h11
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c877 h h8 _x3 h20 h17 h12 _x9 t h15)
  have h22 : ¬ p false 3 4 := fun t => c19018 h h21 h1 h19 h11 t
  have h23 : ¬ p false 3 6 := fun t => c19014 h h21 h1 t h4 h11
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c16 h h22 t)
  have h25 : p true 3 6 := Classical.byContradiction (fun t => c18 h h23 t)
  exact c18695 h _x34 h24 h2 _x36 h13 _x42 h10 _x40 h16 h25 h7 h18
theorem c19329 (_x40 : ¬ p true 4 5) (_x3 : ¬ p false 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p true 3 5 := fun t => c5792 h _x12 _x29 t h4
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : ¬ p false 1 6 := fun t => c19023 h h1 _x12 h2 h6 t
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h12 : ¬ p false 0 6 := fun t => c734 h t h10 h6 _x12 h11 h1
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c10884 h _x34 t _x29)
  have h14 : ¬ p false 1 4 := fun t => c19326 h t _x40 _x12 _x29 _x24 h11 _x31
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c19327 h t h14 _x3 h12 _x12 h13 _x29 _x24 _x31
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p false 1 3 := fun t => c18980 h h1 h17 t h11 h6
  have h19 : ¬ p false 0 1 := fun t => c18906 h h1 h17 h10 h11 t
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h19)
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c19328 h t h16 h14 _x40 _x3 _x12 _x29 _x34 _x31)
  have h22 : ¬ p true 3 4 := fun t => c219 h h20 h4 h21 h8 _x29 t
  have h23 : ¬ p true 3 6 := fun t => c223 h h20 h4 h21 t _x29 h15
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h22)
  have h25 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h23)
  have h26 : ¬ p false 1 5 := fun t => c18890 h t h1 _x12 h17 h24
  have h27 : ¬ p false 0 4 := fun t => c708 h h10 t h11 _x12 h25 h17
  exact c877 h h3 _x3 h27 h12 h18 h14 h26 h7
theorem c19330 (_x3 : ¬ p false 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p true 3 5 := fun t => c5792 h _x12 _x29 t h4
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : ¬ p false 1 6 := fun t => c19023 h h1 _x12 h2 h6 t
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h12 : ¬ p false 0 6 := fun t => c734 h t h10 h6 _x12 h11 h1
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c10884 h _x34 t _x29)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19329 h t _x3 _x12 _x29 _x24 _x34 _x31)
  have h15 : ¬ p true 3 4 := fun t => c567 h h13 _x24 t h14 _x31 h8
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h17 : ¬ p false 0 1 := fun t => c18939 h _x12 h16 h10 h2 t
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h17)
  have h19 : ¬ p true 5 6 := fun t => c561 h h18 _x24 _x29 h8 t h14
  have h20 : ¬ p true 3 6 := fun t => c603 h h13 h18 h14 _x31 _x29 t
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h20)
  have h23 : ¬ p false 1 3 := fun t => c18980 h h1 h21 t h11 h6
  have h24 : ¬ p false 1 4 := fun t => c19021 h h1 h21 _x12 h6 t
  have h25 : ¬ p false 1 5 := fun t => c18890 h t h1 _x12 h21 h16
  have h26 : ¬ p false 0 4 := fun t => c708 h h10 t h11 _x12 h22 h21
  exact c877 h h3 _x3 h26 h12 h23 h24 h25 h7
theorem c19331 (_x12 : p false 2 3) (_x29 : p true 1 3) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c19330 h t _x12 _x29 _x24 _x34 _x31)
  have h9 : ¬ p false 5 6 := fun t => c672 h h1 h8 _x12 h2 h4 t
  have h10 : ¬ p false 2 6 := fun t => c678 h h1 h8 _x12 t h4 h7
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  exact c345 h _x24 h6 h12 h11 _x31 _x29
theorem c19332 (_x36 : p true 2 6) (_x3 : p false 0 3) (_x12 : ¬ p false 2 3) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x24 : p true 0 3) (_x13 : p false 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : ¬ p false 1 3 := fun t => c18921 h _x3 _x13 t h2 h1
  have h4 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : ¬ p true 5 6 := fun t => c323 h _x27 h7 h8 _x29 _x31 t
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p false 0 1 := fun t => c18906 h h5 h10 h1 _x13 t
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h11)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h14 : ¬ p true 2 5 := fun t => c351 h _x27 _x24 _x29 _x31 t _x36
  have h15 : ¬ p true 1 4 := fun t => c253 h _x27 h12 t _x29 h8 _x36
  have h16 : ¬ p true 3 5 := fun t => c291 h _x27 h13 _x31 t h8 _x36
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  have h20 : ¬ p false 0 6 := fun t => c690 h t _x3 h19 h17 _x13 h5
  have h21 : ¬ p false 3 6 := fun t => c702 h h1 _x3 t h5 _x13 h17
  have h22 : ¬ p false 3 4 := fun t => c19031 h t h18 h1 _x3 h17
  have h23 : ¬ p false 0 4 := fun t => c19006 h _x3 t h18 h17 h19
  exact c980 h h11 h6 h23 h20 h3 _x12 h22 h21
theorem c19333 (_x3 : p false 0 3) (_x12 : ¬ p false 2 3) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x24 : p true 0 3) (_x13 : p false 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : ¬ p true 5 6 := fun t => c323 h _x27 h5 h6 _x29 _x31 t
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p false 0 1 := fun t => c18906 h h1 h8 h3 _x13 t
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h9)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h13 : ¬ p false 1 3 := fun t => c18921 h _x3 _x13 t h12 h3
  have h14 : ¬ p true 2 6 := fun t => c19332 h t _x3 _x12 _x27 _x29 _x24 _x13 _x31
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h16 : ¬ p false 3 4 := fun t => c684 h h3 _x3 t _x13 h15 h8
  have h17 : ¬ p false 3 6 := fun t => c698 h h3 _x3 t h15 _x13 h12
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h20 : ¬ p true 2 5 := fun t => c59 h h10 h11 _x31 t h6 h18
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h22 : p false 3 5 := Classical.byContradiction (fun t => c18222 h h0 h19 t _x29 h21)
  have h23 : ¬ p false 0 4 := fun t => c696 h t _x3 h22 h8 h15 _x13
  have h24 : ¬ p false 0 6 := fun t => c694 h t _x3 h22 h12 _x13 h15
  exact c980 h h9 h4 h23 h24 h13 _x12 h16 h17
theorem c19334 (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x8 : ¬ p false 1 3) (_x17 : p false 3 5) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : ¬ p false 1 6 := fun t => c18955 h _x18 _x13 h3 t _x17
  have h5 : ¬ p false 1 4 := fun t => c19022 h t _x18 _x15 h3 _x17
  have h6 : ¬ p false 1 5 := fun t => c19014 h t h1 _x18 _x13 _x17
  exact c877 h h2 _x3 _x4 _x6 _x8 h5 h6 h4
theorem c19335 (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x17 : p false 3 5) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 1 3 := fun t => c18980 h h1 _x21 t _x13 _x17
  have h3 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h4 : ¬ p false 3 6 := fun t => c19334 h t _x4 _x6 h2 _x17 _x15 _x3 _x13 _x31
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c980 h _x1 h3 _x4 _x6 h2 _x12 t h4)
  have h6 : ¬ p false 1 6 := fun t => c18979 h _x21 h5 t _x13 _x17
  have h7 : ¬ p false 1 4 := fun t => c18981 h _x21 h5 _x17 _x15 t
  have h8 : ¬ p false 1 5 := fun t => c19018 h t h1 _x15 _x17 h5
  exact c877 h h3 _x3 _x4 _x6 h2 h7 h8 h6
theorem c19336 (_x4 : p false 0 4) (_x17 : p false 3 5) (_x15 : p false 2 6) (_x25 : p true 0 4) (_x21 : p false 5 6) (_x33 : p true 2 3) (_x5 : p false 0 5) (_x13 : p false 2 4) (_x23 : p true 0 2) : False := by
  have h0 : ¬ p false 1 4 := fun t => c18913 h _x21 _x15 _x5 _x4 t
  have h1 : ¬ p false 3 6 := fun t => c712 h _x5 _x4 _x13 _x15 t _x17
  have h2 : ¬ p false 1 6 := fun t => c18929 h _x21 _x13 _x5 t _x4
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  exact c209 h _x25 _x23 _x33 h4 h5 h3
theorem c19337 (_x17 : p false 3 5) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x5 : p false 0 5) (_x27 : p true 0 6) (_x13 : p false 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 0 1 := fun t => c18906 h h1 _x21 _x5 _x13 t
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h2)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : ¬ p false 0 4 := fun t => c19336 h t _x17 _x15 h3 _x21 h4 _x5 _x13 h6
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c19335 h h8 t _x17 _x15 _x3 h2 _x21 _x12 _x13 _x31)
  have h10 : ¬ p false 1 6 := fun t => c18930 h h9 _x13 t h7 _x5
  have h11 : ¬ p false 1 4 := fun t => c18912 h t h9 _x15 h7 _x5
  have h12 : ¬ p false 3 4 := fun t => c736 h h9 _x5 _x17 t _x13 _x15
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  exact c207 h _x27 h6 h4 h15 h14 h13
theorem c19338 (_x17 : ¬ p false 3 5) (_x33 : p true 2 3) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x13 : p false 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : ¬ p true 1 6 := fun t => c327 h _x27 h3 _x33 h5 _x31 t
  have h8 : ¬ p false 1 6 := fun t => c18930 h h6 _x13 t h4 h1
  exact c11 h h8 h7
theorem c19339 (_x29 : p true 1 3) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c10884 h _x34 t _x29)
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h8 : ¬ p false 2 3 := fun t => c19331 h t _x29 _x24 _x34 _x31
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : ¬ p true 5 6 := fun t => c323 h h6 h4 h9 _x29 _x31 t
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p false 0 1 := fun t => c18906 h h2 h11 h7 h0 t
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h12 t)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h12)
  have h15 : ¬ p false 0 3 := fun t => c19333 h t h8 h6 _x29 _x24 h0 _x31
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c19338 h t h9 h6 _x29 h0 _x31)
  have h17 : ¬ p false 1 3 := fun t => c18980 h h2 h11 t h0 h16
  have h18 : ¬ p false 2 6 := fun t => c19337 h h16 t h15 h11 h8 h7 h6 h0 _x31
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h20 : ¬ p true 2 5 := fun t => c18112 h _x29 h15 t h19 _x31
  have h21 : ¬ p true 1 4 := fun t => c253 h h6 h14 t _x29 h9 h19
  have h22 : ¬ p true 3 5 := fun t => c291 h h6 h13 _x31 t h9 h19
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h25 : p true 3 4 := Classical.byContradiction (fun t => c1788 h h21 _x34 t h1 h5 h20 h22 h10)
  have h26 : ¬ p false 3 6 := fun t => c19020 h h2 t h24 h16 h23
  have h27 : ¬ p false 0 6 := fun t => c18902 h h2 t h23 h24 h7
  have h28 : ¬ p true 1 6 := fun t => c219 h h14 h4 h19 t _x29 h25
  have h29 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h28)
  have h30 : ¬ p false 0 4 := fun t => c18929 h h11 h0 h7 h29 t
  have h31 : ¬ p false 3 4 := fun t => c19019 h h2 t h29 h16 h23
  exact c980 h h12 h3 h30 h27 h17 h8 h31 h26
theorem c19341 (_x25 : p true 0 4) (_x32 : ¬ p true 1 6) (_x39 : p true 3 6) (_x35 : p true 2 5) (_x28 : ¬ p true 1 2) (_x27 : p true 0 6) (_x22 : ¬ p true 0 1) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : ¬ p true 4 5 := fun t => c633 h _x25 h2 _x33 _x39 _x42 t
  have h4 : ¬ p true 3 4 := fun t => c715 h _x27 _x25 t _x33 _x35 _x42
  exact c1302 h _x22 _x28 _x29 _x32 _x34 h4 h3 h0
theorem c19342 (_x11 : p false 1 6) (_x17 : p false 3 5) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 3 := fun t => c19339 h t _x24 _x34 _x31
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 5 6 := fun t => c18980 h h4 t h1 h2 _x17
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : ¬ p false 2 6 := fun t => c19024 h h4 t _x17 h7 h1
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p true 0 1 := fun t => c295 h _x24 t _x31 h6 h9 _x33
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h12 : ¬ p false 0 6 := fun t => c506 h t h11 h1 _x17 h7 h4
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h14 : ¬ p true 1 2 := fun t => c355 h h13 _x24 _x33 t _x31 h6
  have h15 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : ¬ p false 2 5 := fun t => c810 h _x11 h1 _x17 t h2 h4
  have h18 : ¬ p false 3 6 := fun t => c18955 h t h2 h7 _x11 _x17
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h21 : ¬ p true 1 6 := fun t => c359 h h13 _x24 _x33 h19 _x31 t
  have h22 : ¬ p true 0 4 := fun t => c19341 h t h21 h20 h19 h14 h13 h10 h6 _x33 h0 _x34 _x31
  have h23 : p true 4 5 := Classical.byContradiction (fun t => c1304 h h10 h14 h0 h21 h22 _x34 t h3)
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c1305 h h10 h14 h0 h21 h22 _x34 t h3)
  exact c651 h h13 h16 h19 h23 h24 h20
theorem c19343 (_x17 : p false 3 5) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 3 := fun t => c19339 h t _x24 _x34 _x31
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : ¬ p false 5 6 := fun t => c18980 h h4 t h1 h2 _x17
  have h9 : ¬ p false 2 6 := fun t => c19024 h h4 t _x17 h7 h1
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h12 : ¬ p true 0 1 := fun t => c295 h _x24 t _x31 h10 h11 _x33
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h14 : ¬ p false 0 6 := fun t => c506 h t h13 h1 _x17 h7 h4
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h16 : ¬ p false 1 6 := fun t => c19342 h t _x17 _x33 _x24 _x34 _x31
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h18 : ¬ p true 0 5 := fun t => c361 h t _x24 _x33 h11 h17 _x31
  have h19 : ¬ p true 2 5 := fun t => c359 h h15 _x24 _x33 t _x31 h17
  have h20 : ¬ p true 3 5 := fun t => c327 h h15 h6 _x33 t _x31 h17
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h22 : ¬ p false 0 4 := fun t => c18938 h h2 h21 h1 t _x17
  have h23 : ¬ p false 3 4 := fun t => c18931 h t h13 _x17 h2 h21
  have h24 : p true 0 4 := Classical.byContradiction (fun t => c4 h h22 t)
  have h25 : p true 3 4 := Classical.byContradiction (fun t => c16 h h23 t)
  have h26 : p true 4 5 := Classical.byContradiction (fun t => c18875 h h15 h25 h12 t h18 h0 _x33 h24 h17 h19 h20 h6)
  exact c461 h h24 h6 h11 h17 _x31 h26
theorem c19344 (_x37 : p true 3 4) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x8 : p false 1 3) (_x31 : p true 1 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p true 1 4 := fun t => c89 h _x25 h2 h3 h0 _x31 t
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : ¬ p true 1 6 := fun t => c327 h _x27 h2 h3 h0 _x31 t
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h11 : ¬ p true 2 6 := fun t => c667 h _x25 h2 t _x42 h0 _x37
  have h12 : ¬ p true 2 5 := fun t => c715 h _x27 _x25 _x37 h3 t _x42
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h15 : ¬ p false 3 4 := fun t => c806 h h7 _x8 t h10 h14 h13
  have h16 : ¬ p false 3 6 := fun t => c18956 h h9 t _x8 h10 h14
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h18 : ¬ p true 0 1 := fun t => c297 h h2 t _x31 _x42 h17 h3
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h18)
  have h20 : ¬ p false 0 5 := fun t => c18907 h h9 h13 t h10 h19
  have h21 : ¬ p false 0 6 := fun t => c398 h t h19 h5 h10 h14 h13
  have h22 : ¬ p false 0 4 := fun t => c420 h t h19 h7 h13 h14 h10
  exact c962 h h1 h22 h20 h21 _x12 h15 _x17 h16
theorem c19345 (_x14 : p false 2 5) (_x37 : ¬ p true 3 4) (_x25 : p true 0 4) (_x28 : ¬ p true 1 2) (_x42 : p true 5 6) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : ¬ p false 3 6 := fun t => c18956 h h4 t h2 h7 _x14
  have h9 : ¬ p false 2 6 := fun t => c806 h h1 h2 h0 h7 _x14 t
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h12 : ¬ p true 0 1 := fun t => c297 h h6 t _x31 _x42 h10 _x33
  have h13 : ¬ p true 4 5 := fun t => c661 h _x25 h6 h11 h10 _x38 t
  exact c1302 h h12 _x28 _x29 _x32 _x34 _x37 h13 h3
theorem c19346 (_x22 : ¬ p true 0 1) (_x37 : ¬ p true 3 4) (_x25 : p true 0 4) (_x28 : ¬ p true 1 2) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x17 : ¬ p false 3 5) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : ¬ p true 1 6 := fun t => c327 h _x27 h2 _x33 h0 _x31 t
  have h4 : ¬ p false 2 5 := fun t => c19345 h t _x37 _x25 _x28 _x42 h3 h0 _x33 _x29 _x34 _x31
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h10 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c1302 h _x22 _x28 _x29 h3 _x34 _x37 t h10)
  have h14 : ¬ p true 3 6 := fun t => c19341 h _x25 h3 t h5 _x28 _x27 _x22 _x42 _x33 _x29 _x34 _x31
  have h15 : ¬ p true 2 6 := fun t => c725 h _x27 _x25 h13 h0 _x33 t
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h18 : ¬ p false 5 6 := fun t => c18988 h h16 t h11 h9 h8
  have h19 : ¬ p false 0 4 := fun t => c162 h t h12 h8 h16 h17 h9
  have h20 : ¬ p false 1 5 := fun t => c818 h t h8 h16 h17 h9 h11
  exact c18772 h _x17 h9 h1 h20 h19 h18 h17 h4 h6 h7 h8
theorem c19347 (_x25 : p true 0 4) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x12 : ¬ p false 2 3) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p true 1 2 := fun t => c355 h _x27 _x24 h0 t _x31 _x42
  have h2 : ¬ p false 3 5 := fun t => c19343 h t h0 _x24 _x34 _x31
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p true 1 6 := fun t => c327 h _x27 h5 h0 h3 _x31 t
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p true 1 3 := fun t => c19339 h t _x24 _x34 _x31
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h12 : ¬ p true 3 4 := fun t => c19344 h t _x25 _x42 _x27 h2 _x12 h9 _x31
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h14 : ¬ p false 2 5 := fun t => c19345 h t h12 _x25 h1 _x42 h6 h3 h0 h8 _x34 _x31
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c19346 h t h12 _x25 h1 _x42 _x27 h2 h0 h8 _x34 _x31)
  have h16 : ¬ p true 2 6 := fun t => c295 h _x24 h15 _x31 _x42 t h0
  have h17 : ¬ p true 3 6 := fun t => c297 h h5 h15 _x31 _x42 t h0
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h20 : ¬ p false 5 6 := fun t => c18989 h t h13 h11 h18 h9
  have h21 : ¬ p false 1 5 := fun t => c818 h t h9 h19 h18 h10 h11
  have h22 : ¬ p false 0 4 := fun t => c17706 h t h19 h13 h9 h18
  exact c18772 h h2 h10 h4 h21 h22 h20 h18 h14 h13 h7 h9
theorem c19348 (_x22 : p true 0 1) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x8 : p false 1 3) (_x24 : p true 0 3) (_x13 : p false 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : ¬ p true 2 6 := fun t => c295 h _x24 _x22 _x31 _x42 t _x33
  have h3 : ¬ p true 3 6 := fun t => c297 h h1 _x22 _x31 _x42 t _x33
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  exact c162 h _x4 _x1 _x8 h5 h4 _x13
theorem c19349 (_x42 : p true 5 6) (_x27 : p true 0 6) (_x12 : ¬ p false 2 3) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p false 3 5 := fun t => c19343 h t h0 _x24 _x34 _x31
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p true 1 6 := fun t => c327 h _x27 h4 h0 h2 _x31 t
  have h6 : ¬ p true 1 3 := fun t => c19339 h t _x24 _x34 _x31
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h9 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h10 : ¬ p true 1 2 := fun t => c355 h _x27 _x24 h0 t _x31 _x42
  have h11 : ¬ p true 0 4 := fun t => c19347 h t _x42 _x27 _x12 _x24 _x34 _x31
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h11 t)
  have h14 : ¬ p true 0 1 := fun t => c19348 h t h13 h12 _x42 h0 h7 _x24 h8 _x31
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c1304 h h14 h10 h6 h5 h11 _x34 t h9)
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c1305 h h14 h10 h6 h5 h11 _x34 t h9)
  exact c623 h _x27 h4 h0 h16 h15 _x42
theorem c19350 (_x25 : ¬ p true 0 4) (_x21 : p false 5 6) (_x27 : p true 0 6) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : ¬ p false 3 5 := fun t => c19343 h t _x33 _x24 _x34 _x31
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p true 1 3 := fun t => c19339 h t _x24 _x34 _x31
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : ¬ p false 3 6 := fun t => c18988 h t _x21 h7 h4 h6
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p true 1 2 := fun t => c315 h _x27 h1 t _x31 h3 h9
  have h11 : ¬ p true 1 6 := fun t => c327 h _x27 h1 _x33 h3 _x31 t
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h16 : ¬ p false 2 5 := fun t => c426 h h14 h15 h12 _x21 t h4
  have h17 : ¬ p false 2 6 := fun t => c18973 h _x21 t h7 h14 h15
  have h18 : ¬ p false 0 5 := fun t => c18929 h _x21 h4 t h12 h14
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h22 : ¬ p true 0 1 := fun t => c289 h _x24 t _x31 h19 h20 h9
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c18732 h t h13 _x27 _x33 h9 h5 h21 h19 h11 _x25 _x31)
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c1304 h h22 h10 h5 h11 _x25 _x34 t h13)
  exact c651 h _x27 h1 h19 h24 h23 h9
theorem c19351 (_x4 : p false 0 4) (_x1 : p false 0 1) (_x37 : p true 3 4) (_x25 : p true 0 4) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x27 : p true 0 6) (_x38 : p true 3 5) (_x13 : p false 2 4) (_x19 : p false 4 5) : False := by
  have h0 : ¬ p false 2 5 := fun t => c426 h _x4 _x1 _x11 _x21 t _x13
  have h1 : ¬ p false 2 6 := fun t => c18973 h _x21 t _x19 _x4 _x1
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h h0 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  exact c719 h _x27 _x25 _x37 _x38 h2 h3
theorem c19352 (_x16 : p false 3 4) (_x37 : p true 3 4) (_x25 : p true 0 4) (_x21 : p false 5 6) (_x27 : p true 0 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : ¬ p false 2 5 := fun t => c18978 h h1 _x21 _x8 _x16 t
  have h4 : ¬ p false 2 6 := fun t => c18989 h _x21 _x16 h2 t _x8
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  exact c719 h _x27 _x25 _x37 _x38 h5 h6
theorem c19353 (_x1 : p false 0 1) (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : ¬ p false 0 5 := fun t => c18906 h h1 _x21 t _x13 _x1
  have h5 : ¬ p false 0 6 := fun t => c18949 h t _x21 _x1 h3 _x13
  exact c962 h h2 _x4 h4 h5 _x12 _x16 _x17 _x18
theorem c19354 (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : ¬ p false 0 1 := fun t => c19353 h t _x4 _x16 _x18 _x21 _x17 _x12 _x13 _x31
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c982 h h2 h0 _x4 t _x12 _x16 _x17 _x18)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c977 h h2 h0 _x4 t _x12 _x16 _x17 _x18)
  exact c18930 h h4 _x13 _x11 h1 h3
theorem c19355 (_x37 : p true 3 4) (_x25 : p true 0 4) (_x21 : p false 5 6) (_x27 : p true 0 6) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x31 : p true 1 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h1 : ¬ p false 3 6 := fun t => c18988 h t _x21 h0 _x13 _x8
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p true 1 6 := fun t => c327 h _x27 h5 h2 h3 _x31 t
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p false 3 4 := fun t => c19352 h t _x37 _x25 _x21 _x27 h3 _x8 _x31
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c19354 h t h8 h1 _x21 h7 _x17 _x12 _x13 _x31)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c17144 h h9 _x8 t)
  exact c19351 h h9 h10 _x37 _x25 _x21 h7 _x27 h3 _x13 h0
theorem c19356 (_x27 : p true 0 6) (_x12 : ¬ p false 2 3) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p false 3 5 := fun t => c19343 h t h0 _x24 _x34 _x31
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : ¬ p true 1 3 := fun t => c19339 h t _x24 _x34 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h11 : ¬ p true 1 6 := fun t => c327 h _x27 h9 h0 h2 _x31 t
  have h12 : ¬ p true 5 6 := fun t => c19349 h t _x27 _x12 _x24 _x34 _x31
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 3 6 := fun t => c18988 h t h13 h10 h5 h4
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 1 2 := fun t => c315 h _x27 h9 t _x31 h2 h15
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c19350 h t h13 _x27 h0 _x24 _x34 _x31)
  have h18 : ¬ p true 3 4 := fun t => c19355 h t h17 h13 _x27 h1 _x12 h4 h5 _x31
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  have h20 : ¬ p false 2 5 := fun t => c18978 h h7 h13 h4 h19 t
  have h21 : ¬ p false 2 6 := fun t => c18989 h h13 h19 h10 t h4
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c14 h h20 t)
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c15 h h21 t)
  have h24 : ¬ p true 0 1 := fun t => c289 h _x24 t _x31 h22 h23 h15
  have h25 : ¬ p true 4 5 := fun t => c723 h _x27 h17 t h22 h0 h15
  exact c1302 h h24 h16 h3 h11 _x34 h18 h25 h6
theorem c19357 (_x21 : p false 5 6) (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x31 : p true 1 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h5 : ¬ p false 3 6 := fun t => c18988 h t _x21 h4 _x13 _x8
  have h6 : ¬ p false 0 1 := fun t => c18949 h _x6 _x21 t h4 _x13
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h6)
  have h10 : ¬ p false 0 4 := fun t => c17144 h t _x8 h6
  have h11 : ¬ p true 2 6 := fun t => c293 h h3 h8 _x31 h0 h7 t
  have h12 : ¬ p true 1 4 := fun t => c89 h h9 h3 h1 h0 _x31 t
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h15 : ¬ p false 3 4 := fun t => c18989 h _x21 t h4 h13 _x8
  have h16 : ¬ p false 0 5 := fun t => c18912 h h14 _x6 h13 h4 t
  exact c982 h h6 h2 h10 h16 _x12 h15 _x17 h5
theorem c19358 (_x39 : p true 3 6) (_x25 : p true 0 4) (_x12 : ¬ p false 2 3) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 1 3 := fun t => c19339 h t _x24 _x34 _x31
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p false 3 5 := fun t => c19343 h t h3 _x24 _x34 _x31
  have h5 : ¬ p true 0 6 := fun t => c19356 h t _x12 _x24 _x34 _x31
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : ¬ p false 5 6 := fun t => c19357 h t h6 h4 _x12 h2 h0 _x31
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h14 : ¬ p true 0 1 := fun t => c297 h h12 t _x31 h8 _x39 h3
  have h15 : ¬ p true 1 2 := fun t => c317 h _x24 h12 t _x31 h8 _x39
  have h16 : ¬ p true 4 5 := fun t => c633 h _x25 h12 h3 _x39 h8 t
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h18 : ¬ p false 2 5 := fun t => c18892 h h10 h6 t h17 h13
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  have h20 : ¬ p true 1 6 := fun t => c333 h _x24 h12 h19 _x31 t _x39
  have h21 : ¬ p true 3 4 := fun t => c655 h _x25 h12 h19 h8 _x39 t
  exact c1302 h h14 h15 h1 h20 _x34 h21 h16 h9
theorem c19359 (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x27 : ¬ p true 0 6) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x13 : p false 2 4) (_x31 : p true 1 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : ¬ p true 1 4 := fun t => c89 h _x25 h3 _x33 _x38 _x31 t
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h8 : ¬ p false 0 5 := fun t => c618 h h0 t h6 h5 h1 h7
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h12 : ¬ p false 3 4 := fun t => c18958 h t h0 h11 _x13 h7
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 1 2 := fun t => c141 h h9 _x25 h13 _x33 t _x31
  have h15 : ¬ p true 2 6 := fun t => c667 h _x25 h3 t _x42 _x38 h13
  exact c1411 h _x22 h14 _x29 h4 _x27 h15 _x39 h10
theorem c19360 (_x25 : p true 0 4) (_x12 : ¬ p false 2 3) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 1 3 := fun t => c19339 h t _x24 _x34 _x31
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p false 3 5 := fun t => c19343 h t h3 _x24 _x34 _x31
  have h5 : ¬ p true 0 6 := fun t => c19356 h t _x12 _x24 _x34 _x31
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : ¬ p false 5 6 := fun t => c19357 h t h6 h4 _x12 h2 h0 _x31
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h10 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h15 : ¬ p true 3 6 := fun t => c19358 h t _x25 _x12 _x24 _x34 _x31
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : ¬ p false 2 5 := fun t => c18956 h h11 h16 h2 h14 t
  have h18 : ¬ p false 0 4 := fun t => c18965 h h16 h6 t h2 h0
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c19359 h t h15 _x25 h8 h5 h9 h3 h1 h0 _x31)
  have h21 : ¬ p true 1 6 := fun t => c309 h h13 h20 t h8 h9 h3
  have h22 : ¬ p true 2 6 := fun t => c295 h _x24 h20 _x31 h8 t h3
  have h23 : ¬ p true 3 4 := fun t => c59 h _x25 h20 _x31 h19 h3 t
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h25 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h22)
  have h26 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h23)
  have h27 : ¬ p false 1 5 := fun t => c818 h t h2 h16 h25 h0 h14
  exact c18772 h h4 h0 h12 h27 h18 h7 h25 h17 h26 h24 h2
theorem c19361 (_x12 : ¬ p false 2 3) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 3 := fun t => c19339 h t _x24 _x34 _x31
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : ¬ p false 3 5 := fun t => c19343 h t h8 _x24 _x34 _x31
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p true 0 6 := fun t => c19356 h t _x12 _x24 _x34 _x31
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c19357 h t h12 h9 _x12 h1 h2 _x31
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : ¬ p true 0 4 := fun t => c19360 h t _x12 _x24 _x34 _x31
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h15 t)
  have h18 : ¬ p false 3 6 := fun t => c18965 h t h12 h16 h1 h2
  have h19 : ¬ p true 0 1 := fun t => c19348 h t h17 h16 h14 h8 h1 _x24 h2 _x31
  have h20 : ¬ p false 2 5 := fun t => c18892 h h4 h12 t h17 h7
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c14 h h20 t)
  have h23 : ¬ p true 1 2 := fun t => c317 h _x24 h6 t _x31 h14 h21
  have h24 : ¬ p true 1 6 := fun t => c333 h _x24 h6 h22 _x31 t h21
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h24)
  have h26 : p true 4 5 := Classical.byContradiction (fun t => c1304 h h19 h23 h0 h24 h15 _x34 t h3)
  have h27 : p true 3 4 := Classical.byContradiction (fun t => c1305 h h19 h23 h0 h24 h15 _x34 t h3)
  have h28 : ¬ p false 0 5 := fun t => c18930 h h12 h2 h25 h7 t
  have h29 : ¬ p true 2 6 := fun t => c669 h _x24 h6 t h14 h26 h27
  have h30 : ¬ p true 1 4 := fun t => c17456 h t h14 h22 _x34 h10 h21 h16 h6 h0 h29 h26 _x31
  have h31 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h29)
  have h32 : ¬ p false 3 4 := fun t => c17708 h h17 h12 t _x24 h14 h30 h22 h10 h6 h0 h29 h26 _x31
  have h33 : ¬ p false 1 5 := fun t => c18951 h t h31 h7 h12 h16
  have h34 : p false 0 3 := Classical.byContradiction (fun t => c1670 h t _x12 h32 h18 h28 h33 h20 h13)
  exact c18961 h h4 h12 h2 h34 h1
theorem c19362 (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 3 5 := fun t => c19343 h t _x33 _x24 _x34 _x31
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c19361 h t _x24 _x34 _x31)
  have h3 : ¬ p true 1 3 := fun t => c19339 h t _x24 _x34 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h11 : ¬ p false 2 5 := fun t => c18831 h _x25 t h2 h4 h8
  have h12 : ¬ p false 2 6 := fun t => c17592 h h9 h2 h7 h4 t
  have h13 : ¬ p false 0 6 := fun t => c154 h t h10 h4 h2 h5 h7
  have h14 : ¬ p false 0 5 := fun t => c34 h t h10 h4 h2 h5 h8
  have h15 : ¬ p false 3 6 := fun t => c19002 h h7 t h2 h10 h9
  have h16 : ¬ p true 0 1 := fun t => c19348 h t h10 h9 _x42 _x33 h4 _x24 h5 _x31
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h19 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h22 : ¬ p true 1 6 := fun t => c359 h h19 _x24 _x33 h17 _x31 t
  have h23 : ¬ p true 1 2 := fun t => c363 h h19 _x24 h1 _x31 t h18
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c18732 h t h6 h19 _x33 h21 h3 h20 h17 h22 _x25 _x31)
  have h25 : ¬ p true 4 5 := fun t => c741 h h19 h20 t h24 _x33 h18
  exact c1304 h h16 h23 h3 h22 _x25 _x34 h25 h6
theorem c19363 (_x39 : p true 3 6) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c19362 h t _x42 _x33 _x24 _x34 _x31)
  have h1 : ¬ p false 3 5 := fun t => c19343 h t _x33 _x24 _x34 _x31
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c19361 h t _x24 _x34 _x31)
  have h4 : ¬ p true 1 3 := fun t => c19339 h t _x24 _x34 _x31
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h12 : ¬ p true 0 1 := fun t => c297 h h10 t _x31 _x42 _x39 _x33
  have h13 : ¬ p true 1 2 := fun t => c317 h _x24 h10 t _x31 _x42 _x39
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h15 : ¬ p false 0 6 := fun t => c154 h t h14 h5 h3 h6 h8
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h17 : ¬ p true 1 6 := fun t => c327 h h16 h10 _x33 h2 _x31 t
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h19 : ¬ p true 2 5 := fun t => c19341 h h0 h17 _x39 t h13 h16 h12 _x42 _x33 h4 _x34 _x31
  have h20 : ¬ p false 2 5 := fun t => c794 h h18 h5 h3 t h11 h8
  exact c14 h h20 h19
theorem c19364 (_x22 : ¬ p true 0 1) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 3 := fun t => c19339 h t _x24 _x34 _x31
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p true 3 6 := fun t => c19363 h t _x42 _x33 _x24 _x34 _x31
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 2 5 := fun t => c18956 h h4 h6 h1 h2 t
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c19362 h t _x42 _x33 _x24 _x34 _x31)
  have h10 : ¬ p false 3 5 := fun t => c19343 h t _x33 _x24 _x34 _x31
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c19359 h _x22 h5 h9 _x42 t h11 _x33 h0 h12 _x31)
  have h14 : ¬ p true 1 2 := fun t => c355 h h13 _x24 _x33 t _x31 _x42
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c19346 h _x22 t h9 h14 _x42 h13 h10 _x33 h0 _x34 _x31)
  exact c715 h h13 h9 h15 _x33 h8 _x42
theorem c19365 (_x42 : p true 5 6) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 3 5 := fun t => c19343 h t _x33 _x24 _x34 _x31
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c19361 h t _x24 _x34 _x31)
  have h3 : ¬ p true 1 3 := fun t => c19339 h t _x24 _x34 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c19362 h t _x42 _x33 _x24 _x34 _x31)
  have h12 : ¬ p true 3 6 := fun t => c19363 h t _x42 _x33 _x24 _x34 _x31
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p false 5 6 := fun t => c18988 h h13 t h10 h5 h4
  have h15 : ¬ p false 2 5 := fun t => c18956 h h7 h13 h4 h10 t
  have h16 : ¬ p false 1 5 := fun t => c18954 h t h7 h10 h13 h2
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c19364 h t _x42 _x33 _x24 _x34 _x31)
  have h19 : ¬ p true 1 6 := fun t => c309 h h9 h18 t _x42 h1 _x33
  have h20 : ¬ p true 2 6 := fun t => c295 h _x24 h18 _x31 _x42 t _x33
  have h21 : ¬ p true 3 4 := fun t => c59 h h11 h18 _x31 h17 _x33 t
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h20)
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h21)
  have h25 : ¬ p false 0 4 := fun t => c17592 h t h2 h7 h4 h23
  exact c18772 h h0 h5 h8 h16 h25 h14 h23 h15 h24 h22 h4
theorem c19366 (_x33 : p true 2 3) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c19361 h t _x24 _x34 _x31)
  have h1 : ¬ p true 1 3 := fun t => c19339 h t _x24 _x34 _x31
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h9 : ¬ p false 3 5 := fun t => c19343 h t _x33 _x24 _x34 _x31
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p true 5 6 := fun t => c19365 h t _x33 _x24 _x34 _x31
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 3 6 := fun t => c18988 h t h12 h8 h3 h2
  have h14 : ¬ p false 1 5 := fun t => c792 h t h2 h0 h3 h5 h12
  have h15 : ¬ p false 1 6 := fun t => c790 h t h2 h0 h3 h8 h12
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h18 : ¬ p true 0 5 := fun t => c329 h t h7 _x33 h16 h17 _x31
  have h19 : ¬ p true 0 6 := fun t => c327 h t h7 _x33 h10 _x31 h17
  have h20 : ¬ p true 2 6 := fun t => c341 h _x24 h7 t h17 _x31 h10
  have h21 : ¬ p true 2 5 := fun t => c333 h _x24 h7 t _x31 h17 h16
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h23 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h19)
  have h24 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h20)
  have h25 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h21)
  have h26 : ¬ p false 0 3 := fun t => c18921 h t h3 h2 h8 h22
  have h27 : ¬ p false 0 1 := fun t => c18907 h h5 h24 h22 h8 t
  have h28 : ¬ p false 3 4 := fun t => c740 h h23 h22 h8 t h0 h24
  exact c16619 h h0 h12 h28 h26 h8 h13 h5 h9 h2 h14 h25 h27
theorem c19367 (_x21 : p false 5 6) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x24 : p true 0 3) (_x13 : p false 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h5 : ¬ p false 3 5 := fun t => c18980 h h1 _x21 _x8 _x13 t
  have h6 : ¬ p false 3 6 := fun t => c18988 h t _x21 h4 _x13 _x8
  have h7 : ¬ p false 1 5 := fun t => c792 h t _x8 _x12 _x13 h1 _x21
  have h8 : ¬ p false 1 6 := fun t => c790 h t _x8 _x12 _x13 h4 _x21
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h12 : ¬ p true 2 6 := fun t => c341 h _x24 h3 t h11 _x31 h9
  have h13 : ¬ p true 2 5 := fun t => c333 h _x24 h3 t _x31 h11 h10
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h16 : ¬ p false 1 4 := fun t => c800 h t _x8 _x12 h14 _x21 h4
  have h17 : ¬ p false 3 4 := fun t => c18989 h _x21 t h4 h14 _x8
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c18831 h t h15 _x12 _x8 h4)
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h20 : ¬ p true 0 6 := fun t => c591 h t h18 h19 _x31 h9 h10
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h20)
  have h22 : ¬ p false 0 3 := fun t => c670 h h21 t _x12 _x13 h4 _x21
  have h23 : ¬ p false 0 1 := fun t => c154 h h21 t _x8 _x12 _x13 h1
  exact c16619 h _x12 _x21 h17 h22 h4 h6 h1 h5 _x8 h7 h15 h23
theorem c19368 (_x35 : ¬ p true 2 5) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x33 : ¬ p true 2 3) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x24 : p true 0 3) (_x13 : p false 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 5 6 := fun t => c19367 h t _x12 _x8 _x24 _x13 _x31
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : ¬ p true 1 2 := fun t => c317 h _x24 h3 t _x31 h1 _x39
  have h5 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c18831 h t h8 _x12 _x8 h7)
  have h10 : ¬ p false 1 6 := fun t => c794 h t _x8 _x12 h8 h7 h6
  have h11 : ¬ p true 1 4 := fun t => c585 h h9 _x24 _x39 h1 _x31 t
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h13 : ¬ p true 2 6 := fun t => c341 h _x24 h3 t h12 _x31 _x38
  have h14 : ¬ p true 4 5 := fun t => c581 h h9 _x24 _x39 h12 _x31 t
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c1487 h h4 _x33 _x35 h13 h11 t h14 h5)
  have h16 : ¬ p true 0 1 := fun t => c13180 h _x35 _x39 _x31 t h13 h3 h5 _x24 h9 h1 h14
  have h17 : ¬ p true 0 6 := fun t => c599 h t h9 h15 _x38 _x31 h12
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h17)
  exact c154 h h19 h18 _x8 _x12 _x13 h6
theorem c19369 (_x15 : p false 2 6) (_x11 : p false 1 6) (_x35 : p true 2 5) (_x39 : p true 3 6) (_x21 : ¬ p false 5 6) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x31 : p true 1 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : ¬ p false 0 4 := fun t => c17592 h t _x12 h2 _x8 _x15
  have h7 : ¬ p false 1 5 := fun t => c798 h t _x8 _x12 _x15 h2 h5
  have h8 : ¬ p false 3 4 := fun t => c18777 h _x13 h7 h6 _x15 t _x21 _x11 _x8 _x31
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  exact c655 h h9 h4 _x35 h0 _x39 h10
theorem c19370 (_x25 : p true 0 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p true 1 3 := fun t => c19339 h t _x24 _x34 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c19361 h t _x24 _x34 _x31)
  have h6 : ¬ p false 5 6 := fun t => c19367 h t h5 h4 _x24 h2 _x31
  have h7 : ¬ p true 2 3 := fun t => c19366 h t _x24 _x34 _x31
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c19368 h t _x38 _x39 h7 h5 h4 _x24 h2 _x31)
  have h9 : ¬ p true 1 6 := fun t => c333 h _x24 h1 h8 _x31 t _x39
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 2 6 := fun t => c19369 h t h10 h8 _x39 h6 h5 h4 h2 _x31
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p true 0 1 := fun t => c293 h h1 t _x31 _x38 _x39 h12
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h15 : ¬ p true 1 2 := fun t => c317 h _x24 h1 t _x31 h14 _x39
  have h16 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h17 : ¬ p true 3 4 := fun t => c655 h _x25 h1 h8 h14 _x39 t
  have h18 : ¬ p true 4 5 := fun t => c661 h _x25 h1 h12 _x39 _x38 t
  exact c1302 h h13 h15 h3 h9 _x34 h17 h18 h16
theorem c19371 (_x38 : p true 3 5) (_x39 : p true 3 6) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 1 3 := fun t => c19339 h t _x24 _x34 _x31
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c19361 h t _x24 _x34 _x31)
  have h4 : ¬ p false 5 6 := fun t => c19367 h t h3 h2 _x24 h0 _x31
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p true 1 2 := fun t => c317 h _x24 h7 t _x31 h5 _x39
  have h9 : ¬ p true 2 3 := fun t => c19366 h t _x24 _x34 _x31
  have h10 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c19368 h t _x38 _x39 h9 h3 h2 _x24 h0 _x31)
  have h12 : ¬ p true 1 6 := fun t => c333 h _x24 h7 h11 _x31 t _x39
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p false 2 6 := fun t => c19369 h t h13 h11 _x39 h4 h3 h2 h0 _x31
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h16 : ¬ p true 0 1 := fun t => c293 h h7 t _x31 _x38 _x39 h15
  have h17 : ¬ p true 0 4 := fun t => c19370 h t _x38 _x39 _x24 _x34 _x31
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c1304 h h16 h8 h1 h12 h17 _x34 t h10)
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c1305 h h16 h8 h1 h12 h17 _x34 t h10)
  exact c669 h _x24 h7 h15 h5 h18 h19
theorem c19372 (_x39 : p true 3 6) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 1 3 := fun t => c19339 h t _x24 _x34 _x31
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c19361 h t _x24 _x34 _x31)
  have h4 : ¬ p false 5 6 := fun t => c19367 h t h3 h2 _x24 h0 _x31
  have h5 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h10 : ¬ p true 3 5 := fun t => c19371 h t _x39 _x24 _x34 _x31
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h12 : ¬ p false 1 6 := fun t => c19023 h h6 h3 h9 h11 t
  have h13 : ¬ p false 2 6 := fun t => c19024 h h6 t h11 h9 h2
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h15 : ¬ p true 2 5 := fun t => c333 h _x24 h8 t _x31 h14 _x39
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 3 6 := fun t => c18956 h h6 t h2 h9 h16
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c17230 h h0 h4 h11 h16 h9 h7 h6 h13 h2 t)
  have h19 : ¬ p false 0 5 := fun t => c34 h t h18 h2 h3 h0 h9
  have h20 : ¬ p false 0 3 := fun t => c19026 h h18 t h9 h0 h11
  have h21 : ¬ p false 0 4 := fun t => c18899 h h3 t h18 h11 h9
  exact c18859 h h4 h17 h13 h20 h19 h3 h21 h11 _x31
theorem c19373 (_x25 : p true 0 4) (_x38 : ¬ p true 3 5) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : ¬ p true 1 3 := fun t => c19339 h t _x24 _x34 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h6 : ¬ p false 2 6 := fun t => c19024 h h1 t h5 h2 h4
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c19361 h t _x24 _x34 _x31)
  have h9 : ¬ p false 1 6 := fun t => c19023 h h1 h8 h2 h5 t
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p true 3 6 := fun t => c19372 h t _x24 _x34 _x31
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h13 : ¬ p false 5 6 := fun t => c19367 h t h8 h4 _x24 h12 _x31
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : ¬ p true 2 3 := fun t => c19366 h t _x24 _x34 _x31
  have h16 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h18 : ¬ p true 1 4 := fun t => c465 h _x25 h17 h7 h14 _x31 t
  have h19 : ¬ p true 4 5 := fun t => c461 h _x25 h17 h7 h10 _x31 t
  exact c1637 h h3 h15 _x38 h11 h18 _x34 h19 h0
theorem c19374 (_x38 : ¬ p true 3 5) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c19361 h t _x24 _x34 _x31)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h3 : ¬ p true 0 4 := fun t => c19373 h t _x38 _x24 _x34 _x31
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h3 t)
  exact c18899 h h0 h4 h5 h2 h1
theorem c19375 (_x4 : p false 0 4) (_x18 : p false 3 6) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x20 : p false 4 6) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  exact c19002 h _x20 _x18 _x12 h0 _x4
theorem c19376 (_x1 : p false 0 1) (_x38 : p true 3 5) (_x18 : p false 3 6) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x24 : p true 0 3) (_x13 : p false 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 0 4 := fun t => c19375 h t _x18 _x12 _x8 h1
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : ¬ p false 1 5 := fun t => c18954 h t h1 h3 _x18 _x12
  have h5 : ¬ p false 2 5 := fun t => c18956 h h1 _x18 _x8 h3 t
  have h6 : ¬ p false 5 6 := fun t => c19367 h t _x12 _x8 _x24 _x13 _x31
  have h7 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p false 0 6 := fun t => c154 h t _x1 _x8 _x12 _x13 h1
  have h10 : ¬ p false 0 3 := fun t => c19027 h h1 _x18 _x1 t _x13
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c1065 h h7 h10 h2 h9 h4 h5 t h6)
  have h12 : ¬ p false 1 6 := fun t => c19043 h h1 h4 h7 h6 _x12 h2 h10 h9 t h5
  have h13 : ¬ p false 2 6 := fun t => c19024 h h1 t h11 h3 _x8
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  exact c341 h _x24 h8 h15 h14 _x31 _x38
theorem c19377 (_x17 : p false 3 5) (_x38 : p true 3 5) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x24 : p true 0 3) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h5 : ¬ p false 1 6 := fun t => c19023 h h1 _x12 h4 _x17 t
  have h6 : ¬ p false 2 6 := fun t => c19024 h h1 t _x17 h4 _x8
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  exact c341 h _x24 h3 h8 h7 _x31 _x38
theorem c19378 (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h5 : ¬ p true 1 3 := fun t => c19339 h t _x24 _x34 _x31
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c19361 h t _x24 _x34 _x31)
  have h8 : ¬ p false 5 6 := fun t => c19367 h t h7 h6 _x24 h0 _x31
  have h9 : ¬ p true 3 6 := fun t => c19372 h t _x24 _x34 _x31
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 2 5 := fun t => c18956 h h2 h10 h6 h4 t
  have h12 : ¬ p false 1 5 := fun t => c18954 h t h2 h4 h10 h7
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c19374 h t _x24 _x34 _x31)
  have h14 : ¬ p false 0 4 := fun t => c19375 h t h10 h7 h6 h2
  have h15 : ¬ p false 0 1 := fun t => c19376 h t h13 h10 h7 h6 _x24 h0 _x31
  have h16 : ¬ p false 3 5 := fun t => c19377 h t h13 h7 h6 _x24 _x31
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c1085 h h15 h3 t h14 h12 h11 h16 h8)
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c1075 h h15 h3 h14 t h12 h11 h16 h8)
  exact c18961 h h2 h18 h0 h17 h6
theorem c19379 (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x4 : ¬ p false 0 4) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : ¬ p false 5 6 := fun t => c18988 h _x18 t h3 _x13 _x8
  have h5 : ¬ p false 2 5 := fun t => c18956 h h1 _x18 _x8 h3 t
  exact c1075 h _x1 h2 _x4 _x6 _x10 h5 _x17 h4
theorem c19380 (_x1 : ¬ p false 0 1) (_x4 : ¬ p false 0 4) (_x17 : ¬ p false 3 5) (_x38 : p true 3 5) (_x29 : ¬ p true 1 3) (_x12 : p false 2 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p true 0 3 := fun t => c19378 h t _x34 _x31
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 0 6 := fun t => c18961 h h3 t h1 h5 h6
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h9 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c18670 h h3 _x1 h6 t h5 h1)
  have h14 : ¬ p false 1 5 := fun t => c798 h t h6 _x12 h13 h3 h11
  have h15 : ¬ p false 3 6 := fun t => c19379 h t h14 _x1 _x4 _x17 h7 h6 h1 _x31
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : ¬ p true 1 2 := fun t => c315 h h8 h10 t _x31 _x38 h16
  have h18 : ¬ p true 1 4 := fun t => c591 h h8 h0 t _x31 _x38 h16
  have h19 : ¬ p true 2 6 := fun t => c293 h h10 h12 _x31 _x38 h16 t
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h21 : ¬ p false 5 6 := fun t => c800 h h20 h6 _x12 h13 t h11
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c1075 h _x1 h9 _x4 h7 h14 t _x17 h21)
  have h24 : ¬ p true 3 4 := fun t => c535 h h0 h12 _x31 h22 h16 t
  have h25 : ¬ p true 2 3 := fun t => c297 h h10 h12 _x31 h22 h16 t
  have h26 : ¬ p true 2 5 := fun t => c16618 h t h10 h11 h16 h3 h8 _x38 h6 _x31 h23 h12
  have h27 : ¬ p false 1 6 := fun t => c794 h t h6 _x12 h23 h11 h3
  have h28 : p true 4 5 := Classical.byContradiction (fun t => c1487 h h17 h25 h26 h19 h18 h24 t h2)
  have h29 : p true 1 6 := Classical.byContradiction (fun t => c11 h h27 t)
  exact c17500 h h12 h4 h26 h17 h29 h22 _x38 _x34 h0 _x29 h19 h28
theorem c19381 (_x4 : ¬ p false 0 4) (_x17 : ¬ p false 3 5) (_x38 : p true 3 5) (_x29 : ¬ p true 1 3) (_x12 : p false 2 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p true 0 3 := fun t => c19378 h t _x34 _x31
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p false 0 6 := fun t => c18961 h h2 t h0 h4 h5
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h9 : ¬ p false 0 5 := fun t => c18921 h h4 h0 h5 h8 t
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c19380 h t _x4 _x17 _x38 _x29 _x12 _x34 _x31)
  have h12 : ¬ p false 3 6 := fun t => c19027 h h2 t h11 h4 h0
  have h13 : ¬ p false 1 5 := fun t => c66 h h4 h11 t h8 h0 _x12
  have h14 : ¬ p false 1 6 := fun t => c186 h h4 h11 t h2 h0 _x12
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h16 : ¬ p true 1 4 := fun t => c591 h h7 h10 t _x31 _x38 h15
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h18 : ¬ p false 2 5 := fun t => c54 h h4 h11 h17 h8 t _x12
  have h19 : ¬ p false 2 6 := fun t => c174 h h4 h11 h17 h2 t _x12
  exact c1886 h h9 h13 h18 _x17 h6 h14 h19 h12
theorem c19382 (_x4 : p false 0 4) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x13 : p false 2 4) (_x19 : p false 4 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  exact c19011 h _x6 h0 _x4 _x3 _x8 _x13 _x19 _x12
theorem c19383 (_x17 : p false 3 5) (_x8 : p false 1 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c19378 h t _x34 _x31
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : ¬ p false 2 6 := fun t => c19024 h h4 t _x17 h5 _x8
  have h7 : ¬ p false 0 1 := fun t => c19026 h t h1 h5 h2 _x17
  exact c18670 h h4 h7 _x8 h6 h1 h2
theorem c19384 (_x29 : ¬ p true 1 3) (_x12 : p false 2 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c19378 h t _x34 _x31
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 0 6 := fun t => c18961 h h4 t h2 h1 h6
  have h8 : ¬ p false 0 4 := fun t => c19382 h t h7 h6 _x12 h1 h2 h5
  have h9 : ¬ p false 3 5 := fun t => c19383 h t h6 _x34 _x31
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  exact c19381 h h8 h9 h10 _x29 _x12 _x34 _x31
theorem c19385 (_x12 : p false 2 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c19378 h t _x34 _x31
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c19384 h t _x12 _x34 _x31)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h8
  have h10 : ¬ p true 3 5 := fun t => c5792 h _x12 h8 t h6
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h13 : ¬ p false 1 4 := fun t => c18919 h t _x12 h1 h11 h7
  have h14 : ¬ p false 2 6 := fun t => c678 h h11 h1 _x12 t h4 h7
  have h15 : ¬ p false 5 6 := fun t => c672 h h11 h1 _x12 h2 h4 t
  have h16 : ¬ p false 0 1 := fun t => c19026 h t h1 h7 h2 h12
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h16)
  exact c465 h h20 h6 h18 h19 _x31 h17
theorem c19386 (_x39 : p true 3 6) (_x6 : ¬ p false 0 6) (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c19385 h t _x34 _x31
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c10884 h _x34 t _x29)
  have h3 : ¬ p true 0 3 := fun t => c19378 h t _x34 _x31
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c19338 h t h1 h2 _x29 h5 _x31)
  have h8 : ¬ p false 0 1 := fun t => c19026 h t h4 h6 h5 h7
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h8)
  have h10 : ¬ p true 1 4 := fun t => c253 h h2 h9 t _x29 h1 _x36
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h13 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c323 h h2 h14 h1 _x29 _x31 t
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h18 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h20 : ¬ p true 2 5 := fun t => c331 h h2 h14 t _x31 _x29 _x39
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c15805 h _x38 t h15 h18 _x34 h10 _x39 h1 h12 h2 h17)
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h23 : ¬ p true 1 6 := fun t => c219 h h9 h14 _x36 t _x29 h21
  have h24 : ¬ p false 1 6 := fun t => c19045 h h16 h4 h5 h22 h6 t h19 h0 _x6 h11
  exact c11 h h24 h23
theorem c19387 (_x18 : p false 3 6) (_x15 : ¬ p false 2 6) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c19378 h t _x34 _x31
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : ¬ p false 2 3 := fun t => c19385 h t _x34 _x31
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c10884 h _x34 t _x29)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c19338 h t h5 h6 _x29 h2 _x31)
  have h8 : ¬ p false 0 1 := fun t => c19026 h t h1 h3 h2 h7
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 1 3 := fun t => c18921 h h1 h2 t h3 h10
  have h12 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h15 : ¬ p false 1 5 := fun t => c19014 h t h13 _x18 h2 h7
  exact c15622 h h2 h11 h1 _x15 _x18 h14 h3 h13 h4 h8 h15 h10
theorem c19388 (_x15 : ¬ p false 2 6) (_x38 : ¬ p true 3 5) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p false 2 3 := fun t => c19385 h t _x34 _x31
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c10884 h _x34 t _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c19338 h t h2 h3 _x29 h0 _x31)
  have h5 : ¬ p true 0 3 := fun t => c19378 h t _x34 _x31
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h12 : ¬ p false 3 6 := fun t => c19387 h t _x15 _x29 _x34 _x31
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p true 2 5 := fun t => c331 h h3 h10 t _x31 _x29 h13
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c19386 h h13 t h11 _x38 _x29 _x34 _x31)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  exact c690 h h15 h6 h4 h16 h0 h8
theorem c19389 (_x15 : p false 2 6) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c19378 h t _x34 _x31
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : ¬ p false 2 3 := fun t => c19385 h t _x34 _x31
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c10884 h _x34 t _x29)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c19338 h t h5 h6 _x29 h2 _x31)
  have h8 : ¬ p false 0 1 := fun t => c19026 h t h1 h3 h2 h7
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h8)
  have h10 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p true 5 6 := fun t => c323 h h6 h11 h5 _x29 _x31 t
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : ¬ p false 1 3 := fun t => c18921 h h1 h2 t h3 h15
  have h17 : ¬ p false 3 6 := fun t => c698 h h15 h1 t _x15 h2 h3
  have h18 : ¬ p false 0 4 := fun t => c19336 h t h7 _x15 h9 h13 h5 h15 h2 h11
  have h19 : ¬ p false 0 6 := fun t => c694 h t h1 h7 h3 h2 _x15
  have h20 : ¬ p false 3 4 := fun t => c684 h h15 h1 t h2 _x15 h13
  exact c980 h h8 h10 h18 h19 h16 h4 h20 h17
theorem c19390 (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c19385 h t _x34 _x31
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p true 0 3 := fun t => c19378 h t _x34 _x31
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c10884 h _x34 t _x29)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c19338 h t h1 h6 _x29 h4 _x31)
  have h8 : ¬ p false 0 1 := fun t => c19026 h t h3 h5 h4 h7
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h10 : ¬ p false 2 6 := fun t => c19389 h t _x29 _x34 _x31
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c19388 h h10 t _x29 _x34 _x31)
  exact c291 h h6 h9 _x31 h12 h1 h11
theorem c19391 (_x25 : p true 0 4) (_x15 : ¬ p false 2 6) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p true 0 3 := fun t => c19378 h t _x34 _x31
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : ¬ p true 1 3 := fun t => c19390 h t _x34 _x31
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : ¬ p false 0 6 := fun t => c18961 h h4 t h2 h6 h8
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h11 : ¬ p false 3 5 := fun t => c19383 h t h8 _x34 _x31
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c18670 h h4 t h8 _x15 h6 h2)
  have h14 : ¬ p false 3 6 := fun t => c19027 h h4 t h13 h6 h2
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 1 2 := fun t => c315 h h10 h1 t _x31 h12 h15
  have h17 : ¬ p false 2 3 := fun t => c19385 h t _x34 _x31
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h20 : ¬ p true 0 1 := fun t => c291 h h10 t _x31 h12 h18 h19
  have h21 : ¬ p true 1 6 := fun t => c327 h h10 h1 h18 h12 _x31 t
  have h22 : ¬ p true 4 5 := fun t => c725 h h10 _x25 t h12 h18 h19
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c1302 h h20 h16 h7 h21 _x34 t h22 h3)
  have h24 : ¬ p true 5 6 := fun t => c667 h _x25 h1 h19 t h12 h23
  have h25 : ¬ p false 5 6 := fun t => c19355 h h23 _x25 t h10 h11 h17 h8 h2 _x31
  exact c21 h h25 h24
theorem c19392 (_x15 : ¬ p false 2 6) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c19385 h t _x34 _x31
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p true 0 3 := fun t => c19378 h t _x34 _x31
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : ¬ p true 1 3 := fun t => c19390 h t _x34 _x31
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : ¬ p false 0 6 := fun t => c18961 h h4 t h2 h6 h8
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h11 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p false 3 5 := fun t => c19383 h t h8 _x34 _x31
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : ¬ p true 1 6 := fun t => c327 h h10 h12 h1 h14 _x31 t
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h17 : ¬ p false 0 5 := fun t => c18921 h h6 h2 h8 h16 t
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h20 : p false 0 1 := Classical.byContradiction (fun t => c18670 h h4 t h8 _x15 h6 h2)
  have h21 : ¬ p true 0 1 := fun t => c291 h h10 t _x31 h14 h1 h19
  have h22 : ¬ p false 3 6 := fun t => c19027 h h4 t h20 h6 h2
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h24 : ¬ p true 1 2 := fun t => c315 h h10 h12 t _x31 h14 h23
  have h25 : ¬ p true 0 4 := fun t => c19391 h t _x15 _x34 _x31
  have h26 : p true 4 5 := Classical.byContradiction (fun t => c1304 h h21 h24 h7 h15 h25 _x34 t h3)
  have h27 : p true 3 4 := Classical.byContradiction (fun t => c1305 h h21 h24 h7 h15 h25 _x34 t h3)
  exact c659 h h18 h12 h19 h23 h27 h26
theorem c19393 (_x1 : p false 0 1) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 3 := fun t => c19390 h t _x34 _x31
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : ¬ p true 0 3 := fun t => c19378 h t _x34 _x31
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c19392 h t _x34 _x31)
  have h7 : ¬ p false 0 4 := fun t => c19009 h h5 h3 h6 t h1
  have h8 : ¬ p false 3 5 := fun t => c19383 h t h1 _x34 _x31
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h10 : ¬ p false 0 6 := fun t => c18961 h h5 t h9 h3 h1
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h12 : ¬ p false 0 5 := fun t => c18921 h h3 h9 h1 h11 t
  have h13 : ¬ p false 2 3 := fun t => c19385 h t _x34 _x31
  have h14 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h15 : ¬ p false 3 6 := fun t => c19027 h h5 t _x1 h3 h9
  have h16 : ¬ p false 3 4 := fun t => c19036 h h5 h6 _x1 t h3
  exact c962 h h14 h7 h12 h10 h13 h16 h8 h15
theorem c19394 (_x18 : ¬ p false 3 6) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 1 := fun t => c19393 h t _x34 _x31
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h h0 t)
  have h2 : ¬ p true 1 3 := fun t => c19390 h t _x34 _x31
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p true 0 3 := fun t => c19378 h t _x34 _x31
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c19392 h t _x34 _x31)
  have h9 : ¬ p false 0 4 := fun t => c19009 h h7 h5 h8 t h3
  have h10 : ¬ p false 3 5 := fun t => c19383 h t h3 _x34 _x31
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h13 : ¬ p false 0 5 := fun t => c18921 h h5 h12 h3 h11 t
  have h14 : ¬ p false 2 3 := fun t => c19385 h t _x34 _x31
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h16 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c982 h h0 h16 h9 h13 h14 t h10 _x18)
  have h20 : ¬ p true 5 6 := fun t => c297 h h17 h1 _x31 t h18 h15
  have h21 : ¬ p false 5 6 := fun t => c18989 h t h19 h11 h8 h3
  exact c21 h h21 h20
theorem c19395 (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p true 0 3 := fun t => c19378 h t _x34 _x31
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : ¬ p true 1 3 := fun t => c19390 h t _x34 _x31
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p false 0 6 := fun t => c18961 h h1 t h3 h5 h7
  have h9 : ¬ p false 3 5 := fun t => c19383 h t h7 _x34 _x31
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c19392 h t _x34 _x31)
  have h11 : ¬ p false 0 4 := fun t => c19009 h h1 h5 h10 t h7
  have h12 : ¬ p false 0 1 := fun t => c19393 h t _x34 _x31
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c19394 h t _x34 _x31)
  have h14 : ¬ p false 1 5 := fun t => c818 h t h7 h13 h10 h3 h2
  exact c19379 h h13 h14 h12 h11 h9 h8 h7 h3 _x31
theorem c19396 (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h3 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p true 3 4 := fun t => c65 h h6 h1 _x31 h8 t h2
  have h10 : ¬ p true 2 3 := fun t => c63 h h0 h1 _x31 h8 t h2
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h13 : ¬ p false 1 5 := fun t => c18953 h t _x18 h11 _x15 h7
  have h14 : ¬ p true 1 3 := fun t => c5792 h h12 t h8 h6
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h14)
  have h16 : ¬ p false 0 4 := fun t => c17144 h t h15 _x1
  have h17 : ¬ p false 2 5 := fun t => c18956 h h4 _x18 h15 h7 t
  have h18 : ¬ p false 5 6 := fun t => c18989 h t h11 h7 _x15 h15
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c1085 h _x1 h5 t h16 h13 h17 _x17 h18)
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h22 : p false 0 6 := Classical.byContradiction (fun t => c1075 h _x1 h5 h16 t h13 h17 _x17 h18)
  have h23 : ¬ p true 1 6 := fun t => c427 h h0 h1 t h21 h19 h2
  have h24 : ¬ p true 2 6 := fun t => c415 h h0 h1 _x31 h21 t h2
  have h25 : ¬ p false 1 4 := fun t => c18894 h h4 t h12 h22 h20
  have h26 : ¬ p true 1 4 := fun t => c7163 h h19 h3 h9 h23 h10 h24 h2 h14 h21 h1 t h8
  exact c9 h h25 h26
theorem c19397 (_x3 : p false 0 3) (_x18 : p false 3 6) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c19396 h t _x18 _x1 _x15 _x31)
  have h4 : ¬ p false 1 3 := fun t => c19024 h h1 _x15 h3 h2 t
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c8 h h4 t)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 1 4 := fun t => c19022 h t _x18 _x15 h2 h3
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h11 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p false 1 5 := fun t => c18923 h t _x18 _x3 h7 _x15
  have h14 : ¬ p false 2 3 := fun t => c678 h h7 _x3 t _x15 h1 h2
  have h15 : ¬ p false 2 4 := fun t => c698 h h7 _x3 _x18 _x15 t h2
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c1186 h _x1 h4 h8 h13 h11 h14 h15 t)
  have h18 : ¬ p true 4 5 := fun t => c85 h h9 h12 h16 h5 _x31 t
  have h19 : ¬ p false 1 6 := fun t => c18888 h _x18 _x3 h17 h7 t
  have h20 : p true 0 6 := Classical.byContradiction (fun t => c11779 h h18 t h5)
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  exact c257 h h20 h9 h10 h16 h5 h21
theorem c19398 (_x18 : p false 3 6) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h2 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c19396 h t _x18 _x1 _x15 _x31)
  have h8 : ¬ p false 1 3 := fun t => c19024 h h3 _x15 h7 h6 t
  have h9 : ¬ p false 1 4 := fun t => c19022 h t _x18 _x15 h6 h7
  have h10 : p true 1 3 := Classical.byContradiction (fun t => c8 h h8 t)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t h10
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c19397 h t _x18 _x1 _x15 _x31
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c11931 h h14 t h10)
  have h17 : ¬ p true 2 6 := fun t => c18613 h h14 h11 t h10 h1
  have h18 : ¬ p true 3 5 := fun t => c93 h h15 h5 h1 h11 _x31 t
  have h19 : ¬ p true 4 5 := fun t => c97 h h15 h5 h1 t _x31 h10
  have h20 : ¬ p true 2 5 := fun t => c113 h h0 h15 h10 _x31 t h1
  have h21 : ¬ p true 5 6 := fun t => c443 h h16 h5 h1 h11 _x31 t
  have h22 : ¬ p true 3 6 := fun t => c211 h h16 h5 h1 h11 h10 t
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c1892 h h12 h20 h18 h19 t h17 h22 h2)
  have h25 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h26 : ¬ p true 3 4 := fun t => c215 h h16 h5 h1 t h10 h24
  have h27 : ¬ p true 2 3 := fun t => c257 h h16 h0 h1 t h10 h24
  have h28 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h26)
  have h29 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h27)
  have h30 : p false 0 4 := Classical.byContradiction (fun t => c19058 h h3 _x18 _x15 h25 h29 h6 h23 t h28)
  exact c720 h h13 h30 h28 _x18 _x15 h23
theorem c19399 (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 3 6 := fun t => c19398 h t _x1 _x15 _x31
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h8 : ¬ p true 2 6 := fun t => c163 h h6 h5 h0 h4 t h7
  have h9 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c11931 h _x3 t h0)
  have h15 : ¬ p true 4 5 := fun t => c97 h h13 h12 h7 t _x31 h0
  have h16 : ¬ p true 2 5 := fun t => c113 h h6 h13 h0 _x31 t h7
  have h17 : ¬ p true 1 4 := fun t => c211 h h14 h12 h7 t h0 h4
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h19 : ¬ p true 5 6 := fun t => c13180 h h16 h4 _x31 h5 h8 h12 h9 h13 h6 t h15
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c18222 h h9 h4 t h0 h18)
  have h22 : ¬ p false 0 6 := fun t => c18902 h h10 t h18 h20 h2
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h24 : ¬ p false 2 3 := fun t => c19021 h h10 h23 t h21 h20
  have h25 : ¬ p false 3 4 := fun t => c18981 h h23 t h21 _x15 h20
  have h26 : ¬ p false 0 4 := fun t => c18913 h h23 _x15 h2 t h20
  exact c980 h _x1 h11 h26 h22 _x8 h24 h25 h3
theorem c19400 (_x8 : ¬ p false 1 3) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c19398 h t _x1 _x15 _x31
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h5 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h10 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t h10
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c19399 h t _x8 _x1 _x15 _x31)
  have h14 : ¬ p false 2 3 := fun t => c678 h h12 h13 t _x15 h6 h9
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h16 : ¬ p true 3 5 := fun t => c63 h h2 h3 _x31 t h15 h4
  have h17 : ¬ p true 4 5 := fun t => c85 h h2 h8 h15 h10 _x31 t
  have h18 : ¬ p true 5 6 := fun t => c297 h h8 h3 _x31 t h1 h15
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  have h20 : p true 0 6 := Classical.byContradiction (fun t => c11779 h h17 t h10)
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h22 : ¬ p true 1 4 := fun t => c211 h h20 h8 h4 t h10 h1
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h22)
  have h24 : ¬ p false 3 4 := fun t => c18981 h h21 t h19 _x15 h23
  have h25 : ¬ p false 0 4 := fun t => c18913 h h21 _x15 h12 t h23
  have h26 : ¬ p false 0 6 := fun t => c18912 h h23 t _x15 h9 h12
  exact c980 h _x1 h7 h25 h26 _x8 h14 h24 h0
theorem c19401 (_x27 : p true 0 6) (_x36 : ¬ p true 2 6) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x25 : p true 0 4) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h1 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h2 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : ¬ p true 2 5 := fun t => c711 h _x27 _x25 h0 t _x38 _x39
  have h5 : ¬ p true 4 5 := fun t => c639 h _x27 h3 h0 t _x38 _x39
  have h6 : ¬ p true 1 2 := fun t => c315 h _x27 h3 t _x31 _x38 _x39
  have h7 : ¬ p true 1 4 := fun t => c591 h _x27 _x25 t _x31 _x38 _x39
  exact c1487 h h6 _x33 h4 _x36 h7 _x37 h5 h1
theorem c19402 (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : ¬ p false 3 6 := fun t => c19398 h t _x1 _x15 _x31
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c19400 h t _x1 _x15 _x31)
  have h7 : ¬ p false 3 5 := fun t => c19024 h h4 _x15 t h5 h6
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : ¬ p true 3 4 := fun t => c65 h h10 h12 _x31 h8 t h11
  have h14 : ¬ p true 2 3 := fun t => c63 h h0 h12 _x31 h8 t h11
  have h15 : ¬ p true 2 6 := fun t => c293 h h10 h12 _x31 h8 h2 t
  have h16 : ¬ p true 0 6 := fun t => c19401 h t h15 h14 h13 h8 h2 h0 _x31
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h16)
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h19 : ¬ p false 5 6 := fun t => c18989 h t h18 h5 _x15 h6
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h22 : ¬ p true 1 3 := fun t => c5792 h h21 t h8 h10
  have h23 : ¬ p false 0 5 := fun t => c678 h t _x3 h21 _x15 h4 h5
  have h24 : p true 0 5 := Classical.byContradiction (fun t => c5 h h23 t)
  have h25 : ¬ p false 1 4 := fun t => c18894 h h4 t h21 h17 _x3
  have h26 : ¬ p false 2 5 := fun t => c674 h h17 _x3 h21 t h5 h4
  have h27 : p true 1 4 := Classical.byContradiction (fun t => c9 h h25 t)
  have h28 : p true 2 5 := Classical.byContradiction (fun t => c14 h h26 t)
  have h29 : ¬ p true 1 6 := fun t => c445 h h24 h10 h11 h27 t h20
  exact c17578 h h20 h14 h13 h29 h27 h12 h11 h28 h10 h22 h15 _x31
theorem c19403 (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h1 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h8 : ¬ p false 3 6 := fun t => c19398 h t _x1 _x15 _x31
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c19400 h t _x1 _x15 _x31)
  have h11 : ¬ p false 3 5 := fun t => c19024 h h2 _x15 t h5 h10
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : ¬ p true 3 4 := fun t => c65 h h4 h6 _x31 h12 t h0
  have h14 : ¬ p true 2 6 := fun t => c293 h h4 h6 _x31 h12 h9 t
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h16 : ¬ p false 5 6 := fun t => c18989 h t h15 h5 _x15 h10
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : ¬ p false 0 3 := fun t => c19402 h t _x1 _x15 _x31
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h20 : ¬ p true 2 5 := fun t => c705 h h7 h19 h9 h17 t h0
  have h21 : ¬ p true 4 5 := fun t => c641 h h19 h4 h0 t h17 h9
  exact c13180 h h20 h9 _x31 h6 h14 h4 h1 h19 h7 h17 h21
theorem c19404 (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h3 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c19403 h t _x15 _x31)
  have h7 : ¬ p false 0 5 := fun t => c18907 h h4 _x15 t h5 h6
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 1 3 := fun t => c10284 h h8 t
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c19024 h h4 _x15 t h5 h10
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : ¬ p true 3 4 := fun t => c65 h h1 _x22 _x31 h12 t h2
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h15 : ¬ p false 0 3 := fun t => c19036 h h4 _x15 h6 h14 t
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h17 : ¬ p true 1 4 := fun t => c93 h h16 h1 h2 t _x31 h12
  have h18 : ¬ p false 5 6 := fun t => c18989 h t h14 h5 _x15 h10
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h20 : ¬ p false 3 6 := fun t => c18956 h h4 t h10 h5 _x14
  have h21 : ¬ p false 1 6 := fun t => c806 h t h10 h14 h5 _x14 _x15
  have h22 : ¬ p false 0 6 := fun t => c18892 h h4 t _x14 h6 h5
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h25 : p true 0 6 := Classical.byContradiction (fun t => c6 h h22 t)
  have h26 : ¬ p true 1 2 := fun t => c317 h h16 h1 t _x31 h19 h23
  have h27 : ¬ p true 2 3 := fun t => c297 h h1 _x22 _x31 h19 h23 t
  have h28 : p true 0 4 := Classical.byContradiction (fun t => c16601 h h17 h26 h3 h24 h16 h23 h19 h8 h13 h25 h12 _x31 t _x22)
  exact c19401 h h25 _x36 h27 h13 h12 h23 h28 _x31
theorem c19405 (_x39 : p true 3 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c19403 h t _x15 _x31)
  have h4 : ¬ p false 0 5 := fun t => c18907 h h1 _x15 t h2 h3
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : ¬ p true 1 3 := fun t => c10284 h h5 t
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h11 : ¬ p false 3 5 := fun t => c19024 h h1 _x15 t h2 h7
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : ¬ p true 3 4 := fun t => c65 h h9 _x22 _x31 h12 t h10
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h15 : ¬ p false 5 6 := fun t => c18989 h t h14 h2 _x15 h7
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : ¬ p false 0 3 := fun t => c19036 h h1 _x15 h3 h14 t
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h19 : ¬ p true 0 4 := fun t => c705 h t h18 _x39 h16 _x35 h10
  have h20 : ¬ p true 2 3 := fun t => c297 h h9 _x22 _x31 h16 _x39 t
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  exact c17592 h h21 h22 h1 h7 _x15
theorem c19406 (_x14 : ¬ p false 2 5) (_x22 : p true 0 1) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c19403 h t _x15 _x31)
  have h4 : ¬ p false 0 5 := fun t => c18907 h h1 _x15 t h2 h3
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : ¬ p true 1 3 := fun t => c10284 h h5 t
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h11 : ¬ p false 3 5 := fun t => c19024 h h1 _x15 t h2 h7
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : ¬ p true 3 4 := fun t => c65 h h9 _x22 _x31 h12 t h10
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h15 : ¬ p false 5 6 := fun t => c18989 h t h14 h2 _x15 h7
  have h16 : ¬ p false 0 3 := fun t => c19036 h h1 _x15 h3 h14 t
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h18 : ¬ p true 3 6 := fun t => c19405 h t h17 _x22 _x15 _x31
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h20 : ¬ p false 1 5 := fun t => c18953 h t h19 h14 _x15 h2
  have h21 : ¬ p false 0 4 := fun t => c18996 h h19 _x15 t h3 h14
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h21 t)
  have h23 : p false 0 6 := Classical.byContradiction (fun t => c1065 h h8 h16 h21 t h20 _x14 h11 h15)
  have h24 : ¬ p true 2 3 := fun t => c63 h h22 _x22 _x31 h12 t h10
  have h25 : ¬ p false 2 3 := fun t => c18963 h h1 h14 h3 t h23
  exact c12 h h25 h24
theorem c19407 (_x22 : p true 0 1) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c19403 h t _x15 _x31)
  have h4 : ¬ p false 0 5 := fun t => c18907 h h1 _x15 t h2 h3
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : ¬ p true 1 3 := fun t => c10284 h h5 t
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p false 3 5 := fun t => c19024 h h1 _x15 t h2 h7
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h11 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 3 4 := fun t => c65 h h12 _x22 _x31 h9 t h10
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h15 : ¬ p false 0 3 := fun t => c19036 h h1 _x15 h3 h14 t
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c19406 h t _x22 _x15 _x31)
  have h18 : ¬ p false 1 6 := fun t => c806 h t h7 h14 h2 h17 _x15
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c19404 h h17 t _x22 _x15 _x31)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  exact c341 h h16 h12 h19 h20 _x31 h9
theorem c19408 (_x36 : p true 2 6) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c19403 h t _x15 _x31)
  have h6 : ¬ p false 0 5 := fun t => c18907 h h3 _x15 t h4 h5
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c10284 h h7 t
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p false 3 5 := fun t => c19024 h h3 _x15 t h4 h9
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : ¬ p false 3 6 := fun t => c18956 h h3 t h9 h4 _x14
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p false 0 6 := fun t => c18892 h h3 t _x14 h5 h4
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h16 : ¬ p true 1 2 := fun t => c315 h h15 h1 t _x31 h11 h13
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h18 : ¬ p true 4 5 := fun t => c639 h h15 h1 h17 t h11 h13
  have h19 : ¬ p true 0 1 := fun t => c19407 h t _x15 _x31
  have h20 : ¬ p true 0 4 := fun t => c713 h h7 t h17 _x36 h13 h11
  have h21 : ¬ p true 3 4 := fun t => c737 h h15 h7 h11 t h17 _x36
  have h22 : ¬ p false 2 3 := fun t => c18831 h h20 _x14 t h9 h4
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c1303 h h19 h16 h8 t h20 h21 h18 h2)
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  exact c329 h h7 h1 h24 h13 h23 _x31
theorem c19409 (_x37 : ¬ p true 3 4) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 2 6 := fun t => c19408 h t _x14 _x15 _x31
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c19403 h t _x15 _x31)
  have h7 : ¬ p false 0 5 := fun t => c18907 h h4 _x15 t h5 h6
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 1 3 := fun t => c10284 h h8 t
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c19024 h h4 _x15 t h5 h10
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : ¬ p false 3 6 := fun t => c18956 h h4 t h10 h5 _x14
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : ¬ p false 0 6 := fun t => c18892 h h4 t _x14 h6 h5
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h17 : ¬ p true 1 2 := fun t => c315 h h16 h2 t _x31 h12 h14
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h19 : ¬ p true 4 5 := fun t => c639 h h16 h2 h18 t h12 h14
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h21 : ¬ p false 0 3 := fun t => c19036 h h4 _x15 h6 h20 t
  have h22 : ¬ p false 1 6 := fun t => c806 h t h10 h20 h5 _x14 _x15
  have h23 : p true 0 3 := Classical.byContradiction (fun t => c3 h h21 t)
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  have h25 : ¬ p true 1 4 := fun t => c93 h h23 h2 h18 t _x31 h12
  have h26 : ¬ p true 2 3 := fun t => c329 h h8 h2 t h14 h24 _x31
  have h27 : ¬ p true 2 5 := fun t => c333 h h23 h2 t _x31 h24 h14
  exact c1487 h h17 h26 h27 h0 h25 _x37 h19 h3
theorem c19410 (_x14 : p false 2 5) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c19403 h t _x15 _x31)
  have h4 : ¬ p false 0 5 := fun t => c18907 h h1 _x15 t h2 h3
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : ¬ p true 1 3 := fun t => c10284 h h5 t
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p false 3 5 := fun t => c19024 h h1 _x15 t h2 h7
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h10 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p false 3 6 := fun t => c18956 h h1 t h7 h2 _x14
  have h13 : ¬ p false 0 6 := fun t => c18892 h h1 t _x14 h3 h2
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c19409 h t _x14 _x15 _x31)
  have h17 : ¬ p true 5 6 := fun t => c637 h h5 h11 h9 h16 h14 t
  have h18 : ¬ p true 1 4 := fun t => c613 h h15 h5 _x31 t h16 h14
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h21 : ¬ p false 3 4 := fun t => c18989 h h19 t h2 _x15 h7
  have h22 : ¬ p false 0 4 := fun t => c18973 h h19 _x15 h2 t h3
  have h23 : ¬ p false 2 3 := fun t => c800 h h20 h7 t _x15 h19 h2
  exact c962 h h10 h22 h4 h13 h23 h21 h8 h12
theorem c19411 (_x39 : p true 3 6) (_x37 : p true 3 4) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 2 5 := fun t => c19410 h t _x15 _x31
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h h0 t)
  have h2 : ¬ p true 0 1 := fun t => c19407 h t _x15 _x31
  have h3 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c19403 h t _x15 _x31)
  have h7 : ¬ p false 0 5 := fun t => c18907 h h4 _x15 t h5 h6
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 1 3 := fun t => c10284 h h8 t
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c19024 h h4 _x15 t h5 h10
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h14 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : ¬ p true 0 6 := fun t => c733 h t h8 h1 h13 _x37 _x39
  have h17 : ¬ p true 5 6 := fun t => c637 h h8 h15 h13 _x37 _x39 t
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h16)
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h20 : ¬ p false 3 4 := fun t => c18989 h h19 t h5 _x15 h10
  have h21 : ¬ p false 0 4 := fun t => c18973 h h19 _x15 h5 t h6
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h21 t)
  have h23 : ¬ p true 2 6 := fun t => c713 h h8 h22 h13 t _x39 h12
  have h24 : ¬ p true 1 2 := fun t => c79 h h22 h15 t _x31 h12 _x37
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c1409 h h2 h24 h9 t h16 h23 h3 h17)
  have h26 : ¬ p true 2 3 := fun t => c87 h h8 h15 t _x37 h25 _x31
  have h27 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h26)
  have h28 : ¬ p false 1 5 := fun t => c798 h t h10 h27 _x15 h4 h5
  have h29 : ¬ p false 1 4 := fun t => c800 h t h10 h27 _x15 h19 h5
  exact c15407 h h27 h11 h19 h29 h21 h28 h20 h0 h6 _x15 h4 h18 h10
theorem c19412 (_x30 : p true 1 4) (_x16 : ¬ p false 3 4) (_x37 : p true 3 4) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 3 6 := fun t => c19411 h t _x37 _x15 _x31
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : ¬ p false 2 5 := fun t => c19410 h t _x15 _x31
  have h3 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c19403 h t _x15 _x31)
  have h7 : ¬ p false 0 5 := fun t => c18907 h h4 _x15 t h5 h6
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 1 3 := fun t => c10284 h h8 t
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c19024 h h4 _x15 t h5 h10
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h14 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : ¬ p true 2 3 := fun t => c87 h h8 h15 t _x37 _x30 _x31
  have h17 : ¬ p true 0 3 := fun t => c93 h t h15 h13 _x30 _x31 h12
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h20 : ¬ p false 1 5 := fun t => c798 h t h10 h18 _x15 h4 h5
  have h21 : ¬ p false 0 4 := fun t => c17592 h t h18 h4 h10 _x15
  have h22 : ¬ p false 2 4 := fun t => c19027 h h4 h1 h6 h19 t
  have h23 : ¬ p false 1 4 := fun t => c174 h h19 h6 t h4 _x15 h18
  exact c1786 h h21 h23 h22 _x16 h7 h20 h2 h11
theorem c19414 (_x25 : p true 0 4) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 3 6 := fun t => c19411 h t _x37 _x15 _x31
  have h1 : ¬ p true 0 1 := fun t => c19407 h t _x15 _x31
  have h2 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c19403 h t _x15 _x31)
  have h6 : ¬ p false 0 5 := fun t => c18907 h h3 _x15 t h4 h5
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c10284 h h7 t
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p false 3 5 := fun t => c19024 h h3 _x15 t h4 h9
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h13 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 1 2 := fun t => c79 h _x25 h14 t _x31 h11 _x37
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c17485 h h2 _x30 h15 h1 _x37 h11 h0 h12 h14 h8 t)
  have h17 : ¬ p true 0 6 := fun t => c737 h t h7 h11 _x37 h12 h16
  have h18 : ¬ p true 5 6 := fun t => c667 h _x25 h14 h16 t h11 _x37
  exact c1408 h h1 h15 h8 _x30 h17 h0 h2 h18
theorem c19415 (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 3 6 := fun t => c19411 h t _x37 _x15 _x31
  have h1 : ¬ p true 0 1 := fun t => c19407 h t _x15 _x31
  have h2 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c19403 h t _x15 _x31)
  have h6 : ¬ p false 0 5 := fun t => c18907 h h3 _x15 t h4 h5
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c10284 h h7 t
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p false 3 5 := fun t => c19024 h h3 _x15 t h4 h9
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h13 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 0 4 := fun t => c19414 h t _x30 _x37 _x15 _x31
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h17 : ¬ p false 0 3 := fun t => c19009 h h3 t _x15 h16 h9
  have h18 : ¬ p false 5 6 := fun t => c18973 h t _x15 h4 h16 h5
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h21 : ¬ p true 1 2 := fun t => c125 h h7 h19 _x37 h12 t _x31
  have h22 : ¬ p true 2 6 := fun t => c685 h h7 h19 _x37 h12 t h20
  exact c17485 h h2 _x30 h21 h1 _x37 h11 h0 h12 h14 h8 h22
theorem c19416 (_x37 : p true 3 4) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c19403 h t _x15 _x31)
  have h4 : ¬ p false 0 5 := fun t => c18907 h h1 _x15 t h2 h3
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : ¬ p true 1 3 := fun t => c10284 h h5 t
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p false 3 5 := fun t => c19024 h h1 _x15 t h2 h7
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h11 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c19415 h t _x37 _x15 _x31)
  have h14 : ¬ p true 0 3 := fun t => c93 h t h12 h10 h13 _x31 h9
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c19412 h h13 t _x37 _x15 _x31)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  exact c19036 h h1 _x15 h3 h15 h16
theorem c19417 (_x4 : p false 0 4) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c19403 h t _x15 _x31)
  have h4 : ¬ p false 0 5 := fun t => c18907 h h1 _x15 t h2 h3
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : ¬ p true 1 3 := fun t => c10284 h h5 t
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p true 3 4 := fun t => c19416 h t _x15 _x31
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c18989 h t h9 h2 _x15 h7
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p false 2 5 := fun t => c19410 h t _x15 _x31
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h15 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : ¬ p false 2 3 := fun t => c17592 h _x4 t h1 h7 _x15
  have h18 : ¬ p false 0 6 := fun t => c18964 h h9 _x15 _x4 t h7
  have h19 : ¬ p false 3 6 := fun t => c17706 h _x4 t h9 h7 _x15
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h21 : p true 0 6 := Classical.byContradiction (fun t => c6 h h18 t)
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h23 : ¬ p true 0 4 := fun t => c709 h h5 t h14 h20 h22 h11
  have h24 : ¬ p true 1 6 := fun t => c329 h h5 h16 h20 h22 t _x31
  exact c18732 h h8 h0 h21 h20 h22 h6 h5 h13 h24 h23 _x31
theorem c19418 (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h1 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c19403 h t _x15 _x31)
  have h7 : ¬ p false 0 5 := fun t => c18907 h h2 _x15 t h5 h6
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 1 3 := fun t => c10284 h h8 t
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c19024 h h2 _x15 t h5 h10
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : ¬ p true 0 1 := fun t => c19407 h t _x15 _x31
  have h14 : ¬ p false 2 5 := fun t => c19410 h t _x15 _x31
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : ¬ p true 3 4 := fun t => c19416 h t _x15 _x31
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h18 : ¬ p false 0 3 := fun t => c19036 h h2 _x15 h6 h17 t
  have h19 : ¬ p false 5 6 := fun t => c18989 h t h17 h5 _x15 h10
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h22 : ¬ p true 1 4 := fun t => c93 h h20 h4 h0 t _x31 h12
  have h23 : ¬ p false 0 4 := fun t => c19417 h t _x15 _x31
  have h24 : p true 0 4 := Classical.byContradiction (fun t => c4 h h23 t)
  have h25 : ¬ p true 3 6 := fun t => c705 h h24 h20 t h21 h15 h0
  have h26 : ¬ p true 2 6 := fun t => c697 h h24 h20 h12 h21 t h0
  have h27 : ¬ p true 1 2 := fun t => c127 h h24 h20 h12 _x31 t h0
  have h28 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h25)
  have h29 : p true 0 6 := Classical.byContradiction (fun t => c1411 h h13 h27 h9 h22 t h26 h25 h1)
  have h30 : ¬ p false 1 5 := fun t => c18953 h t h28 h17 _x15 h5
  have h31 : ¬ p true 2 3 := fun t => c707 h h29 h24 h0 t h12 h21
  have h32 : p false 0 6 := Classical.byContradiction (fun t => c1065 h h3 h18 h23 t h30 h14 h11 h19)
  have h33 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h31)
  exact c18963 h h2 h17 h6 h33 h32
theorem c19419 (_x38 : p true 3 5) (_x27 : p true 0 6) (_x39 : ¬ p true 3 6) (_x32 : ¬ p true 1 6) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h1 : ¬ p true 1 2 := fun t => c475 h _x27 _x25 h0 t _x31 _x42
  have h2 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : ¬ p true 0 1 := fun t => c415 h _x25 t _x31 _x42 h3 h0
  have h5 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : ¬ p true 1 4 := fun t => c465 h _x25 h6 h3 _x42 _x31 t
  have h8 : ¬ p true 0 3 := fun t => c697 h _x25 t _x38 _x42 h3 h0
  have h9 : ¬ p true 2 3 := fun t => c707 h _x27 _x25 h0 t _x38 _x42
  exact c1255 h h4 h1 h7 _x32 h8 h9 _x37 _x39
theorem c19420 (_x17 : p false 3 5) (_x18 : p false 3 6) (_x11 : p false 1 6) (_x8 : p false 1 3) (_x1 : p false 0 1) (_x4 : ¬ p false 0 4) (_x31 : p true 1 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h1 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 2 5 := fun t => c18956 h h2 _x18 _x8 h0 t
  have h4 : ¬ p false 0 5 := fun t => c510 h t _x1 _x8 _x18 h2 h0
  have h5 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h6 : ¬ p false 0 3 := fun t => c544 h t _x1 _x11 h2 h0 _x17
  have h7 : ¬ p false 0 6 := fun t => c506 h t _x1 _x8 _x17 h0 h2
  have h8 : ¬ p false 2 3 := fun t => c19023 h h2 t h0 _x17 _x11
  have h9 : ¬ p false 2 4 := fun t => c18955 h _x18 t h0 _x11 _x17
  exact c912 h h6 _x4 h4 h7 h8 h9 h3 h5
theorem c19421 (_x39 : ¬ p true 3 6) (_x32 : ¬ p true 1 6) (_x8 : p false 1 3) (_x42 : p true 5 6) (_x4 : ¬ p false 0 4) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h5 : ¬ p true 0 1 := fun t => c415 h h3 t _x31 _x42 h2 h4
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p true 1 4 := fun t => c465 h h3 h8 h2 _x42 _x31 t
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h12 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h16 : ¬ p false 0 5 := fun t => c510 h t h6 _x8 h15 h13 h14
  have h17 : ¬ p false 3 5 := fun t => c19420 h t h15 h0 _x8 h6 _x4 _x31
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h19 : ¬ p true 0 3 := fun t => c697 h h3 t h18 _x42 h2 h4
  have h20 : ¬ p true 0 6 := fun t => c19419 h h18 t _x39 _x32 _x42 h3 _x37 _x31
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h22 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h20)
  have h23 : ¬ p false 1 5 := fun t => c532 h h21 h6 t h14 h13 h15
  have h24 : ¬ p false 2 4 := fun t => c19027 h h13 h15 h6 h21 t
  have h25 : ¬ p false 5 6 := fun t => c548 h h21 h6 h0 t h14 h11
  have h26 : ¬ p false 2 3 := fun t => c18894 h h13 h10 t h22 h21
  exact c1520 h h7 h26 h24 h1 h16 h23 h17 h25
theorem c19422 (_x26 : p true 0 5) (_x8 : p false 1 3) (_x42 : p true 5 6) (_x4 : ¬ p false 0 4) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h4 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h7 : ¬ p true 1 6 := fun t => c481 h _x26 h0 h3 h2 t _x31
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c19421 h t h7 _x8 _x42 _x4 _x37 _x31)
  have h10 : ¬ p true 2 3 := fun t => c709 h _x26 h0 h3 t h9 _x42
  have h11 : ¬ p true 3 5 := fun t => c713 h _x26 h0 h3 h2 h9 t
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  exact c19023 h h5 h12 h6 h13 h8
theorem c19423 (_x38 : ¬ p true 3 5) (_x26 : ¬ p true 0 5) (_x29 : ¬ p true 1 3) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x16 : p false 3 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h5 : ¬ p true 0 1 := fun t => c415 h _x25 t _x31 _x42 h3 h4
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h9 : ¬ p false 2 3 := fun t => c18939 h t _x16 h8 h7 h6
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h14 : ¬ p false 3 6 := fun t => c510 h h8 h6 h13 t h12 h7
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 4 5 := fun t => c633 h _x25 h1 h10 h15 _x42 t
  have h17 : ¬ p true 1 4 := fun t => c465 h _x25 h1 h3 _x42 _x31 t
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h19 : ¬ p false 0 6 := fun t => c506 h t h6 h13 h18 h7 h12
  have h20 : ¬ p false 1 6 := fun t => c542 h h8 h6 t h12 _x16 h18
  have h21 : p true 0 6 := Classical.byContradiction (fun t => c6 h h19 t)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h23 : ¬ p true 1 2 := fun t => c475 h h21 _x25 h4 t _x31 _x42
  have h24 : ¬ p true 2 5 := fun t => c479 h h21 _x25 h4 t _x31 h22
  exact c1361 h h5 h23 _x29 h17 _x26 h24 _x38 h16
theorem c19424 (_x29 : ¬ p true 1 3) (_x42 : p true 5 6) (_x4 : ¬ p false 0 4) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h4 : ¬ p true 0 1 := fun t => c415 h h2 t _x31 _x42 h1 h3
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h6 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p true 1 4 := fun t => c465 h h2 h7 h1 _x42 _x31 t
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h14 : ¬ p true 0 5 := fun t => c19422 h t h13 _x42 _x4 _x37 _x31
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : ¬ p false 2 3 := fun t => c18939 h t h9 h15 h12 h5
  have h17 : ¬ p false 3 6 := fun t => c510 h h15 h5 h13 t h11 h12
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h20 : ¬ p true 4 5 := fun t => c633 h h2 h7 h18 h19 _x42 t
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c19423 h t h14 _x29 _x42 h2 h9 _x31)
  have h22 : ¬ p true 0 3 := fun t => c697 h h2 t h21 _x42 h1 h3
  have h23 : ¬ p true 0 6 := fun t => c707 h t h2 h3 h18 h21 _x42
  exact c1043 h h4 h22 h14 h23 h8 _x37 h20 h10
theorem c19425 (_x42 : p true 5 6) (_x4 : ¬ p false 0 4) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h5 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : ¬ p true 0 1 := fun t => c415 h h0 t _x31 _x42 h3 h4
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h10 : p true 1 3 := Classical.byContradiction (fun t => c19424 h t _x42 _x4 _x37 _x31)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t h10
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 2 3 := fun t => c18939 h t h1 h12 h7 h9
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p true 4 5 := fun t => c85 h h0 h6 h14 h10 _x31 t
  have h16 : ¬ p true 0 6 := fun t => c323 h t h6 h14 h10 _x31 _x42
  exact c11779 h h15 h16 h10
theorem c19426 (_x1 : p false 0 1) (_x29 : p true 1 3) (_x21 : p false 5 6) (_x25 : p true 0 4) (_x16 : p false 3 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h5 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h10 : ¬ p false 2 3 := fun t => c18939 h t _x16 h1 h9 _x1
  have h11 : ¬ p false 2 4 := fun t => c18906 h h6 _x21 h1 t _x1
  have h12 : ¬ p false 1 3 := fun t => c504 h h1 _x1 t _x16 h6 _x21
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h14 : ¬ p true 4 5 := fun t => c85 h _x25 h8 h13 _x29 _x31 t
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c11779 h h14 t _x29)
  have h16 : ¬ p true 1 4 := fun t => c253 h h15 _x25 t _x29 h13 h3
  have h17 : ¬ p true 1 6 := fun t => c257 h h15 _x25 h4 h13 _x29 t
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : ¬ p false 3 6 := fun t => c516 h h1 _x1 h18 _x16 t _x21
  have h21 : ¬ p false 3 5 := fun t => c542 h h1 _x1 h19 h6 _x16 t
  have h22 : ¬ p false 0 3 := fun t => c548 h t _x1 h19 _x21 h9 _x16
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c1419 h h7 h11 t h2 h22 h12 h21 h20)
  exact c18222 h h5 h23 h21 _x29 h24
theorem c19427 (_x12 : ¬ p false 2 3) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x29 : p true 1 3) (_x4 : ¬ p false 0 4) (_x16 : p false 3 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p true 3 6 := fun t => c163 h h2 h4 _x29 t h1 h3
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h13 : ¬ p true 3 5 := fun t => c291 h _x27 h4 _x31 t h12 h1
  have h14 : ¬ p true 1 4 := fun t => c253 h _x27 h2 t _x29 h12 h1
  have h15 : ¬ p true 1 6 := fun t => c257 h _x27 h2 h3 h12 _x29 t
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h19 : ¬ p false 2 5 := fun t => c19019 h h10 _x16 h18 h16 t
  have h20 : ¬ p false 0 6 := fun t => c616 h t h8 h16 _x16 h17 h18
  have h21 : ¬ p false 2 4 := fun t => c18955 h h6 t h11 h18 h16
  have h22 : ¬ p false 0 3 := fun t => c578 h h8 t h6 h18 h17 h11
  exact c927 h _x1 h22 _x4 h20 _x12 h21 h19 h0
theorem c19428 (_x27 : p true 0 6) (_x29 : p true 1 3) (_x4 : ¬ p false 0 4) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : ¬ p true 5 6 := fun t => c19425 h t _x4 _x37 _x31
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p false 0 1 := fun t => c19426 h t _x29 h6 h2 h4 _x31
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h9 : ¬ p true 3 6 := fun t => c163 h h2 h8 _x29 t h1 h3
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h13 : ¬ p true 4 5 := fun t => c411 h _x27 h8 _x31 t h3 h1
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c19427 h t _x27 h7 _x29 _x4 h4 _x31)
  have h15 : ¬ p false 1 4 := fun t => c18895 h h10 h6 t h12 h14
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : ¬ p true 2 3 := fun t => c253 h _x27 h2 h16 _x29 t h1
  have h18 : ¬ p true 2 5 := fun t => c471 h _x27 h2 h16 _x31 t h1
  have h19 : ¬ p true 0 3 := fun t => c231 h _x27 t _x29 h16 h3 h1
  exact c1693 h h19 h17 _x37 h9 h11 h18 h13 h5
theorem c19429 (_x29 : p true 1 3) (_x4 : ¬ p false 0 4) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 5 6 := fun t => c19425 h t _x4 _x37 _x31
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h7 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h8 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p false 0 1 := fun t => c19426 h t _x29 h1 h2 h3 _x31
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h12 : ¬ p true 0 6 := fun t => c19428 h t _x29 _x4 _x37 _x31
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h12 _x29)
  have h14 : ¬ p true 2 3 := fun t => c85 h h2 h9 t _x29 _x31 h13
  have h15 : ¬ p true 3 5 := fun t => c45 h h9 h11 _x29 t h13 h6
  have h16 : ¬ p true 0 3 := fun t => c97 h t h9 h6 h13 _x31 _x29
  have h17 : ¬ p true 1 6 := fun t => c461 h h2 h9 h5 t _x31 h13
  exact c1744 h h16 h14 _x37 h15 h12 h17 h7 h0
theorem c19430 (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x21 : p false 5 6) (_x16 : p false 3 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h1 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c17241 h h2 h0 t _x8 _x1)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 2 5 := fun t => c18978 h h2 _x21 _x8 _x16 t
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h8 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h10 : ¬ p false 1 6 := fun t => c18986 h _x12 _x21 t _x16 h9
  have h11 : ¬ p false 1 5 := fun t => c18890 h t h2 _x12 _x21 _x16
  have h12 : ¬ p false 0 3 := fun t => c13430 h t h10 _x21 h11 _x1 h0 h9 h8 h2 h3 _x16 _x8
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p false 2 4 := fun t => c19367 h _x21 _x12 _x8 h13 t _x31
  have h15 : ¬ p true 3 6 := fun t => c289 h h13 h4 _x31 h6 h7 t
  have h16 : ¬ p false 3 6 := fun t => c17228 h _x12 h14 _x21 t _x16 h5 h9 h8 h2 h0 _x1
  exact c18 h h16 h15
theorem c19431 (_x24 : p true 0 3) (_x12 : ¬ p false 2 3) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x8 : p false 1 3) (_x21 : p false 5 6) (_x4 : ¬ p false 0 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : ¬ p true 3 5 := fun t => c63 h h4 h2 _x31 t h5 h3
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p false 2 4 := fun t => c18980 h h1 _x21 _x8 t h7
  have h9 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c17241 h h1 h9 t _x8 _x1)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h14 : ¬ p true 3 6 := fun t => c289 h _x24 h2 _x31 h11 h12 t
  have h15 : ¬ p false 0 3 := fun t => c12821 h t _x24 h4 _x21 h13 h5 h11 h1 _x8 h10
  have h16 : ¬ p true 1 4 := fun t => c121 h h4 _x24 h5 h11 _x31 t
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c932 h _x1 h15 _x4 t _x12 h8 _x14 h9)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  exact c618 h h10 h18 h13 h19 _x8 h17
theorem c19432 (_x1 : ¬ p false 0 1) (_x4 : ¬ p false 0 4) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p true 5 6 := fun t => c19425 h t _x4 _x37 _x31
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p true 1 3 := fun t => c19429 h t _x4 _x37 _x31
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p false 2 5 := fun t => c18978 h h4 h2 h6 h0 t
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h10 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h13 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c17241 h h4 h10 t h6 _x1)
  have h17 : ¬ p false 2 3 := fun t => c19430 h t _x1 h6 h2 h0 _x31
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h19 : ¬ p true 3 5 := fun t => c63 h h9 h15 _x31 t h18 h12
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h19)
  have h21 : ¬ p false 2 4 := fun t => c18980 h h4 h2 h6 t h20
  have h22 : ¬ p true 0 3 := fun t => c19431 h t h17 _x1 h7 h6 h2 _x4 _x31
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h22)
  have h24 : ¬ p false 1 4 := fun t => c550 h h16 h23 h6 t h14 h2
  have h25 : ¬ p false 1 5 := fun t => c554 h h16 h23 h6 t h14 h4
  have h26 : p true 1 4 := Classical.byContradiction (fun t => c9 h h24 t)
  have h27 : ¬ p false 0 5 := fun t => c11519 h h25 h10 h17 h4 h23 _x1 h24 h13 h14 h21 t
  have h28 : p true 0 5 := Classical.byContradiction (fun t => c5 h h27 t)
  have h29 : ¬ p true 0 6 := fun t => c471 h t h9 h26 _x31 h8 h11
  have h30 : ¬ p true 1 6 := fun t => c13006 h h28 h20 h23 h26 _x31 t h11 h9 h4 h16
  exact c1749 h h22 h5 _x37 h19 h29 h30 h3 h1
theorem c19433 (_x4 : ¬ p false 0 4) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h4 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h8 : ¬ p true 5 6 := fun t => c19425 h t _x4 _x37 _x31
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p true 1 3 := fun t => c19429 h t _x4 _x37 _x31
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : ¬ p false 2 5 := fun t => c18978 h h5 h9 h11 h0 t
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c19432 h t _x4 _x37 _x31)
  have h14 : ¬ p false 0 5 := fun t => c504 h t h13 h11 h0 h5 h9
  have h15 : ¬ p false 0 6 := fun t => c502 h t h13 h11 h0 h6 h9
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h17 : ¬ p true 1 6 := fun t => c481 h h16 h7 h3 h2 t _x31
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h19 : ¬ p false 0 3 := fun t => c548 h t h13 h18 h9 h6 h0
  have h20 : ¬ p false 2 3 := fun t => c18986 h t h9 h18 h0 h6
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c912 h h19 _x4 h14 h15 h20 t h12 h1)
  have h22 : ¬ p false 3 6 := fun t => c18988 h t h9 h6 h21 h11
  have h23 : ¬ p false 3 5 := fun t => c18979 h h9 h0 h18 h21 t
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h25 : p true 3 5 := Classical.byContradiction (fun t => c17 h h23 t)
  exact c713 h h16 h7 h3 h2 h24 h25
theorem c19434 (_x21 : p false 5 6) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c19433 h t _x37 _x31)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c17144 h h0 h1 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h7 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h12 : ¬ p false 3 5 := fun t => c508 h h0 h2 h1 t _x21 h8
  have h13 : ¬ p false 2 5 := fun t => c18903 h h8 _x21 h2 h0 t
  have h14 : ¬ p false 3 6 := fun t => c512 h h0 h2 h1 t _x21 h11
  have h15 : ¬ p false 0 5 := fun t => c504 h t h2 h1 h3 h8 _x21
  have h16 : ¬ p false 0 6 := fun t => c502 h t h2 h1 h3 h11 _x21
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h20 : p true 0 6 := Classical.byContradiction (fun t => c6 h h16 t)
  have h21 : ¬ p true 1 2 := fun t => c315 h h20 h10 t _x31 h17 h18
  have h22 : ¬ p true 0 1 := fun t => c293 h h10 t _x31 h17 h18 h5
  have h23 : ¬ p true 0 4 := fun t => c713 h h19 t h6 h5 h18 h17
  have h24 : ¬ p true 4 5 := fun t => c639 h h20 h10 h6 t h17 h18
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c1303 h h22 h21 _x29 t h23 _x37 h24 h7)
  have h26 : ¬ p true 2 3 := fun t => c329 h h19 h10 t h18 h25 _x31
  have h27 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h26)
  have h28 : ¬ p false 1 6 := fun t => c18986 h h27 _x21 t h3 h11
  have h29 : ¬ p false 1 5 := fun t => c18890 h t h8 h27 _x21 h3
  exact c1886 h h15 h29 h13 h12 h16 h28 h4 h14
theorem c19435 (_x12 : p false 2 3) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c19433 h t _x37 _x31)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c17144 h h0 h1 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h7 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h12 : ¬ p false 3 6 := fun t => c19375 h h0 t _x12 h1 h8
  have h13 : ¬ p false 0 6 := fun t => c18963 h h8 h3 h2 _x12 t
  have h14 : ¬ p false 2 5 := fun t => c36 h h0 h2 h1 _x12 t h11
  have h15 : ¬ p false 0 5 := fun t => c18939 h _x12 h3 t h11 h2
  have h16 : ¬ p false 3 5 := fun t => c18899 h _x12 h0 h2 t h11
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h21 : ¬ p true 0 4 := fun t => c713 h h19 t h6 h5 h17 h20
  have h22 : ¬ p true 4 5 := fun t => c639 h h18 h10 h6 t h20 h17
  have h23 : ¬ p true 1 2 := fun t => c315 h h18 h10 t _x31 h20 h17
  have h24 : ¬ p true 0 1 := fun t => c293 h h10 t _x31 h20 h17 h5
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c1303 h h24 h23 _x29 t h21 _x37 h22 h7)
  have h26 : ¬ p true 0 3 := fun t => c341 h t h10 h5 h25 _x31 h20
  have h27 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h26)
  have h28 : ¬ p false 1 6 := fun t => c19001 h h8 h27 t h0 _x12
  have h29 : ¬ p false 1 5 := fun t => c19012 h t h27 _x12 h0 h11
  exact c1886 h h15 h29 h14 h16 h13 h28 h4 h12
theorem c19436 (_x32 : p true 1 6) (_x26 : p true 0 5) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x27 : p true 0 6) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h3 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h4 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p true 3 6 := fun t => c329 h _x26 h5 _x33 t _x32 _x31
  have h7 : ¬ p true 4 5 := fun t => c447 h _x27 h5 h2 t _x31 _x32
  have h8 : ¬ p true 3 5 := fun t => c327 h _x27 h5 _x33 t _x31 _x32
  have h9 : ¬ p true 0 3 := fun t => c361 h _x26 t _x33 h1 _x32 _x31
  exact c1649 h h9 _x29 h8 h6 _x25 _x30 h7 h3
theorem c19437 (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x5 : ¬ p false 0 5) (_x12 : ¬ p false 2 3) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h1 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h5 : ¬ p false 1 5 := fun t => c532 h _x3 _x1 t h4 h2 _x18
  have h6 : ¬ p false 2 4 := fun t => c19027 h h2 _x18 _x1 _x3 t
  exact c1520 h h3 _x12 h6 h0 _x5 h5 _x17 _x21
theorem c19438 (_x5 : ¬ p false 0 5) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x35 : p true 2 5) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : ¬ p false 5 6 := fun t => c19434 h t _x29 _x37 _x31
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p true 1 4 := fun t => c443 h _x27 h2 h0 t _x31 h4
  have h6 : ¬ p false 2 3 := fun t => c19435 h t _x29 _x37 _x31
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c19433 h t _x37 _x31)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c17144 h h8 h9 t)
  have h11 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h16 : ¬ p true 1 6 := fun t => c19436 h t h15 _x25 h5 _x27 h7 _x29 _x31
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p true 3 6 := fun t => c18732 h _x37 h13 _x27 h7 t _x29 h15 _x35 h16 _x25 _x31
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h20 : ¬ p false 3 5 := fun t => c540 h h8 h10 h17 h19 t h14
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c17 h h20 t)
  have h22 : ¬ p true 0 1 := fun t => c291 h _x27 t _x31 h21 h7 h12
  have h23 : ¬ p false 0 3 := fun t => c19437 h t h20 h19 _x5 h6 h3 h10 _x31
  have h24 : p true 0 3 := Classical.byContradiction (fun t => c3 h h23 t)
  have h25 : ¬ p true 1 2 := fun t => c355 h _x27 h24 h7 t _x31 h4
  have h26 : ¬ p true 4 5 := fun t => c695 h _x27 h24 h21 t h0 h12
  exact c1303 h h22 h25 _x29 h16 _x25 _x37 h26 h13
theorem c19439 (_x24 : p true 0 3) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x35 : p true 2 5) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c19435 h t _x29 _x37 _x31
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : ¬ p false 5 6 := fun t => c19434 h t _x29 _x37 _x31
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c19433 h t _x37 _x31)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c17144 h h10 h8 t)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c19438 h t _x25 _x27 _x35 _x29 _x37 _x31)
  have h13 : ¬ p false 3 6 := fun t => c510 h h12 h11 h8 t h7 h9
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : ¬ p true 0 1 := fun t => c297 h h3 t _x31 h5 h14 h1
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h17 : ¬ p true 1 2 := fun t => c355 h _x27 _x24 h1 t _x31 h5
  have h18 : ¬ p true 1 6 := fun t => c333 h _x24 h3 _x35 _x31 t h14
  have h19 : ¬ p true 4 5 := fun t => c671 h _x27 _x24 h1 h16 t h5
  exact c1303 h h15 h17 _x29 h18 _x25 _x37 h19 h6
theorem c19440 (_x25 : ¬ p true 0 4) (_x6 : ¬ p false 0 6) (_x14 : ¬ p false 2 5) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : ¬ p false 5 6 := fun t => c19434 h t _x29 _x37 _x31
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : ¬ p true 1 4 := fun t => c443 h h5 h2 h0 t _x31 h4
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : ¬ p false 2 3 := fun t => c19435 h t _x29 _x37 _x31
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c19433 h t _x37 _x31)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c17144 h h10 h11 t)
  have h13 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c19438 h t _x25 h5 h8 _x29 _x37 _x31)
  have h17 : ¬ p false 3 6 := fun t => c510 h h16 h12 h11 t h14 h15
  have h18 : ¬ p true 0 3 := fun t => c19439 h t _x25 h5 h8 _x29 _x37 _x31
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h20 : ¬ p false 2 4 := fun t => c18921 h h19 t h11 h15 h16
  have h21 : ¬ p false 1 6 := fun t => c18825 h h16 _x14 h3 h19 _x6 h7 t h11 _x31
  exact c1570 h h1 h9 h20 _x14 _x6 h21 h17 h3
theorem c19441 (_x6 : ¬ p false 0 6) (_x14 : ¬ p false 2 5) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p false 2 3 := fun t => c19435 h t _x29 _x37 _x31
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : ¬ p false 5 6 := fun t => c19434 h t _x29 _x37 _x31
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c19433 h t _x37 _x31)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c17144 h h5 h6 t)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c19440 h t _x6 _x14 _x29 _x37 _x31)
  have h13 : ¬ p true 3 5 := fun t => c707 h h11 h12 h9 h2 t h4
  have h14 : ¬ p true 1 6 := fun t => c479 h h11 h12 h9 h0 _x31 t
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c19423 h h13 t _x29 h4 h12 h8 _x31)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h18 : ¬ p false 3 6 := fun t => c540 h h5 h7 h17 t h15 h10
  have h19 : ¬ p true 3 6 := fun t => c709 h h16 h12 h9 h2 t h4
  exact c18 h h18 h19
theorem c19442 (_x25 : p true 0 4) (_x6 : p false 0 6) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c19433 h t _x37 _x31)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c17144 h h4 h0 t)
  have h6 : ¬ p false 3 5 := fun t => c506 h _x6 h5 h0 t h1 h3
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p false 2 3 := fun t => c19435 h t _x29 _x37 _x31
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : ¬ p false 5 6 := fun t => c19434 h t _x29 _x37 _x31
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h15 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : ¬ p true 1 4 := fun t => c465 h _x25 h16 h13 h11 _x31 t
  have h18 : ¬ p true 0 1 := fun t => c415 h _x25 t _x31 h11 h13 h14
  have h19 : ¬ p true 0 6 := fun t => c707 h t _x25 h14 h9 h7 h11
  have h20 : ¬ p true 0 3 := fun t => c697 h _x25 t h7 h11 h13 h14
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h23 : ¬ p false 2 4 := fun t => c18961 h h3 _x6 t h22 h0
  have h24 : ¬ p false 1 5 := fun t => c554 h _x6 h22 h0 t h1 h3
  have h25 : ¬ p false 3 6 := fun t => c16139 h h10 h21 h8 h23 _x6 t h6 h24 h15 h0 h12
  have h26 : p true 3 6 := Classical.byContradiction (fun t => c18 h h25 t)
  have h27 : ¬ p true 0 5 := fun t => c713 h t _x25 h14 h13 h26 h7
  have h28 : ¬ p true 4 5 := fun t => c633 h _x25 h16 h9 h26 h11 t
  exact c1043 h h18 h20 h27 h19 h17 _x37 h28 h2
theorem c19443 (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x27 : ¬ p true 0 6) (_x6 : p false 0 6) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c19435 h t _x29 _x37 _x31
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : ¬ p false 5 6 := fun t => c19434 h t _x29 _x37 _x31
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : ¬ p true 0 1 := fun t => c297 h h3 t _x31 h5 _x39 h1
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h9 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c19433 h t _x37 _x31)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c17144 h h11 h7 t)
  have h13 : ¬ p false 3 5 := fun t => c506 h _x6 h12 h7 t h8 h10
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h18 : ¬ p true 1 4 := fun t => c833 h _x31 t h17 h16 _x39 h14
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h21 : ¬ p false 1 6 := fun t => c620 h _x6 h20 h8 h19 h7 t
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h23 : ¬ p true 0 3 := fun t => c341 h t h3 h16 h22 _x31 h14
  have h24 : ¬ p true 4 5 := fun t => c859 h h22 _x31 t h17 h1 _x39
  exact c1043 h h6 h23 _x26 _x27 h18 _x37 h24 h9
theorem c19444 (_x3 : p false 0 3) (_x5 : ¬ p false 0 5) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) (_x12 : ¬ p false 2 3) (_x21 : ¬ p false 5 6) (_x8 : p false 1 3) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h1 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h5 : ¬ p false 2 4 := fun t => c18961 h h2 _x6 t _x3 _x8
  have h6 : ¬ p false 1 5 := fun t => c554 h _x6 _x3 _x8 t h4 h2
  exact c1520 h h3 _x12 h5 h0 _x5 h6 _x17 _x21
theorem c19445 (_x39 : p true 3 6) (_x27 : ¬ p true 0 6) (_x6 : p false 0 6) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c19442 h t _x6 _x29 _x37 _x31
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c19433 h t _x37 _x31)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c17144 h h5 h1 t)
  have h7 : ¬ p false 3 5 := fun t => c506 h _x6 h6 h1 t h2 h4
  have h8 : ¬ p false 2 3 := fun t => c19435 h t _x29 _x37 _x31
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : ¬ p false 5 6 := fun t => c19434 h t _x29 _x37 _x31
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h13 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h16 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h18 : ¬ p true 0 1 := fun t => c297 h h17 t _x31 h11 _x39 h9
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c19443 h t _x39 _x27 _x6 _x29 _x37 _x31)
  have h20 : ¬ p true 1 6 := fun t => c18171 h h19 h9 _x39 t h6 h5 h14 _x31
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h22 : ¬ p false 0 5 := fun t => c620 h _x6 t h2 h12 h1 h21
  have h23 : ¬ p false 0 3 := fun t => c19444 h t h22 h7 _x6 h8 h10 h1 _x31
  have h24 : p true 0 3 := Classical.byContradiction (fun t => c3 h h23 t)
  have h25 : ¬ p true 1 2 := fun t => c18161 h t _x39 h17 h24 h1 h21 h5 h12 h14 _x31
  have h26 : ¬ p true 4 5 := fun t => c699 h h19 h24 _x39 h14 h15 t
  exact c1303 h h18 h25 _x29 h20 h0 _x37 h26 h3
theorem c19446 (_x18 : p false 3 6) (_x6 : p false 0 6) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c19433 h t _x37 _x31)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c17144 h h4 h0 t)
  have h6 : ¬ p false 3 5 := fun t => c506 h _x6 h5 h0 t h1 h3
  have h7 : ¬ p false 2 3 := fun t => c19435 h t _x29 _x37 _x31
  have h8 : ¬ p false 5 6 := fun t => c19434 h t _x29 _x37 _x31
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h11 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h12 : ¬ p false 0 5 := fun t => c510 h t h5 h0 _x18 h3 h1
  have h13 : ¬ p false 2 4 := fun t => c18958 h h9 _x6 h5 t _x18
  have h14 : ¬ p false 1 5 := fun t => c602 h _x6 h4 h1 t h0 _x18
  exact c1520 h h11 h7 h13 h10 h12 h14 h6 h8
theorem c19447 (_x14 : ¬ p false 2 5) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c19435 h t _x29 _x37 _x31
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c19433 h t _x37 _x31)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c17144 h h2 h3 t)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c19441 h t _x14 _x29 _x37 _x31)
  have h13 : ¬ p false 3 5 := fun t => c506 h h12 h4 h3 t h10 h7
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : ¬ p true 0 4 := fun t => c19442 h t h12 _x29 _x37 _x31
  have h16 : ¬ p false 3 6 := fun t => c19446 h t h12 _x29 _x37 _x31
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c19445 h h17 t h12 _x29 _x37 _x31)
  have h19 : ¬ p true 1 6 := fun t => c327 h h18 h9 h1 h14 _x31 t
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c19438 h t h15 h18 h11 _x29 _x37 _x31)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  exact c620 h h12 h20 h10 h5 h3 h21
theorem c19448 (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c19433 h t _x37 _x31)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h3 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c17144 h h0 h8 t)
  have h10 : ¬ p false 5 6 := fun t => c19434 h t _x29 _x37 _x31
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p false 2 3 := fun t => c19435 h t _x29 _x37 _x31
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c19447 h t _x29 _x37 _x31)
  have h15 : ¬ p false 3 6 := fun t => c18956 h h4 t h8 h7 h14
  have h16 : ¬ p false 0 6 := fun t => c18892 h h4 t h14 h9 h7
  have h17 : ¬ p false 3 5 := fun t => c18995 h h0 h1 t h14 h9
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h19 : p true 0 6 := Classical.byContradiction (fun t => c6 h h16 t)
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h21 : ¬ p true 0 1 := fun t => c297 h h6 t _x31 h11 h18 h13
  have h22 : ¬ p true 1 6 := fun t => c327 h h19 h6 h13 h20 _x31 t
  have h23 : ¬ p true 0 4 := fun t => c707 h h19 t h2 h13 h20 h11
  have h24 : ¬ p true 1 2 := fun t => c315 h h19 h6 t _x31 h20 h18
  have h25 : ¬ p true 4 5 := fun t => c639 h h19 h6 h2 t h20 h18
  exact c1303 h h21 h24 _x29 h22 h23 _x37 h25 h3
theorem c19449 (_x14 : p false 2 5) (_x6 : ¬ p false 0 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c19448 h t _x37 _x31)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 h0)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c19433 h t _x37 _x31)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h10 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p false 1 6 := fun t => c18941 h h11 h4 _x14 t h5
  have h15 : ¬ p false 0 1 := fun t => c18995 h h5 h6 h1 _x14 t
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1 h h15 t)
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h15)
  have h19 : ¬ p true 4 5 := fun t => c447 h h2 h13 h9 t _x31 h16
  have h20 : ¬ p true 0 3 := fun t => c233 h h18 t h0 h16 h8 h9
  have h21 : ¬ p true 3 6 := fun t => c163 h h18 h17 h0 t h8 h9
  have h22 : ¬ p true 5 6 := fun t => c415 h h18 h17 _x31 t h8 h9
  have h23 : ¬ p true 2 5 := fun t => c479 h h2 h18 h9 t _x31 h16
  have h24 : ¬ p true 2 3 := fun t => c257 h h2 h18 h9 t h0 h16
  exact c1693 h h20 h24 _x37 h21 h3 h23 h19 h22
theorem c19450 (_x1 : ¬ p false 0 1) (_x6 : ¬ p false 0 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c19448 h t _x37 _x31)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p false 2 5 := fun t => c19449 h t _x6 _x37 _x31
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : ¬ p true 3 6 := fun t => c331 h h3 h1 h5 _x31 h2 t
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 h2)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c19433 h t _x37 _x31)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c16355 h h3 t h2 h11 h4 h9 _x1)
  exact c16932 h h8 _x31 _x6 h7 h10 h4 h12 h11 _x1
theorem c19451 (_x6 : ¬ p false 0 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c19448 h t _x37 _x31)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c19433 h t _x37 _x31)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h6 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 h0)
  have h13 : ¬ p false 2 5 := fun t => c19449 h t _x6 _x37 _x31
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h15 : ¬ p true 3 6 := fun t => c331 h h11 h9 h14 _x31 h0 t
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c19450 h t _x6 _x37 _x31)
  have h18 : ¬ p false 2 3 := fun t => c18939 h t h4 h2 h10 h17
  have h19 : ¬ p false 1 3 := fun t => c510 h h2 h17 t h16 h7 h10
  have h20 : ¬ p false 1 4 := fun t => c522 h h2 h17 t h7 h16 h12
  have h21 : ¬ p false 1 6 := fun t => c542 h h2 h17 t h7 h4 h12
  have h22 : ¬ p false 2 4 := fun t => c18931 h h4 h17 h12 t h2
  have h23 : ¬ p false 1 5 := fun t => c528 h h3 h17 t h12 h16 h7
  exact c1162 h h19 h20 h23 h21 h18 h22 h13 h5
theorem c19452 (_x1 : p false 0 1) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c19451 h t _x37 _x31)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c19448 h t _x37 _x31)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h6 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h11 : ¬ p false 2 3 := fun t => c18939 h t h4 h3 h10 _x1
  have h12 : ¬ p false 1 6 := fun t => c542 h h3 _x1 t h7 h4 _x17
  have h13 : ¬ p false 2 4 := fun t => c18931 h h4 _x1 _x17 t h3
  have h14 : ¬ p false 1 3 := fun t => c506 h h0 _x1 t _x17 h10 h7
  have h15 : ¬ p false 1 5 := fun t => c526 h h0 _x1 t _x17 h4 h7
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c1166 h h14 t h15 h12 h8 h11 h13 _x14)
  have h19 : ¬ p false 5 6 := fun t => c514 h h0 _x1 h18 h4 _x17 t
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h21 : ¬ p true 0 6 := fun t => c323 h t h9 h16 h1 _x31 h20
  have h22 : ¬ p true 4 5 := fun t => c791 h h17 h1 h16 h5 t h20
  exact c11779 h h22 h21 h1
theorem c19453 (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c19448 h t _x37 _x31)
  have h1 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c18112 h h0 t h3 h2 _x31)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c19451 h t _x37 _x31)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c19433 h t _x37 _x31)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h12 : ¬ p false 0 1 := fun t => c19452 h t _x17 _x14 _x37 _x31
  have h13 : ¬ p false 1 3 := fun t => c17144 h h6 t h12
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c16352 h h9 t h0 h1 _x14 h6 h12)
  have h15 : ¬ p false 1 6 := fun t => c598 h h5 h6 h7 _x17 h14 t
  have h16 : ¬ p false 2 3 := fun t => c19012 h h14 h4 t h6 h11
  have h17 : ¬ p false 1 4 := fun t => c570 h h5 h4 _x17 h14 t h9
  exact c1179 h h12 h13 h17 h15 h10 h16 _x14 h1
theorem c19454 (_x14 : ¬ p false 2 5) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c19448 h t _x37 _x31)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : ¬ p false 3 5 := fun t => c19453 h t _x14 _x37 _x31
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h10 t h0)
  have h13 : ¬ p true 0 1 := fun t => c279 h h12 t h0 h11 h9 h5
  have h14 : ¬ p true 3 6 := fun t => c331 h h12 h7 h9 _x31 h0 t
  have h15 : ¬ p true 1 6 := fun t => c335 h h12 h7 h9 h11 h0 t
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  exact c538 h h2 h16 h18 h17 h3 h8
theorem c19455 (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h2 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c19433 h t _x37 _x31)
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c19448 h t _x37 _x31)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h8
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c19451 h t _x37 _x31)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c19454 h t _x37 _x31)
  have h13 : ¬ p false 2 3 := fun t => c730 h h11 h10 h12 t h6 h3
  have h14 : ¬ p false 0 1 := fun t => c18892 h h3 h11 h12 t h5
  have h15 : ¬ p false 1 3 := fun t => c19000 h h6 h10 h7 h12 t
  have h16 : ¬ p false 1 6 := fun t => c18941 h h3 h10 h12 t h7
  have h17 : ¬ p false 1 4 := fun t => c18902 h h3 h11 h12 t h10
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h14)
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c1180 h h14 h15 h17 h16 h4 h13 t h0)
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h22 : ¬ p true 0 6 := fun t => c257 h t h19 h1 h18 h8 h21
  exact c11192 h h20 h22 h8
theorem c19456 (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x29 : p true 1 3) (_x31 : p true 1 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c19455 h t _x31)
  have h1 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h4 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h8 : ¬ p true 3 5 := fun t => c65 h h5 h6 _x31 t h0 h3
  have h9 : ¬ p true 0 6 := fun t => c159 h t h6 _x29 h0 h3 h2
  have h10 : ¬ p true 1 6 := fun t => c219 h h7 h5 h2 t _x29 h0
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h9 _x29)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  exact c19017 h h12 h13 h14 _x14 h11
theorem c19457 (_x14 : p false 2 5) (_x29 : p true 1 3) (_x31 : p true 1 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c19455 h t _x31)
  have h1 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h4 : ¬ p true 5 6 := fun t => c805 h _x31 _x29 h0 h3 h2 t
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c19456 h t _x14 _x29 _x31)
  have h12 : ¬ p false 0 4 := fun t => c18903 h h7 h5 h11 t _x14
  have h13 : ¬ p false 0 6 := fun t => c18892 h h7 t _x14 h11 h10
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h13 _x29)
  have h17 : ¬ p true 1 6 := fun t => c219 h h14 h9 h2 t _x29 h0
  have h18 : ¬ p true 2 5 := fun t => c99 h h14 h9 t _x31 _x29 h0
  have h19 : ¬ p true 1 2 := fun t => c259 h h15 h14 h0 _x29 t h2
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h21 : ¬ p false 2 3 := fun t => c19023 h h7 t h10 h16 h20
  have h22 : ¬ p false 0 3 := fun t => c544 h t h11 h20 h7 h10 h16
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h24 : p true 0 3 := Classical.byContradiction (fun t => c3 h h22 t)
  have h25 : ¬ p true 4 5 := fun t => c85 h h14 h9 h23 _x29 _x31 t
  exact c18489 h h2 h25 h4 h19 h18 h15 _x29 h0 h24 h14 h3
theorem c19458 (_x11 : p false 1 6) (_x29 : p true 1 3) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c19455 h t _x31)
  have h3 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h6 : ¬ p true 5 6 := fun t => c805 h _x31 _x29 h2 h5 h4 t
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p false 2 5 := fun t => c19457 h t _x29 _x31
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h14 : ¬ p true 0 4 := fun t => c99 h t h11 h13 _x31 _x29 h2
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h14 t)
  have h16 : ¬ p false 2 4 := fun t => c18906 h h1 h7 h9 t h15
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c18112 h _x29 t h13 h4 _x31)
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h20 : ¬ p false 3 4 := fun t => c548 h h18 h15 _x11 h7 h19 t
  have h21 : ¬ p false 3 5 := fun t => c544 h h18 h15 _x11 h1 h19 t
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c5967 h t h12 h17 h16 h3 h10 h19 h7 _x11 h20 h21)
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c13058 h t h16 _x29 h21)
  exact c520 h h18 h15 h23 h19 h7 h22
theorem c19459 (_x29 : p true 1 3) (_x31 : p true 1 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c19455 h t _x31)
  have h1 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h4 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p false 2 5 := fun t => c19457 h t _x29 _x31
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : ¬ p false 1 6 := fun t => c19458 h t _x29 _x31
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p true 0 6 := fun t => c215 h t h5 h3 h0 _x29 h9
  have h11 : ¬ p true 4 5 := fun t => c807 h h9 _x29 h0 t h7 h2
  exact c11779 h h11 h10 _x29
theorem c19460 (_x6 : p false 0 6) (_x11 : ¬ p false 1 6) (_x35 : p true 2 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c19455 h t _x31)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h2 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h5 : ¬ p true 3 5 := fun t => c857 h h4 _x31 t h0 h1 h3
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : ¬ p true 3 6 := fun t => c853 h h4 _x31 _x35 h1 h0 t
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p true 1 3 := fun t => c19459 h t _x31
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h15 : ¬ p false 0 1 := fun t => c506 h _x6 t h10 h6 h14 h12
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h h15 t)
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h15)
  have h18 : ¬ p true 2 3 := fun t => c59 h h17 h16 _x31 _x35 t h0
  have h19 : ¬ p true 0 3 := fun t => c61 h t h16 _x31 _x35 h1 h0
  have h20 : ¬ p true 5 6 := fun t => c415 h h17 h16 _x31 t h3 h1
  have h21 : ¬ p true 0 5 := fun t => c481 h t h17 h1 h3 h4 _x31
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h25 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  have h26 : ¬ p false 1 5 := fun t => c18954 h t h12 h14 h8 h22
  have h27 : ¬ p false 1 4 := fun t => c18919 h t h22 h23 h25 h14
  exact c13427 h h22 h27 _x11 h23 h24 h26 h15 h2 h14 h13 h12 _x6
theorem c19461 (_x11 : ¬ p false 1 6) (_x35 : p true 2 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 3 := fun t => c19459 h t _x31
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c19455 h t _x31)
  have h3 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h6 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h10 : ¬ p true 3 6 := fun t => c853 h h9 _x31 _x35 h5 h2 t
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 0 6 := fun t => c19460 h t _x11 _x35 _x31
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c17241 h h7 h3 h12 h1 t)
  have h15 : ¬ p true 0 4 := fun t => c479 h h13 t h5 _x35 _x31 h9
  have h16 : ¬ p false 0 5 := fun t => c510 h t h14 h1 h11 h7 h8
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h19 : ¬ p false 2 3 := fun t => c19375 h h17 h11 t h1 h7
  have h20 : ¬ p true 1 4 := fun t => c493 h h13 h18 _x31 t h5 h4
  have h21 : ¬ p true 2 3 := fun t => c19436 h h9 h18 h15 h20 h13 t h0 _x31
  exact c12 h h19 h21
theorem c19462 (_x32 : p true 1 6) (_x27 : p true 0 6) (_x35 : p true 2 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c19461 h t _x35 _x31)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c19455 h t _x31)
  have h2 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : ¬ p true 3 6 := fun t => c853 h _x32 _x31 _x35 h4 h1 t
  have h7 : ¬ p true 3 5 := fun t => c857 h _x32 _x31 t h1 h4 h3
  have h8 : ¬ p true 0 4 := fun t => c479 h _x27 t h4 _x35 _x31 _x32
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h8 t)
  exact c540 h h11 h12 h0 h9 h10 h5
theorem c19463 (_x18 : p false 3 6) (_x1 : p false 0 1) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 3 := fun t => c19459 h t _x31
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c19455 h t _x31)
  have h3 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h6 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h9 : ¬ p false 0 5 := fun t => c510 h t _x1 h1 _x18 h7 h8
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p true 3 5 := fun t => c737 h _x27 h10 t h2 h5 h4
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c540 h t _x1 _x11 _x18 h12 h8
  exact c19420 h h12 _x18 _x11 h1 _x1 h13 _x31
theorem c19464 (_x1 : p false 0 1) (_x27 : p true 0 6) (_x14 : ¬ p false 2 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 1 6 := fun t => c19462 h t _x27 h0 _x31
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c19461 h t h0 _x31)
  have h3 : ¬ p true 1 3 := fun t => c19459 h t _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c19455 h t _x31)
  have h6 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h9 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h14 : ¬ p false 3 6 := fun t => c19463 h t _x1 _x27 h2 _x31
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 0 5 := fun t => c733 h _x27 t h0 h8 h5 h15
  have h17 : ¬ p true 1 4 := fun t => c841 h _x31 t h5 h15 h7 h0
  have h18 : ¬ p true 4 5 := fun t => c651 h _x27 h12 h0 t h5 h15
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h20 : ¬ p false 0 3 := fun t => c558 h h19 t h4 h2 h10 h13
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h22 : ¬ p true 0 1 := fun t => c61 h h21 t _x31 h0 h8 h5
  have h23 : ¬ p true 5 6 := fun t => c683 h _x27 h21 h5 h8 h0 t
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h23)
  have h25 : p true 3 5 := Classical.byContradiction (fun t => c1343 h h22 h3 h17 h1 h16 t h18 h23)
  have h26 : ¬ p false 2 4 := fun t => c18906 h h10 h24 h19 t _x1
  have h27 : ¬ p false 3 4 := fun t => c504 h h19 _x1 h4 t h10 h24
  have h28 : ¬ p true 0 4 := fun t => c719 h _x27 t h5 h25 h0 h7
  have h29 : p false 3 5 := Classical.byContradiction (fun t => c1418 h h11 h26 _x14 h6 h20 h27 t h14)
  have h30 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h28)
  exact c606 h h19 h30 h10 h2 h4 h29
theorem c19465 (_x27 : p true 0 6) (_x14 : ¬ p false 2 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c19461 h t h0 _x31)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c19455 h t _x31)
  have h3 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h10 : ¬ p false 0 1 := fun t => c19464 h t _x27 _x14 _x31
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h10)
  have h13 : ¬ p true 3 5 := fun t => c16908 h t h8 _x27 h2 _x31 h4 h10
  have h14 : ¬ p true 2 3 := fun t => c59 h h12 h11 _x31 h0 t h2
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  exact c19023 h h6 h16 h9 h15 h1
theorem c19466 (_x1 : ¬ p false 0 1) (_x35 : p true 2 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c19461 h t _x35 _x31)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c19455 h t _x31)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h3 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h10 : ¬ p true 3 5 := fun t => c65 h h6 h8 _x31 t h1 h2
  have h11 : ¬ p true 2 3 := fun t => c59 h h9 h8 _x31 _x35 t h1
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  exact c19023 h h4 h13 h7 h12 h0
theorem c19467 (_x18 : ¬ p false 3 6) (_x21 : p false 5 6) (_x14 : ¬ p false 2 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 3 := fun t => c19459 h t _x31
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c19466 h t h2 _x31)
  have h4 : ¬ p true 0 6 := fun t => c19465 h t _x14 _x31
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h7 : ¬ p false 3 4 := fun t => c502 h h5 h3 h1 t h6 _x21
  have h8 : ¬ p false 2 4 := fun t => c18949 h h5 _x21 h3 h6 t
  have h9 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c506 h h5 h3 h1 t h6 h10
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c19461 h t h2 _x31)
  have h13 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h14 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c1418 h h14 h8 _x14 h13 t h7 h11 _x18)
  have h16 : ¬ p false 0 4 := fun t => c5967 h _x18 _x14 t h8 h13 h14 h6 _x21 h12 h7 h11
  have h17 : ¬ p false 0 5 := fun t => c558 h t h15 h1 h12 h10 h6
  have h18 : ¬ p false 1 5 := fun t => c554 h h5 h15 h1 t h6 h10
  have h19 : ¬ p false 1 4 := fun t => c550 h h5 h15 h1 t h6 _x21
  exact c1786 h h16 h19 h8 h7 h17 h18 _x14 h11
theorem c19468 (_x12 : p false 2 3) (_x21 : p false 5 6) (_x14 : ¬ p false 2 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 3 := fun t => c19459 h t _x31
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c19466 h t h3 _x31)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c19467 h t _x21 _x14 _x31)
  have h6 : ¬ p false 0 4 := fun t => c512 h t h4 h1 h5 _x21 h2
  have h7 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c510 h t h4 h1 h5 h8 h2
  have h10 : ¬ p true 0 6 := fun t => c19465 h t _x14 _x31
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h12 : ¬ p false 3 4 := fun t => c502 h h11 h4 h1 t h2 _x21
  have h13 : ¬ p false 2 4 := fun t => c18949 h h11 _x21 h4 h2 t
  have h14 : ¬ p false 3 5 := fun t => c506 h h11 h4 h1 t h2 h8
  have h15 : ¬ p false 1 4 := fun t => c18895 h h5 _x21 t h2 _x12
  have h16 : ¬ p false 1 5 := fun t => c18954 h t h8 h2 h5 _x12
  exact c1786 h h6 h15 h13 h12 h9 h16 _x14 h14
theorem c19469 (_x25 : p true 0 4) (_x14 : ¬ p false 2 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c19455 h t _x31)
  have h4 : ¬ p true 0 6 := fun t => c19465 h t _x14 _x31
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h7 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p true 1 3 := fun t => c19459 h t _x31
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c19466 h t h11 _x31)
  have h13 : ¬ p false 3 5 := fun t => c506 h h5 h12 h10 t h6 h8
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : ¬ p true 0 1 := fun t => c65 h h1 t _x31 h14 h3 h2
  have h16 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : ¬ p true 5 6 := fun t => c667 h _x25 h1 h17 t h14 h3
  have h19 : ¬ p true 1 2 := fun t => c79 h _x25 h1 t _x31 h14 h3
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c19467 h t h20 _x14 _x31)
  have h22 : ¬ p false 0 5 := fun t => c510 h t h12 h10 h21 h8 h6
  have h23 : p true 0 5 := Classical.byContradiction (fun t => c5 h h22 t)
  have h24 : ¬ p false 2 3 := fun t => c19468 h t h20 _x14 _x31
  have h25 : ¬ p true 3 6 := fun t => c713 h h23 _x25 h2 h17 t h14
  have h26 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  have h27 : p true 1 4 := Classical.byContradiction (fun t => c1408 h h15 h19 h9 t h4 h25 h7 h18)
  exact c87 h h23 h1 h26 h3 h27 _x31
theorem c19470 (_x18 : p false 3 6) (_x14 : ¬ p false 2 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c19469 h t _x14 _x31
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : ¬ p true 0 6 := fun t => c19465 h t _x14 _x31
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h5 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p true 1 3 := fun t => c19459 h t _x31
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c19466 h t h9 _x31)
  have h11 : ¬ p false 3 5 := fun t => c506 h h3 h10 h8 t h4 h6
  have h12 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h13 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h14 : ¬ p false 0 5 := fun t => c510 h t h10 h8 _x18 h6 h4
  have h15 : ¬ p false 5 6 := fun t => c512 h h1 h10 h8 _x18 t h4
  have h16 : ¬ p false 2 3 := fun t => c19375 h h1 _x18 t h8 h6
  have h17 : ¬ p false 1 5 := fun t => c602 h h3 h1 h4 t h8 _x18
  have h18 : ¬ p false 2 4 := fun t => c18965 h _x18 h3 h1 h8 t
  exact c1520 h h13 h16 h18 h12 h14 h17 h11 h15
theorem c19471 (_x14 : ¬ p false 2 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 3 := fun t => c19459 h t _x31
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c19455 h t _x31)
  have h3 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h6 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c19461 h t h11 _x31)
  have h13 : ¬ p true 0 6 := fun t => c19465 h t _x14 _x31
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h13)
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c19466 h t h11 _x31)
  have h16 : ¬ p false 3 5 := fun t => c506 h h14 h15 h1 t h10 h7
  have h17 : ¬ p false 3 6 := fun t => c19470 h t _x14 _x31
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : ¬ p false 5 6 := fun t => c19467 h h17 t _x14 _x31
  have h20 : ¬ p true 1 4 := fun t => c841 h _x31 t h2 h18 h4 h11
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h23 : ¬ p true 0 5 := fun t => c637 h t h9 h5 h2 h18 h21
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h23)
  have h25 : ¬ p false 0 3 := fun t => c558 h h24 t h1 h12 h7 h10
  exact c18813 h h24 h25 _x14 h16 h14 h22 h12 h1 _x31
theorem c19472 (_x11 : p false 1 6) (_x27 : p true 0 6) (_x42 : p true 5 6) (_x5 : p false 0 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : ¬ p true 1 4 := fun t => c443 h _x27 h2 h0 t _x31 _x42
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c19455 h t _x31)
  have h5 : ¬ p true 3 5 := fun t => c635 h _x27 h2 h0 h4 t _x42
  have h6 : ¬ p true 1 3 := fun t => c19459 h t _x31
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h9 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c19471 h t _x31)
  have h12 : ¬ p false 3 6 := fun t => c18956 h h10 t h7 h8 h11
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p true 0 5 := fun t => c637 h t h2 h0 h4 h13 _x42
  have h15 : ¬ p true 1 2 := fun t => c757 h _x31 t h0 h4 h13 _x42
  have h16 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : ¬ p false 0 4 := fun t => c18941 h h10 _x5 h11 _x11 t
  have h19 : ¬ p false 2 3 := fun t => c794 h _x11 h7 t h11 h8 h10
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h22 : ¬ p true 0 1 := fun t => c415 h h20 t _x31 _x42 h17 h0
  have h23 : ¬ p true 2 5 := fun t => c655 h h20 h2 t _x42 h13 h4
  have h24 : ¬ p true 4 5 := fun t => c623 h _x27 h2 h21 h4 t _x42
  exact c1361 h h22 h15 h6 h3 h14 h23 h5 h24
theorem c19473 (_x27 : p true 0 6) (_x42 : p true 5 6) (_x5 : p false 0 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c19455 h t _x31)
  have h1 : ¬ p true 1 3 := fun t => c19459 h t _x31
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c19471 h t _x31)
  have h7 : ¬ p false 3 6 := fun t => c18956 h h5 t h2 h3 h6
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h12 : ¬ p true 0 5 := fun t => c637 h t h10 h11 h0 h8 _x42
  have h13 : ¬ p true 1 2 := fun t => c757 h _x31 t h11 h0 h8 _x42
  have h14 : ¬ p true 3 5 := fun t => c635 h _x27 h10 h11 h0 t _x42
  have h15 : ¬ p true 1 4 := fun t => c443 h _x27 h10 h11 t _x31 _x42
  have h16 : ¬ p false 1 6 := fun t => c19472 h t _x27 _x42 _x5 _x31
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h18 : ¬ p true 2 5 := fun t => c19461 h h16 t _x31
  have h19 : ¬ p true 0 1 := fun t => c185 h h10 t h17 h8 h0 h11
  have h20 : ¬ p true 4 5 := fun t => c447 h _x27 h10 h11 t _x31 h17
  exact c1361 h h19 h13 h1 h15 h12 h18 h14 h20
theorem c19474 (_x42 : p true 5 6) (_x5 : p false 0 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 3 := fun t => c19459 h t _x31
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c19471 h t _x31)
  have h6 : ¬ p false 3 6 := fun t => c18956 h h4 t h1 h2 h5
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c19455 h t _x31)
  have h9 : ¬ p true 0 6 := fun t => c19473 h t _x42 _x5 _x31
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : ¬ p false 0 1 := fun t => c18892 h h4 h10 h5 t h2
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h11)
  exact c535 h h13 h12 _x31 _x42 h7 h8
theorem c19475 (_x6 : p false 0 6) (_x5 : p false 0 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 3 := fun t => c19459 h t _x31
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c19471 h t _x31)
  have h6 : ¬ p false 3 6 := fun t => c18956 h h4 t h1 h2 h5
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c19455 h t _x31)
  have h9 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p false 0 1 := fun t => c18892 h h4 _x6 h5 t h2
  have h14 : ¬ p false 1 4 := fun t => c18902 h h4 _x6 h5 t _x5
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  exact c173 h h12 h15 h16 h8 h7 h10
theorem c19476 (_x22 : p true 0 1) (_x5 : p false 0 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p true 5 6 := fun t => c19474 h t _x5 _x31
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c19471 h t _x31)
  have h5 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h6 : ¬ p true 1 3 := fun t => c19459 h t _x31
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p false 0 6 := fun t => c19475 h t _x5 _x31
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c17241 h h1 h5 h8 h7 t)
  have h10 : ¬ p false 0 4 := fun t => c18903 h h1 h3 h9 t h4
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h14 : ¬ p false 3 6 := fun t => c18956 h h1 t h7 h13 h4
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c19455 h t _x31)
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h19 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h21 : ¬ p true 3 5 := fun t => c65 h h20 _x22 _x31 t h16 h18
  have h22 : ¬ p true 1 6 := fun t => c185 h h20 _x22 t h15 h16 h18
  have h23 : ¬ p true 1 4 := fun t => c173 h h20 _x22 t h16 h15 h17
  have h24 : ¬ p true 1 2 := fun t => c151 h h11 _x22 t h17 h15 h16
  have h25 : ¬ p true 4 5 := fun t => c411 h h12 _x22 _x31 t h18 h17
  have h26 : p true 0 5 := Classical.byContradiction (fun t => c1338 h h24 h6 h23 h22 t h21 h25 h2)
  have h27 : p true 2 5 := Classical.byContradiction (fun t => c1337 h h24 h6 h23 h22 t h21 h25 h2)
  exact c733 h h12 h26 h27 h18 h16 h15
theorem c19477 (_x26 : p true 0 5) (_x30 : ¬ p true 1 4) (_x5 : p false 0 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 5 6 := fun t => c19474 h t _x5 _x31
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : ¬ p true 1 3 := fun t => c19459 h t _x31
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : ¬ p false 0 3 := fun t => c552 h _x5 t h3 h6 h5 h1
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c19471 h t _x31)
  have h10 : ¬ p false 2 3 := fun t => c796 h h6 h3 t h9 h1 h5
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h13 : ¬ p false 0 6 := fun t => c19475 h t _x5 _x31
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c17241 h h5 h12 h13 h3 t)
  have h15 : ¬ p false 0 4 := fun t => c18903 h h5 h1 h14 t h9
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h19 : ¬ p false 3 6 := fun t => c18956 h h5 t h3 h18 h9
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c19455 h t _x31)
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h23 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h24 : ¬ p true 1 6 := fun t => c481 h _x26 h16 h23 h22 t _x31
  have h25 : ¬ p true 1 2 := fun t => c141 h _x26 h16 h21 h11 t _x31
  exact c16740 h _x26 h0 _x30 h24 h8 h25 h23 h21 h22 h20 h2 h17
theorem c19478 (_x30 : ¬ p true 1 4) (_x5 : p false 0 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 1 := fun t => c19476 h t _x5 _x31
  have h1 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p true 5 6 := fun t => c19474 h t _x5 _x31
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c19471 h t _x31)
  have h6 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h7 : ¬ p true 1 3 := fun t => c19459 h t _x31
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : ¬ p false 0 6 := fun t => c19475 h t _x5 _x31
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c17241 h h2 h6 h9 h8 t)
  have h11 : ¬ p false 0 4 := fun t => c18903 h h2 h4 h10 t h5
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h15 : ¬ p false 3 6 := fun t => c18956 h h2 t h8 h14 h5
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c19455 h t _x31)
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h20 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h21 : p true 0 2 := Classical.byContradiction (fun t => c2 h h20 t)
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h23 : ¬ p false 2 3 := fun t => c796 h h22 h8 t h5 h4 h2
  have h24 : ¬ p false 0 3 := fun t => c552 h _x5 t h8 h22 h2 h4
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h23 t)
  have h26 : p true 0 3 := Classical.byContradiction (fun t => c3 h h24 t)
  have h27 : ¬ p true 0 5 := fun t => c19477 h t _x30 _x5 _x31
  have h28 : p true 2 5 := Classical.byContradiction (fun t => c18493 h h0 _x30 h13 h18 h25 h3 t h27 h7 h17 h26 h12 h19 _x31)
  have h29 : ¬ p true 1 6 := fun t => c853 h t _x31 h28 h19 h17 h16
  have h30 : ¬ p true 4 5 := fun t => c651 h h13 h21 h28 t h17 h16
  have h31 : ¬ p true 3 5 := fun t => c711 h h13 h12 h19 h28 t h16
  exact c1343 h h0 h7 _x30 h29 h27 h31 h30 h3
theorem c19479 (_x5 : p false 0 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 3 := fun t => c19459 h t _x31
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c19471 h t _x31)
  have h6 : ¬ p false 3 6 := fun t => c18956 h h4 t h1 h2 h5
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c19455 h t _x31)
  have h9 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h12 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p true 5 6 := fun t => c19474 h t _x5 _x31
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : ¬ p false 3 4 := fun t => c18978 h h4 h15 h1 t h5
  have h17 : ¬ p false 0 6 := fun t => c19475 h t _x5 _x31
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h17 t)
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c17241 h h4 h9 h17 h1 t)
  have h20 : ¬ p false 0 4 := fun t => c18903 h h4 h15 h19 t h5
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  have h22 : ¬ p true 0 1 := fun t => c19476 h t _x5 _x31
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c19478 h t _x5 _x31)
  have h24 : ¬ p true 3 5 := fun t => c833 h _x31 h23 h11 h10 h7 t
  have h25 : ¬ p true 2 5 := fun t => c841 h _x31 h23 h8 h7 h10 t
  have h26 : ¬ p true 0 5 := fun t => c493 h h18 t _x31 h23 h11 h10
  have h27 : ¬ p true 1 2 := fun t => c195 h h18 h13 t h23 h8 h7
  have h28 : p true 1 6 := Classical.byContradiction (fun t => c1355 h h22 h27 h0 t h26 h25 h24 h14)
  have h29 : ¬ p false 2 3 := fun t => c18846 h h6 h22 h16 h18 h26 h11 t h20 h28 h25 h24 h1 _x31
  have h30 : ¬ p true 2 3 := fun t => c209 h h21 h13 t h7 h28 h23
  exact c12 h h29 h30
theorem c19480 (_x30 : p true 1 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 5 := fun t => c19479 h t _x31
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : ¬ p true 1 3 := fun t => c19459 h t _x31
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h5 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c19471 h t _x31)
  have h8 : ¬ p false 3 6 := fun t => c18956 h h6 t h3 h4 h7
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c19455 h t _x31)
  have h11 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h14 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : ¬ p true 3 5 := fun t => c833 h _x31 _x30 h13 h12 h9 t
  have h17 : ¬ p true 0 1 := fun t => c173 h h15 t _x30 h10 h9 h12
  have h18 : ¬ p true 0 6 := fun t => c493 h t h1 _x31 _x30 h13 h12
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  have h20 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h17)
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h18)
  exact c506 h h21 h20 h3 h19 h4 h6
theorem c19481 (_x1 : ¬ p false 0 1) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 3 := fun t => c19459 h t _x31
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c19471 h t _x31)
  have h6 : ¬ p false 3 6 := fun t => c18956 h h4 t h1 h2 h5
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p false 0 5 := fun t => c19479 h t _x31
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c19455 h t _x31)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h14 : ¬ p true 5 6 := fun t => c637 h h11 h9 h13 h12 h7 t
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : ¬ p true 1 4 := fun t => c19480 h t _x31
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h18 : ¬ p false 2 3 := fun t => c796 h h17 h1 t h5 h15 h4
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h20 : ¬ p true 1 6 := fun t => c329 h h11 h9 h19 h7 t _x31
  have h21 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c15 h h21 t)
  have h23 : ¬ p true 4 5 := fun t => c659 h h11 h9 h22 h7 h12 t
  have h24 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h25 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h26 : ¬ p true 2 5 := fun t => c19466 h _x1 t _x31
  have h27 : ¬ p true 3 5 := fun t => c65 h h9 h24 _x31 t h12 h13
  have h28 : ¬ p true 1 2 := fun t => c151 h h25 h24 t h22 h7 h12
  exact c1337 h h28 h0 h16 h20 h26 h27 h23 h14
theorem c19482 (_x31 : p true 1 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h1 : ¬ p false 0 2 := fun t => c18769 h t _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : ¬ p true 4 6 := fun t => c19325 h t _x31
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c19395 h t _x31)
  have h6 : ¬ p false 2 6 := fun t => c19418 h t _x31
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c19455 h t _x31)
  have h9 : ¬ p true 1 3 := fun t => c19459 h t _x31
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c19471 h t _x31)
  have h12 : ¬ p false 3 6 := fun t => c18956 h h4 t h10 h0 h11
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p false 0 5 := fun t => c19479 h t _x31
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c637 h h15 h2 h5 h8 h13 t
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p true 1 4 := fun t => c19480 h t _x31
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h20 : ¬ p false 2 3 := fun t => c796 h h19 h10 t h11 h17 h4
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h22 : ¬ p true 1 6 := fun t => c329 h h15 h2 h21 h13 t _x31
  have h23 : p false 0 1 := Classical.byContradiction (fun t => c19481 h t _x31)
  have h24 : ¬ p false 0 4 := fun t => c18903 h h4 h17 h23 t h11
  have h25 : ¬ p false 0 6 := fun t => c18892 h h4 t h11 h23 h0
  have h26 : p true 0 4 := Classical.byContradiction (fun t => c4 h h24 t)
  have h27 : p true 0 6 := Classical.byContradiction (fun t => c6 h h25 t)
  have h28 : ¬ p true 2 5 := fun t => c721 h h15 h26 h8 h13 h7 t
  have h29 : ¬ p true 1 2 := fun t => c141 h h15 h26 h8 h21 t _x31
  exact c17237 h h16 h28 h26 h21 h29 h22 h18 h9 h5 h13 h2 h7 h27
theorem c19483 (_x10 : ¬ p false 1 5) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  exact c10 h _x10 h0
theorem c19484 (_x24 : p true 0 3) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : p true 0 6) (_x38 : ¬ p true 3 5) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 0 5 := fun t => c17029 h t _x32 _x29 _x34 _x30 _x23 _x28 _x37 _x39 _x27 _x24 _x36
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c19250 h _x28 _x29 h0 _x24 _x39 _x30 _x34 _x32 t _x38 _x23)
  have h2 : ¬ p true 4 5 := fun t => c651 h _x27 _x23 h1 t _x37 _x39
  have h3 : ¬ p true 5 6 := fun t => c683 h _x27 _x24 _x37 _x34 h1 t
  exact c1338 h _x28 _x29 _x30 _x32 h0 _x38 h2 h3
theorem c19485 (_x1 : p false 0 1) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x6 : ¬ p false 0 6) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x11 : p false 1 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 4 := fun t => c572 h t _x3 _x17 h0 _x11 _x20
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : ¬ p false 5 6 := fun t => c524 h _x3 _x1 _x9 _x20 t _x17
  have h4 : ¬ p false 4 5 := fun t => c544 h _x3 _x1 _x11 _x20 t _x17
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h7 : ¬ p true 0 5 := fun t => c637 h t _x23 _x34 _x37 _x39 h5
  have h8 : ¬ p true 2 5 := fun t => c651 h h2 _x23 t h6 _x37 _x39
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h11 : ¬ p false 2 6 := fun t => c402 h h9 _x1 _x9 _x20 t h10
  have h12 : ¬ p false 2 4 := fun t => c110 h h9 _x3 _x8 _x9 t h10
  exact c17346 h h9 _x3 _x11 h12 _x9 h3 h4 h10 h11 _x6 h1
theorem c19486 (_x6 : ¬ p false 0 6) (_x20 : p false 4 6) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : ¬ p true 1 6 := fun t => c185 h _x23 _x22 t _x39 _x37 _x34
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : ¬ p true 1 3 := fun t => c159 h h5 _x22 t _x37 _x34 _x36
  have h7 : ¬ p true 1 2 := fun t => c147 h h5 _x22 t _x34 _x37 _x39
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h9 : ¬ p true 0 3 := fun t => c19484 h t h7 h6 h5 _x38 h2 _x23 _x34 _x36 _x30 _x39 _x37
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c572 h t h10 h1 h0 h3 _x20
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p false 0 1 := fun t => c19485 h t h10 h8 _x6 _x20 h1 h3 _x23 _x34 h4 _x39 _x37
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c17241 h _x20 t _x6 h8 h13)
  have h15 : ¬ p false 2 3 := fun t => c846 h h0 h4 _x20 h14 t h1
  have h16 : ¬ p false 4 5 := fun t => c19024 h _x20 h14 h1 t h8
  have h17 : ¬ p false 2 5 := fun t => c812 h h4 h8 h1 t h14 _x20
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  exact c723 h h5 h12 h19 h20 h18 _x39
theorem c19487 (_x29 : ¬ p true 1 3) (_x20 : p false 4 6) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c19486 h t _x20 _x38 _x23 _x22 _x34 _x36 _x30 _x39 _x37)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : ¬ p true 1 6 := fun t => c185 h _x23 _x22 t _x39 _x37 _x34
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p false 0 5 := fun t => c614 h h0 t h1 h5 h4 _x20
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p true 4 5 := fun t => c659 h h7 _x23 _x36 _x39 _x37 t
  have h9 : ¬ p true 5 6 := fun t => c637 h h7 _x23 _x34 _x37 _x39 t
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h11 : ¬ p false 0 4 := fun t => c604 h h0 t h10 h1 h5 h3
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p true 1 2 := fun t => c151 h h12 _x22 t _x36 _x39 _x37
  have h14 : ¬ p true 2 5 := fun t => c721 h h7 h12 _x37 _x39 _x36 t
  exact c1337 h h13 _x29 _x30 h2 h14 _x38 h8 h9
theorem c19488 (_x20 : p false 4 6) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c19486 h t _x20 _x38 _x23 _x22 _x34 _x36 _x30 _x39 _x37)
  have h4 : ¬ p false 0 3 := fun t => c570 h h3 t h1 h0 h2 _x20
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c19487 h t _x20 _x38 _x23 _x22 _x34 _x36 _x30 _x39 _x37)
  have h6 : ¬ p true 0 6 := fun t => c159 h t _x22 h5 _x37 _x34 _x36
  exact c11931 h h4 h6 h5
theorem c19489 (_x35 : ¬ p true 2 5) (_x28 : ¬ p true 1 2) (_x24 : p true 0 3) (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c19250 h _x28 _x29 t _x24 _x39 _x30 _x34 _x32 _x35 _x38 _x23)
  have h1 : ¬ p true 4 5 := fun t => c659 h h0 _x23 _x36 _x39 _x37 t
  have h2 : ¬ p true 5 6 := fun t => c637 h h0 _x23 _x34 _x37 _x39 t
  exact c1337 h _x28 _x29 _x30 _x32 _x35 _x38 h1 h2
theorem c19490 (_x24 : p true 0 3) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 4 6 := fun t => c19488 h t _x38 _x23 _x22 _x34 _x36 _x30 _x39 _x37
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h2 : ¬ p true 1 3 := fun t => c161 h _x23 _x22 t _x37 h1 _x36
  have h3 : ¬ p true 1 6 := fun t => c185 h _x23 _x22 t _x39 _x37 _x34
  have h4 : ¬ p true 1 2 := fun t => c153 h _x24 _x22 t _x36 h1 _x37
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c19489 h t h4 _x24 h2 _x38 h3 _x23 _x34 _x36 _x30 _x39 _x37)
  have h6 : ¬ p true 5 6 := fun t => c657 h _x24 _x23 h5 t h1 _x37
  have h7 : ¬ p true 4 5 := fun t => c653 h _x24 _x23 h5 t h1 _x39
  have h8 : ¬ p true 0 5 := fun t => c703 h t _x24 _x39 h1 _x34 h5
  exact c1338 h h4 h2 _x30 h3 h8 _x38 h7 h6
theorem c19491 (_x6 : p false 0 6) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x20 : ¬ p false 4 6) (_x17 : p false 3 5) (_x11 : p false 1 6) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 4 5 := fun t => c574 h _x6 _x3 _x17 t _x9 _x11
  have h2 : ¬ p false 2 5 := fun t => c19017 h _x6 _x3 _x11 t _x17
  have h3 : ¬ p false 2 6 := fun t => c19016 h h0 _x6 _x17 _x3 t
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h6 : ¬ p false 0 4 := fun t => c16341 h _x17 _x39 h4 _x3 _x20 _x6 _x11 h0 _x8 h3 h2 t
  have h7 : ¬ p true 0 5 := fun t => c659 h t _x23 _x36 _x39 _x37 h4
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h10 : ¬ p true 5 6 := fun t => c655 h h8 _x23 h5 t _x39 _x37
  have h11 : ¬ p false 3 4 := fun t => c616 h _x6 h9 _x17 t _x9 _x11
  have h12 : ¬ p false 2 3 := fun t => c18887 h _x6 t _x11 h9 _x17
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c1468 h t h12 h2 h3 h6 h11 h1 _x20)
  exact c18976 h h13 _x6 _x17 h14 _x8
theorem c19492 (_x35 : p true 2 5) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p true 1 6 := fun t => c185 h _x23 _x22 t _x39 _x37 _x34
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h5 : ¬ p false 4 6 := fun t => c19488 h t _x38 _x23 _x22 _x34 _x36 _x30 _x39 _x37
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : ¬ p true 1 3 := fun t => c161 h _x23 _x22 t _x37 h6 _x36
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : ¬ p true 0 3 := fun t => c19490 h t _x38 _x23 _x22 _x34 _x36 _x30 _x39 _x37
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p false 0 6 := fun t => c19491 h t h10 h8 h5 h4 h3 _x23 _x36 h1 _x39 _x37
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h13 : ¬ p true 1 2 := fun t => c147 h h12 _x22 t _x34 _x37 _x39
  have h14 : ¬ p true 4 5 := fun t => c651 h h12 _x23 _x35 t _x37 _x39
  have h15 : ¬ p true 0 5 := fun t => c733 h h12 t _x35 _x34 _x37 _x39
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c1338 h h13 h7 _x30 h2 h15 _x38 h14 t)
  have h19 : ¬ p false 2 4 := fun t => c18921 h h10 t h8 h16 h17
  have h20 : ¬ p true 0 4 := fun t => c655 h t _x23 _x35 h18 _x39 _x37
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h20)
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c16314 h h4 h9 h5 h2 h19 h12 h3 h0 h13 h7 _x36 t h20 _x22)
  exact c19010 h h10 h21 h8 h22 h16
theorem c19493 (_x40 : ¬ p true 4 5) (_x35 : ¬ p true 2 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c1341 h _x28 _x29 _x30 _x32 t _x35 _x38 _x40)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c1337 h _x28 _x29 _x30 _x32 _x35 _x38 _x40 t)
  exact c637 h h0 _x23 _x34 _x37 _x39 h1
theorem c19494 (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 6 := fun t => c185 h _x23 _x22 t _x39 _x37 _x34
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h4 : ¬ p false 4 6 := fun t => c19488 h t _x38 _x23 _x22 _x34 _x36 _x30 _x39 _x37
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : ¬ p true 1 3 := fun t => c161 h _x23 _x22 t _x37 h5 _x36
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p true 0 3 := fun t => c19490 h t _x38 _x23 _x22 _x34 _x36 _x30 _x39 _x37
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : ¬ p false 0 6 := fun t => c19491 h t h9 h7 h4 h3 h1 _x23 _x36 h2 _x39 _x37
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h12 : ¬ p true 1 2 := fun t => c147 h h11 _x22 t _x34 _x37 _x39
  have h13 : ¬ p true 2 5 := fun t => c19492 h t _x38 _x23 _x22 _x34 _x36 _x30 _x39 _x37
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h15 : ¬ p false 0 4 := fun t => c19006 h h9 t h2 h14 h3
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19493 h t h13 h12 h6 _x38 h0 _x23 _x34 _x30 _x39 _x37)
  have h17 : ¬ p true 0 5 := fun t => c659 h t _x23 _x36 _x39 _x37 h16
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c1340 h h12 h6 _x30 h0 h17 h13 _x38 t)
  have h20 : ¬ p false 2 4 := fun t => c110 h h18 h9 h7 h2 t h14
  have h21 : ¬ p false 2 6 := fun t => c352 h h18 h9 h7 h1 t h14
  have h22 : ¬ p true 2 3 := fun t => c623 h h11 _x23 t _x37 h16 h19
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h22)
  have h24 : ¬ p false 4 5 := fun t => c18919 h h2 h23 h9 h18 t
  have h25 : ¬ p false 5 6 := fun t => c18920 h t h9 h1 h23 h18
  exact c17346 h h18 h9 h1 h20 h2 h25 h24 h14 h21 h10 h15
theorem c19495 (_x40 : p true 4 5) (_x14 : p false 2 5) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : ¬ p true 0 6 := fun t => c639 h t _x23 _x34 _x40 _x38 _x39
  have h3 : ¬ p true 0 4 := fun t => c661 h t _x23 _x36 _x39 _x38 _x40
  have h4 : ¬ p true 0 5 := fun t => c659 h t _x23 _x36 _x39 _x37 _x40
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c887 h t h3 h4 h2 _x29 _x30 h0 _x32)
  have h8 : ¬ p false 4 6 := fun t => c18941 h t h6 _x14 h1 h5
  have h9 : ¬ p true 4 6 := fun t => c665 h h7 _x23 _x36 t _x40 _x38
  exact c20 h h8 h9
theorem c19496 (_x25 : p true 0 4) (_x26 : ¬ p true 0 5) (_x40 : ¬ p true 4 5) (_x35 : ¬ p true 2 5) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 5 6 := fun t => c667 h _x25 _x23 _x36 t _x38 _x37
  have h1 : ¬ p true 1 2 := fun t => c151 h _x25 _x22 t _x36 _x39 _x37
  exact c1339 h h1 _x29 _x30 _x32 _x26 _x35 _x40 h0
theorem c19497 (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x29 : ¬ p true 1 3) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 6 := fun t => c185 h _x23 _x22 t _x39 _x37 _x34
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c19494 h t _x23 _x22 _x34 _x36 _x30 _x39 _x37)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : ¬ p true 4 5 := fun t => c19495 h t h2 _x29 h1 h0 _x23 _x34 _x36 _x30 _x39 _x37
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h8 : ¬ p true 0 4 := fun t => c19496 h t _x26 h3 _x35 _x29 h1 h0 _x23 _x22 _x36 _x30 _x39 _x37
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : ¬ p false 2 3 := fun t => c18831 h h8 h2 t h5 h4
  have h11 : ¬ p false 4 6 := fun t => c18941 h t h7 h2 h6 h9
  have h12 : ¬ p false 0 6 := fun t => c18950 h t h9 h6 h2 h4
  have h13 : ¬ p false 0 3 := fun t => c19010 h t h9 h5 h2 h4
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h18 : ¬ p true 1 2 := fun t => c143 h h16 _x22 t h14 _x37 h15
  exact c18823 h _x34 h18 _x36 _x26 h17 h12 _x30 h9 h0 h1 h5 h15 _x23
theorem c19498 (_x35 : ¬ p true 2 5) (_x29 : ¬ p true 1 3) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c19494 h t _x23 _x22 _x34 _x36 _x30 _x39 _x37)
  have h1 : ¬ p true 1 6 := fun t => c185 h _x23 _x22 t _x39 _x37 _x34
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : ¬ p true 4 5 := fun t => c19495 h t h2 _x29 h0 h1 _x23 _x34 _x36 _x30 _x39 _x37
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c19497 h t _x35 _x29 _x23 _x22 _x34 _x36 _x30 _x39 _x37)
  have h6 : ¬ p true 4 6 := fun t => c643 h h5 _x23 _x34 t _x39 h0
  have h7 : ¬ p true 0 6 := fun t => c737 h t h5 h0 _x37 _x34 _x36
  have h8 : ¬ p true 0 4 := fun t => c713 h h5 t _x34 _x36 _x39 h0
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h8 t)
  exact c18892 h h9 h10 h2 h11 h4
theorem c19499 (_x26 : p true 0 5) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x8 : p false 1 3) (_x38 : p true 3 5) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 4 6 := fun t => c643 h _x26 _x23 _x34 t _x39 _x38
  have h2 : ¬ p true 5 6 := fun t => c637 h _x26 _x23 _x34 _x37 _x39 t
  have h3 : ¬ p true 0 4 := fun t => c721 h _x26 t _x37 _x39 _x36 _x35
  have h4 : ¬ p true 0 6 := fun t => c733 h t _x26 _x35 _x34 _x37 _x39
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h3 t)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h10 : ¬ p false 0 3 := fun t => c554 h h9 t _x8 h0 _x19 h5
  have h11 : ¬ p false 2 6 := fun t => c18973 h h6 t _x19 h7 h8
  have h12 : ¬ p false 3 6 := fun t => c512 h h7 h8 _x8 t h6 _x19
  have h13 : ¬ p false 2 4 := fun t => c18970 h h0 h6 h7 t h9
  have h14 : ¬ p false 3 4 := fun t => c594 h h9 h7 t _x8 h0 h6
  have h15 : ¬ p false 3 5 := fun t => c586 h h9 h7 _x9 _x8 t h6
  have h16 : ¬ p false 2 5 := fun t => c18903 h h5 h6 h8 h7 t
  exact c2661 h h11 _x9 h6 h14 h16 h12 h15 h9 _x19 h13 h10
end A5.SevenCert
