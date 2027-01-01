import A5Seven063
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c14015 (_x1 : ¬ p false 0 1) (_x33 : ¬ p true 2 3) (_x11 : ¬ p false 1 6) (_x24 : p true 0 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c14010 h t _x33 _x11 _x24 _x10 _x37 _x29 _x7)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c13997 h t _x33 _x11 _x24 _x10 _x37 _x29 _x7)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h9 : ¬ p true 4 5 := fun t => c14011 h t h0 h2 _x33 h1 _x24 h8 h7 h6 h4 _x37 _x29 h3
  have h10 : ¬ p true 0 5 := fun t => c13944 h _x33 h9 h2 h0 h1 t _x10 _x37 _x29 _x7
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h12 : ¬ p true 3 5 := fun t => c363 h h4 _x24 t h7 h3 h6
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h17 : ¬ p true 3 6 := fun t => c14013 h t _x1 h0 h2 h11 _x11 h13 _x24 h8 _x10 h5 h14 h15 _x7
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h19 : ¬ p false 0 4 := fun t => c14014 h t h17 h16 h10 h9 h0 h2 _x33 h8 h7 h4 _x37 _x29
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h21 : ¬ p true 2 5 := fun t => c409 h h20 h16 h7 t h6 h2
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c1688 h _x29 _x33 _x37 h17 h10 h21 h9 t)
  have h23 : ¬ p true 0 2 := fun t => c437 h h20 t h3 h7 h22 h2
  have h24 : ¬ p true 2 4 := fun t => c475 h h4 h20 t h3 h7 h22
  have h25 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h23)
  have h26 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h24)
  exact c636 h h8 h25 h26 h14 h18 h0
theorem c14016 (_x39 : p true 3 6) (_x1 : p false 0 1) (_x26 : ¬ p true 0 5) (_x19 : p false 4 5) (_x41 : p true 4 6) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x24 : p true 0 3) (_x5 : p false 0 5) (_x31 : p true 1 5) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : ¬ p false 2 4 := fun t => c34 h _x5 _x1 h0 h1 t _x19
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : ¬ p true 0 4 := fun t => c13699 h t _x39 _x31 _x5 _x24 _x1 _x32 _x27 h4 h0 _x28
  have h6 : ¬ p true 0 1 := fun t => c149 h _x24 t _x28 h3 _x41 _x39
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c1011 h h6 t h5 _x26 _x29 _x33 _x37 _x38)
  have h9 : ¬ p false 2 5 := fun t => c36 h h7 _x1 h0 h1 t _x19
  have h10 : ¬ p true 2 5 := fun t => c333 h _x24 h8 t _x31 _x32 _x39
  exact c14 h h9 h10
theorem c14017 (_x33 : ¬ p true 2 3) (_x11 : ¬ p false 1 6) (_x24 : p true 0 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 3 5 := fun t => c363 h h1 _x24 t h2 h5 h4
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c13997 h t _x33 _x11 _x24 _x10 _x37 _x29 _x7)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c14010 h t _x33 _x11 _x24 _x10 _x37 _x29 _x7)
  have h12 : ¬ p true 4 5 := fun t => c14011 h t h11 h10 _x33 h0 _x24 h7 h2 h4 h1 _x37 _x29 h5
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p true 0 5 := fun t => c13944 h _x33 h12 h10 h11 h0 t _x10 _x37 _x29 _x7
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c14015 h t _x33 _x11 _x24 _x10 _x37 _x29 _x7)
  have h16 : ¬ p false 2 4 := fun t => c34 h h7 h15 h8 h9 t h13
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h18 : ¬ p true 3 6 := fun t => c14016 h t h15 h14 h13 h10 _x33 h0 h6 _x24 h7 h2 h1 _x37 _x29 h5
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h20 : ¬ p false 0 4 := fun t => c512 h t h15 h8 h19 h11 h13
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  have h22 : ¬ p true 5 6 := fun t => c475 h h1 h21 h17 h5 h2 t
  have h23 : ¬ p true 2 5 := fun t => c479 h h1 h21 h17 t h2 h0
  exact c1688 h _x29 _x33 _x37 h18 h14 h23 h12 h22
theorem c14018 (_x30 : p true 1 4) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x26 : ¬ p true 0 5) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) : False := by
  have h0 : ¬ p true 0 4 := fun t => c241 h t _x24 _x33 _x36 _x32 _x30
  have h1 : ¬ p true 2 4 := fun t => c239 h _x27 _x24 _x33 t _x30 _x32
  exact c1793 h h0 h1 _x37 _x41 _x26 _x35 _x38 _x42
theorem c14019 (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x26 : ¬ p true 0 5) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x24 : p true 0 3) (_x5 : p false 0 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h6 : ¬ p false 0 1 := fun t => c504 h _x5 t _x8 h4 h5 h0
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h8 : ¬ p true 1 4 := fun t => c14018 h t _x41 _x42 _x35 _x26 _x33 _x32 _x38 _x24 h3 _x27 _x37
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c1788 h h8 t _x37 _x41 _x26 _x35 _x38 _x42)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c1798 h t h8 _x37 _x41 _x26 _x35 _x38 _x42)
  have h12 : ¬ p false 0 3 := fun t => c552 h _x5 t _x8 h9 h5 h0
  have h13 : ¬ p false 2 3 := fun t => c796 h h9 _x8 t h1 h0 h5
  have h14 : ¬ p false 0 6 := fun t => c614 h t _x5 h2 _x8 h9 h5
  have h15 : ¬ p true 3 6 := fun t => c183 h h11 h7 _x32 t _x33 h10
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : ¬ p false 0 4 := fun t => c588 h _x5 t h9 _x8 h16 h0
  have h18 : ¬ p false 2 4 := fun t => c824 h h9 _x8 h16 h0 h1 t
  exact c930 h h6 h12 h17 h14 _x7 h13 h18 _x15
theorem c14020 (_x11 : ¬ p false 1 6) (_x24 : p true 0 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 3 5 := fun t => c363 h h0 _x24 t h1 h4 h3
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c14017 h t _x11 _x24 _x10 _x37 _x29 _x7)
  have h12 : ¬ p true 0 5 := fun t => c361 h t _x24 h11 h3 h10 h1
  have h13 : ¬ p true 2 5 := fun t => c359 h h0 _x24 h11 t h1 h10
  have h14 : ¬ p true 5 6 := fun t => c355 h h0 _x24 h11 h4 h1 t
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c14019 h t h14 h13 h12 h11 h10 h5 _x24 h7 h2 h0 _x37 h9 _x7)
  have h18 : ¬ p true 0 4 := fun t => c237 h t _x24 h11 h4 h10 h17
  have h19 : ¬ p true 1 4 := fun t => c235 h h0 _x24 h11 h4 t h17
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c1808 h h18 h19 t _x37 h12 h13 h5 h14)
  have h23 : ¬ p false 2 3 := fun t => c132 h h7 h20 h21 h9 t h15
  have h24 : ¬ p false 3 6 := fun t => c588 h h7 h20 h21 h9 t h16
  have h25 : ¬ p false 0 2 := fun t => c102 h h20 t h15 h6 h9 h21
  have h26 : ¬ p false 0 6 := fun t => c586 h t h20 h21 h9 h6 h16
  have h27 : ¬ p true 0 1 := fun t => c187 h _x24 t h10 h17 h22 h11
  have h28 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h27)
  have h29 : ¬ p false 4 6 := fun t => c504 h h7 h28 h9 h8 t h16
  have h30 : ¬ p false 2 4 := fun t => c38 h h7 h28 h9 h8 t h15
  exact c1586 h h25 _x7 h23 h30 h26 _x11 h24 h29
theorem c14021 (_x41 : ¬ p true 4 6) (_x33 : ¬ p true 2 3) (_x24 : p true 0 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c14020 h t _x24 _x10 _x37 _x29 _x7)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 3 5 := fun t => c363 h h2 _x24 t h3 h6 h5
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h13 : ¬ p false 0 1 := fun t => c542 h h9 t h1 h12 h10 h8
  have h14 : ¬ p false 0 4 := fun t => c606 h h9 t h12 h1 h11 h8
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h16 : ¬ p true 4 5 := fun t => c483 h h2 h15 t h3 h6 h5
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h18 : ¬ p false 0 6 := fun t => c620 h t h9 h17 h10 h11 h1
  have h19 : ¬ p false 0 3 := fun t => c558 h h9 t h11 h1 h12 h17
  have h20 : ¬ p false 2 5 := fun t => c794 h h1 h11 h0 t h17 h12
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c13991 h h18 h13 t h16 _x41 _x33 _x24 _x10 _x37 _x29 _x7)
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c928 h h13 h19 h14 h18 _x7 t h20 h4)
  exact c790 h h1 h11 h0 h22 h17 h21
theorem c14022 (_x39 : p true 3 6) (_x1 : p false 0 1) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x24 : p true 0 3) (_x5 : p false 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 0 5 := fun t => c369 h t _x24 _x39 _x36 _x28 _x31
  have h3 : ¬ p true 0 2 := fun t => c317 h _x24 t _x28 _x31 _x42 _x39
  have h4 : ¬ p true 4 5 := fun t => c14007 h _x39 h3 _x25 t _x41 _x33 _x38 _x24 _x31 _x36 _x37 _x29 _x28
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1011 h t h3 _x25 h2 _x29 _x33 _x37 _x38)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h7 : ¬ p true 2 4 := fun t => c149 h _x24 h5 _x28 t _x41 _x39
  have h8 : ¬ p false 2 4 := fun t => c34 h _x5 _x1 h1 h0 t h6
  exact c13 h h8 h7
theorem c14023 (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x33 : ¬ p true 2 3) (_x24 : p true 0 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c14021 h t _x33 _x24 _x10 _x37 _x29 _x7)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c14020 h t _x24 _x10 _x37 _x29 _x7)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 3 5 := fun t => c363 h h4 _x24 t h5 h8 h7
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h15 : ¬ p false 4 6 := fun t => c606 h h11 h14 t h3 h13 h10
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c14003 h h14 h15 t _x21 h1 _x33 _x24 _x10 _x37 _x29 _x7)
  have h17 : ¬ p true 3 6 := fun t => c14022 h t h16 _x25 h0 h1 _x33 h9 _x24 h11 h5 h7 _x37 _x29 h8
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h19 : ¬ p false 4 5 := fun t => c538 h h11 h16 h3 h18 h12 t
  have h20 : ¬ p false 2 4 := fun t => c182 h h14 h16 h3 h18 h2 t
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c19 h h19 t)
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h23 : ¬ p true 0 2 := fun t => c435 h h4 t h8 h5 h21 h1
  have h24 : ¬ p true 0 5 := fun t => c13976 h h21 h1 h3 t h5 h7 h4 h12 h8
  exact c3072 h h24 _x25 h23 _x37 _x33 h17 h5 h9 h7 h21 h22
theorem c14024 (_x21 : ¬ p false 5 6) (_x33 : ¬ p true 2 3) (_x24 : p true 0 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c14021 h t _x33 _x24 _x10 _x37 _x29 _x7)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c14020 h t _x24 _x10 _x37 _x29 _x7)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c14023 h t _x21 _x33 _x24 _x10 _x37 _x29 _x7)
  have h13 : ¬ p true 4 5 := fun t => c483 h h7 h12 t h4 h10 h6
  have h14 : ¬ p true 0 2 := fun t => c437 h h12 t h10 h4 h11 h0
  have h15 : ¬ p true 2 4 := fun t => c475 h h7 h12 t h10 h4 h11
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h19 : ¬ p false 0 6 := fun t => c620 h t h3 h16 h8 h9 h2
  have h20 : ¬ p false 1 4 := fun t => c82 h h3 h17 h1 h9 t h16
  have h21 : ¬ p false 0 1 := fun t => c34 h h3 t h9 h1 h18 h16
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c1374 h h21 _x7 h20 _x10 h19 h5 t _x21)
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c1375 h h21 _x7 h20 _x10 h19 h5 t _x21)
  exact c630 h h3 h17 h1 h23 h22 h16
theorem c14025 (_x22 : p true 0 1) (_x34 : p true 2 4) (_x42 : ¬ p true 5 6) (_x40 : ¬ p true 4 5) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x33 : ¬ p true 2 3) (_x24 : p true 0 3) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c489 h t _x25 _x41 _x36 _x28 _x31
  have h1 : ¬ p true 2 5 := fun t => c409 h _x25 _x22 _x31 t _x36 _x41
  have h2 : ¬ p true 3 6 := fun t => c149 h _x24 _x22 _x28 _x34 _x41 t
  exact c1688 h _x29 _x33 _x37 h2 h0 h1 _x40 _x42
theorem c14026 (_x33 : ¬ p true 2 3) (_x24 : p true 0 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c14020 h t _x24 _x10 _x37 _x29 _x7)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 3 5 := fun t => c363 h h1 _x24 t h2 h5 h4
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c14021 h t _x33 _x24 _x10 _x37 _x29 _x7)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c14024 h t _x33 _x24 _x10 _x37 _x29 _x7)
  have h13 : ¬ p false 0 4 := fun t => c596 h h7 t h8 h9 h0 h12
  have h14 : ¬ p false 0 2 := fun t => c324 h h7 t h10 h9 h0 h12
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h17 : ¬ p true 4 5 := fun t => c483 h h1 h15 t h2 h5 h4
  have h18 : ¬ p true 0 5 := fun t => c489 h t h15 h11 h4 h5 h2
  have h19 : ¬ p true 5 6 := fun t => c437 h h15 h16 h5 h2 t h11
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h21 : ¬ p false 2 4 := fun t => c790 h h0 h9 h10 t h20 h12
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h21 t)
  have h23 : ¬ p true 0 1 := fun t => c14025 h t h22 h19 h17 h15 h11 _x33 _x24 h2 h4 _x37 _x29 h5
  have h24 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h23)
  have h25 : ¬ p false 3 6 := fun t => c538 h h7 h24 h0 t h8 h20
  have h26 : p true 3 6 := Classical.byContradiction (fun t => c18 h h25 t)
  have h27 : ¬ p true 1 6 := fun t => c13699 h h15 h26 h2 h7 _x24 h24 t h1 h8 h9 h5
  have h28 : ¬ p true 1 4 := fun t => c249 h h15 _x24 h26 h4 h5 t
  exact c1343 h h23 _x29 h28 h27 h18 h6 h17 h19
theorem c14027 (_x12 : p false 2 3) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x6 : ¬ p false 0 6) (_x19 : p false 4 5) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 4 := fun t => c790 h _x11 _x8 _x12 t _x19 _x21
  have h1 : ¬ p false 2 5 := fun t => c794 h _x11 _x8 _x12 t _x19 _x20
  exact c928 h _x1 _x3 _x4 _x6 _x7 h0 h1 _x15
theorem c14028 (_x20 : p false 4 6) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x17 : p false 3 5) (_x5 : p false 0 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 6 := fun t => c620 h t _x5 _x19 _x16 _x8 _x11
  have h1 : ¬ p false 0 4 := fun t => c596 h _x5 t _x16 _x8 _x11 _x21
  have h2 : ¬ p false 0 1 := fun t => c542 h _x5 t _x11 _x20 _x16 _x17
  have h3 : ¬ p false 0 3 := fun t => c558 h _x5 t _x8 _x11 _x20 _x19
  have h4 : ¬ p false 2 3 := fun t => c14027 h t h3 h2 _x20 h0 _x19 h1 _x21 _x11 _x15 _x8 _x7
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c929 h h2 h3 h1 h0 _x7 h4 t _x15)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c930 h h2 h3 h1 h0 _x7 h4 t _x15)
  exact c802 h _x11 _x8 _x16 h6 h5 _x21
theorem c14029 (_x24 : p true 0 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 3 5 := fun t => c363 h h4 _x24 t h1 h7 h3
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c14020 h t _x24 _x10 _x37 _x29 _x7)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c14026 h t _x24 _x10 _x37 _x29 _x7)
  have h12 : ¬ p true 5 6 := fun t => c355 h h4 _x24 h11 h7 h1 t
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 0 4 := fun t => c596 h h0 t h5 h6 h10 h13
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h16 : ¬ p true 4 5 := fun t => c483 h h4 h15 t h1 h7 h3
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h18 : ¬ p false 0 6 := fun t => c620 h t h0 h17 h5 h6 h10
  have h19 : ¬ p false 4 6 := fun t => c14028 h t h17 h13 h10 h9 h0 h2 h5 h6 _x7
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  have h21 : ¬ p true 1 6 := fun t => c237 h h15 _x24 h11 h7 t h20
  have h22 : ¬ p true 1 4 := fun t => c235 h h4 _x24 h11 h7 t h20
  have h23 : ¬ p true 0 5 := fun t => c489 h t h15 h20 h3 h7 h1
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h22)
  have h25 : p true 0 1 := Classical.byContradiction (fun t => c1343 h t _x29 h22 h21 h23 h8 h16 h12)
  have h26 : ¬ p false 0 3 := fun t => c564 h h0 t h5 h24 h10 h13
  have h27 : ¬ p true 2 5 := fun t => c409 h h15 h25 h1 t h3 h20
  have h28 : ¬ p true 3 6 := fun t => c145 h h15 h25 h7 h11 t h20
  have h29 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h27)
  have h30 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h28)
  have h31 : ¬ p false 2 4 := fun t => c802 h h10 h6 h5 t h29 h13
  have h32 : ¬ p false 2 3 := fun t => c834 h h10 h24 h5 t h29 h13
  have h33 : ¬ p false 0 1 := fun t => c538 h h0 t h10 h30 h5 h17
  exact c930 h h33 h26 h14 h18 _x7 h32 h31 h2
theorem c14030 (_x39 : p true 3 6) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x22 : p true 0 1) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x5 : p false 0 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 5 := fun t => c267 h _x27 _x22 _x28 t _x38 _x39
  have h1 : ¬ p true 1 4 := fun t => c781 h t _x28 _x36 _x39 _x38 _x40
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  exact c132 h _x5 _x4 h3 _x8 _x12 h2
theorem c14031 (_x40 : p true 4 5) (_x1 : ¬ p false 0 1) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x32 : p true 1 6) (_x41 : ¬ p true 4 6) (_x33 : ¬ p true 2 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h5 : ¬ p true 0 3 := fun t => c14029 h t _x10 _x37 _x29 _x7
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h7 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p false 3 5 := fun t => c13982 h _x1 _x21 _x40 h3 h4 _x32 t _x10 _x37 _x29 _x7
  have h13 : ¬ p true 2 4 := fun t => c383 h h9 h0 h11 t _x40 h2
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h15 : ¬ p true 3 6 := fun t => c14030 h t h14 _x40 h0 h1 h4 h6 h8 h9 h10 h11
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c1655 h h5 _x29 _x33 h15 _x25 t h13 _x41)
  have h18 : ¬ p false 2 5 := fun t => c728 h h6 h1 h3 h16 h4 t
  have h19 : ¬ p true 2 5 := fun t => c399 h h9 h0 h17 _x40 t h8
  exact c14 h h18 h19
theorem c14033 (_x35 : p true 2 5) (_x38 : p true 3 5) (_x40 : ¬ p true 4 5) (_x22 : p true 0 1) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x41 : ¬ p true 4 6) (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c267 h _x27 _x22 _x28 _x35 _x38 t
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c1653 h _x24 _x29 _x33 h0 _x25 t _x40 _x41)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c1654 h _x24 _x29 _x33 h0 _x25 t _x40 _x41)
  exact c395 h _x27 _x22 h2 h1 _x35 _x42
theorem c14034 (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x20 : p false 4 6) (_x12 : p false 2 3) (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 6 := fun t => c730 h t _x5 _x14 _x12 _x16 _x20
  exact c13987 h _x14 _x4 h0 _x1 _x21 _x20 _x12 _x5 _x10 _x15 _x8 _x7
theorem c14035 (_x35 : p true 2 5) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x22 : p true 0 1) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x41 : ¬ p true 4 6) (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 3 5 := fun t => c14033 h _x35 t _x40 _x22 _x25 _x42 _x41 _x33 _x24 _x27 _x29 _x28
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c1659 h _x24 _x29 _x33 h0 _x25 t _x40 _x41)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c1658 h _x24 _x29 _x33 h0 _x25 t _x40 _x41)
  exact c395 h _x27 _x22 h1 h2 _x35 _x42
theorem c14036 (_x1 : ¬ p false 0 1) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x32 : p true 1 6) (_x41 : ¬ p true 4 6) (_x33 : ¬ p true 2 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : ¬ p true 0 3 := fun t => c14029 h t _x10 _x37 _x29 _x7
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h6 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p true 4 5 := fun t => c14031 h t _x1 _x25 _x21 _x32 _x41 _x33 _x10 _x37 _x29 _x7
  have h13 : ¬ p false 2 5 := fun t => c14034 h t _x1 h0 _x21 h2 h3 h5 _x10 h6 h8 h9 _x7
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  exact c14035 h h14 h12 h10 h11 _x25 h1 _x41 _x33 h4 h7 _x29
theorem c14037 (_x40 : p true 4 5) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x41 : ¬ p true 4 6) (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x31 : p true 1 5) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 4 := fun t => c447 h _x27 _x23 t _x40 _x31 _x32
  have h1 : ¬ p true 1 4 := fun t => c431 h _x27 _x23 _x28 t _x40 _x42
  exact c13947 h h0 _x24 _x23 _x33 h1 _x25 _x41 _x31 _x27 _x29 _x28
theorem c14038 (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x32 : p true 1 6) (_x41 : ¬ p true 4 6) (_x33 : ¬ p true 2 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : ¬ p true 0 3 := fun t => c14029 h t _x10 _x37 _x29 _x7
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c14036 h t _x25 _x21 _x32 _x41 _x33 _x10 _x37 _x29 _x7)
  have h12 : ¬ p false 0 2 := fun t => c4881 h h10 h4 h11 t
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c14037 h t h13 _x25 h0 _x32 _x41 _x33 h3 h6 h7 _x29 h9
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p false 2 4 := fun t => c34 h h5 h11 h8 h2 t h15
  have h17 : ¬ p false 3 6 := fun t => c510 h h5 h11 h8 t h1 h15
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h20 : ¬ p true 1 4 := fun t => c443 h h7 h13 h18 t h6 h0
  have h21 : ¬ p true 3 5 := fun t => c315 h h7 h13 h9 h6 t h19
  exact c1659 h h3 _x29 _x33 h21 _x25 h20 h14 _x41
theorem c14039 (_x35 : p true 2 5) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x41 : ¬ p true 4 6) (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c483 h _x27 _x25 t _x31 _x28 _x36
  have h1 : ¬ p true 1 4 := fun t => c471 h _x27 _x25 t _x31 _x35 _x36
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c1652 h _x24 _x29 _x33 t h1 _x34 h0 _x41)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c1657 h _x24 _x29 _x33 t h1 _x34 h0 _x41)
  exact c267 h _x27 _x22 _x28 _x35 h3 h2
theorem c14040 (_x21 : ¬ p false 5 6) (_x32 : p true 1 6) (_x41 : ¬ p true 4 6) (_x33 : ¬ p true 2 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : ¬ p true 0 3 := fun t => c14029 h t _x10 _x37 _x29 _x7
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c14038 h t _x21 _x32 _x41 _x33 _x10 _x37 _x29 _x7)
  have h14 : ¬ p true 4 5 := fun t => c483 h h8 h13 t h5 h11 h7
  have h15 : ¬ p true 2 4 := fun t => c475 h h8 h13 t h11 h5 h12
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h18 : ¬ p false 0 1 := fun t => c34 h h4 t h10 h1 h17 h16
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h h18 t)
  have h20 : ¬ p true 2 5 := fun t => c14039 h t h19 h15 h13 _x41 _x33 h2 h5 h7 h8 _x29 h11
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h22 : ¬ p false 0 6 := fun t => c730 h t h4 h21 h1 h9 h0
  have h23 : ¬ p false 3 6 := fun t => c702 h h4 h3 t h0 h17 h21
  have h24 : ¬ p false 1 4 := fun t => c110 h h4 h3 h10 t h17 h21
  exact c1375 h h18 _x7 h24 _x10 h22 h6 h23 _x21
theorem c14041 (_x11 : ¬ p false 1 6) (_x41 : ¬ p true 4 6) (_x33 : ¬ p true 2 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : ¬ p true 0 3 := fun t => c14029 h t _x10 _x37 _x29 _x7
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c14040 h t h11 _x41 _x33 _x10 _x37 _x29 _x7)
  have h13 : ¬ p false 0 1 := fun t => c504 h h4 t h10 h9 h0 h12
  have h14 : ¬ p false 2 4 := fun t => c672 h h4 h3 h1 t h0 h12
  have h15 : ¬ p false 1 4 := fun t => c552 h h4 h3 h10 t h0 h12
  have h16 : ¬ p false 0 2 := fun t => c624 h h4 t h1 h9 h0 h12
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c1168 h h13 h15 _x10 _x11 h16 h14 t h6)
  have h21 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h22 : ¬ p true 0 5 := fun t => c493 h h8 t h5 h19 h18 h7
  have h23 : ¬ p true 4 5 := fun t => c411 h h8 h17 h5 t h18 h7
  have h24 : ¬ p true 5 6 := fun t => c443 h h8 h21 h18 h19 h5 t
  have h25 : ¬ p false 0 4 := fun t => c676 h t h3 h1 h20 h12 h0
  have h26 : p true 2 5 := Classical.byContradiction (fun t => c1708 h h2 _x29 _x33 _x37 h22 t h23 h24)
  have h27 : p true 0 4 := Classical.byContradiction (fun t => c4 h h25 t)
  exact c479 h h8 h27 h18 h26 h5 h11
theorem c14042 (_x41 : ¬ p true 4 6) (_x33 : ¬ p true 2 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : ¬ p true 0 3 := fun t => c14029 h t _x10 _x37 _x29 _x7
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c14041 h t _x41 _x33 _x10 _x37 _x29 _x7)
  have h13 : ¬ p false 4 5 := fun t => c558 h h3 h2 h9 h12 h11 t
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h15 : ¬ p true 0 4 := fun t => c483 h h7 t h14 h4 h10 h6
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h17 : ¬ p false 5 6 := fun t => c596 h h3 h16 h8 h9 h12 t
  have h18 : ¬ p false 3 5 := fun t => c606 h h3 h16 h11 h12 h9 t
  have h19 : ¬ p false 0 2 := fun t => c204 h h16 t h0 h9 h12 h11
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c17 h h18 t)
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c1522 h h19 _x7 t h5 _x10 h18 h13 h17)
  have h23 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h24 : ¬ p true 3 6 := fun t => c315 h h7 h23 h10 h4 h21 t
  have h25 : ¬ p false 0 1 := fun t => c186 h h2 t h12 h11 h22 h0
  have h26 : ¬ p true 1 4 := fun t => c431 h h7 h23 h10 t h14 h20
  have h27 : p true 0 1 := Classical.byContradiction (fun t => c1 h h25 t)
  have h28 : p true 2 4 := Classical.byContradiction (fun t => c1655 h h1 _x29 _x33 h24 h15 h26 t _x41)
  exact c411 h h7 h27 h4 h14 h28 h6
theorem c14043 (_x40 : p true 4 5) (_x1 : ¬ p false 0 1) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x41 : p true 4 6) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 2 5 := fun t => c387 h _x27 h0 h3 t _x40 _x41
  have h5 : ¬ p true 2 4 := fun t => c411 h _x27 h0 h1 _x40 t h2
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h8 : ¬ p false 1 4 := fun t => c110 h _x5 _x3 _x8 t h7 h6
  have h9 : ¬ p false 4 6 := fun t => c14034 h h6 _x1 _x4 _x21 t _x12 _x5 _x10 _x15 _x16 _x8 _x7
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c1372 h _x1 _x7 h8 _x10 _x15 t h9 _x21)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c1374 h _x1 _x7 h8 _x10 t _x15 h9 _x21)
  exact c732 h h11 _x5 h6 h7 _x16 h10
theorem c14044 (_x38 : ¬ p true 3 5) (_x13 : p false 2 4) (_x35 : p true 2 5) (_x20 : p false 4 6) (_x40 : ¬ p true 4 5) (_x1 : ¬ p false 0 1) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x41 : p true 4 6) (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h7 : ¬ p true 0 2 := fun t => c12152 h h2 _x38 t _x24 _x25 _x40 _x33 _x35 h4 h1 _x41 _x29
  have h8 : ¬ p false 0 6 := fun t => c734 h t _x5 h6 h3 _x13 _x20
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h10 : ¬ p false 1 4 := fun t => c82 h _x5 h9 h3 h5 t h0
  have h11 : ¬ p false 3 6 := fun t => c630 h _x5 h9 h3 t _x20 h0
  exact c1375 h _x1 _x7 h10 _x10 h8 _x15 h11 _x21
theorem c14045 (_x20 : p false 4 6) (_x1 : ¬ p false 0 1) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x33 : ¬ p true 2 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h5 : ¬ p true 0 3 := fun t => c14029 h t _x10 _x37 _x29 _x7
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c14042 h t _x33 _x10 _x37 _x29 _x7)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : ¬ p true 4 5 := fun t => c14043 h t _x1 h9 _x21 h8 h7 h6 h4 _x10 h3 h2 h1 h0 _x7
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h15 : ¬ p false 2 5 := fun t => c14034 h t _x1 h9 _x21 _x20 h7 h4 _x10 h3 h1 h0 _x7
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h17 : ¬ p true 2 4 := fun t => c407 h h2 h12 h13 h16 t h8
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c14044 h t h18 h16 _x20 h10 _x1 _x25 _x21 h8 _x33 h5 h4 _x10 h3 _x29 _x7)
  have h20 : ¬ p true 3 6 := fun t => c267 h h2 h12 h14 h16 h19 t
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h20)
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c1656 h h5 _x29 _x33 h20 _x25 t h17 h10)
  have h23 : ¬ p false 0 2 := fun t => c630 h h4 t h7 h21 _x20 h11
  have h24 : ¬ p true 0 2 := fun t => c451 h h2 t h16 h13 h22 h8
  exact c2 h h23 h24
theorem c14046 (_x2 : p false 0 2) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x20 : ¬ p false 4 6) (_x19 : p false 4 5) (_x1 : ¬ p false 0 1) (_x21 : ¬ p false 5 6) (_x12 : p false 2 3) (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 4 := fun t => c82 h _x5 _x2 _x12 _x8 t _x19
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c1372 h _x1 _x7 h0 _x10 _x15 t _x20 _x21)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c1374 h _x1 _x7 h0 _x10 t _x15 _x20 _x21)
  exact c638 h h2 _x2 _x13 _x19 _x17 h1
theorem c14047 (_x38 : ¬ p true 3 5) (_x13 : p false 2 4) (_x32 : p true 1 6) (_x1 : ¬ p false 0 1) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x33 : ¬ p true 2 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c14045 h t _x1 _x25 _x21 _x33 _x10 _x37 _x29 _x7
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h6 : ¬ p true 0 3 := fun t => c14029 h t _x10 _x37 _x29 _x7
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c14042 h t _x33 _x10 _x37 _x29 _x7)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : ¬ p true 4 5 := fun t => c14043 h t _x1 h10 _x21 h9 h8 h7 h5 _x10 h4 h3 h2 h1 _x7
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h19 : ¬ p false 0 2 := fun t => c14046 h t h18 _x13 h0 h12 _x1 _x21 h8 h5 _x10 h4 h1 _x7
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h21 : ¬ p true 2 5 := fun t => c12152 h h14 _x38 h20 h6 _x25 h11 _x33 t h15 h13 h9 _x29
  have h22 : ¬ p true 0 5 := fun t => c13922 h _x33 h20 h9 h14 _x32 t h15 h16 h3 _x29 h17
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h21)
  have h24 : ¬ p false 1 4 := fun t => c110 h h5 h7 h1 t _x13 h23
  have h25 : ¬ p false 0 6 := fun t => c12185 h _x37 h22 _x33 h16 h10 h23 h8 h18 _x10 _x1 h0 _x7 _x29 t
  exact c1374 h _x1 _x7 h24 _x10 h25 h4 h0 _x21
theorem c14048 (_x35 : p true 2 5) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x1 : ¬ p false 0 1) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x33 : ¬ p true 2 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p false 4 6 := fun t => c14045 h t _x1 _x25 _x21 _x33 _x10 _x37 _x29 _x7
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h7 : ¬ p true 0 3 := fun t => c14029 h t _x10 _x37 _x29 _x7
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c14042 h t _x33 _x10 _x37 _x29 _x7)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : ¬ p true 4 5 := fun t => c14043 h t _x1 h11 _x21 h10 h9 h8 h6 _x10 h5 h4 h3 h2 _x7
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h17 : ¬ p true 3 6 := fun t => c267 h h4 h14 h16 _x35 _x38 t
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c1656 h h7 _x29 _x33 h17 _x25 t _x34 h12)
  have h20 : ¬ p false 0 6 := fun t => c738 h t h6 h13 h0 h9 h18
  have h21 : ¬ p true 0 2 := fun t => c451 h h4 t _x35 h15 h19 h10
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c1374 h _x1 _x7 t _x10 h20 h5 h1 _x21)
  have h23 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h21)
  exact c82 h h6 h23 h9 h2 h22 h13
theorem c14049 (_x34 : ¬ p true 2 4) (_x32 : p true 1 6) (_x1 : ¬ p false 0 1) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x33 : ¬ p true 2 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c14045 h t _x1 _x25 _x21 _x33 _x10 _x37 _x29 _x7
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h6 : ¬ p true 0 3 := fun t => c14029 h t _x10 _x37 _x29 _x7
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c14042 h t _x33 _x10 _x37 _x29 _x7)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : ¬ p true 4 5 := fun t => c14043 h t _x1 h10 _x21 h9 h8 h7 h5 _x10 h4 h3 h2 h1 _x7
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c14047 h t h13 _x32 _x1 _x25 _x21 _x33 _x10 _x37 _x29 _x7)
  have h15 : ¬ p true 2 5 := fun t => c14048 h t h14 _x34 _x1 _x25 _x21 _x33 _x10 _x37 _x29 _x7
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 1 4 := fun t => c110 h h5 h7 h1 t h13 h16
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c13130 h h16 h8 h1 h12 h7 _x10 h2 h10 h5 t)
  have h19 : ¬ p false 0 6 := fun t => c732 h t h5 h16 h13 h2 h18
  exact c1374 h _x1 _x7 h17 _x10 h19 h4 h0 _x21
theorem c14050 (_x34 : p true 2 4) (_x20 : ¬ p false 4 6) (_x1 : ¬ p false 0 1) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x41 : p true 4 6) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c14043 h t _x1 _x4 _x21 _x41 _x12 _x3 _x5 _x10 _x15 _x27 _x16 _x8 _x7
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : ¬ p true 0 2 := fun t => c417 h t h2 h4 h3 _x41 _x34
  have h6 : ¬ p true 2 5 := fun t => c407 h _x27 h2 h4 t _x34 _x41
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h9 : ¬ p false 1 4 := fun t => c82 h _x5 h7 _x12 _x8 t h1
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c13130 h h8 _x12 _x8 h1 _x3 _x10 _x16 _x4 _x5 t)
  have h11 : ¬ p false 0 6 := fun t => c722 h t _x4 h1 h8 _x12 h10
  exact c1374 h _x1 _x7 h9 _x10 h11 _x15 _x20 _x21
theorem c14051 (_x1 : ¬ p false 0 1) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x33 : ¬ p true 2 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c14042 h t _x33 _x10 _x37 _x29 _x7)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : ¬ p true 0 3 := fun t => c14029 h t _x10 _x37 _x29 _x7
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h14 : ¬ p true 4 5 := fun t => c14043 h t _x1 h0 _x21 h2 h3 h5 h6 _x10 h8 h10 h11 h12 _x7
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p false 4 6 := fun t => c14045 h t _x1 _x25 _x21 _x33 _x10 _x37 _x29 _x7
  have h17 : ¬ p true 2 4 := fun t => c14050 h t h16 _x1 h0 _x21 h2 h3 h5 h6 _x10 h8 h10 h11 h12 _x7
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h19 : ¬ p true 1 6 := fun t => c14049 h h17 t _x1 _x25 _x21 _x33 _x10 _x37 _x29 _x7
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h21 : ¬ p false 0 6 := fun t => c256 h t h0 h18 h3 h12 h20
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c1374 h _x1 _x7 t _x10 h21 h8 h16 _x21)
  have h23 : ¬ p false 3 6 := fun t => c578 h h6 h5 t h20 h22 h15
  have h24 : ¬ p false 2 5 := fun t => c132 h h6 h0 h22 h12 h3 t
  have h25 : ¬ p false 0 2 := fun t => c82 h h6 t h3 h12 h22 h15
  have h26 : p true 3 6 := Classical.byContradiction (fun t => c18 h h23 t)
  have h27 : p true 2 5 := Classical.byContradiction (fun t => c14 h h24 t)
  have h28 : p true 0 2 := Classical.byContradiction (fun t => c2 h h25 t)
  exact c12154 h h28 h1 h26 h9 h14 _x33 h27 h7 h13 h2 _x29
theorem c14052 (_x20 : p false 4 6) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x21 : ¬ p false 5 6) (_x41 : p true 4 6) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x31 : p true 1 5) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 1 6 := fun t => c558 h _x5 _x3 _x8 t _x20 _x19
  have h3 : ¬ p false 3 6 := fun t => c510 h _x5 _x1 _x8 t _x20 _x19
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c1575 h _x2 _x7 _x13 _x14 t h2 h3 _x21)
  have h6 : ¬ p true 3 5 := fun t => c763 h _x31 h1 h0 _x41 h4 t
  have h7 : ¬ p false 3 5 := fun t => c506 h h5 _x1 _x8 t _x19 _x20
  exact c17 h h7 h6
theorem c14053 (_x11 : ¬ p false 1 6) (_x20 : ¬ p false 4 6) (_x9 : p false 1 4) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x21 : ¬ p false 5 6) (_x5 : p false 0 5) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c1574 h _x2 _x7 _x13 _x14 t _x11 _x20 _x21)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c1572 h _x2 _x7 _x13 _x14 _x11 t _x20 _x21)
  exact c618 h h0 _x5 _x19 _x9 _x8 h1
theorem c14054 (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x33 : ¬ p true 2 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c14042 h t _x33 _x10 _x37 _x29 _x7)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : ¬ p true 0 3 := fun t => c14029 h t _x10 _x37 _x29 _x7
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c14051 h t _x25 _x21 _x33 _x10 _x37 _x29 _x7)
  have h12 : ¬ p false 0 2 := fun t => c4881 h h10 h3 h11 t
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c435 h h6 h13 h9 h5 t h0
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p false 2 5 := fun t => c36 h h10 h11 h8 h1 t h15
  have h17 : ¬ p false 2 4 := fun t => c34 h h4 h11 h8 h1 t h15
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h19 : ¬ p true 1 4 := fun t => c451 h h6 h13 h18 h5 t h0
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h21 : ¬ p false 4 6 := fun t => c14052 h t h17 h16 h15 h12 h11 _x21 h0 h3 h4 h5 h8 _x7
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c14053 h t h21 h20 h17 h16 h15 h12 _x21 h4 h8 _x7)
  have h23 : ¬ p false 3 6 := fun t => c538 h h4 h11 h22 t h7 h15
  have h24 : ¬ p false 0 6 := fun t => c620 h t h4 h15 h7 h8 h22
  exact c1573 h h12 _x7 h17 h16 h24 h23 h21 _x21
theorem c14055 (_x20 : p false 4 6) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 6 := fun t => c730 h t _x5 _x14 _x12 _x16 _x20
  have h1 : ¬ p false 3 6 := fun t => c702 h _x5 _x3 t _x20 _x13 _x14
  exact c1375 h _x1 _x7 _x9 _x10 h0 _x15 h1 _x21
theorem c14056 (_x21 : ¬ p false 5 6) (_x33 : ¬ p true 2 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c14042 h t _x33 _x10 _x37 _x29 _x7)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : ¬ p true 0 3 := fun t => c14029 h t _x10 _x37 _x29 _x7
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c14054 h t _x21 _x33 _x10 _x37 _x29 _x7)
  have h14 : ¬ p true 4 5 := fun t => c483 h h8 h13 t h5 h11 h7
  have h15 : ¬ p true 0 2 := fun t => c437 h h13 t h11 h5 h12 h0
  have h16 : ¬ p true 2 4 := fun t => c475 h h8 h13 t h11 h5 h12
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h20 : ¬ p false 1 4 := fun t => c82 h h4 h18 h1 h10 t h17
  have h21 : ¬ p false 0 1 := fun t => c34 h h4 t h10 h1 h19 h17
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h23 : ¬ p true 2 5 := fun t => c471 h h8 h13 h22 h5 t h7
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h23)
  have h25 : ¬ p false 4 6 := fun t => c14055 h t h24 h21 h20 h19 _x21 h1 h3 h4 _x10 h6 h9 _x7
  have h26 : ¬ p false 0 6 := fun t => c12204 h h12 h6 h9 h7 h13 h24 h1 _x10 h21 h25 _x7 h10 t
  exact c1374 h h21 _x7 h20 _x10 h26 h6 h25 _x21
theorem c14057 (_x20 : p false 4 6) (_x1 : ¬ p false 0 1) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 1 6 := fun t => c596 h _x5 _x4 _x16 _x8 t _x21
  have h1 : ¬ p false 2 4 := fun t => c672 h _x5 _x3 _x12 t _x20 _x21
  have h2 : ¬ p false 1 4 := fun t => c552 h _x5 _x3 _x8 t _x20 _x21
  have h3 : ¬ p false 0 2 := fun t => c624 h _x5 t _x12 _x16 _x20 _x21
  have h4 : ¬ p false 2 5 := fun t => c676 h _x4 _x3 _x12 t _x21 _x20
  exact c1168 h _x1 h2 _x10 h0 h3 h1 h4 _x15
theorem c14058 (_x40 : p true 4 5) (_x20 : ¬ p false 4 6) (_x1 : ¬ p false 0 1) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x41 : p true 4 6) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 0 2 := fun t => c435 h _x27 t h3 h1 _x40 _x41
  have h5 : ¬ p true 2 5 := fun t => c387 h _x27 h0 h3 t _x40 _x41
  have h6 : ¬ p true 2 4 := fun t => c411 h _x27 h0 h1 _x40 t h2
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h10 : ¬ p false 3 6 := fun t => c654 h _x4 h7 h8 _x21 t _x16
  have h11 : ¬ p false 0 6 := fun t => c682 h t _x3 _x16 h9 h8 _x21
  have h12 : ¬ p false 1 4 := fun t => c110 h _x5 _x3 _x8 t h9 h8
  exact c1376 h _x1 _x7 h12 _x10 h11 _x15 h10 _x20
theorem c14059 (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x25 : ¬ p true 0 4) (_x33 : ¬ p true 2 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c14042 h t _x33 _x10 _x37 _x29 _x7)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c14056 h t _x33 _x10 _x37 _x29 _x7)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h8 : ¬ p true 0 3 := fun t => c14029 h t _x10 _x37 _x29 _x7
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h12 : ¬ p false 4 6 := fun t => c14057 h t _x1 h10 h4 h11 h9 h2 _x10 h7 h6 h5
  have h13 : ¬ p true 4 5 := fun t => c14058 h t h12 _x1 h10 h4 h3 h9 h2 _x10 h7 h0 h6 h5 _x7
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h15 : ¬ p false 1 6 := fun t => c596 h h2 h10 h6 h5 t h4
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : ¬ p true 0 5 := fun t => c13944 h _x33 h13 h3 h4 h16 t _x10 _x37 _x29 _x7
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c14014 h h10 t h14 h17 h13 h4 h3 _x33 h2 h1 h0 _x37 _x29)
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h20 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h21 : ¬ p false 0 6 := fun t => c670 h t h9 h11 _x13 h19 h4
  have h22 : ¬ p false 3 6 := fun t => c708 h h2 h10 _x13 h11 t h4
  have h23 : ¬ p false 2 5 := fun t => c13130 h t h11 h5 h19 h9 _x10 h6 h10 h2 h22
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c1376 h _x1 _x7 t _x10 h21 h7 h22 h12)
  have h25 : p true 2 5 := Classical.byContradiction (fun t => c14 h h23 t)
  have h26 : ¬ p false 0 2 := fun t => c82 h h2 t h11 h5 h24 h19
  have h27 : ¬ p true 2 4 := fun t => c407 h h0 h14 h1 h25 t h3
  have h28 : ¬ p true 3 5 := fun t => c267 h h0 h14 h20 h25 t h18
  have h29 : p true 0 2 := Classical.byContradiction (fun t => c2 h h26 t)
  have h30 : p true 1 4 := Classical.byContradiction (fun t => c1661 h h8 _x29 _x33 h28 _x25 t h27 h13)
  exact c451 h h0 h29 h25 h1 h30 h3
theorem c14060 (_x1 : ¬ p false 0 1) (_x25 : ¬ p true 0 4) (_x33 : ¬ p true 2 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c14056 h t _x33 _x10 _x37 _x29 _x7)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p false 1 6 := fun t => c596 h h3 h4 h2 h0 t h1
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c14042 h t _x33 _x10 _x37 _x29 _x7)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h9 : ¬ p true 0 3 := fun t => c14029 h t _x10 _x37 _x29 _x7
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h12 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h15 : ¬ p false 4 6 := fun t => c14057 h t _x1 h4 h1 h8 h10 h3 _x10 h12 h2 h0
  have h16 : ¬ p true 4 5 := fun t => c14058 h t h15 _x1 h4 h1 h7 h10 h3 _x10 h12 h13 h2 h0 _x7
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h18 : ¬ p true 0 5 := fun t => c13944 h _x33 h16 h7 h1 h6 t _x10 _x37 _x29 _x7
  have h19 : ¬ p false 2 4 := fun t => c14059 h t _x1 _x25 _x33 _x10 _x37 _x29 _x7
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h21 : ¬ p true 2 5 := fun t => c407 h h13 h14 h11 t h20 h7
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h21)
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c1708 h h9 _x29 _x33 _x37 h18 h21 h16 t)
  have h24 : p false 3 6 := Classical.byContradiction (fun t => c13130 h h22 h8 h0 h17 h10 _x10 h2 h4 h3 t)
  have h25 : ¬ p true 0 2 := fun t => c417 h t h14 h11 h23 h7 h20
  have h26 : ¬ p false 0 2 := fun t => c632 h h4 t h8 h24 h1 h17
  exact c2 h h26 h25
theorem c14061 (_x25 : ¬ p true 0 4) (_x33 : ¬ p true 2 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c14056 h t _x33 _x10 _x37 _x29 _x7)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c14042 h t _x33 _x10 _x37 _x29 _x7)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : ¬ p true 0 3 := fun t => c14029 h t _x10 _x37 _x29 _x7
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : ¬ p false 1 6 := fun t => c596 h h5 h11 h8 h9 t h0
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c14060 h t _x25 _x33 _x10 _x37 _x29 _x7)
  have h14 : ¬ p false 4 6 := fun t => c504 h h5 h13 h9 h8 t h0
  have h15 : ¬ p false 0 2 := fun t => c4881 h h11 h4 h13 t
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : ¬ p true 4 5 := fun t => c435 h h7 h16 h10 h6 t h1
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h19 : ¬ p false 0 6 := fun t => c502 h t h13 h9 h8 h18 h0
  have h20 : ¬ p false 3 6 := fun t => c512 h h11 h13 h9 t h0 h18
  have h21 : ¬ p false 2 5 := fun t => c36 h h11 h13 h9 h2 t h18
  have h22 : ¬ p false 2 4 := fun t => c34 h h5 h13 h9 h2 t h18
  exact c1576 h h15 _x7 h22 h21 h19 h12 h20 h14
theorem c14062 (_x1 : ¬ p false 0 1) (_x33 : ¬ p true 2 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c14061 h t _x33 _x10 _x37 _x29 _x7)
  have h6 : ¬ p true 4 5 := fun t => c483 h h4 h5 t h0 h3 h2
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c14042 h t _x33 _x10 _x37 _x29 _x7)
  have h9 : ¬ p true 0 5 := fun t => c489 h t h5 h8 h2 h3 h0
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c14056 h t _x33 _x10 _x37 _x29 _x7)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h12 : ¬ p true 0 3 := fun t => c14029 h t _x10 _x37 _x29 _x7
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h18 : ¬ p true 2 5 := fun t => c409 h h5 h17 h0 t h2 h8
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c1708 h h12 _x29 _x33 _x37 h9 h18 h6 t)
  have h20 : ¬ p true 0 2 := fun t => c437 h h5 t h3 h0 h19 h8
  have h21 : ¬ p true 2 4 := fun t => c475 h h4 h5 t h3 h0 h19
  have h22 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h20)
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  have h24 : ¬ p false 4 6 := fun t => c624 h h14 h22 h11 h15 t h10
  have h25 : ¬ p false 3 6 := fun t => c640 h h13 h22 h23 h7 h10 t
  have h26 : ¬ p false 0 6 := fun t => c622 h t h22 h11 h15 h7 h10
  have h27 : ¬ p false 1 4 := fun t => c82 h h14 h22 h11 h16 t h7
  exact c1376 h _x1 _x7 h27 _x10 h26 h1 h25 h24
theorem c14063 (_x33 : ¬ p true 2 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c14029 h t _x10 _x37 _x29 _x7
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c14042 h t _x33 _x10 _x37 _x29 _x7)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c14056 h t _x33 _x10 _x37 _x29 _x7)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c14061 h t _x33 _x10 _x37 _x29 _x7)
  have h14 : ¬ p true 4 5 := fun t => c483 h h6 h13 t h3 h9 h5
  have h15 : ¬ p true 0 5 := fun t => c489 h t h13 h11 h5 h9 h3
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c14062 h t _x33 _x10 _x37 _x29 _x7)
  have h18 : ¬ p false 1 6 := fun t => c548 h h1 h17 t h12 h16 h7
  have h19 : ¬ p false 2 4 := fun t => c34 h h2 h17 h8 h10 t h16
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h22 : ¬ p true 5 6 := fun t => c475 h h6 h13 h21 h9 h3 t
  have h23 : ¬ p true 2 5 := fun t => c479 h h6 h13 h21 t h3 h20
  exact c1708 h h0 _x29 _x33 _x37 h15 h23 h14 h22
theorem c14067 (_x40 : p true 4 5) (_x32 : p true 1 6) (_x20 : p false 4 6) (_x22 : p true 0 1) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x5 : p false 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 5 := fun t => c291 h _x27 _x22 _x31 t _x33 _x36
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 0 2 := fun t => c13523 h _x42 _x40 t _x31 _x22 _x32 _x27 _x29 _x28
  have h4 : ¬ p true 2 4 := fun t => c411 h _x27 _x22 _x31 _x40 t _x36
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h7 : ¬ p false 3 6 := fun t => c642 h _x5 h5 h6 _x20 t h1
  have h8 : ¬ p false 1 4 := fun t => c90 h _x5 h5 h6 t h2 h1
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  exact c753 h h10 _x28 _x33 h9 _x42 _x40
theorem c14068 (_x39 : p true 3 6) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x1 : ¬ p false 0 1) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x33 : p true 2 3) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 3 5 := fun t => c291 h _x27 h2 h0 t _x33 h1
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : ¬ p true 2 5 := fun t => c287 h _x27 h2 h0 t _x33 _x39
  have h7 : ¬ p true 0 2 := fun t => c297 h t h2 h0 h5 _x39 _x33
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h10 : ¬ p false 3 6 := fun t => c648 h _x4 h9 h8 h4 t _x20
  have h11 : ¬ p false 1 4 := fun t => c110 h _x5 _x3 _x8 t _x13 h8
  have h12 : ¬ p false 0 6 := fun t => c690 h t _x3 h4 h8 _x13 _x20
  exact c1375 h _x1 _x7 h11 _x10 h12 _x15 h10 _x21
theorem c14069 (_x13 : p false 2 4) (_x41 : ¬ p true 4 6) (_x1 : ¬ p false 0 1) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h2 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c14063 h t _x10 _x37 _x29 _x7)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : ¬ p true 3 5 := fun t => c291 h h1 h8 h4 t h6 h3
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h14 : ¬ p false 1 6 := fun t => c606 h h5 h13 h9 t h10 h12
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : ¬ p true 4 5 := fun t => c14067 h t h15 h9 h8 h7 h6 h5 h4 h3 h1 _x29 h0
  have h17 : ¬ p true 0 3 := fun t => c14029 h t _x10 _x37 _x29 _x7
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h19 : ¬ p true 3 6 := fun t => c14068 h t _x13 h9 _x1 h13 _x21 h6 h18 h5 _x10 h2 h1 h10 _x7
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c1649 h h17 _x29 h11 h19 _x25 t h16 _x41)
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c1648 h h17 _x29 h11 h19 _x25 t h16 _x41)
  have h23 : ¬ p false 0 2 := fun t => c642 h h5 t _x13 h9 h20 h12
  have h24 : ¬ p true 0 2 := fun t => c443 h h1 t h22 h21 h4 h7
  exact c2 h h23 h24
theorem c14070 (_x35 : p true 2 5) (_x34 : p true 2 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x38 : ¬ p true 3 5) (_x22 : p true 0 1) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x24 : ¬ p true 0 3) (_x31 : p true 1 5) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c287 h _x27 _x22 _x31 _x35 _x33 t
  have h1 : ¬ p true 1 4 := fun t => c395 h _x27 _x22 t _x34 _x35 _x42
  exact c1649 h _x24 _x29 _x38 h0 _x25 h1 _x40 _x41
theorem c14071 (_x2 : p false 0 2) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c648 h _x4 _x2 _x14 _x17 t _x20
  have h1 : ¬ p false 0 6 := fun t => c646 h t _x2 _x14 _x17 _x16 _x20
  have h2 : ¬ p false 1 4 := fun t => c102 h _x4 _x2 _x14 _x17 _x8 t
  exact c1375 h _x1 _x7 h2 _x10 h1 _x15 h0 _x21
theorem c14072 (_x41 : ¬ p true 4 6) (_x1 : ¬ p false 0 1) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h2 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c14063 h t _x10 _x37 _x29 _x7)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p true 3 5 := fun t => c291 h h1 h5 h0 t h4 h3
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h10 : ¬ p true 0 3 := fun t => c14029 h t _x10 _x37 _x29 _x7
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h16 : ¬ p false 1 6 := fun t => c606 h h11 h8 h15 t h13 h7
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h18 : ¬ p true 4 5 := fun t => c14067 h t h17 h15 h5 h9 h4 h11 h0 h3 h1 _x29 h14
  have h19 : ¬ p false 2 4 := fun t => c14069 h t _x41 _x1 _x25 _x21 _x10 _x37 _x29 _x7
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h21 : ¬ p true 2 5 := fun t => c14070 h t h20 h18 _x41 h6 h5 _x25 h9 h4 h10 h0 h1 _x29
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h21)
  have h23 : ¬ p false 0 2 := fun t => c14071 h t h22 h15 h7 _x1 h8 _x21 _x10 h2 h12 h13 _x7
  have h24 : p true 0 2 := Classical.byContradiction (fun t => c2 h h23 t)
  have h25 : ¬ p true 3 6 := fun t => c297 h h24 h5 h0 h9 t h4
  have h26 : ¬ p true 1 4 := fun t => c443 h h1 h24 h20 t h0 h9
  exact c1649 h h10 _x29 h6 h25 _x25 h26 h18 _x41
theorem c14073 (_x40 : p true 4 5) (_x41 : p true 4 6) (_x1 : ¬ p false 0 1) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x33 : p true 2 3) (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 3 5 := fun t => c291 h _x27 h2 h0 t _x33 h1
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 0 2 := fun t => c435 h _x27 t h5 h0 _x40 _x41
  have h7 : ¬ p true 3 6 := fun t => c751 h h0 h5 _x33 t _x41 _x40
  have h8 : ¬ p true 2 5 := fun t => c387 h _x27 h2 h5 t _x40 _x41
  have h9 : ¬ p true 2 4 := fun t => c411 h _x27 h2 h0 _x40 t h1
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h14 : ¬ p false 1 4 := fun t => c90 h _x5 h10 h13 t _x8 h4
  have h15 : ¬ p false 4 6 := fun t => c642 h _x5 h10 h13 t h11 h4
  have h16 : ¬ p false 0 6 := fun t => c710 h t _x4 h13 h12 h4 h11
  exact c1374 h _x1 _x7 h14 _x10 h16 _x15 h15 _x21
theorem c14074 (_x13 : p false 2 4) (_x20 : p false 4 6) (_x1 : ¬ p false 0 1) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h2 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c14063 h t _x10 _x37 _x29 _x7)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c14072 h t _x1 _x25 _x21 _x10 _x37 _x29 _x7)
  have h7 : ¬ p true 4 5 := fun t => c14073 h t h6 _x1 h5 _x21 h4 h3 _x10 h2 h1 h0 _x7
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p true 3 5 := fun t => c291 h h1 h10 h8 t h4 h9
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h14 : ¬ p true 0 3 := fun t => c14029 h t _x10 _x37 _x29 _x7
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : ¬ p true 3 6 := fun t => c14068 h t _x13 _x20 _x1 h5 _x21 h4 h15 h3 _x10 h2 h1 h0 _x7
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h18 : ¬ p false 0 2 := fun t => c642 h h3 t _x13 _x20 h17 h12
  have h19 : ¬ p false 2 5 := fun t => c702 h h3 h15 h17 _x20 _x13 t
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h18 t)
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  exact c12116 h h20 h14 h13 h11 h7 _x25 h21 h4 h8 h10 h6 _x29
theorem c14075 (_x20 : p false 4 6) (_x1 : ¬ p false 0 1) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c14072 h t _x1 _x25 _x21 _x10 _x37 _x29 _x7)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c14063 h t _x10 _x37 _x29 _x7)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 3 5 := fun t => c291 h h2 h6 h1 t h5 h4
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : ¬ p false 2 4 := fun t => c14074 h t _x20 _x1 _x25 _x21 _x10 _x37 _x29 _x7
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p true 0 2 := fun t => c417 h t h6 h1 h10 h0 h14
  have h16 : ¬ p true 2 5 := fun t => c407 h h2 h6 h1 t h14 h0
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  exact c14071 h h17 h18 _x20 h8 _x1 h9 _x21 _x10 h3 h11 h12 _x7
theorem c14076 (_x35 : p true 2 5) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c14075 h t _x1 _x25 _x21 _x10 _x37 _x29 _x7
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c14063 h t _x10 _x37 _x29 _x7)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c14072 h t _x1 _x25 _x21 _x10 _x37 _x29 _x7)
  have h8 : ¬ p true 4 5 := fun t => c14073 h t h7 _x1 h6 _x21 h5 h4 _x10 h3 h2 h1 _x7
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : ¬ p true 3 5 := fun t => c291 h h2 h12 h10 t h5 h11
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h16 : ¬ p true 0 3 := fun t => c14029 h t _x10 _x37 _x29 _x7
  have h17 : ¬ p true 0 2 := fun t => c12116 h t h16 h15 h13 h8 _x25 _x35 h5 h10 h12 h7 _x29
  have h18 : ¬ p true 3 6 := fun t => c287 h h2 h12 h10 _x35 h5 t
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h21 : ¬ p false 1 4 := fun t => c90 h h4 h19 _x13 t h1 h14
  have h22 : ¬ p false 0 6 := fun t => c638 h t h19 _x13 h9 h14 h20
  exact c1374 h _x1 _x7 h21 _x10 h22 h3 h0 _x21
theorem c14077 (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c14075 h t _x1 _x25 _x21 _x10 _x37 _x29 _x7
  have h1 : ¬ p true 0 3 := fun t => c14029 h t _x10 _x37 _x29 _x7
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h4 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p true 2 5 := fun t => c14076 h t _x13 _x1 _x25 _x21 _x10 _x37 _x29 _x7
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p false 1 4 := fun t => c110 h h3 h2 h6 t _x13 h8
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c1372 h _x1 _x7 h9 _x10 h4 t h0 _x21)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c1374 h _x1 _x7 h9 _x10 t h4 h0 _x21)
  exact c732 h h11 h3 h8 _x13 h5 h10
theorem c14078 (_x1 : ¬ p false 0 1) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c14063 h t _x10 _x37 _x29 _x7)
  have h3 : ¬ p true 0 3 := fun t => c14029 h t _x10 _x37 _x29 _x7
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : ¬ p true 3 5 := fun t => c291 h h9 h12 h6 t h2 h8
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c14072 h t _x1 _x25 _x21 _x10 _x37 _x29 _x7)
  have h16 : ¬ p true 4 5 := fun t => c14073 h t h15 _x1 h0 _x21 h2 h5 _x10 h7 h9 h10 _x7
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h18 : ¬ p false 4 6 := fun t => c14075 h t _x1 _x25 _x21 _x10 _x37 _x29 _x7
  have h19 : ¬ p false 2 4 := fun t => c14077 h t _x1 _x25 _x21 _x10 _x37 _x29 _x7
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h21 : ¬ p true 0 2 := fun t => c417 h t h12 h6 h1 h15 h20
  have h22 : ¬ p true 2 5 := fun t => c407 h h9 h12 h6 t h20 h15
  have h23 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h21)
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h22)
  have h25 : ¬ p false 1 4 := fun t => c102 h h0 h23 h24 h14 h10 t
  have h26 : p false 0 6 := Classical.byContradiction (fun t => c1374 h _x1 _x7 h25 _x10 t h7 h18 _x21)
  exact c12130 h h1 h4 h25 h23 h17 h24 h0 h5 h2 h14 h6 _x1 h15 h11 h26
theorem c14079 (_x22 : p true 0 1) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x24 : ¬ p true 0 3) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 3 5 := fun t => c291 h _x27 _x22 _x31 t _x33 _x36
  have h1 : ¬ p true 3 6 := fun t => c297 h _x23 _x22 _x31 _x42 t _x33
  exact c1650 h _x24 _x29 h0 h1 _x25 _x30 _x34 _x41
theorem c14080 (_x17 : p false 3 5) (_x40 : p true 4 5) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x5 : p false 0 5) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p true 1 4 := fun t => c431 h _x27 h2 h0 t _x40 h1
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : ¬ p false 2 5 := fun t => c38 h _x5 _x1 _x8 _x16 _x13 t
  have h6 : ¬ p false 2 3 := fun t => c13983 h _x13 _x1 h1 _x4 _x40 _x20 t _x17 _x5 _x27 _x16 _x8 h0
  have h7 : ¬ p false 1 6 := fun t => c542 h _x5 _x1 t _x20 _x16 _x17
  have h8 : ¬ p false 3 6 := fun t => c522 h _x5 _x1 h4 _x20 t _x17
  have h9 : ¬ p false 0 6 := fun t => c614 h t _x5 _x17 _x8 h4 _x20
  exact c1580 h _x2 _x7 h6 h5 h9 h7 h8 _x21
theorem c14081 (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x21 : ¬ p false 5 6) (_x33 : p true 2 3) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 1 6 := fun t => c327 h _x27 h0 _x33 h2 h1 t
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : ¬ p false 4 5 := fun t => c558 h _x5 _x3 _x8 h4 _x20 t
  have h6 : ¬ p false 2 3 := fun t => c186 h _x3 _x1 h4 _x20 _x13 t
  exact c1527 h _x2 _x7 h6 _x15 _x10 _x17 h5 _x21
theorem c14082 (_x13 : p false 2 4) (_x20 : p false 4 6) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x33 : p true 2 3) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h1 : ¬ p false 2 5 := fun t => c38 h _x5 _x1 _x8 _x16 _x13 t
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c14081 h t _x13 _x20 h0 _x1 _x21 _x33 _x3 _x5 _x10 _x15 _x27 _x8 _x7)
  have h3 : ¬ p false 1 6 := fun t => c542 h _x5 _x1 t _x20 _x16 h2
  have h4 : ¬ p true 4 5 := fun t => c14080 h h2 t _x13 _x20 h0 _x1 _x4 _x21 _x5 _x27 _x16 _x8 _x7
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p false 2 3 := fun t => c34 h _x5 _x1 _x8 t _x13 h5
  have h7 : ¬ p false 3 6 := fun t => c510 h _x5 _x1 _x8 t _x20 h5
  have h8 : ¬ p false 0 6 := fun t => c506 h t _x1 _x8 h2 h5 _x20
  exact c1580 h h0 _x7 h6 h1 h8 h3 h7 _x21
theorem c14083 (_x11 : p false 1 6) (_x13 : ¬ p false 2 4) (_x20 : p false 4 6) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 5 := fun t => c558 h _x5 _x3 _x8 _x11 _x20 t
  have h1 : ¬ p false 3 5 := fun t => c606 h _x5 _x4 _x20 _x11 _x8 t
  exact c1522 h _x2 _x7 _x13 _x15 _x10 h1 h0 _x21
theorem c14084 (_x20 : p false 4 6) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x33 : p true 2 3) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p false 2 4 := fun t => c14082 h t _x20 _x1 _x4 _x21 _x33 _x3 _x5 _x10 _x15 _x27 _x16 _x8 _x7
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : ¬ p true 1 4 := fun t => c443 h _x27 h1 h5 t h3 h2
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : ¬ p false 1 6 := fun t => c14083 h t h4 _x20 h0 _x4 _x21 _x3 _x5 _x10 _x15 _x8 _x7
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p true 3 5 := fun t => c327 h _x27 h1 _x33 t h3 h9
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c522 h _x5 _x1 h7 _x20 t h11
  have h13 : ¬ p false 0 6 := fun t => c614 h t _x5 h11 _x8 h7 _x20
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c1575 h h0 _x7 h4 t h13 h8 h12 _x21)
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c1585 h h0 _x7 t h4 h13 h8 h12 _x21)
  exact c50 h _x5 _x1 h7 _x16 h15 h14
theorem c14085 (_x18 : p false 3 6) (_x17 : p false 3 5) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x20 : ¬ p false 4 6) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 6 := fun t => c578 h _x5 _x3 _x18 t _x9 _x19
  have h1 : ¬ p false 0 6 := fun t => c518 h t _x1 _x9 _x19 _x17 _x18
  exact c1579 h _x2 _x7 _x12 _x14 h1 h0 _x20 _x21
theorem c14086 (_x18 : ¬ p false 3 6) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x20 : ¬ p false 4 6) (_x2 : ¬ p false 0 2) (_x21 : ¬ p false 5 6) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c1577 h _x2 _x7 _x12 _x14 t _x18 _x20 _x21)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c1578 h _x2 _x7 _x12 _x14 t _x18 _x20 _x21)
  exact c620 h h1 _x5 _x19 _x16 _x8 h0
theorem c14087 (_x13 : p false 2 4) (_x20 : ¬ p false 4 6) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x31 : p true 1 5) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : ¬ p true 4 5 := fun t => c435 h _x27 h0 h1 _x31 t h2
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : ¬ p false 2 5 := fun t => c38 h _x5 _x1 _x8 _x16 _x13 t
  have h6 : ¬ p false 2 3 := fun t => c34 h _x5 _x1 _x8 t _x13 h4
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h8 : ¬ p true 1 4 := fun t => c451 h _x27 h0 h7 _x31 t h2
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c14086 h t h6 h5 h4 _x20 _x2 _x21 _x5 _x16 _x8 _x7)
  have h11 : ¬ p false 1 6 := fun t => c578 h _x5 _x3 h10 t h9 h4
  have h12 : ¬ p false 0 6 := fun t => c618 h t _x5 h4 h9 _x8 h10
  exact c1579 h _x2 _x7 h6 h5 h12 h11 _x20 _x21
theorem c14088 (_x14 : ¬ p false 2 5) (_x9 : p false 1 4) (_x13 : ¬ p false 2 4) (_x19 : p false 4 5) (_x20 : ¬ p false 4 6) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x21 : ¬ p false 5 6) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c14053 h t _x20 _x9 _x13 _x14 _x19 _x2 _x21 _x5 _x8 _x7)
  have h1 : ¬ p false 3 6 := fun t => c538 h _x5 _x1 h0 t _x16 _x19
  have h2 : ¬ p false 0 6 := fun t => c620 h t _x5 _x19 _x16 _x8 h0
  exact c1573 h _x2 _x7 _x13 _x14 h2 h1 _x20 _x21
theorem c14089 (_x18 : p false 3 6) (_x12 : ¬ p false 2 3) (_x9 : p false 1 4) (_x13 : ¬ p false 2 4) (_x19 : p false 4 5) (_x20 : ¬ p false 4 6) (_x2 : ¬ p false 0 2) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 6 := fun t => c578 h _x5 _x3 _x18 t _x9 _x19
  have h1 : ¬ p false 0 6 := fun t => c618 h t _x5 _x19 _x9 _x8 _x18
  exact c1584 h _x2 _x7 _x12 _x13 h1 h0 _x20 _x21
theorem c14090 (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c14063 h t _x10 _x37 _x29 _x7)
  have h2 : ¬ p true 0 3 := fun t => c14029 h t _x10 _x37 _x29 _x7
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c14078 h t _x25 _x21 _x10 _x37 _x29 _x7)
  have h13 : ¬ p false 0 2 := fun t => c4881 h h11 h3 h12 t
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p false 4 6 := fun t => c14084 h t h12 h11 _x21 h1 h3 h4 _x10 h6 h7 h8 h9 _x7
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h17 : ¬ p true 4 5 := fun t => c435 h h7 h14 h10 h5 t h16
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h19 : ¬ p false 2 4 := fun t => c14087 h t h15 h13 h12 _x21 h3 h4 h5 h7 h8 h9 _x7
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h21 : ¬ p true 1 4 := fun t => c443 h h7 h14 h20 t h5 h0
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c14088 h t h22 h19 h18 h15 h13 h12 _x21 h4 h8 h9 _x7)
  have h24 : ¬ p false 2 3 := fun t => c50 h h4 h12 h22 h8 t h23
  have h25 : ¬ p false 3 6 := fun t => c14089 h t h24 h22 h19 h18 h15 h13 _x21 h3 h4 h9 _x7
  have h26 : ¬ p false 0 6 := fun t => c12684 h h8 h18 _x21 h4 h23 h25 h24 h13 h12 h15 _x7 h9 t
  exact c1583 h h13 _x7 h24 h19 h26 h25 h15 _x21
theorem c14091 (_x2 : p false 0 2) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x25 : p true 0 4) (_x33 : p true 2 3) (_x5 : p false 0 5) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 1 4 := fun t => c90 h _x5 _x2 _x13 t _x8 _x17
  have h1 : ¬ p false 3 6 := fun t => c642 h _x5 _x2 _x13 _x20 t _x17
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  exact c251 h _x27 _x25 h2 _x28 _x33 h3
theorem c14092 (_x23 : p true 0 2) (_x38 : ¬ p true 3 5) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x24 : ¬ p true 0 3) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 6 := fun t => c437 h _x25 _x23 _x28 _x31 _x42 t
  have h1 : ¬ p true 1 4 := fun t => c465 h _x25 _x23 _x36 _x42 _x31 t
  have h2 : ¬ p true 3 6 := fun t => c297 h _x23 _x22 _x31 _x42 t _x33
  exact c1647 h _x24 _x29 _x38 h2 h1 _x34 _x40 h0
theorem c14093 (_x1 : ¬ p false 0 1) (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c14090 h t _x21 _x10 _x37 _x29 _x7)
  have h5 : ¬ p true 2 4 := fun t => c475 h h3 h4 t h1 h2 h0
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p true 4 5 := fun t => c483 h h3 h4 t h2 h1 h8
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c14063 h t _x10 _x37 _x29 _x7)
  have h12 : ¬ p true 0 3 := fun t => c14029 h t _x10 _x37 _x29 _x7
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h16 : ¬ p true 3 5 := fun t => c291 h h3 h15 h2 t h11 h8
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  have h18 : ¬ p true 0 2 := fun t => c14092 h t h16 h15 h5 h9 h4 h0 h11 h12 h2 h8 _x29 h1
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h18)
  have h20 : ¬ p false 1 4 := fun t => c90 h h13 h19 h6 t h14 h17
  have h21 : ¬ p false 4 6 := fun t => c14091 h h19 t h17 h6 h4 h11 h13 h3 h14 h1
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c1372 h _x1 _x7 h20 _x10 h7 t h21 _x21)
  have h23 : p false 0 6 := Classical.byContradiction (fun t => c1374 h _x1 _x7 h20 _x10 t h7 h21 _x21)
  exact c638 h h23 h19 h6 h10 h17 h22
theorem c14094 (_x20 : p false 4 6) (_x30 : ¬ p true 1 4) (_x1 : p false 0 1) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x21 : ¬ p false 5 6) (_x33 : p true 2 3) (_x24 : ¬ p true 0 3) (_x5 : p false 0 5) (_x31 : p true 1 5) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p false 2 5 := fun t => c38 h _x5 _x1 _x8 h0 h1 t
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p false 2 3 := fun t => c34 h _x5 _x1 _x8 t h1 h4
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p false 1 6 := fun t => c558 h _x5 h6 _x8 t _x20 h4
  have h9 : ¬ p false 3 6 := fun t => c510 h _x5 _x1 _x8 t _x20 h4
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h12 : ¬ p true 0 5 := fun t => c371 h _x27 t _x31 h7 _x33 h11
  have h13 : ¬ p true 0 1 := fun t => c287 h _x27 t _x31 h3 _x33 h11
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c1061 h h13 t _x24 h12 _x30 _x34 _x37 _x40)
  have h15 : ¬ p true 3 5 := fun t => c327 h _x27 h14 _x33 t _x31 h10
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h15)
  have h17 : ¬ p false 0 2 := fun t => c44 h t _x1 _x8 h16 h4 h1
  have h18 : ¬ p false 0 6 := fun t => c506 h t _x1 _x8 h16 h4 _x20
  exact c1580 h h17 _x7 h5 h2 h18 h8 h9 _x21
theorem c14095 (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c14063 h t _x10 _x37 _x29 _x7)
  have h1 : ¬ p true 0 3 := fun t => c14029 h t _x10 _x37 _x29 _x7
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c14090 h t _x21 _x10 _x37 _x29 _x7)
  have h12 : ¬ p true 4 5 := fun t => c483 h h6 h11 t h3 h9 h5
  have h13 : ¬ p true 2 4 := fun t => c475 h h6 h11 t h9 h3 h10
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c14093 h t _x21 _x10 _x37 _x29 _x7)
  have h16 : ¬ p false 2 5 := fun t => c38 h h2 h15 h8 h7 h14 t
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h18 : ¬ p true 1 4 := fun t => c471 h h6 h11 t h3 h17 h5
  have h19 : ¬ p false 4 6 := fun t => c14094 h t h18 h15 h13 h12 _x21 h0 h1 h2 h3 h6 _x37 h8 _x7
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  have h21 : ¬ p true 0 5 := fun t => c489 h t h11 h20 h5 h9 h3
  have h22 : ¬ p true 0 2 := fun t => c437 h h11 t h9 h3 h10 h20
  have h23 : ¬ p true 0 1 := fun t => c409 h h11 t h3 h17 h5 h20
  exact c1061 h h23 h22 h1 h21 h18 h13 _x37 h12
theorem c14096 (_x34 : ¬ p true 2 4) (_x12 : ¬ p false 2 3) (_x9 : ¬ p false 1 4) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x11 : ¬ p false 1 6) (_x25 : ¬ p true 0 4) (_x21 : p false 5 6) (_x33 : p true 2 3) (_x3 : p false 0 3) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 3 5 := fun t => c291 h _x27 h2 h0 t _x33 h1
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : ¬ p false 0 2 := fun t => c644 h _x3 t h7 _x20 _x21 h4
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c1169 h _x1 _x9 _x10 _x11 h8 _x12 t _x15)
  have h11 : ¬ p false 3 6 := fun t => c704 h h6 _x3 t _x21 h10 h7
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 0 5 := fun t => c371 h _x27 t h0 _x28 _x33 h12
  have h14 : ¬ p true 4 6 := fun t => c177 h h9 h2 h5 t h12 _x33
  have h15 : ¬ p true 2 5 := fun t => c287 h _x27 h2 h0 t _x33 h12
  have h16 : ¬ p true 5 6 := fun t => c297 h h9 h2 h0 t h12 _x33
  exact c1793 h _x25 _x34 _x37 h14 h13 h15 h3 h16
theorem c14097 (_x13 : p false 2 4) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x12 : ¬ p false 2 3) (_x9 : ¬ p false 1 4) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x11 : ¬ p false 1 6) (_x21 : p false 5 6) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) : False := by
  have h0 : ¬ p false 0 2 := fun t => c644 h _x3 t _x13 _x20 _x21 _x17
  have h1 : ¬ p false 2 5 := fun t => c702 h _x5 _x3 _x18 _x20 _x13 t
  exact c1169 h _x1 _x9 _x10 _x11 h0 _x12 h1 _x15
theorem c14098 (_x20 : p false 4 6) (_x25 : ¬ p true 0 4) (_x21 : p false 5 6) (_x33 : p true 2 3) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p false 1 6 := fun t => c596 h _x5 h1 h0 _x8 t _x21
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : ¬ p false 0 1 := fun t => c504 h _x5 t _x8 h0 _x20 _x21
  have h6 : ¬ p false 1 4 := fun t => c552 h _x5 _x3 _x8 t _x20 _x21
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h8 : ¬ p false 2 3 := fun t => c14057 h _x20 h5 h1 _x21 t _x3 _x5 _x10 _x15 h0 _x8
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h10 : ¬ p true 3 5 := fun t => c291 h _x27 h7 h3 t _x33 h4
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c14096 h t h8 h6 h5 _x20 h2 _x25 _x21 _x33 _x3 _x10 _x15 _x27 _x37 _x28)
  have h13 : ¬ p true 3 6 := fun t => c167 h _x27 h7 h9 h12 _x33 t
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p false 2 4 := fun t => c14097 h t h14 h11 h8 h6 h5 _x20 h2 _x21 _x3 _x5 _x10 _x15
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c1170 h h5 h6 _x10 h2 t h8 h15 _x15)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c1167 h h5 h6 _x10 h2 h8 h15 t _x15)
  exact c656 h _x3 h16 h17 _x21 _x20 h0
theorem c14099 (_x2 : p false 0 2) (_x13 : p false 2 4) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x21 : p false 5 6) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c640 h _x3 _x2 _x13 _x19 _x21 t
  have h1 : ¬ p false 0 6 := fun t => c634 h t _x2 _x13 _x16 _x17 _x21
  have h2 : ¬ p false 1 4 := fun t => c90 h _x5 _x2 _x13 t _x8 _x17
  exact c1376 h _x1 _x7 h2 _x10 h1 _x15 h0 _x20
theorem c14100 (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x13 : p false 2 4) (_x19 : p false 4 5) (_x11 : ¬ p false 1 6) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c588 h _x5 _x4 t _x8 _x18 _x21
  have h1 : ¬ p false 2 3 := fun t => c708 h _x5 _x4 _x13 t _x18 _x21
  have h2 : ¬ p false 2 5 := fun t => c704 h _x4 _x3 _x18 _x21 t _x13
  exact c7549 h _x10 h2 _x2 _x18 _x15 _x11 _x4 _x19 _x21 h1 h0
theorem c14101 (_x34 : ¬ p true 2 4) (_x1 : ¬ p false 0 1) (_x25 : ¬ p true 0 4) (_x21 : p false 5 6) (_x33 : p true 2 3) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 3 5 := fun t => c291 h _x27 h2 h0 t _x33 h1
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p false 4 6 := fun t => c14098 h t _x25 _x21 _x33 _x3 _x5 _x10 _x15 _x27 _x37 _x8 h6
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : ¬ p true 4 5 := fun t => c14058 h t h7 _x1 h9 _x21 h8 _x3 _x5 _x10 _x15 _x27 h5 _x8 _x7
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p false 1 6 := fun t => c596 h _x5 h9 h5 _x8 t _x21
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h14 : ¬ p false 0 2 := fun t => c14099 h t h13 h4 h11 _x1 h7 _x21 _x3 _x5 _x10 _x15 h5 _x8 _x7
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : ¬ p false 3 6 := fun t => c14100 h t h14 h13 h11 h12 h9 _x21 _x3 _x5 _x10 _x15 _x8
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h18 : ¬ p true 0 5 := fun t => c371 h _x27 t h0 h6 _x33 h17
  have h19 : ¬ p true 1 4 := fun t => c177 h h15 h2 t h8 h17 _x33
  have h20 : ¬ p true 2 5 := fun t => c287 h _x27 h2 h0 t _x33 h17
  have h21 : ¬ p true 5 6 := fun t => c297 h h15 h2 h0 t h17 _x33
  exact c1808 h _x25 h19 _x34 _x37 h18 h20 h3 h21
theorem c14102 (_x13 : p false 2 4) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c704 h _x4 _x3 t _x21 _x14 _x13
  have h1 : ¬ p false 0 6 := fun t => c682 h t _x3 _x16 _x13 _x14 _x21
  have h2 : ¬ p false 1 4 := fun t => c110 h _x5 _x3 _x8 t _x13 _x14
  exact c1376 h _x1 _x7 h2 _x10 h1 _x15 h0 _x20
theorem c14103 (_x2 : p false 0 2) (_x14 : p false 2 5) (_x34 : p true 2 4) (_x17 : p false 3 5) (_x22 : p true 0 1) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x33 : p true 2 3) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c654 h _x4 _x2 _x14 _x21 t _x16
  have h1 : ¬ p false 1 4 := fun t => c102 h _x4 _x2 _x14 _x17 _x8 t
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  exact c167 h _x27 _x22 h3 _x34 _x33 h2
theorem c14104 (_x1 : ¬ p false 0 1) (_x25 : ¬ p true 0 4) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h5 : ¬ p true 0 3 := fun t => c14029 h t _x10 _x37 _x29 _x7
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c14063 h t _x10 _x37 _x29 _x7)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c14095 h t _x10 _x37 _x29 _x7)
  have h9 : ¬ p false 4 6 := fun t => c14098 h t _x25 h8 h7 h6 h4 _x10 h3 h2 _x37 h1 h0
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h13 : ¬ p false 1 6 := fun t => c596 h h4 h12 h11 h1 t h8
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h17 : ¬ p true 4 5 := fun t => c14058 h t h9 _x1 h12 h8 h10 h6 h4 _x10 h3 h2 h11 h1 _x7
  have h18 : ¬ p true 3 5 := fun t => c291 h h2 h16 h14 t h7 h15
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h18)
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c14101 h t _x1 _x25 h8 h7 h6 h4 _x10 h3 h2 _x37 h1 _x7)
  have h21 : ¬ p true 0 5 := fun t => c491 h h2 t h14 h0 h20 h10
  have h22 : ¬ p true 2 5 := fun t => c407 h h2 h16 h14 t h20 h10
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h22)
  have h24 : ¬ p false 2 4 := fun t => c14102 h t h23 _x1 h9 h12 h8 h6 h4 _x10 h3 h11 h1 _x7
  have h25 : ¬ p false 0 2 := fun t => c14103 h t h23 h20 h19 h16 h12 h8 h7 h2 h11 h1
  have h26 : p true 0 2 := Classical.byContradiction (fun t => c2 h h25 t)
  have h27 : ¬ p true 5 6 := fun t => c417 h h26 h16 h14 t h10 h20
  have h28 : ¬ p false 0 6 := fun t => c12129 h h26 h22 h17 h15 h23 h12 h7 h19 h14 h16 h10 _x29 t
  have h29 : p true 3 6 := Classical.byContradiction (fun t => c1698 h h5 _x29 _x37 t h21 h22 h17 h27)
  have h30 : ¬ p true 1 4 := fun t => c167 h h2 h16 t h20 h7 h29
  have h31 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h30)
  have h32 : ¬ p false 3 6 := fun t => c588 h h4 h12 h31 h1 t h8
  have h33 : ¬ p false 2 3 := fun t => c132 h h4 h12 h31 h1 t h23
  exact c1586 h h25 _x7 h33 h24 h28 h13 h32 h9
theorem c14105 (_x13 : p false 2 4) (_x18 : ¬ p false 3 6) (_x6 : ¬ p false 0 6) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x11 : ¬ p false 1 6) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 5 := fun t => c38 h _x5 _x1 _x8 _x16 _x13 t
  have h1 : ¬ p false 2 3 := fun t => c34 h _x5 _x1 _x8 t _x13 _x19
  exact c1581 h _x2 _x7 h1 h0 _x6 _x11 _x18 _x20
theorem c14106 (_x25 : ¬ p true 0 4) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c14095 h t _x10 _x37 _x29 _x7)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c14063 h t _x10 _x37 _x29 _x7)
  have h2 : ¬ p true 0 3 := fun t => c14029 h t _x10 _x37 _x29 _x7
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : ¬ p false 1 6 := fun t => c596 h h4 h11 h8 h9 t h0
  have h13 : ¬ p false 4 6 := fun t => c14098 h t _x25 h0 h1 h3 h4 _x10 h6 h7 _x37 h9 h10
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c14104 h t _x25 _x10 _x37 _x29 _x7)
  have h16 : ¬ p false 0 2 := fun t => c4881 h h11 h3 h15 t
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h18 : ¬ p true 4 5 := fun t => c435 h h7 h17 h10 h5 t h14
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h20 : ¬ p false 0 6 := fun t => c502 h t h15 h9 h8 h19 h0
  have h21 : ¬ p false 3 6 := fun t => c512 h h11 h15 h9 t h0 h19
  have h22 : ¬ p false 2 4 := fun t => c14105 h t h21 h20 h19 h16 h15 h13 h12 h4 h8 h9 _x7
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c1576 h h16 _x7 h22 t h20 h12 h21 h13)
  have h24 : p false 2 3 := Classical.byContradiction (fun t => c1586 h h16 _x7 t h22 h20 h12 h21 h13)
  exact c36 h h11 h15 h9 h24 h23 h19
theorem c14107 (_x20 : p false 4 6) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c14106 h t _x10 _x37 _x29 _x7)
  have h6 : ¬ p true 4 5 := fun t => c483 h h4 h5 t h0 h3 h2
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c14095 h t _x10 _x37 _x29 _x7)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c14063 h t _x10 _x37 _x29 _x7)
  have h10 : ¬ p true 0 3 := fun t => c14029 h t _x10 _x37 _x29 _x7
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h15 : ¬ p false 1 4 := fun t => c552 h h12 h11 h14 t _x20 h8
  have h16 : ¬ p false 1 6 := fun t => c14028 h _x20 h7 h8 t _x17 h12 h1 h13 h14 _x7
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h19 : ¬ p true 3 6 := fun t => c251 h h4 h5 h17 h3 h9 t
  have h20 : ¬ p true 2 5 := fun t => c471 h h4 h5 h17 h0 t h2
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h23 : ¬ p false 0 2 := fun t => c652 h h11 t h22 h7 _x20 h21
  have h24 : ¬ p false 2 4 := fun t => c702 h h12 h11 h21 _x20 t h22
  have h25 : p true 0 2 := Classical.byContradiction (fun t => c2 h h23 t)
  have h26 : p true 2 4 := Classical.byContradiction (fun t => c13 h h24 t)
  have h27 : ¬ p true 5 6 := fun t => c465 h h5 h25 h2 t h0 h17
  have h28 : ¬ p true 0 5 := fun t => c481 h t h5 h26 h2 h18 h0
  exact c1698 h h10 _x29 _x37 h19 h28 h20 h6 h27
theorem c14108 (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c14106 h t _x10 _x37 _x29 _x7)
  have h6 : ¬ p true 4 5 := fun t => c483 h h4 h5 t h0 h3 h2
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c14095 h t _x10 _x37 _x29 _x7)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c14063 h t _x10 _x37 _x29 _x7)
  have h10 : ¬ p true 0 3 := fun t => c14029 h t _x10 _x37 _x29 _x7
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h16 : ¬ p true 3 5 := fun t => c291 h h4 h15 h0 t h9 h2
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  have h18 : ¬ p false 4 6 := fun t => c14107 h t h17 _x10 _x37 _x29 _x7
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h20 : ¬ p true 0 5 := fun t => c489 h t h5 h19 h2 h3 h0
  have h21 : ¬ p true 2 5 := fun t => c409 h h5 h15 h0 t h2 h19
  have h22 : ¬ p true 3 6 := fun t => c145 h h5 h15 h3 h9 t h19
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c1698 h h10 _x29 _x37 h22 h20 h21 h6 t)
  have h24 : ¬ p true 2 4 := fun t => c475 h h4 h5 t h3 h0 h23
  have h25 : ¬ p true 0 2 := fun t => c14092 h t h16 h15 h24 h6 h5 h23 h9 h10 h0 h2 _x29 h3
  have h26 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h24)
  have h27 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h25)
  exact c14099 h h27 h26 h17 h7 _x1 h18 h8 h11 h12 _x10 h1 h13 h14 _x7
theorem c14109 (_x34 : ¬ p true 2 4) (_x26 : ¬ p true 0 5) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x40 : ¬ p true 4 5) (_x25 : p true 0 4) (_x24 : ¬ p true 0 3) (_x5 : p false 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p false 2 5 := fun t => c38 h _x5 _x1 _x8 h0 h1 t
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : ¬ p true 1 4 := fun t => c471 h _x27 _x25 t _x31 h3 _x36
  have h5 : ¬ p true 0 1 := fun t => c409 h _x25 t _x31 h3 _x36 _x41
  have h6 : ¬ p true 0 2 := fun t => c453 h _x25 t h3 _x31 _x32 _x41
  exact c1061 h h5 h6 _x24 _x26 h4 _x34 _x37 _x40
theorem c14110 (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h8 : ¬ p true 0 3 := fun t => c14029 h t _x10 _x37 _x29 _x7
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c14063 h t _x10 _x37 _x29 _x7)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c14095 h t _x10 _x37 _x29 _x7)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c14106 h t _x10 _x37 _x29 _x7)
  have h13 : ¬ p true 4 5 := fun t => c483 h h2 h12 t h6 h5 h1
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c14108 h t _x10 _x37 _x29 _x7)
  have h16 : ¬ p false 4 6 := fun t => c504 h h7 h15 h4 h3 t h11
  have h17 : ¬ p false 1 6 := fun t => c548 h h9 h15 t h11 h14 h3
  have h18 : ¬ p false 0 6 := fun t => c502 h t h15 h4 h3 h14 h11
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h21 : ¬ p true 0 5 := fun t => c489 h t h12 h19 h1 h5 h6
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c14109 h t h21 h20 h19 h15 h13 h12 h8 h7 h6 h1 h2 _x37 h4)
  have h23 : ¬ p true 5 6 := fun t => c475 h h2 h12 h22 h5 h6 t
  have h24 : ¬ p true 2 5 := fun t => c479 h h2 h12 h22 t h6 h20
  have h25 : p true 3 6 := Classical.byContradiction (fun t => c1698 h h8 _x29 _x37 t h21 h24 h13 h23)
  have h26 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h24)
  have h27 : ¬ p true 1 4 := fun t => c251 h h2 h12 t h5 h10 h25
  have h28 : ¬ p false 2 4 := fun t => c38 h h7 h15 h4 h3 t h26
  have h29 : ¬ p false 0 2 := fun t => c40 h t h15 h4 h3 h14 h26
  have h30 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h27)
  have h31 : ¬ p false 3 6 := fun t => c516 h h7 h15 h30 h3 t h11
  have h32 : ¬ p false 2 3 := fun t => c50 h h7 h15 h30 h3 t h26
  exact c1586 h h29 _x7 h32 h28 h18 h17 h31 h16
theorem c14116 (_x2 : p false 0 2) (_x11 : ¬ p false 1 6) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 5 := fun t => c98 h _x4 _x2 t _x10 _x8 _x16
  have h1 : ¬ p false 4 5 := fun t => c84 h _x4 _x2 _x12 _x8 _x10 t
  have h2 : ¬ p false 1 4 := fun t => c88 h _x4 _x2 _x12 _x17 _x10 t
  exact c1324 h _x1 _x7 h2 _x11 _x5 h0 h1 _x21
theorem c14117 (_x35 : p true 2 5) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 5 := fun t => c273 h _x24 _x22 _x28 _x36 _x42 t
  have h1 : ¬ p true 3 6 := fun t => c269 h _x24 _x22 _x28 _x35 _x42 t
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c13558 h _x34 _x25 h0 h1 _x33 t _x42 _x26 _x23 _x29 _x28)
  have h3 : ¬ p true 4 6 := fun t => c387 h _x27 _x22 _x28 _x35 h2 t
  have h4 : ¬ p true 1 4 := fun t => c399 h _x27 _x22 t h2 _x35 _x36
  exact c1640 h _x29 _x33 h0 h1 _x25 h4 _x34 h3
theorem c14118 (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x5 : ¬ p false 0 5) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h7 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p true 3 5 := fun t => c273 h _x24 h2 h12 h8 h5 t
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c854 h t h6 h14 h0 h1 _x20
  have h16 : ¬ p false 0 2 := fun t => c14116 h t h15 h14 h0 _x1 _x5 h4 _x21 h6 h10 h11 _x7
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h18 : ¬ p true 2 5 := fun t => c14117 h t h17 _x24 _x33 _x34 h2 h3 _x25 h5 h8 h9 _x29 h12
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h20 : ¬ p false 3 6 := fun t => c822 h h6 h11 t _x20 h1 h19
  have h21 : ¬ p false 0 3 := fun t => c112 h h4 t h11 h6 h19 h1
  exact c1130 h _x1 h16 h21 _x5 h15 h7 h20 _x21
theorem c14119 (_x2 : p false 0 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x5 : ¬ p false 0 5) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p true 0 3 := fun t => c14118 h t _x33 _x34 _x1 _x20 _x5 _x25 _x21 _x37 _x29 _x7
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : ¬ p false 2 5 := fun t => c112 h h1 h5 h0 h2 t h3
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h12 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h17 : ¬ p false 4 5 := fun t => c84 h h1 _x2 h8 h0 h2 t
  have h18 : ¬ p false 1 6 := fun t => c216 h h5 _x2 h3 _x20 t h0
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h21 : ¬ p false 3 5 := fun t => c14116 h _x2 h18 t h8 _x1 _x5 h1 _x21 h2 h15 h0 _x7
  have h22 : ¬ p true 4 6 := fun t => c387 h h14 h9 h16 h7 h19 t
  have h23 : ¬ p true 1 4 := fun t => c399 h h14 h9 t h19 h7 h13
  have h24 : ¬ p true 3 5 := fun t => c13890 h t h23 _x25 h22 _x34 h9 h11 h20 h10 h13 h14 _x29 h16
  exact c17 h h21 h24
theorem c14120 (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c14035 h _x35 t _x28 _x22 _x25 _x42 _x41 _x33 _x24 _x27 _x29)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c12827 h _x33 _x26 t _x36 _x24 _x41 _x34 _x22 _x25 _x28 _x29)
  exact c399 h _x27 _x22 h1 h0 _x35 _x36
theorem c14121 (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x5 : ¬ p false 0 5) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h6 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p true 0 3 := fun t => c14118 h t _x33 _x34 _x1 _x20 _x5 _x25 _x21 _x37 _x29 _x7
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : ¬ p false 2 5 := fun t => c112 h h3 h12 h9 h5 t h0
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h15 : ¬ p false 0 2 := fun t => c14119 h t _x33 _x34 _x1 _x20 _x5 _x25 _x21 _x37 _x29 _x7
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c14120 h t h14 h11 _x33 _x34 h1 h2 _x25 h4 h7 h8 _x29 h10)
  have h18 : ¬ p true 4 5 := fun t => c391 h h2 h1 h10 h7 h17 t
  have h19 : ¬ p true 1 4 := fun t => c405 h h16 h1 t h17 h4 h14
  exact c13907 h h19 h11 _x33 _x25 _x34 h18 h1 h2 h7 _x29 h10
theorem c14122 (_x24 : p true 0 3) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x33 : p true 2 3) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p true 3 6 := fun t => c265 h h3 h2 h1 _x33 t _x42
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p true 1 6 := fun t => c357 h h3 _x24 _x33 h1 t _x42
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p false 2 3 := fun t => c854 h h7 _x10 _x17 t _x13 _x20
  have h9 : ¬ p false 0 3 := fun t => c572 h _x4 t _x17 _x10 h7 _x20
  have h10 : ¬ p false 0 6 := fun t => c9037 h _x4 h5 t _x17 h1 _x24 h0 h7 _x10 h3
  exact c924 h _x1 h9 _x5 h10 _x7 h8 _x14 _x15
theorem c14123 (_x2 : p false 0 2) (_x11 : ¬ p false 1 6) (_x3 : p false 0 3) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 5 := fun t => c96 h _x3 _x2 _x13 t _x10 _x8
  have h1 : ¬ p false 1 4 := fun t => c92 h _x3 _x2 _x13 t _x10 _x17
  exact c1324 h _x1 _x7 h1 _x11 _x5 _x14 h0 _x21
theorem c14124 (_x41 : ¬ p true 4 6) (_x23 : p true 0 2) (_x32 : p true 1 6) (_x24 : ¬ p true 0 3) (_x35 : p true 2 5) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x34 : ¬ p true 2 4) (_x22 : p true 0 1) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c1648 h _x24 _x29 _x38 _x39 _x25 _x34 t _x41)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c13518 h _x39 _x24 t _x42 _x25 _x41 _x34 _x23 _x22 _x32 _x29)
  exact c399 h _x27 _x22 h1 h0 _x35 _x36
theorem c14125 (_x34 : ¬ p true 2 4) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x5 : ¬ p false 0 5) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h5 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c14121 h t _x34 _x1 _x20 _x5 _x25 _x21 _x37 _x29 _x7)
  have h12 : ¬ p true 3 6 := fun t => c265 h h1 h0 h9 h11 t h3
  have h13 : ¬ p true 3 5 := fun t => c263 h h7 h0 h9 h11 t h3
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h16 : ¬ p false 2 5 := fun t => c822 h h4 h8 h14 _x20 h10 t
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h18 : ¬ p true 0 3 := fun t => c14122 h t h16 h15 h11 h10 _x1 _x20 _x5 h2 h3 h4 h5 _x7
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h20 : ¬ p false 1 6 := fun t => c572 h h2 h19 h15 h4 t _x20
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h22 : ¬ p false 0 2 := fun t => c14123 h t h20 h19 h16 h15 h10 _x1 _x5 _x21 h4 h8 _x7
  have h23 : p true 0 2 := Classical.byContradiction (fun t => c2 h h22 t)
  have h24 : p true 4 6 := Classical.byContradiction (fun t => c14124 h t h23 h21 h18 h17 h13 h12 _x34 h0 _x25 h3 h6 h7 _x29)
  have h25 : ¬ p true 4 5 := fun t => c391 h h1 h0 h9 h6 h24 t
  exact c12101 h h17 h18 _x25 h25 h6 h21 h1 h11 h0 h24 _x29
theorem c14127 (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c1654 h _x24 _x29 _x33 t _x25 _x30 _x40 _x41)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c1659 h _x24 _x29 _x33 t _x25 _x30 _x40 _x41)
  exact c271 h _x26 _x22 _x28 _x36 h0 h1
theorem c14128 (_x33 : ¬ p true 2 3) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x5 : ¬ p false 0 5) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h9 : ¬ p false 0 2 := fun t => c84 h h4 t h8 h7 _x10 h1
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c14127 h t _x33 _x30 _x41 _x40 h2 h3 _x25 h6 _x29 _x28)
  have h11 : ¬ p true 3 5 := fun t => c273 h h10 h2 _x28 h6 h5 t
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c1639 h _x29 _x33 h11 t _x25 _x30 _x40 _x41)
  have h13 : ¬ p true 2 5 := fun t => c269 h h10 h2 _x28 t h5 h12
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c850 h t _x10 h14 h8 _x16 _x20
  have h16 : ¬ p false 0 3 := fun t => c120 h h4 t h8 h14 _x10 h0
  exact c8657 h _x21 h15 _x15 h16 _x5 _x1 h14 h9 h0 h8 _x10
theorem c14129 (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x5 : ¬ p false 0 5) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h4 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c14125 h t _x1 _x20 _x5 _x25 _x21 _x37 _x29 _x7)
  have h12 : ¬ p true 4 5 := fun t => c383 h h6 h10 h9 h11 t h2
  have h13 : ¬ p true 4 6 := fun t => c385 h h0 h10 h9 h11 t h2
  have h14 : ¬ p true 1 4 := fun t => c397 h h0 h10 t h11 h5 h2
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c14128 h t h14 h13 h12 _x1 _x20 _x5 _x25 _x21 h3 h4 h7 _x29 h9)
  have h17 : ¬ p true 3 6 := fun t => c265 h h0 h10 h9 h16 t h2
  have h18 : ¬ p true 3 5 := fun t => c263 h h6 h10 h9 h16 t h2
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h18)
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c1649 h t _x29 h18 h17 _x25 h14 h12 h13)
  have h22 : ¬ p false 0 6 := fun t => c602 h t h1 h15 h3 h8 h19
  have h23 : ¬ p true 1 6 := fun t => c357 h h0 h21 h16 h9 t h2
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  have h25 : ¬ p false 2 5 := fun t => c9157 h h19 h7 h22 _x1 h20 t h4 h24 h3 _x20
  have h26 : p false 2 4 := Classical.byContradiction (fun t => c9127 h t h7 _x20 h22 h19 _x1 h20 h25 h4 h24 h3 h15)
  exact c14122 h h21 h25 h20 h16 h26 _x1 _x20 _x5 h1 h2 h3 h4 _x7
theorem c14130 (_x24 : p true 0 3) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 5 := fun t => c363 h _x27 _x24 _x38 t _x28 _x36
  have h1 : ¬ p true 0 1 := fun t => c273 h _x24 t _x28 _x36 _x42 _x38
  have h2 : ¬ p true 1 6 := fun t => c321 h _x24 _x23 _x28 t _x42 _x38
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c1295 h h1 _x29 h0 h2 _x25 _x34 _x37 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c1296 h h1 _x29 h0 h2 _x25 _x34 _x37 t)
  exact c665 h _x24 _x23 _x36 h3 h4 _x38
theorem c14131 (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x1 : p false 0 1) (_x20 : p false 4 6) (_x26 : p true 0 5) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h5 : ¬ p false 3 5 := fun t => c62 h h1 _x1 _x10 t h4 h0
  have h6 : ¬ p false 2 5 := fun t => c58 h h1 _x1 _x10 t h4 h2
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h9 : ¬ p false 0 2 := fun t => c4666 h _x20 h4 h0 h6 h3 h1 t _x1
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : ¬ p true 0 3 := fun t => c14130 h t h10 h7 _x34 _x25 _x42 _x36 _x27 _x37 _x29 _x28
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : ¬ p false 4 5 := fun t => c66 h h12 _x1 _x10 t h0 h4
  have h14 : ¬ p false 1 6 := fun t => c186 h h12 _x1 t _x20 h0 h4
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h17 : ¬ p true 1 4 := fun t => c455 h _x27 h10 h8 h15 t h16
  have h18 : ¬ p true 4 6 := fun t => c439 h _x26 h10 _x28 h16 t h15
  have h19 : ¬ p true 3 6 := fun t => c319 h _x26 h10 _x28 h16 t h7
  exact c1655 h h11 _x29 _x33 h19 _x25 h17 _x34 h18
theorem c14132 (_x22 : p true 0 1) (_x24 : p true 0 3) (_x33 : p true 2 3) (_x1 : p false 0 1) (_x20 : p false 4 6) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 5 := fun t => c273 h _x24 _x22 _x28 _x36 _x42 t
  have h1 : ¬ p true 3 6 := fun t => c265 h _x26 _x22 _x28 _x33 t _x42
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  exact c528 h _x4 _x1 _x10 h2 h3 _x20
theorem c14133 (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x1 : p false 0 1) (_x20 : p false 4 6) (_x26 : p true 0 5) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c14131 h t _x34 _x1 _x20 _x26 _x25 _x42 _x10 _x36 _x27 _x37 _x29 _x28)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p true 1 5 := fun t => c355 h _x27 _x24 h0 _x28 t _x42
  have h3 : ¬ p true 1 6 := fun t => c357 h _x26 _x24 h0 _x28 t _x42
  have h4 : ¬ p true 0 1 := fun t => c14132 h t _x24 h0 _x1 _x20 _x26 h1 _x42 _x10 _x36 _x28
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c1295 h h4 _x29 h2 h3 _x25 _x34 _x37 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c1296 h h4 _x29 h2 h3 _x25 _x34 _x37 t)
  exact c679 h _x26 _x24 h0 _x36 h5 h6
theorem c14134 (_x22 : p true 0 1) (_x33 : p true 2 3) (_x1 : p false 0 1) (_x20 : p false 4 6) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x27 : p true 0 6) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c265 h _x26 _x22 _x28 _x33 t _x42
  have h1 : ¬ p true 3 5 := fun t => c263 h _x27 _x22 _x28 _x33 t _x42
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  exact c528 h _x4 _x1 _x10 h3 h2 _x20
theorem c14135 (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x3 : p false 0 3) (_x13 : p false 2 4) (_x1 : p false 0 1) (_x20 : p false 4 6) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h1 : ¬ p false 2 3 := fun t => c62 h _x4 _x1 _x10 _x17 t _x13
  have h2 : ¬ p false 3 6 := fun t => c528 h _x4 _x1 _x10 _x17 t _x20
  have h3 : ¬ p false 0 6 := fun t => c526 h t _x1 _x10 _x17 _x16 _x20
  have h4 : ¬ p false 1 6 := fun t => c572 h _x4 _x3 _x17 _x10 t _x20
  exact c1580 h h0 _x7 h1 _x14 h3 h4 h2 _x21
theorem c14136 (_x34 : ¬ p true 2 4) (_x20 : p false 4 6) (_x5 : ¬ p false 0 5) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c14129 h t _x20 _x5 _x25 _x21 _x37 _x29 _x7)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h5 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c14131 h t _x34 h0 _x20 h1 _x25 h3 h4 h6 h7 _x37 _x29 h10)
  have h13 : ¬ p true 0 3 := fun t => c14133 h t _x34 h0 _x20 h1 _x25 h3 h4 h6 h7 _x37 _x29 h10
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p false 2 5 := fun t => c112 h h2 h14 h9 h4 t h11
  have h16 : ¬ p false 0 2 := fun t => c4881 h h2 h14 h0 t
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h18 : ¬ p true 0 1 := fun t => c14134 h t h12 h0 _x20 h1 h2 h3 h4 h7 h10
  have h19 : ¬ p false 3 5 := fun t => c14135 h t h15 h14 h11 h0 _x20 h2 _x21 h4 h8 _x7
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c17 h h19 t)
  have h21 : ¬ p true 1 6 := fun t => c381 h h7 h1 h20 h12 h10 t
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : ¬ p false 2 3 := fun t => c186 h h14 h0 h22 _x20 h11 t
  have h24 : p false 4 5 := Classical.byContradiction (fun t => c1528 h h16 _x7 h23 h5 _x5 h19 t _x21)
  have h25 : ¬ p false 3 6 := fun t => c532 h h14 h0 h4 h24 _x20 t
  have h26 : p true 3 6 := Classical.byContradiction (fun t => c18 h h25 t)
  have h27 : ¬ p true 1 5 := fun t => c371 h h7 h1 t h10 h12 h26
  exact c13442 h _x34 h12 _x25 h27 h18 h26 h1 h21 h17 _x37 _x29
theorem c14137 (_x22 : p true 0 1) (_x35 : p true 2 5) (_x33 : ¬ p true 2 3) (_x24 : p true 0 3) (_x34 : p true 2 4) (_x26 : p true 0 5) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 5 := fun t => c273 h _x24 _x22 _x28 _x36 _x42 t
  have h1 : ¬ p true 3 6 := fun t => c269 h _x24 _x22 _x28 _x35 _x42 t
  have h2 : ¬ p true 4 5 := fun t => c383 h _x27 _x22 _x28 _x34 t _x42
  have h3 : ¬ p true 4 6 := fun t => c385 h _x26 _x22 _x28 _x34 t _x42
  have h4 : ¬ p true 1 4 := fun t => c397 h _x26 _x22 t _x34 _x36 _x42
  exact c1639 h _x29 _x33 h0 h1 _x25 h4 h2 h3
theorem c14138 (_x38 : p true 3 5) (_x22 : ¬ p true 0 1) (_x35 : p true 2 5) (_x24 : p true 0 3) (_x34 : p true 2 4) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 6 := fun t => c691 h _x27 _x24 _x38 _x35 _x34 t
  have h1 : ¬ p true 1 5 := fun t => c363 h _x27 _x24 _x38 t _x28 _x36
  have h2 : ¬ p true 1 6 := fun t => c365 h _x27 _x24 _x38 _x35 _x28 t
  have h3 : ¬ p true 4 5 := fun t => c695 h _x27 _x24 _x38 t _x34 _x36
  exact c1293 h _x22 _x29 h1 h2 _x25 _x37 h3 h0
theorem c14139 (_x33 : ¬ p true 2 3) (_x24 : p true 0 3) (_x34 : p true 2 4) (_x1 : p false 0 1) (_x20 : p false 4 6) (_x26 : p true 0 5) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : ¬ p false 2 5 := fun t => c58 h h0 _x1 _x10 t h2 h1
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : ¬ p true 0 1 := fun t => c14137 h t h4 _x33 _x24 _x34 _x26 _x25 _x42 _x36 _x27 _x29 _x28
  have h6 : ¬ p true 3 5 := fun t => c14138 h t h5 h4 _x24 _x34 _x25 _x36 _x27 _x37 _x29 _x28
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c528 h h0 _x1 _x10 h7 t _x20
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p true 1 5 := fun t => c369 h _x26 _x24 h9 _x36 _x28 t
  have h11 : ¬ p true 4 5 := fun t => c13328 h _x24 _x26 _x34 _x37 h4 t _x42 h9
  have h12 : ¬ p true 4 6 := fun t => c703 h _x26 _x24 h9 t _x34 h4
  have h13 : ¬ p true 1 6 := fun t => c367 h _x26 _x24 h9 t _x28 h4
  exact c1293 h h5 _x29 h10 h13 _x25 _x37 h11 h12
theorem c14140 (_x24 : p true 0 3) (_x34 : p true 2 4) (_x1 : p false 0 1) (_x20 : p false 4 6) (_x26 : p true 0 5) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c14139 h t _x24 _x34 _x1 _x20 _x26 _x25 _x42 _x10 _x36 _x27 _x37 _x29 _x28)
  have h2 : ¬ p true 0 1 := fun t => c13829 h _x42 t h1 h0 _x34 _x1 _x10 _x26 _x27 _x28
  have h3 : ¬ p true 1 5 := fun t => c355 h _x27 _x24 h1 _x28 t _x42
  have h4 : ¬ p true 4 5 := fun t => c671 h _x27 _x24 h1 _x34 t _x42
  have h5 : ¬ p true 1 6 := fun t => c357 h _x26 _x24 h1 _x28 t _x42
  have h6 : ¬ p true 4 6 := fun t => c673 h _x26 _x24 h1 _x34 t _x42
  exact c1293 h h2 _x29 h3 h5 _x25 _x37 h4 h6
theorem c14141 (_x22 : p true 0 1) (_x35 : p true 2 5) (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x34 : p true 2 4) (_x26 : p true 0 5) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c383 h _x27 _x22 _x28 _x34 t _x42
  have h1 : ¬ p true 4 6 := fun t => c385 h _x26 _x22 _x28 _x34 t _x42
  exact c14035 h _x35 h0 _x28 _x22 _x25 _x42 h1 _x33 _x24 _x27 _x29
theorem c14142 (_x40 : p true 4 5) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x34 : p true 2 4) (_x1 : p false 0 1) (_x20 : p false 4 6) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 1 6 := fun t => c501 h _x27 h2 _x40 _x34 h3 t
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p false 2 4 := fun t => c186 h _x3 _x1 h5 _x20 t _x12
  have h7 : ¬ p false 3 5 := fun t => c572 h _x4 _x3 t _x10 h5 _x20
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c1523 h h0 _x7 h6 _x15 _x5 h7 t _x21)
  have h10 : ¬ p true 3 6 := fun t => c639 h _x27 h1 _x34 _x40 h8 t
  have h11 : ¬ p false 3 6 := fun t => c532 h _x3 _x1 _x10 h9 _x20 t
  exact c18 h h11 h10
theorem c14143 (_x33 : ¬ p true 2 3) (_x20 : p false 4 6) (_x5 : ¬ p false 0 5) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c14129 h t _x20 _x5 _x25 _x21 _x37 _x29 _x7)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c14136 h t _x20 _x5 _x25 _x21 _x37 _x29 _x7)
  have h10 : ¬ p true 0 3 := fun t => c14140 h t h9 h0 _x20 h8 _x25 h7 h6 h5 h3 _x37 _x29 h2
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : ¬ p false 0 2 := fun t => c4881 h h1 h11 h0 t
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h17 : ¬ p false 2 5 := fun t => c58 h h1 h0 h6 t h16 h14
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h19 : ¬ p true 0 1 := fun t => c14141 h t h18 _x33 h10 h9 h8 _x25 h7 h3 _x29 h2
  have h20 : ¬ p true 4 5 := fun t => c14142 h t h16 h11 h9 h0 _x20 _x5 h1 _x21 h6 h4 h3 _x7
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h20)
  have h22 : ¬ p false 2 4 := fun t => c66 h h11 h0 h6 h21 t h16
  have h23 : ¬ p false 3 6 := fun t => c532 h h11 h0 h6 h21 _x20 t
  have h24 : ¬ p false 0 6 := fun t => c554 h t h11 h15 h6 h21 _x20
  have h25 : p true 3 6 := Classical.byContradiction (fun t => c18 h h23 t)
  have h26 : p false 1 6 := Classical.byContradiction (fun t => c1575 h h12 _x7 h22 h17 h24 t h23 _x21)
  have h27 : ¬ p false 3 5 := fun t => c572 h h1 h11 t h6 h26 _x20
  have h28 : p true 3 5 := Classical.byContradiction (fun t => c17 h h27 t)
  have h29 : ¬ p true 1 6 := fun t => c319 h h8 h13 h2 t h25 h28
  have h30 : ¬ p true 4 6 := fun t => c643 h h8 h13 h9 t h25 h28
  have h31 : ¬ p true 1 5 := fun t => c13961 h _x33 h20 h30 h26 _x5 t _x37 _x29 _x7
  exact c1293 h h19 _x29 h31 h29 _x25 _x37 h20 h30
theorem c14144 (_x40 : p true 4 5) (_x33 : p true 2 3) (_x3 : p false 0 3) (_x34 : p true 2 4) (_x1 : p false 0 1) (_x20 : p false 4 6) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 1 6 := fun t => c501 h _x27 h1 _x40 _x34 h2 t
  have h4 : ¬ p true 3 6 := fun t => c739 h _x27 h1 _x40 _x34 _x33 t
  have h5 : ¬ p false 2 3 := fun t => c14142 h _x40 t _x3 _x34 _x1 _x20 _x5 _x4 _x21 _x10 _x15 _x27 _x7
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h8 : ¬ p false 3 5 := fun t => c572 h _x4 _x3 t _x10 h6 _x20
  have h9 : ¬ p false 4 5 := fun t => c580 h _x4 _x3 h7 h6 _x10 t
  exact c1528 h h0 _x7 h5 _x15 _x5 h8 h9 _x21
theorem c14145 (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x18 : ¬ p false 3 6) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x20 : p false 4 6) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 6 := fun t => c572 h _x4 _x3 _x17 _x10 t _x20
  have h1 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c1575 h h1 _x7 t _x14 _x6 h0 _x18 _x21)
  exact c14135 h _x17 _x14 _x3 h2 _x1 _x20 _x4 _x21 _x10 _x16 _x7
theorem c14146 (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x18 : ¬ p false 3 6) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x20 : p false 4 6) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h1 : ¬ p false 1 6 := fun t => c572 h _x4 _x3 _x17 _x10 t _x20
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14145 h t _x17 _x6 _x18 _x3 _x1 _x20 _x4 _x21 _x10 _x16 _x7)
  have h3 : ¬ p false 2 4 := fun t => c60 h _x3 _x1 _x10 h2 t _x16
  have h4 : ¬ p false 2 3 := fun t => c58 h _x4 _x1 _x10 h2 t _x16
  exact c1585 h h0 _x7 h4 h3 _x6 h1 _x18 _x21
theorem c14147 (_x20 : p false 4 6) (_x5 : ¬ p false 0 5) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h4 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c14129 h t _x20 _x5 _x25 _x21 _x37 _x29 _x7)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c14136 h t _x20 _x5 _x25 _x21 _x37 _x29 _x7)
  have h12 : ¬ p true 0 3 := fun t => c14140 h t h11 h10 _x20 h0 _x25 h2 h3 h5 h6 _x37 _x29 h9
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c14143 h t _x20 _x5 _x25 _x21 _x37 _x29 _x7)
  have h15 : ¬ p true 0 1 := fun t => c13829 h h2 t h14 h1 h11 h10 h3 h0 h6 h9
  have h16 : ¬ p true 4 5 := fun t => c14144 h t h14 h13 h11 h10 _x20 _x5 h1 _x21 h3 h4 h6 _x7
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h18 : ¬ p false 3 6 := fun t => c532 h h13 h10 h3 h17 _x20 t
  have h19 : ¬ p false 0 6 := fun t => c554 h t h13 h8 h3 h17 _x20
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h21 : ¬ p true 1 5 := fun t => c371 h h6 h0 t h9 h14 h20
  have h22 : ¬ p false 3 5 := fun t => c14146 h t h19 h18 h13 h10 _x20 h1 _x21 h3 h7 _x7
  have h23 : p true 3 5 := Classical.byContradiction (fun t => c17 h h22 t)
  have h24 : ¬ p true 4 6 := fun t => c735 h h6 h0 h23 h14 h11 t
  have h25 : ¬ p true 1 6 := fun t => c381 h h6 h0 h23 h14 h9 t
  exact c1293 h h15 _x29 h21 h25 _x25 _x37 h16 h24
theorem c14148 (_x33 : ¬ p true 2 3) (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x5 : ¬ p false 0 5) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p true 3 5 := fun t => c273 h _x24 h0 _x28 h2 h1 t
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h7 : ¬ p true 4 5 := fun t => c391 h h6 h0 _x28 h2 h5 t
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p true 2 4 := fun t => c385 h h6 h0 _x28 t h5 h1
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h14 : ¬ p false 0 2 := fun t => c84 h h11 t h13 h12 _x10 h8
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : ¬ p true 2 5 := fun t => c14117 h t h15 _x24 _x33 h9 h0 h6 _x25 h1 h2 _x27 _x29 _x28
  have h17 : ¬ p true 1 4 := fun t => c433 h h6 h15 _x28 t h5 h1
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h20 : ¬ p false 0 3 := fun t => c112 h h11 t h12 _x10 h18 h10
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c1129 h _x1 h14 h20 _x5 t _x15 _x20 _x21)
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c1127 h _x1 h14 h20 _x5 _x15 t _x20 _x21)
  exact c830 h h21 h19 h10 h18 h4 h22
theorem c14149 (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x5 : ¬ p false 0 5) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 4 6 := fun t => c14147 h t _x5 _x25 _x21 _x37 _x29 _x7
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 4 5 := fun t => c391 h h5 h6 h2 h1 h4 t
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h10 : ¬ p true 2 4 := fun t => c385 h h5 h6 h2 t h4 h9
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h16 : ¬ p true 3 5 := fun t => c273 h _x24 h6 h2 h1 h9 t
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c14148 h t _x24 _x1 h3 _x5 _x25 _x21 h13 h0 h14 _x29 h2)
  have h19 : ¬ p true 1 6 := fun t => c357 h h5 _x24 h18 h2 t h9
  have h20 : ¬ p true 3 6 := fun t => c265 h h5 h6 h2 h18 t h9
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h20)
  have h23 : ¬ p false 0 6 := fun t => c598 h t h12 h15 h17 h13 h21
  have h24 : ¬ p false 0 3 := fun t => c580 h h12 t h22 h21 h13 h8
  have h25 : ¬ p false 2 3 := fun t => c858 h h21 h13 h8 h11 t h22
  have h26 : ¬ p false 2 5 := fun t => c852 h h21 h13 t h11 h15 h22
  exact c924 h _x1 h24 _x5 h23 _x7 h25 h26 h0
theorem c14150 (_x1 : ¬ p false 0 1) (_x5 : ¬ p false 0 5) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c14147 h t _x5 _x25 _x21 _x37 _x29 _x7
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h6 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p true 2 4 := fun t => c385 h h2 h11 h10 t h1 h4
  have h13 : ¬ p true 4 5 := fun t => c391 h h2 h11 h10 h7 h1 t
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h15 : ¬ p true 0 3 := fun t => c14149 h t _x1 _x5 _x25 _x21 _x37 _x29 _x7
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : ¬ p false 2 5 := fun t => c112 h h3 h16 h9 h5 t h14
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h19 : ¬ p true 1 4 := fun t => c495 h h8 h2 h18 h10 t h1
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c13907 h h19 h15 t _x25 h12 h13 h11 h2 h7 _x29 h10)
  have h21 : ¬ p true 3 6 := fun t => c265 h h2 h11 h10 h20 t h4
  have h22 : ¬ p true 3 5 := fun t => c263 h h8 h11 h10 h20 t h4
  exact c1651 h h15 _x29 h22 h21 _x25 h19 h12 h13
theorem c14151 (_x12 : p false 2 3) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x5 : ¬ p false 0 5) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p false 2 5 := fun t => c58 h h1 _x1 _x10 t _x12 h3
  have h6 : ¬ p false 3 5 := fun t => c62 h h1 _x1 _x10 t _x12 h0
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h9 : ¬ p true 1 6 := fun t => c365 h _x27 _x24 h8 h7 _x28 t
  have h10 : ¬ p true 0 2 := fun t => c14130 h _x24 t h8 _x34 _x25 _x42 h2 _x27 _x37 _x29 _x28
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h13 : ¬ p false 3 6 := fun t => c182 h h1 _x1 h11 t _x12 h0
  have h14 : ¬ p false 0 6 := fun t => c256 h t h1 h0 _x12 h4 h11
  have h15 : ¬ p false 4 5 := fun t => c84 h h1 h12 _x12 h4 _x10 t
  exact c1868 h _x5 h5 h6 h15 h14 _x15 h13 _x20
theorem c14152 (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x5 : ¬ p false 0 5) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p false 2 3 := fun t => c14151 h t _x34 _x24 _x1 _x20 _x5 _x25 _x42 _x10 _x15 _x27 _x37 _x29 _x28
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p true 1 5 := fun t => c355 h _x27 _x24 h5 _x28 t _x42
  have h7 : ¬ p true 1 6 := fun t => c357 h h1 _x24 h5 _x28 t _x42
  have h8 : ¬ p true 4 5 := fun t => c679 h h1 _x24 h5 h3 h0 t
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1296 h t _x29 h6 h7 _x25 _x34 _x37 h8)
  have h12 : ¬ p true 3 5 := fun t => c273 h _x24 h11 _x28 h3 _x42 t
  have h13 : ¬ p true 3 6 := fun t => c265 h h1 h11 _x28 h5 t _x42
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  exact c540 h h2 _x1 h9 h15 h14 h10
theorem c14153 (_x24 : p true 0 3) (_x5 : ¬ p false 0 5) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c14150 h t _x5 _x25 _x21 _x37 _x29 _x7)
  have h1 : ¬ p false 4 6 := fun t => c14147 h t _x5 _x25 _x21 _x37 _x29 _x7
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h7 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c14152 h t _x24 h0 h1 _x5 _x25 h5 h6 h7 h8 _x37 _x29 h10)
  have h12 : ¬ p true 1 5 := fun t => c491 h h8 h3 t h10 h11 h2
  have h13 : ¬ p true 0 1 := fun t => c385 h h3 t h10 h11 h2 h5
  have h14 : ¬ p true 2 3 := fun t => c673 h h3 _x24 t h11 h2 h5
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p false 2 5 := fun t => c58 h h4 h0 h6 t h15 h9
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h18 : ¬ p true 1 4 := fun t => c495 h h8 h3 h17 h10 t h2
  have h19 : ¬ p true 3 6 := fun t => c703 h h3 _x24 t h2 h11 h17
  have h20 : ¬ p true 3 5 := fun t => c691 h h8 _x24 t h17 h11 h2
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h23 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h20)
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c1242 h h13 h18 h12 t h14 _x37 h20 h19)
  have h25 : ¬ p false 0 6 := fun t => c590 h t h4 h21 h6 h23 h22
  have h26 : ¬ p false 2 4 := fun t => c62 h h4 h0 h6 h23 h15 t
  have h27 : ¬ p false 0 2 := fun t => c88 h h4 t h15 h23 h6 h21
  have h28 : ¬ p true 4 5 := fun t => c501 h h8 h3 t h11 h10 h24
  have h29 : p false 1 6 := Classical.byContradiction (fun t => c1574 h h27 _x7 h26 h16 h25 t h1 _x21)
  have h30 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h28)
  exact c540 h h4 h0 h29 h22 h23 h30
theorem c14154 (_x12 : p false 2 3) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 2 5 := fun t => c112 h _x4 _x3 _x8 _x10 t _x13
  have h1 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : ¬ p false 4 5 := fun t => c66 h _x3 _x1 _x10 t _x13 _x12
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c12655 h _x13 _x3 h4 t _x9 h0 _x12 _x4 _x10 _x1 _x20 _x8)
  have h7 : ¬ p true 1 6 := fun t => c439 h _x26 h2 _x28 t h3 h5
  have h8 : ¬ p false 1 6 := fun t => c182 h _x4 _x1 t h6 _x12 _x13
  exact c11 h h8 h7
theorem c14155 (_x40 : p true 4 5) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x30 : ¬ p true 1 4) (_x23 : p true 0 2) (_x24 : ¬ p true 0 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 6 := fun t => c439 h _x26 _x23 _x28 t _x41 _x40
  have h1 : ¬ p true 0 1 := fun t => c387 h _x27 t _x28 _x35 _x40 _x41
  have h2 : ¬ p true 1 5 := fun t => c435 h _x27 _x23 _x28 t _x40 _x41
  have h3 : ¬ p true 3 5 := fun t => c627 h _x27 _x23 _x33 t _x40 _x41
  have h4 : ¬ p true 3 6 := fun t => c631 h _x26 _x23 _x33 t _x41 _x40
  exact c1243 h h1 _x30 h2 h0 _x24 _x37 h3 h4
theorem c14156 (_x18 : p false 3 6) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x3 : p false 0 3) (_x20 : ¬ p false 4 6) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 6 := fun t => c590 h t _x4 _x9 _x10 _x17 _x18
  have h1 : ¬ p false 1 6 := fun t => c580 h _x4 _x3 _x18 t _x10 _x19
  exact c1579 h _x2 _x7 _x12 _x14 h0 h1 _x20 _x21
theorem c14157 (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x2 : ¬ p false 0 2) (_x3 : p false 0 3) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c1577 h _x2 _x7 _x12 _x14 t _x18 _x20 _x21)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c1578 h _x2 _x7 _x12 _x14 t _x18 _x20 _x21)
  exact c566 h h1 _x3 _x16 _x19 _x10 h0
theorem c14158 (_x13 : p false 2 4) (_x24 : ¬ p true 0 3) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h4 : ¬ p false 0 2 := fun t => c4881 h _x4 h3 _x1 t
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p true 1 4 := fun t => c433 h _x26 h5 h2 t h1 h0
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : ¬ p false 2 5 := fun t => c112 h _x4 h3 _x8 _x10 t _x13
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h11 : ¬ p false 2 3 := fun t => c14154 h t _x13 h7 h3 _x1 _x20 _x26 _x4 _x10 _x8 h2
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c14155 h t h12 h10 h6 h5 _x24 h1 _x26 _x27 _x37 h2
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c14157 h t h14 h11 h9 h4 h3 _x20 _x21 _x10 h8 _x7)
  have h16 : ¬ p false 0 6 := fun t => c530 h t _x1 _x10 h14 h8 h15
  have h17 : ¬ p false 1 6 := fun t => c580 h _x4 h3 h15 t _x10 h14
  exact c1579 h h4 _x7 h11 h9 h16 h17 _x20 _x21
theorem c14159 (_x40 : p true 4 5) (_x35 : p true 2 5) (_x33 : ¬ p true 2 3) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x30 : ¬ p true 1 4) (_x23 : p true 0 2) (_x24 : ¬ p true 0 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 5 := fun t => c491 h _x27 _x26 t _x28 _x34 _x41
  have h1 : ¬ p true 1 6 := fun t => c501 h _x27 _x26 _x40 _x34 _x28 t
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c8772 h _x36 h1 _x40 _x24 _x37 _x27 t _x28 _x33 h0 _x41 _x26)
  exact c13807 h h2 _x33 _x23 _x30 _x35 h0 _x41 _x22 _x40 _x34 h1 _x27 _x37
theorem c14160 (_x18 : p false 3 6) (_x19 : p false 4 5) (_x12 : p false 2 3) (_x13 : ¬ p false 2 4) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 5 := fun t => c58 h _x4 _x1 _x10 t _x12 _x16
  have h1 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h2 : ¬ p false 0 6 := fun t => c12654 h _x18 _x9 _x16 _x12 _x4 h1 _x10 _x1 _x7 _x8 t
  have h3 : ¬ p false 1 6 := fun t => c580 h _x4 _x3 _x18 t _x10 _x19
  exact c1574 h h1 _x7 _x13 h0 h2 h3 _x20 _x21
theorem c14161 (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : ¬ p false 2 4 := fun t => c14158 h t _x24 _x1 _x20 _x26 _x4 _x21 _x10 _x27 _x37 _x8 _x7
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : ¬ p true 0 1 := fun t => c385 h _x26 t h0 h4 h1 h2
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h7 : ¬ p false 0 2 := fun t => c4881 h _x4 h6 _x1 t
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p true 1 4 := fun t => c433 h _x26 h8 h0 t h1 h2
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h13 : ¬ p false 2 5 := fun t => c58 h _x4 _x1 _x10 t h12 h11
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h15 : ¬ p true 4 5 := fun t => c14159 h t h14 _x33 h5 h4 h9 h8 _x24 h1 _x26 _x36 _x27 _x37 h0
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : ¬ p false 3 6 := fun t => c14160 h t h16 h12 h3 h10 h6 _x1 _x20 _x4 _x21 _x10 h11 _x8 _x7
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c1572 h h7 _x7 h3 h13 t h17 _x20 _x21)
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c1573 h h7 _x7 h3 h13 t h17 _x20 _x21)
  exact c566 h h19 h6 h11 h16 _x10 h18
theorem c14162 (_x40 : p true 4 5) (_x38 : ¬ p true 3 5) (_x33 : p true 2 3) (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x34 : p true 2 4) (_x30 : ¬ p true 1 4) (_x24 : ¬ p true 0 3) (_x26 : p true 0 5) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 6 := fun t => c501 h _x27 _x26 _x40 _x34 _x28 t
  have h1 : ¬ p true 3 6 := fun t => c739 h _x27 _x26 _x40 _x34 _x33 t
  exact c1243 h _x22 _x30 _x31 h0 _x24 _x37 _x38 h1
theorem c14163 (_x18 : ¬ p false 3 6) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x2 : ¬ p false 0 2) (_x3 : p false 0 3) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c1572 h _x2 _x7 _x13 _x14 t _x18 _x20 _x21)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c1573 h _x2 _x7 _x13 _x14 t _x18 _x20 _x21)
  exact c566 h h1 _x3 _x16 _x19 _x10 h0
theorem c14164 (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c14163 h t _x14 _x19 _x13 h0 _x3 _x20 _x21 _x10 _x16 _x7)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c14156 h h1 _x17 _x19 t _x14 _x9 h0 _x3 _x20 _x4 _x21 _x10 _x7)
  exact c14160 h h1 _x19 h2 _x13 _x9 _x3 _x1 _x20 _x4 _x21 _x10 _x16 _x8 _x7
theorem c14165 (_x18 : p false 3 6) (_x12 : ¬ p false 2 3) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h1 : ¬ p false 0 6 := fun t => c530 h t _x1 _x10 _x19 _x16 _x18
  have h2 : ¬ p false 1 6 := fun t => c580 h _x4 _x3 _x18 t _x10 _x19
  exact c1584 h h0 _x7 _x12 _x13 h1 h2 _x20 _x21
theorem c14166 (_x5 : ¬ p false 0 5) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h3 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h10 : ¬ p false 4 6 := fun t => c14147 h t _x5 _x25 _x21 _x37 _x29 _x7
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c14150 h t _x5 _x25 _x21 _x37 _x29 _x7)
  have h13 : ¬ p true 0 3 := fun t => c14153 h t _x5 _x25 _x21 _x37 _x29 _x7
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p false 0 2 := fun t => c4881 h h0 h14 h12 t
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : ¬ p true 1 4 := fun t => c433 h h9 h16 h8 t h11 h1
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h19 : ¬ p false 2 4 := fun t => c14158 h t h13 h12 h10 h9 h0 _x21 h2 h5 _x37 h7 _x7
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h21 : ¬ p true 1 5 := fun t => c491 h h5 h9 t h8 h20 h11
  have h22 : ¬ p true 0 1 := fun t => c385 h h9 t h8 h20 h11 h1
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c14161 h t h13 h12 h10 h9 h0 _x21 h2 h4 h5 _x37 h7 _x7)
  have h24 : ¬ p true 3 5 := fun t => c735 h h5 h9 t h23 h20 h11
  have h25 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h24)
  have h26 : ¬ p true 4 5 := fun t => c14162 h t h24 h23 h22 h21 h20 h17 h13 h9 h5 _x37 h8
  have h27 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h26)
  have h28 : p false 2 5 := Classical.byContradiction (fun t => c14164 h t h27 h25 h19 h18 h14 h12 h10 h0 _x21 h2 h6 h7 _x7)
  have h29 : ¬ p false 2 3 := fun t => c58 h h0 h12 h2 h28 t h6
  have h30 : ¬ p false 3 6 := fun t => c14165 h t h29 h27 h19 h14 h12 h10 h0 _x21 h2 h6 _x7
  have h31 : ¬ p false 0 6 := fun t => c12634 h h14 h27 h25 _x21 h30 h28 h6 h18 h29 h15 h2 h12 h10 _x7 t
  exact c1583 h h15 _x7 h29 h19 h31 h30 h10 _x21
theorem c14167 (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x38 : ¬ p true 3 5) (_x24 : p true 0 3) (_x5 : p false 0 5) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : ¬ p false 0 2 := fun t => c98 h h0 t h2 _x10 _x8 h1
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p true 1 5 := fun t => c317 h _x24 h4 _x28 t _x42 _x39
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : ¬ p false 2 3 := fun t => c136 h _x5 h0 h6 t _x8 _x10
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : ¬ p true 0 5 := fun t => c357 h t _x24 h8 _x28 _x32 _x42
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c1796 h _x25 _x34 _x37 t h9 h5 _x35 _x38)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c1811 h _x25 t _x34 _x37 h9 h5 _x35 _x38)
  exact c197 h _x24 h4 _x28 h11 h10 _x39
theorem c14168 (_x20 : p false 4 6) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x5 : p false 0 5) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 5 := fun t => c273 h _x24 _x22 _x28 _x36 _x42 t
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p false 3 6 := fun t => c608 h _x5 h2 _x20 t _x8 _x10
  have h5 : ¬ p false 1 6 := fun t => c606 h _x5 h2 _x20 t _x8 h1
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h8 : ¬ p true 2 5 := fun t => c269 h _x24 _x22 _x28 t _x42 h6
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h10 : ¬ p false 0 2 := fun t => c98 h h2 t h9 _x10 _x8 h3
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p true 1 5 := fun t => c317 h _x24 h11 _x28 t _x42 h6
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c14167 h t h8 h7 h6 h0 _x24 _x5 _x25 _x42 _x10 _x37 _x8 _x28)
  have h14 : ¬ p true 4 6 := fun t => c149 h _x24 _x22 _x28 h13 t h6
  have h15 : ¬ p true 1 4 := fun t => c169 h _x24 _x22 t h13 _x36 h6
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c1801 h _x25 h15 _x37 h14 t h12 h8 h0)
  have h18 : ¬ p false 2 3 := fun t => c132 h _x5 h2 h16 _x8 t h9
  have h19 : ¬ p true 2 3 := fun t => c265 h h17 _x22 _x28 t h6 _x42
  exact c12 h h18 h19
theorem c14169 (_x26 : p true 0 5) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c265 h _x26 _x22 _x28 _x33 t _x42
  have h1 : ¬ p true 1 6 := fun t => c357 h _x26 _x24 _x33 _x28 t _x42
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  exact c600 h _x5 _x4 _x16 h2 h3 _x10
theorem c14170 (_x34 : ¬ p true 2 4) (_x41 : p true 4 6) (_x38 : ¬ p true 3 5) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x5 : p false 0 5) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p false 2 3 := fun t => c136 h _x5 h0 h2 t _x8 _x10
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p true 1 5 := fun t => c355 h _x27 _x24 h4 _x28 t _x42
  have h6 : ¬ p true 1 4 := fun t => c235 h _x27 _x24 h4 _x28 t _x41
  have h7 : ¬ p true 0 5 := fun t => c14169 h t h4 _x24 _x22 _x5 h0 _x42 _x10 h1 _x28
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c1811 h _x25 h6 _x34 _x37 h7 h5 t _x38)
  have h9 : ¬ p true 3 6 := fun t => c269 h _x24 _x22 _x28 h8 _x42 t
  have h10 : ¬ p true 1 6 := fun t => c307 h _x24 _x22 t _x42 h8 h4
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  exact c600 h _x5 h0 h1 h11 h12 _x10
theorem c14171 (_x24 : p true 0 3) (_x22 : p true 0 1) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c14166 h t _x25 _x21 _x37 _x29 _x7)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h4 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 3 5 := fun t => c273 h _x24 _x22 h9 h5 h2 t
  have h11 : ¬ p false 4 6 := fun t => c14168 h t _x24 _x22 h0 _x25 h2 h3 h5 _x37 h8 h9
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c14170 h t h12 h10 _x24 _x22 h0 _x25 h2 h3 h6 _x37 h8 h9)
  have h14 : ¬ p true 4 5 := fun t => c383 h h6 _x22 h9 h13 t h2
  have h15 : ¬ p true 3 6 := fun t => c149 h _x24 _x22 h9 h13 h12 t
  have h16 : ¬ p true 0 5 := fun t => c385 h t _x22 h9 h13 h12 h2
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h19 : ¬ p false 1 6 := fun t => c600 h h0 h1 h7 h18 t h3
  have h20 : ¬ p false 0 6 := fun t => c602 h t h1 h17 h3 h8 h18
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h22 : ¬ p true 2 3 := fun t => c187 h _x24 _x22 h21 h12 h13 t
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h22)
  have h24 : ¬ p false 2 4 := fun t => c136 h h0 h1 t h23 h8 h3
  have h25 : ¬ p false 0 2 := fun t => c84 h h1 t h23 h8 h3 h17
  have h26 : p false 2 5 := Classical.byContradiction (fun t => c1574 h h25 _x7 h24 t h20 h19 h11 _x21)
  have h27 : p true 0 2 := Classical.byContradiction (fun t => c2 h h25 t)
  have h28 : ¬ p false 1 4 := fun t => c132 h h0 h1 t h8 h23 h26
  have h29 : ¬ p true 1 5 := fun t => c417 h h27 _x22 t h2 h12 h13
  have h30 : p true 1 4 := Classical.byContradiction (fun t => c9 h h28 t)
  have h31 : p true 2 5 := Classical.byContradiction (fun t => c1691 h _x29 h22 _x37 h15 h16 h29 t h14)
  exact c405 h h27 _x22 h30 h12 h2 h31
theorem c14172 (_x26 : p true 0 5) (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x22 : p true 0 1) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 6 := fun t => c385 h _x26 _x22 _x28 _x34 t _x42
  have h1 : ¬ p true 1 4 := fun t => c397 h _x26 _x22 t _x34 _x36 _x42
  exact c14127 h _x24 _x33 h1 h0 _x40 _x22 _x26 _x25 _x36 _x29 _x28
theorem c14173 (_x30 : p true 1 4) (_x26 : ¬ p true 0 5) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x22 : p true 0 1) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c443 h _x27 _x23 _x34 _x30 t _x42
  have h1 : ¬ p true 2 5 := fun t => c395 h _x27 _x22 _x30 _x34 t _x42
  exact c1711 h _x24 _x29 _x33 _x37 _x26 h0 h1 _x40
theorem c14174 (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x2 : ¬ p false 0 2) (_x13 : ¬ p false 2 4) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 6 := fun t => c610 h t _x5 _x10 _x8 _x16 _x20
  have h1 : ¬ p false 3 6 := fun t => c608 h _x5 _x4 _x20 t _x8 _x10
  have h2 : ¬ p false 1 6 := fun t => c568 h _x5 _x3 _x16 _x20 t _x10
  exact c1575 h _x2 _x7 _x13 _x14 h0 h2 h1 _x21
theorem c14175 (_x33 : ¬ p true 2 3) (_x22 : p true 0 1) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c14171 h t _x22 _x25 _x21 _x37 _x29 _x7
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c14166 h t _x25 _x21 _x37 _x29 _x7)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h6 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h13 : ¬ p false 2 4 := fun t => c136 h h2 h3 t h12 h10 h5
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p true 4 5 := fun t => c383 h h8 _x22 h11 h14 t h4
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : ¬ p false 0 2 := fun t => c84 h h3 t h12 h10 h5 h16
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h19 : ¬ p true 0 5 := fun t => c14172 h t h15 h14 _x33 h0 _x22 _x25 h4 h7 _x29 h11
  have h20 : ¬ p true 1 4 := fun t => c14173 h t h19 h18 h15 h14 _x33 h0 _x22 h4 h8 _x37 _x29
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h22 : ¬ p false 2 5 := fun t => c132 h h2 h3 h21 h10 h12 t
  have h23 : ¬ p false 4 6 := fun t => c14174 h t h22 h17 h13 h1 h2 h3 _x21 h5 h9 h10 _x7
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c14053 h t h23 h21 h13 h22 h16 h17 _x21 h2 h10 _x7)
  have h25 : p false 3 6 := Classical.byContradiction (fun t => c14163 h t h22 h16 h13 h17 h1 h23 _x21 h5 h9 _x7)
  exact c600 h h2 h3 h9 h25 h24 h5
theorem c14176 (_x26 : p true 0 5) (_x33 : p true 2 3) (_x24 : ¬ p true 0 3) (_x22 : p true 0 1) (_x5 : p false 0 5) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x16 : p false 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 3 6 := fun t => c265 h _x26 _x22 _x28 _x33 t _x42
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p false 1 6 := fun t => c600 h _x5 h1 _x16 h4 t _x10
  have h6 : ¬ p false 4 6 := fun t => c608 h _x5 h1 t h4 h2 _x10
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h9 : ¬ p true 2 4 := fun t => c385 h _x26 _x22 _x28 t h8 _x42
  have h10 : ¬ p true 4 5 := fun t => c391 h _x26 _x22 _x28 _x36 h8 t
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h12 : ¬ p true 2 5 := fun t => c12101 h t _x24 _x25 h10 _x36 h7 _x26 _x33 _x22 h8 _x29
  have h13 : ¬ p false 2 5 := fun t => c112 h h1 h0 h2 _x10 t h11
  exact c14 h h13 h12
theorem c14177 (_x20 : p false 4 6) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 5 := fun t => c112 h _x4 _x3 _x8 _x10 t _x13
  have h1 : ¬ p false 2 3 := fun t => c136 h _x5 _x4 _x13 t _x8 _x10
  have h2 : ¬ p false 0 2 := fun t => c94 h _x5 t _x13 _x16 _x8 _x10
  have h3 : ¬ p false 0 6 := fun t => c610 h t _x5 _x10 _x8 _x16 _x20
  have h4 : ¬ p false 3 6 := fun t => c608 h _x5 _x4 _x20 t _x8 _x10
  have h5 : ¬ p false 1 6 := fun t => c568 h _x5 _x3 _x16 _x20 t _x10
  exact c1580 h h2 _x7 h1 h0 h3 h5 h4 _x21
theorem c14178 (_x13 : p false 2 4) (_x17 : p false 3 5) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 0 2 := fun t => c94 h _x5 t _x13 _x16 _x8 _x10
  have h3 : ¬ p false 2 3 := fun t => c136 h _x5 _x4 _x13 t _x8 _x10
  have h4 : ¬ p false 2 5 := fun t => c112 h _x4 _x3 _x8 _x10 t _x13
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h7 : ¬ p false 4 6 := fun t => c14177 h t _x13 _x3 _x5 _x4 _x21 _x10 _x16 _x8 _x7
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p true 1 4 := fun t => c405 h h5 _x22 t h8 h0 h6
  have h10 : ¬ p true 4 5 := fun t => c387 h _x27 _x22 h1 h6 t h8
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h13 : ¬ p false 3 6 := fun t => c14156 h t _x17 h12 h3 h4 h11 h2 _x3 h7 _x4 _x21 _x10 _x7
  exact c14086 h h13 h3 h4 h12 h7 h2 _x21 _x5 _x16 _x8 _x7
theorem c14179 (_x12 : p false 2 3) (_x9 : p false 1 4) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c84 h _x4 t _x12 _x8 _x10 _x19
  have h1 : ¬ p false 2 5 := fun t => c132 h _x5 _x4 _x9 _x8 _x12 t
  exact c14174 h _x20 h1 h0 _x13 _x3 _x5 _x4 _x21 _x10 _x16 _x8 _x7
theorem c14180 (_x20 : p false 4 6) (_x33 : p true 2 3) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 3 5 := fun t => c263 h _x27 _x22 h1 _x33 t h0
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : ¬ p false 2 4 := fun t => c14178 h t h3 _x3 _x22 _x5 _x4 _x21 _x10 _x27 _x16 _x8 _x7
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : ¬ p true 4 5 := fun t => c383 h _x27 _x22 h1 h5 t h0
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : ¬ p false 0 6 := fun t => c610 h t _x5 _x10 _x8 _x16 _x20
  have h9 : ¬ p false 3 6 := fun t => c608 h _x5 _x4 _x20 t _x8 _x10
  have h10 : ¬ p false 1 6 := fun t => c568 h _x5 _x3 _x16 _x20 t _x10
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h12 : ¬ p true 1 4 := fun t => c167 h _x27 _x22 t h5 _x33 h11
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : ¬ p false 2 3 := fun t => c14179 h t h13 _x20 h7 h4 _x3 _x5 _x4 _x21 _x10 _x16 _x8 _x7
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c1585 h t _x7 h14 h4 h8 h10 h9 _x21)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c1565 h _x7 h14 h4 t h8 h10 h9 _x21)
  exact c98 h _x4 h15 h16 _x10 _x8 _x16
theorem c14181 (_x14 : ¬ p false 2 5) (_x2 : ¬ p false 0 2) (_x20 : ¬ p false 4 6) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c14163 h t _x14 _x19 _x13 _x2 _x3 _x20 _x21 _x10 _x16 _x7)
  have h1 : ¬ p false 1 6 := fun t => c600 h _x5 _x4 _x16 h0 t _x10
  have h2 : ¬ p false 0 6 := fun t => c602 h t _x4 _x19 _x10 _x8 h0
  exact c1574 h _x2 _x7 _x13 _x14 h2 h1 _x20 _x21
theorem c14182 (_x12 : p false 2 3) (_x22 : p true 0 1) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c14166 h t _x25 _x21 _x37 _x29 _x7)
  have h6 : ¬ p true 0 3 := fun t => c14171 h t _x22 _x25 _x21 _x37 _x29 _x7
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c14175 h t _x22 _x25 _x21 _x37 _x29 _x7)
  have h9 : ¬ p false 4 6 := fun t => c14180 h t h8 h7 _x22 h5 h4 _x21 h3 h2 h1 h0 _x7
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p true 3 5 := fun t => c263 h h2 _x22 h12 h8 t h11
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h15 : ¬ p false 2 4 := fun t => c14178 h t h14 h7 _x22 h5 h4 _x21 h3 h2 h1 h0 _x7
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h17 : ¬ p true 4 5 := fun t => c383 h h2 _x22 h12 h16 t h11
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h19 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h19 t)
  have h21 : ¬ p true 0 5 := fun t => c14176 h t h8 h6 _x22 h5 _x25 h11 h3 h20 h1 _x29 h12
  have h22 : ¬ p false 0 2 := fun t => c84 h h4 t _x12 h0 h3 h18
  have h23 : p true 0 2 := Classical.byContradiction (fun t => c2 h h22 t)
  have h24 : ¬ p true 1 5 := fun t => c417 h h23 _x22 t h11 h10 h16
  have h25 : p false 2 5 := Classical.byContradiction (fun t => c14181 h t h22 h9 h18 h15 h7 h5 h4 _x21 h3 h1 h0 _x7)
  have h26 : ¬ p false 1 4 := fun t => c132 h h5 h4 t h0 _x12 h25
  have h27 : p true 1 4 := Classical.byContradiction (fun t => c9 h h26 t)
  have h28 : ¬ p true 3 6 := fun t => c177 h h23 _x22 h27 h10 t h8
  have h29 : ¬ p true 2 5 := fun t => c395 h h2 _x22 h27 h16 t h11
  exact c1701 h h6 _x29 _x37 h28 h21 h24 h29 h17
theorem c14183 (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x20 : ¬ p false 4 6) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x17 : p false 3 5) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 6 := fun t => c13647 h t _x14 _x12 _x17 _x13 _x19 _x4 _x10 _x3 _x16 _x8 _x7
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c1563 h _x7 _x12 _x13 _x14 h0 t _x20 _x21)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c1564 h _x7 _x12 _x13 _x14 h0 t _x20 _x21)
  exact c600 h _x5 _x4 _x16 h1 h2 _x10
theorem c14184 (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x20 : ¬ p false 4 6) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 6 := fun t => c600 h _x5 _x4 _x16 _x18 t _x10
  have h1 : ¬ p false 0 6 := fun t => c602 h t _x4 _x19 _x10 _x8 _x18
  exact c1584 h _x2 _x7 _x12 _x13 h1 h0 _x20 _x21
theorem c14185 (_x22 : p true 0 1) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c14166 h t _x25 _x21 _x37 _x29 _x7)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h4 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 0 3 := fun t => c14171 h t _x22 _x25 _x21 _x37 _x29 _x7
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c14175 h t _x22 _x25 _x21 _x37 _x29 _x7)
  have h13 : ¬ p true 3 5 := fun t => c263 h h6 _x22 h9 h12 t h2
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h15 : ¬ p true 0 5 := fun t => c14176 h t h12 h10 _x22 h0 _x25 h2 h3 h5 h7 _x29 h9
  have h16 : ¬ p false 2 4 := fun t => c14178 h t h14 h11 _x22 h0 h1 _x21 h3 h6 h7 h8 _x7
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h18 : ¬ p true 4 5 := fun t => c383 h h6 _x22 h9 h17 t h2
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h20 : ¬ p false 4 6 := fun t => c14180 h t h12 h11 _x22 h0 h1 _x21 h3 h6 h7 h8 _x7
  have h21 : ¬ p false 2 3 := fun t => c14182 h t _x22 _x25 _x21 _x37 _x29 _x7
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14183 h t h21 h20 h19 h16 h14 h11 h0 h1 _x21 h3 h7 h8 _x7)
  have h23 : ¬ p false 0 2 := fun t => c98 h h1 t h22 h3 h8 h7
  have h24 : ¬ p false 3 6 := fun t => c14184 h t h23 h21 h20 h19 h16 h0 h1 _x21 h3 h7 h8 _x7
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c12332 h h22 h24 t h18 h10 h15 _x21 h1 _x37 h0 h3 _x22 h20 _x7 _x29)
  have h26 : p false 0 6 := Classical.byContradiction (fun t => c1583 h h23 _x7 h21 h16 t h24 h20 _x21)
  exact c566 h h26 h11 h7 h19 h3 h25
theorem c14186 (_x20 : p false 4 6) (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h2 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c14166 h t _x25 _x21 _x37 _x29 _x7)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h9 : ¬ p false 2 4 := fun t => c136 h h6 h4 t h8 h7 h5
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p true 0 1 := fun t => c14185 h t _x25 _x21 _x37 _x29 _x7
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h14 : ¬ p false 2 5 := fun t => c58 h h4 h12 h5 t h8 h13
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : ¬ p true 3 5 := fun t => c14138 h t h11 h15 _x24 h10 _x25 h3 h1 _x37 _x29 h0
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h19 : ¬ p false 0 6 := fun t => c610 h t h6 h5 h7 h13 _x20
  have h20 : ¬ p false 3 6 := fun t => c608 h h6 h4 _x20 t h7 h5
  have h21 : ¬ p false 1 6 := fun t => c606 h h6 h4 _x20 t h7 h17
  have h22 : ¬ p true 0 5 := fun t => c14140 h _x24 h10 h12 _x20 t _x25 h18 h5 h3 h1 _x37 _x29 h0
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h25 : p false 0 2 := Classical.byContradiction (fun t => c1575 h t _x7 h9 h14 h19 h21 h20 _x21)
  have h26 : p true 0 2 := Classical.byContradiction (fun t => c1011 h h11 t _x25 h22 _x29 _x33 _x37 h16)
  have h27 : ¬ p true 1 4 := fun t => c213 h _x24 h26 h10 t h24 h23
  have h28 : ¬ p false 1 4 := fun t => c86 h h6 h25 h8 h13 t h5
  exact c9 h h28 h27
theorem c14187 (_x2 : p false 0 2) (_x41 : p true 4 6) (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x22 : ¬ p true 0 1) (_x5 : p false 0 5) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : ¬ p false 2 5 := fun t => c58 h h0 h1 _x10 t h3 h2
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 1 4 := fun t => c86 h _x5 _x2 h3 h2 t _x10
  have h8 : ¬ p false 4 5 := fun t => c84 h h0 _x2 h3 h6 _x10 t
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h11 : ¬ p true 0 5 := fun t => c495 h _x27 t h5 _x28 h9 _x41
  have h12 : ¬ p true 0 2 := fun t => c431 h _x27 t _x28 h9 h10 _x42
  exact c1011 h _x22 h12 _x25 h11 _x29 _x33 _x37 _x38
theorem c14188 (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x13 : ¬ p false 2 4) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p false 1 6 := fun t => c600 h _x5 _x4 _x16 _x18 t _x10
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c1574 h _x2 _x7 _x13 _x14 t h2 _x20 _x21)
  have h5 : ¬ p false 1 4 := fun t => c612 h h4 _x5 _x10 t _x16 _x18
  have h6 : ¬ p false 4 5 := fun t => c530 h h4 _x1 _x10 t _x16 _x18
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  exact c455 h _x27 h0 h1 h8 h7 h3
theorem c14189 (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h2 : ¬ p true 0 1 := fun t => c14185 h t _x25 _x21 _x37 _x29 _x7
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h6 : ¬ p false 2 5 := fun t => c58 h h0 h3 h1 t h5 h4
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c14166 h t _x25 _x21 _x37 _x29 _x7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : ¬ p false 2 4 := fun t => c136 h h8 h0 t h5 h9 h1
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h13 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h17 : ¬ p true 3 5 := fun t => c14138 h t h2 h7 _x24 h11 _x25 h14 h15 _x37 _x29 h16
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h17)
  have h19 : ¬ p false 4 6 := fun t => c14186 h t _x24 _x33 _x25 _x21 _x37 _x29 _x7
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  have h21 : ¬ p false 0 2 := fun t => c14187 h t h20 h17 _x33 h2 h8 _x25 h12 h1 h15 _x37 _x29 h16
  have h22 : ¬ p false 3 6 := fun t => c14188 h t h21 h19 h6 h10 h3 h8 h0 _x21 h1 h15 h4 _x7
  have h23 : p false 0 6 := Classical.byContradiction (fun t => c1573 h h21 _x7 h10 h6 t h22 h19 _x21)
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c1572 h h21 _x7 h10 h6 t h22 h19 _x21)
  exact c598 h h23 h0 h4 h18 h1 h24
theorem c14190 (_x33 : ¬ p true 2 3) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 1 := fun t => c14185 h t _x25 _x21 _x37 _x29 _x7
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c14166 h t _x25 _x21 _x37 _x29 _x7)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h9 : ¬ p false 2 4 := fun t => c136 h h2 h3 t h8 h7 h4
  have h10 : ¬ p false 2 5 := fun t => c58 h h3 h1 h4 t h8 h6
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h12 : ¬ p true 0 3 := fun t => c14189 h t _x33 _x25 _x21 _x37 _x29 _x7
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p false 0 2 := fun t => c4881 h h3 h13 h1 t
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : ¬ p false 4 6 := fun t => c14174 h t h10 h14 h9 h13 h2 h3 _x21 h4 h6 h7 _x7
  have h17 : ¬ p false 3 6 := fun t => c14188 h t h14 h16 h10 h9 h1 h2 h3 _x21 h4 h5 h6 _x7
  have h18 : ¬ p false 4 5 := fun t => c14181 h h10 h14 h16 t h9 h13 h2 h3 _x21 h4 h6 h7 _x7
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c1573 h h14 _x7 h9 h10 t h17 h16 _x21)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c1572 h h14 _x7 h9 h10 t h17 h16 _x21)
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c19 h h18 t)
  have h23 : ¬ p false 3 5 := fun t => c598 h h20 h3 h6 t h4 h21
  have h24 : ¬ p true 3 5 := fun t => c639 h h5 h15 h11 h22 t h19
  exact c17 h h23 h24
theorem c14191 (_x20 : p false 4 6) (_x17 : p false 3 5) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x2 : ¬ p false 0 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 6 := fun t => c610 h t _x5 _x10 _x8 _x16 _x20
  have h1 : ¬ p false 3 6 := fun t => c608 h _x5 _x4 _x20 t _x8 _x10
  have h2 : ¬ p false 1 6 := fun t => c606 h _x5 _x4 _x20 t _x8 _x17
  exact c1580 h _x2 _x7 _x12 _x14 h0 h2 h1 _x21
theorem c14192 (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c14190 h t _x25 _x21 _x37 _x29 _x7)
  have h1 : ¬ p true 0 1 := fun t => c14185 h t _x25 _x21 _x37 _x29 _x7
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c14166 h t _x25 _x21 _x37 _x29 _x7)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h7 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h14 : ¬ p false 0 2 := fun t => c94 h h3 t h13 h10 h11 h6
  have h15 : ¬ p false 2 5 := fun t => c38 h h3 h2 h11 h10 h13 t
  have h16 : ¬ p false 2 3 := fun t => c136 h h3 h4 h13 t h11 h6
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h19 : ¬ p true 3 5 := fun t => c14130 h _x24 h17 t _x34 _x25 h5 h8 h9 _x37 _x29 h12
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h19)
  have h21 : ¬ p false 4 6 := fun t => c14191 h t h20 h16 h15 h14 h3 h4 _x21 h6 h10 h11 _x7
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c20 h h21 t)
  have h23 : ¬ p true 4 5 := fun t => c675 h h9 _x24 h0 h18 t h22
  have h24 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h23)
  have h25 : p false 3 6 := Classical.byContradiction (fun t => c14086 h t h16 h15 h24 h21 h14 _x21 h3 h10 h11 _x7)
  have h26 : ¬ p false 0 6 := fun t => c530 h t h2 h6 h24 h10 h25
  have h27 : ¬ p false 1 6 := fun t => c600 h h3 h4 h10 h25 t h6
  exact c1579 h h14 _x7 h16 h15 h26 h27 h21 _x21
theorem c14193 (_x13 : p false 2 4) (_x24 : p true 0 3) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c14190 h t _x25 _x21 _x37 _x29 _x7)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c14192 h t _x24 _x25 _x21 _x37 _x29 _x7)
  have h4 : ¬ p true 4 5 := fun t => c671 h h2 _x24 h0 h3 t h1
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p true 0 1 := fun t => c14185 h t _x25 _x21 _x37 _x29 _x7
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c14166 h t _x25 _x21 _x37 _x29 _x7)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h11 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h16 : ¬ p false 0 2 := fun t => c94 h h8 t _x13 h13 h14 h10
  have h17 : ¬ p false 2 5 := fun t => c38 h h8 h7 h14 h13 _x13 t
  have h18 : ¬ p false 2 3 := fun t => c136 h h8 h9 _x13 t h14 h10
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h20 : ¬ p true 3 5 := fun t => c14138 h t h6 h19 _x24 h3 _x25 h12 h2 _x37 _x29 h15
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h20)
  have h22 : ¬ p false 4 6 := fun t => c14191 h t h21 h18 h17 h16 h8 h9 _x21 h10 h13 h14 _x7
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c14086 h t h18 h17 h5 h22 h16 _x21 h8 h13 h14 _x7)
  have h24 : ¬ p false 1 6 := fun t => c600 h h8 h9 h13 h23 t h10
  have h25 : ¬ p false 0 6 := fun t => c530 h t h7 h10 h5 h13 h23
  exact c1579 h h16 _x7 h18 h17 h25 h24 h22 _x21
theorem c14194 (_x12 : p false 2 3) (_x20 : p false 4 6) (_x24 : p true 0 3) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c14166 h t _x25 _x21 _x37 _x29 _x7)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 3 6 := fun t => c608 h h0 h2 _x20 t h3 h1
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : ¬ p false 0 6 := fun t => c610 h t h0 h1 h3 h5 _x20
  have h7 : ¬ p false 2 4 := fun t => c14193 h t _x24 _x25 _x21 _x37 _x29 _x7
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c14190 h t _x25 _x21 _x37 _x29 _x7)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c14192 h t _x24 _x25 _x21 _x37 _x29 _x7)
  have h12 : ¬ p true 4 5 := fun t => c671 h h10 _x24 h8 h11 t h9
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p true 0 1 := fun t => c14185 h t _x25 _x21 _x37 _x29 _x7
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h16 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h19 : ¬ p false 2 5 := fun t => c58 h h2 h15 h1 t _x12 h5
  have h20 : ¬ p false 0 2 := fun t => c68 h t h15 h1 h13 h5 _x12
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c1575 h h20 _x7 h7 h19 h6 t h4 _x21)
  have h23 : ¬ p true 3 5 := fun t => c14138 h t h14 h21 _x24 h11 _x25 h17 h10 _x37 _x29 h18
  have h24 : ¬ p false 3 5 := fun t => c606 h h0 h2 _x20 h22 h3 t
  exact c17 h h24 h23
theorem c14195 (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x24 : p true 0 3) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c14194 h t _x20 _x24 _x25 _x21 _x37 _x29 _x7
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c14166 h t _x25 _x21 _x37 _x29 _x7)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p false 3 6 := fun t => c608 h h1 h3 _x20 t h4 h2
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : ¬ p false 0 6 := fun t => c610 h t h1 h2 h4 h6 _x20
  have h8 : ¬ p false 2 4 := fun t => c14193 h t _x24 _x25 _x21 _x37 _x29 _x7
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c14192 h t _x24 _x25 _x21 _x37 _x29 _x7)
  have h10 : ¬ p true 0 1 := fun t => c14185 h t _x25 _x21 _x37 _x29 _x7
  have h11 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c1565 h _x7 h0 h8 _x14 h7 t h5 _x21)
  have h17 : ¬ p true 3 5 := fun t => c14138 h t h10 h15 _x24 h9 _x25 h12 h13 _x37 _x29 h14
  have h18 : ¬ p false 3 5 := fun t => c606 h h1 h3 _x20 h16 h4 t
  exact c17 h h18 h17
theorem c14196 (_x20 : p false 4 6) (_x24 : p true 0 3) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 4 := fun t => c14193 h t _x24 _x25 _x21 _x37 _x29 _x7
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c14190 h t _x25 _x21 _x37 _x29 _x7)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c14192 h t _x24 _x25 _x21 _x37 _x29 _x7)
  have h5 : ¬ p true 4 5 := fun t => c671 h h3 _x24 h1 h4 t h2
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 1 5 := fun t => c355 h h3 _x24 h1 h6 t h2
  have h8 : ¬ p true 0 1 := fun t => c14185 h t _x25 _x21 _x37 _x29 _x7
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c14166 h t _x25 _x21 _x37 _x29 _x7)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h14 : ¬ p false 0 6 := fun t => c610 h t h9 h11 h13 h12 _x20
  have h15 : ¬ p false 3 6 := fun t => c608 h h9 h10 _x20 t h13 h11
  have h16 : ¬ p false 2 3 := fun t => c14194 h t _x20 _x24 _x25 _x21 _x37 _x29 _x7
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14195 h t _x20 _x24 _x25 _x21 _x37 _x29 _x7)
  have h18 : ¬ p false 0 2 := fun t => c98 h h10 t h17 h11 h13 h12
  have h19 : p true 0 2 := Classical.byContradiction (fun t => c2 h h18 t)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c1585 h h18 _x7 h16 h0 h14 t h15 _x21)
  have h21 : ¬ p false 3 5 := fun t => c606 h h9 h10 _x20 h20 h13 t
  have h22 : p true 3 5 := Classical.byContradiction (fun t => c17 h h21 t)
  have h23 : ¬ p true 4 6 := fun t => c645 h _x24 h19 h4 t h2 h22
  have h24 : ¬ p true 1 6 := fun t => c321 h _x24 h19 h6 t h2 h22
  exact c1293 h h8 _x29 h7 h24 _x25 _x37 h5 h23
theorem c14197 (_x12 : p false 2 3) (_x9 : p false 1 4) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x19 : p false 4 5) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 5 := fun t => c58 h _x4 _x1 _x10 t _x12 _x16
  have h1 : ¬ p false 0 2 := fun t => c68 h t _x1 _x10 _x19 _x16 _x12
  exact c14088 h h0 _x9 _x13 _x19 _x20 h1 _x1 _x21 _x5 _x16 _x8 _x7
theorem c14198 (_x14 : ¬ p false 2 5) (_x9 : p false 1 4) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x19 : p false 4 5) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c14197 h t _x9 _x20 _x13 _x19 _x1 _x5 _x4 _x21 _x10 _x16 _x8 _x7
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c14088 h _x14 _x9 _x13 _x19 _x20 t _x1 _x21 _x5 _x16 _x8 _x7)
  have h2 : ¬ p false 0 6 := fun t => c12599 h _x16 _x9 h0 _x4 h1 _x10 _x1 _x20 _x7 _x8 t
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c1563 h _x7 h0 _x13 _x14 h2 t _x20 _x21)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c1564 h _x7 h0 _x13 _x14 h2 t _x20 _x21)
  exact c600 h _x5 _x4 _x16 h3 h4 _x10
theorem c14199 (_x9 : p false 1 4) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x19 : p false 4 5) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c14197 h t _x9 _x20 _x13 _x19 _x1 _x5 _x4 _x21 _x10 _x16 _x8 _x7
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14198 h t _x9 _x20 _x13 _x19 _x1 _x5 _x4 _x21 _x10 _x16 _x8 _x7)
  have h2 : ¬ p false 0 2 := fun t => c98 h _x4 t h1 _x10 _x8 _x16
  have h3 : ¬ p false 3 6 := fun t => c14184 h t h2 h0 _x20 _x19 _x13 _x5 _x4 _x21 _x10 _x16 _x8 _x7
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c1583 h h2 _x7 h0 _x13 t h3 _x20 _x21)
  exact c12684 h _x16 _x19 _x21 _x5 h1 h3 h0 h2 _x1 _x20 _x7 _x8 h4
theorem c14200 (_x24 : p true 0 3) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c14190 h t _x25 _x21 _x37 _x29 _x7)
  have h1 : ¬ p true 0 1 := fun t => c14185 h t _x25 _x21 _x37 _x29 _x7
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c14166 h t _x25 _x21 _x37 _x29 _x7)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c14192 h t _x24 _x25 _x21 _x37 _x29 _x7)
  have h12 : ¬ p true 4 5 := fun t => c671 h h7 _x24 h0 h11 t h5
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p false 2 4 := fun t => c14193 h t _x24 _x25 _x21 _x37 _x29 _x7
  have h15 : ¬ p false 4 6 := fun t => c14196 h t _x24 _x25 _x21 _x37 _x29 _x7
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h17 : ¬ p true 1 4 := fun t => c235 h h7 _x24 h0 h10 t h16
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  exact c14199 h h18 h15 _x7 h14 h13 h2 h3 h4 _x21 h6 h8 h9
theorem c14201 (_x18 : p false 3 6) (_x20 : ¬ p false 4 6) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : ¬ p false 1 6 := fun t => c600 h _x5 _x4 _x16 _x18 t _x10
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c1579 h _x2 _x7 _x12 _x14 t h2 _x20 _x21)
  have h5 : ¬ p false 1 4 := fun t => c612 h h4 _x5 _x10 t _x16 _x18
  have h6 : ¬ p false 4 5 := fun t => c530 h h4 _x1 _x10 t _x16 _x18
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  exact c455 h _x27 h1 h0 h8 h7 h3
theorem c14202 (_x13 : p false 2 4) (_x3 : p false 0 3) (_x33 : p true 2 3) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : ¬ p false 2 5 := fun t => c38 h _x5 _x1 _x8 _x16 _x13 t
  have h3 : ¬ p false 2 3 := fun t => c136 h _x5 _x4 _x13 t _x8 _x10
  have h4 : ¬ p false 4 6 := fun t => c14177 h t _x13 _x3 _x5 _x4 _x21 _x10 _x16 _x8 _x7
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : ¬ p false 3 6 := fun t => c14201 h t h4 h3 h2 h0 _x1 _x5 _x4 _x21 _x10 _x27 _x16 _x7
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c1578 h h0 _x7 h3 h2 t h6 h4 _x21)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c1577 h h0 _x7 h3 h2 t h6 h4 _x21)
  have h9 : ¬ p false 4 5 := fun t => c14086 h h6 h3 h2 t h4 h0 _x21 _x5 _x16 _x8 _x7
  have h10 : ¬ p false 3 5 := fun t => c598 h h7 _x4 _x16 t _x10 h8
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  exact c627 h _x27 h1 _x33 h12 h11 h5
theorem c14203 (_x20 : p false 4 6) (_x13 : ¬ p false 2 4) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h1 : ¬ p false 0 6 := fun t => c610 h t _x5 _x10 _x8 _x16 _x20
  have h2 : ¬ p false 3 6 := fun t => c608 h _x5 _x4 _x20 t _x8 _x10
  have h3 : ¬ p false 1 6 := fun t => c568 h _x5 _x3 _x16 _x20 t _x10
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14174 h _x20 t h0 _x13 _x3 _x5 _x4 _x21 _x10 _x16 _x8 _x7)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c1585 h h0 _x7 t _x13 h1 h3 h2 _x21)
  exact c58 h _x4 _x1 _x10 h4 h5 _x16
theorem c14204 (_x14 : ¬ p false 2 5) (_x3 : p false 0 3) (_x33 : p true 2 3) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 4 := fun t => c14202 h t _x3 _x33 _x1 _x5 _x4 _x21 _x10 _x27 _x16 _x8 _x7
  have h1 : ¬ p false 4 6 := fun t => c14203 h t h0 _x3 _x1 _x5 _x4 _x21 _x10 _x16 _x8 _x7
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p false 3 6 := fun t => c14188 h t h3 h1 _x14 h0 _x1 _x5 _x4 _x21 _x10 _x27 _x16 _x7
  have h6 : ¬ p false 4 5 := fun t => c14181 h _x14 h3 h1 t h0 _x3 _x5 _x4 _x21 _x10 _x16 _x8 _x7
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c1573 h h3 _x7 h0 _x14 t h5 h1 _x21)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c1572 h h3 _x7 h0 _x14 t h5 h1 _x21)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h10 : ¬ p false 3 5 := fun t => c598 h h7 _x4 _x16 t _x10 h8
  have h11 : ¬ p true 3 5 := fun t => c627 h _x27 h4 _x33 t h9 h2
  exact c17 h h10 h11
theorem c14205 (_x18 : p false 3 6) (_x12 : ¬ p false 2 3) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 1 6 := fun t => c600 h _x5 _x4 _x16 _x18 t _x10
  have h5 : ¬ p false 4 5 := fun t => c14165 h _x18 _x12 t _x13 _x3 _x1 _x20 _x4 _x21 _x10 _x16 _x7
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c1584 h h0 _x7 _x12 _x13 t h4 _x20 _x21)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h8 : ¬ p false 1 4 := fun t => c612 h h6 _x5 _x10 t _x16 _x18
  have h9 : ¬ p true 1 4 := fun t => c431 h _x27 h1 h3 t h7 h2
  exact c9 h h8 h9
theorem c14206 (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c14166 h t _x25 _x21 _x37 _x29 _x7)
  have h6 : ¬ p true 0 1 := fun t => c14185 h t _x25 _x21 _x37 _x29 _x7
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c14190 h t _x25 _x21 _x37 _x29 _x7)
  have h9 : ¬ p true 0 3 := fun t => c14200 h t _x25 _x21 _x37 _x29 _x7
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p false 0 2 := fun t => c4881 h h4 h10 h7 t
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p false 2 4 := fun t => c14202 h t h10 h8 h7 h5 h4 _x21 h0 h1 h2 h3 _x7
  have h14 : ¬ p false 4 6 := fun t => c14203 h t h13 h10 h7 h5 h4 _x21 h0 h2 h3 _x7
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14204 h t h10 h8 h7 h5 h4 _x21 h0 h1 h2 h3 _x7)
  have h17 : ¬ p false 2 3 := fun t => c58 h h4 h7 h0 h16 t h2
  have h18 : ¬ p false 3 6 := fun t => c14205 h t h17 h14 h13 h10 h7 h5 h4 _x21 h0 h1 h2 _x7
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c1583 h h11 _x7 h17 h13 t h18 h14 _x21)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c1582 h h11 _x7 h17 h13 t h18 h14 _x21)
  have h21 : ¬ p false 4 5 := fun t => c12684 h h2 t _x21 h5 h16 h18 h17 h11 h7 h14 _x7 h3 h19
  have h22 : ¬ p false 3 5 := fun t => c598 h h19 h4 h2 t h0 h20
  have h23 : p true 4 5 := Classical.byContradiction (fun t => c19 h h21 t)
  have h24 : p true 3 5 := Classical.byContradiction (fun t => c17 h h22 t)
  exact c627 h h1 h12 h8 h24 h23 h15
theorem c14207 (_x22 : p true 0 1) (_x14 : ¬ p false 2 5) (_x12 : p false 2 3) (_x24 : p true 0 3) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c14206 h t _x21 _x37 _x29 _x7)
  have h2 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h7 : ¬ p true 1 4 := fun t => c469 h h6 h1 t h5 h3 h4
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h9 : ¬ p true 4 6 := fun t => c389 h h1 _x22 h5 h0 h4 t
  have h10 : ¬ p true 4 5 := fun t => c393 h h1 _x22 h5 h3 h4 t
  have h11 : ¬ p true 3 5 := fun t => c273 h _x24 _x22 h5 h3 h4 t
  have h12 : ¬ p true 3 6 := fun t => c269 h _x24 _x22 h5 h0 h4 t
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h14 : ¬ p false 0 1 := fun t => c62 h _x4 t h8 h13 _x12 _x13
  have h15 : ¬ p false 1 6 := fun t => c854 h t h8 h13 _x12 _x13 _x20
  have h16 : ¬ p true 2 3 := fun t => c14122 h _x24 _x14 h13 t _x13 h14 _x20 _x5 _x4 h4 h8 h2 _x7
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c1637 h _x29 h16 h11 h12 h7 t h10 h9)
  exact c477 h h6 h1 h18 h5 h17 h4
theorem c14208 (_x14 : ¬ p false 2 5) (_x12 : p false 2 3) (_x24 : p true 0 3) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c14206 h t _x21 _x37 _x29 _x7)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h3 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : ¬ p true 0 1 := fun t => c14207 h t _x14 _x12 _x24 _x20 _x13 _x4 _x5 _x21 _x37 _x29 _x7
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c62 h _x4 h10 h2 t _x12 _x13
  have h12 : ¬ p false 0 2 := fun t => c2437 h t h10 _x20 h6 _x13 _x12 _x14 h3
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h15 : ¬ p true 2 4 := fun t => c697 h h0 _x24 h13 h1 h4 t
  have h16 : ¬ p true 4 6 := fun t => c693 h h0 _x24 h13 h8 h4 t
  have h17 : ¬ p true 1 5 := fun t => c363 h h5 _x24 h13 t h7 h4
  have h18 : ¬ p true 1 6 := fun t => c321 h _x24 h14 h7 t h1 h13
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c1292 h h9 _x29 h17 h18 h15 _x37 t h16)
  have h21 : ¬ p false 3 6 := fun t => c182 h _x4 h10 h19 t _x12 _x13
  have h22 : ¬ p true 3 6 := fun t => c661 h h0 h14 h4 t h13 h20
  exact c18 h h21 h22
theorem c14209 (_x12 : p false 2 3) (_x24 : p true 0 3) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h1 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14208 h t _x12 _x24 _x20 _x13 _x4 _x5 _x21 _x37 _x29 _x7)
  have h5 : ¬ p false 3 6 := fun t => c822 h h0 h3 t _x20 _x13 h4
  have h6 : ¬ p false 0 1 := fun t => c58 h _x4 t h0 h4 _x12 h2
  have h7 : ¬ p false 1 6 := fun t => c850 h t h0 h4 _x12 h2 _x20
  have h8 : ¬ p false 0 2 := fun t => c98 h _x4 t h4 h0 h3 h2
  have h9 : ¬ p false 0 3 := fun t => c112 h _x4 t h3 h0 h4 _x13
  exact c1130 h h6 h8 h9 _x5 h7 h1 h5 _x21
theorem c14210 (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x5 : ¬ p false 0 5) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 3 5 := fun t => c14122 h _x24 _x14 t _x33 _x13 _x1 _x20 _x5 _x4 _x42 _x10 _x15 _x7
  have h4 : ¬ p true 3 5 := fun t => c273 h _x24 h2 h1 h0 _x42 t
  exact c17 h h3 h4
theorem c14211 (_x14 : ¬ p false 2 5) (_x24 : p true 0 3) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 2 3 := fun t => c14209 h t _x24 _x20 _x13 _x4 _x5 _x21 _x37 _x29 _x7
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p true 1 6 := fun t => c357 h h1 _x24 h4 h2 t h0
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h7 : ¬ p true 1 5 := fun t => c355 h h6 _x24 h4 h2 t h0
  have h8 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c14206 h t _x21 _x37 _x29 _x7)
  have h11 : ¬ p true 4 5 := fun t => c681 h h10 _x24 h4 h9 h0 t
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h14 : ¬ p true 4 6 := fun t => c677 h h10 _x24 h4 h13 h0 t
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c14210 h t _x14 h4 _x24 _x20 _x13 _x4 _x5 h0 h12 h8 _x7)
  have h16 : ¬ p true 0 1 := fun t => c14132 h t _x24 h4 h15 _x20 h1 _x4 h0 h12 h9 h2
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c1292 h h16 _x29 h7 h5 t _x37 h11 h14)
  have h18 : ¬ p true 3 5 := fun t => c697 h h10 _x24 t h0 h9 h17
  have h19 : ¬ p true 3 6 := fun t => c705 h h10 _x24 t h0 h13 h17
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h18)
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  exact c528 h _x4 h15 h12 h20 h21 _x20
theorem c14212 (_x24 : p true 0 3) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c14206 h t _x21 _x37 _x29 _x7)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h4 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p false 2 3 := fun t => c14209 h t _x24 _x20 _x13 _x4 _x5 _x21 _x37 _x29 _x7
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p true 4 5 := fun t => c681 h h1 _x24 h11 h5 h2 t
  have h13 : ¬ p true 1 5 := fun t => c355 h h6 _x24 h11 h9 t h2
  have h14 : ¬ p true 1 6 := fun t => c357 h h0 _x24 h11 h9 t h2
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14211 h t _x24 _x20 _x13 _x4 _x5 _x21 _x37 _x29 _x7)
  have h17 : ¬ p false 3 6 := fun t => c822 h h3 h8 t _x20 _x13 h16
  have h18 : ¬ p false 0 2 := fun t => c98 h _x4 t h16 h3 h8 h7
  have h19 : ¬ p false 3 5 := fun t => c810 h h15 h8 t h16 _x13 _x20
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h21 : p true 0 2 := Classical.byContradiction (fun t => c2 h h18 t)
  have h22 : p true 3 5 := Classical.byContradiction (fun t => c17 h h19 t)
  have h23 : ¬ p true 2 4 := fun t => c709 h h0 h1 t h11 h20 h2
  have h24 : ¬ p true 0 1 := fun t => c265 h h0 t h9 h11 h20 h2
  have h25 : ¬ p true 4 6 := fun t => c629 h h1 h21 h11 h22 h2 t
  exact c1292 h h24 _x29 h13 h14 h23 _x37 h12 h25
theorem c14213 (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x22 : p true 0 1) (_x35 : p true 2 5) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c1652 h _x24 _x29 _x33 t _x30 _x34 _x40 _x41)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c1657 h _x24 _x29 _x33 t _x30 _x34 _x40 _x41)
  exact c267 h _x27 _x22 _x28 _x35 h1 h0
theorem c14214 (_x32 : p true 1 6) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x22 : p true 0 1) (_x35 : p true 2 5) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x26 : p true 0 5) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 6 := fun t => c389 h _x25 _x22 _x28 _x35 _x42 t
  have h1 : ¬ p true 2 4 := fun t => c477 h _x26 _x25 t _x28 _x32 _x42
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c14213 h t h1 _x40 h0 _x22 _x35 _x24 _x30 _x27 _x29 _x28)
  have h3 : ¬ p true 3 6 := fun t => c265 h _x26 _x22 _x28 h2 t _x42
  exact c12974 h _x42 h0 h3 _x26 h2 _x30 _x40 _x32 _x25 _x22 _x23 _x28 _x29
theorem c14215 (_x22 : p true 0 1) (_x12 : p false 2 3) (_x24 : ¬ p true 0 3) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x26 : p true 0 5) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : ¬ p false 2 5 := fun t => c112 h _x4 h1 h0 _x10 t _x13
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : ¬ p true 1 4 := fun t => c469 h _x26 _x25 t _x28 _x36 _x42
  have h5 : ¬ p true 4 5 := fun t => c393 h _x25 _x22 _x28 _x36 _x42 t
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p false 0 2 := fun t => c84 h _x4 t _x12 h0 _x10 h6
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p true 1 6 := fun t => c14214 h t h8 h5 _x22 h3 _x24 h4 _x26 _x25 _x42 _x27 _x29 _x28
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c854 h h10 _x10 t _x12 _x13 _x20
  have h12 : ¬ p false 3 6 := fun t => c858 h h10 _x10 h6 _x13 _x12 t
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  exact c267 h _x27 _x22 _x28 h3 h13 h14
theorem c14216 (_x12 : p false 2 3) (_x24 : ¬ p true 0 3) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x26 : p true 0 5) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : ¬ p false 2 5 := fun t => c112 h _x4 h1 h0 _x10 t _x13
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p true 0 1 := fun t => c14215 h t _x12 _x24 _x20 _x13 _x4 _x26 _x25 _x42 _x10 h3 _x27 _x29 _x28
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h6 : ¬ p false 0 2 := fun t => c2437 h t h5 _x20 h0 _x13 _x12 h2 _x15
  have h7 : ¬ p false 4 5 := fun t => c66 h h1 h5 _x10 t _x13 _x12
  have h8 : ¬ p false 1 6 := fun t => c186 h h1 h5 t _x20 _x13 _x12
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  exact c441 h _x25 h9 _x28 h11 _x42 h10
theorem c14217 (_x22 : p true 0 1) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x24 : ¬ p true 0 3) (_x20 : p false 4 6) (_x4 : p false 0 4) (_x26 : p true 0 5) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : ¬ p true 1 4 := fun t => c469 h _x26 _x25 t _x28 _x36 _x42
  have h2 : ¬ p true 4 6 := fun t => c389 h _x25 _x22 _x28 _x35 _x42 t
  have h3 : ¬ p true 4 5 := fun t => c393 h _x25 _x22 _x28 _x36 _x42 t
  have h4 : ¬ p true 3 5 := fun t => c263 h _x27 _x22 _x28 _x33 t _x42
  have h5 : ¬ p true 3 6 := fun t => c265 h _x26 _x22 _x28 _x33 t _x42
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c1647 h _x24 _x29 h4 h5 h1 t h3 h2)
  have h8 : ¬ p false 1 6 := fun t => c572 h _x4 h0 h6 _x10 t _x20
  have h9 : ¬ p true 1 6 := fun t => c477 h _x26 _x25 h7 _x28 t _x42
  exact c11 h h8 h9
theorem c14218 (_x20 : p false 4 6) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c14206 h t _x21 _x37 _x29 _x7)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h4 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 0 3 := fun t => c14212 h t _x20 _x13 _x4 _x5 _x21 _x37 _x29 _x7
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : ¬ p false 2 5 := fun t => c112 h _x4 h11 h8 h3 t _x13
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h14 : ¬ p false 2 3 := fun t => c14216 h t h10 _x20 _x13 _x4 h0 h1 h2 h3 h4 h6 _x29 h9
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h16 : ¬ p true 0 1 := fun t => c14217 h t h15 h13 h10 _x20 _x4 h0 h1 h2 h3 h5 h6 _x29 h9
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h18 : ¬ p false 0 2 := fun t => c4881 h _x4 h11 h17 t
  have h19 : ¬ p false 3 5 := fun t => c14135 h t h12 h11 _x13 h17 _x20 _x4 _x21 h3 h7 _x7
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h18 t)
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c17 h h19 t)
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c1528 h h18 _x7 h14 h4 _x5 h19 t _x21)
  have h23 : ¬ p true 4 6 := fun t => c629 h h1 h20 h15 h21 h2 t
  have h24 : ¬ p true 1 6 := fun t => c381 h h6 h0 h21 h15 h9 t
  have h25 : ¬ p true 4 5 := fun t => c725 h h6 h1 t h21 h15 h5
  have h26 : ¬ p true 2 4 := fun t => c707 h h6 h1 t h15 h21 h2
  have h27 : ¬ p false 3 6 := fun t => c532 h h11 h17 h3 h22 _x20 t
  have h28 : p true 1 5 := Classical.byContradiction (fun t => c1292 h h16 _x29 t h24 h26 _x37 h25 h23)
  have h29 : p true 3 6 := Classical.byContradiction (fun t => c18 h h27 t)
  exact c371 h h6 h0 h28 h9 h15 h29
theorem c14219 (_x22 : p true 0 1) (_x24 : p true 0 3) (_x20 : ¬ p false 4 6) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x5 : ¬ p false 0 5) (_x25 : p true 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p true 1 4 := fun t => c469 h h3 _x25 t _x28 h1 h2
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : ¬ p true 2 5 := fun t => c389 h _x25 _x22 _x28 t h2 h0
  have h7 : ¬ p true 3 5 := fun t => c273 h _x24 _x22 _x28 h1 h2 t
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h10 : ¬ p false 0 2 := fun t => c98 h _x4 t h8 _x10 _x8 _x16
  have h11 : ¬ p false 0 3 := fun t => c112 h _x4 t _x8 _x10 h8 _x13
  have h12 : ¬ p false 0 1 := fun t => c42 h _x4 t _x8 h9 h8 _x13
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c1129 h h12 h10 h11 _x5 t _x15 _x20 _x21)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c1127 h h12 h10 h11 _x5 _x15 t _x20 _x21)
  exact c830 h h13 h5 _x13 h8 h9 h14
theorem c14220 (_x35 : p true 2 5) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x41 : p true 4 6) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) : False := by
  have h0 : ¬ p true 3 5 := fun t => c693 h _x25 _x24 t _x35 _x36 _x41
  have h1 : ¬ p true 2 3 := fun t => c677 h _x25 _x24 t _x35 _x42 _x41
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  exact c62 h _x4 _x1 _x10 h2 h3 _x13
theorem c14221 (_x24 : p true 0 3) (_x20 : ¬ p false 4 6) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x5 : ¬ p false 0 5) (_x25 : p true 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p true 0 1 := fun t => c14219 h t _x24 _x20 _x13 _x4 _x5 _x25 _x21 _x10 _x15 _x16 _x8 _x28
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : ¬ p true 2 5 := fun t => c14220 h t h4 _x24 h0 _x13 _x4 _x25 h1 _x10 h2
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : ¬ p false 0 2 := fun t => c98 h _x4 t h6 _x10 _x8 _x16
  have h8 : ¬ p false 3 5 := fun t => c42 h _x4 h4 _x8 t h6 _x13
  have h9 : ¬ p false 2 3 := fun t => c58 h _x4 h4 _x10 h6 t _x16
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  exact c629 h _x25 h10 h12 h11 h1 h0
theorem c14222 (_x13 : p false 2 4) (_x4 : p false 0 4) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c14206 h t _x21 _x37 _x29 _x7)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h4 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 4 6 := fun t => c14218 h t _x13 _x4 _x5 _x21 _x37 _x29 _x7
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p true 0 3 := fun t => c14221 h t h9 _x13 _x4 _x5 h1 _x21 h3 h4 h6 h7 h8
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : ¬ p false 0 1 := fun t => c14158 h _x13 h11 t h9 h0 _x4 _x21 h3 h5 _x37 h7 _x7
  have h14 : ¬ p false 2 5 := fun t => c112 h _x4 h12 h7 h3 t _x13
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  exact c389 h h1 h15 h8 h16 h2 h10
theorem c14223 (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x24 : p true 0 3) (_x20 : p false 4 6) (_x13 : ¬ p false 2 4) (_x4 : p false 0 4) (_x5 : ¬ p false 0 5) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : ¬ p true 1 6 := fun t => c477 h h1 _x25 h2 h0 t _x42
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : ¬ p true 3 5 := fun t => c697 h _x25 _x24 t _x42 h5 h2
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p false 0 3 := fun t => c572 h _x4 t h7 _x10 h4 _x20
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c13957 h t h8 _x13 h7 _x14 _x19 h4 _x5 _x15 _x8 _x7)
  have h11 : ¬ p true 3 6 := fun t => c705 h _x25 _x24 t _x42 h9 h2
  have h12 : ¬ p false 3 6 := fun t => c528 h _x4 h10 _x10 h7 t _x20
  exact c18 h h12 h11
theorem c14224 (_x22 : p true 0 1) (_x24 : p true 0 3) (_x20 : p false 4 6) (_x13 : ¬ p false 2 4) (_x4 : p false 0 4) (_x5 : ¬ p false 0 5) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : ¬ p true 1 6 := fun t => c477 h h1 _x25 h2 h0 t _x42
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : ¬ p true 3 5 := fun t => c697 h _x25 _x24 t _x42 h5 h2
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p false 0 3 := fun t => c572 h _x4 t h7 _x10 h4 _x20
  have h9 : ¬ p true 4 5 := fun t => c393 h _x25 _x22 h0 h5 _x42 t
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14223 h t h10 _x24 _x20 _x13 _x4 _x5 _x25 _x42 _x10 _x15 _x8 _x7)
  have h12 : ¬ p false 2 3 := fun t => c850 h h4 _x10 h11 t _x16 _x20
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c13969 h t _x13 h12 h8 h7 h10 h4 _x5 _x15 _x8 _x7)
  exact c14134 h _x22 h13 h14 _x20 h1 _x4 _x42 _x10 _x27 h0
end A5.SevenCert
