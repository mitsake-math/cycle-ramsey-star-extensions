import A5Seven089
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c19500 (_x27 : ¬ p true 0 6) (_x25 : ¬ p true 0 4) (_x14 : ¬ p false 2 5) (_x26 : ¬ p true 0 5) (_x19 : p false 4 5) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x30 : ¬ p true 1 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c887 h t _x25 _x26 _x27 _x29 _x30 h0 _x32)
  have h9 : ¬ p false 2 6 := fun t => c18912 h h6 h7 t _x19 h3
  have h10 : ¬ p false 2 4 := fun t => c18930 h h7 t h5 _x19 h3
  have h11 : ¬ p false 3 4 := fun t => c620 h h7 h3 _x19 t h4 h5
  have h12 : ¬ p false 3 6 := fun t => c618 h h7 h3 _x19 h6 h4 t
  have h13 : ¬ p false 3 5 := fun t => c604 h h7 h2 _x19 t h4 h5
  have h14 : ¬ p false 4 6 := fun t => c16972 h t _x19 h3 h12 h5 h7 h13 h11 _x14 h1 h9 h4
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c645 h h8 _x23 _x34 h15 t _x38
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p false 0 2 := fun t => c18972 h h2 h17 h5 t _x19
  exact c5967 h h12 _x14 h2 h10 h9 h18 _x19 h17 h5 h11 h13
theorem c19501 (_x25 : ¬ p true 0 4) (_x14 : ¬ p false 2 5) (_x26 : ¬ p true 0 5) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c19500 h t _x25 _x14 _x26 _x19 _x29 _x38 _x32 _x23 _x34 _x30)
  have h6 : ¬ p true 5 6 := fun t => c635 h h5 _x23 _x34 _x37 _x38 t
  have h7 : ¬ p true 4 6 := fun t => c647 h h5 _x23 _x35 _x38 _x37 t
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h10 : ¬ p false 0 2 := fun t => c18972 h h3 h8 h2 t _x19
  have h11 : ¬ p false 2 6 := fun t => c18973 h h8 t _x19 h3 h4
  have h12 : ¬ p false 3 6 := fun t => c512 h h3 h4 h1 t h8 _x19
  have h13 : ¬ p false 2 4 := fun t => c18906 h h9 h8 h0 t h4
  have h14 : ¬ p false 3 4 := fun t => c504 h h0 h4 h1 t h9 h8
  have h15 : ¬ p false 3 5 := fun t => c508 h h3 h4 h1 t h8 h9
  exact c5967 h h12 _x14 h3 h13 h11 h10 _x19 h8 h2 h14 h15
theorem c19502 (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 0 5 := fun t => c19499 h t _x19 _x35 h2 _x38 _x23 _x34 _x36 h1 _x39 _x37
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c19501 h t _x14 h3 _x19 _x35 _x29 _x38 _x32 _x23 _x34 _x30 _x37)
  have h6 : ¬ p true 5 6 := fun t => c667 h h5 _x23 _x36 t _x38 _x37
  have h7 : ¬ p true 4 6 := fun t => c649 h h5 _x23 _x35 _x38 _x39 t
  have h8 : ¬ p true 0 6 := fun t => c719 h t h5 _x37 _x38 _x35 _x36
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h12 : ¬ p false 0 2 := fun t => c18916 h h1 h4 h10 h9 t
  have h13 : ¬ p false 0 3 := fun t => c550 h h11 t h2 h1 _x19 h9
  have h14 : ¬ p false 2 4 := fun t => c18928 h h0 h10 h11 t h4
  have h15 : ¬ p false 3 5 := fun t => c614 h h11 h4 t h2 h1 h10
  have h16 : ¬ p false 3 4 := fun t => c610 h h11 h4 h0 h2 t h10
  have h17 : ¬ p false 2 6 := fun t => c18912 h h1 h11 t _x19 h4
  have h18 : ¬ p false 3 6 := fun t => c618 h h11 h4 _x19 h1 h2 t
  exact c1418 h h12 h14 _x14 h17 h13 h16 h15 h18
theorem c19503 (_x25 : p true 0 4) (_x14 : p false 2 5) (_x5 : p false 0 5) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 4 6 := fun t => c649 h _x25 _x23 _x35 _x38 _x39 t
  have h1 : ¬ p true 0 6 := fun t => c719 h t _x25 _x37 _x38 _x35 _x36
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  exact c18902 h h2 h3 _x14 _x9 _x5
theorem c19504 (_x19 : p false 4 5) (_x35 : p true 2 5) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p true 0 5 := fun t => c19499 h t _x19 _x35 h0 _x38 _x23 _x34 _x36 h2 _x39 _x37
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c19502 h t _x19 _x35 _x29 _x38 _x32 _x23 _x34 _x36 _x30 _x39 _x37)
  have h6 : ¬ p true 0 4 := fun t => c19503 h t h5 h4 _x35 _x38 _x23 _x36 h2 _x39 _x37
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : ¬ p false 0 6 := fun t => c18950 h t h7 h1 h5 _x19
  have h9 : ¬ p false 4 6 := fun t => c18941 h t h4 h5 h1 h7
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  exact c647 h h10 _x23 _x35 _x38 _x37 h11
theorem c19505 (_x29 : ¬ p true 1 3) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c19494 h t _x23 _x22 _x34 _x36 _x30 _x39 _x37)
  have h3 : ¬ p true 1 6 := fun t => c185 h _x23 _x22 t _x39 _x37 _x34
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c19498 h t _x29 _x23 _x22 _x34 _x36 _x30 _x39 _x37)
  have h7 : ¬ p false 4 5 := fun t => c19504 h t h6 _x29 h2 h3 _x23 _x34 _x36 _x30 _x39 _x37
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : ¬ p true 0 6 := fun t => c639 h t _x23 _x34 h8 h2 _x39
  have h10 : ¬ p true 0 4 := fun t => c661 h t _x23 _x36 _x39 h2 h8
  have h11 : ¬ p true 0 5 := fun t => c659 h t _x23 _x36 _x39 _x37 h8
  have h12 : ¬ p false 2 5 := fun t => c19495 h h8 t _x29 h2 h3 _x23 _x34 _x36 _x30 _x39 _x37
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c887 h t h10 h11 h9 _x29 _x30 h0 h3)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h17 : ¬ p true 4 6 := fun t => c665 h h14 _x23 _x36 t h8 h2
  have h18 : ¬ p true 5 6 := fun t => c641 h h14 _x23 _x34 h8 t _x39
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h21 : ¬ p false 0 2 := fun t => c18971 h h1 h19 h15 h20 t
  have h22 : ¬ p false 0 3 := fun t => c552 h h16 t h5 h4 h19 h20
  have h23 : ¬ p false 3 5 := fun t => c614 h h13 h16 t h5 h4 h19
  have h24 : ¬ p false 3 4 := fun t => c610 h h13 h16 h1 h5 t h19
  exact c18383 h h16 h21 h12 h19 h4 h5 h22 h20 h15 h23 h24
theorem c19506 (_x23 : p true 0 2) (_x22 : p true 0 1) (_x37 : p true 3 4) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c19494 h t _x23 _x22 _x34 _x36 _x30 _x39 _x37)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c19505 h t _x23 _x22 _x34 _x36 _x30 _x39 _x37)
  have h2 : ¬ p true 0 6 := fun t => c159 h t _x22 h1 _x37 _x34 _x36
  have h3 : ¬ p true 4 5 := fun t => c45 h _x23 _x22 h1 h0 t _x34
  exact c11779 h h3 h2 h1
theorem c19507 (_x29 : p true 1 3) (_x2 : p false 0 2) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 0 4 := fun t => c163 h t _x22 _x29 _x39 _x36 _x34
  have h1 : ¬ p true 0 6 := fun t => c159 h t _x22 _x29 _x37 _x34 _x36
  have h2 : ¬ p false 0 3 := fun t => c17407 h h0 t _x2
  exact c11931 h h2 h1 _x29
theorem c19508 (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 0 2 := fun t => c19506 h t _x22 _x37 _x34 _x36 _x30 _x39
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : ¬ p true 1 3 := fun t => c19507 h t h3 _x22 _x34 _x36 _x39 _x37
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p false 0 3 := fun t => c17407 h _x25 t h3
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : ¬ p true 1 6 := fun t => c181 h h7 _x22 t _x36 _x34 _x37
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c892 h h2 _x25 t _x27 h4 _x30 h0 h8)
  have h10 : ¬ p true 4 5 := fun t => c699 h h9 h7 _x39 _x36 _x34 t
  have h11 : ¬ p true 5 6 := fun t => c685 h h9 h7 _x37 _x34 _x36 t
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  exact c18946 h h5 h1 h13 h12 h3
theorem c19509 (_x27 : ¬ p true 0 6) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 0 2 := fun t => c19506 h t _x22 _x37 _x34 _x36 _x30 _x39
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : ¬ p true 1 3 := fun t => c19507 h t h3 _x22 _x34 _x36 _x39 _x37
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c19508 h t _x27 _x22 _x34 _x36 _x30 _x39 _x37)
  have h9 : ¬ p true 0 5 := fun t => c713 h t h8 _x34 _x36 _x39 _x38
  have h10 : ¬ p true 1 2 := fun t => c151 h h8 _x22 t _x36 _x39 _x37
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c901 h h2 t h9 _x27 h10 h4 _x30 h0)
  have h13 : ¬ p true 1 6 := fun t => c181 h h12 _x22 t _x36 _x34 _x37
  have h14 : ¬ p true 5 6 := fun t => c697 h h8 h12 _x38 t _x36 _x34
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : ¬ p false 2 4 := fun t => c444 h h11 h3 t h6 h15 h16
  have h18 : ¬ p false 4 6 := fun t => c18916 h h6 h11 t h16 h3
  have h19 : ¬ p false 4 5 := fun t => c18946 h h6 h7 h16 t h3
  have h20 : ¬ p false 2 3 := fun t => c322 h h7 h3 t h5 h1 h16
  have h21 : ¬ p false 3 5 := fun t => c18976 h h16 h7 t h3 h5
  have h22 : ¬ p false 3 6 := fun t => c18917 h h11 t h3 h5 h16
  have h23 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h24 : ¬ p true 2 5 := fun t => c693 h h8 h12 _x38 t _x36 h23
  have h25 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h24)
  have h26 : ¬ p false 0 3 := fun t => c336 h t h3 h25 h16 h15 h5
  have h27 : ¬ p false 0 4 := fun t => c18943 h h6 h16 t h7 h25
  exact c1618 h h26 h20 h21 h22 h27 h17 h19 h18
theorem c19510 (_x24 : p true 0 3) (_x25 : p true 0 4) (_x28 : ¬ p true 1 2) (_x27 : p true 0 6) (_x38 : p true 3 5) (_x29 : ¬ p true 1 3) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 2 5 := fun t => c719 h _x27 _x25 _x37 _x38 t _x36
  have h1 : ¬ p true 0 5 := fun t => c737 h _x27 t _x38 _x37 _x34 _x36
  have h2 : ¬ p true 1 6 := fun t => c181 h _x24 _x22 t _x36 _x34 _x37
  have h3 : ¬ p true 5 6 := fun t => c697 h _x25 _x24 _x38 t _x36 _x34
  have h4 : ¬ p true 4 5 := fun t => c695 h _x27 _x24 _x38 t _x34 _x36
  exact c1339 h _x28 _x29 _x30 h2 h1 h0 h4 h3
theorem c19511 (_x25 : p true 0 4) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c19509 h t _x38 _x22 _x34 _x36 _x30 _x39 _x37)
  have h2 : ¬ p true 0 5 := fun t => c737 h h1 t _x38 _x37 _x34 _x36
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p true 1 2 := fun t => c147 h h1 _x22 t _x34 _x37 _x39
  have h5 : ¬ p true 0 2 := fun t => c19506 h t _x22 _x37 _x34 _x36 _x30 _x39
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p true 1 3 := fun t => c19507 h t h6 _x22 _x34 _x36 _x39 _x37
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h10 : ¬ p true 2 5 := fun t => c719 h h1 _x25 _x37 _x38 t _x36
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : ¬ p true 0 3 := fun t => c19510 h t _x25 h4 h1 _x38 h7 _x22 _x34 _x36 _x30 _x37
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p false 0 4 := fun t => c18026 h t h13 h6 h8
  have h15 : ¬ p false 4 5 := fun t => c104 h h13 h6 h11 t h9 h8
  have h16 : ¬ p false 2 4 := fun t => c110 h h3 h13 h8 h9 t h11
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h18 : ¬ p true 1 6 := fun t => c541 h _x25 _x22 t _x39 _x38 h17
  have h19 : ¬ p true 2 3 := fun t => c725 h h1 _x25 h17 _x38 t _x36
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h22 : ¬ p false 2 6 := fun t => c352 h h3 h13 h8 h20 t h11
  have h23 : ¬ p false 5 6 := fun t => c18429 h h13 t h20 h1 h3 h6 _x38 _x36 h17
  have h24 : ¬ p false 0 6 := fun t => c358 h t h13 h21 h11 h0 h20
  exact c17346 h h3 h13 h20 h16 h9 h23 h15 h11 h22 h24 h14
theorem c19512 (_x38 : p true 3 5) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 0 2 := fun t => c19506 h t _x22 _x37 _x34 _x36 _x30 _x39
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : ¬ p true 1 3 := fun t => c19507 h t h3 _x22 _x34 _x36 _x39 _x37
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c19509 h t _x38 _x22 _x34 _x36 _x30 _x39 _x37)
  have h8 : ¬ p true 0 5 := fun t => c737 h h7 t _x38 _x37 _x34 _x36
  have h9 : ¬ p true 1 2 := fun t => c147 h h7 _x22 t _x34 _x37 _x39
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h11 : ¬ p true 0 4 := fun t => c19511 h t _x38 _x22 _x34 _x36 _x30 _x39 _x37
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c17407 h h11 t h3
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c911 h h2 t h11 h8 h9 h4 _x30 h0)
  have h15 : ¬ p true 1 6 := fun t => c181 h h14 _x22 t _x36 _x34 _x37
  have h16 : ¬ p true 4 5 := fun t => c695 h h7 h14 _x38 t _x34 _x36
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h19 : ¬ p false 2 6 := fun t => c460 h h12 h3 t h17 h1 h18
  have h20 : ¬ p false 2 3 := fun t => c84 h h12 h3 t h5 h1 h18
  have h21 : ¬ p false 3 5 := fun t => c18992 h h12 t h5 h18 h3
  have h22 : ¬ p false 5 6 := fun t => c18972 h h12 t h17 h3 h18
  have h23 : ¬ p false 4 6 := fun t => c18914 h h10 t h18 h17 h3
  have h24 : ¬ p false 3 4 := fun t => c18933 h h10 t h3 h5 h18
  have h25 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h26 : ¬ p false 2 5 := fun t => c13222 h h21 _x39 h22 h19 t h24 h6 h20 h13 h3 h23
  have h27 : ¬ p true 2 5 := fun t => c683 h h7 h14 _x37 _x34 t h25
  exact c14 h h26 h27
theorem c19513 (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x2 : p false 0 2) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : ¬ p false 0 3 := fun t => c17407 h _x25 t _x2
  have h2 : ¬ p false 4 5 := fun t => c18992 h h0 _x17 _x8 t _x2
  have h3 : ¬ p false 2 5 := fun t => c102 h h0 _x2 t _x17 _x8 _x9
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  exact c687 h _x27 h4 _x37 h5 h6 _x36
theorem c19514 (_x35 : p true 2 5) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 6 := fun t => c181 h _x24 _x22 t _x36 _x34 _x37
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p true 0 2 := fun t => c19506 h t _x22 _x37 _x34 _x36 _x30 _x39
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : ¬ p true 1 3 := fun t => c19507 h t h3 _x22 _x34 _x36 _x39 _x37
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p true 3 5 := fun t => c19512 h t _x22 _x34 _x36 _x30 _x39 _x37
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c19513 h t _x27 h7 h5 h3 _x36 h1 _x37)
  have h9 : ¬ p true 1 2 := fun t => c147 h _x27 _x22 t _x34 _x37 _x39
  have h10 : ¬ p true 4 5 := fun t => c701 h h8 _x24 _x39 _x36 _x35 t
  have h11 : ¬ p true 5 6 := fun t => c683 h _x27 _x24 _x37 _x34 _x35 t
  have h12 : ¬ p true 0 5 := fun t => c733 h _x27 t _x35 _x34 _x37 _x39
  exact c1338 h h9 h4 _x30 h0 h12 h6 h10 h11
theorem c19515 (_x40 : ¬ p true 4 5) (_x35 : ¬ p true 2 5) (_x32 : ¬ p true 1 6) (_x24 : p true 0 3) (_x28 : ¬ p true 1 2) (_x38 : ¬ p true 3 5) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c1337 h _x28 _x29 _x30 _x32 _x35 _x38 _x40 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c1341 h _x28 _x29 _x30 _x32 t _x35 _x38 _x40)
  exact c685 h h1 _x24 _x37 _x34 _x36 h0
theorem c19516 (_x24 : p true 0 3) (_x27 : p true 0 6) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p true 0 2 := fun t => c19506 h t _x22 _x37 _x34 _x36 _x30 _x39
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 1 3 := fun t => c19507 h t h2 _x22 _x34 _x36 _x39 _x37
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p true 3 5 := fun t => c19512 h t _x22 _x34 _x36 _x30 _x39 _x37
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c19513 h t _x27 h6 h4 h2 _x36 h0 _x37)
  have h8 : ¬ p true 1 2 := fun t => c147 h _x27 _x22 t _x34 _x37 _x39
  have h9 : ¬ p true 1 6 := fun t => c181 h _x24 _x22 t _x36 _x34 _x37
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p true 2 5 := fun t => c19514 h t _x24 _x27 _x22 _x34 _x36 _x30 _x39 _x37
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h13 : ¬ p false 0 6 := fun t => c334 h t h2 h12 h6 h4 h10
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19515 h t h11 h9 _x24 h8 h5 h3 _x34 _x36 _x30 _x37)
  have h15 : ¬ p true 0 5 := fun t => c699 h t _x24 _x39 _x36 _x34 h14
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c1340 h h8 h3 _x30 h9 h15 h11 h5 t)
  have h18 : ¬ p false 3 4 := fun t => c18932 h h6 t h0 h2 h16
  have h19 : ¬ p false 2 4 := fun t => c90 h h16 h2 t h0 h4 h6
  have h20 : ¬ p false 2 6 := fun t => c338 h h16 h2 t h10 h4 h6
  have h21 : ¬ p true 2 3 := fun t => c681 h h7 _x24 t _x36 h17 h14
  have h22 : p false 0 1 := Classical.byContradiction (fun t => c17382 h h14 h2 h20 h13 h4 t)
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h21)
  have h24 : ¬ p false 4 5 := fun t => c15175 h h0 h23 _x36 h2 h22 t _x34 _x27 _x37 h4
  have h25 : ¬ p false 5 6 := fun t => c308 h h2 h22 h10 t h6 h23
  exact c18305 h h10 h16 h2 h19 h25 h4 h12 h6 h18 h24
theorem c19517 (_x11 : p false 1 6) (_x16 : ¬ p false 3 4) (_x14 : p false 2 5) (_x19 : ¬ p false 4 5) (_x13 : ¬ p false 2 4) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 _x8
  have h2 : ¬ p false 3 6 := fun t => c332 h _x3 _x2 _x14 h0 _x11 t
  have h3 : ¬ p false 5 6 := fun t => c336 h _x3 _x2 _x14 t _x11 _x8
  have h4 : ¬ p false 2 6 := fun t => c340 h _x3 _x2 t _x11 h0 _x17
  have h5 : ¬ p false 0 6 := fun t => c334 h t _x2 _x14 _x17 _x8 _x11
  exact c1818 h h1 _x13 _x16 _x19 h5 h4 h2 h3
theorem c19518 (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) (_x1 : ¬ p false 0 1) (_x5 : p false 0 5) (_x11 : ¬ p false 1 6) (_x16 : ¬ p false 3 4) (_x14 : p false 2 5) (_x19 : ¬ p false 4 5) (_x13 : ¬ p false 2 4) (_x4 : ¬ p false 0 4) (_x8 : p false 1 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c17382 h h0 _x2 _x15 t _x8 _x1)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c1817 h _x4 _x13 _x16 _x19 _x11 _x15 t _x21)
  exact c18915 h h2 h1 _x14 _x8 _x5
theorem c19519 (_x15 : p false 2 6) (_x5 : p false 0 5) (_x11 : ¬ p false 1 6) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x13 : ¬ p false 2 4) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 _x8
  have h2 : ¬ p false 0 6 := fun t => c19016 h h0 t _x17 _x3 _x15
  have h3 : ¬ p false 3 6 := fun t => c342 h _x5 _x2 _x15 t _x8 h0
  exact c18901 h h3 _x5 _x3 _x19 _x11 h2 _x16 _x13 h1 _x8
theorem c19520 (_x14 : p false 2 5) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x2 : p false 0 2) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 4 5 := fun t => c19028 h _x17 _x9 _x3 t _x2
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  have h3 : ¬ p false 2 4 := fun t => c92 h _x3 _x2 t _x9 h0 _x17
  have h4 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 _x8
  have h5 : ¬ p false 3 4 := fun t => c100 h _x3 _x2 _x14 h0 _x9 t
  have h6 : ¬ p false 1 6 := fun t => c19517 h t h5 _x14 h1 h3 _x3 _x17 _x8 _x2
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p true 2 3 := fun t => c179 h _x25 _x22 h7 _x36 t _x37
  have h9 : ¬ p true 0 5 := fun t => c419 h t _x22 h7 _x36 _x34 h2
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h12 : ¬ p false 0 1 := fun t => c18896 h h0 h11 _x3 _x2 _x8 _x14 h10 t
  have h13 : ¬ p false 2 6 := fun t => c19519 h t h11 h6 h5 h1 h3 _x3 _x17 _x8 _x2
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c17382 h h2 _x2 h13 t _x8 h12)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c19518 h h13 t h12 h11 h6 h5 _x14 h1 h3 h4 _x8 _x2)
  exact c18974 h h15 h14 _x14 _x8 _x3
theorem c19521 (_x27 : p true 0 6) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 5 := fun t => c19512 h t _x22 _x34 _x36 _x30 _x39 _x37
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c19506 h t _x22 _x37 _x34 _x36 _x30 _x39
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p true 1 3 := fun t => c19507 h t h4 _x22 _x34 _x36 _x39 _x37
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c19513 h t _x27 h2 h6 h4 _x36 h7 _x37)
  have h9 : ¬ p true 0 3 := fun t => c19516 h t _x27 _x22 _x34 _x36 _x30 _x39 _x37
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c18026 h t h10 h4 h6
  have h12 : ¬ p false 2 4 := fun t => c92 h h10 h4 t h7 h0 h2
  have h13 : ¬ p false 4 5 := fun t => c19028 h h2 h7 h10 t h4
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h15 : ¬ p false 2 5 := fun t => c19520 h t h10 h8 h2 h6 h4 _x22 _x34 _x36 h7 _x37
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h17 : ¬ p true 0 5 := fun t => c733 h _x27 t h16 _x34 _x37 _x39
  have h18 : ¬ p true 1 6 := fun t => c421 h h8 _x22 t _x36 h16 h14
  have h19 : ¬ p true 2 3 := fun t => c723 h _x27 h8 h14 h16 t _x39
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h23 : ¬ p false 3 4 := fun t => c18932 h h2 t h7 h4 h20
  have h24 : ¬ p false 3 6 := fun t => c18937 h h2 t h4 h21 h20
  have h25 : ¬ p false 2 6 := fun t => c338 h h20 h4 t h21 h6 h2
  have h26 : ¬ p false 5 6 := fun t => c18983 h h10 h2 h21 t h4
  have h27 : ¬ p false 0 6 := fun t => c18887 h t h22 h21 h20 h2
  exact c1818 h h11 h12 h23 h13 h27 h25 h24 h26
theorem c19522 (_x3 : p false 0 3) (_x25 : p true 0 4) (_x27 : ¬ p true 0 6) (_x17 : p false 3 5) (_x23 : ¬ p true 0 2) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 1 2 := fun t => c151 h _x25 _x22 t _x36 _x39 _x37
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : ¬ p true 1 3 := fun t => c19507 h t h2 _x22 _x34 _x36 _x39 _x37
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p false 4 5 := fun t => c19028 h _x17 _x9 _x3 t h2
  have h6 : ¬ p false 2 5 := fun t => c19520 h t _x3 _x25 _x17 h4 h2 _x22 _x34 _x36 _x9 _x37
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h9 : ¬ p true 0 3 := fun t => c701 h _x25 t _x39 _x36 h8 h7
  have h10 : ¬ p true 0 5 := fun t => c721 h t _x25 _x37 _x39 _x36 h8
  have h11 : ¬ p true 1 6 := fun t => c421 h _x25 _x22 t _x36 h8 h7
  exact c899 h _x23 h9 h10 _x27 h1 h3 h0 h11
theorem c19523 (_x22 : p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p true 0 2 := fun t => c19506 h t _x22 _x37 _x34 _x36 _x30 _x39
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 1 3 := fun t => c19507 h t h2 _x22 _x34 _x36 _x39 _x37
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p true 3 5 := fun t => c19512 h t _x22 _x34 _x36 _x30 _x39 _x37
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : ¬ p true 0 6 := fun t => c19521 h t _x22 _x34 _x36 _x30 _x39 _x37
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c19508 h t h7 _x22 _x34 _x36 _x30 _x39 _x37)
  have h10 : ¬ p false 5 6 := fun t => c18976 h t h8 h6 h2 h4
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p false 0 3 := fun t => c19522 h t h9 h7 h6 h1 _x22 _x34 _x36 h0 _x39 _x37
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p true 1 6 := fun t => c181 h h13 _x22 t _x36 _x34 _x37
  have h15 : ¬ p true 2 5 := fun t => c705 h h9 h13 _x39 h11 t _x34
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  exact c334 h h8 h2 h17 h6 h4 h16
theorem c19524 (_x21 : ¬ p false 5 6) (_x29 : ¬ p true 1 3) (_x32 : ¬ p true 1 6) (_x35 : ¬ p true 2 5) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : ¬ p false 0 6 := fun t => c334 h t _x2 _x14 _x17 _x8 h0
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p false 0 4 := fun t => c102 h t _x2 _x14 _x17 _x8 h3
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h7 : ¬ p false 3 4 := fun t => c52 h _x2 h6 h3 t _x17 _x14
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h9 : ¬ p true 0 5 := fun t => c685 h t _x24 _x37 _x34 _x36 h8
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p true 2 3 := fun t => c14422 h h8 _x35 _x22 _x32 t _x30 h5 _x34 h9 _x24 _x36 _x29
  have h12 : ¬ p false 2 4 := fun t => c90 h h10 _x2 t h3 _x8 _x17
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c18305 h h0 h10 _x2 h12 _x21 _x8 _x14 _x17 h7 t)
  exact c15175 h h3 h13 _x36 _x2 h6 h14 _x34 h2 _x37 _x8
theorem c19525 (_x29 : ¬ p true 1 3) (_x32 : ¬ p true 1 6) (_x35 : ¬ p true 2 5) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : ¬ p false 0 6 := fun t => c334 h t _x2 _x14 _x17 _x8 h0
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p false 0 4 := fun t => c102 h t _x2 _x14 _x17 _x8 h3
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c19524 h t _x29 _x32 _x35 _x17 _x8 _x14 _x2 _x24 _x22 _x34 _x36 _x30 _x37)
  have h8 : ¬ p false 2 3 := fun t => c308 h _x2 h6 h0 h7 _x17 t
  have h9 : ¬ p false 4 6 := fun t => c404 h _x2 h6 h3 t h7 _x14
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c14749 h h10 _x35 _x29 _x32 h2 _x36 _x22 t _x34 _x24 _x30 _x37)
  exact c14721 h h10 _x32 _x35 h2 h11 _x22 h12 _x34 h5 _x24 _x30 _x29
theorem c19526 (_x42 : p true 5 6) (_x33 : p true 2 3) (_x28 : ¬ p true 1 2) (_x26 : ¬ p true 0 5) (_x27 : p true 0 6) (_x32 : ¬ p true 1 6) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) : False := by
  have h0 : ¬ p true 3 5 := fun t => c707 h _x27 _x25 _x34 _x33 t _x42
  have h1 : ¬ p true 4 5 := fun t => c681 h _x25 _x24 _x33 _x36 _x42 t
  exact c1351 h _x22 _x28 _x30 _x32 _x26 _x35 h0 h1
theorem c19527 (_x42 : ¬ p true 5 6) (_x28 : ¬ p true 1 2) (_x26 : ¬ p true 0 5) (_x27 : p true 0 6) (_x32 : ¬ p true 1 6) (_x35 : ¬ p true 2 5) (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c1350 h _x22 _x28 _x30 _x32 _x26 _x35 t _x42)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c1349 h _x22 _x28 _x30 _x32 _x26 _x35 t _x42)
  exact c695 h _x27 _x24 h0 h1 _x34 _x36
theorem c19528 (_x32 : ¬ p true 1 6) (_x35 : ¬ p true 2 5) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p false 0 4 := fun t => c102 h t _x2 _x14 _x17 _x8 h0
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h4 : ¬ p false 3 4 := fun t => c52 h _x2 h3 h0 t _x17 _x14
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h6 : ¬ p false 0 6 := fun t => c334 h t _x2 _x14 _x17 _x8 h5
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c19525 h t _x32 _x35 _x17 _x8 _x14 _x2 _x24 _x22 _x34 _x36 _x30 _x37)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h8
  have h10 : ¬ p true 1 2 := fun t => c259 h h7 h2 _x37 h8 t _x36
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h12 : ¬ p false 2 4 := fun t => c90 h h11 _x2 t h0 _x8 _x17
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c19527 h t h10 h9 h7 _x32 _x35 _x24 _x22 _x34 _x36 _x30)
  have h14 : ¬ p true 2 3 := fun t => c19526 h h13 t h10 h9 h7 _x32 _x35 h2 _x24 _x22 _x34 _x36 _x30
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p false 4 5 := fun t => c15175 h h0 h15 _x36 _x2 h3 t _x34 h7 _x37 _x8
  have h17 : ¬ p false 5 6 := fun t => c324 h h11 _x2 h15 _x8 h5 t
  exact c18305 h h5 h11 _x2 h12 h17 _x8 _x14 _x17 h4 h16
theorem c19529 (_x11 : p false 1 6) (_x19 : ¬ p false 4 5) (_x12 : p false 2 3) (_x13 : ¬ p false 2 4) (_x5 : p false 0 5) (_x16 : ¬ p false 3 4) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 5 6 := fun t => c324 h _x5 _x2 _x12 _x8 _x11 t
  exact c18305 h _x11 _x5 _x2 _x13 h0 _x8 _x14 _x17 _x16 _x19
theorem c19530 (_x11 : ¬ p false 1 6) (_x19 : ¬ p false 4 5) (_x8 : p false 1 3) (_x16 : ¬ p false 3 4) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x13 : ¬ p false 2 4) (_x12 : p false 2 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c14871 h t _x14 _x11 _x16 _x5 _x19 _x2 _x12 _x4 _x13 _x1 h0 _x17 _x8)
  have h2 : ¬ p false 5 6 := fun t => c18976 h t h1 _x17 _x2 _x8
  have h3 : ¬ p false 3 6 := fun t => c19013 h h0 h1 t _x17 _x2
  have h4 : ¬ p false 2 6 := fun t => c278 h h1 _x1 _x8 _x17 _x14 t
  exact c1817 h _x4 _x13 _x16 _x19 _x11 h4 h3 h2
theorem c19531 (_x42 : p true 5 6) (_x27 : p true 0 6) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p false 0 4 := fun t => c102 h t _x2 _x14 _x17 _x8 h0
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c19528 h t _x35 _x17 _x8 _x14 _x2 _x24 _x22 _x34 _x36 _x30 _x37)
  have h4 : ¬ p true 1 3 := fun t => c233 h h2 _x24 t h3 _x36 _x34
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h6 : ¬ p false 3 4 := fun t => c52 h _x2 h5 h0 t _x17 _x14
  have h7 : ¬ p true 3 5 := fun t => c697 h h2 _x24 t _x42 _x36 _x34
  have h8 : ¬ p true 0 5 := fun t => c685 h t _x24 _x37 _x34 _x36 _x42
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c1361 h _x22 _x28 h4 _x30 h8 _x35 h7 t)
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h11 : ¬ p true 2 3 := fun t => c671 h _x27 _x24 t _x34 h9 _x42
  have h12 : ¬ p false 2 4 := fun t => c90 h h10 _x2 t h0 _x8 _x17
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h14 : ¬ p false 4 5 := fun t => c15175 h h0 h13 _x36 _x2 h5 t _x34 _x27 _x37 _x8
  have h15 : ¬ p false 1 6 := fun t => c19529 h t h14 h13 h12 h10 h6 _x17 _x8 _x14 _x2
  exact c19530 h h15 h14 _x8 h6 _x14 _x2 _x17 h1 h10 h12 h13 h5
theorem c19532 (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x35 : ¬ p true 2 5) (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 3 5 := fun t => c695 h _x27 _x24 t _x40 _x34 _x36
  have h1 : ¬ p true 0 5 := fun t => c699 h t _x24 _x39 _x36 _x34 _x40
  exact c1360 h _x22 _x28 _x29 _x30 h1 _x35 h0 _x42
theorem c19533 (_x27 : p true 0 6) (_x35 : ¬ p true 2 5) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p false 0 4 := fun t => c102 h t _x2 _x14 _x17 _x8 h0
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c19528 h t _x35 _x17 _x8 _x14 _x2 _x24 h3 _x34 _x36 _x30 _x37)
  have h5 : ¬ p true 1 2 := fun t => c247 h h2 _x24 _x39 h4 t _x34
  have h6 : ¬ p true 1 3 := fun t => c233 h h2 _x24 t h4 _x36 _x34
  have h7 : ¬ p true 5 6 := fun t => c19531 h t _x27 h5 _x35 _x17 _x8 _x14 _x2 _x24 h3 _x34 _x36 _x30 _x37
  have h8 : ¬ p true 4 5 := fun t => c19532 h t h7 _x27 h5 h6 _x35 _x24 h3 _x34 _x36 _x30 _x39
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c1359 h h3 h5 h6 _x30 t _x35 h8 h7)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c1357 h h3 h5 h6 _x30 _x35 t h8 h7)
  exact c737 h _x27 h9 h10 _x37 _x34 _x36
theorem c19534 (_x35 : ¬ p true 2 5) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p false 0 4 := fun t => c102 h t _x2 _x14 _x17 _x8 h1
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h6 : ¬ p false 3 4 := fun t => c52 h _x2 h5 h1 t _x17 _x14
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c19528 h t _x35 _x17 _x8 _x14 _x2 _x24 h4 _x34 _x36 _x30 _x37)
  have h8 : ¬ p true 1 3 := fun t => c233 h h3 _x24 t h7 _x36 _x34
  have h9 : ¬ p true 1 2 := fun t => c247 h h3 _x24 _x39 h7 t _x34
  have h10 : ¬ p true 0 6 := fun t => c19533 h t _x35 _x17 _x8 _x14 _x2 _x24 _x34 _x36 _x30 _x39 _x37
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h12 : ¬ p false 5 6 := fun t => c18976 h t h11 _x17 _x2 _x8
  have h13 : ¬ p false 3 6 := fun t => c19013 h h0 h11 t _x17 _x2
  have h14 : ¬ p false 1 6 := fun t => c334 h h11 _x2 _x14 _x17 _x8 t
  have h15 : ¬ p false 2 6 := fun t => c278 h h11 h5 _x8 _x17 _x14 t
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h17 : ¬ p true 3 5 := fun t => c697 h h3 _x24 t h16 _x36 _x34
  have h18 : ¬ p true 0 5 := fun t => c685 h t _x24 _x37 _x34 _x36 h16
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c1361 h h4 h9 h8 _x30 h18 _x35 h17 t)
  have h21 : ¬ p false 2 4 := fun t => c90 h h19 _x2 t h1 _x8 _x17
  have h22 : ¬ p true 2 3 := fun t => c681 h h3 _x24 t _x36 h16 h20
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c1817 h h2 h21 h6 t h14 h15 h13 h12)
  have h24 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h22)
  exact c56 h _x2 h5 h1 h23 _x17 h24
theorem c19535 (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x42 : ¬ p true 5 6) (_x26 : ¬ p true 0 5) (_x40 : ¬ p true 4 5) (_x35 : p true 2 5) (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 2 := fun t => c14552 h _x36 _x42 _x26 _x35 _x41 _x27 _x24 _x30 _x37 _x29 t
  exact c1358 h _x22 h0 _x29 _x30 _x26 _x38 _x40 _x42
theorem c19536 (_x17 : p false 3 5) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p false 0 4 := fun t => c102 h t _x2 _x14 _x17 _x8 h2
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c19534 h t _x17 _x8 _x14 _x2 _x24 _x34 _x36 _x30 _x39 _x37)
  have h6 : ¬ p true 4 5 := fun t => c701 h h4 _x24 _x39 _x36 h5 t
  have h7 : ¬ p true 0 5 := fun t => c721 h t h4 _x37 _x39 _x36 h5
  have h8 : ¬ p true 5 6 := fun t => c705 h h4 _x24 _x39 t h5 _x34
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h11 : ¬ p false 0 6 := fun t => c18946 h h2 t h10 h9 _x2
  have h12 : ¬ p false 4 6 := fun t => c404 h _x2 h1 h2 t h10 _x14
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h15 : ¬ p true 3 5 := fun t => c711 h h13 h4 _x34 h5 t _x39
  have h16 : p true 1 3 := Classical.byContradiction (fun t => c19535 h t h15 h14 h13 h8 h7 h6 h5 _x24 h0 _x36 _x30 _x37)
  have h17 : ¬ p true 1 6 := fun t => c233 h h4 _x24 h16 t _x36 _x34
  have h18 : ¬ p true 1 2 := fun t => c259 h h13 h4 _x37 h16 t _x36
  exact c1348 h h0 h18 _x30 h17 h7 h15 h6 h8
theorem c19537 (_x35 : p true 2 5) (_x27 : p true 0 6) (_x38 : p true 3 5) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 4 := fun t => c719 h _x27 t _x37 _x38 _x35 _x36
  have h2 : ¬ p true 4 6 := fun t => c691 h _x27 _x24 _x38 _x35 _x34 t
  have h3 : ¬ p true 5 6 := fun t => c683 h _x27 _x24 _x37 _x34 _x35 t
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  exact c18971 h h0 h5 h4 h6 _x2
theorem c19538 (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x26 : ¬ p true 0 5) (_x40 : ¬ p true 4 5) (_x27 : p true 0 6) (_x17 : ¬ p false 3 5) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p false 0 6 := fun t => c18946 h h1 t h2 h0 _x2
  have h4 : ¬ p true 1 3 := fun t => c6727 h _x17 h3 t
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c1344 h _x22 h4 _x30 t _x26 _x35 _x40 _x42)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c1359 h _x22 t h4 _x30 _x26 _x35 _x40 _x42)
  exact c245 h _x27 _x24 _x37 _x34 h6 h5
theorem c19539 (_x21 : p false 5 6) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x16 : ¬ p false 3 4) (_x12 : ¬ p false 2 3) (_x19 : p false 4 5) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x1 : p false 0 1) (_x9 : p false 1 4) : False := by
  have h0 : ¬ p false 4 6 := fun t => c404 h _x2 _x1 _x9 t _x21 _x14
  have h1 : ¬ p false 2 6 := fun t => c400 h _x2 _x1 _x9 _x19 _x21 t
  have h2 : ¬ p false 1 6 := fun t => c18972 h _x4 _x21 t _x2 _x19
  exact c1721 h _x3 _x12 _x16 _x17 _x6 h2 h1 h0
theorem c19540 (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) (_x4 : p false 0 4) (_x16 : ¬ p false 3 4) (_x12 : ¬ p false 2 3) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x9 : p false 1 4) (_x39 : p true 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 6 := fun t => c16863 h _x2 _x16 _x9 _x8 t h0 _x14 _x4
  have h2 : ¬ p false 2 6 := fun t => c16842 h _x5 _x20 _x3 h1 _x9 _x16 t _x8 _x17 _x14 _x4
  exact c13222 h _x17 _x39 _x21 h2 _x14 _x16 _x9 _x12 _x3 _x2 _x20
theorem c19541 (_x27 : p true 0 6) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p false 3 5 := fun t => c19536 h t _x8 _x14 _x2 h1 _x34 _x36 _x30 _x39 _x37
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : ¬ p true 4 5 := fun t => c695 h _x27 h1 h3 t _x34 _x36
  have h8 : ¬ p true 0 5 := fun t => c737 h _x27 t h3 _x37 _x34 _x36
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h11 : ¬ p false 2 3 := fun t => c15175 h h6 t _x36 _x2 h5 h9 _x34 _x27 _x37 _x8
  have h12 : ¬ p false 3 4 := fun t => c40 h _x2 h5 _x8 t h9 _x14
  have h13 : ¬ p true 2 5 := fun t => c19537 h t _x27 h3 _x2 h1 _x34 _x36 _x37
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c19538 h t h13 h8 h7 _x27 h2 _x2 h1 h4 _x34 _x30 _x37)
  have h15 : ¬ p true 0 4 := fun t => c697 h t h1 h3 h14 _x36 _x34
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h17 : ¬ p false 0 6 := fun t => c16863 h _x2 h12 h6 _x8 t h0 _x14 h16
  have h18 : ¬ p false 5 6 := fun t => c19539 h t h17 h16 h12 h11 h9 h2 _x14 _x2 _x3 h5 h6
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c19540 h t h18 h16 h12 h11 h10 h2 _x8 _x14 _x2 _x3 h6 _x39)
  have h20 : ¬ p false 1 6 := fun t => c18914 h h10 h19 h9 t _x2
  have h21 : ¬ p false 2 6 := fun t => c18909 h h19 h0 t h10 h16
  exact c1720 h _x3 h11 h12 h2 h17 h20 h21 h18
theorem c19542 (_x42 : p true 5 6) (_x6 : p false 0 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 4 := fun t => c697 h t _x24 _x38 _x42 _x36 _x34
  have h2 : ¬ p true 0 5 := fun t => c685 h t _x24 _x37 _x34 _x36 _x42
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16863 h _x2 t _x9 _x8 _x6 h0 _x14 h3)
  exact c19000 h h5 h4 h3 _x14 _x8
theorem c19543 (_x8 : p false 1 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p false 3 5 := fun t => c19536 h t _x8 _x14 _x2 h1 _x34 _x36 _x30 _x39 _x37
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p true 0 6 := fun t => c19541 h t _x8 _x14 _x2 _x3 _x34 _x36 _x30 _x39 _x37
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : ¬ p false 4 6 := fun t => c450 h h8 _x2 _x14 h0 h4 t
  have h10 : ¬ p false 3 6 := fun t => c330 h h8 _x2 _x14 h0 _x8 t
  have h11 : ¬ p true 5 6 := fun t => c19542 h t h8 h6 _x8 _x14 _x2 h1 _x34 _x36 h4 _x37
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 4 5 := fun t => c18946 h h4 h8 h12 t _x2
  have h14 : ¬ p false 2 4 := fun t => c394 h h8 h3 h4 t _x14 h12
  have h15 : ¬ p false 0 4 := fun t => c18943 h h4 h12 t h8 _x14
  exact c8537 h h10 h15 h14 h9 h13 _x14 h5 h8 h3 h12 _x3
theorem c19544 (_x17 : ¬ p false 3 5) (_x8 : ¬ p false 1 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x1 : p false 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c11931 h _x3 t h1)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t h1)
  have h8 : ¬ p false 4 6 := fun t => c19097 h h0 h1 t _x17 _x14 h3
  have h9 : ¬ p true 4 5 := fun t => c695 h h4 h5 h6 t _x34 _x36
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p false 1 6 := fun t => c454 h h7 _x2 _x14 h10 _x9 t
  have h12 : ¬ p false 5 6 := fun t => c18946 h _x9 h7 t h10 _x2
  have h13 : ¬ p false 2 6 := fun t => c18912 h _x9 h7 t h10 h3
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c1727 h _x3 _x8 t _x17 h11 h13 h8 h12)
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c1722 h _x3 _x8 t _x17 h11 h13 h8 h12)
  exact c18939 h h14 h15 h3 h10 _x1
theorem c19545 (_x19 : p false 4 5) (_x6 : p false 0 6) (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x8 : ¬ p false 1 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x1 : p false 0 1) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 4 6 := fun t => c450 h _x6 _x2 _x14 h0 _x9 t
  have h2 : ¬ p false 3 4 := fun t => c52 h _x2 _x1 _x9 t _x17 _x14
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 2 3 := fun t => c56 h _x2 _x1 _x9 _x19 _x17 t
  have h7 : ¬ p false 1 6 := fun t => c454 h _x6 _x2 _x14 _x19 _x9 t
  have h8 : ¬ p false 2 6 := fun t => c18912 h _x9 _x6 t _x19 h5
  exact c1732 h _x3 _x8 h6 h2 h7 h8 h1 _x21
theorem c19546 (_x6 : p false 0 6) (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x8 : ¬ p false 1 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x1 : p false 0 1) (_x34 : p true 2 4) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : ¬ p false 3 4 := fun t => c52 h _x2 _x1 _x9 t _x17 _x14
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c11931 h _x3 t h3)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h8 : ¬ p false 3 6 := fun t => c19013 h h0 _x6 t _x17 _x2
  have h9 : ¬ p false 4 5 := fun t => c19545 h t _x6 _x21 _x17 _x8 _x14 _x2 _x3 _x1 _x9
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : ¬ p true 2 3 := fun t => c671 h h6 h7 t _x34 h10 h1
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c18926 h h12 t _x9 h5 _x17
  have h14 : ¬ p false 1 6 := fun t => c18887 h _x6 h12 t h5 _x17
  have h15 : ¬ p false 2 6 := fun t => c290 h _x6 _x1 h0 _x17 h12 t
  have h16 : ¬ p false 2 4 := fun t => c46 h h5 _x1 _x9 t h12 _x17
  exact c1817 h h13 h16 h2 h9 h14 h15 h8 _x21
theorem c19547 (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x1 : p false 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x9 : p false 1 4) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : ¬ p false 3 4 := fun t => c52 h _x2 _x1 _x9 t _x17 _x14
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p true 2 3 := fun t => c671 h _x27 _x24 t _x34 h4 h0
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p false 0 4 := fun t => c18926 h h6 t _x9 h3 _x17
  have h8 : ¬ p false 2 4 := fun t => c46 h h3 _x1 _x9 t h6 _x17
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h10 : ¬ p true 1 6 := fun t => c233 h h9 _x24 _x29 t _x36 _x34
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c304 h _x2 _x1 h11 t _x17 _x14
  have h13 : ¬ p false 2 6 := fun t => c298 h h3 _x1 h11 t h6 _x17
  exact c1818 h h7 h8 h1 _x19 _x6 h13 h12 _x21
theorem c19548 (_x15 : ¬ p false 2 6) (_x12 : ¬ p false 2 3) (_x19 : p false 4 5) (_x6 : ¬ p false 0 6) (_x21 : ¬ p false 5 6) (_x16 : ¬ p false 3 4) (_x8 : ¬ p false 1 3) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c1735 h _x3 _x8 _x12 _x16 _x6 t _x15 _x21)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c1733 h _x3 _x8 _x12 _x16 _x6 _x15 t _x21)
  exact c18914 h h2 h4 _x19 h3 _x2
theorem c19549 (_x21 : ¬ p false 5 6) (_x8 : ¬ p false 1 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x1 : p false 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c19544 h t _x8 _x14 _x2 _x3 _x1 _x34 _x36 _x9)
  have h2 : ¬ p false 3 4 := fun t => c52 h _x2 _x1 _x9 t h1 _x14
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c11931 h _x3 t h3)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h8 : ¬ p false 0 6 := fun t => c19546 h t _x21 h1 _x8 _x14 _x2 _x3 _x1 _x34 _x9
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19547 h t h8 _x21 h1 h6 h3 _x14 _x2 h7 _x1 _x34 _x36 _x9)
  have h10 : ¬ p false 2 3 := fun t => c56 h _x2 _x1 _x9 h9 h1 t
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c19548 h t h10 h9 h8 _x21 h2 _x8 _x2 _x3)
  have h12 : ¬ p false 4 6 := fun t => c412 h _x2 _x1 h0 h9 t h11
  have h13 : ¬ p false 1 6 := fun t => c458 h h5 _x2 h11 t _x9 h9
  exact c1734 h _x3 _x8 h10 h2 h8 h13 h12 _x21
theorem c19550 (_x42 : p true 5 6) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x33 : p true 2 3) (_x28 : ¬ p true 1 2) (_x27 : p true 0 6) (_x26 : ¬ p true 0 5) (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 2 5 := fun t => c683 h _x27 _x24 _x37 _x34 t _x42
  exact c19526 h _x42 _x33 _x28 _x26 _x27 _x32 h0 _x25 _x24 _x22 _x34 _x36 _x30
theorem c19551 (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x25 : p true 0 4) (_x28 : ¬ p true 1 2) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 6 := fun t => c233 h _x25 _x24 _x29 t _x36 _x34
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c18489 h _x36 _x40 _x42 _x28 t _x27 _x29 _x37 _x24 _x25 _x34)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c1348 h _x22 _x28 _x30 h0 h1 t _x40 _x42)
  exact c719 h _x27 _x25 _x37 h3 h2 _x36
theorem c19552 (_x19 : p false 4 5) (_x6 : ¬ p false 0 6) (_x8 : ¬ p false 1 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c11931 h _x3 t h0)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c19549 h t _x8 _x14 _x2 _x3 h4 _x34 _x36 h3)
  have h6 : ¬ p false 4 6 := fun t => c404 h _x2 h4 h3 t h5 _x14
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : ¬ p true 1 2 := fun t => c227 h h1 h2 h0 t _x34 h7
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c19544 h t _x8 _x14 _x2 _x3 h4 _x34 _x36 h3)
  have h10 : ¬ p false 3 4 := fun t => c52 h _x2 h4 h3 t h9 _x14
  have h11 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h12 : ¬ p false 2 3 := fun t => c56 h _x2 h4 h3 _x19 h9 t
  have h13 : ¬ p false 2 6 := fun t => c400 h _x2 h4 h3 _x19 h5 t
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c1736 h _x3 _x8 h12 h10 _x6 t h13 h6)
  have h16 : ¬ p false 0 4 := fun t => c456 h t _x2 _x14 h5 h15 h3
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h18 : ¬ p true 1 6 := fun t => c233 h h17 h2 h0 t _x36 _x34
  have h19 : ¬ p true 5 6 := fun t => c19550 h t h18 h17 h14 h8 h1 h11 h2 _x22 _x34 _x36 _x30 _x37
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19551 h t h19 h17 h8 h1 h0 h2 _x22 _x34 _x36 _x30 _x37)
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c19527 h h19 h8 h11 h1 h18 t h2 _x22 _x34 _x36 _x30)
  exact c687 h h1 h2 _x37 h20 h21 _x36
theorem c19553 (_x32 : ¬ p true 1 6) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x40 : p true 4 5) (_x28 : ¬ p true 1 2) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x26 : ¬ p true 0 5) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x30 : ¬ p true 1 4) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c1350 h _x22 _x28 _x30 _x32 _x26 _x35 _x38 t)
  have h3 : ¬ p false 2 3 := fun t => c308 h _x2 h0 h1 _x21 _x17 t
  have h4 : ¬ p true 2 3 := fun t => c671 h _x27 _x24 t _x34 _x40 h2
  exact c12 h h3 h4
theorem c19554 (_x6 : ¬ p false 0 6) (_x8 : ¬ p false 1 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c11931 h _x3 t h1)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c19549 h t _x8 _x14 _x2 _x3 h5 _x34 _x36 h4)
  have h7 : ¬ p false 4 6 := fun t => c404 h _x2 h5 h4 t h6 _x14
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p true 1 2 := fun t => c227 h h2 h3 h1 t _x34 h8
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c19544 h t _x8 _x14 _x2 _x3 h5 _x34 _x36 h4)
  have h11 : ¬ p false 3 4 := fun t => c52 h _x2 h5 h4 t h10 _x14
  have h12 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h13 : ¬ p false 4 5 := fun t => c19552 h t _x6 _x8 _x14 _x2 _x3 _x22 _x34 _x36 _x30 _x37
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h15 : ¬ p true 3 5 := fun t => c695 h h2 h3 t h14 _x34 _x36
  have h16 : ¬ p true 2 5 := fun t => c687 h h2 h3 _x37 h14 t _x36
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c19553 h t h16 h15 h14 h9 h6 h10 h2 h12 _x2 h3 _x22 _x34 _x30)
  have h18 : ¬ p true 0 4 := fun t => c233 h t h3 h1 h17 _x36 _x34
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h20 : ¬ p false 2 3 := fun t => c88 h h19 _x2 t h10 h0 h4
  have h21 : ¬ p false 1 6 := fun t => c456 h h19 _x2 _x14 h6 t h4
  have h22 : ¬ p false 2 6 := fun t => c464 h h19 _x2 t h6 h0 h4
  exact c1736 h _x3 _x8 h20 h11 _x6 h21 h22 h7
theorem c19555 (_x14 : p false 2 5) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p false 1 3 := fun t => c19543 h t _x14 _x2 _x3 _x34 _x36 _x30 _x39 _x37
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c19544 h t h4 _x14 _x2 _x3 h2 _x34 _x36 h3)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c19549 h t h4 _x14 _x2 _x3 h2 _x34 _x36 h3)
  have h7 : ¬ p false 4 6 := fun t => c404 h _x2 h2 h3 t h6 _x14
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c19554 h t h4 _x14 _x2 _x3 h1 _x34 _x36 _x30 _x37)
  have h9 : ¬ p false 2 3 := fun t => c18975 h h8 h6 t h5 h2
  have h10 : ¬ p false 4 5 := fun t => c18946 h h3 h8 h6 t _x2
  have h11 : ¬ p false 2 4 := fun t => c394 h h8 h2 h3 t _x14 h6
  have h12 : ¬ p false 0 4 := fun t => c18943 h h3 h6 t h8 _x14
  exact c18889 h h0 h4 h12 _x3 h7 h10 h8 h11 h9 _x2
theorem c19556 (_x8 : ¬ p false 1 3) (_x35 : p true 2 5) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c11931 h _x3 t h3)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h7 : ¬ p true 4 5 := fun t => c687 h h5 h0 _x37 t _x35 _x36
  have h8 : ¬ p true 5 6 := fun t => c683 h h5 h0 _x37 _x34 _x35 t
  have h9 : ¬ p true 3 5 := fun t => c19537 h _x35 h5 t _x2 h0 _x34 _x36 _x37
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h13 : ¬ p false 2 3 := fun t => c56 h _x2 h1 h2 h10 h12 t
  have h14 : ¬ p false 0 6 := fun t => c18946 h h2 t h11 h10 _x2
  have h15 : ¬ p false 2 6 := fun t => c400 h _x2 h1 h2 h10 h11 t
  have h16 : ¬ p false 4 6 := fun t => c18916 h h2 h6 t h11 _x2
  have h17 : ¬ p false 3 4 := fun t => c18932 h h12 t h2 _x2 h6
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c1736 h _x3 _x8 h13 h17 h14 t h15 h16)
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h20 : ¬ p false 0 4 := fun t => c18972 h t h11 h18 _x2 h10
  have h21 : ¬ p true 1 2 := fun t => c227 h h5 h0 h3 t _x34 h19
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  exact c19551 h h7 h8 h22 h21 h5 h3 h0 _x22 _x34 _x36 _x30 _x37
theorem c19557 (_x21 : p false 5 6) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x35 : p true 2 5) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p false 0 6 := fun t => c18976 h _x21 t _x17 _x2 _x8
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h4 : ¬ p true 4 5 := fun t => c687 h h3 _x24 _x37 t _x35 _x36
  have h5 : ¬ p true 5 6 := fun t => c683 h h3 _x24 _x37 _x34 _x35 t
  have h6 : ¬ p true 0 5 := fun t => c733 h h3 t _x35 _x34 _x37 _x39
  have h7 : ¬ p true 3 5 := fun t => c19537 h _x35 h3 t _x2 _x24 _x34 _x36 _x37
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c19513 h t h3 _x17 _x8 _x2 _x36 h1 _x37)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h10 : ¬ p false 4 6 := fun t => c18916 h h1 h9 t _x21 _x2
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : p true 1 3 := Classical.byContradiction (fun t => c19535 h t h7 h11 h3 h5 h6 h4 _x35 _x24 h0 _x36 _x30 _x37)
  have h13 : ¬ p true 1 2 := fun t => c229 h h8 _x24 h12 t _x36 h11
  exact c19551 h h4 h5 h8 h13 h3 h12 _x24 h0 _x34 _x36 _x30 _x37
theorem c19558 (_x17 : p false 3 5) (_x33 : p true 2 3) (_x8 : p false 1 3) (_x35 : p true 2 5) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p false 5 6 := fun t => c19557 h t _x17 _x8 _x35 _x2 _x24 _x34 _x36 _x30 _x39 _x37
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : ¬ p true 0 5 := fun t => c685 h t _x24 _x37 _x34 _x36 h2
  have h4 : ¬ p true 0 6 := fun t => c683 h t _x24 _x37 _x34 _x35 h2
  have h5 : ¬ p true 0 4 := fun t => c705 h t _x24 _x39 h2 _x35 _x34
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h9 : ¬ p false 4 6 := fun t => c614 h h7 h6 _x17 _x8 h0 t
  have h10 : ¬ p false 4 5 := fun t => c18992 h h8 _x17 _x8 t _x2
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  exact c3012 h _x39 _x37 _x33 _x35 h2 _x34 _x36 h11 h12
theorem c19559 (_x42 : p true 5 6) (_x6 : p false 0 6) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x2 : p false 0 2) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 4 5 := fun t => c2973 h _x34 _x42 _x33 _x35 _x36 t _x39 _x38 _x37
  have h2 : ¬ p true 4 6 := fun t => c2988 h _x42 _x34 _x33 t _x36 _x39 _x38 _x37 _x35
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  exact c18893 h h0 h4 h3 _x6 _x2
theorem c19560 (_x33 : p true 2 3) (_x8 : p false 1 3) (_x35 : p true 2 5) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p false 3 5 := fun t => c19558 h t _x33 _x8 _x35 _x2 _x24 _x34 _x36 _x30 _x39 _x37
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : ¬ p true 0 6 := fun t => c19537 h _x35 t h2 _x2 _x24 _x34 _x36 _x37
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : ¬ p true 1 3 := fun t => c11418 h h1 h3 t
  have h6 : ¬ p true 5 6 := fun t => c19559 h t h4 h2 _x33 _x35 _x2 _x34 _x36 _x39 _x37
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p false 4 5 := fun t => c18946 h h0 h4 h7 t _x2
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : ¬ p true 0 5 := fun t => c699 h t _x24 _x39 _x36 _x34 h9
  have h11 : ¬ p true 0 4 := fun t => c701 h t _x24 _x39 _x36 _x35 h9
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h13 : ¬ p false 4 6 := fun t => c18916 h h0 h12 t h7 _x2
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : ¬ p true 0 2 := fun t => c665 h _x24 t _x36 h14 h9 h2
  exact c3016 h h5 h10 h15 h3 h11 h2 _x34 _x39 h14 h9 _x35 _x33
theorem c19561 (_x38 : p true 3 5) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x35 : p true 2 5) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 6 := fun t => c19537 h _x35 t _x38 _x2 _x24 _x34 _x36 _x37
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : ¬ p false 4 6 := fun t => c202 h h2 _x2 _x12 _x8 _x9 t
  have h4 : ¬ p false 5 6 := fun t => c322 h h2 _x2 _x12 _x8 h0 t
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h7 : ¬ p true 0 5 := fun t => c703 h t _x24 _x39 h5 _x34 _x35
  have h8 : ¬ p true 4 5 := fun t => c2332 h _x37 _x38 h6 h5 t _x39
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  exact c82 h h9 _x2 _x12 _x8 _x9 h10
theorem c19562 (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p false 2 5 := fun t => c19555 h t _x2 _x3 _x34 _x36 _x30 _x39 _x37
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c19556 h t h5 _x2 _x3 h2 _x34 _x36 _x30 _x37)
  have h7 : ¬ p true 2 3 := fun t => c19560 h t h6 h5 _x2 h1 _x34 _x36 _x30 _x39 _x37
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p true 3 5 := fun t => c19561 h t h8 h6 h5 _x2 h1 _x34 _x36 h3 _x39 _x37
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c19557 h t h10 h6 h5 _x2 h1 _x34 _x36 _x30 _x39 _x37
  have h12 : ¬ p false 0 4 := fun t => c88 h t _x2 h8 h10 h0 h3
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  exact c705 h h14 h1 _x39 h13 h5 _x34
theorem c19563 (_x35 : p true 2 5) (_x5 : p false 0 5) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p true 0 6 := fun t => c683 h t h0 _x37 _x34 _x35 _x42
  have h2 : ¬ p true 4 6 := fun t => c657 h h0 _x23 _x35 _x42 t _x37
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h4 : ¬ p true 1 3 := fun t => c11931 h _x3 h1 t
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  exact c614 h h3 _x5 _x17 h6 _x9 h5
theorem c19564 (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x26 : ¬ p true 0 5) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c1346 h _x22 _x29 _x30 t _x26 _x35 _x38 _x40)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c1361 h _x22 t _x29 _x30 _x26 _x35 _x38 _x40)
  exact c201 h _x24 _x23 h1 h0 _x41 _x37
theorem c19565 (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x26 : ¬ p true 0 5) (_x42 : p true 5 6) (_x23 : p true 0 2) (_x3 : ¬ p false 0 3) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p true 3 5 := fun t => c645 h h0 _x23 _x34 _x41 _x42 t
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c19564 h t h1 _x41 _x35 _x40 _x26 _x23 h0 _x22 _x30 _x37)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c11931 h _x3 t h2)
  have h4 : ¬ p true 1 2 := fun t => c227 h h3 h0 h2 t _x34 _x41
  have h5 : ¬ p true 1 6 := fun t => c215 h h3 _x23 _x34 _x37 h2 t
  exact c1351 h _x22 h4 _x30 h5 _x26 _x35 h1 _x40
theorem c19566 (_x29 : p true 1 3) (_x38 : ¬ p true 3 5) (_x8 : p false 1 3) (_x20 : p false 4 6) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x26 : ¬ p true 0 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p false 0 6 := fun t => c614 h t h0 _x17 _x8 h1 _x20
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h4 : ¬ p true 1 6 := fun t => c215 h h3 _x23 _x34 _x37 _x29 t
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c1351 h _x22 t _x30 h4 _x26 _x35 _x38 _x40)
  have h7 : ¬ p false 0 4 := fun t => c606 h h0 t _x20 h5 _x8 _x17
  have h8 : ¬ p true 0 4 := fun t => c259 h h3 t _x37 _x29 h6 _x36
  exact c4 h h7 h8
theorem c19567 (_x8 : p false 1 3) (_x20 : p false 4 6) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 0 5 := fun t => c685 h t _x24 _x37 _x34 _x36 _x42
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p false 0 6 := fun t => c614 h t h1 _x17 _x8 h2 _x20
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : ¬ p true 3 5 := fun t => c635 h h4 _x23 _x34 _x37 t _x42
  have h6 : ¬ p true 1 3 := fun t => c19566 h t h5 _x8 _x20 _x35 _x40 h0 _x17 _x23 _x22 _x34 _x36 _x30 _x37
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c1346 h _x22 h6 _x30 t h0 _x35 h5 _x40)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c1361 h _x22 t h6 _x30 h0 _x35 h5 _x40)
  exact c245 h h4 _x24 _x37 _x34 h8 h7
theorem c19568 (_x42 : p true 5 6) (_x17 : p false 3 5) (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 0 2 := fun t => c19562 h t _x3 _x34 _x36 _x30 _x39 _x37
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p true 0 5 := fun t => c685 h t h2 _x37 _x34 _x36 _x42
  have h7 : ¬ p true 4 5 := fun t => c641 h h2 h1 _x34 t _x42 _x39
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h10 : ¬ p true 2 5 := fun t => c19563 h t h8 _x42 _x17 h1 _x3 _x34 h5 _x37
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : ¬ p true 4 6 := fun t => c19565 h t h10 h7 h6 _x42 h1 _x3 h3 _x34 _x30 _x37
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p false 1 3 := fun t => c19567 h t h13 h10 h7 _x42 _x17 h1 h2 h3 _x34 _x36 _x30 _x37
  have h15 : ¬ p false 0 6 := fun t => c18892 h h13 t h11 h4 h9
  have h16 : p true 1 3 := Classical.byContradiction (fun t => c8 h h14 t)
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h18 : ¬ p true 1 6 := fun t => c215 h h17 h1 _x34 _x37 h16 t
  have h19 : ¬ p true 3 5 := fun t => c635 h h17 h1 _x34 _x37 t _x42
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h21 : p true 1 2 := Classical.byContradiction (fun t => c1351 h h3 t _x30 h18 h6 h10 h19 h7)
  have h22 : ¬ p false 0 4 := fun t => c18941 h h13 h8 h11 h20 t
  have h23 : ¬ p true 0 4 := fun t => c259 h h17 t _x37 h16 h21 _x36
  exact c4 h h22 h23
theorem c19569 (_x29 : p true 1 3) (_x26 : ¬ p true 0 5) (_x27 : p true 0 6) (_x25 : p true 0 4) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 6 := fun t => c215 h _x27 _x23 _x34 _x37 _x29 t
  have h1 : ¬ p true 1 2 := fun t => c259 h _x27 _x25 _x37 _x29 t _x36
  exact c19527 h _x42 h1 _x26 _x27 h0 _x35 _x24 _x22 _x34 _x36 _x30
theorem c19570 (_x26 : ¬ p true 0 5) (_x27 : p true 0 6) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 0 2 := fun t => c19562 h t _x3 _x34 _x36 _x30 _x39 _x37
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h4 : ¬ p true 1 3 := fun t => c19569 h t _x26 _x27 _x25 _x35 _x42 h1 h2 h3 _x34 _x36 _x30 _x37
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c14749 h _x33 _x35 h4 t _x27 _x36 h3 _x42 _x34 h2 _x30 _x37)
  have h6 : ¬ p true 1 2 := fun t => c245 h _x27 h2 _x37 _x34 t h5
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c1359 h h3 h6 h4 _x30 _x26 _x35 t _x42)
  exact c19532 h h7 _x42 _x27 h6 h4 _x35 h2 h3 _x34 _x36 _x30 _x39
theorem c19571 (_x27 : p true 0 6) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 0 2 := fun t => c19562 h t _x3 _x34 _x36 _x30 _x39 _x37
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c19570 h t _x27 _x33 _x25 _x35 _x42 _x3 _x34 _x36 _x30 _x39 _x37)
  have h5 : ¬ p true 1 3 := fun t => c10284 h h4 t
  have h6 : ¬ p true 4 5 := fun t => c659 h h4 h1 _x36 _x39 _x37 t
  have h7 : ¬ p true 3 5 := fun t => c737 h _x27 h4 t _x37 _x34 _x36
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c14749 h _x33 _x35 h5 t _x27 _x36 h3 _x42 _x34 h2 _x30 _x37)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c1357 h h3 t h5 _x30 _x35 h7 h6 _x42)
  exact c245 h _x27 h2 _x37 _x34 h9 h8
theorem c19572 (_x20 : p false 4 6) (_x35 : ¬ p true 2 5) (_x17 : p false 3 5) (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : ¬ p true 5 6 := fun t => c19568 h t _x17 _x3 _x34 _x36 _x30 _x39 _x37
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p false 0 4 := fun t => c18903 h _x20 h2 h4 t h0
  have h7 : ¬ p false 2 3 := fun t => c19021 h _x20 h2 t _x17 h5
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h10 : ¬ p true 0 6 := fun t => c19571 h t h9 h8 _x35 h1 _x3 _x34 _x36 _x30 _x39 _x37
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h12 : ¬ p false 0 5 := fun t => c18902 h _x20 h11 h0 h5 t
  have h13 : ¬ p false 4 5 := fun t => c18892 h _x20 h11 h0 h4 t
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  exact c13309 h h14 h13 _x17 _x34 h5 h0 _x20 _x3 _x39
theorem c19573 (_x26 : p true 0 5) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 0 2 := fun t => c19562 h t _x3 _x34 _x36 _x30 _x39 _x37
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h4 : ¬ p true 3 5 := fun t => c643 h _x26 h1 _x34 _x41 _x39 t
  have h5 : ¬ p true 4 5 := fun t => c659 h _x26 h1 _x36 _x39 _x37 t
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c1342 h h3 _x29 _x30 t _x35 h4 h5 _x42)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c1357 h h3 t _x29 _x30 _x35 h4 h5 _x42)
  exact c201 h h2 h1 h7 h6 _x41 _x37
theorem c19574 (_x32 : ¬ p true 1 6) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 4 5 := fun t => c18256 h _x24 _x22 _x41 _x29 _x39 _x32 _x23 _x25 _x34 _x36 t
  exact c1344 h _x22 _x29 _x30 _x32 _x26 _x35 h0 _x42
theorem c19575 (_x27 : ¬ p true 0 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p false 0 2 := fun t => c19562 h t _x3 _x34 _x36 _x30 _x39 _x37
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 1 3 := fun t => c11931 h _x3 _x27 t
  have h10 : ¬ p false 0 4 := fun t => c18943 h h7 h2 t h8 h1
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : ¬ p true 0 5 := fun t => c19573 h t h9 _x41 _x35 _x42 _x3 _x34 _x36 _x30 _x39 _x37
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c19574 h t h12 h11 h9 _x41 _x35 _x42 h4 h5 h6 _x34 _x36 _x30 _x39)
  have h14 : ¬ p true 1 2 := fun t => c201 h h5 h4 t h13 _x41 _x37
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c1359 h h6 h14 h9 _x30 h12 _x35 t _x42)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c1360 h h6 h14 h9 _x30 h12 _x35 t _x42)
  exact c14760 h h15 h4 _x27 h0 h16 _x36 h6 _x42 h11 h5 _x30 h9
theorem c19576 (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x26 : ¬ p true 0 5) (_x27 : p true 0 6) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c1359 h _x22 _x28 _x29 _x30 _x26 _x35 t _x42)
  exact c19532 h h0 _x42 _x27 _x28 _x29 _x35 _x24 _x22 _x34 _x36 _x30 _x39
theorem c19577 (_x29 : ¬ p true 1 3) (_x26 : ¬ p true 0 5) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c19575 h t _x41 _x35 _x42 _x3 _x34 _x36 _x30 _x39 _x37)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : ¬ p false 0 2 := fun t => c19562 h t _x3 _x34 _x36 _x30 _x39 _x37
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c19576 h t _x29 _x26 h0 _x35 _x42 h4 h5 _x34 _x36 _x30 _x39)
  have h7 : ¬ p true 1 6 := fun t => c201 h h4 h3 h6 t _x41 _x37
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c1345 h h5 _x29 _x30 h7 _x26 _x35 t _x42)
  have h9 : ¬ p true 4 5 := fun t => c19495 h t h1 _x29 h8 h7 h3 _x34 _x36 _x30 _x39 _x37
  exact c1344 h h5 _x29 _x30 h7 _x26 _x35 h9 _x42
theorem c19578 (_x26 : ¬ p true 0 5) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c19575 h t _x41 _x35 _x42 _x3 _x34 _x36 _x30 _x39 _x37)
  have h1 : ¬ p false 0 2 := fun t => c19562 h t _x3 _x34 _x36 _x30 _x39 _x37
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c19577 h t _x26 _x41 _x35 _x42 _x3 _x34 _x36 _x30 _x39 _x37)
  have h6 : ¬ p true 1 2 := fun t => c227 h h0 h3 h5 t _x34 _x41
  have h7 : ¬ p true 1 6 := fun t => c215 h h0 h2 _x34 _x37 h5 t
  exact c19527 h _x42 h6 _x26 h0 h7 _x35 h3 h4 _x34 _x36 _x30
theorem c19579 (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x37 : p true 3 4) (_x42 : ¬ p true 5 6) (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c19578 h t _x41 _x35 _x42 _x3 _x34 _x36 _x30 _x39 _x37)
  have h1 : ¬ p true 1 3 := fun t => c10284 h h0 t
  exact c19573 h h0 h1 _x41 _x35 _x42 _x3 _x34 _x36 _x30 _x39 _x37
theorem c19580 (_x35 : ¬ p true 2 5) (_x17 : p false 3 5) (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 5 6 := fun t => c19568 h t _x17 _x3 _x34 _x36 _x30 _x39 _x37
  have h1 : ¬ p false 4 6 := fun t => c19572 h t _x35 _x17 _x3 _x34 _x36 _x30 _x39 _x37
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  exact c19579 h h2 _x35 _x37 h0 _x3 _x34 _x36 _x30 _x39
theorem c19581 (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x40 : ¬ p true 4 5) (_x26 : ¬ p true 0 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 3 5 := fun t => c647 h _x27 _x23 _x35 t _x37 _x41
  exact c19535 h _x29 h0 _x41 _x27 _x42 _x26 _x40 _x35 _x24 _x22 _x36 _x30 _x37
theorem c19582 (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x17 : p false 3 5) (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c19580 h t _x17 _x3 _x34 _x36 _x30 _x39 _x37)
  have h1 : ¬ p false 0 2 := fun t => c19562 h t _x3 _x34 _x36 _x30 _x39 _x37
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p true 4 5 := fun t => c653 h h3 h2 h0 t _x41 _x39
  have h5 : ¬ p true 0 5 := fun t => c703 h t h3 _x39 _x41 _x34 h0
  have h6 : ¬ p true 5 6 := fun t => c19568 h t _x17 _x3 _x34 _x36 _x30 _x39 _x37
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : ¬ p true 0 6 := fun t => c19581 h t _x29 h4 h5 _x41 h0 h6 h2 h3 h8 _x36 _x30 _x37
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c586 h h12 t h9 h10 _x17 h7
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p true 3 5 := fun t => c693 h h14 h3 t h0 _x36 _x41
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c14421 h h0 h8 t _x39 _x30 h14 _x34 h5 _x41 h3 _x36 _x29)
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c1358 h h8 t _x29 _x30 h5 h15 h4 h6)
  exact c201 h h3 h2 h17 h16 _x41 _x37
theorem c19583 (_x41 : p true 4 6) (_x17 : p false 3 5) (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c19580 h t _x17 _x3 _x34 _x36 _x30 _x39 _x37)
  have h1 : ¬ p true 5 6 := fun t => c19568 h t _x17 _x3 _x34 _x36 _x30 _x39 _x37
  have h2 : ¬ p false 0 2 := fun t => c19562 h t _x3 _x34 _x36 _x30 _x39 _x37
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h6 : ¬ p true 0 5 := fun t => c703 h t h4 _x39 _x41 _x34 h0
  have h7 : ¬ p true 4 5 := fun t => c653 h h4 h3 h0 t _x41 _x39
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c19582 h t _x41 _x17 _x3 _x34 _x36 _x30 _x39 _x37)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c11931 h _x3 t h8)
  have h10 : ¬ p true 1 2 := fun t => c227 h h9 h4 h8 t _x34 _x41
  have h11 : ¬ p true 1 6 := fun t => c215 h h9 h3 _x34 _x37 h8 t
  have h12 : ¬ p true 3 5 := fun t => c647 h h9 h3 h0 t _x37 _x41
  exact c1348 h h5 h10 _x30 h11 h6 h12 h7 h1
theorem c19584 (_x4 : p false 0 4) (_x15 : ¬ p false 2 6) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x18 : ¬ p false 3 6) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 2 5 := fun t => c18903 h _x20 _x21 _x1 _x4 t
  have h1 : ¬ p false 1 3 := fun t => c508 h _x4 _x1 t _x17 _x21 _x20
  exact c1420 h _x2 _x13 h0 _x15 _x3 h1 _x16 _x18
theorem c19585 (_x25 : p true 0 4) (_x29 : p true 1 3) (_x37 : p true 3 4) (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c19551 h _x40 _x42 _x25 t _x27 _x29 _x24 _x22 _x34 _x36 _x30 _x37)
  exact c259 h _x27 _x25 _x37 _x29 h0 _x36
theorem c19586 (_x29 : p true 1 3) (_x5 : p false 0 5) (_x20 : p false 4 6) (_x35 : p true 2 5) (_x42 : ¬ p true 5 6) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : ¬ p false 2 4 := fun t => c18906 h _x20 h0 _x5 t h1
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p false 3 6 := fun t => c522 h _x5 h1 h3 _x20 t _x17
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c11931 h _x3 t _x29)
  have h8 : ¬ p true 1 6 := fun t => c215 h h7 h5 _x34 _x37 _x29 t
  have h9 : ¬ p true 4 5 := fun t => c687 h h7 h6 _x37 t _x35 _x36
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h12 : ¬ p false 3 4 := fun t => c542 h _x5 h1 h10 _x20 t _x17
  have h13 : ¬ p false 2 6 := fun t => c18907 h _x20 t _x5 h11 h1
  have h14 : ¬ p false 0 4 := fun t => c19584 h t h13 h12 h2 h4 _x20 h0 _x17 _x2 _x3 h1
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  exact c19585 h h15 _x29 _x37 _x42 h7 h9 h6 _x22 _x34 _x36 _x30
theorem c19587 (_x26 : ¬ p true 0 5) (_x20 : p false 4 6) (_x35 : p true 2 5) (_x42 : ¬ p true 5 6) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p false 2 3 := fun t => c19021 h _x20 h0 t _x17 h1
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h7 : ¬ p true 1 3 := fun t => c19586 h t h6 _x20 _x35 _x42 _x17 _x2 _x3 _x22 _x34 _x36 _x30 _x37
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : ¬ p false 0 6 := fun t => c614 h t h6 _x17 h8 h1 _x20
  have h10 : ¬ p false 0 4 := fun t => c508 h t h5 h8 _x17 h0 _x20
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h13 : ¬ p true 4 5 := fun t => c687 h h11 h4 _x37 t _x35 _x36
  have h14 : ¬ p true 3 5 := fun t => c719 h h11 h12 _x37 t _x35 _x36
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c1358 h _x22 t h7 _x30 _x26 h14 h13 _x42)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c1343 h _x22 h7 _x30 t _x26 h14 h13 _x42)
  exact c261 h h11 h12 _x37 h3 h15 h16
theorem c19588 (_x17 : p false 3 5) (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 0 2 := fun t => c19562 h t _x3 _x34 _x36 _x30 _x39 _x37
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : ¬ p true 5 6 := fun t => c19568 h t _x17 _x3 _x34 _x36 _x30 _x39 _x37
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c19580 h t _x17 _x3 _x34 _x36 _x30 _x39 _x37)
  have h6 : ¬ p true 4 6 := fun t => c19583 h t _x17 _x3 _x34 _x36 _x30 _x39 _x37
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c19587 h t h7 h5 h4 _x17 h0 _x3 h2 _x34 _x36 _x30 _x37)
  have h9 : ¬ p true 1 3 := fun t => c10284 h h8 t
  have h10 : ¬ p true 4 5 := fun t => c659 h h8 h1 _x36 _x39 _x37 t
  have h11 : ¬ p true 0 6 := fun t => c733 h t h8 h5 _x34 _x37 _x39
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  exact c506 h h14 h3 h12 _x17 h13 h7
theorem c19589 (_x14 : ¬ p false 2 5) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x17 : ¬ p false 3 5) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 0 5 := fun t => c19499 h t _x19 h2 _x8 h0 h1 _x34 _x36 _x9 _x39 _x37
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 3 6 := fun t => c618 h _x6 h4 _x19 _x9 _x8 t
  have h6 : ¬ p false 2 6 := fun t => c18912 h _x9 _x6 t _x19 h4
  exact c1418 h _x2 _x13 _x14 h6 _x3 _x16 _x17 h5
theorem c19590 (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x8 : p false 1 3) (_x42 : ¬ p true 5 6) (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : ¬ p false 3 5 := fun t => c19588 h t _x3 _x34 _x36 _x30 _x39 _x37
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : ¬ p false 0 2 := fun t => c19562 h t _x3 _x34 _x36 _x30 _x39 _x37
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h9 : ¬ p false 3 4 := fun t => c502 h h0 h7 _x8 t _x19 h1
  have h10 : ¬ p false 2 4 := fun t => c18949 h h0 h1 h7 _x19 t
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c19589 h t h10 h9 _x19 h0 _x8 h2 h4 _x3 _x34 _x36 h8 _x39 _x37)
  have h12 : ¬ p false 0 4 := fun t => c18943 h h8 h1 t h0 h11
  have h13 : ¬ p false 4 6 := fun t => c18892 h t h0 h11 h7 _x19
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c19575 h _x27 h15 t _x42 _x3 _x34 _x36 _x30 _x39 _x37)
  exact c649 h h14 h5 h16 h3 _x39 h15
theorem c19591 (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x42 : ¬ p true 5 6) (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : ¬ p false 3 5 := fun t => c19588 h t _x3 _x34 _x36 _x30 _x39 _x37
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p false 0 2 := fun t => c19562 h t _x3 _x34 _x36 _x30 _x39 _x37
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h9 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : ¬ p false 4 5 := fun t => c19590 h t _x27 h2 _x42 _x3 _x34 _x36 _x30 _x39 _x37
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h15 : ¬ p true 0 5 := fun t => c699 h t h8 _x39 _x36 _x34 h14
  have h16 : ¬ p true 0 4 := fun t => c14760 h h14 h7 _x27 h0 h5 _x36 h9 _x42 t h8 _x30 _x29
  have h17 : ¬ p true 4 6 := fun t => c665 h h8 h7 _x36 t h14 h5
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h21 : ¬ p false 3 4 := fun t => c610 h h12 h18 h1 h2 t h20
  have h22 : ¬ p false 2 5 := fun t => c18903 h h20 h3 h10 h19 t
  exact c18383 h h18 h6 h22 h20 h11 h2 _x3 h3 h19 h4 h21
theorem c19592 (_x20 : p false 4 6) (_x29 : ¬ p true 1 3) (_x42 : ¬ p true 5 6) (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 3 5 := fun t => c19588 h t _x3 _x34 _x36 _x30 _x39 _x37
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c19591 h t _x29 _x42 _x3 _x34 _x36 _x30 _x39 _x37)
  have h4 : ¬ p true 4 5 := fun t => c695 h h3 h2 h1 t _x34 _x36
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p true 0 5 := fun t => c737 h h3 t h1 _x37 _x34 _x36
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h10 : ¬ p false 0 2 := fun t => c19562 h t _x3 _x34 _x36 _x30 _x39 _x37
  have h11 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h14 : ¬ p false 3 4 := fun t => c504 h h7 h12 h8 t _x20 h9
  have h15 : ¬ p false 2 4 := fun t => c18906 h _x20 h9 h7 t h12
  have h16 : ¬ p false 3 6 := fun t => c510 h h7 h12 h8 t _x20 h5
  have h17 : ¬ p false 2 6 := fun t => c18907 h _x20 t h7 h5 h12
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c1418 h h10 h15 t h17 _x3 h14 h0 h16)
  have h19 : ¬ p false 0 4 := fun t => c18903 h _x20 h9 h12 t h18
  have h20 : ¬ p false 2 3 := fun t => c796 h h13 h8 t h18 h9 _x20
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c19571 h h3 h22 h21 t _x42 _x3 _x34 _x36 _x30 _x39 _x37)
  exact c719 h h3 h21 _x37 h1 h23 _x36
theorem c19593 (_x29 : ¬ p true 1 3) (_x42 : ¬ p true 5 6) (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 3 5 := fun t => c19588 h t _x3 _x34 _x36 _x30 _x39 _x37
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c19591 h t _x29 _x42 _x3 _x34 _x36 _x30 _x39 _x37)
  have h4 : ¬ p false 4 6 := fun t => c19592 h t _x29 _x42 _x3 _x34 _x36 _x30 _x39 _x37
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c19579 h h5 t _x37 _x42 _x3 _x34 _x36 _x30 _x39)
  exact c691 h h3 h2 h1 h6 _x34 h5
theorem c19594 (_x8 : p false 1 3) (_x14 : ¬ p false 2 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x27 : p true 0 6) (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x1 : p false 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 4 6 := fun t => c647 h _x27 h1 h3 h2 _x37 t
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : ¬ p true 4 5 := fun t => c695 h _x27 h6 h2 t _x34 _x36
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p false 3 4 := fun t => c14361 h _x6 h5 _x1 _x34 h6 _x21 h0 _x36 _x27 t _x8
  exact c19589 h _x14 _x13 h9 h8 _x6 _x8 _x17 _x2 _x3 _x34 _x36 _x9 _x39 _x37
theorem c19595 (_x42 : ¬ p true 5 6) (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 3 5 := fun t => c19588 h t _x3 _x34 _x36 _x30 _x39 _x37
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h2 : ¬ p false 0 2 := fun t => c19562 h t _x3 _x34 _x36 _x30 _x39 _x37
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c19593 h t _x42 _x3 _x34 _x36 _x30 _x39 _x37)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t h9
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c11931 h _x3 t h9)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h0 t h9)
  have h13 : ¬ p true 1 6 := fun t => c215 h h11 h3 _x34 _x37 h9 t
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h15 : ¬ p true 4 5 := fun t => c695 h h11 h4 h1 t _x34 _x36
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h18 : ¬ p true 0 4 := fun t => c19585 h t h9 _x37 _x42 h11 h15 h4 h5 _x34 _x36 _x30
  have h19 : ¬ p false 2 4 := fun t => c18930 h h12 t h16 h17 h14
  have h20 : ¬ p false 2 6 := fun t => c18912 h h7 h12 t h17 h14
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h22 : ¬ p false 2 5 := fun t => c18950 h h12 h21 h16 t h17
  have h23 : ¬ p false 1 3 := fun t => c19594 h t h22 h19 h12 h11 h8 h0 h2 _x3 h6 _x34 _x36 h7 _x39 _x37
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c1421 h h2 h19 h22 h20 _x3 h23 t h0)
  have h25 : p false 3 6 := Classical.byContradiction (fun t => c1419 h h2 h19 h22 h20 _x3 h23 h0 t)
  exact c538 h h14 h6 h16 h25 h24 h17
theorem c19596 (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : ¬ p false 0 2 := fun t => c19562 h t _x3 _x34 _x36 _x30 _x39 _x37
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : ¬ p false 3 5 := fun t => c19588 h t _x3 _x34 _x36 _x30 _x39 _x37
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c19595 h t _x3 _x34 _x36 _x30 _x39 _x37)
  have h10 : ¬ p true 0 5 := fun t => c685 h t h4 _x37 _x34 _x36 h9
  have h11 : ¬ p true 4 5 := fun t => c641 h h4 h6 _x34 t h9 _x39
  have h12 : ¬ p true 0 6 := fun t => c635 h t h6 _x34 _x37 h8 h9
  have h13 : ¬ p true 4 6 := fun t => c645 h h4 h6 _x34 t h9 h8
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h12)
  have h17 : ¬ p true 1 3 := fun t => c11418 h h7 h12 t
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h19 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h17)
  have h20 : ¬ p false 2 4 := fun t => c18928 h h0 h18 h16 t h14
  have h21 : ¬ p false 2 5 := fun t => c18892 h h18 h16 t h2 h15
  have h22 : ¬ p false 3 4 := fun t => c610 h h16 h14 h0 h19 t h18
  exact c19589 h h21 h20 h22 h15 h16 h19 h7 h5 _x3 _x34 _x36 h3 _x39 _x37
theorem c19597 (_x38 : p true 3 5) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x3 : p false 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x39 : p true 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 4 := fun t => c697 h t _x24 _x38 _x42 _x36 _x34
  have h2 : ¬ p false 0 2 := fun t => c17407 h h1 _x3 t
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : ¬ p true 4 5 := fun t => c641 h _x24 h3 _x34 t _x42 _x39
  have h5 : ¬ p true 4 6 := fun t => c645 h _x24 h3 _x34 t _x42 _x38
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  exact c554 h _x6 _x3 _x8 h0 h6 h7
theorem c19598 (_x23 : p true 0 2) (_x41 : p true 4 6) (_x38 : ¬ p true 3 5) (_x26 : ¬ p true 0 5) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x29 : ¬ p true 1 3) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 4 5 := fun t => c641 h _x24 _x23 _x34 t _x42 _x39
  have h1 : ¬ p true 2 5 := fun t => c657 h _x24 _x23 t _x42 _x41 _x37
  exact c19564 h _x29 _x38 _x41 h1 h0 _x26 _x23 _x24 _x22 _x30 _x37
theorem c19599 (_x24 : p true 0 3) (_x42 : p true 5 6) (_x6 : p false 0 6) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c19596 h t _x34 _x36 _x30 _x39 _x37)
  have h3 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p true 0 5 := fun t => c685 h t _x24 _x37 _x34 _x36 _x42
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p true 3 5 := fun t => c19597 h t _x24 _x42 _x6 h1 h2 _x34 _x36 _x39
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h10 : ¬ p false 2 6 := fun t => c18911 h _x6 t h1 h7 h9
  have h11 : ¬ p false 4 6 := fun t => c570 h _x6 h2 h9 h0 h5 t
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p true 0 2 := fun t => c19598 h t h12 h8 h6 _x24 _x42 _x29 h3 _x34 _x30 _x39 _x37
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h15 : ¬ p false 2 5 := fun t => c19536 h h9 h1 t h14 _x24 _x34 _x36 _x30 _x39 _x37
  have h16 : ¬ p false 3 6 := fun t => c19013 h h0 _x6 t h9 h14
  exact c5002 h h16 h11 h15 h10 h2 h14 h4
theorem c19600 (_x17 : p false 3 5) (_x2 : p false 0 2) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 6 := fun t => c19016 h h0 _x6 _x17 _x3 t
  have h2 : ¬ p false 4 6 := fun t => c570 h _x6 _x3 _x17 h0 _x9 t
  have h3 : ¬ p false 5 6 := fun t => c18976 h t _x6 _x17 _x2 _x8
  have h4 : ¬ p false 3 6 := fun t => c19013 h h0 _x6 t _x17 _x2
  have h5 : ¬ p false 2 4 := fun t => c92 h _x3 _x2 t _x9 h0 _x17
  have h6 : ¬ p false 4 5 := fun t => c19028 h _x17 _x9 _x3 t _x2
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c5002 h h4 h2 t h1 _x3 _x2 _x1)
  have h8 : ¬ p false 3 4 := fun t => c100 h _x3 _x2 h7 h0 _x9 t
  exact c18301 h _x6 _x3 h5 h3 _x1 _x8 h7 _x17 h8 h6
theorem c19601 (_x2 : p false 0 2) (_x42 : p true 5 6) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 0 3 := fun t => c19599 h t _x42 h1 _x29 _x34 _x36 _x30 _x39 _x37
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c19596 h t _x34 _x36 _x30 _x39 _x37)
  have h5 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h4 _x2)
  have h9 : ¬ p false 3 5 := fun t => c19600 h t _x2 h1 h3 h4 h6 h7
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p true 0 2 := fun t => c667 h h8 t _x36 _x42 h10 _x37
  have h12 : ¬ p true 0 5 := fun t => c713 h t h8 _x34 _x36 _x39 h10
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c897 h h11 h2 h12 _x27 _x29 _x30 h0 t)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c901 h h11 h2 h12 _x27 t _x29 _x30 h0)
  exact c755 h h13 h14 _x34 _x37 h10 _x42
theorem c19602 (_x38 : p true 3 5) (_x26 : ¬ p true 0 5) (_x23 : p true 0 2) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 0 4 := fun t => c667 h t _x23 _x36 _x42 _x38 _x37
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c891 h _x24 h1 _x26 _x27 t _x29 _x30 h0)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c887 h _x24 h1 _x26 _x27 _x29 _x30 h0 t)
  exact c755 h h3 h2 _x34 _x37 _x38 _x42
theorem c19603 (_x4 : p false 0 4) (_x11 : ¬ p false 1 6) (_x17 : p false 3 5) (_x5 : p false 0 5) (_x2 : ¬ p false 0 2) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x3 : p false 0 3) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 4 6 := fun t => c570 h _x6 _x3 _x17 h0 _x9 t
  have h2 : ¬ p false 2 5 := fun t => c19006 h _x3 _x4 _x9 t _x17
  have h3 : ¬ p false 2 4 := fun t => c18938 h t _x5 _x8 _x4 _x17
  have h4 : ¬ p false 3 6 := fun t => c590 h _x6 _x4 _x9 h0 _x17 t
  have h5 : ¬ p false 2 3 := fun t => c18926 h t _x4 _x9 _x5 _x17
  have h6 : ¬ p false 5 6 := fun t => c586 h _x6 _x4 _x9 _x8 _x17 t
  exact c1567 h _x2 h5 h3 h2 _x11 h4 h1 h6
theorem c19604 (_x42 : p true 5 6) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c19596 h t _x34 _x36 _x30 _x39 _x37)
  have h4 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : ¬ p true 0 3 := fun t => c19599 h t _x42 h1 _x29 _x34 _x36 _x30 _x39 _x37
  have h8 : ¬ p false 0 2 := fun t => c19601 h t _x42 _x27 _x29 _x34 _x36 _x30 _x39 _x37
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p true 0 5 := fun t => c637 h t h9 _x34 _x37 _x39 _x42
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p true 3 5 := fun t => c19602 h t h10 h9 h7 _x42 _x27 _x29 _x34 _x36 _x30 _x37
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h14 : ¬ p false 4 6 := fun t => c570 h h1 h3 h13 h0 h6 t
  have h15 : ¬ p false 1 6 := fun t => c19491 h h1 h3 h2 h14 h13 t h9 _x36 h6 _x39 _x37
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : ¬ p false 0 4 := fun t => c19603 h t h15 h13 h11 h8 h1 h2 h3 h6
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h19 : ¬ p true 2 5 := fun t => c655 h h18 h9 t _x42 _x39 _x37
  have h20 : ¬ p true 1 2 := fun t => c199 h h18 h9 t h16 _x39 _x37
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c1361 h h4 h20 _x29 _x30 h10 h19 h12 t)
  have h23 : ¬ p false 5 6 := fun t => c18974 h t h1 h21 h2 h3
  have h24 : ¬ p false 3 4 := fun t => c14313 h h6 h22 _x39 h21 h5 h3 h11 h18 _x42 h0 t
  have h25 : ¬ p false 2 4 := fun t => c110 h h11 h3 h2 h6 t h21
  have h26 : ¬ p true 2 3 := fun t => c633 h h18 h9 t _x39 _x42 h22
  have h27 : p false 4 5 := Classical.byContradiction (fun t => c18301 h h1 h3 h25 h23 h5 h2 h21 h13 h24 t)
  have h28 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h26)
  exact c18919 h h6 h28 h3 h11 h27
theorem c19605 (_x2 : ¬ p false 0 2) (_x21 : p false 5 6) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x3 : p false 0 3) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 2 3 := fun t => c18977 h h0 _x21 h2 _x3 t
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p false 2 5 := fun t => c18974 h _x21 h2 t h5 _x3
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h9 : ¬ p false 4 5 := fun t => c550 h h2 _x3 h5 h8 t _x21
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : ¬ p false 3 4 := fun t => c562 h h2 _x3 t h8 h0 _x21
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h13 : ¬ p true 0 5 := fun t => c659 h t h12 _x36 _x39 _x37 h10
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c552 h h14 _x3 h5 h8 t _x21
  have h16 : ¬ p false 2 6 := fun t => c18940 h _x3 _x21 t h5 h14
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c1468 h _x2 h3 h6 h16 t h11 h9 h15)
  have h19 : ¬ p true 0 3 := fun t => c653 h t h12 h7 h10 h17 _x39
  have h20 : ¬ p false 3 5 := fun t => c586 h h2 h18 h8 h5 t _x21
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c17 h h20 t)
  have h22 : ¬ p true 0 4 := fun t => c661 h t h12 _x36 _x39 h21 h10
  have h23 : p true 1 2 := Classical.byContradiction (fun t => c891 h h19 h22 h13 _x27 t _x29 _x30 h1)
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c887 h h19 h22 h13 _x27 _x29 _x30 h1 t)
  exact c747 h h24 h23 h4 h21 h10 h17
theorem c19606 (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c19596 h t _x34 _x36 _x30 _x39 _x37)
  have h4 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 5 6 := fun t => c19604 h t _x27 _x29 _x34 _x36 _x30 _x39 _x37
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p false 2 5 := fun t => c18974 h h8 h6 t h2 h3
  have h10 : ¬ p false 2 3 := fun t => c18977 h h0 h8 h6 h3 t
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c19605 h t h8 _x27 _x29 h3 _x36 _x30 _x39 _x37)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h3 h12)
  have h14 : ¬ p false 2 6 := fun t => c344 h h3 h12 t h8 h0 h2
  have h15 : ¬ p false 3 6 := fun t => c18982 h h0 h3 t h8 h12
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c5002 h h15 t h9 h14 h3 h12 h5)
  exact c14980 h _x39 h4 h1 h11 h16 _x27 _x34 h13 h7 h3 _x30 _x29
theorem c19607 (_x38 : p true 3 5) (_x2 : p false 0 2) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h2 : ¬ p true 0 5 := fun t => c713 h t h1 _x34 _x36 _x39 _x38
  have h3 : ¬ p true 2 5 := fun t => c719 h _x27 h1 _x37 _x38 t _x36
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h6 : ¬ p false 4 5 := fun t => c104 h _x3 _x2 h5 t _x9 _x8
  have h7 : ¬ p false 2 3 := fun t => c18896 h h0 h4 _x3 _x2 _x8 h5 t _x1
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  exact c725 h _x27 h1 h8 _x38 h9 _x36
theorem c19608 (_x15 : ¬ p false 2 6) (_x11 : ¬ p false 1 6) (_x16 : ¬ p false 3 4) (_x14 : p false 2 5) (_x6 : ¬ p false 0 6) (_x19 : ¬ p false 4 5) (_x13 : ¬ p false 2 4) (_x17 : p false 3 5) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x3 : p false 0 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 5 6 := fun t => c17325 h _x3 h0 _x13 t _x17 _x2 _x19 _x14 _x15 _x6 _x4
  exact c1820 h _x4 _x13 _x16 _x19 _x6 _x11 _x15 h1
theorem c19609 (_x14 : p false 2 5) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 6 := fun t => c19600 h _x17 _x2 t _x8 _x3 _x1 _x9
  have h2 : ¬ p false 4 5 := fun t => c19028 h _x17 _x9 _x3 t _x2
  have h3 : ¬ p false 2 4 := fun t => c92 h _x3 _x2 t _x9 h0 _x17
  have h4 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 _x8
  have h5 : ¬ p false 3 4 := fun t => c100 h _x3 _x2 _x14 h0 _x9 t
  have h6 : ¬ p false 1 6 := fun t => c19517 h t h5 _x14 h2 h3 _x3 _x17 _x8 _x2
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c19608 h t h6 h5 _x14 h1 h2 h3 _x17 h4 _x2 _x3)
  have h8 : ¬ p false 5 6 := fun t => c18985 h t _x3 _x1 h7 _x17
  have h9 : ¬ p false 3 6 := fun t => c288 h _x3 _x1 h0 _x14 h7 t
  exact c1819 h h4 h3 h5 h2 h1 h6 h9 h8
theorem c19610 (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x12 : p false 2 3) (_x5 : p false 0 5) (_x19 : ¬ p false 4 5) (_x13 : ¬ p false 2 4) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x3 : p false 0 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 1 6 := fun t => c360 h _x5 _x3 _x12 _x15 t h0
  exact c19519 h _x15 _x5 h1 _x16 _x19 _x13 _x3 _x17 _x8 _x2
theorem c19611 (_x21 : ¬ p false 5 6) (_x15 : ¬ p false 2 6) (_x16 : ¬ p false 3 4) (_x12 : p false 2 3) (_x5 : p false 0 5) (_x6 : ¬ p false 0 6) (_x19 : ¬ p false 4 5) (_x13 : ¬ p false 2 4) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c1818 h _x4 _x13 _x16 _x19 _x6 _x15 t _x21)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c1820 h _x4 _x13 _x16 _x19 _x6 t _x15 _x21)
  exact c328 h _x5 _x2 _x12 h1 h2 h0
theorem c19612 (_x2 : p false 0 2) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h2 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 _x8
  have h3 : ¬ p true 3 5 := fun t => c19607 h t _x2 _x27 _x8 _x3 _x1 _x34 _x36 _x9 _x39 _x37
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : ¬ p false 2 4 := fun t => c92 h _x3 _x2 t _x9 h0 h4
  have h6 : ¬ p false 4 5 := fun t => c19028 h h4 _x9 _x3 t _x2
  have h7 : ¬ p false 0 6 := fun t => c19600 h h4 _x2 t _x8 _x3 _x1 _x9
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h9 : ¬ p false 2 5 := fun t => c19609 h t h4 _x2 _x8 _x3 _x1 _x9
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h11 : ¬ p true 0 5 := fun t => c733 h _x27 t h10 _x34 _x37 _x39
  have h12 : ¬ p true 2 3 := fun t => c723 h _x27 h1 h8 h10 t _x39
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h15 : ¬ p false 3 4 := fun t => c18932 h h4 t _x9 _x2 h13
  have h16 : ¬ p false 2 6 := fun t => c19610 h t h15 h14 h13 h6 h5 h4 _x2 _x8 _x3
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c19611 h t h16 h15 h14 h13 h7 h6 h5 h2 _x2)
  have h18 : ¬ p false 3 6 := fun t => c18982 h h0 _x3 t h17 _x2
  have h19 : ¬ p false 1 6 := fun t => c18920 h h17 _x3 t h14 h13
  exact c1821 h h2 h5 h15 h6 h7 h19 h16 h18
theorem c19614 (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x14 : p false 2 5) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 5 6 := fun t => c18974 h t _x6 _x14 _x8 _x3
  exact c18301 h _x6 _x3 _x13 h0 _x1 _x8 _x14 _x17 _x16 _x19
theorem c19615 (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x14 : p false 2 5) (_x5 : p false 0 5) (_x19 : ¬ p false 4 5) (_x8 : p false 1 3) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18901 h t _x5 _x3 _x19 _x11 _x6 _x16 _x13 _x4 _x8)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c1820 h _x4 _x13 _x16 _x19 _x6 _x11 _x15 t)
  exact c18984 h h0 h1 _x14 _x3 _x1
theorem c19616 (_x42 : ¬ p true 5 6) (_x25 : p true 0 4) (_x35 : ¬ p true 2 5) (_x26 : ¬ p true 0 5) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c1345 h _x22 _x29 _x30 t _x26 _x35 _x38 _x42)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c1360 h _x22 t _x29 _x30 _x26 _x35 _x38 _x42)
  exact c199 h _x25 _x23 h1 h0 _x39 _x37
theorem c19617 (_x15 : ¬ p false 2 6) (_x12 : p false 2 3) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x14 : p false 2 5) (_x5 : p false 0 5) (_x19 : ¬ p false 4 5) (_x8 : p false 1 3) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x9 : p false 1 4) : False := by
  have h0 : ¬ p false 3 4 := fun t => c19031 h t _x9 _x5 _x3 _x14
  have h1 : ¬ p false 2 4 := fun t => c110 h _x5 _x3 _x8 _x9 t _x14
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c19615 h t _x15 _x6 _x4 h0 h1 _x14 _x5 _x19 _x8 _x3 _x1)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c17346 h _x5 _x3 h2 h1 _x9 t _x19 _x14 _x15 _x6 _x4)
  exact c306 h _x3 _x1 h2 h3 _x14 _x12
theorem c19618 (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c19596 h t _x34 _x36 _x30 _x39 _x37)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c19606 h t _x29 _x34 _x36 _x30 _x39 _x37)
  have h7 : ¬ p false 0 2 := fun t => c19612 h t h6 h5 h4 h3 _x34 _x36 h1 _x39 _x37
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : ¬ p true 3 5 := fun t => c639 h h6 h8 _x34 h9 t _x39
  have h11 : ¬ p true 0 5 := fun t => c659 h t h8 _x36 _x39 _x37 h9
  have h12 : ¬ p true 2 5 := fun t => c651 h h6 h8 t h9 _x37 _x39
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h15 : ¬ p false 2 4 := fun t => c110 h h13 h4 h5 h1 t h14
  have h16 : ¬ p false 3 4 := fun t => c19031 h t h1 h13 h4 h14
  have h17 : ¬ p false 0 4 := fun t => c19006 h h4 t h1 h14 _x17
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h19 : ¬ p false 0 6 := fun t => c19614 h t h16 h15 h14 _x19 _x17 h5 h4 h3
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c19616 h t h18 h12 h11 h10 h8 _x29 h2 _x30 _x39 _x37)
  have h21 : ¬ p true 2 3 := fun t => c623 h h6 h8 t _x37 h9 h20
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h21)
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c19617 h t h22 h19 h17 h14 h13 _x19 h5 h4 h3 h1)
  have h24 : ¬ p false 1 6 := fun t => c360 h h13 h4 h22 h23 t h0
  have h25 : ¬ p false 3 6 := fun t => c288 h h4 h3 h0 h14 h23 t
  exact c18901 h h25 h13 h4 _x19 h24 h19 h16 h15 h17 h5
theorem c19619 (_x15 : p false 2 6) (_x26 : ¬ p true 0 5) (_x33 : p true 2 3) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x3 : p false 0 3) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : ¬ p false 1 6 := fun t => c300 h _x3 h1 t _x15 h0 _x17
  have h3 : ¬ p false 5 6 := fun t => c18985 h t _x3 h1 _x15 _x17
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h6 : ¬ p true 1 2 := fun t => c199 h _x25 _x23 t h4 _x39 _x37
  have h7 : ¬ p true 3 5 := fun t => c635 h _x27 _x23 _x34 _x37 t h5
  have h8 : ¬ p true 4 5 := fun t => c623 h _x27 _x23 _x33 _x37 t h5
  exact c1361 h _x22 h6 _x29 _x30 _x26 _x35 h7 h8
theorem c19620 (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x26 : ¬ p true 0 5) (_x33 : p true 2 3) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c18875 h _x27 _x37 _x22 t _x26 _x29 _x33 _x25 _x32 _x35 _x38 _x23)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c19616 h t _x25 _x35 _x26 _x38 _x23 _x29 _x22 _x30 _x39 _x37)
  exact c623 h _x27 _x23 _x33 _x37 h0 h1
theorem c19621 (_x32 : p true 1 6) (_x26 : ¬ p true 0 5) (_x33 : p true 2 3) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x22 : ¬ p true 0 1) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 2 := fun t => c199 h _x25 _x23 t _x32 _x39 _x37
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c19620 h t _x32 _x26 _x33 _x35 _x25 _x23 _x27 _x29 _x22 _x30 _x39 _x37)
  have h2 : ¬ p true 5 6 := fun t => c667 h _x25 _x23 _x36 t h1 _x37
  have h3 : ¬ p true 4 5 := fun t => c661 h _x25 _x23 _x36 _x39 h1 t
  exact c1359 h _x22 h0 _x29 _x30 _x26 _x35 h3 h2
theorem c19622 (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x22 : ¬ p true 0 1) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 5 6 := fun t => c667 h _x25 _x23 _x36 t _x38 _x37
  have h1 : ¬ p true 4 5 := fun t => c661 h _x25 _x23 _x36 _x39 _x38 t
  exact c1344 h _x22 _x29 _x30 _x32 _x26 _x35 h1 h0
theorem c19623 (_x26 : ¬ p true 0 5) (_x33 : p true 2 3) (_x37 : p true 3 4) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x22 : ¬ p true 0 1) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 1 6 := fun t => c19621 h t _x26 _x33 _x35 _x25 _x23 _x27 _x29 _x22 _x36 _x30 _x39 _x37
  have h1 : ¬ p true 3 5 := fun t => c19622 h t h0 _x26 _x35 _x25 _x23 _x29 _x22 _x36 _x30 _x39 _x37
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c19616 h t _x25 _x35 _x26 h1 _x23 _x29 _x22 _x30 _x39 _x37)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c1346 h _x22 _x29 _x30 h0 _x26 _x35 h1 t)
  exact c623 h _x27 _x23 _x33 _x37 h3 h2
theorem c19624 (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x19 : p false 4 5) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c19596 h t _x34 _x36 _x30 _x39 _x37)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c19606 h t _x29 _x34 _x36 _x30 _x39 _x37)
  have h6 : ¬ p false 0 2 := fun t => c19612 h t h5 h4 h3 h2 _x34 _x36 h0 _x39 _x37
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h9 : ¬ p false 2 3 := fun t => c54 h h3 h2 h0 _x19 h8 t
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c19623 h t h10 _x37 _x35 _x25 h7 h5 _x29 h1 _x36 _x30 _x39)
  have h12 : ¬ p true 4 5 := fun t => c659 h h11 h7 _x36 _x39 _x37 t
  have h13 : ¬ p true 5 6 := fun t => c637 h h11 h7 _x34 _x37 _x39 t
  have h14 : ¬ p true 3 5 := fun t => c737 h h5 h11 t _x37 _x34 _x36
  have h15 : ¬ p true 1 2 := fun t => c14972 h h11 h12 h1 h5 _x34 _x25 h13 h3 _x30 _x37 _x29 t
  exact c1357 h h1 h15 _x29 _x30 _x35 h14 h12 h13
theorem c19625 (_x25 : p true 0 4) (_x19 : p false 4 5) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c19596 h t _x34 _x36 _x30 _x39 _x37)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c19606 h t _x29 _x34 _x36 _x30 _x39 _x37)
  have h6 : ¬ p false 0 2 := fun t => c19612 h t h5 h4 h3 h2 _x34 _x36 h0 _x39 _x37
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c19624 h t _x25 _x19 _x29 _x34 _x36 _x30 _x39 _x37)
  have h9 : ¬ p true 0 5 := fun t => c733 h h5 t h8 _x34 _x37 _x39
  have h10 : ¬ p true 4 5 := fun t => c651 h h5 h7 h8 t _x37 _x39
  have h11 : ¬ p true 3 5 := fun t => c711 h h5 _x25 _x34 h8 t _x39
  have h12 : ¬ p true 5 6 := fun t => c655 h _x25 h7 h8 t _x39 _x37
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c1358 h h1 t _x29 _x30 h9 h11 h10 h12)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c1343 h h1 _x29 _x30 t h9 h11 h10 h12)
  exact c199 h _x25 h7 h13 h14 _x39 _x37
theorem c19626 (_x21 : p false 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x8 : p false 1 3) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 3 := fun t => c19012 h h0 _x3 t _x4 _x19
  have h2 : ¬ p false 2 5 := fun t => c19006 h _x3 _x4 _x9 t _x17
  have h3 : ¬ p false 2 4 := fun t => c19026 h _x1 _x3 _x19 t _x17
  have h4 : ¬ p false 0 6 := fun t => c550 h t _x3 _x8 _x9 _x19 _x21
  have h5 : ¬ p false 3 6 := fun t => c520 h _x3 _x1 _x9 _x19 _x21 t
  have h6 : ¬ p false 4 6 := fun t => c552 h _x5 _x3 _x8 _x9 t _x21
  have h7 : ¬ p false 1 6 := fun t => c576 h _x4 _x3 _x17 _x21 t _x9
  exact c1571 h _x2 h1 h3 h2 h4 h7 h5 h6
theorem c19627 (_x11 : ¬ p false 1 6) (_x21 : ¬ p false 5 6) (_x5 : p false 0 5) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x13 : ¬ p false 2 4) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x8 : p false 1 3) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x9 : p false 1 4) : False := by
  have h0 : ¬ p false 2 5 := fun t => c19006 h _x3 _x4 _x9 t _x17
  have h1 : ¬ p false 0 6 := fun t => c19603 h _x4 _x11 _x17 _x5 _x2 t _x8 _x3 _x9
  exact c19284 h h1 _x21 _x11 _x5 _x9 _x13 _x12 h0 _x1 _x17 _x2
theorem c19628 (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c19596 h t _x34 _x36 _x30 _x39 _x37)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c19606 h t _x29 _x34 _x36 _x30 _x39 _x37)
  have h7 : ¬ p false 0 2 := fun t => c19612 h t h6 h5 h4 h3 _x34 _x36 h1 _x39 _x37
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19618 h t _x17 _x29 _x34 _x36 _x30 _x39 _x37)
  have h9 : ¬ p false 2 4 := fun t => c19026 h h3 h4 h8 t _x17
  have h10 : ¬ p true 0 4 := fun t => c19625 h t h8 _x29 _x34 _x36 _x30 _x39 _x37
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : ¬ p false 2 5 := fun t => c19006 h h4 h11 h1 t _x17
  have h13 : ¬ p false 2 3 := fun t => c19012 h h0 h4 t h11 h8
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h15 : ¬ p true 0 5 := fun t => c733 h h6 t h14 _x34 _x37 _x39
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : ¬ p false 5 6 := fun t => c19626 h t h16 h11 h8 _x17 h7 h5 h4 h3 h1
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c19627 h t h17 h16 h13 h11 h9 _x17 h7 h5 h4 h3 h1)
  have h19 : ¬ p false 4 6 := fun t => c606 h h16 h11 t h18 h5 _x17
  have h20 : ¬ p false 0 6 := fun t => c604 h t h11 h8 _x17 h5 h18
  exact c16306 h h4 h13 h20 h7 h8 h19 h9 h18 h0 h5 h12 h11
theorem c19629 (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c19596 h t _x34 _x36 _x30 _x39 _x37)
  have h1 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c19606 h t _x29 _x34 _x36 _x30 _x39 _x37)
  have h6 : ¬ p false 0 2 := fun t => c19612 h t h5 h4 h0 h2 _x34 _x36 h3 _x39 _x37
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p false 3 5 := fun t => c19628 h t _x29 _x34 _x36 _x30 _x39 _x37
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : ¬ p true 0 5 := fun t => c737 h h5 t h9 _x37 _x34 _x36
  have h11 : ¬ p true 5 6 := fun t => c635 h h5 h7 _x34 _x37 h9 t
  have h12 : ¬ p true 4 5 := fun t => c639 h h5 h7 _x34 t h9 _x39
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h16 : ¬ p false 4 6 := fun t => c552 h h13 h0 h4 h3 t h14
  have h17 : ¬ p true 0 4 := fun t => c19625 h t h15 _x29 _x34 _x36 _x30 _x39 _x37
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h20 : ¬ p true 2 5 := fun t => c647 h h5 h7 t h9 _x37 h18
  have h21 : ¬ p false 2 5 := fun t => c19010 h h0 h19 h4 t h15
  exact c14 h h21 h20
theorem c19630 (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x29 : p true 1 3) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x34 : p true 2 4) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : ¬ p true 1 6 := fun t => c215 h _x27 h2 _x34 _x37 _x29 t
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : ¬ p true 5 6 := fun t => c635 h _x27 h2 _x34 _x37 h5 t
  have h8 : ¬ p true 4 5 := fun t => c639 h _x27 h2 _x34 t h5 _x39
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h11 : ¬ p false 2 4 := fun t => c18949 h h6 h9 _x1 h10 t
  have h12 : ¬ p false 2 5 := fun t => c18943 h _x9 h9 _x4 h6 t
  exact c13387 h h1 h11 _x3 _x17 _x4 h6 h12 h10 h0 h9 h4
theorem c19631 (_x27 : p true 0 6) (_x4 : p false 0 4) (_x29 : p true 1 3) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p true 1 6 := fun t => c215 h _x27 h2 _x34 _x37 _x29 t
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c19630 h t _x27 _x4 _x29 _x3 _x1 _x34 _x9 _x39 _x37)
  have h8 : ¬ p false 2 5 := fun t => c19006 h _x3 _x4 _x9 t h7
  have h9 : ¬ p false 2 4 := fun t => c19003 h h0 _x3 _x4 h7 t
  have h10 : ¬ p false 5 6 := fun t => c576 h _x4 _x3 h7 t h6 _x9
  have h11 : ¬ p false 2 3 := fun t => c18926 h t _x4 _x9 h4 h7
  have h12 : ¬ p false 4 6 := fun t => c572 h _x4 _x3 h7 h0 h6 t
  have h13 : ¬ p false 3 6 := fun t => c592 h h4 _x4 _x9 h6 t h7
  have h14 : ¬ p true 4 5 := fun t => c16310 h _x39 h11 h10 _x9 t h7 h12 h9 _x27 h6 h0 _x36 h8 _x4
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c1568 h h1 h11 h9 h8 t h13 h12 h10)
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  exact c574 h h15 _x3 h7 h16 _x9 h6
theorem c19632 (_x4 : p false 0 4) (_x29 : p true 1 3) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p true 0 6 := fun t => c19631 h t _x4 _x29 _x3 _x1 _x34 _x36 _x9 _x39 _x37
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h3 _x29)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h3 _x29)
  have h7 : ¬ p false 4 6 := fun t => c570 h h4 _x3 h5 h0 _x9 t
  have h8 : ¬ p false 2 5 := fun t => c19006 h _x3 _x4 _x9 t h5
  have h9 : ¬ p false 2 3 := fun t => c18926 h t _x4 _x9 h2 h5
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h13 : ¬ p true 5 6 := fun t => c3012 h _x39 _x37 h12 h11 t _x34 _x36 h10 h6
  have h14 : ¬ p true 1 6 := fun t => c16371 h t h10 h6 h0 _x29 _x36 h11 _x4
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  exact c576 h _x4 _x3 h5 h15 h16 _x9
theorem c19633 (_x14 : ¬ p false 2 5) (_x27 : ¬ p true 0 6) (_x4 : ¬ p false 0 4) (_x29 : p true 1 3) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 4 6 := fun t => c570 h h2 _x3 h1 h0 _x9 t
  have h4 : ¬ p false 2 6 := fun t => c19016 h h0 h2 h1 _x3 t
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : ¬ p true 1 6 := fun t => c807 h t _x29 _x37 h5 h8 _x36
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 4 5 := fun t => c574 h h2 _x3 h1 t _x9 h10
  have h12 : ¬ p false 3 4 := fun t => c616 h h2 h7 h1 t _x9 h10
  have h13 : ¬ p false 2 3 := fun t => c18887 h h2 t h10 h7 h1
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c1468 h t h13 _x14 h4 _x4 h12 h11 h3)
  have h15 : ¬ p false 3 6 := fun t => c19013 h h0 h2 t h1 h14
  exact c5002 h h15 h3 _x14 h4 _x3 h14 _x1
theorem c19634 (_x27 : ¬ p true 0 6) (_x4 : ¬ p false 0 4) (_x29 : p true 1 3) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h6 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h8 : ¬ p false 2 6 := fun t => c19016 h h0 h4 h5 _x3 t
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c19633 h t _x27 _x4 _x29 _x3 _x1 _x36 _x9 _x37)
  have h10 : ¬ p false 3 4 := fun t => c19031 h t _x9 h3 _x3 h9
  have h11 : ¬ p false 1 6 := fun t => c19017 h h4 _x3 t h9 h5
  have h12 : ¬ p false 3 6 := fun t => c19015 h h4 t h9 h5 _x1
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h14 : ¬ p true 0 2 := fun t => c219 h h1 t _x36 h13 _x29 _x37
  have h15 : ¬ p true 2 3 := fun t => c13337 h _x36 h7 h1 _x29 _x37 h13 _x34 t
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h18 : ¬ p false 4 5 := fun t => c19028 h h5 _x9 _x3 t h16
  have h19 : ¬ p false 5 6 := fun t => c18975 h h4 t h17 h5 _x1
  exact c1817 h _x4 h6 h10 h18 h11 h8 h12 h19
theorem c19635 (_x6 : p false 0 6) (_x19 : ¬ p false 4 5) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 6 := fun t => c19016 h h0 _x6 _x17 _x3 t
  have h2 : ¬ p false 3 6 := fun t => c19015 h _x6 t _x14 _x17 _x1
  have h3 : ¬ p false 5 6 := fun t => c18975 h _x6 t _x12 _x17 _x1
  exact c1817 h _x4 _x13 _x16 _x19 _x11 h1 h2 h3
theorem c19636 (_x11 : ¬ p false 1 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x4 : ¬ p false 0 4) (_x29 : p true 1 3) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x34 : p true 2 4) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 3 4 := fun t => c19031 h t _x9 h2 _x3 _x14
  have h4 : ¬ p false 2 4 := fun t => c48 h _x3 _x1 _x9 t _x14 _x17
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h7 : ¬ p true 2 3 := fun t => c257 h _x27 h5 _x34 t _x29 h6
  have h8 : ¬ p true 0 2 := fun t => c215 h _x27 t _x34 _x37 _x29 h6
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h11 : ¬ p false 4 5 := fun t => c18919 h _x9 h9 _x3 h2 t
  have h12 : ¬ p false 0 6 := fun t => c19635 h t h11 h9 _x11 h3 h4 _x14 _x17 _x4 _x3 _x1
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c19608 h t _x11 h3 _x14 h12 h11 h4 _x17 _x4 h10 _x3)
  have h14 : ¬ p false 5 6 := fun t => c18985 h t _x3 _x1 h13 _x17
  have h15 : ¬ p false 3 6 := fun t => c288 h _x3 _x1 h0 _x14 h13 t
  exact c1819 h _x4 h4 h3 h11 h12 _x11 h15 h14
theorem c19637 (_x12 : p false 2 3) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x11 : p false 1 6) (_x13 : ¬ p false 2 4) (_x14 : p false 2 5) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x9 : p false 1 4) : False := by
  have h0 : ¬ p false 4 5 := fun t => c18919 h _x9 _x12 _x3 _x5 t
  have h1 : ¬ p false 5 6 := fun t => c306 h _x3 _x1 _x11 t _x14 _x12
  exact c17346 h _x5 _x3 _x11 _x13 _x9 h1 h0 _x14 _x15 _x6 _x4
theorem c19638 (_x2 : p false 0 2) (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x13 : ¬ p false 2 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x9 : p false 1 4) : False := by
  have h0 : ¬ p false 0 6 := fun t => c19017 h t _x3 _x11 _x14 _x17
  have h1 : ¬ p false 4 5 := fun t => c19028 h _x17 _x9 _x3 t _x2
  have h2 : ¬ p false 5 6 := fun t => c18983 h _x3 _x17 _x11 t _x2
  exact c17346 h _x5 _x3 _x11 _x13 _x9 h2 h1 _x14 _x15 h0 _x4
theorem c19639 (_x40 : p true 4 5) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x32 : ¬ p true 1 6) (_x33 : p true 2 3) (_x28 : ¬ p true 1 2) (_x27 : p true 0 6) (_x25 : p true 0 4) (_x26 : ¬ p true 0 5) (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 2 5 := fun t => c723 h _x27 _x25 _x40 t _x33 _x39
  have h1 : ¬ p true 5 6 := fun t => c623 h _x27 _x23 _x33 _x37 _x40 t
  exact c1350 h _x22 _x28 _x30 _x32 _x26 h0 _x38 h1
theorem c19640 (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x37 : p true 3 4) (_x32 : ¬ p true 1 6) (_x33 : p true 2 3) (_x28 : ¬ p true 1 2) (_x27 : p true 0 6) (_x25 : p true 0 4) (_x26 : ¬ p true 0 5) (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 4 5 := fun t => c19639 h t _x38 _x23 _x32 _x33 _x28 _x27 _x25 _x26 _x22 _x30 _x39 _x37
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c1351 h _x22 _x28 _x30 _x32 _x26 t _x38 h0)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c1348 h _x22 _x28 _x30 _x32 _x26 _x38 h0 t)
  exact c715 h _x27 _x25 _x37 _x33 h1 h2
theorem c19641 (_x14 : p false 2 5) (_x17 : p false 3 5) (_x28 : ¬ p true 1 2) (_x27 : p true 0 6) (_x4 : ¬ p false 0 4) (_x29 : p true 1 3) (_x3 : p false 0 3) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p false 2 4 := fun t => c48 h _x3 h3 h4 t _x14 _x17
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c19636 h t _x14 _x17 _x27 _x4 _x29 _x3 h3 _x34 h4 _x37)
  have h7 : ¬ p false 0 6 := fun t => c19017 h t _x3 h6 _x14 _x17
  have h8 : ¬ p false 2 6 := fun t => c300 h _x3 h3 h6 t _x14 _x17
  have h9 : ¬ p false 2 3 := fun t => c19637 h t h8 h7 h6 h5 _x14 _x4 h2 _x3 h3 h4
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p false 0 2 := fun t => c19638 h t h8 h6 h5 _x14 _x17 _x4 h2 _x3 h4
  have h12 : ¬ p true 1 6 := fun t => c257 h _x27 h0 _x34 h10 _x29 t
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h14 : ¬ p true 3 5 := fun t => c5844 h _x3 h12 h0 _x37 _x27 _x29 h13 t
  exact c19640 h h14 h13 _x37 h12 h10 _x28 _x27 h0 h1 _x22 _x30 _x39
theorem c19642 (_x23 : p true 0 2) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c19596 h t _x34 _x36 _x30 _x39 _x37)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c19629 h t _x34 _x36 _x30 _x39 _x37)
  have h5 : ¬ p false 0 4 := fun t => c19632 h t h4 h3 h2 _x34 _x36 h0 _x39 _x37
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c19634 h t h5 h4 h3 h2 _x34 _x36 h0 _x37)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h8 : ¬ p true 3 5 := fun t => c719 h h6 h7 _x37 t _x35 _x36
  have h9 : ¬ p true 1 2 := fun t => c259 h h6 h7 _x37 h4 t _x36
  have h10 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h11 : ¬ p true 1 6 := fun t => c219 h h7 _x23 _x36 t h4 _x37
  have h12 : ¬ p true 4 5 := fun t => c651 h h6 _x23 _x35 t _x37 _x39
  have h13 : ¬ p true 5 6 := fun t => c655 h h7 _x23 _x35 t _x39 _x37
  exact c1348 h h1 h9 _x30 h11 h10 h8 h12 h13
theorem c19643 (_x17 : p false 3 5) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c19629 h t _x34 _x36 _x30 _x39 _x37)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c19596 h t _x34 _x36 _x30 _x39 _x37)
  have h6 : ¬ p false 0 4 := fun t => c19632 h t h1 h5 h4 _x34 _x36 h2 _x39 _x37
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c19634 h t h6 h1 h5 h4 _x34 _x36 h2 _x37)
  have h9 : ¬ p true 1 2 := fun t => c259 h h8 h7 _x37 h1 t _x36
  have h10 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 2 5 := fun t => c19641 h t _x17 h9 h8 h6 h1 h5 h3 _x34 _x30 _x39 _x37
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h14 : ¬ p true 0 2 := fun t => c19642 h t h13 _x34 _x36 _x30 _x39 _x37
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h16 : ¬ p false 4 5 := fun t => c19028 h _x17 h2 h5 t h15
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h18 : ¬ p true 2 3 := fun t => c723 h h8 h7 h17 h13 t _x39
  have h19 : ¬ p true 1 6 := fun t => c807 h t h1 _x37 h17 h13 _x36
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h22 : ¬ p false 2 6 := fun t => c360 h h11 h5 h20 t h21 h0
  have h23 : ¬ p false 3 6 := fun t => c328 h h11 h15 h20 t h21 h0
  have h24 : ¬ p false 0 6 := fun t => c18887 h t h20 h21 h11 _x17
  have h25 : ¬ p false 4 6 := fun t => c17151 h h5 _x17 h2 h21 h16 h0 h15 t h22 h24 h6
  exact c5002 h h23 h25 h12 h22 h5 h15 h4
theorem c19644 (_x11 : p false 1 6) (_x8 : ¬ p false 1 3) (_x2 : p false 0 2) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 3 := fun t => c358 h _x6 _x3 t _x14 h0 _x11
  have h2 : ¬ p false 3 6 := fun t => c18888 h t _x3 _x14 _x5 _x11
  have h3 : ¬ p false 2 4 := fun t => c496 h _x6 _x5 _x14 t _x9 _x11
  have h4 : ¬ p false 4 5 := fun t => c454 h _x6 _x2 _x14 t _x9 _x11
  exact c1613 h _x8 h1 _x17 h2 _x4 h3 h4 _x20
theorem c19645 (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p true 0 1 := fun t => c19523 h t _x34 _x36 _x30 _x39 _x37
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c19596 h t _x34 _x36 _x30 _x39 _x37)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c19629 h t _x34 _x36 _x30 _x39 _x37)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 0 4 := fun t => c19632 h t h5 h4 h3 _x34 _x36 h1 _x39 _x37
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c19634 h t h8 h5 h4 h3 _x34 _x36 h1 _x37)
  have h11 : ¬ p true 1 2 := fun t => c259 h h10 h9 _x37 h5 t _x36
  have h12 : ¬ p false 3 5 := fun t => c19643 h t _x34 _x36 _x30 _x39 _x37
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h12 t h5)
  have h15 : ¬ p true 2 5 := fun t => c711 h h10 h9 _x34 t h13 _x39
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 4 6 := fun t => c19097 h h0 h5 t h12 h16 h7
  have h18 : ¬ p false 3 4 := fun t => c19031 h t h1 h7 h4 h16
  have h19 : ¬ p true 0 2 := fun t => c13065 h _x36 h12 t _x34 h11 h18 h5
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h19)
  have h21 : ¬ p false 1 3 := fun t => c19612 h h20 h10 t h4 h3 _x34 _x36 h1 _x39 _x37
  have h22 : ¬ p false 1 6 := fun t => c19644 h t h21 h20 h17 h16 h14 h12 h8 h7 h4 h1
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  have h24 : ¬ p true 2 3 := fun t => c257 h h10 h9 _x34 t h5 h23
  have h25 : ¬ p true 4 5 := fun t => c605 h h10 h9 t h13 h5 h23
  have h26 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h24)
  have h27 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h25)
  exact c18919 h h1 h26 h4 h7 h27
theorem c19646 (_x3 : p false 0 3) (_x4 : ¬ p false 0 4) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x13 : p false 2 4) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 3 4 := fun t => c18922 h h0 t _x13 _x3 h2
  have h4 : ¬ p false 2 3 := fun t => c118 h h2 _x3 t _x13 _x9 h0
  have h5 : ¬ p false 3 5 := fun t => c92 h _x3 _x2 _x13 _x9 h0 t
  have h6 : ¬ p false 1 3 := fun t => c110 h h2 _x3 t _x9 _x13 _x14
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h5 t _x29)
  have h8 : ¬ p false 4 6 := fun t => c19097 h h0 _x29 t h5 _x14 h2
  have h9 : ¬ p false 1 6 := fun t => c19644 h t h6 _x2 h8 _x14 h7 h5 _x4 h2 _x3 _x9
  have h10 : ¬ p false 2 6 := fun t => c492 h h7 h2 h0 _x9 _x13 t
  have h11 : ¬ p false 5 6 := fun t => c442 h h7 _x2 _x13 _x9 h0 t
  exact c1712 h h6 h4 h3 h5 h9 h10 h8 h11
theorem c19647 (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x4 : ¬ p false 0 4) (_x14 : p false 2 5) (_x32 : p true 1 6) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x9 : p false 1 4) (_x39 : p true 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p false 0 3 := fun t => c19646 h t _x4 _x14 _x2 _x29 h1 _x9
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h8 : ¬ p false 4 6 := fun t => c19097 h h0 _x29 t _x17 _x14 h5
  have h9 : ¬ p true 4 5 := fun t => c18179 h _x29 h6 _x32 h3 _x34 t
  have h10 : ¬ p false 2 6 := fun t => c492 h h7 h5 h0 _x9 h1 t
  have h11 : ¬ p false 5 6 := fun t => c442 h h7 _x2 h1 _x9 h0 t
  have h12 : ¬ p false 1 6 := fun t => c496 h h7 h5 _x14 h1 _x9 t
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c13222 h _x17 _x39 h11 h10 _x14 t _x9 _x12 h2 _x2 h8)
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c1727 h h2 t _x12 _x17 h12 h10 h8 h11)
  exact c18933 h h5 h14 _x2 h15 h13
theorem c19648 (_x6 : p false 0 6) (_x11 : ¬ p false 1 6) (_x16 : ¬ p false 3 4) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x13 : p false 2 4) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 6 := fun t => c492 h _x6 _x5 h0 _x9 _x13 t
  have h2 : ¬ p false 4 6 := fun t => c18928 h h0 t _x6 _x13 _x5
  have h3 : ¬ p false 5 6 := fun t => c442 h _x6 _x2 _x13 _x9 h0 t
  exact c1732 h _x3 _x8 _x12 _x16 _x11 h1 h2 h3
theorem c19649 (_x11 : ¬ p false 1 6) (_x16 : ¬ p false 3 4) (_x8 : ¬ p false 1 3) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x3 : ¬ p false 0 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x13 : p false 2 4) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 6 := fun t => c19648 h t _x11 _x16 _x8 _x12 _x3 _x2 _x5 _x13 _x9
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c6756 h _x11 _x12 _x3 _x8 _x13 t _x1 _x2 h0 _x16 h1)
  have h3 : ¬ p false 4 6 := fun t => c402 h _x5 _x1 _x9 t h2 _x14
  have h4 : ¬ p false 5 6 := fun t => c396 h _x5 _x1 _x9 _x13 h2 t
  exact c1734 h _x3 _x8 _x12 _x16 h1 _x11 h3 h4
theorem c19650 (_x12 : ¬ p false 2 3) (_x4 : ¬ p false 0 4) (_x14 : p false 2 5) (_x32 : p true 1 6) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p false 0 3 := fun t => c19646 h t _x4 _x14 _x2 _x29 h1 _x9
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : ¬ p true 0 1 := fun t => c179 h h4 t _x32 _x36 h7 _x37
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c19647 h t _x12 _x4 _x14 _x32 _x2 _x29 _x34 _x9 _x39)
  have h11 : ¬ p false 1 3 := fun t => c90 h h6 _x2 h1 _x9 t h10
  have h12 : ¬ p false 3 4 := fun t => c64 h _x2 h9 h0 h10 t h1
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c19649 h t h12 h11 h9 _x12 h2 _x14 _x2 h6 h1 _x9)
  have h14 : ¬ p false 0 6 := fun t => c496 h t h6 _x14 h1 _x9 h13
  have h15 : ¬ p false 4 6 := fun t => c422 h h6 h9 h13 t h1 _x14
  have h16 : ¬ p false 5 6 := fun t => c444 h h6 _x2 h1 _x9 h13 t
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c1733 h h2 h11 _x12 h12 h14 t h15 h16)
  have h19 : ¬ p true 4 5 := fun t => c681 h h4 h3 h7 _x36 h17 t
  have h20 : ¬ p false 4 5 := fun t => c458 h h6 _x2 h18 h13 _x9 t
  exact c19 h h20 h19
theorem c19651 (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x22 : p true 0 1) (_x28 : ¬ p true 1 2) (_x25 : p true 0 4) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c10884 h _x34 t _x29)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : ¬ p true 4 5 := fun t => c503 h h1 _x22 _x29 _x37 t _x42
  have h4 : ¬ p true 3 5 := fun t => c547 h _x25 _x22 _x32 _x42 t _x37
  exact c1561 h _x23 _x28 _x33 _x34 h2 h0 h4 h3
theorem c19652 (_x22 : p true 0 1) (_x25 : p true 0 4) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c10884 h _x34 t _x29)
  have h2 : ¬ p true 1 2 := fun t => c259 h h1 _x25 _x37 _x29 t _x36
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : ¬ p true 2 3 := fun t => c179 h _x25 _x22 _x32 _x36 t _x37
  have h5 : ¬ p true 5 6 := fun t => c19651 h t h4 _x22 h2 _x25 _x32 _x23 _x29 _x34 _x37
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c1560 h _x23 h2 h4 _x34 h3 h0 t h5)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c1559 h _x23 h2 h4 _x34 h3 h0 t h5)
  exact c541 h _x25 _x22 _x32 _x39 h6 h7
theorem c19653 (_x4 : ¬ p false 0 4) (_x14 : p false 2 5) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h6 : ¬ p false 0 3 := fun t => c19646 h t _x4 _x14 h1 _x29 h4 _x9
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c19650 h t _x4 _x14 _x32 h1 _x29 _x34 _x36 _x9 _x39 _x37)
  have h8 : ¬ p false 3 4 := fun t => c86 h h3 h1 h7 t _x9 h0
  have h9 : ¬ p true 0 1 := fun t => c19652 h t h5 _x32 _x23 _x29 _x34 _x36 _x39 _x37
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c46 h h3 h10 _x9 h4 h7 t
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h11 t _x29)
  have h14 : ¬ p false 4 6 := fun t => c19097 h h0 _x29 t h11 _x14 h3
  have h15 : ¬ p true 4 5 := fun t => c18179 h _x29 h12 _x32 h5 _x34 t
  have h16 : ¬ p false 2 6 := fun t => c492 h h13 h3 h0 _x9 h4 t
  have h17 : ¬ p false 5 6 := fun t => c442 h h13 h1 h4 _x9 h0 t
  have h18 : ¬ p false 1 6 := fun t => c496 h h13 h3 _x14 h4 _x9 t
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h20 : p false 1 3 := Classical.byContradiction (fun t => c1722 h h6 t h8 h11 h18 h16 h14 h17)
  exact c82 h h3 h1 h7 h20 _x9 h19
theorem c19654 (_x12 : p false 2 3) (_x21 : ¬ p false 5 6) (_x19 : p false 4 5) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h2 : ¬ p false 1 3 := fun t => c36 h _x4 _x1 t _x12 _x14 _x19
  have h3 : ¬ p false 3 4 := fun t => c58 h _x4 _x1 h0 _x14 _x12 t
  have h4 : ¬ p false 3 5 := fun t => c88 h _x4 _x2 _x12 t h0 _x9
  have h5 : ¬ p false 0 6 := fun t => c19055 h h0 _x9 _x12 _x14 t _x4 _x19 _x1
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c19065 h h2 t h5 _x5 h1 h3 _x2 h4 _x21 _x19)
  exact c6607 h h6 h3 h2 _x4 _x9 h0 _x19 _x5 h1 _x2 h4 h5
theorem c19655 (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x21 : ¬ p false 5 6) (_x19 : p false 4 5) (_x3 : ¬ p false 0 3) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x29 : p true 1 3) (_x13 : p false 2 4) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : ¬ p false 4 6 := fun t => c19097 h h0 _x29 t _x17 _x14 h2
  have h5 : ¬ p false 2 6 := fun t => c8388 h t _x17 _x14 _x19 _x4 h0 _x29
  have h6 : ¬ p false 1 6 := fun t => c18950 h h3 _x4 t _x14 _x19
  have h7 : ¬ p false 1 3 := fun t => c14560 h _x13 h5 _x1 h0 h2 _x14 h4 _x4 _x9 t
  exact c1727 h _x3 h7 _x12 _x17 h6 h5 h4 _x21
theorem c19656 (_x21 : ¬ p false 5 6) (_x19 : p false 4 5) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x13 : p false 2 4) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 2 3 := fun t => c19654 h t _x21 _x19 _x1 _x4 _x14 _x2 h3 _x9
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c19655 h t h4 _x21 _x19 h1 _x1 _x4 _x14 _x29 _x13 _x9)
  have h6 : ¬ p false 1 3 := fun t => c18938 h _x13 h3 t _x4 h5
  have h7 : ¬ p false 3 4 := fun t => c64 h _x2 _x1 h0 h5 t _x13
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c19649 h t h7 h6 _x1 h4 h1 _x14 _x2 h3 _x13 _x9)
  have h9 : ¬ p false 0 6 := fun t => c19545 h _x19 t _x21 h5 h6 _x14 _x2 h1 _x1 _x9
  have h10 : ¬ p false 2 6 := fun t => c472 h h3 _x4 _x9 h8 t _x14
  have h11 : ¬ p false 4 6 := fun t => c422 h h3 _x1 h8 t _x13 _x14
  exact c18935 h h0 _x14 h11 _x9 _x13 _x2 _x21 h9 h3 _x4 h10 _x1
theorem c19657 (_x19 : p false 4 5) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x13 : p false 2 4) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c19656 h t _x19 _x1 _x4 _x14 _x2 _x29 _x13 _x9)
  have h4 : ¬ p false 0 6 := fun t => c18949 h t h3 _x1 _x19 _x13
  have h5 : ¬ p false 1 6 := fun t => c18929 h h3 _x13 h2 t _x4
  have h6 : ¬ p false 2 3 := fun t => c18905 h h0 _x9 h5 _x4 _x1 t h2 _x14 h4
  exact c18936 h _x9 _x13 h5 h4 _x2 h2 _x14 _x1 h6 _x4
theorem c19659 (_x21 : p false 5 6) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x13 : p false 2 4) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 6 := fun t => c394 h t _x1 _x9 _x13 _x14 _x21
  have h2 : ¬ p false 1 6 := fun t => c18929 h _x21 _x13 _x5 t _x4
  have h3 : ¬ p false 2 3 := fun t => c18905 h h0 _x9 h2 _x4 _x1 t _x5 _x14 h1
  exact c18936 h _x9 _x13 h2 h1 _x2 _x5 _x14 _x1 h3 _x4
theorem c19660 (_x11 : ¬ p false 1 6) (_x12 : ¬ p false 2 3) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x13 : p false 2 4) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 5 6 := fun t => c19659 h t _x1 _x4 _x14 _x2 _x5 _x13 _x9
  have h2 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c18936 h _x9 _x13 _x11 t _x2 _x5 _x14 _x1 _x12 _x4)
  have h4 : ¬ p false 2 6 := fun t => c492 h h3 _x5 h0 _x9 _x13 t
  have h5 : ¬ p false 4 6 := fun t => c18928 h h0 t h3 _x13 _x5
  have h6 : ¬ p false 1 3 := fun t => c14560 h _x13 h4 _x1 h0 _x5 _x14 h5 _x4 _x9 t
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c19649 h _x11 t h6 _x1 _x12 h2 _x14 _x2 _x5 _x13 _x9)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c1727 h h2 h6 _x12 t _x11 h4 h5 h1)
  exact c18932 h h8 h7 _x9 _x2 _x5
theorem c19661 (_x11 : p false 1 6) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x13 : p false 2 4) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 5 6 := fun t => c19659 h t _x1 _x4 _x14 _x2 _x5 _x13 _x9
  have h2 : ¬ p false 2 6 := fun t => c472 h _x5 _x4 _x9 _x11 t _x14
  have h3 : ¬ p false 0 6 := fun t => c478 h t _x4 _x13 _x14 h0 _x11
  have h4 : ¬ p false 4 6 := fun t => c422 h _x5 _x1 _x11 t _x13 _x14
  exact c18935 h h0 _x14 h4 _x9 _x13 _x2 h1 h3 _x5 _x4 h2 _x1
theorem c19662 (_x1 : p false 0 1) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 4 5 := fun t => c19657 h t _x1 _x4 _x14 _x2 _x29 _x13 _x9
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h5 : ¬ p false 5 6 := fun t => c19659 h t _x1 _x4 _x14 _x2 h2 _x13 _x9
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p false 1 6 := fun t => c19661 h t _x1 _x4 _x14 _x2 h2 _x13 _x9
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c19660 h h7 t _x1 _x4 _x14 _x2 h2 _x13 _x9)
  have h9 : ¬ p false 3 5 := fun t => c88 h _x4 _x2 h8 t h0 _x9
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c18222 h t _x39 h9 _x29 _x14)
  exact c2332 h _x37 h10 h6 h11 h4 _x39
theorem c19663 (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  exact c19652 h h0 h1 _x32 _x23 _x29 _x34 _x36 _x39 _x37
theorem c19665 (_x11 : ¬ p false 1 6) (_x16 : ¬ p false 3 4) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x21 : ¬ p false 5 6) (_x3 : ¬ p false 0 3) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x13 : p false 2 4) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 6 := fun t => c19648 h t _x11 _x16 _x8 _x12 _x3 _x2 _x5 _x13 _x9
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c6756 h _x11 _x12 _x3 _x8 _x13 t _x1 _x2 h0 _x16 h1)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c1734 h _x3 _x8 _x12 _x16 h1 _x11 t _x21)
  exact c462 h _x5 _x2 h2 h3 _x9 h0
theorem c19666 (_x17 : p false 3 5) (_x12 : ¬ p false 2 3) (_x21 : ¬ p false 5 6) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x13 : p false 2 4) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h2 : ¬ p false 1 3 := fun t => c18938 h _x13 _x5 t _x4 _x17
  have h3 : ¬ p false 3 4 := fun t => c64 h _x2 _x1 h0 _x17 t _x13
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c19665 h t h3 h2 _x12 _x21 h1 _x1 _x2 _x5 _x13 _x9)
  have h5 : ¬ p false 2 6 := fun t => c460 h _x4 _x2 t h4 h0 _x19
  have h6 : ¬ p false 0 6 := fun t => c446 h t _x2 _x13 _x19 h0 h4
  exact c19548 h h5 _x12 _x19 h6 _x21 h3 h2 _x2 h1
theorem c19667 (_x12 : ¬ p false 2 3) (_x21 : ¬ p false 5 6) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x13 : p false 2 4) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 3 5 := fun t => c19666 h t _x12 _x21 _x19 _x4 _x1 _x2 h3 _x13 _x9
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h4 t _x29)
  have h6 : ¬ p false 2 6 := fun t => c492 h h5 h3 h0 _x9 _x13 t
  have h7 : ¬ p false 4 6 := fun t => c18928 h h0 t h5 _x13 h3
  have h8 : ¬ p false 1 6 := fun t => c18930 h h5 _x13 t _x19 h3
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c1727 h h1 t _x12 h4 h8 h6 h7 _x21)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c1717 h h1 _x12 t h4 h8 h6 h7 _x21)
  exact c94 h h3 _x2 _x13 h10 h9 h0
theorem c19668 (_x21 : ¬ p false 5 6) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x13 : p false 2 4) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c19667 h t _x21 _x19 _x4 _x1 _x2 _x29 _x13 _x9)
  have h5 : ¬ p false 3 5 := fun t => c88 h _x4 _x2 h4 t h0 _x9
  have h6 : ¬ p false 3 4 := fun t => c18927 h h0 t h4 h3 _x4
  have h7 : ¬ p false 1 3 := fun t => c136 h h3 _x4 _x13 h4 t h0
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h5 t _x29)
  have h9 : ¬ p false 2 6 := fun t => c492 h h8 h3 h0 _x9 _x13 t
  have h10 : ¬ p false 4 6 := fun t => c18928 h h0 t h8 _x13 h3
  have h11 : ¬ p false 1 6 := fun t => c18930 h h8 _x13 t _x19 h3
  exact c1722 h h1 h7 h6 h5 h11 h9 h10 _x21
theorem c19669 (_x4 : p false 0 4) (_x1 : p false 0 1) (_x32 : p true 1 6) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x13 : p false 2 4) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 2 5 := fun t => c19662 h _x1 _x4 t _x2 _x29 _x13 _x9 _x39 _x37
  have h4 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h6 : ¬ p true 4 5 := fun t => c807 h _x32 _x29 _x37 t h5 _x36
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c19668 h t h7 _x4 _x1 _x2 _x29 _x13 _x9)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c13067 h _x4 _x13 t _x2 h8 h0 _x29)
  have h10 : ¬ p false 1 3 := fun t => c18938 h _x13 h2 t _x4 h9
  have h11 : ¬ p false 2 3 := fun t => c18926 h t _x4 _x9 h2 h9
  have h12 : ¬ p false 3 4 := fun t => c64 h _x2 _x1 h0 h9 t _x13
  exact c18701 h h8 h11 _x4 h12 _x1 h10 h4 _x13 _x2 h7
theorem c19670 (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c10884 h _x34 t _x29)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c19663 h t _x32 _x23 _x29 _x34 _x36 _x39 _x37)
  have h8 : ¬ p false 0 4 := fun t => c19669 h t h7 _x32 h2 _x29 h6 _x36 _x9 _x39 _x37
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p false 2 5 := fun t => c19653 h h8 t _x32 _x23 _x29 _x34 _x36 _x9 _x39 _x37
  have h11 : ¬ p true 1 2 := fun t => c259 h h5 h9 _x37 _x29 t _x36
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h13 : ¬ p true 4 5 := fun t => c807 h _x32 _x29 _x37 t h12 _x36
  have h14 : ¬ p true 3 5 := fun t => c719 h h5 h9 _x37 t h12 _x36
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c1561 h _x23 h11 t _x34 h3 h0 h14 h13)
  have h18 : ¬ p false 1 3 := fun t => c90 h h4 h2 h6 _x9 t h16
  have h19 : ¬ p false 0 3 := fun t => c19026 h h7 t h15 h6 h16
  have h20 : ¬ p false 3 4 := fun t => c64 h h2 h7 h1 h16 t h6
  have h21 : ¬ p true 5 6 := fun t => c715 h h5 h9 _x37 h17 h12 t
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h23 : ¬ p false 0 6 := fun t => c18949 h t h22 h7 h15 h6
  have h24 : ¬ p false 4 6 := fun t => c18916 h _x9 h4 t h22 h2
  have h25 : ¬ p false 1 6 := fun t => c444 h h4 h2 h6 _x9 t h22
  have h26 : ¬ p false 2 6 := fun t => c396 h h4 h7 _x9 h6 t h22
  exact c18704 h h26 h13 h23 h25 h24 h14 h21 h9 h20 h7 h5 h18 h16 h19 h2 h15
theorem c19671 (_x17 : p false 3 5) (_x1 : p false 0 1) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x27 : p true 0 6) (_x13 : p false 2 4) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 5 6 := fun t => c444 h _x5 _x2 _x13 _x9 _x11 t
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : ¬ p false 1 3 := fun t => c90 h _x5 _x2 _x13 _x9 t _x17
  have h4 : ¬ p false 0 3 := fun t => c92 h t _x2 _x13 _x9 h0 _x17
  have h5 : ¬ p false 3 4 := fun t => c64 h _x2 _x1 h0 _x17 t _x13
  have h6 : ¬ p false 2 3 := fun t => c46 h _x5 _x1 _x9 _x13 t _x17
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h9 : ¬ p true 2 5 := fun t => c715 h _x27 _x25 _x37 h8 t h2
  have h10 : ¬ p true 4 5 := fun t => c681 h _x25 h7 h8 _x36 h2 t
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h13 : ¬ p false 0 6 := fun t => c496 h t _x5 h11 _x13 _x9 _x11
  have h14 : ¬ p false 2 6 := fun t => c458 h _x5 _x2 t _x11 _x9 h12
  exact c19548 h h14 h6 h12 h13 h1 h5 h3 _x2 h4
theorem c19672 (_x17 : ¬ p false 3 5) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x13 : p false 2 4) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : ¬ p true 2 5 := fun t => c719 h _x27 _x25 _x37 h2 t _x36
  have h5 : ¬ p false 2 5 := fun t => c496 h h3 h1 t _x13 _x9 _x11
  exact c14 h h5 h4
theorem c19673 (_x25 : p true 0 4) (_x11 : p false 1 6) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h6 : ¬ p false 5 6 := fun t => c444 h h4 h5 h2 _x9 _x11 t
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : ¬ p false 4 6 := fun t => c448 h h4 h5 h2 t _x11 h0
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c10884 h _x34 t _x29)
  have h11 : ¬ p true 1 2 := fun t => c259 h h10 _x25 _x37 _x29 t _x36
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c19672 h t _x25 _x11 h10 _x29 h2 _x36 _x9 _x37)
  have h13 : ¬ p false 0 1 := fun t => c19671 h h12 t _x25 _x11 h5 h4 h10 h2 _x36 _x9 _x37
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h15 : ¬ p true 3 5 := fun t => c509 h _x25 h14 _x29 t h7 h9
  have h16 : ¬ p true 2 3 := fun t => c157 h _x25 h14 _x29 t _x36 h9
  have h17 : ¬ p true 4 5 := fun t => c503 h h10 h14 _x29 _x37 t h7
  exact c1561 h _x23 h11 h16 _x34 h3 h1 h15 h17
theorem c19674 (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c10884 h _x34 t _x29)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : ¬ p true 1 6 := fun t => c19670 h t _x23 _x29 _x34 _x36 _x9 _x39 _x37
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : ¬ p false 5 6 := fun t => c444 h h1 h4 h3 _x9 h6 t
  have h8 : ¬ p true 0 4 := fun t => c19673 h t h6 _x23 _x29 _x34 _x36 _x9 _x37
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h8 t)
  have h11 : ¬ p false 0 3 := fun t => c17407 h h8 t h4
  have h12 : ¬ p false 2 5 := fun t => c19662 h h10 h9 t h4 _x29 h3 _x9 _x39 _x37
  have h13 : ¬ p false 4 5 := fun t => c19668 h h7 t h9 h10 h4 _x29 h3 _x9
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  exact c687 h h2 h14 _x37 h16 h15 _x36
theorem c19676 (_x40 : p true 4 5) (_x42 : p true 5 6) (_x4 : p false 0 4) (_x23 : p true 0 2) (_x27 : p true 0 6) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 2 5 := fun t => c651 h _x27 _x23 t _x40 _x37 _x39
  have h2 : ¬ p true 2 3 := fun t => c623 h _x27 _x23 t _x37 _x40 _x42
  have h3 : ¬ p true 0 3 := fun t => c669 h t _x23 _x36 _x42 _x40 _x37
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  exact c120 h _x4 h6 h5 h4 h0 _x9
theorem c19677 (_x32 : ¬ p true 1 6) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c19674 h t _x29 _x34 _x36 _x9 _x39 _x37)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c10884 h _x34 t _x29)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h8 : ¬ p false 5 6 := fun t => c18929 h t h6 h4 h7 _x4
  have h9 : ¬ p false 2 6 := fun t => c480 h h4 _x4 h6 t h7 h0
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h11 : ¬ p true 4 5 := fun t => c19676 h t h10 _x4 h2 h5 _x36 _x9 _x39 _x37
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : ¬ p false 2 3 := fun t => c19075 h _x29 _x39 h2 _x1 h12 _x4 t
  have h14 : ¬ p false 0 6 := fun t => c18930 h t h6 h7 h12 h4
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h14 _x29)
  have h17 : ¬ p false 0 3 := fun t => c19003 h h0 t _x4 h16 h6
  have h18 : ¬ p false 1 3 := fun t => c18938 h h6 h4 t _x4 h16
  have h19 : ¬ p false 3 4 := fun t => c18931 h t _x1 h16 h6 h4
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c1733 h h17 h18 h13 h19 h14 h9 t h8)
  have h22 : ¬ p false 2 5 := fun t => c18941 h h21 h4 t h7 _x4
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c14 h h22 t)
  have h24 : ¬ p true 1 2 := fun t => c347 h h5 h20 _x29 t h23 h10
  have h25 : ¬ p true 0 1 := fun t => c275 h h5 t _x29 h15 h23 h10
  have h26 : ¬ p true 0 4 := fun t => c655 h t h2 h23 h10 _x39 _x37
  have h27 : ¬ p true 4 6 := fun t => c657 h h20 h2 h23 h10 t _x37
  exact c1299 h h25 h24 h1 _x32 h26 _x34 h11 h27
theorem c19678 (_x35 : p true 2 5) (_x19 : p false 4 5) (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x23 : p true 0 2) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c10884 h _x34 t _x29)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : ¬ p true 3 5 := fun t => c335 h h4 _x23 _x35 t _x29 _x32
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : ¬ p false 0 3 := fun t => c19003 h h0 t _x4 h8 h5
  have h10 : ¬ p false 1 3 := fun t => c18938 h h5 h3 t _x4 h8
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h12 : ¬ p true 5 6 := fun t => c337 h h11 _x23 _x35 t _x32 _x29
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c1804 h _x25 _x30 _x34 t h2 h1 h7 h12)
  have h15 : ¬ p false 0 6 := fun t => c18949 h t h13 _x1 _x19 h5
  have h16 : ¬ p false 2 6 := fun t => c18913 h h13 t h3 _x4 h6
  have h17 : ¬ p false 1 6 := fun t => c18929 h h13 h5 h3 t _x4
  have h18 : ¬ p false 4 6 := fun t => c18906 h t h13 h3 h5 _x1
  exact c19300 h h16 h18 h17 h9 _x1 h15 h10 h14 _x23
theorem c19679 (_x21 : p false 5 6) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x19 : p false 4 5) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x29 : p true 1 3) (_x13 : p false 2 4) (_x9 : p false 1 4) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 0 6 := fun t => c18949 h t _x21 _x1 _x19 _x13
  have h3 : ¬ p false 2 6 := fun t => c18913 h _x21 t h1 _x4 _x9
  have h4 : ¬ p false 1 6 := fun t => c18929 h _x21 _x13 h1 t _x4
  have h5 : ¬ p false 4 6 := fun t => c18906 h t _x21 h1 _x13 _x1
  have h6 : ¬ p false 1 3 := fun t => c14570 h _x13 h3 _x1 h1 _x21 _x14 h5 _x4 _x9 t
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h2 _x29)
  have h8 : ¬ p false 0 3 := fun t => c19041 h h2 _x9 _x4 _x19 t _x1 _x14 h5 h4 h1
  have h9 : ¬ p false 3 4 := fun t => c18931 h t _x1 h7 _x13 h1
  exact c1736 h h8 h6 _x12 h9 h2 h4 h3 h5
theorem c19680 (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x16 : ¬ p false 3 4) (_x8 : ¬ p false 1 3) (_x3 : ¬ p false 0 3) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x9 : p false 1 4) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c1735 h _x3 _x8 _x12 _x16 _x6 _x11 t _x21)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c1734 h _x3 _x8 _x12 _x16 _x6 _x11 t _x21)
  exact c402 h _x5 _x1 _x9 h1 h0 _x14
theorem c19681 (_x11 : ¬ p false 1 6) (_x16 : ¬ p false 3 4) (_x8 : ¬ p false 1 3) (_x3 : ¬ p false 0 3) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x13 : p false 2 4) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c19680 h t _x11 _x16 _x8 _x3 _x21 _x14 _x12 _x1 _x5 _x9)
  have h2 : ¬ p false 2 6 := fun t => c492 h h1 _x5 h0 _x9 _x13 t
  have h3 : ¬ p false 4 6 := fun t => c18928 h h0 t h1 _x13 _x5
  exact c1732 h _x3 _x8 _x12 _x16 _x11 h2 h3 _x21
theorem c19682 (_x3 : ¬ p false 0 3) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x19 : p false 4 5) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x29 : p true 1 3) (_x13 : p false 2 4) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 5 6 := fun t => c19679 h t _x14 _x12 _x19 _x1 _x4 _x29 _x13 _x9
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c19655 h t _x12 h1 _x19 _x3 _x1 _x4 _x14 _x29 _x13 _x9)
  have h5 : ¬ p false 1 3 := fun t => c18938 h _x13 h3 t _x4 h4
  have h6 : ¬ p false 3 4 := fun t => c18931 h t _x1 h4 _x13 h3
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c19681 h t h6 h5 _x3 h1 _x14 _x12 _x1 h3 _x13 _x9)
  have h8 : ¬ p false 2 6 := fun t => c480 h h3 _x4 _x13 t h7 h0
  have h9 : ¬ p false 0 6 := fun t => c18930 h t _x13 h7 _x19 h3
  have h10 : ¬ p false 4 6 := fun t => c422 h h3 _x1 h7 t _x13 _x14
  exact c1733 h _x3 h5 _x12 h6 h9 h8 h10 h1
theorem c19683 (_x19 : p false 4 5) (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x23 : p true 0 2) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p false 2 3 := fun t => c19075 h _x29 _x39 _x23 _x1 _x19 _x4 t
  have h6 : ¬ p true 2 5 := fun t => c19678 h t _x19 _x25 _x32 _x1 _x4 _x23 _x29 _x34 _x30
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c19679 h t h7 h5 _x19 _x1 _x4 _x29 h3 h4
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c19682 h t h7 h5 _x19 _x1 _x4 _x29 h3 h4)
  have h10 : ¬ p false 3 4 := fun t => c18922 h h0 t h3 h9 h2
  have h11 : ¬ p false 1 3 := fun t => c112 h _x4 h9 t h0 h7 h3
  have h12 : ¬ p false 3 5 := fun t => c48 h h9 _x1 h4 h3 h7 t
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h12 t _x29)
  have h14 : ¬ p false 4 6 := fun t => c19097 h h0 _x29 t h12 h7 h2
  have h15 : ¬ p false 2 6 := fun t => c8388 h t h12 h7 _x19 _x4 h0 _x29
  have h16 : ¬ p false 1 6 := fun t => c18950 h h13 _x4 t h7 _x19
  exact c1712 h h11 h5 h10 h12 h16 h15 h14 h8
theorem c19684 (_x1 : p false 0 1) (_x4 : p false 0 4) (_x29 : p true 1 3) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c19674 h t _x29 h3 _x36 h2 _x39 _x37)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c10884 h h3 t _x29)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c19677 h t _x1 _x4 _x29 h3 _x36 h2 _x39 _x37)
  have h10 : ¬ p true 0 4 := fun t => c219 h t h4 _x36 h9 _x29 _x37
  have h11 : ¬ p false 4 5 := fun t => c19683 h t h10 h9 _x1 _x4 h4 _x29 h3 _x30 _x39
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : ¬ p true 2 5 := fun t => c651 h h7 h4 t h12 _x37 _x39
  have h14 : ¬ p true 5 6 := fun t => c19676 h h12 t _x4 h4 h7 _x36 h2 _x39 _x37
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c1805 h h10 _x30 h3 t h5 h0 h13 h14)
  have h18 : ¬ p false 0 6 := fun t => c394 h t _x1 h2 h8 h15 h16
  have h19 : ¬ p false 2 6 := fun t => c18913 h h16 t h6 _x4 h2
  have h20 : ¬ p false 1 6 := fun t => c18929 h h16 h8 h6 t _x4
  have h21 : ¬ p false 4 6 := fun t => c18906 h t h16 h6 h8 _x1
  have h22 : ¬ p false 1 3 := fun t => c14570 h h8 h19 _x1 h6 h16 h15 h21 _x4 h2 t
  have h23 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h18 _x29)
  have h24 : p false 0 3 := Classical.byContradiction (fun t => c19300 h h19 h21 h20 t _x1 h18 h22 h17 h4)
  exact c19003 h h1 h24 _x4 h23 h8
theorem c19685 (_x4 : p false 0 4) (_x29 : p true 1 3) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c19674 h t _x29 h1 _x36 h0 _x39 _x37)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h6 : ¬ p false 0 1 := fun t => c19684 h t _x4 _x29 _x36 _x30 _x39 _x37
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h6)
  have h9 : ¬ p true 4 6 := fun t => c161 h h2 h7 _x29 _x37 t _x36
  have h10 : ¬ p true 1 6 := fun t => c219 h h8 h2 _x36 t _x29 _x37
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h13 : ¬ p false 5 6 := fun t => c18929 h t h5 h4 h12 _x4
  have h14 : ¬ p false 2 5 := fun t => c18941 h h11 h4 t h12 _x4
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  exact c285 h h2 h7 _x29 _x39 h15 h16
theorem c19686 (_x35 : p true 2 5) (_x29 : p true 1 3) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c10884 h h1 t _x29)
  have h4 : ¬ p false 0 4 := fun t => c19685 h t _x29 _x36 _x30 _x39 _x37
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c19674 h t _x29 h1 _x36 h0 _x39 _x37)
  have h7 : ¬ p true 1 6 := fun t => c219 h h5 h6 _x36 t _x29 _x37
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c19672 h t h5 h8 h3 _x29 h2 _x36 h0 _x37)
  have h10 : ¬ p true 1 2 := fun t => c259 h h3 h5 _x37 _x29 t _x36
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p true 4 5 := fun t => c651 h h3 h6 _x35 t _x37 _x39
  have h14 : ¬ p true 5 6 := fun t => c655 h h5 h6 _x35 t _x39 _x37
  have h15 : ¬ p true 3 5 := fun t => c719 h h3 h5 _x37 t _x35 _x36
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1348 h t h10 _x30 h7 h11 h15 h13 h14)
  have h19 : ¬ p false 0 6 := fun t => c18930 h t h2 h8 h16 h12
  have h20 : ¬ p false 3 6 := fun t => c18955 h t h2 h16 h8 h9
  have h21 : ¬ p false 0 2 := fun t => c444 h h12 t h2 h0 h8 h17
  have h22 : ¬ p false 3 4 := fun t => c18979 h h17 t h8 h2 h9
  have h23 : ¬ p false 2 3 := fun t => c826 h h8 h0 h2 t h9 h17
  have h24 : ¬ p true 4 6 := fun t => c161 h h6 h18 _x29 _x37 t _x36
  have h25 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h24)
  have h26 : ¬ p false 1 3 := fun t => c18980 h h25 h17 t h2 h9
  have h27 : ¬ p false 0 1 := fun t => c18906 h h25 h17 h12 h2 t
  exact c980 h h27 h21 h4 h19 h26 h23 h22 h20
theorem c19687 (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x2 : ¬ p false 0 2) (_x18 : ¬ p false 3 6) (_x6 : ¬ p false 0 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x4 : ¬ p false 0 4) (_x23 : p true 0 2) (_x29 : p true 1 3) (_x13 : p false 2 4) (_x36 : p true 2 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : ¬ p true 1 6 := fun t => c219 h h0 _x23 _x36 t _x29 _x37
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c980 h _x1 _x2 _x4 _x6 t _x12 _x16 _x18)
  have h5 : ¬ p true 4 6 := fun t => c161 h _x23 h3 _x29 _x37 t _x36
  have h6 : ¬ p false 4 6 := fun t => c810 h h2 h4 _x17 _x14 _x13 t
  exact c20 h h6 h5
theorem c19688 (_x21 : p false 5 6) (_x29 : p true 1 3) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c19674 h t _x29 h1 _x36 h0 _x39 _x37)
  have h3 : ¬ p false 0 4 := fun t => c19685 h t _x29 _x36 _x30 _x39 _x37
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : ¬ p true 1 6 := fun t => c219 h h4 h2 _x36 t _x29 _x37
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c10884 h h1 t _x29)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c19672 h t h4 h6 h8 _x29 h7 _x36 h0 _x37)
  have h10 : ¬ p true 2 5 := fun t => c19686 h t _x29 _x36 _x30 _x39 _x37
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c830 h h6 h0 h7 h11 h9 t
  have h13 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 0 6 := fun t => c496 h t h14 h11 h7 h0 h6
  have h16 : ¬ p true 1 2 := fun t => c259 h h8 h4 _x37 _x29 t _x36
  have h17 : ¬ p false 0 2 := fun t => c444 h h14 t h7 h0 h6 _x21
  have h18 : ¬ p false 3 4 := fun t => c18979 h _x21 t h6 h7 h9
  have h19 : ¬ p false 2 3 := fun t => c826 h h6 h0 h7 t h9 _x21
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c19687 h t h19 h18 h17 h12 h15 h11 h9 h3 h2 _x29 h7 _x36 _x37)
  have h22 : ¬ p false 4 6 := fun t => c422 h h14 h21 h6 t h7 h11
  have h23 : ¬ p false 0 3 := fun t => c48 h t h21 h0 h7 h11 h9
  have h24 : p true 4 6 := Classical.byContradiction (fun t => c20 h h22 t)
  have h25 : p true 0 3 := Classical.byContradiction (fun t => c3 h h23 t)
  have h26 : ¬ p true 0 1 := fun t => c161 h h2 t _x29 _x37 h24 _x36
  have h27 : p true 3 5 := Classical.byContradiction (fun t => c19640 h t h2 _x37 h5 h20 h16 h8 h4 h13 h26 _x30 _x39)
  have h28 : ¬ p true 5 6 := fun t => c667 h h4 h2 _x36 t h27 _x37
  exact c18795 h h25 h26 h16 h28 _x30 _x36 h13 h4 h5 h27 h24 h2
theorem c19689 (_x1 : p false 0 1) (_x29 : p true 1 3) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 0 4 := fun t => c19685 h t _x29 _x36 _x30 _x39 _x37
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c19674 h t _x29 h3 _x36 h2 _x39 _x37)
  have h5 : ¬ p false 5 6 := fun t => c19688 h t _x29 _x36 _x30 _x39 _x37
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p true 3 5 := fun t => c667 h h1 h4 _x36 h6 t _x37
  have h8 : ¬ p true 2 5 := fun t => c19686 h t _x29 _x36 _x30 _x39 _x37
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c10884 h h3 t _x29)
  have h12 : ¬ p true 1 6 := fun t => c219 h h1 h4 _x36 t _x29 _x37
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c19672 h t h1 h13 h11 _x29 h10 _x36 h2 _x37)
  have h15 : ¬ p true 1 2 := fun t => c259 h h11 h1 _x37 _x29 t _x36
  have h16 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : ¬ p false 4 6 := fun t => c422 h h17 _x1 h13 t h10 h9
  have h19 : ¬ p false 2 3 := fun t => c46 h h17 _x1 h2 h10 t h14
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h22 : ¬ p true 0 1 := fun t => c161 h h4 t _x29 _x37 h20 _x36
  exact c19640 h h7 h4 _x37 h12 h21 h15 h11 h1 h16 h22 _x30 _x39
theorem c19690 (_x29 : p true 1 3) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c10884 h h0 t _x29)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c19674 h t _x29 h0 _x36 h2 _x39 _x37)
  have h7 : ¬ p false 0 4 := fun t => c19685 h t _x29 _x36 _x30 _x39 _x37
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p true 1 6 := fun t => c219 h h8 h6 _x36 t _x29 _x37
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c19672 h t h8 h10 h4 _x29 h1 _x36 h2 _x37)
  have h12 : ¬ p true 2 5 := fun t => c19686 h t _x29 _x36 _x30 _x39 _x37
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : ¬ p false 0 6 := fun t => c496 h t h5 h13 h1 h2 h10
  have h15 : ¬ p false 3 6 := fun t => c830 h h10 h2 h1 h13 h11 t
  have h16 : ¬ p false 5 6 := fun t => c19688 h t _x29 _x36 _x30 _x39 _x37
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : ¬ p false 0 1 := fun t => c19689 h t _x29 _x36 _x30 _x39 _x37
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h h18 t)
  have h20 : ¬ p true 4 6 := fun t => c161 h h6 h19 _x29 _x37 t _x36
  have h21 : ¬ p true 4 5 := fun t => c503 h h4 h19 _x29 _x37 t h17
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h20)
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h21)
  have h24 : ¬ p false 0 2 := fun t => c13089 h h10 h8 h5 h1 t _x37 h22 h2 _x29
  have h25 : ¬ p false 1 3 := fun t => c810 h h10 t h11 h13 h1 h22
  have h26 : ¬ p false 2 3 := fun t => c19023 h h22 t h23 h11 h10
  have h27 : ¬ p false 3 4 := fun t => c19019 h h22 t h10 h11 h13
  exact c980 h h18 h24 h7 h14 h25 h26 h27 h15
theorem c19691 (_x20 : p false 4 6) (_x6 : ¬ p false 0 6) (_x11 : p false 1 6) (_x5 : p false 0 5) (_x1 : ¬ p false 0 1) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h3 : ¬ p false 0 2 := fun t => c448 h _x5 t _x13 _x20 _x11 h0
  have h4 : ¬ p false 3 5 := fun t => c810 h _x11 _x8 t _x14 _x13 _x20
  have h5 : ¬ p false 3 6 := fun t => c822 h h0 _x8 t _x20 _x13 _x14
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c17241 h _x20 t _x6 _x8 _x1)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h8 : ¬ p false 3 4 := fun t => c808 h h0 _x8 t _x20 h6 _x14
  have h9 : ¬ p true 4 5 := fun t => c661 h h2 _x23 _x36 _x39 h7 t
  have h10 : ¬ p true 5 6 := fun t => c667 h h2 _x23 _x36 t h7 _x37
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c977 h _x1 h3 h1 _x6 t h8 h4 h5)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  exact c790 h _x11 _x8 h11 _x13 h12 h13
theorem c19692 (_x38 : p true 3 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x1 : ¬ p false 0 1) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p true 2 5 := fun t => c719 h _x27 h0 _x37 _x38 t _x36
  have h7 : ¬ p true 4 5 := fun t => c661 h h0 _x23 _x36 _x39 _x38 t
  have h8 : ¬ p true 5 6 := fun t => c667 h h0 _x23 _x36 t _x38 _x37
  have h9 : ¬ p true 0 5 := fun t => c663 h t _x23 _x36 _x41 _x37 _x38
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c19496 h h0 h9 h7 h6 h2 _x38 t _x23 h1 _x36 _x30 _x39 _x37)
  have h13 : ¬ p false 2 3 := fun t => c790 h _x11 h3 t h5 h10 h11
  have h14 : ¬ p true 2 3 := fun t => c179 h h0 h1 h12 _x36 t _x37
  exact c12 h h13 h14
theorem c19693 (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x32 : ¬ p true 1 6) (_x38 : ¬ p true 3 5) (_x28 : ¬ p true 1 2) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c1340 h _x28 h0 _x30 _x32 t _x35 _x38 _x42)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c1337 h _x28 h0 _x30 _x32 _x35 _x38 t _x42)
  exact c659 h h1 _x23 _x36 _x39 _x37 h2
theorem c19694 (_x35 : ¬ p true 2 5) (_x33 : p true 2 3) (_x38 : ¬ p true 3 5) (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 1 6 := fun t => c179 h h0 h1 t _x36 _x33 _x37
  have h3 : ¬ p true 1 2 := fun t => c151 h h0 h1 t _x36 _x39 _x37
  have h4 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c19693 h t _x35 h2 _x38 h3 _x23 _x36 _x30 _x39 _x37)
  have h6 : ¬ p true 0 5 := fun t => c717 h t h0 _x37 _x33 _x36 h5
  have h7 : ¬ p true 4 5 := fun t => c669 h _x24 _x23 _x36 h5 t _x37
  exact c1341 h h3 h4 _x30 h2 h6 _x35 _x38 h7
theorem c19695 (_x33 : p true 2 3) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 1 2 := fun t => c151 h h0 h1 t _x36 _x39 _x37
  have h3 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h4 : ¬ p true 1 6 := fun t => c179 h h0 h1 t _x36 _x33 _x37
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c19694 h t _x33 _x38 _x24 _x1 _x23 _x36 _x30 _x39 _x37)
  have h6 : ¬ p true 0 5 := fun t => c731 h _x27 t h5 _x33 _x37 _x41
  have h7 : ¬ p true 4 5 := fun t => c651 h _x27 _x23 h5 t _x37 _x39
  have h8 : ¬ p true 5 6 := fun t => c655 h h0 _x23 h5 t _x39 _x37
  exact c1338 h h2 h3 _x30 h4 h6 _x38 h7 h8
theorem c19696 (_x11 : p false 1 6) (_x5 : p false 0 5) (_x1 : ¬ p false 0 1) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p false 0 3 := fun t => c110 h _x5 t h1 h2 h4 _x14
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p false 0 4 := fun t => c17144 h t h1 _x1
  have h8 : ¬ p false 0 6 := fun t => c496 h t _x5 _x14 h4 h2 _x11
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h10 : ¬ p false 4 6 := fun t => c19691 h t h8 _x11 _x5 _x1 _x23 _x14 h1 h4 _x36 _x39 _x37
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : ¬ p true 3 5 := fun t => c19692 h t h11 h9 _x11 _x1 _x23 _x36 _x30 _x39 _x37
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h14 : ¬ p false 0 2 := fun t => c90 h _x5 t h4 h2 h1 h13
  have h15 : ¬ p false 3 6 := fun t => c830 h _x11 h2 h4 _x14 h13 t
  have h16 : ¬ p true 2 3 := fun t => c19695 h t h12 h11 h9 h6 _x1 _x23 _x36 _x30 _x39 _x37
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h18 : ¬ p false 5 6 := fun t => c826 h _x11 h2 h4 h17 h13 t
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c1132 h _x1 h14 h5 h7 t h15 h10 h18)
  have h21 : ¬ p true 4 5 := fun t => c669 h h6 _x23 _x36 h19 t _x37
  have h22 : ¬ p false 4 5 := fun t => c844 h _x11 h2 t h13 h17 h20
  exact c19 h h22 h21
theorem c19697 (_x21 : ¬ p false 5 6) (_x20 : ¬ p false 4 6) (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c1134 h _x1 _x2 _x3 _x4 _x11 t _x20 _x21)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c1133 h _x1 _x2 _x3 _x4 _x11 t _x20 _x21)
  exact c832 h h0 _x9 _x13 h1 h2 _x17
theorem c19698 (_x20 : ¬ p false 4 6) (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x9 : p false 1 4) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c19697 h t _x20 _x2 _x17 _x11 _x3 h1 _x1 _x13 _x9)
  have h3 : ¬ p false 2 6 := fun t => c816 h _x9 _x8 _x17 h2 t _x13
  exact c17355 h _x9 h0 _x17 _x3 _x13 h2 _x2 _x14 _x20 h3 _x8 _x1
theorem c19699 (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x5 : p false 0 5) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x9 : p false 1 4) : False := by
  have h0 : ¬ p false 0 3 := fun t => c110 h _x5 t _x8 _x9 _x13 _x14
  have h1 : ¬ p false 0 2 := fun t => c90 h _x5 t _x13 _x9 _x8 _x17
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c19698 h t h1 _x17 _x11 h0 _x1 _x14 _x8 _x13 _x9)
  have h3 : ¬ p false 0 6 := fun t => c614 h t _x5 _x17 _x8 _x9 h2
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c17241 h h2 t h3 _x8 _x1)
  exact c812 h _x9 _x8 _x17 _x14 h4 h2
theorem c19700 (_x5 : p false 0 5) (_x1 : ¬ p false 0 1) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : ¬ p false 1 6 := fun t => c19696 h t _x5 _x1 _x23 _x14 _x36 _x30 _x39 _x37
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p true 2 3 := fun t => c179 h h1 h2 h9 _x36 t _x37
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : ¬ p false 3 5 := fun t => c19699 h t h8 _x5 _x1 _x14 h4 h6 h7
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c661 h h1 _x23 _x36 _x39 h13 t
  have h15 : ¬ p true 5 6 := fun t => c667 h h1 _x23 _x36 t h13 _x37
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h18 : ¬ p false 0 2 := fun t => c82 h _x5 t h11 h4 h7 h16
  have h19 : ¬ p false 4 6 := fun t => c796 h h7 h4 h11 _x14 h17 t
  have h20 : ¬ p false 2 6 := fun t => c800 h h7 h4 h11 t h17 h16
  exact c14405 h h11 h16 _x1 h7 h18 h6 h19 _x5 h17 h0 h20 h4
theorem c19701 (_x38 : p true 3 5) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x8 : p false 1 3) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 2 3 := fun t => c179 h _x25 _x22 _x32 _x36 t _x37
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p true 5 6 := fun t => c667 h _x25 _x23 _x36 t _x38 _x37
  have h3 : ¬ p true 4 6 := fun t => c543 h _x26 _x22 _x32 t _x37 _x38
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  exact c796 h _x9 _x8 h1 _x14 h4 h5
theorem c19702 (_x20 : p false 4 6) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h2 : ¬ p false 3 6 := fun t => c19014 h h0 _x20 t _x13 _x17
  have h3 : ¬ p false 2 6 := fun t => c812 h _x9 _x8 _x17 _x14 t _x20
  have h4 : ¬ p false 5 6 := fun t => c19021 h _x20 t _x12 _x17 _x9
  exact c14232 h _x1 _x12 _x11 h2 _x14 _x17 _x13 h1 _x9 _x5 h4 h0 h3
theorem c19703 (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x19 : p false 4 5) (_x5 : ¬ p false 0 5) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 4 6 := fun t => c19702 h t _x17 _x12 _x11 _x5 _x1 _x14 _x8 _x13 _x9
  have h2 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c17266 h _x13 _x21 t _x17 _x19 h1 _x15 _x8 _x1)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c8639 h _x21 _x11 _x14 _x15 t h2 _x1 _x5 _x9 _x12 h0)
  exact c92 h h4 h3 _x13 _x9 h0 _x17
end A5.SevenCert
