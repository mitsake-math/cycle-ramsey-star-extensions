import A5Seven052
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c11552 (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c3815 h _x31 _x39 _x34 _x33 _x30 _x29 _x32 _x41 t _x35 _x28)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c3206 h _x22 _x25 _x24 t _x31 _x30 _x33 _x40 _x41 _x35 _x29)
  exact c765 h _x29 _x28 _x34 _x41 h0 h1
theorem c11553 (_x15 : p false 2 6) (_x32 : p true 1 6) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x3 : p false 0 3) (_x14 : p false 2 5) (_x30 : p true 1 4) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p false 3 6 := fun t => c700 h h0 _x3 t _x15 _x14 h1
  have h6 : ¬ p false 2 3 := fun t => c724 h h4 h0 h1 h2 t _x15
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h9 : ¬ p true 0 1 := fun t => c165 h _x23 t _x29 h7 _x41 h3
  have h10 : ¬ p true 2 5 := fun t => c7060 h _x29 _x23 h3 t _x32 _x30 _x28 h7 _x41
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c11552 h t h10 h9 h8 h7 _x32 _x24 _x25 _x41 _x30 _x28 _x40 h3 _x29)
  have h12 : ¬ p true 3 5 := fun t => c763 h h11 _x28 h3 _x41 h7 t
  have h13 : ¬ p true 5 6 := fun t => c757 h h11 _x28 h3 _x37 h7 t
  exact c1092 h h9 _x24 _x25 _x27 h10 h12 _x40 h13
theorem c11554 (_x33 : p true 2 3) (_x22 : ¬ p true 0 1) (_x36 : p true 2 6) (_x32 : p true 1 6) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c11463 h t _x37 _x33 _x25 _x22 _x24 _x41 _x36 _x32 _x28 _x40 _x27 _x29)
  have h2 : ¬ p true 5 6 := fun t => c793 h h1 _x29 _x33 h0 _x41 t
  have h3 : ¬ p true 3 5 := fun t => c855 h _x32 h1 t _x33 h0 _x41
  have h4 : ¬ p true 2 5 := fun t => c851 h _x32 h1 t _x33 _x37 _x41
  exact c3210 h _x22 _x25 _x24 h2 h3 h0 _x37 _x32 _x40 h4 _x29
theorem c11555 (_x32 : p true 1 6) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x3 : p false 0 3) (_x14 : p false 2 5) (_x30 : p true 1 4) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 2 6 := fun t => c11553 h t _x32 _x24 _x25 _x37 _x41 _x3 _x14 _x30 _x23 _x28 _x40 _x27 _x29
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : ¬ p true 0 1 := fun t => c161 h _x23 t _x29 _x37 _x41 h5
  have h7 : ¬ p true 2 3 := fun t => c11554 h t h6 h5 _x32 _x24 _x25 _x37 _x41 _x28 _x40 _x27 _x29
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p true 3 5 := fun t => c5792 h h8 _x29 t _x23
  have h10 : ¬ p false 3 6 := fun t => c722 h h3 h0 h1 _x14 h8 t
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p true 2 5 := fun t => c11541 h t h11 h5 _x25 _x37 _x32 _x30 _x23 _x40 _x27 _x29
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c3845 h h5 h2 _x28 h12 h9 h11 _x37 _x30 _x29 _x32 _x41 t)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c1096 h h6 _x24 _x25 _x27 t h12 h9 _x40)
  exact c757 h h14 _x28 h2 _x37 h11 h13
theorem c11556 (_x35 : p true 2 5) (_x33 : p true 2 3) (_x22 : ¬ p true 0 1) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c797 h _x30 _x29 _x33 _x35 t _x41
  have h1 : ¬ p true 1 5 := fun t => c849 h t _x30 _x41 _x39 _x33 _x35
  have h2 : ¬ p true 3 5 := fun t => c813 h _x30 _x29 t _x35 _x36 _x41
  exact c1093 h _x22 _x24 _x25 _x27 h1 h2 _x40 h0
theorem c11557 (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x33 : p true 2 3) (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c3206 h _x22 _x25 _x24 t _x31 _x30 _x33 _x40 _x41 _x35 _x29)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c1094 h _x22 _x24 _x25 _x27 _x31 _x35 _x40 t)
  exact c765 h _x29 _x28 h0 _x41 h2 h1
theorem c11558 (_x33 : p true 2 3) (_x22 : ¬ p true 0 1) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 2 5 := fun t => c11556 h t _x33 _x22 _x39 _x36 _x24 _x25 _x41 _x30 _x40 _x27 _x29
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c11557 h t h1 _x33 _x22 _x24 _x25 _x41 _x30 _x28 _x40 _x27 _x29)
  have h3 : ¬ p true 3 5 := fun t => c763 h h2 _x28 h0 _x41 _x39 t
  have h4 : ¬ p true 5 6 := fun t => c757 h h2 _x28 h0 _x37 _x39 t
  exact c1092 h _x22 _x24 _x25 _x27 h1 h3 _x40 h4
theorem c11559 (_x25 : ¬ p true 0 4) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 4 := fun t => c11550 h t _x2 _x7 _x40 _x27 _x29
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 1 4 := fun t => c11464 h t _x2 _x7 _x40 _x27 _x29
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c11503 h t _x2 _x7 _x40 _x27 _x29)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c11530 h t _x2 _x7 _x40 _x27 _x29)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c11538 h t _x2 _x7 _x40 _x27 _x29)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c11545 h t h6 h5 h4 h3 _x2 h2 _x40 _x27 _x29)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h14 : ¬ p true 0 3 := fun t => c11551 h t h13 h7 h5 h8 h9 h2 h10 _x27 _x29
  have h15 : ¬ p true 1 6 := fun t => c11555 h t h14 _x25 h1 h7 h6 h4 h8 h9 h2 _x40 _x27 _x29
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : ¬ p false 4 6 := fun t => c544 h h6 h5 h16 t h10 h11
  have h18 : ¬ p false 2 6 := fun t => c300 h h6 h5 h16 t h4 h11
  have h19 : ¬ p false 3 6 := fun t => c540 h h13 h5 h16 t h11 h10
  have h20 : ¬ p false 1 3 := fun t => c604 h h12 h13 h10 h11 t h16
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h23 : ¬ p true 0 1 := fun t => c161 h h9 t _x29 h1 h7 h21
  have h24 : ¬ p true 2 3 := fun t => c11558 h t h23 h22 h21 h14 _x25 h1 h7 h8 h2 _x40 _x27 _x29
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h24)
  have h26 : ¬ p false 5 6 := fun t => c306 h h6 h5 h16 t h4 h25
  have h27 : ¬ p false 1 5 := fun t => c358 h h12 h6 h25 h4 t h16
  exact c1362 h _x7 h20 h3 h27 h18 h19 h17 h26
theorem c11560 (_x4 : p false 0 4) (_x18 : p false 3 6) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x23 : p true 0 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 2 3 := fun t => c722 h h1 _x4 _x19 _x14 t _x18
  have h3 : ¬ p false 1 6 := fun t => c540 h _x4 _x1 t _x18 h0 _x19
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  exact c205 h _x25 _x23 h4 _x29 h5 _x41
theorem c11561 (_x24 : p true 0 3) (_x41 : p true 4 6) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x30 : p true 1 4) (_x23 : p true 0 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : ¬ p true 2 6 := fun t => c225 h _x24 _x23 t _x41 _x30 _x29
  have h3 : ¬ p true 1 6 := fun t => c217 h _x24 _x23 h1 _x41 t _x29
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  exact c300 h _x3 _x1 h5 h4 _x14 h0
theorem c11562 (_x11 : ¬ p false 1 6) (_x25 : p true 0 4) (_x16 : ¬ p false 3 4) (_x41 : p true 4 6) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x23 : p true 0 2) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 3 6 := fun t => c193 h _x25 _x23 h0 _x29 t _x41
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p false 0 4 := fun t => c11560 h t h2 _x25 _x41 _x1 _x14 _x23 _x19 _x27 _x29
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h6 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h9 : ¬ p true 2 3 := fun t => c205 h _x25 _x23 t _x29 h8 _x41
  have h10 : ¬ p true 2 6 := fun t => c219 h _x25 _x23 t h8 _x29 h4
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h13 : ¬ p false 4 6 := fun t => c674 h h7 _x3 h11 _x14 _x19 t
  have h14 : ¬ p false 1 5 := fun t => c290 h h7 _x1 t h5 h11 h12
  have h15 : ¬ p false 1 3 := fun t => c10941 h t h4 h5 _x1 h11 h12 _x27 _x29
  exact c1265 h _x7 h15 h14 _x11 h3 h6 _x16 h13
theorem c11563 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : ¬ p false 1 4 := fun t => c11464 h t _x2 _x7 _x40 _x27 _x29
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c11503 h t _x2 _x7 _x40 _x27 _x29)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c11530 h t _x2 _x7 _x40 _x27 _x29)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c11538 h t _x2 _x7 _x40 _x27 _x29)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c11545 h t h9 h8 h7 h6 _x2 h0 _x40 _x27 _x29)
  have h11 : ¬ p false 3 4 := fun t => c11550 h t _x2 _x7 _x40 _x27 _x29
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c11559 h t _x2 _x7 _x40 _x27 _x29)
  have h13 : ¬ p true 3 6 := fun t => c193 h h12 h5 h0 _x29 t h10
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p false 0 4 := fun t => c11560 h t h14 h12 h10 h8 h7 h5 h1 _x27 _x29
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11562 h t h12 h11 h10 h9 h8 h7 h5 _x7 h1 _x27 _x29)
  have h17 : ¬ p false 4 6 := fun t => c544 h h9 h8 h16 t h1 h2
  have h18 : ¬ p false 2 6 := fun t => c300 h h9 h8 h16 t h7 h2
  have h19 : ¬ p false 2 3 := fun t => c302 h h4 h8 h16 h14 t h7
  exact c1480 h _x2 _x7 h19 h18 h15 h6 h11 h17
theorem c11564 (_x15 : p false 2 6) (_x11 : ¬ p false 1 6) (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x20 : p false 4 6) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c662 h _x5 _x2 _x15 _x20 t _x17
  have h1 : ¬ p false 1 5 := fun t => c462 h _x5 _x2 _x15 _x20 _x9 t
  have h2 : ¬ p false 3 6 := fun t => c660 h _x4 _x2 _x15 t _x17 _x19
  exact c1225 h _x1 _x7 h1 _x11 _x3 _x12 h0 h2
theorem c11567 (_x25 : p true 0 4) (_x41 : ¬ p true 4 6) (_x9 : p false 1 4) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x2 : p false 0 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p true 3 5 := fun t => c43 h _x25 _x22 _x29 t _x35 h1
  have h5 : ¬ p true 1 5 := fun t => c113 h _x25 _x24 _x29 t _x35 h1
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c11472 h t h4 _x25 h5 _x41 _x24 _x40 _x27 _x29)
  have h8 : ¬ p false 2 6 := fun t => c462 h h3 _x2 t h0 _x9 h6
  have h9 : ¬ p true 2 6 := fun t => c163 h _x25 _x22 _x29 h7 t h1
  exact c15 h h8 h9
theorem c11568 (_x15 : p false 2 6) (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x20 : p false 4 6) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c458 h _x5 _x2 _x15 t _x9 _x19
  exact c11564 h _x15 h0 _x4 _x12 _x20 _x9 _x1 _x3 _x2 _x7 _x19 _x17 _x5
theorem c11569 (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x25 : ¬ p true 0 4) (_x12 : ¬ p false 2 3) (_x41 : ¬ p true 4 6) (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x24 : p true 0 3) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h7 : ¬ p false 1 3 := fun t => c614 h h2 h4 h5 t _x9 h6
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c1172 h _x1 h7 t _x11 _x12 h10 _x14 _x15)
  have h14 : ¬ p true 5 6 := fun t => c9192 h t _x24 h12 h5 h2 h8 h9 _x19 h6 _x29
  have h15 : ¬ p true 3 4 := fun t => c181 h _x24 h9 h12 h0 h11 t
  have h16 : ¬ p true 3 5 := fun t => c301 h _x24 h9 h12 h0 h8 t
  have h17 : ¬ p false 3 6 := fun t => c590 h h2 h1 _x9 h13 h5 t
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : ¬ p true 1 4 := fun t => c169 h _x24 h9 t h11 h0 h18
  have h20 : ¬ p true 1 5 := fun t => c289 h _x24 h9 t h8 h0 h18
  exact c1799 h _x25 h19 h15 _x41 h3 h20 h16 h14
theorem c11570 (_x41 : ¬ p true 4 6) (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h6 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h11 : ¬ p false 2 3 := fun t => c626 h h7 h3 t h5 h4 h10
  have h12 : ¬ p false 1 3 := fun t => c614 h h7 h9 h5 t _x9 h10
  have h13 : ¬ p true 0 4 := fun t => c11567 h t _x41 _x9 h0 h1 h2 h3 _x40 _x27 _x29
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h15 : ¬ p false 2 6 := fun t => c11568 h t h14 h11 h10 _x9 _x1 _x3 h3 _x7 h4 h5 h9
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11569 h t h15 h13 h11 _x41 _x9 _x14 _x1 h2 h4 _x27 _x29)
  have h17 : ¬ p false 3 4 := fun t => c616 h h7 h9 h5 t _x9 h16
  have h18 : ¬ p false 3 6 := fun t => c592 h h9 h14 _x9 h16 t h5
  exact c1415 h _x7 h6 _x14 h15 _x3 h12 h17 h18
theorem c11571 (_x25 : ¬ p true 0 4) (_x41 : p true 4 6) (_x9 : p false 1 4) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 3 6 := fun t => c149 h _x24 _x22 _x28 h0 _x41 t
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p false 2 6 := fun t => c660 h h6 _x2 t h2 h3 _x19
  have h8 : ¬ p false 1 6 := fun t => c592 h h5 h6 _x9 t h2 h3
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h11 : ¬ p true 3 4 := fun t => c153 h _x24 _x22 _x28 h9 _x41 t
  have h12 : ¬ p true 0 2 := fun t => c217 h _x24 t h0 _x41 h10 _x29
  have h13 : ¬ p true 3 5 := fun t => c811 h h10 _x29 t _x35 h0 _x41
  have h14 : ¬ p true 2 3 := fun t => c187 h _x24 _x22 h10 _x41 h0 t
  exact c987 h h12 _x25 h4 _x27 h14 h11 h13 h1
theorem c11572 (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h7 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c11570 h t _x9 _x14 _x1 _x3 _x7 _x40 _x27 _x29)
  have h13 : ¬ p true 3 6 := fun t => c149 h h2 h1 h4 h8 h12 t
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p false 1 3 := fun t => c618 h h9 h11 h5 _x9 t h14
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c11571 h t h12 _x9 h0 h1 h2 h3 h4 h5 _x27 _x29)
  have h17 : ¬ p true 2 6 := fun t => c229 h h16 h2 _x29 h4 t h12
  have h18 : ¬ p true 1 5 := fun t => c113 h h16 h2 _x29 t h0 h8
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h18)
  have h21 : ¬ p false 1 6 := fun t => c458 h h11 h3 h19 t _x9 h5
  have h22 : ¬ p false 0 4 := fun t => c660 h t h3 h19 h14 h6 h5
  have h23 : ¬ p false 3 4 := fun t => c658 h h11 h3 h19 h14 t h5
  have h24 : ¬ p false 4 6 := fun t => c462 h h11 h3 h19 t _x9 h20
  exact c1280 h _x1 _x7 h15 h21 h22 h7 h23 h24
theorem c11573 (_x15 : p false 2 6) (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x20 : p false 4 6) (_x9 : ¬ p false 1 4) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c660 h _x4 _x2 _x15 t _x17 _x19
  have h1 : ¬ p false 3 4 := fun t => c662 h _x5 _x2 _x15 _x20 t _x17
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c1230 h _x1 _x7 _x9 t _x3 _x12 h1 h0)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c1235 h _x1 _x7 _x9 t _x3 _x12 h1 h0)
  exact c460 h _x4 _x2 _x15 h2 h3 _x19
theorem c11574 (_x11 : ¬ p false 1 6) (_x18 : p false 3 6) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x9 : ¬ p false 1 4) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c1167 h _x1 _x9 t _x11 _x12 _x13 _x14 _x15)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1177 h _x1 t _x9 _x11 _x12 _x13 _x14 _x15)
  exact c602 h _x6 _x4 _x19 h0 h1 _x18
theorem c11575 (_x4 : p false 0 4) (_x41 : ¬ p true 4 6) (_x9 : ¬ p false 1 4) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : ¬ p false 2 3 := fun t => c626 h h0 _x2 t _x17 h1 h2
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : ¬ p true 3 5 := fun t => c49 h h5 h6 h7 _x34 h4 t
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h10 : ¬ p false 2 6 := fun t => c11573 h t _x4 h3 h2 _x9 _x1 _x3 _x2 _x7 h1 _x17 h9
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p true 3 6 := fun t => c169 h h5 h6 h7 _x34 h11 t
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11574 h t h13 h10 _x4 h3 _x9 _x14 _x1 h1 _x13 h0)
  have h15 : ¬ p false 1 3 := fun t => c604 h h0 _x4 h1 _x17 t h14
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c1182 h _x1 h15 _x9 t h3 _x13 _x14 h10)
  have h17 : ¬ p false 3 4 := fun t => c598 h h0 _x4 t _x17 h16 h14
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h19 : ¬ p true 1 6 := fun t => c181 h h5 h6 t h11 _x34 h18
  have h20 : ¬ p true 1 5 := fun t => c61 h h5 h6 t h4 _x34 h18
  exact c1899 h _x26 h20 h8 _x40 _x27 h19 h12 _x41
theorem c11576 (_x41 : ¬ p true 4 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p false 1 4 := fun t => c11572 h t _x14 _x1 _x3 _x7 _x40 _x27 _x29
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : ¬ p true 3 5 := fun t => c49 h h2 h3 h5 h0 h1 t
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h11 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h15 : ¬ p false 2 3 := fun t => c626 h h12 h7 t h10 h9 h14
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h17 : ¬ p false 0 4 := fun t => c11575 h t _x41 h4 _x14 _x1 _x3 h7 _x7 _x40 h10 h11 h0 _x27 h13
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h19 : ¬ p true 1 5 := fun t => c113 h h18 h2 _x29 t h1 h0
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11506 h h1 t h18 h16 _x41 h2 h3 h5 _x40 _x27 _x29)
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c11472 h t h6 h18 h19 _x41 h2 _x40 _x27 _x29)
  exact c247 h h18 h2 h21 h20 h8 h0
theorem c11577 (_x25 : ¬ p true 0 4) (_x41 : p true 4 6) (_x38 : ¬ p true 3 5) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 3 6 := fun t => c149 h _x24 _x22 _x28 h0 _x41 t
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 2 6 := fun t => c660 h h5 _x2 t h2 h3 _x19
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : ¬ p true 3 4 := fun t => c153 h _x24 _x22 _x28 h7 _x41 t
  have h9 : ¬ p true 0 2 := fun t => c225 h _x24 t h7 _x41 _x30 _x29
  have h10 : ¬ p true 2 3 := fun t => c175 h _x24 _x22 _x30 _x41 h7 t
  exact c987 h h9 _x25 h4 _x27 h10 h8 _x38 h1
theorem c11578 (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : ¬ p false 1 4 := fun t => c11572 h t _x14 _x1 _x3 _x7 _x40 _x27 _x29
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : ¬ p true 3 5 := fun t => c49 h h1 h0 h11 h6 h9 t
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c11576 h t _x14 _x1 _x3 _x7 _x40 _x27 _x29)
  have h14 : ¬ p true 3 6 := fun t => c149 h h1 h0 h3 h6 h13 t
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c11577 h t h13 h12 h11 h0 h1 h2 h3 h4 _x27 _x29)
  have h17 : ¬ p true 2 6 := fun t => c229 h h16 h1 _x29 h3 t h13
  have h18 : ¬ p true 1 5 := fun t => c113 h h16 h1 _x29 t h9 h6
  have h19 : ¬ p true 5 6 := fun t => c389 h h16 h0 h3 h9 t h13
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h18)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c1901 h h7 h18 h12 _x40 _x27 t h17 h14)
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h24 : ¬ p false 3 4 := fun t => c658 h h8 h2 h20 h15 t h4
  have h25 : ¬ p false 1 3 := fun t => c342 h h8 h2 h20 h15 t h21
  have h26 : ¬ p true 2 3 := fun t => c237 h h16 h1 t h3 h22 h13
  have h27 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h26)
  have h28 : ¬ p false 1 6 := fun t => c328 h h8 h2 h27 h15 t h21
  exact c11224 h h15 h23 h28 h24 h25 h4 h2 h27 _x1 _x7 h5 h8
theorem c11579 (_x41 : ¬ p true 4 6) (_x9 : p false 1 4) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x17 : p false 3 5) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 1 6 := fun t => c454 h h1 _x2 _x14 h0 _x9 t
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h8 : ¬ p false 2 3 := fun t => c626 h h1 _x2 t _x17 h0 h7
  have h9 : ¬ p false 1 5 := fun t => c450 h h1 _x2 _x14 t _x9 h7
  have h10 : ¬ p false 3 4 := fun t => c646 h h1 _x2 _x14 _x17 t h7
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c1225 h _x1 _x7 h9 h2 _x3 h8 h10 t)
  have h15 : ¬ p true 2 5 := fun t => c61 h h5 h4 h12 t _x34 h13
  have h16 : ¬ p false 0 4 := fun t => c648 h t _x2 _x14 _x17 h14 h7
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h18 : ¬ p true 3 6 := fun t => c247 h h17 h5 t h3 h6 _x34
  have h19 : ¬ p true 3 5 := fun t => c63 h h17 h4 h12 t h11 _x34
  exact c11438 h h15 h18 _x41 h13 h4 h19 h5 _x40 _x34 _x27 _x26
theorem c11580 (_x9 : p false 1 4) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h6 : ¬ p false 1 6 := fun t => c454 h h4 _x2 _x14 h3 _x9 t
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c11579 h t _x9 _x14 _x1 _x3 _x2 _x7 _x40 _x17 _x34 _x27 _x26)
  have h9 : ¬ p true 3 6 := fun t => c149 h h1 h0 h2 _x34 h8 t
  have h10 : ¬ p true 2 3 := fun t => c187 h h1 h0 h7 h8 _x34 t
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h13 : ¬ p false 1 3 := fun t => c618 h h4 h5 h3 _x9 t h11
  have h14 : ¬ p false 3 4 := fun t => c650 h h4 _x2 _x14 h3 t h11
  have h15 : ¬ p false 4 6 := fun t => c630 h h5 _x2 h12 h11 t h3
  have h16 : ¬ p false 0 4 := fun t => c722 h h4 t h3 _x14 h12 h11
  exact c1280 h _x1 _x7 h13 h6 h16 _x13 h14 h15
theorem c11581 (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x20 : p false 4 6) (_x9 : ¬ p false 1 4) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x34 : p true 2 4) (_x5 : p false 0 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : ¬ p false 3 6 := fun t => c648 h _x4 _x2 _x14 _x17 t _x20
  have h4 : ¬ p false 2 6 := fun t => c11573 h t _x4 _x12 _x20 _x9 _x1 _x3 _x2 _x7 _x19 _x17 _x5
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  exact c169 h h2 h1 h0 _x34 h6 h5
theorem c11582 (_x35 : p true 2 5) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x41 : ¬ p true 4 6) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 1 5 := fun t => c113 h _x25 _x24 _x29 t _x35 h0
  have h2 : ¬ p true 3 5 := fun t => c49 h _x24 _x22 _x30 h0 _x35 t
  exact c11472 h _x39 h2 _x25 h1 _x41 _x24 _x40 _x27 _x29
theorem c11583 (_x32 : p true 1 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x41 : ¬ p true 4 6) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : ¬ p true 2 6 := fun t => c181 h _x24 _x22 _x32 t h0 _x37
  have h3 : ¬ p true 3 6 := fun t => c247 h _x25 _x24 t _x32 _x28 h0
  have h4 : ¬ p true 2 5 := fun t => c11582 h t h3 _x25 _x41 _x30 _x22 _x24 _x40 _x27 _x29
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c1903 h h1 t h4 _x40 _x27 h2 h3 _x41)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c11438 h h4 h3 _x41 _x37 _x22 t _x24 _x40 h0 _x27 h1)
  exact c63 h _x25 _x22 h5 h6 _x33 h0
theorem c11584 (_x41 : ¬ p true 4 6) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c11578 h t _x1 _x3 _x7 _x40 _x27 _x29)
  have h6 : ¬ p false 1 4 := fun t => c11580 h t h5 _x1 _x3 h4 _x7 _x40 h3 h2 h1 _x27 h0
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h15 : ¬ p false 2 3 := fun t => c626 h h12 h4 t h3 h11 h14
  have h16 : ¬ p false 3 4 := fun t => c646 h h12 h4 h5 h3 t h14
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h19 : ¬ p false 0 4 := fun t => c11581 h t h15 h14 h6 h5 _x1 _x3 h4 _x7 h11 h3 h1 h13
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h21 : ¬ p true 1 6 := fun t => c11583 h t h20 h18 h17 _x41 h7 h8 h9 h10 _x40 _x27 _x29
  have h22 : ¬ p true 2 5 := fun t => c11506 h t h21 h20 h17 _x41 h9 h8 h7 _x40 _x27 _x29
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c11507 h t h22 h21 h20 h17 _x41 h8 _x40 h1 _x27 h0)
  have h24 : ¬ p true 2 6 := fun t => c169 h h9 h8 h7 h1 t h23
  have h25 : ¬ p true 3 5 := fun t => c11211 h h20 h23 h21 h10 h8 h24 h17 t _x27 _x29
  exact c1895 h h0 h22 h25 _x40 _x27 h21 h24 _x41
theorem c11585 (_x33 : p true 2 3) (_x25 : p true 0 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x39 : ¬ p true 3 6) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : ¬ p true 1 6 := fun t => c187 h _x24 _x22 t _x41 _x34 _x33
  have h1 : ¬ p true 2 5 := fun t => c11516 h t _x37 h0 _x36 _x39 _x24 _x22 _x30 _x40 _x34 _x27 _x26
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c1906 h _x26 t h1 _x40 _x27 h0 _x36 _x39)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c1896 h _x26 h1 t _x40 _x27 h0 _x36 _x39)
  exact c63 h _x25 _x22 h2 h3 _x33 _x34
theorem c11586 (_x11 : ¬ p false 1 6) (_x20 : ¬ p false 4 6) (_x4 : ¬ p false 0 4) (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x18 : p false 3 6) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x5 : p false 0 5) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c1280 h _x1 _x7 t _x11 _x4 _x13 _x16 _x20)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c1275 h _x1 _x7 t _x11 _x4 _x13 _x16 _x20)
  exact c342 h _x5 _x2 _x15 _x18 h0 h1
theorem c11587 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c11578 h t _x1 _x3 _x7 _x40 _x27 _x29)
  have h12 : ¬ p false 1 4 := fun t => c11580 h t h11 _x1 _x3 h1 _x7 _x40 h4 h5 h6 _x27 h8
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c11584 h t _x1 _x3 _x7 _x40 _x27 _x29)
  have h15 : ¬ p true 3 6 := fun t => c149 h h0 h10 h2 h6 h14 t
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : ¬ p false 3 4 := fun t => c650 h h7 h1 h11 h3 t h16
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h19 : ¬ p true 2 6 := fun t => c153 h h0 h10 h2 t h14 h18
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h21 : ¬ p false 0 4 := fun t => c660 h t h1 h20 h16 h4 h3
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h21 t)
  have h23 : ¬ p true 2 3 := fun t => c11585 h t h22 h19 h18 h15 h14 h13 h10 h0 _x40 h6 _x27 h8
  have h24 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h23)
  have h25 : ¬ p false 4 6 := fun t => c630 h h9 h1 h24 h16 t h3
  have h26 : p false 1 6 := Classical.byContradiction (fun t => c11586 h t h25 h21 h20 h17 h16 _x1 h1 _x7 h5 h9)
  have h27 : ¬ p false 1 5 := fun t => c326 h h7 h1 h24 h4 t h26
  have h28 : ¬ p false 1 3 := fun t => c338 h h9 h1 h20 h26 t h4
  exact c1285 h _x1 _x7 h28 h27 h21 h5 h17 h25
theorem c11588 (_x21 : p false 5 6) (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x8 : ¬ p false 1 3) (_x1 : p false 0 1) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 3 6 := fun t => c518 h _x6 _x1 _x9 _x19 _x17 t
  have h1 : ¬ p false 2 6 := fun t => c400 h _x2 _x1 _x9 _x19 _x21 t
  have h2 : ¬ p false 3 4 := fun t => c514 h _x6 _x1 _x9 t _x17 _x21
  exact c1415 h _x7 _x13 _x14 h1 _x3 _x8 h2 h0
theorem c11589 (_x15 : p false 2 6) (_x39 : p true 3 6) (_x9 : p false 1 4) (_x35 : p true 2 5) (_x20 : p false 4 6) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x34 : p true 2 4) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c458 h _x5 _x2 _x15 t _x9 _x19
  have h1 : ¬ p false 3 4 := fun t => c662 h _x5 _x2 _x15 _x20 t _x17
  have h2 : ¬ p false 1 5 := fun t => c462 h _x5 _x2 _x15 _x20 _x9 t
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  exact c853 h h3 h5 _x35 _x34 h4 _x39
theorem c11590 (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x41 : ¬ p true 4 6) (_x3 : ¬ p false 0 3) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h6 : ¬ p false 2 3 := fun t => c626 h h3 h2 t h1 h4 h5
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c11587 h t _x3 _x7 _x40 _x27 _x29)
  have h9 : ¬ p false 1 3 := fun t => c506 h h3 h8 t h1 h4 h5
  have h10 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 3 6 := fun t => c518 h h3 h8 _x9 h4 h1 t
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p false 5 6 := fun t => c11588 h t _x9 _x14 h9 h8 _x3 h2 _x7 h4 h1 h10 h3
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : ¬ p true 1 4 := fun t => c825 h t _x29 h15 h17 h0 h11
  have h19 : ¬ p false 2 6 := fun t => c11589 h t h15 _x9 h0 h5 h2 h4 h1 h11 h13
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h19 t)
  have h21 : p false 3 4 := Classical.byContradiction (fun t => c1415 h _x7 h10 _x14 h19 _x3 h9 t h14)
  have h22 : ¬ p false 1 6 := fun t => c616 h h3 h13 h1 h21 _x9 t
  have h23 : ¬ p false 1 5 := fun t => c526 h h3 h8 t h1 h21 h5
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  have h25 : p true 1 5 := Classical.byContradiction (fun t => c10 h h23 t)
  exact c3142 h h18 h7 h24 _x40 h17 h25 h15 h20 _x41 h0 _x29
theorem c11591 (_x4 : p false 0 4) (_x18 : p false 3 6) (_x9 : ¬ p false 1 4) (_x14 : ¬ p false 2 5) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x20 : p false 4 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) : False := by
  have h0 : ¬ p false 2 6 := fun t => c660 h _x4 _x2 t _x18 _x17 _x19
  have h1 : ¬ p false 1 5 := fun t => c528 h _x4 _x1 t _x17 _x18 _x20
  have h2 : ¬ p false 1 6 := fun t => c540 h _x4 _x1 t _x18 _x17 _x19
  exact c1162 h _x8 _x9 h1 h2 _x12 _x13 _x14 h0
theorem c11592 (_x39 : ¬ p true 3 6) (_x14 : ¬ p false 2 5) (_x41 : ¬ p true 4 6) (_x3 : ¬ p false 0 3) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c11590 h t _x14 _x41 _x3 _x7 _x40 _x27 _x29
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c11587 h t _x3 _x7 _x40 _x27 _x29)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h8 : ¬ p false 1 3 := fun t => c506 h h4 h5 t h3 h6 h7
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h10 : ¬ p false 2 3 := fun t => c626 h h4 h9 t h3 h6 h7
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h16 : ¬ p false 0 4 := fun t => c11591 h t h15 h0 _x14 h8 h10 h7 h5 h9 h6 h3 h13
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h18 : ¬ p true 1 5 := fun t => c113 h h17 h11 _x29 t h2 h14
  have h19 : ¬ p true 3 5 := fun t => c129 h h17 h11 t h2 h12 h1
  exact c11472 h _x39 h19 h17 h18 _x41 h11 _x40 _x27 _x29
theorem c11593 (_x15 : p false 2 6) (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x41 : ¬ p true 4 6) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x34 : p true 2 4) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : ¬ p false 3 4 := fun t => c662 h h1 _x2 _x15 h0 t _x17
  have h3 : ¬ p false 1 5 := fun t => c412 h _x2 _x1 t _x19 h0 _x15
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h6 : ¬ p true 0 1 := fun t => c61 h _x24 t h5 _x35 _x34 h4
  have h7 : ¬ p true 0 2 := fun t => c101 h _x24 t _x35 h5 _x30 h4
  have h8 : ¬ p true 1 6 := fun t => c853 h t h5 _x35 _x34 h4 _x39
  have h9 : ¬ p true 2 6 := fun t => c841 h h5 _x30 h4 _x39 t _x35
  exact c1149 h h6 h7 _x25 _x26 h8 h9 _x41 _x42
theorem c11594 (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x9 : ¬ p false 1 4) (_x14 : ¬ p false 2 5) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x20 : p false 4 6) (_x1 : p false 0 1) (_x3 : ¬ p false 0 3) (_x7 : ¬ p false 1 2) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c1415 h _x7 _x13 _x14 _x15 _x3 _x8 t _x18)
  have h1 : ¬ p false 1 6 := fun t => c542 h _x5 _x1 t _x20 h0 _x17
  have h2 : ¬ p false 1 5 := fun t => c526 h _x6 _x1 t _x17 h0 _x20
  exact c1162 h _x8 _x9 h2 h1 _x12 _x13 _x14 _x15
theorem c11595 (_x15 : p false 2 6) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x41 : ¬ p true 4 6) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 5 6 := fun t => c825 h _x30 _x29 _x39 t _x35 h0
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : ¬ p false 1 5 := fun t => c412 h _x2 _x1 t _x19 h2 _x15
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c11593 h _x15 t h1 _x39 _x30 _x35 _x41 _x1 _x24 _x2 _x19 h3 h0 h4)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  exact c113 h h6 _x24 _x29 h7 _x35 h0
theorem c11596 (_x14 : ¬ p false 2 5) (_x41 : ¬ p true 4 6) (_x3 : ¬ p false 0 3) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c11587 h t _x3 _x7 _x40 _x27 _x29)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : ¬ p false 1 3 := fun t => c506 h h1 h2 t h0 h3 h4
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h7 : ¬ p false 2 3 := fun t => c626 h h1 h6 t h0 h3 h4
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h14 : ¬ p false 1 4 := fun t => c11590 h t _x14 _x41 _x3 _x7 _x40 _x27 _x29
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c11592 h t _x14 _x41 _x3 _x7 _x40 _x27 _x29)
  have h17 : ¬ p false 2 6 := fun t => c11595 h t h16 h15 h13 _x41 h2 h8 h6 h3 _x27 _x29
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c11594 h h17 t h14 _x14 h5 h7 h4 h2 _x3 _x7 h0 h10 h1 h12)
  have h20 : ¬ p true 0 4 := fun t => c249 h t h8 h16 h18 h9 h15
  have h21 : ¬ p false 0 4 := fun t => c11591 h t h19 h14 _x14 h5 h7 h4 h2 h6 h3 h0 h10
  exact c4 h h21 h20
theorem c11597 (_x9 : p false 1 4) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 3 4 := fun t => c646 h h1 _x2 _x14 h0 t _x20
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : ¬ p false 2 6 := fun t => c398 h h1 _x1 _x9 _x19 _x14 t
  have h6 : ¬ p false 5 6 := fun t => c404 h _x2 _x1 _x9 _x20 t _x14
  have h7 : ¬ p false 1 5 := fun t => c450 h h1 _x2 _x14 t _x9 _x20
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  exact c805 h h10 _x29 h3 h4 h8 h9
theorem c11598 (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x3 : ¬ p false 0 3) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c11587 h t _x3 _x7 _x40 _x27 _x29)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c11596 h t _x41 _x3 _x7 _x40 _x27 _x29)
  have h5 : ¬ p false 1 6 := fun t => c424 h h0 h2 t h1 h3 h4
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h13 : ¬ p false 0 4 := fun t => c648 h t h0 h4 h9 h12 h1
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p true 2 6 := fun t => c233 h h14 h7 _x29 h6 t h10
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h17 : ¬ p false 1 5 := fun t => c292 h h0 h2 t h9 h12 h16
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h19 : ¬ p true 2 5 := fun t => c113 h h14 h7 _x29 h18 t h10
  have h20 : ¬ p true 3 5 := fun t => c127 h h14 h7 t h18 h8 h10
  exact c1893 h h11 h19 h20 _x40 _x27 h15 _x39 _x41
theorem c11599 (_x35 : p true 2 5) (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x32 : p true 1 6) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c853 h _x32 t _x35 _x34 _x37 _x39
  have h1 : ¬ p true 5 6 := fun t => c803 h _x32 _x29 _x37 _x34 _x35 t
  have h2 : ¬ p true 3 5 := fun t => c831 h _x32 _x30 _x34 _x35 t _x39
  exact c3358 h _x25 _x23 _x22 _x33 _x40 h0 _x30 h2 h1 _x32 _x34
theorem c11600 (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x32 : p true 1 6) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c3906 h _x23 _x27 _x22 _x31 _x40 _x34 _x39 t _x32 _x35 _x28)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c1099 h _x22 _x23 _x25 _x27 _x31 _x35 _x40 t)
  exact c755 h _x32 _x28 _x34 _x37 h0 h1
theorem c11601 (_x41 : ¬ p true 4 6) (_x3 : ¬ p false 0 3) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c11587 h t _x3 _x7 _x40 _x27 _x29)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h9 : ¬ p false 2 3 := fun t => c626 h h7 h2 t h5 h4 h8
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c11596 h t _x41 _x3 _x7 _x40 _x27 _x29)
  have h12 : ¬ p false 1 6 := fun t => c424 h h2 h0 t h8 h4 h11
  have h13 : ¬ p false 3 4 := fun t => c646 h h7 h2 h11 h5 t h8
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h16 : ¬ p false 1 4 := fun t => c11597 h t h11 h8 h0 h2 h4 _x27 _x29
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c11598 h t _x41 _x3 _x7 _x40 _x27 _x29)
  have h19 : ¬ p true 0 4 := fun t => c247 h t h1 h18 h14 h3 h6
  have h20 : ¬ p true 0 2 := fun t => c213 h h1 t h6 h17 h14 h18
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  have h22 : ¬ p false 3 6 := fun t => c648 h h21 h2 h11 h5 t h8
  have h23 : p false 1 5 := Classical.byContradiction (fun t => c1215 h _x7 h16 t h12 _x3 h9 h13 h22)
  have h24 : ¬ p false 2 6 := fun t => c408 h h21 h0 h23 h11 t h8
  have h25 : p true 2 6 := Classical.byContradiction (fun t => c15 h h24 t)
  have h26 : ¬ p true 0 1 := fun t => c181 h h1 t h14 h25 h6 h15
  have h27 : ¬ p true 2 5 := fun t => c11599 h t h26 h20 h19 h18 h17 h15 h14 h10 _x40 h6 _x29
  have h28 : p true 1 5 := Classical.byContradiction (fun t => c11600 h t h27 h26 h20 h19 h18 h15 h14 h3 _x40 h6 _x27)
  have h29 : ¬ p true 5 6 := fun t => c837 h h28 h17 h15 h10 h25 t
  have h30 : ¬ p true 3 5 := fun t => c833 h h28 h17 h6 h25 h18 t
  exact c1097 h h26 h20 h19 _x27 h27 h30 _x40 h29
theorem c11602 (_x20 : p false 4 6) (_x10 : p false 1 5) (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x1 : p false 0 1) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c518 h _x6 _x1 _x9 _x19 _x17 t
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p false 1 3 := fun t => c506 h _x6 _x1 t _x17 _x19 _x20
  have h4 : ¬ p false 2 6 := fun t => c11589 h t h1 _x9 h2 _x20 _x2 _x19 _x17 _x34 _x5
  have h5 : ¬ p false 3 4 := fun t => c526 h _x6 _x1 _x10 _x17 t _x20
  exact c1415 h _x7 _x13 _x14 h4 _x3 h3 h5 h0
theorem c11603 (_x15 : p false 2 6) (_x20 : ¬ p false 4 6) (_x18 : ¬ p false 3 6) (_x12 : ¬ p false 2 3) (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c458 h _x5 _x2 _x15 t _x9 _x19
  have h1 : ¬ p false 5 6 := fun t => c400 h _x2 _x1 _x9 _x19 t _x15
  exact c1562 h _x7 _x12 _x13 _x14 h0 _x18 _x20 h1
theorem c11604 (_x21 : p false 5 6) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x1 : p false 0 1) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c11588 h _x21 _x9 _x14 t _x1 _x3 _x2 _x7 _x19 _x17 _x13 _x6)
  exact c586 h _x6 _x4 _x9 h0 _x17 _x21
theorem c11605 (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 2 3 := fun t => c56 h _x2 _x1 _x9 _x19 h3 t
  have h10 : ¬ p false 3 6 := fun t => c518 h h6 _x1 _x9 _x19 h3 t
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p true 1 5 := fun t => c823 h t _x29 h11 _x41 h5 h0
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h14 : ¬ p false 4 6 := fun t => c11602 h t h13 _x9 _x14 _x1 _x3 _x2 _x7 _x19 h3 h4 h5 h6 h8
  have h15 : ¬ p false 2 6 := fun t => c11603 h t h14 h10 h9 _x9 _x14 _x1 _x2 _x7 _x19 h4 h8
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h17 : ¬ p true 0 4 := fun t => c229 h t h1 _x29 h2 h16 _x41
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h19 : ¬ p false 5 6 := fun t => c11604 h t h18 _x9 _x14 _x1 _x3 _x2 _x7 _x19 h3 h4 h6
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c1562 h _x7 h9 h4 _x14 t h10 h14 h19)
  have h22 : ¬ p true 3 4 := fun t => c777 h _x29 h2 h0 h20 _x41 t
  have h23 : ¬ p false 3 4 := fun t => c616 h h6 h8 h3 t _x9 h21
  exact c16 h h23 h22
theorem c11606 (_x15 : p false 2 6) (_x20 : p false 4 6) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 2 3 := fun t => c626 h h1 _x2 t h0 _x19 _x20
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p true 5 6 := fun t => c797 h _x30 _x29 h3 _x35 t _x41
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 3 4 := fun t => c662 h h7 _x2 _x15 _x20 t h0
  have h9 : ¬ p false 1 5 := fun t => c412 h _x2 _x1 t _x19 _x20 _x15
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h12 : ¬ p true 3 6 := fun t => c823 h h11 _x29 t _x41 h5 _x35
  have h13 : ¬ p true 0 1 := fun t => c61 h _x24 t h11 _x35 h5 h10
  have h14 : ¬ p true 0 2 := fun t => c101 h _x24 t _x35 h11 _x30 h10
  have h15 : ¬ p true 2 6 := fun t => c809 h h11 _x29 h10 _x41 t _x35
  have h16 : ¬ p true 1 6 := fun t => c851 h t h11 _x35 h3 h10 _x41
  exact c3611 h h14 h13 _x30 h12 h10 h5 h16 h11 h3 h4 h15 _x35 _x28
theorem c11607 (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c11605 h t _x14 _x41 _x1 _x3 _x2 _x7 _x19 _x27 _x29
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h6 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 2 3 := fun t => c626 h h7 _x2 t h5 _x19 _x20
  have h11 : ¬ p false 1 3 := fun t => c506 h h7 _x1 t h5 _x19 _x20
  have h12 : ¬ p false 2 6 := fun t => c11606 h t _x20 h1 h2 _x41 _x1 h3 _x2 h4 _x19 _x27 _x29
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c11594 h h12 t h0 _x14 h11 h10 _x20 _x1 _x3 _x7 h5 h6 h7 h9)
  have h15 : ¬ p true 0 4 := fun t => c229 h t h3 _x29 h4 h13 _x41
  have h16 : ¬ p false 0 4 := fun t => c11591 h t h14 h0 _x14 h11 h10 _x20 _x1 _x2 _x19 h5 h6
  exact c4 h h16 h15
theorem c11608 (_x18 : p false 3 6) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : ¬ p false 0 4 := fun t => c660 h t _x2 _x15 _x18 h0 _x19
  have h3 : ¬ p false 1 5 := fun t => c292 h _x2 _x1 t h0 _x18 _x15
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  exact c113 h h4 _x24 _x29 h5 _x35 h1
theorem c11609 (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x3 : ¬ p false 0 3) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c11587 h t _x3 _x7 _x40 _x27 _x29)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c11601 h t _x3 _x7 _x40 _x27 _x29)
  have h4 : ¬ p false 4 6 := fun t => c11607 h t _x14 h3 h2 _x3 h1 _x7 h0 _x27 _x29
  have h5 : ¬ p false 1 4 := fun t => c11605 h t _x14 h3 h2 _x3 h1 _x7 h0 _x27 _x29
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h11 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h14 : ¬ p false 3 6 := fun t => c11608 h t _x15 h7 h2 h8 h1 h0 _x27 _x29
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 0 1 := fun t => c149 h h8 t h9 h12 h3 h15
  have h17 : ¬ p true 1 5 := fun t => c823 h t _x29 h15 h3 h12 h7
  have h18 : ¬ p true 0 2 := fun t => c197 h h8 t h9 h6 h3 h15
  have h19 : ¬ p true 3 5 := fun t => c769 h h6 h9 h7 t h15 h3
  have h20 : ¬ p true 5 6 := fun t => c825 h h6 _x29 h15 t h7 h12
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c1098 h h16 h18 t _x27 h17 h19 _x40 h20)
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h24 : ¬ p false 2 3 := fun t => c290 h h13 h2 h21 h10 t _x15
  have h25 : ¬ p true 1 6 := fun t => c247 h h22 h8 h15 t h9 h12
  have h26 : ¬ p false 1 3 := fun t => c280 h h1 h2 t h10 h23 _x15
  have h27 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h25)
  have h28 : p false 0 4 := Classical.byContradiction (fun t => c1630 h _x3 h26 h24 h14 t h5 h11 h4)
  exact c460 h h28 h1 _x15 h27 h21 h0
theorem c11610 (_x42 : ¬ p true 5 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x36 : p true 2 6) (_x9 : ¬ p false 1 4) (_x35 : p true 2 5) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h1 : ¬ p false 1 6 := fun t => c540 h _x4 _x1 t _x18 h0 _x19
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p true 3 5 := fun t => c813 h h3 _x29 t _x35 _x36 _x41
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h10 : ¬ p true 3 4 := fun t => c3381 h _x41 t h4 _x29 _x42 h2 h6 _x36 _x35 _x28 _x2 _x1
  have h11 : ¬ p false 3 4 := fun t => c7445 h t h8 _x1 _x2 _x4 _x19 h9 _x18 h5 _x9
  exact c16 h h11 h10
theorem c11611 (_x39 : ¬ p true 3 6) (_x22 : ¬ p true 0 1) (_x4 : p false 0 4) (_x23 : ¬ p true 0 2) (_x36 : p true 2 6) (_x9 : ¬ p false 1 4) (_x35 : p true 2 5) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : ¬ p true 3 5 := fun t => c813 h h0 _x29 t _x35 _x36 _x41
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c11610 h t h3 _x4 _x36 _x9 _x35 _x41 _x1 _x2 _x28 _x19 _x27 _x29)
  have h5 : ¬ p true 3 4 := fun t => c777 h _x29 _x28 _x35 h4 _x41 t
  have h6 : ¬ p true 2 3 := fun t => c797 h h0 _x29 t _x35 h4 _x41
  exact c997 h _x22 _x23 h2 _x27 h6 h5 h1 _x39
theorem c11612 (_x14 : ¬ p false 2 5) (_x3 : ¬ p false 0 3) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c11601 h t _x3 _x7 _x40 _x27 _x29)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c11587 h t _x3 _x7 _x40 _x27 _x29)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p false 1 4 := fun t => c11605 h t _x14 h0 h1 _x3 h3 _x7 h5 _x27 _x29
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p false 2 6 := fun t => c11609 h t _x14 _x3 _x7 _x40 _x27 _x29
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p true 0 4 := fun t => c229 h t h2 _x29 h4 h11 h0
  have h13 : ¬ p true 0 2 := fun t => c225 h h2 t h11 h0 h9 _x29
  have h14 : ¬ p true 3 5 := fun t => c813 h h9 _x29 t h7 h11 h0
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h16 : ¬ p true 0 1 := fun t => c11577 h h12 h0 h14 h9 t h2 h3 h4 h5 _x27 _x29
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c11611 h t h16 h15 h13 h11 h8 h7 h0 h1 h3 h4 h5 _x27 _x29)
  have h18 : ¬ p true 1 5 := fun t => c823 h t _x29 h17 h0 h6 h7
  have h19 : ¬ p true 5 6 := fun t => c825 h h9 _x29 h17 t h7 h6
  exact c1098 h h16 h13 h12 _x27 h18 h14 _x40 h19
theorem c11613 (_x35 : p true 2 5) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 5 := fun t => c811 h _x32 _x29 t _x35 _x34 _x41
  have h1 : ¬ p true 5 6 := fun t => c777 h _x29 _x28 _x35 t _x41 _x37
  exact c3381 h _x41 _x37 h0 _x29 h1 _x32 _x34 _x36 _x35 _x28 _x2 _x1
theorem c11614 (_x9 : p false 1 4) (_x3 : ¬ p false 0 3) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c11612 h t _x3 _x7 _x40 _x27 _x29)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c11601 h t _x3 _x7 _x40 _x27 _x29)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c11587 h t _x3 _x7 _x40 _x27 _x29)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p false 1 6 := fun t => c454 h h9 h4 h0 h6 _x9 t
  have h11 : ¬ p false 2 6 := fun t => c398 h h9 h2 _x9 h6 h0 t
  have h12 : ¬ p false 2 3 := fun t => c56 h h4 h2 _x9 h6 h7 t
  have h13 : ¬ p false 3 6 := fun t => c518 h h9 h2 _x9 h6 h7 t
  have h14 : ¬ p false 3 4 := fun t => c52 h h4 h2 _x9 t h7 h0
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h20 : ¬ p true 0 2 := fun t => c217 h h3 t h8 h1 h15 _x29
  have h21 : ¬ p true 0 1 := fun t => c187 h h3 t h15 h1 h8 h17
  have h22 : ¬ p true 0 4 := fun t => c247 h t h3 h18 h15 h5 h8
  have h23 : ¬ p true 2 5 := fun t => c11613 h t h19 h16 h15 h1 h2 h4 h5 h8 _x29
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c11600 h t h23 h21 h20 h22 h18 h19 h15 h5 _x40 h8 _x27)
  have h25 : ¬ p true 5 6 := fun t => c793 h h24 _x29 h17 h8 h1 t
  have h26 : ¬ p true 3 5 := fun t => c763 h h24 h5 h8 h1 h18 t
  exact c1097 h h21 h20 h22 _x27 h23 h26 _x40 h25
theorem c11615 (_x35 : p true 2 5) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c11614 h t _x3 _x7 _x40 _x27 _x29
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c11612 h t _x3 _x7 _x40 _x27 _x29)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c11601 h t _x3 _x7 _x40 _x27 _x29)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c11587 h t _x3 _x7 _x40 _x27 _x29)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p false 3 6 := fun t => c11608 h t _x15 _x35 h4 h5 h6 h8 _x27 _x29
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p true 0 1 := fun t => c149 h h5 t h7 h10 h3 h13
  have h15 : ¬ p true 0 2 := fun t => c197 h h5 t h7 h1 h3 h13
  have h16 : ¬ p true 3 5 := fun t => c769 h h1 h7 _x35 t h13 h3
  have h17 : ¬ p true 5 6 := fun t => c825 h h1 _x29 h13 t _x35 h10
  have h18 : ¬ p true 1 5 := fun t => c823 h t _x29 h13 h3 h10 _x35
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h18)
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c1098 h h14 h15 t _x27 h18 h16 _x40 h17)
  have h21 : ¬ p false 2 3 := fun t => c290 h h11 h4 h19 h9 t _x15
  have h22 : ¬ p true 1 6 := fun t => c247 h h20 h5 h13 t h7 h10
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h22)
  exact c8527 h h11 h2 h12 _x15 h6 h9 h24 h8 _x3 h23 h19 h3
theorem c11616 (_x18 : p false 3 6) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c278 h _x6 _x1 t _x17 _x14 _x15
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 3 4 := fun t => c650 h _x6 _x2 _x14 _x19 t _x18
  have h3 : ¬ p false 0 4 := fun t => c660 h t _x2 _x15 _x18 _x17 _x19
  have h4 : ¬ p false 1 6 := fun t => c304 h _x2 _x1 t _x18 _x17 _x14
  have h5 : ¬ p false 1 5 := fun t => c292 h _x2 _x1 t _x17 _x18 _x15
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c1265 h _x7 h0 h5 h4 h3 _x13 h2 t)
  have h9 : ¬ p true 2 3 := fun t => c237 h h6 _x24 t h1 h7 _x41
  have h10 : ¬ p false 2 3 := fun t => c626 h _x6 _x2 t _x17 _x19 h8
  exact c12 h h10 h9
theorem c11617 (_x25 : ¬ p true 0 4) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x39 : p true 3 6) (_x35 : ¬ p true 2 5) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p false 2 3 := fun t => c724 h h3 h4 h0 h1 t _x15
  have h6 : ¬ p false 3 4 := fun t => c718 h h3 h4 t h1 _x14 _x15
  have h7 : ¬ p false 1 6 := fun t => c420 h h4 _x1 t _x15 _x14 h0
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c11600 h t _x35 _x22 _x23 _x25 _x39 h9 h10 _x28 _x40 h2 _x27)
  have h12 : ¬ p true 5 6 := fun t => c793 h h11 _x29 h8 h2 _x41 t
  have h13 : ¬ p true 3 5 := fun t => c763 h h11 _x28 h2 _x41 _x39 t
  exact c1097 h _x22 _x23 _x25 _x27 _x35 h13 _x40 h12
theorem c11618 (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c11614 h t _x3 _x7 _x40 _x27 _x29
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c11612 h t _x3 _x7 _x40 _x27 _x29)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c11601 h t _x3 _x7 _x40 _x27 _x29)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c11587 h t _x3 _x7 _x40 _x27 _x29)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h10 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p true 2 5 := fun t => c11615 h t _x15 _x3 _x7 _x40 _x27 _x29
  have h16 : ¬ p false 3 6 := fun t => c11616 h t _x15 h2 h3 h4 h5 h6 _x7 h8 h9 h10 h12
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h18 : ¬ p true 0 1 := fun t => c149 h h5 t h7 h11 h3 h17
  have h19 : ¬ p true 0 2 := fun t => c197 h h5 t h7 h1 h3 h17
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c11617 h t h19 h18 h17 h15 _x15 h2 h3 h4 h7 _x40 _x27 _x29)
  have h21 : ¬ p true 1 6 := fun t => c247 h h20 h5 h17 t h7 h11
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : ¬ p false 0 4 := fun t => c420 h t h4 h22 _x15 h2 h8
  have h24 : ¬ p false 4 6 := fun t => c424 h h6 h4 h22 t h8 h2
  exact c6750 h h14 _x3 h22 h23 h16 h24 _x15 h4 h6 h8 h9
theorem c11619 (_x18 : p false 3 6) (_x3 : ¬ p false 0 3) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c11601 h t _x3 _x7 _x40 _x27 _x29)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 2 6 := fun t => c11618 h t _x3 _x7 _x40 _x27 _x29
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : ¬ p true 0 4 := fun t => c229 h t h1 _x29 h2 h4 h0
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : ¬ p false 1 4 := fun t => c11614 h t _x3 _x7 _x40 _x27 _x29
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : ¬ p true 0 2 := fun t => c225 h h1 t h4 h0 h8 _x29
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c11612 h t _x3 _x7 _x40 _x27 _x29)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c11587 h t _x3 _x7 _x40 _x27 _x29)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h17 : ¬ p false 3 4 := fun t => c650 h h16 h12 h10 h13 t _x18
  have h18 : ¬ p false 1 6 := fun t => c540 h h6 h11 t _x18 h14 h13
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h21 : ¬ p true 2 5 := fun t => c11613 h t h19 h4 h20 h0 h11 h12 h2 h15 _x29
  have h22 : ¬ p true 0 1 := fun t => c153 h h1 t h2 h4 h0 h19
  have h23 : ¬ p true 3 5 := fun t => c7714 h h19 h0 h21 h9 h4 _x40 h5 h1 h2 h8 t
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c3843 h h1 _x40 h4 h15 h23 h19 _x29 h20 h0 t h21 h2)
  have h25 : p true 1 5 := Classical.byContradiction (fun t => c3892 h h22 h4 t _x40 h19 _x29 h15 h23 h20 h0 h21 h2)
  exact c805 h h25 _x29 h19 h15 h4 h24
theorem c11620 (_x35 : p true 2 5) (_x22 : ¬ p true 0 1) (_x39 : p true 3 6) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 3 5 := fun t => c813 h _x30 _x29 t _x35 _x36 _x41
  have h2 : ¬ p true 5 6 := fun t => c825 h _x30 _x29 _x39 t _x35 h0
  have h3 : ¬ p true 1 5 := fun t => c823 h t _x29 _x39 _x41 h0 _x35
  exact c1098 h _x22 _x23 _x25 _x27 h3 h1 _x40 h2
theorem c11621 (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c1099 h _x22 _x23 _x25 _x27 _x31 _x35 _x40 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c1101 h _x22 _x23 _x25 _x27 _x31 _x35 t _x40)
  exact c765 h _x29 _x28 h0 _x41 h1 h2
theorem c11622 (_x3 : ¬ p false 0 3) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c11587 h t _x3 _x7 _x40 _x27 _x29)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c11601 h t _x3 _x7 _x40 _x27 _x29)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c11612 h t _x3 _x7 _x40 _x27 _x29)
  have h10 : ¬ p false 1 4 := fun t => c11614 h t _x3 _x7 _x40 _x27 _x29
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : ¬ p false 2 6 := fun t => c11618 h t _x3 _x7 _x40 _x27 _x29
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p true 0 4 := fun t => c229 h t h6 _x29 h1 h13 h8
  have h15 : ¬ p true 0 2 := fun t => c225 h h6 t h13 h8 h11 _x29
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h17 : ¬ p false 3 6 := fun t => c11619 h t _x3 _x7 _x40 _x27 _x29
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : ¬ p true 0 1 := fun t => c149 h h6 t h1 h4 h8 h18
  have h20 : ¬ p true 2 5 := fun t => c11620 h t h19 h18 h15 h14 h13 h11 h8 _x40 _x27 _x29
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c11621 h t h20 h19 h15 h14 h8 h1 _x40 _x27 _x29)
  have h22 : ¬ p true 3 5 := fun t => c763 h h21 h1 h4 h8 h18 t
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c1097 h h19 h15 h14 _x27 h20 h22 _x40 t)
  have h24 : ¬ p true 2 3 := fun t => c829 h h21 h11 h4 t h18 h23
  have h25 : ¬ p true 3 4 := fun t => c757 h h21 h1 h4 t h18 h23
  have h26 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h24)
  have h27 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h25)
  have h28 : ¬ p false 4 6 := fun t => c626 h h5 h0 h26 h3 h2 t
  exact c11548 h h26 h17 h16 h28 h12 h27 h7 h9 h10 _x7 h2 h5
theorem c11627 (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x15 : ¬ p false 2 6) (_x12 : ¬ p false 2 3) (_x20 : p false 4 6) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c574 h _x6 _x3 _x17 _x19 _x9 t
  have h1 : ¬ p false 1 5 := fun t => c570 h _x6 _x3 _x17 t _x9 _x20
  have h2 : ¬ p false 1 3 := fun t => c614 h _x6 _x5 _x17 t _x9 _x20
  exact c1172 h _x1 h2 h1 h0 _x12 _x13 _x14 _x15
theorem c11628 (_x18 : p false 3 6) (_x4 : p false 0 4) (_x9 : ¬ p false 1 4) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x15 : ¬ p false 2 6) (_x12 : ¬ p false 2 3) (_x20 : p false 4 6) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11574 h t _x18 _x15 _x4 _x12 _x9 _x14 _x1 _x19 _x13 _x6)
  have h1 : ¬ p false 1 3 := fun t => c558 h _x5 _x3 t h0 _x20 _x19
  have h2 : ¬ p false 1 5 := fun t => c580 h _x4 _x3 _x18 h0 t _x19
  exact c1182 h _x1 h1 _x9 h2 _x12 _x13 _x14 _x15
theorem c11629 (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x15 : ¬ p false 2 6) (_x12 : ¬ p false 2 3) (_x20 : p false 4 6) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : ¬ p false 1 4 := fun t => c11627 h t _x14 _x1 _x15 _x12 _x20 _x3 _x19 h4 h3 h2 h1
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : ¬ p false 3 6 := fun t => c11628 h t _x4 h5 _x14 _x1 _x15 _x12 _x20 _x3 _x19 h3 h2 h1
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 5 6 := fun t => c825 h h6 _x29 h10 t h7 h8
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c7448 h t _x15 _x14 _x3 _x1 _x12 _x4 _x19 h12 h3 h5)
  have h14 : ¬ p false 1 6 := fun t => c572 h _x4 _x3 h4 h13 t _x20
  have h15 : ¬ p false 1 3 := fun t => c554 h h2 _x3 t h13 _x19 _x20
  exact c1177 h _x1 h15 h5 h14 _x12 h3 _x14 _x15
theorem c11630 (_x11 : ¬ p false 1 6) (_x9 : ¬ p false 1 4) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x15 : ¬ p false 2 6) (_x12 : ¬ p false 2 3) (_x20 : p false 4 6) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c1167 h _x1 _x9 t _x11 _x12 _x13 _x14 _x15)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1177 h _x1 t _x9 _x11 _x12 _x13 _x14 _x15)
  exact c554 h _x6 _x3 h1 h0 _x19 _x20
theorem c11631 (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x15 : ¬ p false 2 6) (_x12 : ¬ p false 2 3) (_x41 : ¬ p true 4 6) (_x3 : p false 0 3) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h6 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : ¬ p false 1 4 := fun t => c11627 h t _x14 _x1 _x15 _x12 h3 _x3 h4 h5 h6 h8 h10
  have h13 : ¬ p false 0 4 := fun t => c11629 h t _x14 _x1 _x15 _x12 h3 _x3 h4 _x27 _x29
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p true 3 6 := fun t => c163 h h14 h0 _x29 t h1 h7
  have h16 : ¬ p true 3 5 := fun t => c43 h h14 h0 _x29 t h11 h7
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11630 h t h12 _x14 _x1 _x15 _x12 h3 _x3 h4 h6 h8)
  have h18 : ¬ p false 1 3 := fun t => c558 h h10 _x3 t h17 h3 h4
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c1182 h _x1 h18 h12 t _x12 h6 _x14 _x15)
  have h20 : ¬ p false 3 4 := fun t => c568 h h10 _x3 t h3 h17 h19
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c16 h h20 t)
  have h22 : ¬ p true 1 5 := fun t => c59 h h14 h0 t h11 h2 h21
  have h23 : ¬ p true 1 6 := fun t => c179 h h14 h0 t h1 h2 h21
  exact c1899 h h9 h22 h16 _x40 _x27 h23 h15 _x41
theorem c11632 (_x9 : p false 1 4) (_x25 : ¬ p true 0 4) (_x14 : p false 2 5) (_x22 : p true 0 1) (_x20 : p false 4 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x17 : p false 3 5) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p false 3 4 := fun t => c646 h h0 _x2 _x14 _x17 t _x20
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p false 3 6 := fun t => c652 h _x3 _x2 _x14 h3 _x20 t
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p false 2 6 := fun t => c664 h _x3 _x2 t _x20 h3 _x17
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : ¬ p false 1 6 := fun t => c454 h h0 _x2 _x14 h3 _x9 t
  have h9 : ¬ p false 1 5 := fun t => c570 h h0 _x3 _x17 t _x9 _x20
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h12 : ¬ p true 0 3 := fun t => c181 h t _x22 h10 h7 _x34 h2
  have h13 : ¬ p true 0 2 := fun t => c185 h t _x22 h10 h5 h2 _x34
  have h14 : ¬ p true 2 5 := fun t => c853 h h10 h11 t _x34 h2 h5
  have h15 : ¬ p true 3 5 := fun t => c857 h h10 h11 t h2 _x34 h7
  have h16 : ¬ p true 5 6 := fun t => c757 h h11 _x28 _x34 h2 h5 t
  exact c1087 h h13 h12 _x25 _x27 h14 h15 _x40 h16
theorem c11633 (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x30 : p true 1 4) (_x25 : ¬ p true 0 4) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x20 : p false 4 6) (_x3 : p false 0 3) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : ¬ p true 5 6 := fun t => c825 h _x30 _x29 _x39 t _x35 h2
  have h4 : ¬ p true 1 5 := fun t => c841 h t _x30 _x37 _x39 _x36 _x35
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c1088 h _x23 _x24 _x25 _x27 h4 t _x40 h3)
  have h7 : ¬ p false 1 6 := fun t => c572 h h0 _x3 h1 h5 t _x20
  have h8 : ¬ p true 1 6 := fun t => c839 h t _x30 _x37 h6 _x35 _x36
  exact c11 h h7 h8
theorem c11634 (_x31 : ¬ p true 1 5) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x30 : p true 1 4) (_x25 : ¬ p true 0 4) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c1089 h _x23 _x24 _x25 _x27 _x31 _x35 _x40 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c1091 h _x23 _x24 _x25 _x27 _x31 _x35 t _x40)
  exact c827 h _x32 _x30 _x34 _x33 h1 h0
theorem c11635 (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x30 : p true 1 4) (_x25 : ¬ p true 0 4) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x33 : p true 2 3) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c11634 h t _x32 _x35 _x23 _x24 _x30 _x25 _x33 _x40 _x34 _x27)
  have h1 : ¬ p true 3 5 := fun t => c857 h _x32 h0 t _x37 _x34 _x36
  have h2 : ¬ p true 5 6 := fun t => c757 h h0 _x28 _x34 _x37 _x39 t
  exact c3787 h _x40 h1 _x28 _x37 _x34 _x36 _x30 _x39 _x33 _x32 h2 _x35
theorem c11636 (_x1 : ¬ p false 0 1) (_x41 : ¬ p true 4 6) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c11622 h t _x7 _x40 _x27 _x29)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : ¬ p false 2 6 := fun t => c664 h h2 h3 t h4 h0 h1
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p false 2 3 := fun t => c626 h h7 h3 t h1 h0 h4
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c11631 h t _x1 h5 h8 _x41 h2 _x40 _x27 _x29)
  have h14 : ¬ p false 3 6 := fun t => c652 h h2 h3 h13 h0 h4 t
  have h15 : ¬ p false 3 4 := fun t => c646 h h7 h3 h13 h1 t h4
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h18 : ¬ p true 0 4 := fun t => c163 h t h12 _x29 h16 h6 h11
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h20 : ¬ p false 1 4 := fun t => c11632 h t h18 h13 h12 h4 h2 h3 h10 _x40 h1 h11 _x27
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h22 : ¬ p true 0 3 := fun t => c169 h t h12 h21 h11 h6 h16
  have h23 : ¬ p true 0 2 := fun t => c173 h t h12 h21 h17 h16 h6
  have h24 : ¬ p true 2 5 := fun t => c11633 h t h23 h22 h21 h18 h17 h16 h6 h4 h2 _x40 _x27 _x29
  have h25 : ¬ p true 1 6 := fun t => c11635 h t h24 h23 h22 h21 h18 h17 h16 h6 h9 h10 _x40 h11 _x27
  have h26 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h25)
  have h27 : ¬ p false 1 5 := fun t => c572 h h19 h2 h1 t h26 h4
  have h28 : p true 1 5 := Classical.byContradiction (fun t => c10 h h27 t)
  have h29 : ¬ p true 5 6 := fun t => c757 h h28 h10 h11 h17 h16 t
  have h30 : ¬ p true 3 5 := fun t => c833 h h28 h21 h11 h6 h16 t
  exact c1087 h h23 h22 h18 _x27 h24 h30 _x40 h29
theorem c11637 (_x9 : p false 1 4) (_x35 : p true 2 5) (_x1 : p false 0 1) (_x36 : p true 2 6) (_x33 : p true 2 3) (_x41 : ¬ p true 4 6) (_x3 : p false 0 3) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : ¬ p false 1 6 := fun t => c544 h _x3 _x1 t h2 h1 h0
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p false 3 6 := fun t => c518 h h6 _x1 _x9 h1 h0 t
  have h8 : ¬ p false 5 6 := fun t => c524 h _x3 _x1 _x9 h2 t h0
  have h9 : ¬ p false 1 5 := fun t => c570 h h6 _x3 h0 t _x9 h2
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h13 : ¬ p true 1 4 := fun t => c825 h t _x29 h10 h11 _x35 h5
  exact c3142 h h13 _x33 h4 _x40 h11 h12 h10 _x36 _x41 _x35 _x29
theorem c11638 (_x14 : ¬ p false 2 5) (_x25 : p true 0 4) (_x1 : p false 0 1) (_x15 : ¬ p false 2 6) (_x12 : ¬ p false 2 3) (_x41 : ¬ p true 4 6) (_x3 : p false 0 3) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : ¬ p false 1 6 := fun t => c544 h _x3 _x1 t h2 h1 h0
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p false 1 3 := fun t => c506 h h5 _x1 t h0 h1 h2
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : ¬ p false 1 4 := fun t => c11637 h t h11 _x1 h7 h8 _x41 _x3 _x40 _x27 _x29
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c1162 h h6 h12 t h3 _x12 h9 _x14 _x15)
  have h15 : ¬ p false 3 6 := fun t => c532 h _x3 _x1 h14 h1 h2 t
  have h16 : ¬ p false 3 4 := fun t => c526 h h5 _x1 h14 h0 t h2
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h19 : ¬ p true 0 1 := fun t => c163 h _x25 t _x29 h17 h7 h10
  have h20 : ¬ p true 0 2 := fun t => c209 h _x25 t h8 h17 h4 h13
  have h21 : ¬ p true 1 5 := fun t => c841 h t h13 h18 h17 h7 h11
  have h22 : ¬ p true 3 5 := fun t => c831 h h4 h13 h10 h11 t h17
  have h23 : ¬ p true 5 6 := fun t => c825 h h13 _x29 h17 t h11 h10
  exact c3581 h _x27 h20 h19 _x40 h4 h13 h21 h8 h23 h22 h7
theorem c11639 (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 1 5 := fun t => c841 h t _x30 _x37 _x39 _x36 _x35
  have h2 : ¬ p true 3 5 := fun t => c831 h _x32 _x30 h0 _x35 t _x39
  have h3 : ¬ p true 5 6 := fun t => c825 h _x30 _x29 _x39 t _x35 h0
  exact c3581 h _x27 _x23 _x22 _x40 _x32 _x30 h1 _x33 h3 h2 _x36
theorem c11640 (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x24 : ¬ p true 0 3) (_x32 : p true 1 6) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c1106 h _x22 _x23 _x24 _x27 _x31 _x35 t _x40)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c3833 h _x23 _x22 _x24 h0 _x40 _x31 _x39 _x29 t _x35 _x28)
  exact c755 h _x32 _x28 h0 _x37 h1 h2
theorem c11641 (_x41 : ¬ p true 4 6) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c11622 h t _x7 _x40 _x27 _x29)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h8 : ¬ p false 2 3 := fun t => c626 h h6 h1 t h4 h3 h7
  have h9 : ¬ p false 2 6 := fun t => c664 h h0 h1 t h7 h3 h4
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c11636 h t _x41 _x7 _x40 _x27 _x29)
  have h13 : ¬ p false 0 4 := fun t => c4853 h h5 t h0 h1 h12
  have h14 : ¬ p false 1 6 := fun t => c544 h h0 h12 t h7 h3 h4
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h17 : ¬ p true 0 3 := fun t => c233 h h15 t _x29 h16 h11 h5
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c11638 h t h15 h12 h9 h8 _x41 h0 _x40 _x27 _x29)
  have h19 : ¬ p false 3 6 := fun t => c652 h h0 h1 h18 h3 h7 t
  have h20 : ¬ p false 3 4 := fun t => c646 h h6 h1 h18 h4 t h7
  have h21 : ¬ p false 1 4 := fun t => c11597 h t h18 h7 h12 h1 h3 _x27 _x29
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c16 h h20 t)
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h21 t)
  have h25 : ¬ p true 0 1 := fun t => c163 h h15 t _x29 h22 h11 h5
  have h26 : ¬ p true 0 2 := fun t => c209 h h15 t h10 h22 h16 h24
  have h27 : ¬ p true 2 5 := fun t => c11639 h t h26 h25 h24 h23 h22 h16 h11 h10 _x40 _x27 _x29
  have h28 : p true 1 5 := Classical.byContradiction (fun t => c11640 h t h27 h26 h25 h23 h22 h17 h16 h2 _x40 _x27 _x29)
  have h29 : ¬ p true 3 5 := fun t => c857 h h16 h28 t h23 h5 h11
  have h30 : ¬ p true 5 6 := fun t => c757 h h28 h2 h5 h23 h22 t
  exact c3787 h _x40 h29 h2 h23 h5 h11 h24 h22 h10 h16 h30 h27
theorem c11642 (_x18 : p false 3 6) (_x11 : ¬ p false 1 6) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 0 4 := fun t => c660 h t _x2 _x15 _x18 _x17 _x19
  have h1 : ¬ p false 3 4 := fun t => c658 h _x5 _x2 _x15 _x18 t _x19
  exact c11586 h _x11 _x20 h0 _x15 h1 _x18 _x1 _x2 _x7 _x13 _x5
theorem c11643 (_x4 : p false 0 4) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x11 : ¬ p false 1 6) (_x9 : p false 1 4) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 2 3 := fun t => c724 h _x6 _x4 _x19 _x17 t _x15
  have h1 : ¬ p false 5 6 := fun t => c464 h _x4 _x2 _x15 t _x10 _x9
  exact c1562 h _x7 h0 _x13 _x14 _x11 _x18 _x20 h1
theorem c11644 (_x9 : p false 1 4) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h1 : ¬ p false 4 6 := fun t => c664 h _x3 _x2 _x15 t _x19 h0
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 1 6 := fun t => c574 h h7 _x3 h0 _x19 _x9 t
  have h11 : ¬ p false 3 6 := fun t => c11642 h t h10 h1 _x15 _x1 _x2 _x7 _x19 h0 h5 h9
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 1 5 := fun t => c823 h t _x29 h12 _x41 h6 h2
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h15 : ¬ p false 0 4 := fun t => c11643 h t h14 h11 h10 _x9 h1 _x15 _x14 _x2 _x7 _x19 h0 h5 h7
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h17 : ¬ p true 2 3 := fun t => c145 h h16 h3 h4 t h12 _x41
  have h18 : ¬ p true 5 6 := fun t => c389 h h16 h3 h4 h2 t _x41
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  exact c8740 h h7 _x15 h0 _x9 _x2 _x7 h20 h19 h14
theorem c11645 (_x18 : p false 3 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 4 6 := fun t => c664 h _x3 _x2 _x15 t _x19 _x17
  have h1 : ¬ p false 0 4 := fun t => c660 h t _x2 _x15 _x18 _x17 _x19
  have h2 : ¬ p false 3 4 := fun t => c658 h _x5 _x2 _x15 _x18 t _x19
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11642 h _x18 t h0 _x15 _x1 _x2 _x7 _x19 _x17 _x13 _x5)
  have h4 : ¬ p false 1 3 := fun t => c338 h _x5 _x2 _x15 h3 t _x17
  have h5 : ¬ p false 1 5 := fun t => c340 h _x3 _x2 _x15 h3 t _x17
  exact c1285 h _x1 _x7 h4 h5 h1 _x13 h2 h0
theorem c11646 (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c11641 h t _x7 _x40 _x27 _x29)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c11622 h t _x7 _x40 _x27 _x29)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h8 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 4 6 := fun t => c664 h h3 h4 _x15 t h6 h7
  have h14 : ¬ p false 1 4 := fun t => c11644 h t _x15 _x14 _x1 h2 h3 h4 _x7 h6 _x27 _x29
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : ¬ p false 3 6 := fun t => c11645 h t _x15 _x1 h3 h4 _x7 h6 h7 h8 h12
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h18 : ¬ p true 0 3 := fun t => c149 h t h1 h5 h9 h2 h17
  have h19 : ¬ p true 0 2 := fun t => c165 h t h1 _x29 h17 h2 h9
  have h20 : ¬ p true 3 5 := fun t => c769 h h15 h5 h0 t h17 h2
  have h21 : ¬ p true 1 5 := fun t => c823 h t _x29 h17 h2 h9 h0
  have h22 : ¬ p true 5 6 := fun t => c825 h h15 _x29 h17 t h0 h9
  have h23 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h21)
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h22)
  have h25 : p true 0 4 := Classical.byContradiction (fun t => c1088 h h19 h18 t _x27 h21 h20 _x40 h22)
  have h26 : ¬ p false 1 6 := fun t => c340 h h3 h4 _x15 t h23 h7
  have h27 : ¬ p false 3 4 := fun t => c668 h h3 h4 _x15 h24 h6 t
  have h28 : ¬ p false 1 3 := fun t => c344 h h3 h4 _x15 h24 h23 t
  have h29 : ¬ p true 2 3 := fun t => c145 h h25 h1 h5 t h17 h2
  have h30 : p false 0 4 := Classical.byContradiction (fun t => c1280 h _x1 _x7 h28 h26 t h8 h27 h13)
  have h31 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h29)
  exact c724 h h10 h30 h6 h7 h31 _x15
theorem c11647 (_x20 : p false 4 6) (_x9 : p false 1 4) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c626 h _x6 _x2 t _x17 _x19 _x20
  exact c11627 h _x9 _x14 _x1 _x15 h0 _x20 _x3 _x19 _x17 _x13 _x6 _x5
theorem c11648 (_x12 : ¬ p false 2 3) (_x8 : ¬ p false 1 3) (_x11 : ¬ p false 1 6) (_x9 : p false 1 4) (_x18 : p false 3 6) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c1172 h _x1 _x8 t _x11 _x12 h3 _x14 _x15)
  have h7 : ¬ p true 0 4 := fun t => c157 h t h1 _x29 h5 h0 _x41
  have h8 : ¬ p false 0 4 := fun t => c590 h h4 t _x9 h6 h2 _x18
  exact c4 h h8 h7
theorem c11649 (_x25 : ¬ p true 0 4) (_x12 : p false 2 3) (_x9 : p false 1 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p false 1 5 := fun t => c88 h h4 _x2 _x12 h1 t _x9
  have h6 : ¬ p false 5 6 := fun t => c632 h h4 _x2 _x12 h0 t _x19
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h9 : ¬ p true 3 4 := fun t => c809 h h7 _x29 t _x41 _x36 _x35
  have h10 : ¬ p true 0 2 := fun t => c417 h t _x22 h7 h8 _x41 h2
  have h11 : ¬ p true 2 3 := fun t => c793 h h7 _x29 t h2 _x41 h8
  exact c987 h h10 _x25 h3 _x27 h11 h9 _x38 _x39
theorem c11650 (_x9 : p false 1 4) (_x39 : ¬ p true 3 6) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : ¬ p true 3 5 := fun t => c3124 h t h0 h4 h5 _x19 _x41 h3 _x29 h2 _x3
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h10 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p false 1 6 := fun t => c574 h h11 _x3 h9 _x19 _x9 t
  have h13 : ¬ p false 1 3 := fun t => c618 h h11 h2 _x19 _x9 t h5
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c11648 h t h13 h12 _x9 h5 _x15 _x14 _x1 _x41 _x27 _x29)
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c11649 h t h14 _x9 h6 _x39 h4 h3 h7 _x41 _x2 _x19 _x27 _x29)
  have h16 : ¬ p true 5 6 := fun t => c389 h h15 h7 h8 h3 t _x41
  have h17 : ¬ p true 1 5 := fun t => c409 h h15 h7 t h3 h4 _x41
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c11224 h h5 h18 h12 t h13 _x19 _x2 h14 _x1 _x7 h10 h2)
  exact c562 h h11 _x3 h20 _x9 h19 h18
theorem c11651 (_x12 : ¬ p false 2 3) (_x9 : ¬ p false 1 4) (_x18 : p false 3 6) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : ¬ p true 0 4 := fun t => c157 h t h3 _x29 h6 h1 _x41
  have h8 : ¬ p true 5 6 := fun t => c797 h h0 _x29 h6 h2 t _x41
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11574 h t _x18 _x15 h9 _x12 _x9 _x14 _x1 _x19 h4 h5)
  exact c7458 h h9 _x14 _x3 h11 _x15 _x2 _x19 h10 _x18 h4 _x9
theorem c11652 (_x25 : ¬ p true 0 4) (_x12 : p false 2 3) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 5 6 := fun t => c632 h h2 _x2 _x12 h0 t _x19
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p true 0 2 := fun t => c405 h t _x22 _x30 _x41 h4 _x35
  have h6 : ¬ p true 3 4 := fun t => c777 h _x29 _x28 _x35 h4 _x41 t
  have h7 : ¬ p true 2 3 := fun t => c797 h _x30 _x29 t _x35 h4 _x41
  exact c987 h h5 _x25 h1 _x27 h7 h6 _x38 _x39
theorem c11653 (_x39 : ¬ p true 3 6) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : ¬ p true 3 5 := fun t => c3124 h t h5 h0 h9 _x19 _x41 h1 _x29 h8 _x3
  have h11 : ¬ p false 1 4 := fun t => c11650 h t _x39 _x15 _x14 _x1 _x41 _x3 _x2 _x7 _x19 _x27 _x29
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c11651 h t h11 h9 _x15 _x14 _x1 _x41 _x3 _x2 _x19 _x27 _x29)
  have h14 : ¬ p false 4 6 := fun t => c630 h h8 _x2 h13 h9 t _x19
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c11652 h t h13 h12 h10 _x39 h1 h2 _x41 _x2 h3 _x19 _x27 _x29)
  have h16 : ¬ p true 5 6 := fun t => c389 h h15 h2 h3 h1 t _x41
  have h17 : ¬ p true 1 5 := fun t => c409 h h15 h2 t h1 h0 _x41
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h20 : ¬ p false 0 4 := fun t => c632 h t _x2 h13 h9 h18 _x19
  have h21 : ¬ p false 3 4 := fun t => c622 h h6 _x2 h13 t _x19 h18
  have h22 : ¬ p false 1 3 := fun t => c322 h h6 _x2 h13 t h19 h18
  exact c7406 h h13 h22 h21 _x2 h14 h8 h20 h19 h18 h9 h4 h6
theorem c11654 (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 6 := fun t => c11646 h t _x14 _x1 _x7 _x40 _x27 _x29
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c11622 h t _x7 _x40 _x27 _x29)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c11641 h t _x7 _x40 _x27 _x29)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c11653 h t h0 _x14 _x1 h7 h6 h5 _x7 h4 _x27 _x29)
  have h9 : ¬ p true 0 4 := fun t => c163 h t h3 _x29 h8 h1 h2
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : ¬ p true 1 5 := fun t => c823 h t _x29 h8 h7 h2 h11
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h14 : ¬ p true 0 2 := fun t => c165 h t h3 _x29 h8 h7 h2
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h16 : ¬ p true 0 3 := fun t => c149 h t h3 h15 h2 h7 h8
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h18 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h20 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  have h22 : ¬ p false 1 6 := fun t => c574 h h19 h6 h17 h4 _x9 t
  have h23 : ¬ p false 4 6 := fun t => c11647 h t _x9 h0 _x14 _x1 h6 h5 h4 h17 h18 h19 h21
  have h24 : ¬ p false 3 6 := fun t => c590 h h19 h10 _x9 h13 h17 t
  have h25 : ¬ p false 2 3 := fun t => c88 h h10 h5 t h17 h13 _x9
  have h26 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  have h27 : p false 5 6 := Classical.byContradiction (fun t => c1562 h _x7 h25 h18 _x14 h22 h24 h23 t)
  have h28 : ¬ p true 3 5 := fun t => c811 h h26 _x29 t h11 h2 h7
  have h29 : ¬ p false 3 4 := fun t => c562 h h19 h6 t _x9 h13 h27
  have h30 : p true 5 6 := Classical.byContradiction (fun t => c1088 h h14 h16 h9 _x27 h12 h28 _x40 t)
  have h31 : p true 3 4 := Classical.byContradiction (fun t => c16 h h29 t)
  exact c777 h _x29 h15 h11 h30 h7 h31
theorem c11655 (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c11641 h t _x7 _x40 _x27 _x29)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c11622 h t _x7 _x40 _x27 _x29)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p false 2 6 := fun t => c11646 h t _x14 _x1 _x7 _x40 _x27 _x29
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c11653 h t h8 _x14 _x1 h1 h2 h3 _x7 h5 _x27 _x29)
  have h11 : ¬ p true 0 3 := fun t => c149 h t h0 h4 h6 h1 h10
  have h12 : ¬ p true 0 2 := fun t => c165 h t h0 _x29 h10 h1 h6
  have h13 : ¬ p true 1 5 := fun t => c823 h t _x29 h10 h1 h6 h7
  have h14 : ¬ p true 0 4 := fun t => c163 h t h0 _x29 h10 h9 h6
  have h15 : ¬ p false 1 4 := fun t => c11654 h t _x14 _x1 _x7 _x40 _x27 _x29
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : ¬ p true 3 5 := fun t => c813 h h16 _x29 t h7 h9 h1
  have h18 : ¬ p true 5 6 := fun t => c825 h h16 _x29 h10 t h7 h6
  exact c1088 h h12 h11 h14 _x27 h13 h17 _x40 h18
theorem c11656 (_x9 : p false 1 4) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c11641 h t _x7 _x40 _x27 _x29)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c11622 h t _x7 _x40 _x27 _x29)
  have h10 : ¬ p false 3 6 := fun t => c11645 h t _x15 _x1 h9 h8 _x7 h7 h6 h5 h4
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p true 0 2 := fun t => c165 h t h2 _x29 h11 h1 h0
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : ¬ p true 0 3 := fun t => c149 h t h2 h13 h0 h1 h11
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c11655 h t _x1 _x7 _x40 _x27 _x29)
  have h17 : ¬ p false 3 4 := fun t => c686 h h15 h9 t h7 h16 _x15
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h19 : ¬ p false 4 6 := fun t => c664 h h9 h8 _x15 t h7 h6
  have h20 : ¬ p false 1 6 := fun t => c454 h h15 h8 h16 h7 _x9 t
  have h21 : ¬ p false 1 3 := fun t => c104 h h9 h8 h16 h7 _x9 t
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h23 : p false 0 4 := Classical.byContradiction (fun t => c1280 h _x1 _x7 h21 h20 t h5 h17 h19)
  have h24 : ¬ p false 2 3 := fun t => c724 h h15 h23 h7 h6 t _x15
  have h25 : ¬ p false 1 5 := fun t => c470 h h15 h23 _x9 t h16 _x15
  have h26 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  have h27 : p true 1 5 := Classical.byContradiction (fun t => c10 h h25 t)
  have h28 : ¬ p true 0 4 := fun t => c183 h t h2 h22 h11 h26 h0
  have h29 : ¬ p true 2 5 := fun t => c823 h h27 _x29 h11 h1 h0 t
  have h30 : ¬ p true 3 5 := fun t => c763 h h27 h13 h0 h1 h11 t
  have h31 : ¬ p true 5 6 := fun t => c745 h h27 h13 h26 h18 h1 t
  exact c1087 h h12 h14 h28 _x27 h29 h30 _x40 h31
theorem c11657 (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x30 : p true 1 4) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c11641 h t _x7 _x40 _x27 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : ¬ p true 5 6 := fun t => c777 h _x29 h1 _x35 t h0 _x37
  have h4 : ¬ p true 1 5 := fun t => c823 h t _x29 _x39 h0 h2 _x35
  have h5 : ¬ p true 3 5 := fun t => c769 h _x30 h1 _x35 t _x39 h0
  exact c1088 h _x23 _x24 _x25 _x27 h4 h5 _x40 h3
theorem c11658 (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x25 : ¬ p true 0 4) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c1087 h _x23 _x24 _x25 _x27 _x35 t _x40 _x42)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c1089 h _x23 _x24 _x25 _x27 t _x35 _x40 _x42)
  exact c763 h h1 _x28 _x34 _x41 _x39 h0
theorem c11659 (_x25 : ¬ p true 0 4) (_x30 : p true 1 4) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c11641 h t _x7 _x40 _x27 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : ¬ p true 2 5 := fun t => c11657 h t _x25 _x30 _x23 _x24 _x39 _x37 _x7 _x40 _x27 _x29
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c11658 h t h3 _x25 _x23 _x24 _x39 h0 h1 _x40 h2 _x27)
  have h5 : ¬ p true 3 5 := fun t => c765 h _x29 h1 h2 h0 h4 t
  have h6 : ¬ p true 1 5 := fun t => c757 h t h1 h2 _x37 _x39 h4
  exact c1091 h _x23 _x24 _x25 _x27 h6 h3 h5 _x40
theorem c11660 (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c11655 h t _x1 _x7 _x40 _x27 _x29)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c11641 h t _x7 _x40 _x27 _x29)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c11622 h t _x7 _x40 _x27 _x29)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h8 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 3 4 := fun t => c686 h h10 h3 t h6 h0 _x15
  have h14 : ¬ p false 4 6 := fun t => c664 h h3 h4 _x15 t h6 h7
  have h15 : ¬ p false 3 6 := fun t => c11645 h t _x15 _x1 h3 h4 _x7 h6 h7 h8 h12
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h18 : ¬ p true 0 3 := fun t => c149 h t h1 h5 h9 h2 h17
  have h19 : ¬ p true 0 2 := fun t => c165 h t h1 _x29 h17 h2 h9
  have h20 : ¬ p false 1 4 := fun t => c11656 h t _x15 _x1 _x7 _x40 _x27 _x29
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c11659 h t h21 h19 h18 h17 h16 _x7 _x40 _x27 _x29)
  have h23 : ¬ p true 2 3 := fun t => c145 h h22 h1 h5 t h17 h2
  have h24 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h23)
  have h25 : ¬ p false 0 4 := fun t => c724 h h10 t h6 h7 h24 _x15
  have h26 : ¬ p false 1 5 := fun t => c11529 h t h14 h24 h25 _x15 h13 h3 _x1 h0 _x7 h8 h10
  have h27 : p false 1 3 := Classical.byContradiction (fun t => c1285 h _x1 _x7 t h26 h25 h8 h13 h14)
  have h28 : p false 1 6 := Classical.byContradiction (fun t => c1275 h _x1 _x7 h26 t h25 h8 h13 h14)
  exact c334 h h10 h4 h0 h7 h27 h28
theorem c11661 (_x18 : p false 3 6) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c11655 h t _x1 _x7 _x40 _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 1 6 := fun t => c454 h h3 h0 h2 h1 _x9 t
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c11622 h t _x7 _x40 _x27 _x29)
  have h7 : ¬ p false 1 3 := fun t => c104 h h6 h0 h2 h1 _x9 t
  have h8 : ¬ p false 2 6 := fun t => c11660 h t _x1 _x7 _x40 _x27 _x29
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c11641 h t _x7 _x40 _x27 _x29)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h14 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h16 : ¬ p false 3 4 := fun t => c650 h h3 h0 h2 h1 t _x18
  have h17 : ¬ p false 4 6 := fun t => c652 h h6 h0 h2 h1 t _x18
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c1280 h _x1 _x7 h7 h4 t h14 h16 h17)
  have h20 : ¬ p true 0 3 := fun t => c153 h t h10 h12 h9 h11 h18
  have h21 : ¬ p true 0 2 := fun t => c161 h t h10 _x29 h18 h11 h9
  have h22 : ¬ p false 2 3 := fun t => c722 h h3 h19 h1 h2 t _x18
  have h23 : ¬ p false 1 5 := fun t => c590 h h3 h19 _x9 t h13 _x18
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h25 : p true 1 5 := Classical.byContradiction (fun t => c10 h h23 t)
  have h26 : ¬ p true 0 4 := fun t => c157 h t h10 _x29 h24 h9 h11
  have h27 : ¬ p true 2 5 := fun t => c809 h h25 _x29 h18 h11 h9 t
  have h28 : ¬ p true 3 5 := fun t => c857 h h5 h25 t h18 h15 h9
  have h29 : ¬ p true 5 6 := fun t => c745 h h25 h12 h24 h18 h11 t
  exact c1087 h h21 h20 h26 _x27 h27 h28 _x40 h29
theorem c11662 (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x39 : p true 3 6) (_x9 : p false 1 4) (_x14 : p false 2 5) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 1 6 := fun t => c454 h h2 h0 _x14 h1 _x9 t
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c11641 h t _x7 _x40 _x27 _x29)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c11622 h t _x7 _x40 _x27 _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : ¬ p true 1 5 := fun t => c823 h t _x29 _x39 h5 h8 _x35
  have h10 : ¬ p true 3 5 := fun t => c811 h h4 _x29 t _x35 h8 h5
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c1088 h _x23 _x24 _x25 _x27 h9 h10 _x40 t)
  have h13 : ¬ p false 3 4 := fun t => c100 h h6 h0 _x14 h11 _x9 t
  have h14 : ¬ p true 3 4 := fun t => c777 h _x29 h7 _x35 h12 h5 t
  exact c16 h h13 h14
theorem c11663 (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 6 := fun t => c11660 h t _x1 _x7 _x40 _x27 _x29
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c11655 h t _x1 _x7 _x40 _x27 _x29)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c11641 h t _x7 _x40 _x27 _x29)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c11622 h t _x7 _x40 _x27 _x29)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p false 1 3 := fun t => c104 h h5 h6 h2 h8 _x9 t
  have h13 : ¬ p false 3 6 := fun t => c11661 h t _x9 _x1 _x7 _x40 _x27 _x29
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : ¬ p true 0 3 := fun t => c149 h t h3 h7 h10 h4 h14
  have h16 : ¬ p true 0 2 := fun t => c165 h t h3 _x29 h14 h4 h10
  have h17 : ¬ p true 0 4 := fun t => c163 h t h3 _x29 h14 h1 h10
  have h18 : ¬ p false 4 6 := fun t => c11632 h _x9 h17 h2 h3 t h5 h6 h7 _x40 h9 h10 _x27
  have h19 : ¬ p true 2 5 := fun t => c11662 h t h17 h16 h15 h14 _x9 h2 _x7 _x40 _x27 _x29
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c11658 h t h19 h17 h16 h15 h14 h4 h7 _x40 h10 _x27)
  have h21 : ¬ p true 3 5 := fun t => c765 h _x29 h7 h10 h4 h20 t
  have h22 : p true 1 5 := Classical.byContradiction (fun t => c7096 h h19 t h21 h14 h6 _x9 h4 _x40 h11 h5)
  have h23 : ¬ p true 3 4 := fun t => c757 h h22 h7 h10 t h14 h20
  have h24 : ¬ p true 2 3 := fun t => c793 h h22 _x29 t h10 h4 h20
  have h25 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h23)
  have h26 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h24)
  have h27 : ¬ p false 5 6 := fun t => c622 h h11 h6 h26 h25 h8 t
  have h28 : ¬ p false 1 5 := fun t => c100 h h5 h6 h2 t _x9 h25
  exact c1377 h _x1 _x7 h12 h28 h0 h13 h18 h27
theorem c11664 (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x37 : p true 3 4) (_x18 : p false 3 6) (_x36 : p true 2 6) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c11641 h t _x7 _x40 _x27 _x29)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c11622 h t _x7 _x40 _x27 _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p true 1 5 := fun t => c809 h t _x29 _x37 h0 _x36 _x35
  have h8 : ¬ p true 3 5 := fun t => c3124 h t h4 _x36 _x18 h3 h0 _x35 _x29 h6 h1
  have h9 : ¬ p true 5 6 := fun t => c777 h _x29 h2 _x35 t h0 _x37
  exact c1088 h _x23 _x24 _x25 _x27 h7 h8 _x40 h9
theorem c11665 (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x25 : ¬ p true 0 4) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c1087 h _x23 _x24 _x25 _x27 _x35 t _x40 _x42)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c1089 h _x23 _x24 _x25 _x27 t _x35 _x40 _x42)
  exact c783 h h1 _x28 _x36 _x41 _x37 h0
theorem c11666 (_x25 : ¬ p true 0 4) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x37 : p true 3 4) (_x18 : p false 3 6) (_x36 : p true 2 6) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c11641 h t _x7 _x40 _x27 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : ¬ p true 2 5 := fun t => c11664 h t _x25 _x23 _x24 _x37 _x18 _x36 _x7 _x40 _x27 _x29
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c11665 h t h3 _x25 _x23 _x24 _x37 _x36 h0 h1 _x40 _x27)
  have h5 : ¬ p true 3 5 := fun t => c765 h _x29 h1 h2 h0 h4 t
  have h6 : ¬ p true 1 5 := fun t => c805 h t _x29 _x37 h2 _x36 h4
  exact c1091 h _x23 _x24 _x25 _x27 h6 h3 h5 _x40
theorem c11668 (_x10 : p false 1 5) (_x21 : p false 5 6) (_x4 : ¬ p false 0 4) (_x12 : p false 2 3) (_x20 : ¬ p false 4 6) (_x16 : ¬ p false 3 4) (_x18 : p false 3 6) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c330 h _x6 _x2 _x14 _x10 t _x18
  exact c7406 h _x12 h0 _x16 _x2 _x20 _x5 _x4 _x10 _x21 _x18 _x13 _x6
theorem c11669 (_x21 : p false 5 6) (_x4 : ¬ p false 0 4) (_x12 : p false 2 3) (_x20 : ¬ p false 4 6) (_x16 : ¬ p false 3 4) (_x18 : p false 3 6) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 5 := fun t => c11668 h t _x21 _x4 _x12 _x20 _x16 _x18 _x14 _x2 _x13 _x6 _x5
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c1275 h _x1 _x7 h0 t _x4 _x13 _x16 _x20)
  exact c7403 h h1 _x12 _x20 _x2 _x16 _x3 _x5 _x4 h0 _x14 _x21 _x18 _x13
theorem c11670 (_x18 : p false 3 6) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 6 := fun t => c11660 h t _x1 _x7 _x40 _x27 _x29
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c11655 h t _x1 _x7 _x40 _x27 _x29)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c11641 h t _x7 _x40 _x27 _x29)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c11622 h t _x7 _x40 _x27 _x29)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c650 h h11 h6 h2 h8 t _x18
  have h15 : ¬ p false 4 6 := fun t => c652 h h5 h6 h2 h8 t _x18
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h17 : ¬ p true 0 3 := fun t => c153 h t h3 h7 h1 h4 h16
  have h18 : ¬ p true 0 2 := fun t => c161 h t h3 _x29 h16 h4 h1
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c11666 h t h18 h17 h16 _x18 h1 _x7 _x40 _x27 _x29)
  have h20 : ¬ p true 2 3 := fun t => c157 h h19 h3 _x29 t h1 h4
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h22 : ¬ p false 0 4 := fun t => c722 h h11 t h8 h2 h21 _x18
  have h23 : ¬ p false 5 6 := fun t => c11669 h t h22 h21 h15 h14 _x18 h2 _x1 h5 h6 _x7 h9 h11 h13
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c21 h h23 t)
  have h25 : ¬ p true 1 5 := fun t => c415 h h19 h3 t h24 h1 h10
  have h26 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h25)
  have h27 : ¬ p false 1 6 := fun t => c332 h h5 h6 h2 h26 t _x18
  have h28 : ¬ p false 1 3 := fun t => c330 h h11 h6 h2 h26 t _x18
  exact c1280 h _x1 _x7 h28 h27 h22 h9 h14 h15
theorem c11671 (_x42 : ¬ p true 5 6) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 6 := fun t => c11660 h t _x1 _x7 _x40 _x27 _x29
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p false 3 6 := fun t => c11670 h t _x1 _x7 _x40 _x27 _x29
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p true 0 4 := fun t => c163 h t h3 _x29 h5 h1 h2
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c11641 h t _x7 _x40 _x27 _x29)
  have h8 : ¬ p true 0 2 := fun t => c165 h t h3 _x29 h5 h7 h2
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 0 3 := fun t => c149 h t h3 h9 h2 h7 h5
  have h11 : ¬ p false 1 4 := fun t => c11663 h t _x1 _x7 _x40 _x27 _x29
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c11658 h _x42 t h6 h8 h10 h5 h7 h9 _x40 h2 _x27)
  have h14 : ¬ p true 1 5 := fun t => c823 h t _x29 h5 h7 h2 h13
  have h15 : ¬ p true 3 5 := fun t => c813 h h12 _x29 t h13 h1 h7
  exact c1088 h h8 h10 h6 _x27 h14 h15 _x40 _x42
theorem c11672 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c11641 h t _x7 _x40 _x27 _x29)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c11622 h t _x7 _x40 _x27 _x29)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c11655 h t _x1 _x7 _x40 _x27 _x29)
  have h10 : ¬ p false 2 6 := fun t => c11660 h t _x1 _x7 _x40 _x27 _x29
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p false 1 4 := fun t => c11663 h t _x1 _x7 _x40 _x27 _x29
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : ¬ p false 3 6 := fun t => c11670 h t _x1 _x7 _x40 _x27 _x29
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 0 3 := fun t => c149 h t h8 h3 h6 h0 h15
  have h17 : ¬ p true 0 2 := fun t => c165 h t h8 _x29 h15 h0 h6
  have h18 : ¬ p true 0 4 := fun t => c163 h t h8 _x29 h15 h11 h6
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h20 : ¬ p true 3 4 := fun t => c11659 h h18 h13 h17 h16 h15 t _x7 _x40 _x27 _x29
  have h21 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h20)
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c11671 h t _x1 _x7 _x40 _x27 _x29)
  have h23 : ¬ p true 3 5 := fun t => c765 h _x29 h3 h6 h0 h22 t
  have h24 : ¬ p true 2 5 := fun t => c825 h h13 _x29 h15 h22 t h6
  have h25 : p true 1 5 := Classical.byContradiction (fun t => c1091 h h17 h16 h18 _x27 t h24 h23 _x40)
  have h26 : ¬ p true 2 3 := fun t => c793 h h25 _x29 t h6 h0 h22
  have h27 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h26)
  have h28 : p false 5 6 := Classical.byContradiction (fun t => c8335 h h12 h5 h10 t h27 h1 h14 h21 h4 h2 h9 h19)
  exact c622 h h7 h2 h27 h21 h4 h28
theorem c11673 (_x15 : p false 2 6) (_x22 : p true 0 1) (_x21 : p false 5 6) (_x35 : p true 2 5) (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x5 : p false 0 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : ¬ p false 4 6 := fun t => c664 h _x3 _x2 _x15 t _x19 _x17
  have h2 : ¬ p false 3 4 := fun t => c658 h _x5 _x2 _x15 _x18 t _x19
  have h3 : ¬ p false 1 5 := fun t => c292 h _x2 _x1 t _x17 _x18 _x15
  have h4 : ¬ p false 1 3 := fun t => c280 h _x2 _x1 t _x17 _x21 _x15
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c1265 h _x7 h4 h3 t _x4 _x13 h2 h1)
  have h8 : ¬ p true 2 3 := fun t => c59 h h0 _x22 h6 _x35 t h5
  have h9 : ¬ p false 2 3 := fun t => c298 h _x5 _x1 h7 _x15 t _x17
  exact c12 h h9 h8
theorem c11674 (_x22 : p true 0 1) (_x21 : p false 5 6) (_x35 : p true 2 5) (_x18 : p false 3 6) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p false 0 4 := fun t => c4853 h h0 t _x3 _x2 _x1
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 2 6 := fun t => c11673 h t _x22 _x21 _x35 _x18 h1 _x1 _x3 _x2 _x7 _x19 h3 h4 h6
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p true 2 3 := fun t => c157 h h2 _x22 _x29 t h8 _x41
  have h10 : ¬ p true 1 5 := fun t => c409 h h2 _x22 t _x35 h8 _x41
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  exact c296 h _x2 _x1 h12 _x21 _x18 h11
theorem c11675 (_x15 : p false 2 6) (_x42 : ¬ p true 5 6) (_x35 : p true 2 5) (_x39 : ¬ p true 3 6) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : ¬ p true 0 1 := fun t => c11674 h t h1 _x35 h0 _x1 _x41 _x3 _x2 _x7 _x19 _x27 _x29
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : ¬ p false 0 4 := fun t => c4853 h h3 t _x3 _x2 _x1
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h7 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 4 6 := fun t => c664 h _x3 _x2 _x15 t _x19 h6
  have h11 : ¬ p true 0 3 := fun t => c11608 h h0 _x15 _x35 _x1 t _x2 _x19 _x27 _x29
  have h12 : ¬ p false 3 4 := fun t => c658 h h9 _x2 _x15 h0 t _x19
  have h13 : ¬ p false 1 5 := fun t => c292 h _x2 _x1 t h6 h0 _x15
  have h14 : ¬ p false 1 3 := fun t => c280 h _x2 _x1 t h6 h1 _x15
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c1265 h _x7 h14 h13 t h4 h7 h12 h10)
  have h18 : ¬ p true 2 6 := fun t => c809 h h16 _x29 h15 _x41 t _x35
  have h19 : ¬ p true 0 2 := fun t => c99 h h5 t _x35 h16 _x29 h15
  have h20 : ¬ p false 2 3 := fun t => c298 h h9 _x1 h17 _x15 t h6
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c1155 h h2 h19 h11 h8 t h18 _x39 _x42)
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  exact c851 h h21 h16 _x35 h22 h15 _x41
theorem c11676 (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x14 : ¬ p false 2 5) (_x9 : ¬ p false 1 4) (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 4 6 := fun t => c532 h _x3 _x1 _x10 _x19 t _x18
  have h1 : ¬ p false 3 4 := fun t => c530 h _x6 _x1 _x10 _x19 t _x18
  have h2 : ¬ p false 2 3 := fun t => c296 h _x2 _x1 _x10 _x21 _x18 t
  exact c1465 h _x7 h2 _x14 _x15 _x4 _x9 h1 h0
theorem c11677 (_x42 : ¬ p true 5 6) (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : ¬ p false 1 4 := fun t => c518 h h1 _x1 t _x19 h2 h3
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : ¬ p false 0 4 := fun t => c4853 h h5 t _x3 _x2 _x1
  have h7 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h11 : ¬ p false 2 6 := fun t => c11675 h t _x42 h0 _x39 _x1 _x41 _x3 _x2 _x7 _x19 _x27 _x29
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p false 1 5 := fun t => c11676 h t h11 h10 _x14 h4 h3 h6 _x1 _x3 _x2 _x7 _x19 h1
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h15 : ¬ p true 3 4 := fun t => c809 h h14 _x29 t _x41 h12 h0
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c538 h h9 _x1 t h3 h16 _x19
  have h18 : ¬ p false 2 3 := fun t => c622 h h1 _x2 t h16 _x19 h10
  have h19 : ¬ p false 1 3 := fun t => c502 h h1 _x1 t h16 _x19 h10
  exact c1162 h h19 h4 h13 h17 h18 h7 _x14 h11
theorem c11678 (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : ¬ p false 1 4 := fun t => c518 h h0 _x1 t _x19 h1 h2
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : ¬ p false 0 4 := fun t => c4853 h h5 t _x3 _x2 _x1
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c11677 h t _x14 _x39 _x1 _x41 _x3 _x2 _x7 _x19 _x27 _x29)
  have h12 : ¬ p true 3 5 := fun t => c765 h _x29 h8 h5 _x41 h11 t
  have h13 : ¬ p true 0 1 := fun t => c389 h h7 t h8 h10 h11 _x41
  have h14 : ¬ p true 3 4 := fun t => c777 h _x29 h8 h10 h11 _x41 t
  have h15 : ¬ p true 2 3 := fun t => c797 h h4 _x29 t h10 h11 _x41
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c997 h h13 t h9 _x27 h15 h14 h12 _x39)
  have h18 : ¬ p false 1 5 := fun t => c530 h h0 _x1 t _x19 h16 h2
  have h19 : ¬ p true 1 5 := fun t => c437 h h7 h17 h8 t h11 _x41
  exact c10 h h18 h19
theorem c11679 (_x33 : p true 2 3) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x28 : p true 1 2) (_x42 : ¬ p true 5 6) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x40 : ¬ p true 4 5) (_x41 : p true 4 6) (_x34 : p true 2 4) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c3802 h t _x40 _x28 _x37 _x36 _x33 _x34 _x29 _x32 _x41 _x42 _x35)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c3799 h t _x40 _x28 _x37 _x36 _x33 _x34 _x29 _x32 _x41 _x42 _x35)
  exact c783 h h1 _x28 _x36 _x41 _x37 h0
theorem c11680 (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c11672 h t _x7 _x40 _x27 _x29)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c11622 h t _x7 _x40 _x27 _x29)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c11641 h t _x7 _x40 _x27 _x29)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c11678 h t _x39 h2 h6 h5 h3 _x7 h4 _x27 _x29)
  have h8 : ¬ p false 1 6 := fun t => c304 h h3 h2 t h1 h0 h7
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p false 3 4 := fun t => c650 h h10 h3 h7 h4 t h1
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p false 4 6 := fun t => c652 h h5 h3 h7 h4 t h1
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h15 : ¬ p false 0 4 := fun t => c4853 h h14 t h5 h3 h2
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h17 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h19 : ¬ p false 1 3 := fun t => c284 h h3 h2 t h1 h18 h7
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c1265 h _x7 h19 t h8 h15 h17 h11 h13)
  have h21 : ¬ p false 2 6 := fun t => c292 h h3 h2 h20 h0 h1 t
  have h22 : ¬ p false 2 3 := fun t => c286 h h10 h2 h20 h7 t h1
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c15 h h21 t)
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h25 : ¬ p true 2 5 := fun t => c11613 h t h12 h23 h9 h6 h2 h3 h16 h14 _x29
  exact c11679 h h24 h25 _x29 h9 h16 _x42 h12 h23 _x40 h6 h14
theorem c11681 (_x31 : ¬ p true 1 5) (_x39 : ¬ p true 3 6) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c11622 h t _x7 _x40 _x27 _x29)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c11641 h t _x7 _x40 _x27 _x29)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c11672 h t _x7 _x40 _x27 _x29)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c11678 h t _x39 h7 h6 h5 h2 _x7 h4 _x27 _x29)
  have h9 : ¬ p false 3 4 := fun t => c650 h h1 h2 h8 h4 t h3
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c11680 h t _x39 _x7 _x40 _x27 _x29)
  have h12 : ¬ p true 2 5 := fun t => c777 h _x29 h0 t h11 h6 h10
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h14 : ¬ p true 3 5 := fun t => c765 h _x29 h0 h13 h6 h11 t
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h16 : ¬ p false 1 6 := fun t => c304 h h2 h7 t h3 h15 h8
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h18 : ¬ p false 0 4 := fun t => c4853 h h13 t h5 h2 h7
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h21 : ¬ p false 2 6 := fun t => c292 h h2 h7 h20 h15 h3 t
  have h22 : ¬ p false 2 3 := fun t => c286 h h1 h7 h20 h8 t h3
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c15 h h21 t)
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h25 : p true 0 1 := Classical.byContradiction (fun t => c3892 h t h23 _x31 _x40 h10 _x29 h13 h14 h17 h6 h12 h0)
  exact c157 h h19 h25 _x29 h24 h23 h6
theorem c11682 (_x39 : ¬ p true 3 6) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c11622 h t _x7 _x40 _x27 _x29)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c11672 h t _x7 _x40 _x27 _x29)
  have h4 : ¬ p false 0 4 := fun t => c4853 h h0 t h2 h1 h3
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c11641 h t _x7 _x40 _x27 _x29)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h8 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c11678 h t _x39 h3 h5 h2 h1 _x7 h6 _x27 _x29)
  have h12 : ¬ p false 3 4 := fun t => c650 h h9 h1 h11 h6 t h10
  have h13 : ¬ p false 4 6 := fun t => c652 h h2 h1 h11 h6 t h10
  have h14 : ¬ p false 1 6 := fun t => c304 h h1 h3 t h10 h7 h11
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c11680 h t _x39 _x7 _x40 _x27 _x29)
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c11681 h t _x39 _x7 _x40 _x27 _x29)
  have h18 : ¬ p true 2 6 := fun t => c805 h h17 _x29 h15 h0 t h16
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h20 : ¬ p false 1 3 := fun t => c278 h h9 h3 t h7 h11 h19
  have h21 : ¬ p false 1 5 := fun t => c288 h h2 h3 t h11 h19 h10
  exact c1265 h _x7 h20 h21 h14 h4 h8 h12 h13
theorem c11683 (_x18 : p false 3 6) (_x10 : p false 1 5) (_x14 : ¬ p false 2 5) (_x39 : p true 3 6) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : ¬ p false 0 4 := fun t => c4853 h h1 t _x3 _x2 _x1
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p false 1 4 := fun t => c518 h h4 _x1 t _x19 h3 _x18
  have h6 : ¬ p false 2 6 := fun t => c292 h _x2 _x1 _x10 h3 _x18 t
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h8 : ¬ p false 5 6 := fun t => c11676 h _x10 h6 t _x14 h5 _x18 h2 _x1 _x3 _x2 _x7 _x19 h4
  have h9 : ¬ p true 5 6 := fun t => c825 h h7 _x29 _x39 t h0 h1
  exact c21 h h8 h9
theorem c11684 (_x15 : p false 2 6) (_x42 : ¬ p true 5 6) (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c11641 h t _x7 _x40 _x27 _x29)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c11682 h t _x7 _x40 _x27 _x29)
  have h4 : ¬ p true 1 5 := fun t => c823 h t _x29 h3 h2 h1 _x35
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c11622 h t _x7 _x40 _x27 _x29)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c11672 h t _x7 _x40 _x27 _x29)
  have h9 : ¬ p false 0 4 := fun t => c4853 h h1 t h7 h6 h8
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h15 : ¬ p false 1 6 := fun t => c340 h h7 h6 _x15 t h5 h13
  have h16 : ¬ p false 2 3 := fun t => c290 h h14 h8 h5 h13 t _x15
  have h17 : ¬ p false 1 4 := fun t => c400 h h6 h8 t h12 h0 _x15
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h21 : ¬ p true 3 5 := fun t => c831 h h18 h20 h1 _x35 t h3
  have h22 : ¬ p true 0 1 := fun t => c183 h h10 t h18 h3 h19 h1
  exact c3665 h h22 _x40 h3 h20 h19 h4 h1 h21 h2 h18 _x29 _x42 h11
theorem c11685 (_x42 : ¬ p true 5 6) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c11622 h t _x7 _x40 _x27 _x29)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c11672 h t _x7 _x40 _x27 _x29)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c11682 h t _x7 _x40 _x27 _x29)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c11641 h t _x7 _x40 _x27 _x29)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p true 1 5 := fun t => c823 h t _x29 h4 h6 h5 h7
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c11683 h t h9 _x14 h4 h3 h2 h1 _x7 h0 _x27 _x29
  have h11 : ¬ p false 0 4 := fun t => c4853 h h5 t h2 h1 h3
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : ¬ p true 0 2 := fun t => c193 h h12 t h13 _x29 h4 h6
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h16 : ¬ p false 2 6 := fun t => c11684 h t _x42 h7 _x7 _x40 _x27 _x29
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c5002 h h10 t _x14 h16 h2 h1 h3)
  have h19 : ¬ p true 0 1 := fun t => c163 h h12 t _x29 h4 h17 h5
  have h20 : ¬ p true 0 3 := fun t => c229 h h12 t _x29 h13 h17 h6
  have h21 : ¬ p false 1 6 := fun t => c544 h h2 h3 t h18 h0 h15
  have h22 : p true 3 5 := Classical.byContradiction (fun t => c1103 h h19 h14 h20 _x27 h8 t _x40 _x42)
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  exact c811 h h23 _x29 h22 h7 h5 h6
theorem c11686 (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c11682 h t _x7 _x40 _x27 _x29)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c11672 h t _x7 _x40 _x27 _x29)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c11641 h t _x7 _x40 _x27 _x29)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c11622 h t _x7 _x40 _x27 _x29)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h8 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h14 : ¬ p true 1 5 := fun t => c823 h t _x29 h0 h2 h9 h13
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  have h16 : ¬ p false 3 6 := fun t => c11683 h t h15 _x14 h0 h1 h3 h4 _x7 h6 _x27 _x29
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c11685 h t _x14 _x7 _x40 _x27 _x29)
  have h18 : ¬ p true 3 4 := fun t => c777 h _x29 h5 h13 h17 h2 t
  have h19 : ¬ p true 1 4 := fun t => c825 h t _x29 h0 h17 h13 h9
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h22 : ¬ p false 1 6 := fun t => c616 h h10 h12 h7 h20 h21 t
  have h23 : ¬ p false 2 3 := fun t => c68 h h4 h1 h15 h6 h20 t
  have h24 : ¬ p false 4 6 := fun t => c526 h h10 h1 h15 h7 h20 t
  have h25 : ¬ p false 5 6 := fun t => c514 h h10 h1 h21 h20 h7 t
  exact c1562 h _x7 h23 h8 _x14 h22 h16 h24 h25
theorem c11688 (_x35 : p true 2 5) (_x31 : ¬ p true 1 5) (_x42 : ¬ p true 5 6) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c11641 h t _x7 _x40 _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c11622 h t _x7 _x40 _x27 _x29)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c11672 h t _x7 _x40 _x27 _x29)
  have h5 : ¬ p false 0 4 := fun t => c4853 h h1 t h3 h2 h4
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c11682 h t _x7 _x40 _x27 _x29)
  have h9 : ¬ p true 0 2 := fun t => c193 h h6 t h7 _x29 h8 h0
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : ¬ p false 2 6 := fun t => c11684 h t _x42 _x35 _x7 _x40 _x27 _x29
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : ¬ p true 0 1 := fun t => c163 h h6 t _x29 h8 h14 h1
  have h16 : ¬ p true 0 3 := fun t => c229 h h6 t _x29 h7 h14 h0
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c1103 h h15 h9 h16 _x27 _x31 t _x40 _x42)
  have h18 : ¬ p true 1 6 := fun t => c811 h t _x29 h17 _x35 h1 h0
  have h19 : ¬ p true 1 4 := fun t => c769 h t h7 _x35 h17 h8 h0
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  exact c574 h h12 h3 h11 h10 h21 h20
theorem c11689 (_x15 : p false 2 6) (_x35 : ¬ p true 2 5) (_x31 : ¬ p true 1 5) (_x42 : ¬ p true 5 6) (_x14 : p false 2 5) (_x39 : p true 3 6) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x3 : p false 0 3) (_x28 : p true 1 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 1 4 := fun t => c398 h h3 _x1 t _x19 _x14 _x15
  have h5 : ¬ p false 1 6 := fun t => c300 h _x3 _x1 t _x15 _x14 h1
  have h6 : ¬ p false 2 3 := fun t => c290 h h3 _x1 h0 h1 t _x15
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  exact c3815 h _x31 _x39 h2 h9 h7 _x29 h8 _x41 _x42 _x35 _x28
theorem c11690 (_x31 : ¬ p true 1 5) (_x42 : ¬ p true 5 6) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c11686 h t _x7 _x40 _x27 _x29)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c11641 h t _x7 _x40 _x27 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c11622 h t _x7 _x40 _x27 _x29)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c11672 h t _x7 _x40 _x27 _x29)
  have h6 : ¬ p false 0 4 := fun t => c4853 h h2 t h4 h3 h5
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c11682 h t _x7 _x40 _x27 _x29)
  have h10 : ¬ p true 0 2 := fun t => c193 h h7 t h8 _x29 h9 h1
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h12 : ¬ p true 2 5 := fun t => c11688 h t _x31 _x42 _x7 _x40 _x27 _x29
  have h13 : ¬ p false 2 6 := fun t => c11689 h t h12 _x31 _x42 h0 h9 h5 h1 h4 h8 h11 _x27 _x29
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : ¬ p true 0 1 := fun t => c163 h h7 t _x29 h9 h14 h2
  have h16 : ¬ p true 0 3 := fun t => c229 h h7 t _x29 h8 h14 h1
  exact c1104 h h15 h10 h16 _x27 _x31 h12 _x40 _x42
theorem c11691 (_x15 : p false 2 6) (_x42 : ¬ p true 5 6) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c11641 h t _x7 _x40 _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c11682 h t _x7 _x40 _x27 _x29)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c11690 h t _x42 _x7 _x40 _x27 _x29)
  have h5 : ¬ p true 3 5 := fun t => c763 h h4 h2 h1 h0 h3 t
  have h6 : ¬ p true 2 5 := fun t => c823 h h4 _x29 h3 h0 h1 t
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c11686 h t _x7 _x40 _x27 _x29)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c11622 h t _x7 _x40 _x27 _x29)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c11672 h t _x7 _x40 _x27 _x29)
  have h11 : ¬ p false 0 4 := fun t => c4853 h h1 t h9 h8 h10
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p true 0 2 := fun t => c193 h h12 t h2 _x29 h3 h0
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h16 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h18 : ¬ p false 1 4 := fun t => c398 h h17 h10 t h14 h7 _x15
  have h19 : ¬ p false 1 3 := fun t => c278 h h17 h10 t h15 h7 _x15
  have h20 : ¬ p false 3 4 := fun t => c686 h h17 h9 t h14 h7 _x15
  have h21 : ¬ p false 1 6 := fun t => c300 h h9 h10 t _x15 h7 h15
  have h22 : ¬ p false 4 6 := fun t => c664 h h9 h8 _x15 t h14 h15
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c1265 h _x7 h19 t h21 h11 h16 h20 h22)
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h26 : ¬ p false 2 3 := fun t => c8720 h h14 h10 h17 h6 h5 h9 h23 h8 h2 _x42 t h24 h0 _x29
  have h27 : ¬ p true 0 3 := fun t => c247 h h12 t h3 h25 h2 h1
  have h28 : p true 2 3 := Classical.byContradiction (fun t => c12 h h26 t)
  have h29 : p true 0 1 := Classical.byContradiction (fun t => c1102 h t h13 h27 _x27 h6 h5 _x40 _x42)
  exact c183 h h12 h29 h25 h3 h28 h1
theorem c11692 (_x42 : ¬ p true 5 6) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c11641 h t _x7 _x40 _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c11622 h t _x7 _x40 _x27 _x29)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c11672 h t _x7 _x40 _x27 _x29)
  have h5 : ¬ p false 0 4 := fun t => c4853 h h1 t h3 h2 h4
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c11682 h t _x7 _x40 _x27 _x29)
  have h9 : ¬ p true 0 2 := fun t => c193 h h6 t h7 _x29 h8 h0
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c11690 h t _x42 _x7 _x40 _x27 _x29)
  have h11 : ¬ p true 2 5 := fun t => c823 h h10 _x29 h8 h0 h1 t
  have h12 : ¬ p true 3 5 := fun t => c763 h h10 h7 h1 h0 h8 t
  have h13 : ¬ p false 2 6 := fun t => c11691 h t _x42 _x7 _x40 _x27 _x29
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : ¬ p true 0 1 := fun t => c163 h h6 t _x29 h8 h14 h1
  have h16 : ¬ p true 0 3 := fun t => c229 h h6 t _x29 h7 h14 h0
  exact c1102 h h15 h9 h16 _x27 h11 h12 _x40 _x42
theorem c11693 (_x35 : p true 2 5) (_x42 : p true 5 6) (_x14 : p false 2 5) (_x39 : p true 3 6) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : ¬ p true 3 4 := fun t => c777 h _x29 _x28 _x35 _x42 _x41 t
  have h3 : ¬ p true 1 4 := fun t => c825 h t _x29 _x39 _x42 _x35 h1
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  exact c52 h _x2 _x1 h5 h4 h0 _x14
theorem c11694 (_x15 : p false 2 6) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x14 : p false 2 5) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x25 : p true 0 4) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x17 : p false 3 5) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 1 6 := fun t => c300 h _x3 _x1 t _x15 _x14 _x17
  have h3 : ¬ p false 2 3 := fun t => c290 h h1 _x1 h0 _x17 t _x15
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c3906 h _x23 _x27 t _x31 _x40 _x34 _x39 _x38 h4 _x35 _x28)
  exact c183 h _x25 h6 h4 _x39 h5 _x34
theorem c11695 (_x31 : ¬ p true 1 5) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c11641 h t _x7 _x40 _x27 _x29)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c11672 h t _x7 _x40 _x27 _x29)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c11682 h t _x7 _x40 _x27 _x29)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c11686 h t _x7 _x40 _x27 _x29)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c11692 h t _x7 _x40 _x27 _x29)
  have h7 : ¬ p true 2 5 := fun t => c11693 h t h6 h5 h4 h3 h2 h1 h0 _x27 _x29
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : ¬ p true 3 5 := fun t => c765 h _x29 h0 h8 h2 h6 t
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c11622 h t _x7 _x40 _x27 _x29)
  have h11 : ¬ p false 0 4 := fun t => c4853 h h8 t h10 h1 h3
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p true 0 2 := fun t => c193 h h12 t h0 _x29 h4 h2
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h15 : ¬ p false 2 6 := fun t => c11694 h t _x31 h7 h9 h5 h13 h4 h12 h3 h10 h0 _x40 h14 h8 _x27
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h17 : ¬ p true 0 1 := fun t => c163 h h12 t _x29 h4 h16 h8
  have h18 : ¬ p true 0 3 := fun t => c229 h h12 t _x29 h0 h16 h2
  exact c1106 h h17 h13 h18 _x27 _x31 h7 h9 _x40
theorem c11696 (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c11563 h t _x7 _x40 _x27 _x29)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c11622 h t _x7 _x40 _x27 _x29)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c11641 h t _x7 _x40 _x27 _x29)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c11672 h t _x7 _x40 _x27 _x29)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c11682 h t _x7 _x40 _x27 _x29)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c11686 h t _x7 _x40 _x27 _x29)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c11692 h t _x7 _x40 _x27 _x29)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c11695 h t _x7 _x40 _x27 _x29)
  have h13 : ¬ p true 3 4 := fun t => c757 h h12 h4 h2 t h9 h11
  have h14 : ¬ p true 2 3 := fun t => c793 h h12 _x29 t h2 h7 h11
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h17 : ¬ p false 1 4 := fun t => c52 h h5 h8 t h15 h1 h10
  have h18 : ¬ p false 4 6 := fun t => c646 h h3 h5 h10 h1 h15 t
  have h19 : ¬ p false 3 6 := fun t => c650 h h3 h5 h10 h0 h15 t
  have h20 : ¬ p false 2 6 := fun t => c686 h h3 h6 h15 h0 h10 t
  have h21 : ¬ p false 1 3 := fun t => c40 h h5 h8 t h15 h0 h10
  have h22 : ¬ p false 5 6 := fun t => c622 h h3 h5 h16 h15 h0 t
  have h23 : ¬ p false 1 5 := fun t => c68 h h5 h8 t h0 h15 h16
  exact c1362 h _x7 h21 h17 h23 h20 h19 h18 h22
theorem c11697 (_x15 : p false 2 6) (_x10 : p false 1 5) (_x14 : ¬ p false 2 5) (_x18 : p false 3 6) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 0 2 := fun t => c314 h h2 t h1 _x10 h0 _x18
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p false 1 4 := fun t => c780 h t h1 _x15 _x18 h0 h4
  have h6 : ¬ p false 0 3 := fun t => c362 h h2 t h0 _x10 h1 _x15
  have h7 : ¬ p true 0 3 := fun t => c11473 h _x41 _x18 t _x14 h5 h3 _x40 _x27 _x29
  exact c3 h h6 h7
theorem c11698 (_x10 : p false 1 5) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 0 2 := fun t => c314 h h6 t h3 _x10 h4 h2
  have h10 : ¬ p false 2 3 := fun t => c370 h h6 h8 _x10 h3 t h2
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h12 : ¬ p false 2 6 := fun t => c11697 h t _x10 _x14 h2 _x41 _x40 _x27 _x29
  have h13 : ¬ p false 0 3 := fun t => c11631 h _x14 _x1 h12 h10 _x41 t _x40 _x27 _x29
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c11473 h _x41 h2 h14 _x14 t h9 _x40 _x27 _x29)
  have h16 : ¬ p false 3 4 := fun t => c612 h h6 h8 _x10 h15 t h2
  have h17 : ¬ p false 0 4 := fun t => c590 h h6 t h15 _x10 h4 h2
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c11439 h _x39 _x41 h18 h1 t h14 h11 _x40 _x27 _x29)
  exact c43 h h19 h1 _x29 h20 h0 h5
theorem c11699 (_x24 : p true 0 3) (_x15 : p false 2 6) (_x31 : p true 1 5) (_x14 : ¬ p false 2 5) (_x22 : p true 0 1) (_x18 : p false 3 6) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h3 : ¬ p false 1 4 := fun t => c780 h t h2 _x15 _x18 h1 h0
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p true 3 4 := fun t => c61 h _x24 _x22 _x31 h4 h5 t
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c11473 h _x41 _x18 _x24 _x14 h3 t _x40 _x27 _x29)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  exact c658 h h7 h9 _x15 _x18 h10 h0
theorem c11700 (_x15 : p false 2 6) (_x31 : p true 1 5) (_x14 : ¬ p false 2 5) (_x22 : p true 0 1) (_x18 : p false 3 6) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : ¬ p false 1 4 := fun t => c780 h t h1 _x15 _x18 h3 h2
  have h5 : ¬ p true 0 3 := fun t => c11699 h t _x15 _x31 _x14 _x22 _x18 _x41 _x40 _x27 _x29
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : ¬ p false 0 2 := fun t => c664 h h6 t _x15 h0 h2 h3
  exact c11487 h _x41 _x18 h6 _x14 h4 h7 _x40 _x27 _x29
theorem c11701 (_x2 : ¬ p false 0 2) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : ¬ p true 0 4 := fun t => c113 h t _x24 _x29 h2 h1 h0
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p true 3 4 := fun t => c61 h _x24 h5 h2 h1 h0 t
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : ¬ p false 2 6 := fun t => c11700 h t h2 _x14 h5 _x18 _x41 _x40 _x27 _x29
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h10 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c9256 h t h10 _x21 h4 _x2 h8 h9 _x10 h11 _x14 _x1)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c11473 h _x41 _x18 _x24 _x14 t _x2 _x40 _x27 _x29)
  exact c616 h h11 h13 h9 h7 h15 h14
theorem c11702 (_x2 : p false 0 2) (_x21 : p false 5 6) (_x15 : ¬ p false 2 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x7 : p false 1 2) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 4 := fun t => c430 h _x6 _x2 _x7 t _x19 _x21
  have h1 : ¬ p false 2 3 := fun t => c626 h _x6 _x2 t _x17 _x19 _x20
  have h2 : ¬ p false 1 6 := fun t => c438 h _x5 _x2 _x7 t _x20 _x19
  have h3 : ¬ p false 1 3 := fun t => c310 h _x6 _x2 _x7 t _x17 _x21
  exact c1162 h h3 h0 _x10 h2 h1 _x13 _x14 _x15
theorem c11703 (_x21 : p false 5 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p false 2 6 := fun t => c11700 h t h1 _x14 h0 _x18 _x41 _x40 _x27 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h7 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 0 2 := fun t => c11702 h t _x21 h2 _x10 _x14 h3 h4 h5 h6 h7 h8 h10
  have h12 : ¬ p true 0 3 := fun t => c11701 h h11 t _x21 _x10 _x14 _x1 _x18 _x41 _x40 _x27 _x29
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c11487 h _x41 _x18 h13 _x14 t h11 _x40 _x27 _x29)
  exact c11451 h h3 _x18 _x14 h13 h14 h11 h5 h6 h7 h8 h10
theorem c11704 (_x24 : p true 0 3) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x20 : p false 4 6) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p true 1 6 := fun t => c9192 h _x42 _x24 t h2 h3 _x35 _x22 h1 _x20 _x29
  have h7 : ¬ p true 2 3 := fun t => c295 h _x24 _x22 _x31 _x42 _x36 t
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  exact c380 h h3 h5 h2 h9 h0 h8
theorem c11705 (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : ¬ p false 1 5 := fun t => c11698 h t _x14 _x1 _x39 _x41 _x40 _x27 _x29
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h13 : ¬ p false 2 6 := fun t => c11700 h t h12 _x14 h0 h1 _x41 _x40 _x27 _x29
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : ¬ p false 5 6 := fun t => c11703 h t h11 _x14 _x1 h1 _x41 _x40 _x27 _x29
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : ¬ p true 0 4 := fun t => c415 h t h0 h12 h16 h14 h6
  have h18 : ¬ p true 3 4 := fun t => c805 h h12 _x29 t h6 h14 h16
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  have h21 : ¬ p true 0 3 := fun t => c11704 h t h16 h14 h12 h10 h0 h2 _x40 _x27 _x29
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h21)
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c11631 h _x14 _x1 h13 t _x41 h22 _x40 _x27 _x29)
  have h24 : ¬ p false 0 2 := fun t => c630 h h9 t h23 h1 h2 h4
  have h25 : ¬ p false 1 4 := fun t => c250 h h7 h19 t h3 h23 h1
  exact c11480 h _x1 h20 h9 h2 h22 _x14 h25 h24 h4 h5 h7
theorem c11706 (_x23 : p true 0 2) (_x24 : p true 0 3) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c11705 h t _x1 _x39 _x41 _x40 _x27 _x29)
  have h6 : ¬ p false 1 4 := fun t => c494 h h1 h3 h5 h4 t h0
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h13 : ¬ p true 3 4 := fun t => c11513 h t _x41 _x24 h8 h7 _x23 _x40 _x27 _x29
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c770 h t h4 h5 h10 h14 h9
  have h16 : ¬ p false 0 4 := fun t => c720 h h3 t h14 h9 _x15 h5
  have h17 : ¬ p false 1 5 := fun t => c782 h t h4 _x15 h0 h14 h11
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h21 : ¬ p true 2 5 := fun t => c11582 h t _x39 h19 _x41 h7 h8 _x24 _x40 _x27 _x29
  have h22 : ¬ p true 2 6 := fun t => c233 h h19 _x24 _x29 h18 t h12
  have h23 : ¬ p true 3 5 := fun t => c93 h _x24 _x23 h12 h7 h20 t
  exact c1893 h h2 h21 h23 _x40 _x27 h22 _x39 _x41
theorem c11707 (_x24 : p true 0 3) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p true 0 2 := fun t => c11706 h t _x24 _x15 _x1 _x39 _x41 _x40 _x27 _x29
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : ¬ p false 1 5 := fun t => c314 h h7 h11 h3 t h5 h1
  have h13 : ¬ p false 2 3 := fun t => c626 h h7 h11 t h5 h4 h2
  have h14 : ¬ p false 3 4 := fun t => c658 h h9 h11 _x15 h1 t h4
  have h15 : ¬ p false 0 4 := fun t => c660 h t h11 _x15 h1 h5 h4
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h20 : ¬ p true 3 5 := fun t => c63 h h19 h0 h16 t h17 h6
  have h21 : ¬ p true 2 5 := fun t => c61 h _x24 h0 h16 t h6 h18
  exact c11438 h h21 _x39 _x41 h18 h0 h20 _x24 _x40 h6 _x27 h8
theorem c11708 (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c11705 h t _x1 _x39 _x41 _x40 _x27 _x29)
  have h6 : ¬ p false 1 4 := fun t => c494 h h1 h3 h5 h4 t h0
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h12 : ¬ p true 0 3 := fun t => c11707 h t _x15 _x1 _x39 _x41 _x40 _x27 _x29
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p false 1 6 := fun t => c364 h h1 h13 h10 h5 h4 t
  have h15 : ¬ p false 0 2 := fun t => c664 h h13 t _x15 h0 h9 h10
  have h16 : ¬ p false 2 3 := fun t => c674 h h1 h13 t h5 h9 h0
  have h17 : ¬ p false 1 5 := fun t => c362 h h1 h13 h10 t h4 _x15
  have h18 : ¬ p false 0 4 := fun t => c692 h t h13 h10 h5 _x15 h0
  have h19 : ¬ p false 3 4 := fun t => c686 h h1 h13 t h9 h5 _x15
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h21 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h23 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h24 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h25 : p true 3 4 := Classical.byContradiction (fun t => c16 h h19 t)
  have h26 : ¬ p true 3 5 := fun t => c63 h h24 h8 h23 t h22 h11
  have h27 : ¬ p true 2 6 := fun t => c179 h h24 h8 h20 t h22 h25
  have h28 : ¬ p true 2 5 := fun t => c11485 h h24 h8 h25 _x41 t h7 h21 _x40 _x27 _x29
  exact c1893 h h2 h28 h26 _x40 _x27 h27 _x39 _x41
theorem c11709 (_x2 : ¬ p false 0 2) (_x24 : p true 0 3) (_x15 : ¬ p false 2 6) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h5 : ¬ p false 1 4 := fun t => c494 h h1 h3 _x14 h4 t h0
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : ¬ p false 1 3 := fun t => c374 h h1 h3 _x14 h4 t _x18
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h12 : ¬ p true 3 4 := fun t => c11513 h t _x41 _x24 h8 h6 h11 _x40 _x27 _x29
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h14 : ¬ p false 1 6 := fun t => c770 h t h4 _x14 h9 h13 _x18
  have h15 : ¬ p false 2 3 := fun t => c730 h h1 h3 _x14 t h13 h0
  exact c1180 h _x1 h7 h5 h14 _x2 h15 h10 _x15
theorem c11710 (_x24 : p true 0 3) (_x15 : ¬ p false 2 6) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h6 : ¬ p false 1 4 := fun t => c494 h h2 h4 _x14 h5 t h1
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c11709 h t _x24 _x15 _x14 _x1 _x18 _x41 _x40 _x27 _x29)
  have h11 : ¬ p false 2 3 := fun t => c626 h h2 h10 t h9 h8 h1
  have h12 : ¬ p false 1 6 := fun t => c438 h h4 h10 h5 t h1 h8
  have h13 : ¬ p false 0 4 := fun t => c648 h t h10 _x14 h9 _x18 h1
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  exact c241 h h16 _x24 h14 h0 h15 h7
theorem c11711 (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c11705 h t _x1 _x39 _x41 _x40 _x27 _x29)
  have h10 : ¬ p false 1 4 := fun t => c494 h h6 h8 h9 h2 t h1
  have h11 : ¬ p false 1 3 := fun t => c374 h h6 h8 h9 h2 t h0
  have h12 : ¬ p false 2 6 := fun t => c11708 h t _x1 _x39 _x41 _x40 _x27 _x29
  have h13 : ¬ p true 0 3 := fun t => c11710 h t h12 h9 _x1 h0 _x41 _x40 _x27 _x29
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c364 h h6 h14 h4 h9 h2 t
  have h16 : ¬ p false 2 3 := fun t => c674 h h6 h14 t h9 h3 h1
  have h17 : ¬ p false 0 2 := fun t => c652 h h14 t h9 h3 h1 h0
  exact c1180 h _x1 h11 h10 h15 h17 h16 h5 h12
theorem c11712 (_x2 : p false 0 2) (_x9 : ¬ p false 1 4) (_x8 : ¬ p false 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x7 : p false 1 2) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 5 := fun t => c314 h _x6 _x2 _x7 t _x17 _x18
  have h1 : ¬ p false 2 3 := fun t => c626 h _x6 _x2 t _x17 _x19 _x20
  have h2 : ¬ p false 1 6 := fun t => c438 h _x5 _x2 _x7 t _x20 _x19
  exact c1162 h _x8 _x9 h0 h2 h1 _x13 _x14 _x15
theorem c11713 (_x2 : ¬ p false 0 2) (_x18 : p false 3 6) (_x29 : p true 1 3) (_x14 : ¬ p false 2 5) (_x9 : ¬ p false 1 4) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 3 := fun t => c11473 h _x41 _x18 t _x14 _x9 _x2 _x40 _x27 _x29
  have h1 : ¬ p false 0 3 := fun t => c11487 h _x41 _x18 t _x14 _x9 _x2 _x40 _x27 _x29
  exact c3 h h1 h0
theorem c11714 (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c11711 h t _x39 _x41 _x40 _x27 _x29)
  have h10 : ¬ p false 2 5 := fun t => c386 h h5 h9 h1 t h2 h0
  have h11 : ¬ p false 2 6 := fun t => c390 h h7 h9 h1 t h0 h2
  have h12 : ¬ p false 1 3 := fun t => c506 h h5 h9 t h3 h2 h0
  have h13 : ¬ p false 1 4 := fun t => c518 h h5 h9 t h2 h3 h8
  have h14 : ¬ p false 0 2 := fun t => c11712 h t h13 h12 h11 h10 h8 h0 h1 h2 h3 h4 h5 h7
  exact c11713 h h14 h8 _x29 h10 h13 _x41 _x40 _x27
theorem c11715 (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c11714 h t _x41 _x40 _x27 _x29)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p false 0 3 := fun t => c11500 h _x1 h2 t _x14 _x9 _x2 _x40 _x27 _x29
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p false 3 4 := fun t => c11476 h t _x41 h2 h5 _x14 _x9 _x2 _x40 _x27 _x29
  have h7 : ¬ p true 3 4 := fun t => c11513 h t _x41 h5 h1 h3 h0 _x40 _x27 _x29
  exact c16 h h6 h7
theorem c11716 (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c11714 h t _x41 _x40 _x27 _x29)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h7 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h13 : ¬ p true 5 6 := fun t => c285 h h12 h0 _x29 h2 t h1
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c11715 h t _x2 _x1 _x14 _x41 _x40 _x27 _x29)
  have h16 : ¬ p false 2 6 := fun t => c498 h h9 h11 h5 h15 h4 t
  have h17 : ¬ p false 2 3 := fun t => c748 h h15 h4 t h6 h14 h3
  have h18 : ¬ p false 1 3 := fun t => c614 h h9 h11 h6 t h15 h3
  have h19 : ¬ p false 0 3 := fun t => c11627 h h15 _x14 _x1 h16 h17 h3 t h5 h6 h7 h9 h11
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h22 : ¬ p true 0 4 := fun t => c163 h t h0 _x29 h2 h20 h8
  have h23 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h22)
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11569 h t h16 h22 h17 _x41 h15 _x14 _x1 h21 h5 _x27 _x29)
  have h25 : ¬ p false 3 4 := fun t => c616 h h9 h11 h6 t h15 h24
  have h26 : ¬ p false 3 6 := fun t => c592 h h11 h23 h15 h24 t h6
  exact c1420 h _x2 h7 _x14 h16 h19 h18 h25 h26
theorem c11717 (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c11714 h t _x41 _x40 _x27 _x29)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h6 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c11716 h t _x1 _x14 _x41 _x40 _x27 _x29)
  have h13 : ¬ p false 2 3 := fun t => c626 h h8 h12 t h5 h4 h2
  have h14 : ¬ p false 1 6 := fun t => c438 h h10 h12 h3 t h2 h4
  have h15 : ¬ p false 1 5 := fun t => c434 h h8 h12 h3 t h4 h2
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h19 : ¬ p true 0 4 := fun t => c183 h t h11 h17 h1 h16 h7
  have h20 : ¬ p true 3 4 := fun t => c853 h h17 h18 h0 h7 t h1
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h20)
  have h23 : ¬ p false 1 3 := fun t => c72 h h21 h12 h3 t h5 h4
  have h24 : ¬ p false 2 6 := fun t => c662 h h10 h12 t h2 h22 h5
  have h25 : ¬ p false 1 4 := fun t => c74 h h10 h12 h3 t h22 h5
  exact c1177 h _x1 h23 h25 h14 h13 h6 _x14 h24
theorem c11718 (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c11717 h t _x14 _x41 _x40 _x27 _x29)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c11713 h _x2 _x18 _x29 _x14 t _x41 _x40 _x27)
  exact c518 h h3 h0 h4 h1 h2 _x18
theorem c11719 (_x3 : ¬ p false 0 3) (_x18 : ¬ p false 3 6) (_x2 : ¬ p false 0 2) (_x8 : ¬ p false 1 3) (_x15 : ¬ p false 2 6) (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x39 : p true 3 6) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c1420 h _x2 _x13 _x14 _x15 _x3 _x8 t _x18)
  have h4 : ¬ p false 1 5 := fun t => c526 h _x6 _x1 t _x17 h3 _x20
  have h5 : ¬ p false 1 6 := fun t => c542 h _x5 _x1 t _x20 h3 _x17
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  exact c333 h h2 h0 h1 h6 h7 _x39
theorem c11720 (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c11717 h t _x14 _x41 _x40 _x27 _x29)
  have h6 : ¬ p false 2 6 := fun t => c390 h h4 h5 h0 t h1 h2
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p false 1 3 := fun t => c506 h h9 h5 t h8 h2 h1
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c11714 h t _x41 _x40 _x27 _x29)
  have h13 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h15 : ¬ p false 3 6 := fun t => c11718 h t _x2 _x14 _x41 _x40 _x27 _x29
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c11719 h t h15 _x2 h10 h6 h5 _x14 h12 h1 h8 h13 h9 h4)
  have h17 : ¬ p false 1 6 := fun t => c544 h h16 h5 t h1 h2 h8
  have h18 : ¬ p false 1 4 := fun t => c11453 h _x41 h12 _x14 h16 t _x2 _x40 _x27 _x29
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h21 : ¬ p false 3 4 := fun t => c11501 h t h17 h1 h5 _x14 h18 _x2 h2 h8 h13 h9 h4
  have h22 : ¬ p true 0 4 := fun t => c223 h t h14 h7 h12 _x29 h20
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c16 h h21 t)
  exact c11541 h h11 h12 h7 h22 h23 h19 h20 h14 _x40 _x27 _x29
theorem c11721 (_x14 : ¬ p false 2 5) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c11714 h t _x41 _x40 _x27 _x29)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c11717 h t _x14 _x41 _x40 _x27 _x29)
  have h12 : ¬ p false 2 6 := fun t => c390 h h9 h11 h2 t h1 h3
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c11720 h t _x14 _x41 _x40 _x27 _x29)
  have h15 : ¬ p false 2 3 := fun t => c626 h h7 h14 t h4 h3 h1
  have h16 : ¬ p false 1 6 := fun t => c438 h h9 h14 h2 t h1 h3
  have h17 : ¬ p false 1 5 := fun t => c434 h h7 h14 h2 t h3 h1
  have h18 : ¬ p false 5 6 := fun t => c11702 h h14 t h12 h17 _x14 h1 h2 h3 h4 h5 h7 h9
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h23 : ¬ p true 1 4 := fun t => c825 h t _x29 h0 h22 h10 h6
  exact c3142 h h23 h19 h20 _x40 h22 h21 h0 h13 _x41 h10 _x29
theorem c11722 (_x24 : p true 0 3) (_x23 : p true 0 2) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c11721 h t _x41 _x40 _x27 _x29)
  have h5 : ¬ p false 0 1 := fun t => c386 h h2 t h1 h4 h0 h3
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 1 4 := fun t => c494 h h2 h8 h4 h1 t h3
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c11714 h t _x41 _x40 _x27 _x29)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h14 : ¬ p true 1 6 := fun t => c213 h _x24 _x23 h13 h10 t h11
  have h15 : ¬ p true 3 4 := fun t => c11513 h t _x41 _x24 h6 h10 _x23 _x40 _x27 _x29
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  exact c766 h h16 h1 h4 h12 h17 h3
theorem c11723 (_x2 : ¬ p false 0 2) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c11721 h t _x41 _x40 _x27 _x29)
  have h5 : ¬ p false 0 1 := fun t => c386 h h2 t h1 h4 h0 h3
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 1 4 := fun t => c494 h h2 h8 h4 h1 t h3
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c11714 h t _x41 _x40 _x27 _x29)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h12 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h15 : ¬ p true 0 3 := fun t => c11722 h t h14 _x41 _x40 _x27 _x29
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c364 h h2 h16 h11 h4 h1 t
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : ¬ p true 3 4 := fun t => c185 h h14 h6 h18 h10 t h13
  have h20 : ¬ p false 3 4 := fun t => c11520 h t h3 h16 h5 h4 h9 _x2 h0 h12 h2 h8
  exact c16 h h20 h19
theorem c11724 (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c11714 h t _x41 _x40 _x27 _x29)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c11721 h t _x41 _x40 _x27 _x29)
  have h10 : ¬ p false 1 4 := fun t => c494 h h4 h6 h9 h0 t h7
  have h11 : ¬ p false 0 1 := fun t => c386 h h4 t h0 h9 h1 h7
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c11723 h t _x41 _x40 _x27 _x29)
  have h15 : ¬ p false 2 3 := fun t => c626 h h4 h14 t h2 h1 h7
  have h16 : ¬ p false 1 6 := fun t => c438 h h6 h14 h0 t h7 h1
  have h17 : ¬ p false 1 5 := fun t => c434 h h4 h14 h0 t h1 h7
  have h18 : ¬ p false 3 4 := fun t => c646 h h4 h14 h9 h2 t h7
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h23 : ¬ p true 0 4 := fun t => c183 h t h13 h20 h8 h19 h3
  have h24 : ¬ p true 5 6 := fun t => c829 h h21 h12 h3 h19 h8 t
  have h25 : ¬ p true 0 2 := fun t => c185 h t h13 h20 h8 h22 h3
  have h26 : ¬ p true 2 5 := fun t => c853 h h20 h21 t h3 h22 h8
  have h27 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h23)
  have h28 : ¬ p false 3 6 := fun t => c648 h h27 h14 h9 h2 t h7
  have h29 : p false 0 3 := Classical.byContradiction (fun t => c1220 h h11 h10 h17 h16 t h15 h18 h28)
  have h30 : ¬ p false 2 6 := fun t => c664 h h29 h14 t h7 h1 h2
  have h31 : p true 2 6 := Classical.byContradiction (fun t => c15 h h30 t)
  have h32 : ¬ p true 0 3 := fun t => c169 h t h13 h12 h3 h31 h8
  have h33 : ¬ p true 3 5 := fun t => c833 h h21 h12 h3 h31 h8 t
  exact c1087 h h25 h32 h23 _x27 h26 h33 _x40 h24
theorem c11725 (_x15 : p false 2 6) (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c11724 h t _x40 _x27 _x29)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : ¬ p true 1 6 := fun t => c217 h _x24 h7 h6 h5 t _x29
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : ¬ p false 2 3 := fun t => c380 h h1 h3 h4 t h0 h9
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h15 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h16 : ¬ p false 1 3 := fun t => c378 h h1 h3 h4 t h0 _x15
  have h17 : ¬ p false 1 4 := fun t => c498 h h1 h3 h14 t h0 _x15
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c1186 h _x1 h16 h17 t _x2 h10 h15 _x14)
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h20 : ¬ p false 3 4 := fun t => c11474 h t _x39 h13 _x24 _x14 h17 _x2 _x40 _x27 _x29
  have h21 : ¬ p false 0 4 := fun t => c482 h h1 t h14 h18 h0 _x15
  have h22 : ¬ p true 2 6 := fun t => c225 h _x24 h7 t h5 h19 _x29
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c16 h h20 t)
  have h24 : p true 0 4 := Classical.byContradiction (fun t => c4 h h21 t)
  exact c11585 h h11 h24 h22 h23 _x39 h5 h19 h12 _x24 _x40 h6 _x27 h2
theorem c11726 (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c11724 h t _x40 _x27 _x29)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p true 1 6 := fun t => c217 h _x24 h2 h6 h3 t _x29
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : ¬ p false 2 3 := fun t => c380 h h7 h9 h5 t h4 h11
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : ¬ p false 2 6 := fun t => c11725 h t _x24 _x1 _x39 _x2 _x14 _x40 _x27 _x29
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h16 : ¬ p true 0 4 := fun t => c157 h t h0 _x29 h13 h15 h3
  have h17 : ¬ p true 1 4 := fun t => c175 h _x24 h0 t h3 h15 h13
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  exact c592 h h9 h18 h19 h11 h1 h5
theorem c11727 (_x15 : p false 2 6) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 1 3 := fun t => c378 h h6 h8 h4 t h2 _x15
  have h10 : ¬ p false 1 4 := fun t => c498 h h6 h8 h3 t h2 _x15
  have h11 : ¬ p false 1 5 := fun t => c362 h h6 _x3 h4 t h2 _x15
  have h12 : ¬ p false 0 4 := fun t => c9274 h _x15 _x2 h9 t h10 _x3 h4 h11 h6 _x14 _x1 h3
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c1186 h _x1 h9 h10 h11 _x2 t h5 _x14)
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h16 : ¬ p false 3 4 := fun t => c740 h h6 h8 h3 t h14 _x15
  have h17 : ¬ p true 3 4 := fun t => c99 h h15 h0 h1 h13 _x29 t
  exact c16 h h16 h17
theorem c11728 (_x9 : p false 1 4) (_x16 : p false 3 4) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c114 h _x5 _x3 t _x7 _x9 _x19
  have h1 : ¬ p false 1 5 := fun t => c612 h _x6 _x5 t _x9 _x16 _x18
  exact c10983 h _x9 _x14 _x16 h1 _x2 _x19 _x18 _x17 _x15 _x1 h0 _x6 _x5
theorem c11729 (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c11724 h t _x40 _x27 _x29)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h7 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p true 0 3 := fun t => c11726 h t _x1 _x39 _x2 _x14 _x40 _x27 _x29
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p false 2 6 := fun t => c11727 h t h13 _x1 _x2 _x14 _x40 _x27 _x29
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h16 : ¬ p true 3 4 := fun t => c161 h h1 h11 _x29 t h3 h15
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h18 : ¬ p false 1 4 := fun t => c11728 h t h17 h14 h13 _x1 h0 _x2 _x14 h4 h5 h6 h8 h10
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h20 : ¬ p false 1 6 := fun t => c11491 h h17 t _x1 h13 _x14 h18 _x2 h5 h7 h8 h10
  have h21 : ¬ p true 5 6 := fun t => c405 h h1 h11 h19 h3 t h2
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c1168 h _x1 h18 t h20 _x2 h7 _x14 h14)
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h24 : ¬ p false 2 3 := fun t => c370 h h8 h10 h22 h4 t h0
  exact c10320 h h17 h14 h5 h13 _x2 _x1 h18 h23 h24 _x14 h8 _x29
theorem c11730 (_x16 : p false 3 4) (_x39 : ¬ p true 3 6) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c11729 h t _x39 _x2 _x14 _x40 _x27 _x29)
  have h5 : ¬ p false 1 4 := fun t => c518 h h0 h4 t h1 h2 h3
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c11724 h t _x40 _x27 _x29)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 1 5 := fun t => c530 h h0 h4 t h1 _x16 h3
  have h13 : ¬ p false 1 6 := fun t => c538 h h11 h4 t h3 _x16 h1
  have h14 : ¬ p false 2 3 := fun t => c22 h h11 h4 h9 t _x16 h1
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h17 : ¬ p false 0 4 := fun t => c11494 h h14 t _x16 h4 h8 h3 _x14 h5 _x2 h1 _x27 _x29
  have h18 : ¬ p true 0 4 := fun t => c453 h t h6 h7 h15 h16 h8
  exact c4 h h17 h18
theorem c11731 (_x39 : ¬ p true 3 6) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c11724 h t _x40 _x27 _x29)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c11729 h t _x39 _x2 _x14 _x40 _x27 _x29)
  have h11 : ¬ p false 2 6 := fun t => c270 h h8 h10 h3 t h9 h5
  have h12 : ¬ p false 1 4 := fun t => c518 h h6 h10 t h4 h5 h9
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h15 : ¬ p true 0 3 := fun t => c225 h t h0 h13 h2 h14 _x29
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : ¬ p false 3 4 := fun t => c11730 h t _x39 _x2 _x14 _x40 _x27 _x29
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h19 : ¬ p true 1 5 := fun t => c809 h t _x29 h18 h2 h13 h1
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h21 : ¬ p false 2 3 := fun t => c370 h h6 h8 h20 h3 t h9
  have h22 : ¬ p false 4 6 := fun t => c532 h h16 h10 h20 h4 t h9
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h24 : p false 0 4 := Classical.byContradiction (fun t => c1470 h _x2 h21 _x14 h11 t h12 h17 h22)
  have h25 : ¬ p true 5 6 := fun t => c797 h h14 _x29 h23 h1 t h2
  have h26 : ¬ p false 1 6 := fun t => c540 h h24 h10 t h9 h5 h4
  have h27 : ¬ p true 1 6 := fun t => c11496 h h23 h25 h18 t h2 h15 h1 h0 _x40 _x27 _x29
  exact c11 h h26 h27
theorem c11732 (_x15 : p false 2 6) (_x12 : ¬ p false 2 3) (_x3 : ¬ p false 0 3) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x7 : p false 1 2) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c378 h _x6 _x5 _x17 t _x7 _x15
  have h1 : ¬ p false 3 6 := fun t => c270 h _x5 _x1 _x7 _x15 t _x17
  have h2 : ¬ p false 1 4 := fun t => c498 h _x6 _x5 _x19 t _x7 _x15
  have h3 : ¬ p false 4 6 := fun t => c390 h _x5 _x1 _x7 _x15 t _x19
  have h4 : ¬ p false 0 4 := fun t => c482 h _x6 t _x19 _x10 _x7 _x15
  exact c1630 h _x3 h0 _x12 h1 h4 h2 _x13 h3
theorem c11733 (_x3 : ¬ p false 0 3) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c11724 h t _x40 _x27 _x29)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c11731 h t _x2 _x14 _x40 _x27 _x29)
  have h4 : ¬ p true 0 1 := fun t => c165 h h2 t _x29 h3 h1 h0
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p true 1 5 := fun t => c823 h t _x29 h3 h1 h0 h6
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h12 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h14 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h17 : ¬ p true 1 6 := fun t => c217 h h16 h2 h0 h1 t _x29
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h19 : ¬ p false 2 3 := fun t => c380 h h13 h15 h11 t h9 h18
  have h20 : ¬ p false 2 6 := fun t => c11732 h t h19 _x3 h5 h8 h9 h10 h11 h12 h13 h15
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c15 h h20 t)
  have h22 : ¬ p true 1 4 := fun t => c225 h h16 h2 h21 h1 t _x29
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h22)
  have h24 : ¬ p false 3 6 := fun t => c518 h h13 h5 h23 h10 h11 t
  have h25 : ¬ p false 3 4 := fun t => c616 h h13 h15 h11 t h23 h18
  have h26 : p false 1 3 := Classical.byContradiction (fun t => c1420 h _x2 h12 _x14 h20 _x3 t h25 h24)
  have h27 : p true 3 4 := Classical.byContradiction (fun t => c16 h h25 t)
  have h28 : ¬ p false 0 4 := fun t => c604 h h13 t h10 h11 h26 h18
  have h29 : ¬ p true 5 6 := fun t => c657 h h16 h2 h6 t h1 h27
  have h30 : p true 0 4 := Classical.byContradiction (fun t => c4 h h28 t)
  have h31 : ¬ p true 3 5 := fun t => c649 h h30 h2 h6 t h3 h1
  have h32 : ¬ p true 1 2 := fun t => c229 h h30 h16 _x29 t h21 h1
  exact c1348 h h4 h32 h22 h17 h14 h31 _x40 h29
theorem c11734 (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c11733 h t _x2 _x14 _x40 _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c11724 h t _x40 _x27 _x29)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c11731 h t _x2 _x14 _x40 _x27 _x29)
  have h5 : ¬ p true 0 1 := fun t => c165 h h3 t _x29 h4 h2 h1
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p true 1 5 := fun t => c823 h t _x29 h4 h2 h1 h7
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h13 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h15 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : ¬ p false 3 6 := fun t => c518 h h14 h6 _x9 h11 h12 t
  have h18 : ¬ p false 2 3 := fun t => c114 h h16 h0 t h10 _x9 h11
  have h19 : ¬ p false 4 6 := fun t => c570 h h14 h0 h12 h9 _x9 t
  have h20 : ¬ p false 1 6 := fun t => c574 h h14 h0 h12 h11 _x9 t
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c1567 h _x2 h18 h13 _x14 h20 h17 h19 t)
  have h24 : ¬ p true 0 3 := fun t => c217 h t h3 h1 h2 h22 _x29
  have h25 : ¬ p true 3 5 := fun t => c811 h h22 _x29 t h7 h1 h2
  have h26 : ¬ p true 0 4 := fun t => c205 h t h3 h21 _x29 h22 h2
  have h27 : ¬ p false 3 4 := fun t => c514 h h14 h6 _x9 t h12 h23
  have h28 : p true 5 6 := Classical.byContradiction (fun t => c1093 h h5 h24 h26 _x27 h8 h25 _x40 t)
  have h29 : p true 3 4 := Classical.byContradiction (fun t => c16 h h27 t)
  exact c803 h h22 _x29 h29 h1 h7 h28
theorem c11735 (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c11724 h t _x40 _x27 _x29)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c11731 h t _x2 _x14 _x40 _x27 _x29)
  have h8 : ¬ p true 1 5 := fun t => c823 h t _x29 h7 h1 h4 h0
  have h9 : ¬ p true 0 1 := fun t => c165 h h6 t _x29 h7 h1 h4
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c11733 h t _x2 _x14 _x40 _x27 _x29)
  have h12 : ¬ p false 2 6 := fun t => c362 h h5 h11 h3 h10 h2 t
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p false 1 4 := fun t => c11734 h t _x2 _x14 _x40 _x27 _x29
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : ¬ p true 0 3 := fun t => c225 h t h6 h13 h1 h15 _x29
  have h17 : ¬ p true 5 6 := fun t => c825 h h15 _x29 h7 t h0 h4
  have h18 : ¬ p true 0 4 := fun t => c223 h t h6 h13 h7 _x29 h15
  have h19 : ¬ p true 3 5 := fun t => c813 h h15 _x29 t h0 h13 h1
  exact c1093 h h9 h16 h18 _x27 h8 h19 _x40 h17
theorem c11736 (_x24 : p true 0 3) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x39 : ¬ p true 3 6) (_x35 : p true 2 5) (_x41 : p true 4 6) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 3 5 := fun t => c811 h _x32 _x29 t _x35 h0 _x41
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : ¬ p true 0 2 := fun t => c217 h _x24 t h0 _x41 _x32 _x29
  have h4 : ¬ p true 2 3 := fun t => c187 h _x24 _x22 _x32 _x41 h0 t
  have h5 : ¬ p true 0 4 := fun t => c113 h t _x24 _x29 _x31 _x35 h0
  have h6 : ¬ p true 3 4 := fun t => c61 h _x24 _x22 _x31 _x35 h0 t
  exact c987 h h3 h5 h2 _x27 h4 h6 h1 _x39
theorem c11737 (_x15 : p false 2 6) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c318 h _x5 _x2 _x7 t _x18 _x17
  have h1 : ¬ p false 1 5 := fun t => c314 h _x6 _x2 _x7 t _x17 _x18
  have h2 : ¬ p false 1 3 := fun t => c378 h _x6 _x5 _x17 t _x7 _x15
  have h3 : ¬ p false 3 4 := fun t => c658 h _x5 _x2 _x15 _x18 t _x19
  have h4 : ¬ p false 0 4 := fun t => c660 h t _x2 _x15 _x18 _x17 _x19
  exact c8027 h h4 _x2 _x15 _x13 h1 h2 _x1 _x3 h0 h3 _x17
theorem c11738 (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x14 : ¬ p false 2 5) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c11724 h t _x40 _x27 _x29)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c11735 h t _x14 _x40 _x27 _x29)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h9 : ¬ p false 1 6 := fun t => c318 h h6 h7 h3 t h8 h4
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p true 3 5 := fun t => c811 h h10 _x29 t h1 h0 h2
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : ¬ p false 1 5 := fun t => c314 h h12 h7 h3 t h4 h8
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h16 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h18 : ¬ p true 0 3 := fun t => c11736 h t h17 h10 h14 _x39 h1 h2 _x27 _x29
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h20 : ¬ p false 1 4 := fun t => c76 h h19 h7 h3 t h15 h4
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h22 : ¬ p false 2 6 := fun t => c11737 h t h19 _x1 h8 h7 h3 h15 h4 h16 h12 h6
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c15 h h22 t)
  have h24 : p false 2 3 := Classical.byContradiction (fun t => c1167 h _x1 h20 h13 h9 t h16 _x14 h22)
  have h25 : ¬ p true 3 4 := fun t => c809 h h14 _x29 t h2 h23 h1
  have h26 : ¬ p true 0 4 := fun t => c409 h t h17 h14 h1 h23 h2
  have h27 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h25)
  have h28 : ¬ p false 5 6 := fun t => c622 h h12 h7 h24 h27 h15 t
  have h29 : p true 5 6 := Classical.byContradiction (fun t => c21 h h28 t)
  have h30 : ¬ p true 2 3 := fun t => c793 h h14 _x29 t h0 h2 h29
  have h31 : ¬ p true 0 2 := fun t => c405 h t h17 h21 h2 h29 h1
  exact c987 h h31 h26 h5 _x27 h30 h25 h11 _x39
theorem c11739 (_x39 : ¬ p true 3 6) (_x14 : ¬ p false 2 5) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c11735 h t _x14 _x40 _x27 _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c11724 h t _x40 _x27 _x29)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h6 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h11 : ¬ p false 1 5 := fun t => c314 h h7 h0 h3 t h5 h10
  have h12 : ¬ p false 1 6 := fun t => c318 h h9 h0 h3 t h10 h5
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c11738 h t _x39 _x14 _x40 _x27 _x29)
  have h15 : ¬ p false 2 6 := fun t => c270 h h9 h14 h3 t h10 h5
  have h16 : ¬ p false 1 4 := fun t => c518 h h7 h14 t h4 h5 h10
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h18 : ¬ p true 3 4 := fun t => c809 h h13 _x29 t h2 h17 h1
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  have h20 : ¬ p false 2 3 := fun t => c22 h h9 h14 h3 t h19 h4
  have h21 : ¬ p false 1 3 := fun t => c70 h h9 h0 h3 t h19 h4
  exact c1162 h h21 h16 h11 h12 h20 h6 _x14 h15
theorem c11740 (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x22 : p true 0 1) (_x14 : ¬ p false 2 5) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c11739 h t _x14 _x40 _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c11724 h t _x40 _x27 _x29)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p true 1 2 := fun t => c149 h h3 _x22 t h1 h2 h0
  have h5 : ¬ p true 0 2 := fun t => c165 h t _x22 _x29 h0 h2 h1
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c11735 h t _x14 _x40 _x27 _x29)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : ¬ p true 1 5 := fun t => c823 h t _x29 h0 h2 h1 h10
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h13 : ¬ p false 4 6 := fun t => c434 h h6 h7 h8 h12 h9 t
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h15 : ¬ p false 3 6 := fun t => c314 h h6 h7 h8 h12 h14 t
  have h16 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h17 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h19 : ¬ p false 1 3 := fun t => c378 h h6 h18 h14 t h8 _x15
  have h20 : ¬ p false 1 4 := fun t => c498 h h6 h18 h9 t h8 _x15
  have h21 : ¬ p false 0 4 := fun t => c482 h h6 t h9 h12 h8 _x15
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c4 h h21 t)
  have h24 : p false 2 3 := Classical.byContradiction (fun t => c1630 h _x3 h19 t h15 h21 h20 h16 h13)
  have h25 : ¬ p true 5 6 := fun t => c825 h h22 _x29 h0 t h10 h1
  have h26 : ¬ p true 2 6 := fun t => c169 h h3 _x22 h22 h1 t h0
  have h27 : p true 2 3 := Classical.byContradiction (fun t => c11167 h _x40 h25 t h5 h26 h0 h23 h2 _x22 h4 _x29)
  have h28 : ¬ p false 1 6 := fun t => c380 h h6 h18 h14 h24 h8 t
  have h29 : ¬ p true 1 6 := fun t => c187 h h3 _x22 t h2 h1 h27
  exact c11 h h28 h29
theorem c11741 (_x3 : ¬ p false 0 3) (_x22 : p true 0 1) (_x14 : ¬ p false 2 5) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c11724 h t _x40 _x27 _x29)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c11739 h t _x14 _x40 _x27 _x29)
  have h3 : ¬ p true 0 2 := fun t => c165 h t _x22 _x29 h2 h1 h0
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p true 1 5 := fun t => c823 h t _x29 h2 h1 h0 h4
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h11 : ¬ p true 1 2 := fun t => c149 h h10 _x22 t h0 h1 h2
  have h12 : ¬ p false 2 6 := fun t => c11740 h t _x3 _x22 _x14 _x40 _x27 _x29
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p true 0 4 := fun t => c163 h t _x22 _x29 h2 h13 h0
  have h15 : ¬ p true 1 4 := fun t => c169 h h10 _x22 t h0 h13 h2
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c893 h h3 h14 h8 _x27 h11 h15 h5 t)
  have h19 : ¬ p false 2 3 := fun t => c130 h h9 h16 h17 h6 t h7
  have h20 : ¬ p true 2 3 := fun t => c187 h h10 _x22 h18 h1 h0 t
  exact c12 h h19 h20
theorem c11742 (_x22 : p true 0 1) (_x14 : ¬ p false 2 5) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c11724 h t _x40 _x27 _x29)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c11739 h t _x14 _x40 _x27 _x29)
  have h4 : ¬ p true 1 5 := fun t => c823 h t _x29 h3 h1 h0 h2
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c11735 h t _x14 _x40 _x27 _x29)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p true 0 2 := fun t => c165 h t _x22 _x29 h3 h1 h0
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c11741 h t _x22 _x14 _x40 _x27 _x29)
  have h13 : ¬ p false 1 4 := fun t => c76 h h12 h6 h7 t h8 h9
  have h14 : ¬ p false 2 6 := fun t => c362 h h10 h12 h9 h5 h7 t
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h17 : ¬ p true 5 6 := fun t => c825 h h15 _x29 h3 t h2 h0
  have h18 : ¬ p true 3 5 := fun t => c813 h h15 _x29 t h2 h16 h1
  have h19 : ¬ p true 0 4 := fun t => c163 h t _x22 _x29 h3 h16 h0
  have h20 : ¬ p true 0 3 := fun t => c169 h t _x22 h15 h0 h16 h3
  exact c1088 h h11 h20 h19 _x27 h4 h18 _x40 h17
theorem c11743 (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x7 : p false 1 2) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c290 h _x6 _x1 _x10 _x17 t _x15
  exact c11732 h _x15 h0 _x3 _x1 _x10 _x7 _x19 _x17 _x13 _x6 _x5
theorem c11744 (_x9 : p false 1 4) (_x24 : p true 0 3) (_x14 : ¬ p false 2 5) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c11724 h t _x40 _x27 _x29)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c11739 h t _x14 _x40 _x27 _x29)
  have h4 : ¬ p true 1 5 := fun t => c823 h t _x29 h3 h1 h0 h2
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c11735 h t _x14 _x40 _x27 _x29)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 3 4 := fun t => c74 h h11 h5 h6 _x9 t h8
  have h13 : ¬ p false 5 6 := fun t => c430 h h9 h5 h6 _x9 h7 t
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h16 : ¬ p true 1 4 := fun t => c825 h t _x29 h3 h15 h2 h0
  have h17 : ¬ p true 0 2 := fun t => c657 h _x24 t h2 h15 h1 h14
  have h18 : ¬ p true 1 6 := fun t => c803 h t _x29 h14 h0 h2 h15
  have h19 : ¬ p true 1 2 := fun t => c777 h _x29 t h2 h15 h1 h14
  have h20 : ¬ p true 0 4 := fun t => c705 h t _x24 h3 h15 h2 h0
  exact c893 h h17 h20 h10 _x27 h19 h16 h4 h18
theorem c11745 (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 1 := fun t => c11742 h t _x14 _x40 _x27 _x29
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c11735 h t _x14 _x40 _x27 _x29)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c11724 h t _x40 _x27 _x29)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c11739 h t _x14 _x40 _x27 _x29)
  have h10 : ¬ p true 1 5 := fun t => c823 h t _x29 h9 h7 h6 h8
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : ¬ p false 4 6 := fun t => c434 h h2 h3 h4 h11 h5 t
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h14 : ¬ p false 3 6 := fun t => c314 h h2 h3 h4 h11 h13 t
  have h15 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h16 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h19 : ¬ p false 2 6 := fun t => c11743 h t _x3 h1 h11 h4 h5 h13 h15 h2 h17
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h19 t)
  have h21 : ¬ p false 1 4 := fun t => c11744 h t h18 _x14 _x40 _x27 _x29
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h21 t)
  have h23 : ¬ p true 5 6 := fun t => c825 h h22 _x29 h9 t h8 h6
  have h24 : ¬ p true 3 5 := fun t => c813 h h22 _x29 t h8 h20 h7
  have h25 : ¬ p true 0 2 := fun t => c225 h h18 t h20 h7 h22 _x29
  have h26 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h23)
  have h27 : p true 0 4 := Classical.byContradiction (fun t => c1098 h h0 h25 t _x27 h10 h24 _x40 h23)
  have h28 : ¬ p false 2 3 := fun t => c262 h h2 h1 h4 t h13 h26
  have h29 : ¬ p false 1 3 := fun t => c310 h h2 h3 h4 t h13 h26
  have h30 : ¬ p true 1 6 := fun t => c233 h h27 h18 _x29 t h20 h6
  have h31 : p false 0 4 := Classical.byContradiction (fun t => c1630 h _x3 h29 h28 h14 t h21 h15 h12)
  have h32 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h30)
  exact c440 h h31 h3 h4 h32 h26 h5
theorem c11746 (_x14 : ¬ p false 2 5) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c11724 h t _x40 _x27 _x29)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c11735 h t _x14 _x40 _x27 _x29)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c11739 h t _x14 _x40 _x27 _x29)
  have h9 : ¬ p true 1 5 := fun t => c823 h t _x29 h8 h0 h4 h6
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h11 : ¬ p false 3 6 := fun t => c314 h h5 h7 h1 h10 h3 t
  have h12 : ¬ p false 4 6 := fun t => c434 h h5 h7 h1 h10 h2 t
  have h13 : ¬ p true 0 1 := fun t => c11742 h t _x14 _x40 _x27 _x29
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c11745 h t _x14 _x40 _x27 _x29)
  have h16 : ¬ p false 2 6 := fun t => c362 h h5 h15 h3 h10 h1 t
  exact c5002 h h11 h12 _x14 h16 h15 h7 h14
theorem c11747 (_x11 : p false 1 6) (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c11746 h t _x40 _x27 _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : ¬ p false 0 1 := fun t => c266 h h3 t h2 h0 h1 h4
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c11724 h t _x40 _x27 _x29)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 2 3 := fun t => c380 h h3 h11 h1 t h2 _x11
  have h13 : ¬ p false 0 4 := fun t => c484 h h3 t h8 h0 h2 _x11
  have h14 : ¬ p false 3 4 := fun t => c770 h _x11 h2 h0 h8 t h4
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h18 : ¬ p true 2 6 := fun t => c157 h h16 h6 _x29 h15 t h7
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h20 : ¬ p true 1 4 := fun t => c11585 h h15 h16 h18 h17 _x39 h7 t h6 _x24 _x40 h9 _x27 h10
  have h21 : ¬ p false 1 4 := fun t => c498 h h3 h11 h8 t h2 h19
  exact c9 h h21 h20
theorem c11748 (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c11746 h t _x40 _x27 _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : ¬ p false 0 1 := fun t => c266 h h3 t h2 h0 h1 h4
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 1 3 := fun t => c374 h h3 h8 h0 h2 t h4
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c11724 h t _x40 _x27 _x29)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h12 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h14 : ¬ p false 1 6 := fun t => c11747 h t _x24 _x39 _x40 _x27 _x29
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : ¬ p true 2 3 := fun t => c187 h _x24 h6 h15 h10 h13 t
  have h17 : ¬ p true 0 2 := fun t => c217 h _x24 t h13 h10 h15 _x29
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h20 : ¬ p false 4 6 := fun t => c630 h h8 h19 h18 h4 t h11
  have h21 : ¬ p false 1 5 := fun t => c370 h h3 h8 t h2 h18 h4
  have h22 : ¬ p false 0 4 := fun t => c722 h h3 t h11 h0 h18 h4
  have h23 : ¬ p false 3 4 := fun t => c650 h h3 h19 h0 h11 t h4
  exact c1270 h h5 h9 h21 h14 h22 h12 h23 h20
theorem c11749 (_x15 : p false 2 6) (_x23 : p true 0 2) (_x3 : p false 0 3) (_x18 : p false 3 6) (_x14 : p false 2 5) (_x41 : p true 4 6) (_x7 : p false 1 2) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c364 h _x6 _x3 _x17 _x14 _x7 t
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h2 : ¬ p false 0 1 := fun t => c266 h _x6 t _x7 _x14 _x17 _x18
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h4 : ¬ p false 1 3 := fun t => c374 h _x6 _x5 _x14 _x7 t _x18
  have h5 : ¬ p false 1 5 := fun t => c362 h _x6 _x3 _x17 t _x7 _x15
  have h6 : ¬ p false 3 4 := fun t => c686 h _x6 _x3 t _x19 _x14 _x15
  have h7 : ¬ p false 0 4 := fun t => c700 h t _x3 _x18 _x15 _x14 _x19
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c1270 h h2 h4 h5 h0 h7 _x13 h6 t)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h10 : ¬ p false 2 3 := fun t => c678 h _x5 _x3 t _x15 h8 _x19
  have h11 : ¬ p true 2 3 := fun t => c189 h _x23 h3 h1 _x41 h9 t
  exact c12 h h10 h11
theorem c11750 (_x2 : ¬ p false 0 2) (_x39 : ¬ p true 3 6) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c11748 h t _x39 _x40 _x27 _x29
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c11746 h t _x40 _x27 _x29)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : ¬ p false 0 1 := fun t => c266 h h5 t h4 h2 h3 h6
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c11724 h t _x40 _x27 _x29)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h11 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h15 : ¬ p false 2 6 := fun t => c11749 h t h14 h1 h6 h2 h9 h4 h10 h3 h11 h5 h13
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h17 : ¬ p true 3 4 := fun t => c161 h h14 h8 _x29 t h9 h16
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h19 : ¬ p false 1 4 := fun t => c122 h h13 h1 h18 t h4 h2
  exact c11527 h h18 h9 h0 h7 h2 h19 _x2 _x40 _x27 _x29
theorem c11751 (_x39 : ¬ p true 3 6) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c11746 h t _x40 _x27 _x29)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c11724 h t _x40 _x27 _x29)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h11 : ¬ p false 1 3 := fun t => c374 h h7 h9 h0 h2 t h10
  have h12 : ¬ p false 0 1 := fun t => c266 h h7 t h2 h0 h4 h10
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h12 t)
  have h14 : ¬ p true 0 3 := fun t => c11748 h t _x39 _x40 _x27 _x29
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : ¬ p false 1 6 := fun t => c364 h h7 h15 h4 h0 h2 t
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c11750 h t _x39 _x40 _x27 _x29)
  have h19 : ¬ p false 3 4 := fun t => c650 h h7 h18 h0 h3 t h10
  have h20 : ¬ p false 1 5 := fun t => c314 h h7 h18 h2 t h4 h10
  have h21 : ¬ p false 4 6 := fun t => c652 h h15 h18 h0 h3 t h10
  have h22 : ¬ p false 2 6 := fun t => c11737 h t h15 h12 h10 h18 h2 h3 h4 h5 h7 h9
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c16 h h19 t)
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c10 h h20 t)
  have h25 : p false 0 4 := Classical.byContradiction (fun t => c1270 h h12 h11 h20 h16 t h5 h19 h21)
  have h26 : p true 2 6 := Classical.byContradiction (fun t => c15 h h22 t)
  have h27 : ¬ p true 3 5 := fun t => c857 h h17 h24 t h23 h6 h26
  have h28 : ¬ p true 5 6 := fun t => c805 h h24 _x29 h23 h6 h26 t
  have h29 : ¬ p true 2 5 := fun t => c809 h h24 _x29 h23 h1 h26 t
  have h30 : ¬ p true 0 2 := fun t => c8578 h t h18 h4 h25 h3 h13 h0 h7 h6 h1 _x29
  have h31 : ¬ p false 2 3 := fun t => c722 h h7 h25 h3 h0 t h10
  have h32 : p true 0 4 := Classical.byContradiction (fun t => c1087 h h30 h14 t _x27 h29 h27 _x40 h28)
  have h33 : p true 2 3 := Classical.byContradiction (fun t => c12 h h31 t)
  exact c157 h h32 h13 _x29 h33 h26 h1
theorem c11752 (_x18 : p false 3 6) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c11751 h t _x40 _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 1 4 := fun t => c498 h h4 h6 h2 t h3 _x15
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : ¬ p true 2 6 := fun t => c169 h _x24 _x22 h8 h1 t h0
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c11724 h t _x40 _x27 _x29)
  have h11 : ¬ p true 0 2 := fun t => c165 h t _x22 _x29 h0 h10 h1
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : ¬ p true 1 2 := fun t => c149 h _x24 _x22 t h1 h10 h0
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c11746 h t _x40 _x27 _x29)
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h16 : ¬ p false 3 4 := fun t => c650 h h4 h12 h14 h2 t _x18
  have h17 : ¬ p false 1 5 := fun t => c314 h h4 h12 h3 t h15 _x18
  have h18 : ¬ p false 1 6 := fun t => c318 h h6 h12 h3 t _x18 h15
  have h19 : ¬ p false 0 4 := fun t => c660 h t h12 _x15 _x18 h15 h2
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h24 : ¬ p true 5 6 := fun t => c537 h _x24 _x22 h21 t h10 h20
  have h25 : ¬ p true 2 3 := fun t => c187 h _x24 _x22 h22 h10 h1 t
  exact c11168 h h24 h25 h11 h9 _x24 h0 h23 h22 h10 _x22 h13 _x29
theorem c11753 (_x10 : p false 1 5) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x3 : ¬ p false 0 3) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p false 3 6 := fun t => c11752 h t _x15 _x22 h0 _x40 _x27 _x29
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c11751 h t _x40 _x27 _x29)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 1 4 := fun t => c498 h h6 h8 h4 t h5 _x15
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : ¬ p true 2 6 := fun t => c169 h h0 _x22 h10 h3 t h2
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h13 : ¬ p false 1 3 := fun t => c378 h h6 h8 h12 t h5 _x15
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c11724 h t _x40 _x27 _x29)
  have h15 : ¬ p true 0 2 := fun t => c165 h t _x22 _x29 h2 h14 h3
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h17 : ¬ p true 1 2 := fun t => c149 h h0 _x22 t h3 h14 h2
  have h18 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h19 : ¬ p false 4 6 := fun t => c434 h h6 h16 h5 _x10 h4 t
  have h20 : ¬ p false 0 4 := fun t => c482 h h6 t h4 _x10 h5 _x15
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c1630 h _x3 h13 t h1 h20 h9 h18 h19)
  have h23 : ¬ p false 1 6 := fun t => c380 h h6 h8 h12 h22 h5 t
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h23 t)
  have h25 : ¬ p true 2 3 := fun t => c187 h h0 _x22 h24 h14 h3 t
  have h26 : p true 5 6 := Classical.byContradiction (fun t => c11168 h t h25 h15 h11 h0 h2 h21 h24 h14 _x22 h17 _x29)
  have h27 : ¬ p true 1 5 := fun t => c557 h h21 h0 _x29 t h26 h14
  have h28 : ¬ p true 3 5 := fun t => c577 h h21 h0 t h26 h24 h10
  exact c1556 h h15 h17 h25 h11 h7 h27 h28 _x40
theorem c11754 (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x8 : ¬ p false 1 3) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x24 : p true 0 3) (_x41 : p true 4 6) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : ¬ p true 2 3 := fun t => c187 h _x24 h0 h1 _x41 _x34 t
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : ¬ p false 4 6 := fun t => c626 h _x6 _x2 h3 _x17 _x19 t
  have h5 : ¬ p false 0 4 := fun t => c724 h _x6 t _x19 _x17 h3 _x15
  have h6 : ¬ p false 3 4 := fun t => c740 h _x6 _x5 _x19 t h3 _x15
  exact c1270 h _x1 _x8 _x10 _x11 h5 _x13 h6 h4
theorem c11755 (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c11724 h t _x40 _x27 _x29)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c11751 h t _x40 _x27 _x29)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 0 2 := fun t => c165 h t h3 _x29 h2 h1 h0
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c11746 h t _x40 _x27 _x29)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c11696 h t _x40 _x27 _x29)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h11 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 1 3 := fun t => c378 h h12 h14 h10 t h8 _x15
  have h16 : ¬ p false 1 4 := fun t => c498 h h12 h14 h9 t h8 _x15
  have h17 : ¬ p false 3 6 := fun t => c11752 h t _x15 h3 h6 _x40 _x27 _x29
  have h18 : ¬ p false 1 5 := fun t => c11753 h t _x15 h3 _x3 _x40 _x27 _x29
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11754 h t h18 h15 _x15 h5 _x1 h6 h1 h9 h10 h11 h0 h12 h14)
  have h20 : ¬ p false 2 3 := fun t => c380 h h12 h14 h10 t h8 h19
  have h21 : ¬ p false 0 4 := fun t => c484 h h12 t h9 h7 h8 h19
  have h22 : ¬ p false 4 6 := fun t => c438 h h14 h5 h8 h19 t h9
  exact c1630 h _x3 h15 h20 h17 h21 h16 h11 h22
theorem c11756 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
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
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p true 0 2 := fun t => c165 h t h11 _x29 h1 h3 h7
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h14 : ¬ p false 2 6 := fun t => c11755 h t _x1 _x3 _x40 _x27 _x29
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h16 : ¬ p true 0 4 := fun t => c163 h t h11 _x29 h1 h15 h7
  have h17 : ¬ p true 1 4 := fun t => c169 h h0 h11 t h7 h15 h1
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h20 : ¬ p false 5 6 := fun t => c466 h h8 h18 h19 h4 h2 t
  have h21 : ¬ p false 1 6 := fun t => c484 h h8 h18 h5 h2 h4 t
  have h22 : ¬ p false 2 3 := fun t => c130 h h10 h18 h19 h4 t h6
  have h23 : ¬ p false 1 3 := fun t => c72 h h18 h13 h4 t h6 h5
  have h24 : ¬ p false 3 4 := fun t => c74 h h10 h13 h4 h19 t h6
  have h25 : ¬ p false 4 6 := fun t => c494 h h8 h10 h2 h4 h19 t
  exact c1732 h _x3 h23 h22 h24 h21 h14 h25 h20
theorem c11757 (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x12 : ¬ p false 2 3) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x3 : ¬ p false 0 3) (_x7 : p false 1 2) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c378 h _x6 _x5 _x17 t _x7 _x15
  have h1 : ¬ p false 1 4 := fun t => c498 h _x6 _x5 _x19 t _x7 _x15
  exact c1630 h _x3 h0 _x12 _x18 _x4 h1 _x13 _x20
theorem c11758 (_x35 : p true 2 5) (_x30 : ¬ p true 1 4) (_x28 : ¬ p true 1 2) (_x25 : p true 0 4) (_x22 : ¬ p true 0 1) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) (_x26 : ¬ p true 0 5) : False := by
  have h0 : ¬ p true 3 5 := fun t => c649 h _x25 _x23 _x35 t _x39 _x41
  have h1 : ¬ p true 5 6 := fun t => c705 h _x25 _x24 _x39 t _x35 _x34
  exact c1348 h _x22 _x28 _x30 _x32 _x26 h0 _x40 h1
theorem c11759 (_x30 : ¬ p true 1 4) (_x28 : ¬ p true 1 2) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x22 : ¬ p true 0 1) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) : False := by
  have h0 : ¬ p true 2 5 := fun t => c11758 h t _x30 _x28 _x25 _x22 _x32 _x23 _x24 _x39 _x41 _x40 _x34 _x26
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c1351 h _x22 _x28 _x30 _x32 _x26 h0 t _x40)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c1349 h _x22 _x28 _x30 _x32 _x26 h0 _x40 t)
  exact c645 h _x24 _x23 _x34 _x41 h2 h1
end A5.SevenCert
