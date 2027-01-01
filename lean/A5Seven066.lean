import A5Seven065
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c14430 (_x22 : p true 0 1) (_x26 : p true 0 5) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c14428 h t _x37 _x29 _x7
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 4 6 := fun t => c556 h h5 h1 h2 h4 h3 t
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h9 : ¬ p false 3 6 := fun t => c584 h h5 h1 t h3 h4 h8
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : ¬ p false 0 6 := fun t => c562 h t h1 h10 h8 h4 h3
  have h12 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h15 : ¬ p true 4 5 := fun t => c391 h _x26 _x22 h14 h13 h7 t
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c560 h h5 h1 h2 t h3 h16
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : ¬ p true 2 5 := fun t => c14429 h t h18 _x22 _x26 h7 _x25 _x30 h0 h13 _x29 h14
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h21 : ¬ p false 0 2 := fun t => c98 h h5 t h20 h4 h2 h10
  have h22 : ¬ p false 2 4 := fun t => c112 h h5 h1 h2 h4 h20 t
  have h23 : ¬ p false 2 3 := fun t => c120 h h5 h1 t h20 h4 h8
  exact c1586 h h21 _x7 h23 h22 h11 h17 h9 h6
theorem c14431 (_x11 : ¬ p false 1 6) (_x14 : ¬ p false 2 5) (_x1 : p false 0 1) (_x26 : p true 0 5) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x4 : p false 0 4) (_x6 : ¬ p false 0 6) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c1576 h h0 _x7 t _x14 _x6 _x11 _x18 _x20)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c1581 h h0 _x7 t _x14 _x6 _x11 _x18 _x20)
  exact c14154 h h3 h2 _x9 _x3 _x1 _x20 _x26 _x4 _x10 _x8 h1
theorem c14432 (_x14 : ¬ p false 2 5) (_x1 : p false 0 1) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p false 3 6 := fun t => c584 h _x4 _x3 t _x21 _x10 _x9
  have h2 : ¬ p false 4 6 := fun t => c556 h _x4 _x3 _x8 _x10 _x21 t
  have h3 : ¬ p false 0 6 := fun t => c562 h t _x3 _x16 _x9 _x10 _x21
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c14431 h t _x14 _x1 h0 h1 h2 _x4 h3 _x9 _x3 _x10 _x8 _x7)
  have h5 : ¬ p false 3 5 := fun t => c546 h _x4 _x1 h4 _x21 t _x16
  have h6 : ¬ p false 4 5 := fun t => c548 h _x3 _x1 h4 _x21 t _x16
  exact c1868 h _x5 _x14 h5 h6 h3 _x15 h1 h2
theorem c14433 (_x5 : ¬ p false 0 5) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h1 : ¬ p true 0 3 := fun t => c14428 h t _x37 _x29 _x7
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 3 6 := fun t => c584 h h5 h2 t h0 h4 h3
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : ¬ p false 4 6 := fun t => c556 h h5 h2 h8 h4 h0 t
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h12 : ¬ p false 0 6 := fun t => c562 h t h2 h11 h3 h4 h0
  have h13 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h15 : ¬ p true 0 1 := fun t => c14430 h t h14 _x25 _x30 _x37 _x29 _x7
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h17 : ¬ p false 0 2 := fun t => c4881 h h5 h2 h16 t
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14432 h t h16 _x5 h5 h3 h2 h0 h4 h13 h11 h8 _x7)
  have h20 : ¬ p false 2 4 := fun t => c112 h h5 h2 h8 h4 h19 t
  have h21 : ¬ p false 2 3 := fun t => c120 h h5 h2 t h19 h4 h3
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h23 : ¬ p false 3 5 := fun t => c8548 h h5 h21 h3 h0 h6 h19 h16 t h12 h2
  have h24 : ¬ p true 3 5 := fun t => c643 h h14 h18 h22 h10 h7 t
  exact c17 h h23 h24
theorem c14435 (_x14 : ¬ p false 2 5) (_x11 : ¬ p false 1 6) (_x5 : p false 0 5) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x6 : ¬ p false 0 6) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c14411 h _x14 _x18 _x9 _x6 _x11 t _x20 _x5 _x10 _x16 _x7)
  have h1 : ¬ p false 0 2 := fun t => c94 h _x5 t h0 _x16 _x8 _x10
  have h2 : ¬ p false 2 3 := fun t => c118 h _x5 _x3 t h0 _x9 _x10
  exact c1581 h h1 _x7 h2 _x14 _x6 _x11 _x18 _x20
theorem c14436 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h3 : ¬ p true 0 3 := fun t => c14428 h t _x37 _x29 _x7
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p false 0 6 := fun t => c562 h t h4 h0 h5 h1 h2
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : ¬ p false 4 6 := fun t => c556 h h8 h4 h7 h1 h2 t
  have h10 : ¬ p false 3 6 := fun t => c584 h h8 h4 t h2 h1 h5
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c14433 h t _x25 _x30 _x37 _x29 _x7)
  have h12 : ¬ p false 1 6 := fun t => c564 h h11 h4 h0 h5 t h2
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14435 h t h12 h11 h10 h9 h6 h5 h4 h1 h0 h7 _x7)
  have h14 : ¬ p false 2 4 := fun t => c110 h h11 h4 h7 h5 t h13
  have h15 : ¬ p false 0 2 := fun t => c98 h h8 t h13 h1 h7 h0
  have h16 : ¬ p false 2 3 := fun t => c132 h h11 h8 h5 h7 t h13
  exact c1586 h h15 _x7 h16 h14 h6 h12 h10 h9
theorem c14437 (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x3 : p false 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 1 := fun t => c536 h _x3 t _x10 _x21 _x20 _x16
  have h1 : ¬ p false 0 4 := fun t => c556 h t _x3 _x8 _x10 _x21 _x20
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c14350 h _x20 h0 _x14 t _x5 _x21 _x10 _x15 _x27 _x16 _x8 _x7)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c919 h h0 h1 _x5 _x6 _x7 t _x14 _x15)
  exact c792 h _x10 _x8 h3 h2 _x20 _x21
theorem c14438 (_x1 : ¬ p false 0 1) (_x11 : p false 1 6) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x3 : p false 0 3) (_x21 : p false 5 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 4 5 := fun t => c391 h h0 h3 h2 h1 _x41 t
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p false 0 4 := fun t => c560 h t _x3 _x8 _x11 _x21 h5
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c918 h _x1 h6 _x5 _x6 _x7 t _x14 _x15)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c919 h _x1 h6 _x5 _x6 _x7 t _x14 _x15)
  exact c790 h _x11 _x8 h8 h7 h5 _x21
theorem c14439 (_x14 : ¬ p false 2 5) (_x5 : ¬ p false 0 5) (_x25 : p true 0 4) (_x30 : ¬ p true 1 4) (_x24 : ¬ p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p false 0 6 := fun t => c562 h t h2 h1 h3 _x10 _x21
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p false 4 6 := fun t => c14437 h t _x14 _x5 h4 h2 _x21 _x10 _x15 _x27 h1 _x8 _x7
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p true 1 5 := fun t => c489 h h0 _x25 h9 h5 h6 t
  have h11 : ¬ p true 1 6 := fun t => c487 h h0 _x25 h9 t h6 h7
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c14438 h t h12 h9 _x14 _x5 h4 h2 _x21 _x15 _x8 _x7)
  have h14 : ¬ p false 4 5 := fun t => c548 h h2 h13 h12 _x21 t h1
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h16 : ¬ p true 0 1 := fun t => c391 h h0 t h6 h5 h9 h15
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c14253 h t h11 h16 h7 _x24 h10 h9 _x30 h0 _x25 _x37)
  have h18 : ¬ p false 0 2 := fun t => c12544 h h17 _x14 _x15 _x25 t h13 h8
  have h19 : ¬ p true 2 3 := fun t => c727 h h0 _x25 h9 h5 t h17
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h18 t)
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c1245 h h16 _x30 h10 h11 _x24 h19 _x37 t)
  exact c661 h _x25 h20 h5 h21 h17 h15
theorem c14440 (_x20 : p false 4 6) (_x14 : p false 2 5) (_x5 : ¬ p false 0 5) (_x25 : p true 0 4) (_x30 : ¬ p true 1 4) (_x3 : p false 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p false 0 2 := fun t => c100 h _x3 t _x14 _x10 h1 h0
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 0 1 := fun t => c536 h _x3 t _x10 _x21 _x20 h0
  have h7 : ¬ p false 0 4 := fun t => c556 h t _x3 _x8 _x10 _x21 _x20
  have h8 : ¬ p false 2 3 := fun t => c796 h h1 _x8 t _x14 _x21 _x20
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c14357 h h1 _x3 h7 _x20 h6 _x14 t _x5 _x21 _x10 _x15 h0 _x8 _x7)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h12 : ¬ p false 1 6 := fun t => c802 h t _x8 h0 h10 _x14 _x21
  have h13 : ¬ p false 3 6 := fun t => c824 h h1 _x8 t _x21 _x14 h10
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h16 : ¬ p true 2 4 := fun t => c183 h _x25 h9 h14 h15 h11 t
  have h17 : ¬ p true 4 6 := fun t => c145 h _x25 h9 h5 h11 h15 t
  have h18 : ¬ p true 2 5 := fun t => c303 h h4 h9 h14 h15 h11 t
  have h19 : ¬ p true 5 6 := fun t => c265 h h4 h9 h5 h11 h15 t
  exact c10030 h h14 h11 h16 _x30 h18 _x37 h19 h5 h3 h15 h17 h4
theorem c14441 (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) (_x5 : ¬ p false 0 5) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 0 2 := fun t => c100 h _x3 t _x14 _x10 _x9 _x16
  have h1 : ¬ p false 0 4 := fun t => c112 h t _x3 _x8 _x10 _x14 _x13
  have h2 : ¬ p false 1 6 := fun t => c802 h t _x8 _x16 _x13 _x14 _x21
  have h3 : ¬ p false 3 6 := fun t => c824 h _x9 _x8 t _x21 _x14 _x13
  exact c1126 h _x1 h0 h1 _x5 h2 _x15 h3 _x20
theorem c14442 (_x1 : ¬ p false 0 1) (_x5 : ¬ p false 0 5) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h4 : ¬ p true 0 3 := fun t => c14428 h t _x37 _x29 _x7
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c14436 h t _x30 _x37 _x29 _x7)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14439 h t _x5 h6 _x30 h4 h3 h2 h1 h7 _x37 h0 _x7)
  have h9 : ¬ p false 4 6 := fun t => c14440 h t h8 _x5 h6 _x30 h5 h3 h2 h1 _x37 h0 _x7
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h14 : ¬ p false 0 6 := fun t => c562 h t h5 h12 h13 h2 h3
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h18 : ¬ p true 4 5 := fun t => c391 h h11 h17 h16 h15 h10 t
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h20 : ¬ p false 2 4 := fun t => c14441 h t _x1 h9 h8 _x5 h13 h5 h3 h2 h1 h12 h0
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h22 : ¬ p true 5 6 := fun t => c385 h h11 h17 h16 h21 h10 t
  have h23 : ¬ p true 1 6 := fun t => c13583 h h10 h4 h6 h21 h22 h11 h17 t h7 _x37 _x29 h16
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  have h25 : ¬ p false 2 3 := fun t => c834 h h24 h13 h12 t h8 h3
  have h26 : ¬ p false 0 4 := fun t => c560 h t h5 h0 h24 h3 h19
  exact c920 h _x1 h26 _x5 h14 _x7 h25 h20 h1
theorem c14443 (_x11 : ¬ p false 1 6) (_x13 : ¬ p false 2 4) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) (_x26 : p true 0 5) (_x6 : ¬ p false 0 6) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : ¬ p true 4 5 := fun t => c439 h _x26 h1 h2 h3 h0 t
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p false 3 6 := fun t => c520 h _x3 _x1 _x9 h5 _x21 t
  have h7 : ¬ p false 2 3 := fun t => c54 h _x3 _x1 _x9 h5 _x14 t
  exact c1586 h _x2 _x7 h7 _x13 _x6 _x11 h6 _x20
theorem c14444 (_x5 : ¬ p false 0 5) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c14436 h t _x30 _x37 _x29 _x7)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h4 : ¬ p true 0 3 := fun t => c14428 h t _x37 _x29 _x7
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : ¬ p false 0 6 := fun t => c562 h t h5 h1 h6 h2 h3
  have h8 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14439 h t _x5 h0 _x30 h4 h3 h2 h8 h10 _x37 h11 _x7)
  have h15 : ¬ p false 0 2 := fun t => c100 h h5 t h14 h2 h6 h1
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : ¬ p false 4 6 := fun t => c14440 h t h14 _x5 h0 _x30 h5 h3 h2 h8 _x37 h11 _x7
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h19 : ¬ p true 1 5 := fun t => c489 h h13 h0 h18 h9 h12 t
  have h20 : p false 0 1 := Classical.byContradiction (fun t => c14442 h t _x5 _x30 _x37 _x29 _x7)
  have h21 : ¬ p false 2 4 := fun t => c60 h h5 h20 h2 h14 t h1
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h21 t)
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c14443 h t h21 h20 h17 h15 h14 h13 h7 h6 h5 h3 _x7)
  have h24 : ¬ p false 4 5 := fun t => c548 h h5 h20 h23 h3 t h1
  have h25 : p true 4 5 := Classical.byContradiction (fun t => c19 h h24 t)
  have h26 : ¬ p true 1 6 := fun t => c501 h h10 h13 h25 h22 h12 t
  have h27 : ¬ p true 0 1 := fun t => c391 h h13 t h12 h9 h18 h25
  exact c14268 h h25 h16 h4 h27 h19 h26 h22 _x30 h13 h0 h9 h10 _x37 h12
theorem c14445 (_x14 : ¬ p false 2 5) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c14428 h t _x37 _x29 _x7
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c14444 h t _x30 _x37 _x29 _x7)
  have h6 : ¬ p false 1 6 := fun t => c564 h h5 h1 h2 h3 t h4
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : ¬ p false 4 6 := fun t => c552 h h5 h1 h8 h3 t h4
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c14436 h t _x30 _x37 _x29 _x7)
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h13 : ¬ p false 0 6 := fun t => c562 h t h1 h2 h3 h12 h4
  have h14 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c14435 h _x14 h6 h5 t h9 h13 h3 h1 h12 h2 h8 _x7)
  have h20 : ¬ p true 0 5 := fun t => c487 h t h11 h10 h7 h17 h18
  have h21 : ¬ p true 4 5 := fun t => c485 h h16 h11 t h18 h17 h7
  have h22 : ¬ p false 0 1 := fun t => c516 h h5 t h3 h2 h19 h4
  have h23 : ¬ p true 0 1 := fun t => c12315 h h21 h0 _x29 h20 h11 _x37 h5 h15 h12 t h10 h17
  exact c1 h h22 h23
theorem c14446 (_x22 : p true 0 1) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x5 : p false 0 5) (_x25 : p true 0 4) (_x24 : ¬ p true 0 3) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c14289 h _x22 _x32 _x24 _x34 _x25 t _x36 _x27 _x37 _x29 _x28
  have h1 : ¬ p true 0 5 := fun t => c13583 h _x41 _x24 _x25 _x34 h0 t _x22 _x32 _x27 _x37 _x29 _x28
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c12315 h t _x24 _x29 h1 _x25 _x37 _x5 _x36 _x10 _x22 _x41 _x28)
  have h3 : ¬ p true 1 5 := fun t => c483 h _x27 _x25 h2 t _x28 _x36
  have h4 : ¬ p true 2 5 := fun t => c387 h _x27 _x22 _x28 t h2 _x41
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c1700 h _x24 _x29 _x37 t h1 h3 h4 h0)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c1710 h _x24 _x29 t _x37 h1 h3 h4 h0)
  exact c145 h _x25 _x22 _x28 h6 h5 _x41
theorem c14447 (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c14428 h t _x37 _x29 _x7
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h4 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h11 : ¬ p false 0 6 := fun t => c562 h t h1 h7 h10 h3 h2
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c14436 h t _x30 _x37 _x29 _x7)
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c14444 h t _x30 _x37 _x29 _x7)
  have h14 : ¬ p false 4 6 := fun t => c552 h h13 h1 h8 h10 t h2
  have h15 : ¬ p false 1 6 := fun t => c564 h h13 h1 h7 h10 t h2
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14445 h t _x30 _x37 _x29 _x7)
  have h19 : ¬ p false 2 4 := fun t => c110 h h13 h1 h8 h10 t h18
  have h20 : ¬ p false 0 2 := fun t => c100 h h1 t h18 h3 h10 h7
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h22 : ¬ p true 0 1 := fun t => c14446 h t h21 h17 h16 h13 h12 h0 h3 h5 h6 _x37 _x29 h9
  have h23 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h22)
  have h24 : ¬ p false 3 6 := fun t => c516 h h13 h23 h10 h7 t h2
  have h25 : ¬ p false 2 3 := fun t => c50 h h13 h23 h10 h7 t h18
  exact c1586 h h20 _x7 h25 h19 h11 h15 h24 h14
theorem c14448 (_x4 : p false 0 4) (_x26 : p true 0 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c14447 h t _x37 _x29 _x7)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : ¬ p true 4 5 := fun t => c499 h h2 _x26 t h1 h0 h4
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p true 0 3 := fun t => c14428 h t _x37 _x29 _x7
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : ¬ p false 0 6 := fun t => c594 h t _x4 h11 h12 h10 h9
  have h14 : ¬ p false 4 6 := fun t => c556 h _x4 h8 h12 h10 h9 t
  have h15 : ¬ p false 1 6 := fun t => c560 h _x4 h8 h12 t h9 h6
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h17 : ¬ p true 2 5 := fun t => c495 h h2 _x26 t h0 h1 h16
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h19 : ¬ p false 0 2 := fun t => c98 h _x4 t h18 h10 h12 h11
  have h20 : ¬ p false 2 4 := fun t => c112 h _x4 h8 h12 h10 h18 t
  have h21 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h22 : ¬ p true 1 5 := fun t => c463 h _x26 h21 h4 h16 h1 t
  have h23 : ¬ p true 5 6 := fun t => c433 h _x26 h21 h0 h1 h16 t
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c1697 h h7 _x29 _x37 t h22 h17 h5 h23)
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c1707 h h7 _x29 t _x37 h22 h17 h5 h23)
  have h26 : ¬ p true 0 1 := fun t => c177 h h21 t h1 h16 h24 h25
  have h27 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h26)
  have h28 : ¬ p false 3 6 := fun t => c534 h _x4 h27 h10 h9 t h11
  have h29 : ¬ p false 2 3 := fun t => c36 h _x4 h27 h12 t h18 h6
  exact c1586 h h19 _x7 h29 h20 h13 h15 h28 h14
theorem c14449 (_x14 : ¬ p false 2 5) (_x25 : p true 0 4) (_x5 : ¬ p false 0 5) (_x30 : p true 1 4) (_x3 : p false 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : ¬ p true 4 5 := fun t => c499 h _x27 h2 t _x30 h0 h1
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p true 1 6 := fun t => c473 h h2 _x25 _x30 t h1 h5
  have h7 : ¬ p true 4 6 := fun t => c495 h _x27 h2 h5 h0 _x30 t
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h10 : ¬ p false 0 1 := fun t => c548 h _x3 t h8 _x21 h4 _x16
  have h11 : ¬ p false 0 6 := fun t => c13022 h _x21 _x10 h8 _x15 h10 h4 _x16 h9 _x7 _x8 t
  exact c14437 h h9 _x14 _x5 h11 _x3 _x21 _x10 _x15 _x27 _x16 _x8 _x7
theorem c14450 (_x13 : p false 2 4) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c792 h _x10 _x8 t _x13 _x20 _x21
  have h1 : ¬ p false 3 6 := fun t => c822 h _x10 _x8 t _x20 _x13 _x14
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  exact c251 h _x27 _x25 _x30 _x28 h2 h3
theorem c14451 (_x32 : p true 1 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x26 : p true 0 5) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c469 h _x26 _x25 _x30 _x28 _x36 t
  have h1 : ¬ p true 4 5 := fun t => c499 h _x27 _x26 t _x30 _x28 _x36
  have h2 : ¬ p true 2 5 := fun t => c473 h _x26 _x25 _x30 _x32 _x36 t
  have h3 : ¬ p true 1 5 := fun t => c481 h _x26 _x25 _x34 _x36 _x32 t
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c1697 h _x24 _x29 _x37 t h3 h2 h1 h0)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c1707 h _x24 _x29 t _x37 h3 h2 h1 h0)
  exact c251 h _x27 _x25 _x30 _x28 h5 h4
theorem c14452 (_x20 : p false 4 6) (_x5 : ¬ p false 0 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h6 : ¬ p true 0 3 := fun t => c14428 h t _x37 _x29 _x7
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c14447 h t _x37 _x29 _x7)
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h10 : ¬ p false 0 4 := fun t => c14448 h t h9 _x37 _x29 _x7
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14449 h t h11 _x5 h8 h7 h5 h4 h3 h2 h1 h0 _x7)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h15 : ¬ p true 4 5 := fun t => c499 h h2 h9 t h8 h13 h14
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : ¬ p false 0 1 := fun t => c536 h h7 t h4 h5 _x20 h1
  have h18 : ¬ p false 0 6 := fun t => c554 h t h7 h0 h4 h16 _x20
  have h19 : ¬ p false 2 4 := fun t => c14450 h t _x20 h12 h11 h8 h5 h4 h2 h0 h13
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c920 h h17 h10 _x5 h18 _x7 t h19 h3)
  have h22 : ¬ p true 1 6 := fun t => c14451 h t h20 h11 h9 h8 h6 h14 h2 _x37 _x29 h13
  have h23 : ¬ p false 1 6 := fun t => c850 h t h4 h12 h21 h1 _x20
  exact c11 h h23 h22
theorem c14453 (_x5 : ¬ p false 0 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c14447 h t _x37 _x29 _x7)
  have h1 : ¬ p true 0 3 := fun t => c14428 h t _x37 _x29 _x7
  have h2 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h7 : ¬ p true 4 5 := fun t => c499 h h4 h6 t h0 h5 h3
  have h8 : ¬ p false 0 4 := fun t => c14448 h t h6 _x37 _x29 _x7
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p true 5 6 := fun t => c469 h h6 h9 h0 h5 h3 t
  have h11 : ¬ p false 4 6 := fun t => c14452 h t _x5 _x37 _x29 _x7
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p true 1 5 := fun t => c489 h h6 h9 h12 h3 h5 t
  have h14 : ¬ p true 2 5 := fun t => c495 h h4 h6 t h5 h0 h12
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c1697 h h1 _x29 _x37 t h13 h14 h7 h10)
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c1707 h h1 _x29 t _x37 h13 h14 h7 h10)
  exact c251 h h4 h9 h0 h5 h16 h15
theorem c14454 (_x13 : p false 2 4) (_x40 : ¬ p true 4 5) (_x22 : p true 0 1) (_x35 : p true 2 5) (_x41 : p true 4 6) (_x26 : ¬ p true 0 5) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x10 : p false 1 5) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 0 2 := fun t => c94 h _x5 t _x13 h0 h1 _x10
  have h3 : ¬ p false 2 3 := fun t => c136 h _x5 _x4 _x13 t h1 _x10
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h6 : ¬ p true 5 6 := fun t => c405 h h4 _x22 _x30 _x41 t _x35
  have h7 : ¬ p true 1 5 := fun t => c451 h _x27 h4 _x35 t _x30 _x41
  have h8 : ¬ p true 3 6 := fun t => c177 h h4 _x22 _x30 _x41 t h5
  exact c1699 h _x24 _x29 _x37 h8 _x26 h7 _x40 h6
theorem c14455 (_x40 : ¬ p true 4 5) (_x22 : p true 0 1) (_x29 : ¬ p true 1 3) (_x35 : p true 2 5) (_x41 : p true 4 6) (_x26 : ¬ p true 0 5) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x10 : p false 1 5) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) : False := by
  have h0 : ¬ p false 2 4 := fun t => c14454 h t _x40 _x22 _x35 _x41 _x26 _x4 _x5 _x30 _x24 _x10 _x27 _x37 _x29
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h h0 t)
  have h2 : ¬ p true 1 5 := fun t => c407 h _x27 _x22 t _x35 h1 _x41
  have h3 : ¬ p true 5 6 := fun t => c395 h _x27 _x22 _x30 h1 _x35 t
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c1709 h _x24 _x29 t _x37 _x26 h2 _x40 h3)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c1699 h _x24 _x29 _x37 t _x26 h2 _x40 h3)
  exact c167 h _x27 _x22 _x30 h1 h4 h5
theorem c14456 (_x22 : p true 0 1) (_x35 : p true 2 5) (_x41 : p true 4 6) (_x26 : ¬ p true 0 5) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x10 : p false 1 5) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c387 h _x27 _x22 _x28 _x35 t _x41
  exact c14455 h h0 _x22 _x29 _x35 _x41 _x26 _x4 _x5 _x30 _x24 _x10 _x27 _x37
theorem c14457 (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c14428 h t _x37 _x29 _x7
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h5 : ¬ p false 4 6 := fun t => c556 h _x4 h1 h2 h4 h3 t
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c14453 h t _x37 _x29 _x7)
  have h9 : ¬ p false 1 6 := fun t => c596 h h8 _x4 h7 h2 t h3
  have h10 : ¬ p true 0 5 := fun t => c14448 h _x4 t _x37 _x29 _x7
  have h11 : ¬ p false 0 6 := fun t => c594 h t _x4 h7 h2 h4 h3
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c14447 h t _x37 _x29 _x7)
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h16 : ¬ p true 0 1 := fun t => c14456 h t h15 h6 h10 _x4 h8 h12 h0 h4 h13 _x37 _x29 h14
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h18 : ¬ p false 3 6 := fun t => c534 h _x4 h17 h4 h3 t h7
  have h19 : ¬ p false 0 2 := fun t => c4881 h _x4 h1 h17 t
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c1581 h h19 _x7 t _x14 h11 h9 h18 h5)
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c1576 h h19 _x7 t _x14 h11 h9 h18 h5)
  exact c136 h h8 _x4 h21 h20 h2 h4
theorem c14458 (_x40 : p true 4 5) (_x35 : ¬ p true 2 5) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x26 : ¬ p true 0 5) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c401 h _x23 _x22 _x30 _x40 t _x36
  have h1 : ¬ p true 1 5 := fun t => c413 h _x23 _x22 t _x40 _x41 _x36
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c1700 h _x24 _x29 _x37 t _x26 h1 _x35 h0)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c1710 h _x24 _x29 t _x37 _x26 h1 _x35 h0)
  exact c167 h _x27 _x22 _x30 _x34 h3 h2
theorem c14459 (_x33 : ¬ p true 2 3) (_x40 : ¬ p true 4 5) (_x35 : ¬ p true 2 5) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x23 : p true 0 2) (_x26 : ¬ p true 0 5) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c14173 h _x30 _x26 _x23 _x40 _x34 _x33 _x24 _x22 t _x27 _x37 _x29
  exact c1708 h _x24 _x29 _x33 _x37 _x26 _x35 _x40 h0
theorem c14460 (_x40 : ¬ p true 4 5) (_x35 : ¬ p true 2 5) (_x29 : ¬ p true 1 3) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x23 : p true 0 2) (_x26 : ¬ p true 0 5) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c14459 h t _x40 _x35 _x22 _x34 _x23 _x26 _x30 _x24 _x27 _x37 _x29)
  have h1 : ¬ p true 3 6 := fun t => c167 h _x27 _x22 _x30 _x34 h0 t
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c1701 h _x24 _x29 _x37 h1 _x26 t _x35 _x40)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c1698 h _x24 _x29 _x37 h1 _x26 _x35 _x40 t)
  exact c443 h _x27 _x23 _x34 _x30 h2 h3
theorem c14461 (_x35 : ¬ p true 2 5) (_x22 : p true 0 1) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x26 : ¬ p true 0 5) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) : False := by
  have h0 : ¬ p true 4 5 := fun t => c14458 h t _x35 _x22 _x34 _x23 _x41 _x26 _x30 _x24 _x36 _x27 _x37 _x29
  exact c14460 h h0 _x35 _x29 _x22 _x34 _x23 _x26 _x30 _x24 _x27 _x37
theorem c14462 (_x22 : p true 0 1) (_x34 : p true 2 4) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x26 : ¬ p true 0 5) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 5 := fun t => c14456 h _x22 t _x41 _x26 _x4 _x5 _x30 _x24 _x10 _x27 _x37 _x29 _x28
  exact c14461 h h0 _x22 _x29 _x34 _x23 _x41 _x26 _x30 _x24 _x36 _x27 _x37
theorem c14463 (_x4 : p false 0 4) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c14453 h t _x37 _x29 _x7)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c14447 h t _x37 _x29 _x7)
  have h2 : ¬ p true 0 3 := fun t => c14428 h t _x37 _x29 _x7
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h6 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p false 0 6 := fun t => c594 h t _x4 h9 h10 h5 h4
  have h13 : ¬ p false 4 6 := fun t => c556 h _x4 h3 h10 h5 h4 t
  have h14 : ¬ p true 0 5 := fun t => c14448 h _x4 t _x37 _x29 _x7
  have h15 : ¬ p false 1 6 := fun t => c596 h h0 _x4 h9 h10 t h4
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14457 h t _x4 _x37 _x29 _x7)
  have h18 : ¬ p false 0 2 := fun t => c98 h _x4 t h17 h5 h10 h9
  have h19 : ¬ p false 2 4 := fun t => c112 h _x4 h3 h10 h5 h17 t
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h18 t)
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h22 : ¬ p true 0 1 := fun t => c14462 h t h21 h20 h16 h14 _x4 h0 h1 h2 h5 h7 h8 _x37 _x29 h11
  have h23 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h22)
  have h24 : ¬ p false 3 6 := fun t => c534 h _x4 h23 h5 h4 t h9
  have h25 : ¬ p false 2 3 := fun t => c58 h _x4 h23 h5 h17 t h9
  exact c1586 h h18 _x7 h25 h19 h12 h15 h24 h13
theorem c14464 (_x20 : p false 4 6) (_x35 : p true 2 5) (_x25 : p true 0 4) (_x5 : p false 0 5) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c467 h _x27 _x25 _x30 _x28 _x35 t
  have h1 : ¬ p true 1 5 := fun t => c471 h _x27 _x25 _x30 t _x35 _x36
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p false 0 1 := fun t => c504 h _x5 t h4 h3 _x20 _x21
  have h6 : ¬ p false 1 6 := fun t => c568 h _x5 h2 h3 _x20 t _x10
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h9 : ¬ p true 4 5 := fun t => c421 h _x25 h7 h8 _x36 _x35 t
  have h10 : ¬ p true 0 5 := fun t => c473 h t _x25 _x30 h8 _x36 _x35
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c1709 h _x24 _x29 t _x37 h10 h1 h9 h0)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c1699 h _x24 _x29 _x37 t h10 h1 h9 h0)
  exact c251 h _x27 _x25 _x30 _x28 h11 h12
theorem c14465 (_x22 : p true 0 1) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x25 : p true 0 4) (_x5 : p false 0 5) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c495 h _x27 t _x35 _x28 _x30 _x41
  have h1 : ¬ p true 4 5 := fun t => c399 h _x27 _x22 _x30 t _x35 _x36
  exact c12315 h h1 _x24 _x29 h0 _x25 _x37 _x5 _x36 _x10 _x22 _x41 _x28
theorem c14466 (_x11 : p false 1 6) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x21 : p false 5 6) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 4 := fun t => c564 h _x5 _x3 _x16 t _x11 _x21
  have h1 : ¬ p false 4 5 := fun t => c548 h _x3 _x1 _x11 _x21 t _x16
  exact c1474 h _x2 _x7 _x14 _x15 _x4 h0 h1 _x20
theorem c14467 (_x40 : ¬ p true 4 5) (_x26 : ¬ p true 0 5) (_x42 : ¬ p true 5 6) (_x31 : ¬ p true 1 5) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c1709 h _x24 _x29 t _x37 _x26 _x31 _x40 _x42)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c1699 h _x24 _x29 _x37 t _x26 _x31 _x40 _x42)
  exact c251 h _x27 _x25 _x30 _x28 h0 h1
theorem c14468 (_x14 : ¬ p false 2 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 4 := fun t => c14463 h t _x37 _x29 _x7
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c14453 h t _x37 _x29 _x7)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c14447 h t _x37 _x29 _x7)
  have h4 : ¬ p true 0 3 := fun t => c14428 h t _x37 _x29 _x7
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h8 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h15 : ¬ p true 1 5 := fun t => c471 h h10 h1 h3 t h14 h9
  have h16 : ¬ p true 5 6 := fun t => c467 h h10 h1 h3 h13 h14 t
  have h17 : ¬ p false 4 6 := fun t => c14464 h t h14 h1 h2 h3 h4 h6 h7 h9 h10 _x37 _x29 h13
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h19 : ¬ p true 0 5 := fun t => c495 h h10 t h14 h13 h3 h18
  have h20 : ¬ p true 0 1 := fun t => c14465 h t h18 h14 h1 h2 h3 h4 h7 h9 h10 _x37 _x29 h13
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h20)
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c14467 h t h19 h16 h15 h1 h3 h4 h10 _x37 _x29 h13)
  have h23 : ¬ p true 1 6 := fun t => c485 h h10 h1 h22 h14 h13 t
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  have h25 : ¬ p false 1 4 := fun t => c564 h h2 h5 h11 t h24 h6
  have h26 : ¬ p false 4 5 := fun t => c548 h h5 h21 h24 h6 t h11
  have h27 : p false 0 2 := Classical.byContradiction (fun t => c14466 h h24 t h21 h17 _x14 h0 h2 h5 h6 h8 h11 _x7)
  have h28 : p false 2 3 := Classical.byContradiction (fun t => c1464 h _x7 t _x14 h8 h0 h25 h26 h17)
  exact c324 h h2 h27 h28 h12 h24 h6
theorem c14469 (_x20 : p false 4 6) (_x14 : p false 2 5) (_x25 : p true 0 4) (_x5 : p false 0 5) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 0 1 := fun t => c504 h _x5 t h2 h1 _x20 _x21
  have h4 : ¬ p false 1 6 := fun t => c568 h _x5 h0 h1 _x20 t _x10
  have h5 : ¬ p false 0 2 := fun t => c656 h h0 t _x14 _x21 _x20 h1
  have h6 : ¬ p false 2 4 := fun t => c14450 h t _x20 _x14 _x25 _x30 _x21 _x10 _x27 h2 _x28
  have h7 : ¬ p true 2 5 := fun t => c14464 h _x20 t _x25 _x5 _x30 _x24 _x21 _x10 _x36 _x27 _x37 _x29 _x28
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h12 : ¬ p true 5 6 := fun t => c14289 h h8 h9 _x24 h11 _x25 t _x36 _x27 _x37 _x29 _x28
  have h13 : ¬ p true 0 5 := fun t => c14451 h h9 h11 _x25 t _x30 _x24 _x36 _x27 _x37 _x29 _x28
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c14460 h t h7 _x29 h8 h11 h10 h13 _x30 _x24 _x27 _x37)
  have h15 : ¬ p true 1 5 := fun t => c483 h _x27 _x25 h14 t _x28 _x36
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c1700 h _x24 _x29 _x37 t h13 h15 h7 h12)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c1710 h _x24 _x29 t _x37 h13 h15 h7 h12)
  exact c251 h _x27 _x25 _x30 _x28 h17 h16
theorem c14470 (_x26 : p true 0 5) (_x41 : p true 4 6) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c499 h _x27 _x26 t _x30 _x28 _x36
  have h1 : ¬ p true 5 6 := fun t => c469 h _x26 _x25 _x30 _x28 _x36 t
  have h2 : ¬ p true 2 5 := fun t => c495 h _x27 _x26 t _x28 _x30 _x41
  have h3 : ¬ p true 1 5 := fun t => c489 h _x26 _x25 _x41 _x36 _x28 t
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c1707 h _x24 _x29 t _x37 h3 h2 h0 h1)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c1697 h _x24 _x29 _x37 t h3 h2 h0 h1)
  exact c251 h _x27 _x25 _x30 _x28 h4 h5
theorem c14471 (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h2 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : ¬ p true 0 3 := fun t => c14428 h t _x37 _x29 _x7
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c14447 h t _x37 _x29 _x7)
  have h6 : ¬ p false 0 4 := fun t => c14463 h t _x37 _x29 _x7
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c14453 h t _x37 _x29 _x7)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14468 h t _x37 _x29 _x7)
  have h12 : ¬ p false 4 6 := fun t => c14469 h t h11 h7 h10 h5 h4 h9 h8 h3 h1 _x37 _x29 h0
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : ¬ p true 0 5 := fun t => c14470 h t h13 h7 h5 h4 h3 h1 _x37 _x29 h0
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h18 : ¬ p true 1 5 := fun t => c471 h h1 h7 h5 t _x35 h3
  have h19 : ¬ p true 5 6 := fun t => c467 h h1 h7 h5 h0 _x35 t
  have h20 : ¬ p true 0 1 := fun t => c14465 h t h13 _x35 h7 h10 h5 h4 h8 h3 h1 _x37 _x29 h0
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c14467 h t h14 h19 h18 h7 h5 h4 h1 _x37 _x29 h0)
  have h22 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h20)
  have h23 : ¬ p true 1 6 := fun t => c485 h h1 h7 h21 _x35 h0 t
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  have h25 : ¬ p false 1 4 := fun t => c564 h h10 h15 h16 t h24 h9
  have h26 : ¬ p false 0 2 := fun t => c336 h h15 t h11 h9 h24 h17
  have h27 : ¬ p false 4 5 := fun t => c548 h h15 h22 h24 h9 t h16
  have h28 : ¬ p false 2 3 := fun t => c306 h h15 h22 h24 h9 h11 t
  exact c1479 h h26 _x7 h28 h2 h6 h25 h27 h12
theorem c14472 (_x22 : p true 0 1) (_x35 : ¬ p true 2 5) (_x41 : p true 4 6) (_x25 : p true 0 4) (_x5 : p false 0 5) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c14470 h t _x41 _x25 _x30 _x24 _x36 _x27 _x37 _x29 _x28
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c12315 h t _x24 _x29 h0 _x25 _x37 _x5 _x36 _x10 _x22 _x41 _x28)
  have h2 : ¬ p true 1 5 := fun t => c483 h _x27 _x25 h1 t _x28 _x36
  have h3 : ¬ p true 5 6 := fun t => c393 h _x25 _x22 _x28 _x36 t h1
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c1700 h _x24 _x29 _x37 t h0 h2 _x35 h3)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c1710 h _x24 _x29 t _x37 h0 h2 _x35 h3)
  exact c251 h _x27 _x25 _x30 _x28 h5 h4
theorem c14473 (_x2 : p false 0 2) (_x11 : ¬ p false 1 6) (_x13 : ¬ p false 2 4) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p false 1 4 := fun t => c100 h _x3 _x2 _x14 _x10 t _x16
  have h3 : ¬ p false 3 6 := fun t => c284 h _x2 _x1 _x8 t _x21 _x14
  have h4 : ¬ p false 4 5 := fun t => c40 h _x2 _x1 _x8 _x16 t _x14
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c1831 h _x4 h2 _x13 h4 t _x11 _x15 h3)
  have h6 : ¬ p false 2 3 := fun t => c274 h h5 _x1 _x8 t _x14 _x21
  exact c12550 h h3 h1 h2 _x16 h6 h0 _x10 _x1 _x20 _x7 h5
theorem c14474 (_x42 : ¬ p true 5 6) (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c1700 h _x24 _x29 _x37 t _x26 _x31 _x35 _x42)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c1710 h _x24 _x29 t _x37 _x26 _x31 _x35 _x42)
  exact c251 h _x27 _x25 _x30 _x28 h1 h0
theorem c14475 (_x2 : p false 0 2) (_x13 : ¬ p false 2 4) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 6 := fun t => c336 h _x3 _x2 _x14 _x21 t _x8
  exact c14473 h _x2 h0 _x13 _x1 _x20 _x14 _x4 _x3 _x21 _x10 _x15 _x16 _x8 _x7
theorem c14476 (_x40 : p true 4 5) (_x23 : p true 0 2) (_x35 : ¬ p true 2 5) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 5 := fun t => c483 h _x27 _x25 _x40 t _x28 _x36
  have h1 : ¬ p true 5 6 := fun t => c431 h _x27 _x23 _x28 _x30 _x40 t
  exact c14474 h h1 h0 _x35 _x26 _x25 _x30 _x24 _x27 _x37 _x29 _x28
theorem c14477 (_x42 : p true 5 6) (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x35 : ¬ p true 2 5) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 5 := fun t => c475 h _x27 _x25 _x34 _x28 t _x42
  have h1 : ¬ p true 3 6 := fun t => c13666 h _x30 _x26 _x42 _x24 t _x23 _x25 h0 _x32 _x27 _x37 _x29 _x28
  exact c1701 h _x24 _x29 _x37 h1 _x26 h0 _x35 _x40
theorem c14478 (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x35 : ¬ p true 2 5) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c14477 h t _x32 _x40 _x23 _x34 _x35 _x26 _x25 _x30 _x24 _x27 _x37 _x29 _x28
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c1708 h _x24 _x29 t _x37 _x26 _x35 _x40 h0)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c1698 h _x24 _x29 _x37 t _x26 _x35 _x40 h0)
  exact c251 h _x27 _x25 _x30 _x28 h1 h2
theorem c14479 (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h8 : ¬ p true 0 3 := fun t => c14428 h t _x37 _x29 _x7
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c14447 h t _x37 _x29 _x7)
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c14453 h t _x37 _x29 _x7)
  have h12 : ¬ p false 0 4 := fun t => c14463 h t _x37 _x29 _x7
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14468 h t _x37 _x29 _x7)
  have h15 : ¬ p false 4 6 := fun t => c14469 h t h14 h13 h11 h10 h8 h7 h6 h5 h3 _x37 _x29 h1
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h17 : ¬ p true 0 5 := fun t => c14470 h t h16 h13 h10 h8 h5 h3 _x37 _x29 h1
  have h18 : ¬ p true 2 5 := fun t => c14471 h t _x37 _x29 _x7
  have h19 : ¬ p true 0 1 := fun t => c14472 h t h18 h16 h13 h11 h10 h8 h6 h5 h3 _x37 _x29 h1
  have h20 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h19)
  have h21 : ¬ p false 2 4 := fun t => c38 h h11 h20 h0 h2 t h14
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h21 t)
  have h23 : ¬ p false 0 2 := fun t => c14475 h t h21 h20 h15 h14 h12 h9 h7 h6 h4 h2 h0 _x7
  have h24 : p true 0 2 := Classical.byContradiction (fun t => c2 h h23 t)
  have h25 : ¬ p true 4 5 := fun t => c14476 h t h24 h18 h17 h13 h10 h8 h5 h3 _x37 _x29 h1
  have h26 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h25)
  have h27 : ¬ p false 1 6 := fun t => c548 h h9 h20 t h7 h26 h2
  have h28 : p true 1 6 := Classical.byContradiction (fun t => c11 h h27 t)
  exact c14478 h h28 h25 h1 h24 h22 h18 h17 h13 h10 h8 h3 _x37 _x29
theorem c14480 (_x40 : p true 4 5) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 4 := fun t => c125 h _x26 _x24 _x37 t _x28 _x31
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 1 6 := fun t => c567 h _x27 _x24 _x37 _x40 _x31 t
  have h4 : ¬ p true 2 6 := fun t => c687 h _x27 _x24 _x37 _x40 _x35 t
  have h5 : ¬ p true 0 1 := fun t => c33 h _x24 t _x28 _x35 _x40 _x37
  have h6 : ¬ p true 0 2 := fun t => c81 h _x24 t _x28 _x31 _x40 _x37
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c1205 h h5 _x29 _x30 h3 h6 t h0 h4)
  have h10 : ¬ p false 3 6 := fun t => c162 h _x4 h8 h2 t h7 h1
  have h11 : ¬ p true 3 6 := fun t => c371 h _x27 _x26 _x31 _x28 h9 t
  exact c18 h h10 h11
theorem c14481 (_x36 : p true 2 6) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x14 : ¬ p false 2 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 4 5 := fun t => c14480 h t _x31 _x26 h3 _x27 h2 _x24 _x30 h1 _x29 h0
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p true 2 4 := fun t => c125 h _x26 _x24 h1 t h0 _x31
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : ¬ p true 4 6 := fun t => c689 h _x26 _x24 h1 t _x36 h3
  have h11 : ¬ p true 3 5 := fun t => c363 h _x27 _x24 t _x31 h0 _x36
  have h12 : ¬ p true 3 6 := fun t => c369 h _x26 _x24 t _x36 h0 _x31
  have h13 : ¬ p true 5 6 := fun t => c13924 h h6 h10 _x24 t _x26 _x31 _x36 _x27 _x29 h0
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c13903 h _x24 t _x30 _x25 h10 h4 _x26 _x31 _x36 _x27 _x29 h0)
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h18 : ¬ p true 1 6 := fun t => c359 h _x27 _x24 h14 h3 _x31 t
  have h19 : ¬ p false 0 6 := fun t => c586 h t h2 h8 h9 h15 h17
  have h20 : ¬ p false 0 1 := fun t => c512 h h2 t h9 h16 h17 h5
  have h21 : ¬ p false 0 5 := fun t => c588 h t h2 h8 h9 h16 h17
  have h22 : ¬ p false 2 6 := fun t => c816 h h8 h9 h15 h17 t h7
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h24 : ¬ p false 2 3 := fun t => c13955 h h6 _x24 t h5 h10 h23 _x26 _x31 _x36 _x27 _x29 h0
  have h25 : ¬ p false 0 3 := fun t => c560 h h2 t h9 h23 h17 h5
  exact c924 h h20 h25 h21 h19 _x7 h24 _x14 h22
theorem c14482 (_x21 : ¬ p false 5 6) (_x15 : p false 2 6) (_x40 : ¬ p true 4 5) (_x34 : ¬ p true 2 4) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : ¬ p true 2 3 := fun t => c355 h _x27 _x24 t _x28 h2 h7
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p false 0 1 := fun t => c156 h h4 t h6 h9 _x15 _x20
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h12 : ¬ p true 3 6 := fun t => c269 h _x24 h11 _x28 h3 h7 t
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c1641 h _x29 h8 t h12 _x25 _x30 _x34 _x40)
  have h15 : ¬ p false 0 2 := fun t => c222 h h4 t _x15 h13 h6 h5
  have h16 : ¬ p true 1 6 := fun t => c365 h _x27 _x24 h14 h3 _x28 t
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p false 3 5 := fun t => c814 h h17 h6 t h0 h1 _x15
  have h19 : ¬ p false 0 3 := fun t => c232 h h4 t h6 h17 _x15 h1
  exact c13752 h _x21 h18 _x14 h19 h1 h10 h15 h4 _x10 h17 _x27 h6 _x28
theorem c14483 (_x10 : ¬ p false 1 5) (_x26 : p true 0 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : ¬ p true 2 4 := fun t => c125 h _x26 _x24 h3 t h5 h6
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p true 4 5 := fun t => c14480 h t h6 _x26 h0 _x27 h1 _x24 _x30 h3 _x29 h5
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p true 2 6 := fun t => c14481 h t h6 _x26 _x14 _x27 _x25 _x24 _x30 _x29 _x7
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c14482 h t h12 h9 h7 _x10 _x14 _x20 _x27 _x25 _x24 _x30 _x29 h5)
  have h14 : ¬ p false 3 5 := fun t => c816 h h2 h4 t h13 h12 h8
  have h15 : ¬ p false 2 3 := fun t => c800 h h2 h4 t h12 h13 h10
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h18 : ¬ p true 1 6 := fun t => c365 h _x27 _x24 h16 h0 h5 t
  have h19 : ¬ p true 3 6 := fun t => c371 h _x27 _x26 h6 h5 h17 t
  have h20 : ¬ p true 5 6 := fun t => c355 h _x27 _x24 h17 h5 h6 t
  exact c1852 h _x25 _x30 h7 h9 h18 h11 h19 h20
theorem c14484 (_x21 : ¬ p false 5 6) (_x40 : p true 4 5) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 2 6 := fun t => c687 h _x27 _x24 _x37 _x40 h0 t
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : ¬ p true 0 1 := fun t => c33 h _x24 t _x28 h0 _x40 _x37
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : ¬ p false 2 3 := fun t => c156 h _x4 h4 _x8 t h2 _x20
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : ¬ p true 1 6 := fun t => c357 h _x26 _x24 h6 _x28 t h7
  have h9 : ¬ p true 2 4 := fun t => c671 h _x27 _x24 h6 t _x40 h7
  have h10 : ¬ p true 0 2 := fun t => c623 h _x27 t h6 _x37 _x40 h7
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h14 : ¬ p false 0 3 := fun t => c232 h _x4 t _x8 h11 h2 h12
  have h15 : ¬ p false 0 5 := fun t => c480 h t _x4 h12 h2 h11 _x10
  have h16 : ¬ p false 3 6 := fun t => c162 h _x4 h4 _x8 t h2 h12
  have h17 : ¬ p false 3 4 := fun t => c160 h h13 h4 _x8 t _x20 h2
  exact c6363 h _x21 h15 h16 h17 h4 h2 _x20 h14 _x14 h5 h13
theorem c14485 (_x40 : p true 4 5) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 2 6 := fun t => c687 h _x27 _x24 _x37 _x40 h0 t
  have h3 : ¬ p true 0 1 := fun t => c33 h _x24 t _x28 h0 _x40 _x37
  have h4 : ¬ p true 1 5 := fun t => c14480 h _x40 t _x26 h0 _x27 _x4 _x24 _x30 _x37 _x29 _x28
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h7 : ¬ p false 2 3 := fun t => c156 h _x4 h6 h1 t h5 _x20
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : ¬ p true 4 6 := fun t => c731 h _x27 _x26 h0 h8 _x37 t
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c14484 h t _x40 _x10 _x26 _x14 _x20 _x27 _x4 _x24 _x37 h1 _x28)
  have h11 : ¬ p false 2 4 := fun t => c414 h _x4 h6 _x10 h10 h5 t
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c683 h _x27 _x24 _x37 h12 h0 t
  have h14 : ¬ p true 3 6 := fun t => c733 h _x27 _x26 h0 h12 _x37 t
  exact c1392 h h3 _x29 _x30 h4 h2 h14 h9 h13
theorem c14486 (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x15 : ¬ p false 2 6) (_x40 : ¬ p true 4 5) (_x10 : p false 1 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 3 6 := fun t => c269 h _x24 h6 h5 h2 _x42 t
  have h8 : ¬ p true 3 5 := fun t => c273 h _x24 h6 h5 h1 _x42 t
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c1641 h _x29 t h8 h7 _x25 _x30 _x34 _x40)
  have h12 : ¬ p false 0 5 := fun t => c608 h t h3 _x20 h9 h4 _x10
  exact c14122 h _x24 _x14 h10 h11 h0 _x1 _x20 h12 h3 _x42 _x10 _x15 _x7
theorem c14487 (_x22 : p true 0 1) (_x1 : p false 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x41 : ¬ p true 4 6) (_x36 : p true 2 6) (_x40 : ¬ p true 4 5) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x20 : p false 4 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : ¬ p true 2 3 := fun t => c14132 h _x22 _x24 t _x1 _x20 _x26 h0 _x42 _x10 _x36 _x28
  have h2 : ¬ p true 3 6 := fun t => c269 h _x24 _x22 _x28 _x35 _x42 t
  have h3 : ¬ p true 3 5 := fun t => c273 h _x24 _x22 _x28 _x36 _x42 t
  exact c1638 h _x29 h1 h3 h2 _x25 _x34 _x40 _x41
theorem c14488 (_x42 : p true 5 6) (_x15 : ¬ p false 2 6) (_x26 : p true 0 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p true 1 5 := fun t => c14481 h h0 t _x26 _x14 _x27 _x25 _x24 _x30 _x29 _x7
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 4 6 := fun t => c689 h _x26 _x24 h2 t h0 h3
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c14483 h t _x26 _x14 _x20 _x27 _x25 _x24 _x30 _x29 _x7)
  have h8 : ¬ p true 4 5 := fun t => c14485 h t h7 _x26 _x14 _x20 _x27 h6 _x24 _x30 h2 _x29 h5
  have h9 : ¬ p true 2 4 := fun t => c685 h _x26 _x24 h2 t h0 _x42
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c14486 h t h9 _x42 _x15 h8 h7 _x14 _x20 _x25 _x24 _x30 _x29 _x7)
  have h11 : ¬ p true 0 1 := fun t => c14487 h t h10 h9 _x42 h4 h0 h8 h7 _x26 h3 _x20 _x25 _x24 _x29 h5
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c1294 h h11 _x29 h1 t _x25 h9 h8 h4)
  have h13 : ¬ p true 3 6 := fun t => c367 h _x26 _x24 t h12 h5 h3
  have h14 : ¬ p true 2 3 := fun t => c357 h _x26 _x24 t h5 h12 _x42
  have h15 : ¬ p true 3 5 := fun t => c365 h _x27 _x24 t h3 h5 h12
  exact c1638 h _x29 h14 h15 h13 _x25 h9 h8 h4
theorem c14489 (_x39 : p true 3 6) (_x12 : ¬ p false 2 3) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x15 : ¬ p false 2 6) (_x26 : p true 0 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 3 5 := fun t => c271 h _x26 h1 h4 h2 _x39 t
  have h6 : ¬ p true 1 6 := fun t => c303 h _x26 h1 t _x39 h0 h3
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h9 : ¬ p false 0 6 := fun t => c586 h t _x4 _x9 _x8 h7 _x21
  have h10 : ¬ p false 0 5 := fun t => c606 h t _x4 _x20 h8 _x8 h7
  exact c924 h _x1 _x3 h10 h9 _x7 _x12 _x14 _x15
theorem c14490 (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x21 : p false 5 6) (_x15 : ¬ p false 2 6) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 3 := fun t => c556 h _x4 t _x8 _x10 _x21 _x20
  have h1 : ¬ p false 2 3 := fun t => c792 h _x10 _x8 t _x13 _x20 _x21
  have h2 : ¬ p true 3 6 := fun t => c14489 h t h1 _x1 h0 _x21 _x15 _x26 _x14 _x20 _x4 _x9 _x8 _x7
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p false 0 5 := fun t => c608 h t _x4 _x20 h3 _x8 _x10
  have h5 : ¬ p false 0 6 := fun t => c602 h t _x4 _x19 _x10 _x8 h3
  exact c14328 h h3 _x9 _x14 _x1 _x13 h5 _x4 h4 _x21 _x10 _x15 _x7
theorem c14491 (_x1 : ¬ p false 0 1) (_x21 : p false 5 6) (_x15 : ¬ p false 2 6) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 0 3 := fun t => c556 h _x4 t h0 _x10 _x21 _x20
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 2 4 := fun t => c14490 h t _x1 _x21 _x15 _x19 _x10 _x26 _x14 _x20 _x4 _x9 h0 _x7
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : ¬ p true 3 5 := fun t => c27 h _x26 h5 h4 h7 h3 t
  have h9 : ¬ p true 1 6 := fun t => c181 h _x24 h5 t h2 h7 h3
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h12 : ¬ p false 0 5 := fun t => c606 h t _x4 _x20 h11 h0 h10
  exact c13957 h _x1 h1 h6 h10 _x14 _x19 h11 h12 _x15 h0 _x7
theorem c14492 (_x15 : ¬ p false 2 6) (_x26 : p true 0 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c14483 h t _x26 _x14 _x20 _x27 _x25 _x24 _x30 _x29 _x7)
  have h4 : ¬ p true 4 5 := fun t => c14485 h t h3 _x26 _x14 _x20 _x27 h2 _x24 _x30 h1 _x29 h0
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h10 : ¬ p true 4 6 := fun t => c689 h _x26 _x24 h1 t h9 h6
  have h11 : ¬ p true 1 5 := fun t => c14481 h h9 t _x26 _x14 _x27 _x25 _x24 _x30 _x29 _x7
  have h12 : ¬ p true 5 6 := fun t => c14488 h t _x15 _x26 _x14 _x20 _x27 _x25 _x24 _x30 _x29 _x7
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c14491 h t h13 _x15 h5 h3 _x26 _x14 _x20 h2 _x24 h7 _x29 _x7)
  have h15 : ¬ p false 3 6 := fun t => c512 h h2 h14 h8 t h13 h5
  have h16 : ¬ p false 3 5 := fun t => c508 h h2 h14 h8 t h13 _x20
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h19 : ¬ p true 1 6 := fun t => c367 h _x26 _x24 h17 t h0 h6
  have h20 : ¬ p true 2 4 := fun t => c733 h _x27 _x26 h6 t h1 h17
  have h21 : ¬ p true 0 1 := fun t => c271 h _x26 t h0 h9 h17 h18
  exact c1294 h h21 _x29 h11 h19 _x25 h20 h4 h10
theorem c14493 (_x42 : p true 5 6) (_x33 : p true 2 3) (_x15 : p false 2 6) (_x40 : ¬ p true 4 5) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 6 := fun t => c731 h _x27 _x26 _x35 _x33 _x37 t
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 1 5 := fun t => c355 h _x27 _x24 _x33 _x28 t _x42
  have h4 : ¬ p true 2 4 := fun t => c683 h _x27 _x24 _x37 t _x35 _x42
  have h5 : ¬ p true 1 6 := fun t => c357 h _x26 _x24 _x33 _x28 t _x42
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1294 h t _x29 h3 h5 _x25 h4 _x40 h0)
  have h8 : ¬ p false 3 6 := fun t => c818 h _x10 h2 t _x15 h6 h1
  have h9 : ¬ p true 3 6 := fun t => c269 h _x24 h7 _x28 _x35 _x42 t
  exact c18 h h8 h9
theorem c14496 (_x13 : p false 2 4) (_x22 : p true 0 1) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x35 : p true 2 5) (_x27 : p true 0 6) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 3 5 := fun t => c816 h _x9 _x8 t _x21 _x15 _x13
  have h1 : ¬ p false 3 6 := fun t => c818 h _x10 _x8 t _x15 _x13 _x19
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  exact c267 h _x27 _x22 _x28 _x35 h2 h3
theorem c14497 (_x1 : ¬ p false 0 1) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 0 3 := fun t => c556 h _x4 t h0 _x10 _x21 _x20
  have h2 : ¬ p false 2 3 := fun t => c798 h _x10 h0 t _x15 _x20 _x19
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p false 2 4 := fun t => c14496 h t h6 _x21 _x15 _x19 _x10 h3 _x27 _x9 h0 h5
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : ¬ p true 3 5 := fun t => c27 h _x26 h6 h5 h8 h4 t
  have h10 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 h4 h8 h5 t
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h13 : ¬ p false 0 6 := fun t => c586 h t _x4 _x9 h0 h11 _x21
  have h14 : ¬ p false 0 5 := fun t => c606 h t _x4 _x20 h12 h0 h11
  exact c926 h _x1 h1 h14 h13 _x7 h2 h7 _x14
theorem c14498 (_x26 : p true 0 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c14483 h t _x26 _x14 _x20 _x27 _x25 _x24 _x30 _x29 _x7)
  have h7 : ¬ p true 4 5 := fun t => c14485 h t h6 _x26 _x14 _x20 _x27 h1 _x24 _x30 h3 _x29 h5
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c14492 h t _x26 _x14 _x20 _x27 _x25 _x24 _x30 _x29 _x7)
  have h10 : ¬ p false 2 3 := fun t => c798 h h6 h4 t h9 _x20 h8
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p true 5 6 := fun t => c14493 h t h11 h9 h7 h6 _x26 h0 _x27 _x25 _x24 h3 _x29 h5
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c14497 h t h13 h9 h8 h6 _x26 _x14 _x20 _x27 h1 _x24 h2 _x29 _x7)
  have h15 : ¬ p false 3 6 := fun t => c512 h h1 h14 h4 t h13 h8
  have h16 : ¬ p false 2 4 := fun t => c414 h h1 h14 h6 h13 h9 t
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  exact c733 h _x27 _x26 h0 h18 h3 h17
theorem c14499 (_x36 : p true 2 6) (_x31 : p true 1 5) (_x5 : p false 0 5) (_x35 : p true 2 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 4 5 := fun t => c687 h _x27 _x24 _x37 t _x35 _x36
  have h4 : ¬ p true 3 5 := fun t => c363 h _x27 _x24 t _x31 _x28 _x36
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : ¬ p false 1 6 := fun t => c606 h _x5 h0 _x20 t h2 h5
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p true 2 4 := fun t => c245 h _x27 _x24 _x37 t _x28 h7
  have h9 : ¬ p true 2 3 := fun t => c359 h _x27 _x24 t _x35 _x31 h7
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c1641 h _x29 h9 h4 t _x25 _x30 h8 h3)
  have h12 : ¬ p false 0 2 := fun t => c90 h _x5 t h10 h1 h2 h5
  have h13 : ¬ p true 0 2 := fun t => c333 h _x24 t _x35 _x31 h7 h11
  exact c2 h h12 h13
theorem c14500 (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) (_x26 : ¬ p true 0 5) (_x35 : p true 2 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p true 0 1 := fun t => c33 h _x24 t _x28 _x35 _x40 _x37
  have h3 : ¬ p true 1 6 := fun t => c567 h _x27 _x24 _x37 _x40 _x31 t
  have h4 : ¬ p true 0 2 := fun t => c81 h _x24 t _x28 _x31 _x40 _x37
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h6 : ¬ p false 2 3 := fun t => c156 h h1 h5 _x8 t h0 _x20
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : ¬ p true 4 6 := fun t => c675 h _x27 _x24 h7 _x35 _x40 t
  have h9 : ¬ p true 5 6 := fun t => c355 h _x27 _x24 h7 _x28 _x31 t
  exact c1149 h h2 h4 _x25 _x26 h3 _x36 h8 h9
theorem c14501 (_x21 : ¬ p false 5 6) (_x40 : ¬ p true 4 5) (_x15 : p false 2 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c14482 h _x21 _x15 _x40 t _x10 _x14 _x20 _x27 _x25 _x24 _x30 _x29 _x28)
  exact c683 h _x27 _x24 _x37 h2 h0 h1
theorem c14502 (_x10 : ¬ p false 1 5) (_x26 : ¬ p true 0 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : ¬ p true 2 6 := fun t => c14499 h t h5 h0 h1 _x20 _x27 _x25 _x24 _x30 _x37 _x29 _x28
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : ¬ p true 4 5 := fun t => c14500 h t h6 h5 _x26 h1 _x20 _x27 _x25 _x24 _x37 h4 _x28
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c14501 h t h8 h7 _x10 _x14 _x20 _x27 _x25 _x24 _x30 _x37 _x29 _x28)
  have h11 : ¬ p false 2 3 := fun t => c800 h h3 h4 t h7 h10 h9
  have h12 : ¬ p false 3 6 := fun t => c588 h h0 h2 h3 h4 t h10
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h15 : ¬ p true 1 6 := fun t => c359 h _x27 _x24 h13 h1 h5 t
  have h16 : ¬ p true 5 6 := fun t => c355 h _x27 _x24 h13 _x28 h5 t
  have h17 : ¬ p true 0 1 := fun t => c287 h _x27 t h5 h1 h13 h14
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c1343 h h17 _x29 _x30 h15 _x26 t h8 h16)
  have h20 : ¬ p false 0 2 := fun t => c458 h h0 t h7 h18 h3 h9
  have h21 : ¬ p true 0 2 := fun t => c315 h _x27 t _x28 h5 h19 h14
  exact c2 h h20 h21
theorem c14503 (_x17 : p false 3 5) (_x12 : ¬ p false 2 3) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x19 : p false 4 5) (_x18 : ¬ p false 3 6) (_x5 : p false 0 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 6 := fun t => c606 h _x5 _x4 _x20 t _x8 _x17
  have h1 : ¬ p false 0 6 := fun t => c614 h t _x5 _x17 _x8 _x9 _x20
  have h2 : ¬ p false 0 2 := fun t => c44 h t _x1 _x8 _x17 _x19 _x13
  exact c1580 h h2 _x7 _x12 _x14 h1 h0 _x18 _x21
theorem c14504 (_x21 : ¬ p false 5 6) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p true 4 5 := fun t => c687 h _x27 _x24 h0 t h1 h2
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 0 5 := fun t => c14498 h t _x14 _x20 _x27 _x25 _x24 _x30 _x29 _x7
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p true 1 5 := fun t => c14499 h h2 t h7 h1 _x20 _x27 _x25 _x24 _x30 h0 _x29 h5
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c14502 h t h6 _x14 _x20 _x27 _x25 _x24 _x30 h0 _x29 h5)
  have h12 : ¬ p false 3 6 := fun t => c608 h h7 h9 _x20 t h10 h11
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h16 : ¬ p true 2 4 := fun t => c683 h _x27 _x24 h0 t h1 h15
  have h17 : ¬ p true 0 1 := fun t => c269 h _x24 t h5 h1 h15 h13
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c14486 h t h16 h15 _x15 h3 h11 _x14 _x20 _x25 _x24 _x30 _x29 _x7)
  have h20 : ¬ p false 2 3 := fun t => c136 h h7 h9 h18 t h10 h11
  have h21 : ¬ p false 3 5 := fun t => c14503 h t h20 h19 h18 _x21 h4 h12 h7 _x14 _x20 h9 h14 h10 _x7
  have h22 : p true 3 5 := Classical.byContradiction (fun t => c17 h h21 t)
  have h23 : ¬ p true 1 6 := fun t => c365 h _x27 _x24 h22 h1 h5 t
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  have h25 : p true 4 6 := Classical.byContradiction (fun t => c1294 h h17 _x29 h8 h23 _x25 h16 h3 t)
  have h26 : ¬ p false 0 2 := fun t => c448 h h7 t h18 _x20 h24 h11
  have h27 : ¬ p true 0 2 := fun t => c647 h _x27 t h1 h22 h0 h25
  exact c2 h h26 h27
theorem c14505 (_x42 : p true 5 6) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : ¬ p true 0 5 := fun t => c14498 h t _x14 _x20 _x27 _x25 _x24 _x30 _x29 _x7
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c14502 h t h4 _x14 _x20 _x27 _x25 _x24 _x30 h3 _x29 h2)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c14504 h t _x15 _x14 _x20 _x27 _x25 _x24 _x30 _x29 _x7)
  have h7 : ¬ p false 0 3 := fun t => c556 h h0 t h1 h5 h6 _x20
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h10 : ¬ p true 4 5 := fun t => c687 h _x27 _x24 h3 t h8 h9
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h12 : ¬ p false 3 6 := fun t => c608 h h11 h0 _x20 t h1 h5
  have h13 : ¬ p true 2 4 := fun t => c683 h _x27 _x24 h3 t h8 _x42
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c14486 h t h13 _x42 _x15 h10 h5 _x14 _x20 _x25 _x24 _x30 _x29 _x7)
  have h16 : ¬ p false 0 2 := fun t => c416 h t h15 h5 h6 _x20 h14
  have h17 : ¬ p false 3 4 := fun t => c504 h h11 h15 h1 t _x20 h6
  have h18 : ¬ p false 3 5 := fun t => c508 h h0 h15 h1 t h6 _x20
  exact c1423 h h16 _x7 _x14 _x15 h7 h17 h18 h12
theorem c14506 (_x22 : p true 0 1) (_x42 : ¬ p true 5 6) (_x31 : ¬ p true 1 5) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x26 : ¬ p true 0 5) (_x35 : p true 2 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 6 := fun t => c153 h _x24 _x22 _x28 _x36 t _x37
  have h1 : ¬ p true 3 5 := fun t => c267 h _x27 _x22 _x28 _x35 t _x39
  have h2 : ¬ p true 2 4 := fun t => c147 h _x27 _x22 _x28 t _x37 _x39
  exact c1804 h _x25 _x30 h2 h0 _x26 _x31 h1 _x42
theorem c14507 (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c14498 h t _x14 _x20 _x27 _x25 _x24 _x30 _x29 _x7
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c14502 h t h0 _x14 _x20 _x27 _x25 _x24 _x30 h5 _x29 h4)
  have h7 : ¬ p false 3 6 := fun t => c608 h h1 h2 _x20 t h3 h6
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h11 : ¬ p true 1 5 := fun t => c14499 h h10 t h1 h9 _x20 _x27 _x25 _x24 _x30 h5 _x29 h4
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c14504 h t _x15 _x14 _x20 _x27 _x25 _x24 _x30 _x29 _x7)
  have h13 : ¬ p false 0 3 := fun t => c556 h h2 t h3 h6 h12 _x20
  have h14 : ¬ p true 5 6 := fun t => c14505 h t _x15 _x14 _x20 _x27 _x25 _x24 _x30 _x29 _x7
  have h15 : ¬ p true 0 1 := fun t => c14506 h t h14 h11 h10 h8 h0 h9 _x27 _x25 _x24 _x30 h5 h4
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h17 : ¬ p false 3 4 := fun t => c504 h h1 h16 h3 t _x20 h12
  have h18 : ¬ p false 3 5 := fun t => c508 h h2 h16 h3 t h12 _x20
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c1423 h t _x7 _x14 _x15 h13 h17 h18 h7)
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c1413 h _x7 t _x14 _x15 h13 h17 h18 h7)
  exact c416 h h19 h16 h6 h12 _x20 h20
theorem c14508 (_x42 : p true 5 6) (_x12 : ¬ p false 2 3) (_x2 : ¬ p false 0 2) (_x15 : p false 2 6) (_x18 : ¬ p false 3 6) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x14 : ¬ p false 2 5) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p true 4 5 := fun t => c651 h _x27 h2 h1 t _x37 h0
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 2 4 := fun t => c683 h _x27 _x24 _x37 t h1 _x42
  have h7 : ¬ p true 0 1 := fun t => c269 h _x24 t h5 h1 _x42 h0
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h10 : ¬ p false 0 6 := fun t => c410 h t h9 _x10 h4 h8 _x15
  have h11 : ¬ p false 1 6 := fun t => c480 h _x5 _x4 h8 _x15 t _x10
  have h12 : ¬ p false 5 6 := fun t => c414 h _x4 h9 _x10 t _x15 h8
  exact c1580 h _x2 _x7 _x12 _x14 h10 h11 _x18 h12
theorem c14509 (_x22 : p true 0 1) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x39 : p true 3 6) (_x10 : p false 1 5) (_x35 : p true 2 5) (_x27 : p true 0 6) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 2 4 := fun t => c14496 h t _x22 _x21 _x15 _x19 _x10 _x35 _x27 _x9 _x8 _x28
  have h1 : ¬ p true 2 4 := fun t => c147 h _x27 _x22 _x28 t _x37 _x39
  exact c13 h h0 h1
theorem c14510 (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p true 0 5 := fun t => c14498 h t _x14 _x20 _x27 _x25 _x24 _x30 _x29 _x7
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c14502 h t h6 _x14 _x20 _x27 _x25 _x24 _x30 h2 _x29 h4)
  have h9 : ¬ p false 3 6 := fun t => c608 h h7 h0 _x20 t h3 h8
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c14507 h t _x14 _x20 _x27 _x25 _x24 _x30 _x29 _x7)
  have h12 : ¬ p false 0 2 := fun t => c462 h h7 t h11 _x20 h1 h8
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c651 h _x27 h13 h5 t h2 h10
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p false 2 3 := fun t => c798 h h8 h3 t h11 _x20 h15
  have h17 : ¬ p true 5 6 := fun t => c14508 h t h16 h12 h11 h9 h8 h7 _x14 _x27 h0 _x24 h2 _x7
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h19 : ¬ p false 0 3 := fun t => c556 h h0 t h3 h8 h18 _x20
  have h20 : ¬ p true 0 1 := fun t => c14509 h t h18 h15 h11 h10 h8 h5 _x27 h1 h2 h3 h4
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h20)
  have h22 : ¬ p false 3 4 := fun t => c504 h h7 h21 h3 t _x20 h18
  have h23 : ¬ p false 2 4 := fun t => c414 h h0 h21 h8 h18 h11 t
  have h24 : ¬ p false 3 5 := fun t => c508 h h0 h21 h3 t h18 _x20
  exact c5964 h h23 h19 h12 h1 h9 _x7 h21 h7 _x20 h22 h24
theorem c14511 (_x35 : p true 2 5) (_x36 : p true 2 6) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 0 5 := fun t => c14499 h _x36 _x31 t _x35 _x20 _x27 _x25 _x24 _x30 _x37 _x29 _x28
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : ¬ p true 2 4 := fun t => c125 h h3 _x24 _x37 t _x28 _x31
  have h5 : ¬ p true 4 6 := fun t => c689 h h3 _x24 _x37 t _x36 _x35
  have h6 : ¬ p true 3 6 := fun t => c369 h h3 _x24 t _x36 _x28 _x31
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h8 : ¬ p true 5 6 := fun t => c13924 h h4 h5 _x24 t h3 _x31 _x36 _x27 _x29 _x28
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  exact c824 h h0 h1 h9 h10 _x14 h7
theorem c14512 (_x26 : p true 0 5) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h4 : ¬ p false 0 2 := fun t => c102 h h1 t _x14 h3 h2 h0
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p true 4 5 := fun t => c81 h _x24 h5 _x28 _x31 t _x37
  have h7 : ¬ p true 2 4 := fun t => c125 h _x26 _x24 _x37 t _x28 _x31
  have h8 : ¬ p true 3 6 := fun t => c369 h _x26 _x24 t _x36 _x28 _x31
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c1641 h _x29 t _x38 h8 _x25 _x30 h7 h6)
  have h11 : ¬ p false 1 6 := fun t => c810 h t h2 h3 _x14 h9 _x20
  have h12 : ¬ p true 1 6 := fun t => c361 h _x26 _x24 h10 _x36 t _x31
  exact c11 h h11 h12
theorem c14513 (_x36 : p true 2 6) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 3 5 := fun t => c363 h _x27 _x24 t _x31 _x28 _x36
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : ¬ p false 0 2 := fun t => c102 h h0 t _x14 h4 h2 h1
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : ¬ p true 2 5 := fun t => c14511 h t _x36 _x31 _x14 _x20 _x27 _x25 _x24 _x30 _x37 _x29 _x28
  have h8 : ¬ p true 0 5 := fun t => c14512 h t h3 _x36 _x31 _x14 _x20 _x25 _x24 _x30 _x37 _x29 _x28
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 2 3 := fun t => c132 h h9 h0 h1 h2 t _x14
  have h11 : ¬ p false 1 6 := fun t => c606 h h9 h0 _x20 t h2 h4
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h14 : ¬ p true 5 6 := fun t => c355 h _x27 _x24 h12 _x28 _x31 t
  have h15 : ¬ p true 2 4 := fun t => c245 h _x27 _x24 _x37 t _x28 h13
  have h16 : ¬ p true 4 6 := fun t => c201 h _x24 h6 _x28 h13 t _x37
  exact c1803 h _x25 _x30 h15 h16 h8 h7 h3 h14
theorem c14514 (_x35 : p true 2 5) (_x26 : p true 0 5) (_x15 : p false 2 6) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 3 5 := fun t => c812 h h0 h1 t _x14 _x15 _x20
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : ¬ p true 1 6 := fun t => c365 h _x27 _x24 h3 _x35 _x28 t
  have h5 : ¬ p true 4 5 := fun t => c14480 h t _x31 _x26 _x35 _x27 _x4 _x24 _x30 _x37 _x29 _x28
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h8 : ¬ p false 2 3 := fun t => c794 h h6 h1 t _x14 h7 _x20
  have h9 : ¬ p false 3 6 := fun t => c820 h h0 h1 t _x15 _x14 h7
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  exact c371 h _x27 _x26 _x31 _x28 h10 h11
theorem c14515 (_x40 : p true 4 5) (_x12 : p false 2 3) (_x31 : p true 1 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 6 := fun t => c567 h _x27 _x24 _x37 _x40 _x31 t
  have h1 : ¬ p true 0 2 := fun t => c81 h _x24 t _x28 _x31 _x40 _x37
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  exact c204 h _x4 h3 _x12 _x8 h2 _x20
theorem c14516 (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p false 3 5 := fun t => c812 h h0 _x8 t _x14 h1 _x20
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p true 2 3 := fun t => c355 h _x27 _x24 t _x28 _x31 _x42
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p false 0 1 := fun t => c156 h h4 t _x8 h6 h1 _x20
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h9 : ¬ p true 4 6 := fun t => c537 h _x24 h8 _x31 _x42 t _x37
  have h10 : ¬ p true 4 5 := fun t => c14515 h t h6 _x31 _x20 _x27 h4 _x24 _x37 _x8 _x28
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c1494 h t h5 _x35 _x36 _x25 _x30 h10 h9)
  have h13 : ¬ p false 3 6 := fun t => c820 h h0 _x8 t h1 _x14 h11
  have h14 : ¬ p true 3 6 := fun t => c315 h _x27 h12 _x28 _x31 h3 t
  exact c18 h h13 h14
theorem c14517 (_x26 : p true 0 5) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 6 := fun t => c14513 h t _x31 _x14 _x20 _x27 _x25 _x24 _x30 _x37 _x29 _x28
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p true 2 4 := fun t => c125 h _x26 _x24 _x37 t _x28 _x31
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : ¬ p true 2 5 := fun t => c14514 h t _x26 h1 _x31 _x14 _x20 _x27 h2 _x24 _x30 _x37 _x29 _x28
  have h8 : ¬ p true 5 6 := fun t => c14516 h t h7 h0 _x31 _x14 _x20 _x27 _x25 _x24 _x30 _x37 h4 _x28
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p false 2 3 := fun t => c796 h h3 h4 t _x14 h9 _x20
  have h11 : ¬ p false 3 6 := fun t => c824 h h3 h4 t h9 _x14 h6
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  exact c371 h _x27 _x26 _x31 _x28 h12 h13
theorem c14518 (_x10 : ¬ p false 1 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14510 h t _x20 _x27 _x25 _x24 _x30 _x29 _x7)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : ¬ p true 2 6 := fun t => c14513 h t h6 h0 _x20 _x27 _x25 _x24 _x30 h3 _x29 h5
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : ¬ p false 3 5 := fun t => c812 h h2 h4 t h0 h8 _x20
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p true 0 5 := fun t => c14517 h t h6 h0 _x20 _x27 _x25 _x24 _x30 h3 _x29 h5
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 0 1 := fun t => c402 h h12 t h2 _x20 h8 h0
  have h14 : ¬ p false 1 6 := fun t => c472 h h12 h1 h2 t h8 h0
  have h15 : ¬ p false 2 3 := fun t => c132 h h12 h1 h2 h4 t h0
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h19 : ¬ p true 5 6 := fun t => c263 h _x27 h16 h5 h18 h10 t
  have h20 : ¬ p true 2 4 := fun t => c245 h _x27 _x24 h3 t h5 h17
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h20)
  have h23 : ¬ p false 3 6 := fun t => c824 h h2 h4 t h21 h0 h22
  have h24 : ¬ p false 0 3 := fun t => c552 h h12 t h4 h2 _x20 h21
  exact c1224 h h13 _x7 _x10 h14 h24 h15 h9 h23
theorem c14519 (_x35 : p true 2 5) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x31 : ¬ p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 4 := fun t => c685 h _x26 _x24 _x37 t _x36 _x42
  have h1 : ¬ p true 4 5 := fun t => c687 h _x27 _x24 _x37 t _x35 _x36
  have h2 : ¬ p true 4 6 := fun t => c689 h _x26 _x24 _x37 t _x36 _x35
  have h3 : ¬ p true 0 1 := fun t => c269 h _x24 t _x28 _x35 _x42 _x39
  have h4 : ¬ p true 1 6 := fun t => c367 h _x26 _x24 _x39 t _x28 _x35
  exact c1294 h h3 _x29 _x31 h4 _x25 h0 h1 h2
theorem c14520 (_x40 : p true 4 5) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x31 : ¬ p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 2 4 := fun t => c685 h _x26 _x24 _x37 t _x36 _x42
  have h1 : ¬ p true 0 2 := fun t => c659 h _x26 t _x36 _x39 _x37 _x40
  have h2 : ¬ p true 2 3 := fun t => c741 h _x27 _x26 _x40 _x37 t _x36
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c1191 h _x29 _x30 _x31 t h1 h2 h0 _x35)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1211 h t _x29 _x30 _x31 h1 h2 h0 _x35)
  exact c549 h _x24 h4 h3 _x42 _x40 _x37
theorem c14521 (_x22 : p true 0 1) (_x21 : ¬ p false 5 6) (_x19 : p false 4 5) (_x13 : p false 2 4) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x15 : ¬ p false 2 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c822 h _x10 _x8 t _x20 _x13 _x14
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : ¬ p false 0 3 := fun t => c112 h _x4 t _x8 _x10 _x14 _x13
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p true 2 3 := fun t => c265 h _x26 _x22 _x28 t h1 _x42
  have h5 : ¬ p true 3 5 := fun t => c273 h _x24 _x22 _x28 h3 _x42 t
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h8 : ¬ p false 0 5 := fun t => c136 h t _x4 _x13 h6 _x8 _x10
  have h9 : ¬ p false 0 2 := fun t => c84 h _x4 t h6 _x8 _x10 _x19
  have h10 : ¬ p false 0 1 := fun t => c36 h _x4 t _x8 h6 _x14 _x19
  have h11 : ¬ p false 1 6 := fun t => c854 h t _x10 h7 h6 _x13 _x20
  exact c8657 h _x21 h11 _x15 h2 h8 h10 _x14 h9 _x9 h6 _x10
theorem c14522 (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x31 : ¬ p true 1 5) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 2 4 := fun t => c685 h _x26 _x24 _x37 t _x36 _x42
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h6 : ¬ p false 3 5 := fun t => c42 h h3 h5 h4 t _x14 h2
  have h7 : ¬ p false 2 3 := fun t => c36 h h3 h5 h4 t _x14 h0
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h10 : ¬ p true 1 6 := fun t => c357 h _x26 _x24 h9 _x28 t _x42
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c1294 h _x22 _x29 _x31 h10 _x25 h1 _x40 t)
  have h13 : ¬ p false 0 2 := fun t => c452 h h3 t _x14 _x10 h11 _x20
  have h14 : ¬ p true 0 2 := fun t => c663 h _x26 t _x36 h12 _x37 h8
  exact c2 h h13 h14
theorem c14523 (_x42 : p true 5 6) (_x26 : p true 0 5) (_x15 : ¬ p false 2 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p true 1 5 := fun t => c14513 h h0 t _x14 _x20 _x27 _x25 _x24 _x30 _x37 _x29 _x28
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p true 2 4 := fun t => c685 h _x26 _x24 _x37 t h0 _x42
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : ¬ p false 3 6 := fun t => c822 h _x10 h4 t _x20 h6 _x14
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p true 2 5 := fun t => c14519 h t h8 _x42 _x26 h1 h0 _x27 _x25 _x24 _x37 _x29 _x28
  have h10 : ¬ p true 4 5 := fun t => c14520 h t h9 h8 _x42 _x26 h1 h0 _x27 _x24 _x30 _x37 _x29
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c14522 h t h10 _x42 _x26 h1 h0 _x10 _x14 _x20 _x25 _x24 _x37 _x29 _x28)
  have h13 : ¬ p true 2 3 := fun t => c265 h _x26 h12 _x28 t h8 _x42
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c14521 h h12 t h11 h6 _x42 _x26 _x15 _x10 _x14 _x20 h2 _x24 h3 h4 _x28)
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  exact c796 h h3 h4 h15 _x14 h14 _x20
theorem c14524 (_x13 : p false 2 4) (_x35 : p true 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x31 : ¬ p true 1 5) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 6 := fun t => c689 h _x26 _x24 _x37 t _x36 _x35
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 3 6 := fun t => c822 h _x10 h1 t _x20 _x13 _x14
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p true 2 4 := fun t => c733 h _x27 _x26 _x35 t _x37 h3
  have h5 : ¬ p true 1 6 := fun t => c367 h _x26 _x24 h3 t _x28 _x35
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1294 h t _x29 _x31 h5 _x25 h4 _x40 h0)
  have h8 : ¬ p false 3 5 := fun t => c810 h h6 h1 t _x14 _x13 _x20
  have h9 : ¬ p true 3 5 := fun t => c271 h _x26 h7 _x28 _x36 h3 t
  exact c17 h h8 h9
theorem c14525 (_x35 : p true 2 5) (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x26 : p true 0 5) (_x31 : ¬ p true 1 5) (_x15 : ¬ p false 2 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : ¬ p true 4 5 := fun t => c741 h _x27 _x26 t h1 h2 h0
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p false 2 4 := fun t => c14524 h t _x35 h3 _x26 _x31 h0 _x10 _x14 _x20 _x27 _x25 _x24 h1 _x29 h7
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h10 : ¬ p true 3 6 := fun t => c733 h _x27 _x26 _x35 h9 h1 t
  have h11 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 h1 h9 h7 t
  have h12 : ¬ p true 3 5 := fun t => c737 h _x27 _x26 t h1 h9 h0
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h16 : ¬ p false 0 5 := fun t => c608 h t h5 _x20 h13 h6 _x10
  have h17 : ¬ p false 0 1 := fun t => c528 h h5 t _x10 h15 h13 _x20
  exact c13969 h h17 h8 _x12 _x3 h15 h4 h14 h16 _x15 h6 _x7
theorem c14526 (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x35 : ¬ p true 2 5) (_x33 : p true 2 3) (_x42 : ¬ p true 5 6) (_x26 : p true 0 5) (_x31 : ¬ p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 6 := fun t => c143 h _x27 _x22 _x28 _x33 _x37 t
  have h1 : ¬ p true 3 5 := fun t => c271 h _x26 _x22 _x28 _x36 _x39 t
  exact c1802 h _x25 _x30 _x34 h0 _x31 _x35 h1 _x42
theorem c14527 (_x1 : p false 0 1) (_x39 : p true 3 6) (_x13 : p false 2 4) (_x21 : p false 5 6) (_x26 : p true 0 5) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c404 h t _x1 _x9 _x20 _x21 _x14
  have h1 : ¬ p false 1 6 := fun t => c426 h _x4 _x1 t _x21 _x14 _x13
  have h2 : ¬ p false 3 5 := fun t => c42 h _x4 _x1 _x8 t _x14 _x13
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  exact c319 h _x26 h3 _x28 h4 _x39 h5
theorem c14528 (_x13 : p false 2 4) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) (_x26 : p true 0 5) (_x31 : ¬ p true 1 5) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : ¬ p false 2 3 := fun t => c796 h h0 _x8 t _x14 h1 _x20
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p false 3 6 := fun t => c822 h _x10 _x8 t _x20 _x13 _x14
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : ¬ p false 0 1 := fun t => c14527 h t h6 _x13 h1 _x26 _x14 _x20 h4 h0 _x8 _x28
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c147 h _x27 h8 _x28 t _x37 h6
  exact c14526 h h8 h9 h6 _x35 h3 _x42 _x26 _x31 _x36 _x27 _x25 _x30 _x37 _x28
theorem c14529 (_x26 : p true 0 5) (_x15 : ¬ p false 2 6) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14510 h t _x20 _x27 _x25 _x24 _x30 _x29 _x7)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p true 1 5 := fun t => c14513 h h3 t h2 _x20 _x27 _x25 _x24 _x30 h1 _x29 h0
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c14518 h t _x20 _x27 _x25 _x24 _x30 _x29 _x7)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : ¬ p true 5 6 := fun t => c14523 h t _x26 _x15 h5 h2 _x20 _x27 _x25 _x24 _x30 h1 _x29 h0
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p false 2 3 := fun t => c796 h h7 h8 t h2 h10 _x20
  have h12 : ¬ p false 0 3 := fun t => c556 h h6 t h8 h5 h10 _x20
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h14 : ¬ p true 4 5 := fun t => c741 h _x27 _x26 t h1 h13 h3
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p true 2 5 := fun t => c14525 h t h12 h11 _x26 h4 _x15 h5 h2 _x20 _x27 _x25 _x24 _x29 _x7
  have h17 : ¬ p false 2 4 := fun t => c14528 h t h16 h9 _x26 h4 h3 h5 h2 _x20 _x27 _x25 _x30 h1 h8 h0
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h19 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 h1 h18 h0 t
  have h20 : ¬ p true 3 5 := fun t => c737 h _x27 _x26 t h1 h18 h3
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h22 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h20)
  have h23 : ¬ p false 0 5 := fun t => c606 h t h6 _x20 h21 h8 h22
  have h24 : ¬ p false 0 1 := fun t => c508 h h6 t h8 h22 h10 _x20
  exact c13969 h h24 h17 h11 h12 h22 h15 h21 h23 _x15 h8 _x7
theorem c14530 (_x42 : p true 5 6) (_x35 : p true 2 5) (_x39 : p true 3 6) (_x5 : p false 0 5) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 1 := fun t => c269 h _x24 t _x28 _x35 _x42 _x39
  have h1 : ¬ p true 2 4 := fun t => c683 h _x27 _x24 _x37 t _x35 _x42
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h4 : ¬ p false 3 5 := fun t => c42 h _x4 h2 _x8 t _x14 h3
  have h5 : ¬ p false 1 6 := fun t => c422 h _x5 h2 t _x20 h3 _x14
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  exact c365 h _x27 _x24 h6 _x35 _x28 h7
theorem c14531 (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c14518 h t _x20 _x27 _x25 _x24 _x30 _x29 _x7)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 0 5 := fun t => c14529 h t _x15 _x20 _x27 _x25 _x24 _x30 _x29 _x7
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 3 6 := fun t => c608 h h4 h1 _x20 t h2 h0
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14510 h t _x20 _x27 _x25 _x24 _x30 _x29 _x7)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h11 : ¬ p true 1 5 := fun t => c14513 h h10 t h9 _x20 _x27 _x25 _x24 _x30 h8 _x29 h7
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h13 : ¬ p true 5 6 := fun t => c14530 h t _x35 h6 h4 h9 _x20 _x27 h1 _x24 h8 h2 h7
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p true 0 1 := fun t => c14506 h t h13 h11 h10 h6 h3 _x35 _x27 _x25 _x24 _x30 h8 h7
  have h16 : ¬ p false 0 3 := fun t => c556 h h1 t h2 h0 h14 _x20
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h18 : ¬ p false 3 5 := fun t => c508 h h1 h17 h2 t h14 _x20
  have h19 : ¬ p false 3 4 := fun t => c504 h h4 h17 h2 t _x20 h14
  have h20 : ¬ p false 0 2 := fun t => c404 h t h17 h12 _x20 h14 h9
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c17 h h18 t)
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c1428 h h20 _x7 t _x15 h16 h19 h18 h5)
  have h23 : ¬ p true 1 6 := fun t => c365 h _x27 _x24 h21 _x35 h7 t
  have h24 : ¬ p false 1 6 := fun t => c422 h h4 h17 t _x20 h22 h9
  exact c11 h h24 h23
theorem c14532 (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x33 : p true 2 3) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 5 := fun t => c273 h _x24 _x22 _x28 _x36 _x42 t
  have h1 : ¬ p true 4 6 := fun t => c143 h _x27 _x22 _x28 _x33 _x37 t
  exact c1806 h _x25 _x30 _x34 h1 _x26 _x31 _x35 h0
theorem c14533 (_x1 : p false 0 1) (_x13 : p false 2 4) (_x42 : p true 5 6) (_x5 : p false 0 5) (_x15 : ¬ p false 2 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 0 3 := fun t => c112 h _x4 t _x8 _x10 _x14 _x13
  have h1 : ¬ p false 2 3 := fun t => c132 h _x5 _x4 _x9 _x8 t _x14
  have h2 : ¬ p false 3 5 := fun t => c42 h _x4 _x1 _x8 t _x14 _x13
  have h3 : ¬ p false 0 6 := fun t => c406 h t _x1 _x10 _x14 _x13 _x20
  have h4 : ¬ p false 1 6 := fun t => c422 h _x5 _x1 t _x20 _x13 _x14
  have h5 : ¬ p false 3 4 := fun t => c38 h _x5 _x1 _x8 t _x13 _x14
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c1720 h h0 h1 h5 h2 h3 h4 _x15 t)
  have h9 : ¬ p false 0 2 := fun t => c404 h t _x1 _x9 _x20 h8 _x14
  have h10 : ¬ p true 0 2 := fun t => c321 h _x24 t _x28 h7 _x42 h6
  exact c2 h h9 h10
theorem c14534 (_x22 : p true 0 1) (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 4 := fun t => c147 h _x27 _x22 _x28 t _x37 _x39
  exact c14532 h _x22 h0 _x42 _x35 _x33 _x26 _x31 _x36 _x27 _x25 _x24 _x30 _x37 _x28
theorem c14535 (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x26 : ¬ p true 0 5) (_x15 : ¬ p false 2 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h3 : ¬ p false 3 6 := fun t => c608 h h2 h0 _x20 t h1 _x10
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p false 2 3 := fun t => c132 h h2 h0 h5 h1 t _x14
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : ¬ p true 1 5 := fun t => c14513 h h8 t _x14 _x20 _x27 _x25 _x24 _x30 _x37 _x29 _x28
  have h10 : ¬ p true 0 1 := fun t => c14534 h t _x42 _x35 h4 h7 _x26 h9 h8 _x27 _x25 _x24 _x30 _x37 _x28
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h12 : ¬ p false 2 4 := fun t => c14533 h h11 t _x42 h2 _x15 _x10 _x14 _x20 h0 _x24 h5 h1 _x28
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h14 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 _x37 h13 _x28 t
  have h15 : ¬ p true 4 5 := fun t => c671 h _x27 _x24 h7 h13 t _x42
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c1346 h h10 _x29 _x30 h14 _x26 _x35 t h15)
  have h18 : ¬ p false 0 2 := fun t => c452 h h0 t _x14 _x10 h16 _x20
  have h19 : ¬ p true 0 2 := fun t => c635 h _x27 t h13 _x37 h17 _x42
  exact c2 h h18 h19
theorem c14536 (_x41 : p true 4 6) (_x13 : p false 2 4) (_x21 : p false 5 6) (_x33 : p true 2 3) (_x5 : p false 0 5) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 1 := fun t => c143 h _x27 t _x28 _x33 _x37 _x41
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : ¬ p false 0 2 := fun t => c404 h t h1 _x9 _x20 _x21 _x14
  have h3 : ¬ p false 1 6 := fun t => c422 h _x5 h1 t _x20 _x13 _x14
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  exact c201 h _x24 h4 _x28 h5 _x41 _x37
theorem c14537 (_x34 : p true 2 4) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x26 : ¬ p true 0 5) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 _x37 _x34 _x28 t
  have h3 : ¬ p true 0 1 := fun t => c147 h _x27 t _x28 _x34 _x37 _x39
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c1344 h h3 _x29 _x30 h2 _x26 _x35 t _x42)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c1345 h h3 _x29 _x30 h2 _x26 _x35 t _x42)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  exact c6640 h _x14 h4 h1 _x20 _x24 h5 h0 h7 h6 _x27
theorem c14538 (_x15 : ¬ p false 2 6) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c14518 h t _x20 _x27 _x25 _x24 _x30 _x29 _x7)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14510 h t _x20 _x27 _x25 _x24 _x30 _x29 _x7)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : ¬ p true 1 5 := fun t => c14513 h h7 t h1 _x20 _x27 _x25 _x24 _x30 h4 _x29 h6
  have h9 : ¬ p true 0 5 := fun t => c14529 h t _x15 _x20 _x27 _x25 _x24 _x30 _x29 _x7
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 2 3 := fun t => c132 h h10 h2 h3 h5 t h1
  have h12 : ¬ p false 3 6 := fun t => c608 h h10 h2 _x20 t h5 h0
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h15 : ¬ p true 2 5 := fun t => c14531 h t _x15 _x20 _x27 _x25 _x24 _x30 _x29 _x7
  have h16 : ¬ p true 5 6 := fun t => c14535 h t h15 h9 _x15 h0 h1 _x20 _x27 _x25 _x24 _x30 h4 _x29 h6
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p true 2 4 := fun t => c14537 h t h16 h15 h14 h9 h1 _x20 _x27 _x24 _x30 h4 _x29 h6
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c1805 h _x25 _x30 h18 t h9 h8 h15 h16)
  exact c14536 h h20 h19 h17 h13 h10 h1 _x20 _x27 _x24 h3 h4 h6
theorem c14539 (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x34 : ¬ p true 2 4) (_x31 : ¬ p true 1 5) (_x26 : p true 0 5) (_x22 : p true 0 1) (_x15 : p false 2 6) (_x10 : p false 1 5) (_x20 : p false 4 6) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p true 2 3 := fun t => c265 h _x26 _x22 _x28 t _x39 _x42
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c1187 h _x29 _x30 _x31 t h1 _x34 _x35 _x36)
  have h4 : ¬ p false 4 5 := fun t => c798 h _x10 h0 h2 _x15 _x20 t
  have h5 : ¬ p true 4 5 := fun t => c549 h _x24 _x22 h3 _x42 t _x37
  exact c19 h h4 h5
theorem c14540 (_x26 : p true 0 5) (_x15 : p false 2 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 3 5 := fun t => c812 h h0 h1 t _x14 _x15 _x20
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p false 0 1 := fun t => c408 h h4 t _x10 _x14 _x15 _x20
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : ¬ p false 0 6 := fun t => c470 h t h4 h0 _x10 _x14 _x15
  have h8 : ¬ p false 3 4 := fun t => c808 h _x10 h1 t _x20 _x15 _x14
  have h9 : ¬ p true 1 5 := fun t => c14517 h _x26 t _x14 _x20 _x27 _x25 _x24 _x30 _x37 _x29 _x28
  have h10 : ¬ p true 2 4 := fun t => c27 h _x26 h6 _x28 t _x37 h3
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c822 h _x10 h1 t _x20 h11 _x14
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p true 2 5 := fun t => c267 h _x27 h6 _x28 t h3 h13
  have h15 : ¬ p true 2 6 := fun t => c271 h _x26 h6 _x28 t h13 h3
  have h16 : ¬ p true 5 6 := fun t => c14539 h t h15 h14 h13 h10 h9 _x26 h6 _x15 _x10 _x20 _x24 _x30 _x37 _x29 _x28
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p false 2 3 := fun t => c796 h h0 h1 t _x14 h17 _x20
  have h19 : ¬ p false 0 2 := fun t => c464 h h4 t _x15 h17 _x10 h0
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5806 h h7 h19 h8 h12 h5 _x14 _x20 _x15 t h0 h18)
  have h22 : ¬ p true 1 6 := fun t => c381 h _x27 _x26 h3 h20 _x28 t
  have h23 : ¬ p false 1 6 := fun t => c472 h h21 h4 h0 t _x15 _x14
  exact c11 h h23 h22
theorem c14541 (_x20 : p false 4 6) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14510 h t _x20 _x27 _x25 _x24 _x30 _x29 _x7)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c14518 h t _x20 _x27 _x25 _x24 _x30 _x29 _x7)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c14538 h t _x20 _x27 _x25 _x24 _x30 _x29 _x7)
  have h8 : ¬ p false 0 1 := fun t => c408 h h0 t h6 h5 h7 _x20
  have h9 : ¬ p false 3 5 := fun t => c812 h h1 h3 t h5 h7 _x20
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h12 : ¬ p true 0 5 := fun t => c14540 h t h7 h6 h5 _x20 _x27 _x25 _x24 _x30 h2 _x29 h4
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 1 6 := fun t => c472 h h13 h0 h1 t h7 h5
  have h15 : ¬ p false 2 3 := fun t => c132 h h13 h0 h1 h3 t h5
  have h16 : ¬ p false 3 6 := fun t => c608 h h13 h0 _x20 t h3 h6
  have h17 : ¬ p false 0 2 := fun t => c462 h h13 t h7 _x20 h1 h6
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h21 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h22 : ¬ p true 2 4 := fun t => c245 h _x27 _x24 h2 t h4 h18
  have h23 : ¬ p true 2 5 := fun t => c365 h _x27 _x24 h11 t h4 h18
  have h24 : ¬ p true 4 6 := fun t => c189 h h21 h10 h18 t h2 h19
  have h25 : ¬ p true 5 6 := fun t => c263 h _x27 h10 h4 h19 h11 t
  have h26 : ¬ p true 1 5 := fun t => c315 h _x27 h21 h4 t h11 h20
  exact c1805 h _x25 _x30 h22 h24 h12 h26 h23 h25
theorem c14542 (_x31 : p true 1 5) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 3 := fun t => c731 h _x27 _x26 _x35 t _x37 _x41
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p true 2 6 := fun t => c689 h _x26 _x24 _x37 _x41 t _x35
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p true 2 4 := fun t => c125 h _x26 _x24 _x37 t _x28 _x31
  have h5 : ¬ p true 1 6 := fun t => c569 h _x26 _x24 _x37 _x41 t _x31
  have h6 : ¬ p true 4 5 := fun t => c14480 h t _x31 _x26 _x35 _x27 _x4 _x24 _x30 _x37 _x29 _x28
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h10 : ¬ p false 5 6 := fun t => c790 h h8 h3 h1 h7 h9 t
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p true 0 2 := fun t => c657 h _x24 t _x35 h11 _x41 _x37
  have h13 : ¬ p true 0 1 := fun t => c537 h _x24 t _x31 h11 _x41 _x37
  exact c1205 h h13 _x29 _x30 h5 h12 h0 h4 h2
theorem c14543 (_x42 : p true 5 6) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 5 := fun t => c14542 h t _x26 _x35 _x41 _x27 _x4 _x24 _x30 _x37 _x29 _x28
  have h1 : ¬ p true 2 6 := fun t => c689 h _x26 _x24 _x37 _x41 t _x35
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : ¬ p true 2 3 := fun t => c731 h _x27 _x26 _x35 t _x37 _x41
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p true 2 4 := fun t => c683 h _x27 _x24 _x37 t _x35 _x42
  have h7 : ¬ p true 0 2 := fun t => c657 h _x24 t _x35 _x42 _x41 _x37
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1210 h t _x29 _x30 h0 h7 h3 h6 h1)
  have h10 : ¬ p false 3 6 := fun t => c222 h _x4 h8 h2 t h5 h4
  have h11 : ¬ p true 3 6 := fun t => c269 h _x24 h9 _x28 _x35 _x42 t
  exact c18 h h10 h11
theorem c14544 (_x26 : p true 0 5) (_x35 : p true 2 5) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 2 6 := fun t => c689 h _x26 _x24 _x37 h0 t _x35
  have h4 : ¬ p true 2 3 := fun t => c731 h _x27 _x26 _x35 t _x37 h0
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h7 : ¬ p false 0 6 := fun t => c252 h t _x4 h1 h2 h6 h5
  have h8 : ¬ p true 1 5 := fun t => c14542 h t _x26 _x35 h0 _x27 _x4 _x24 _x30 _x37 _x29 _x28
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : ¬ p true 5 6 := fun t => c14543 h t _x26 _x35 h0 _x27 _x4 _x24 _x30 _x37 _x29 _x28
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p false 4 5 := fun t => c800 h h1 h2 h6 h5 h11 t
  have h13 : ¬ p false 0 2 := fun t => c464 h _x4 t h5 h11 h9 h1
  have h14 : ¬ p false 3 4 := fun t => c836 h h9 h1 t h6 h5 h11
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h16 : ¬ p true 0 1 := fun t => c33 h _x24 t _x28 _x35 h15 _x37
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h18 : ¬ p false 0 5 := fun t => c276 h t h17 h2 h6 h5 h11
  have h19 : ¬ p false 2 4 := fun t => c414 h _x4 h17 h9 h11 h5 t
  have h20 : ¬ p false 0 3 := fun t => c294 h t h17 h9 h11 h5 h6
  exact c1012 h h13 h20 h18 h7 h19 h14 h12 _x20
theorem c14545 (_x31 : p true 1 5) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x23 : ¬ p true 0 2) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 6 := fun t => c363 h _x27 _x24 _x38 _x31 _x28 t
  have h1 : ¬ p true 2 3 := fun t => c355 h _x27 _x24 t _x28 _x31 _x42
  have h2 : ¬ p true 0 1 := fun t => c537 h _x24 t _x31 _x42 _x41 _x37
  exact c1205 h h2 _x29 _x30 _x32 _x23 h1 _x34 h0
theorem c14546 (_x42 : p true 5 6) (_x35 : p true 2 5) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c14544 h t _x35 _x20 _x27 _x4 _x24 _x30 _x37 _x29 _x28
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p true 2 4 := fun t => c683 h _x27 _x24 _x37 t _x35 _x42
  have h6 : ¬ p true 0 2 := fun t => c657 h _x24 t _x35 _x42 h2 _x37
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h9 : ¬ p false 3 5 := fun t => c90 h h1 h8 h7 h3 h4 t
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p true 1 6 := fun t => c365 h _x27 _x24 h10 _x35 _x28 t
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c444 h h1 h8 h7 h3 h12 t
  have h14 : ¬ p true 1 5 := fun t => c14545 h t h11 h10 h6 h5 _x42 h2 _x27 _x24 _x30 _x37 _x29 _x28
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  have h16 : ¬ p false 2 6 := fun t => c480 h h1 _x4 h7 t h12 h15
  have h17 : ¬ p false 2 3 := fun t => c136 h h1 _x4 h7 t h4 h15
  have h18 : ¬ p false 3 4 := fun t => c94 h h1 h8 h7 t h4 h15
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h20 : ¬ p true 0 1 := fun t => c153 h _x24 t _x28 h19 h2 _x37
  have h21 : ¬ p true 4 5 := fun t => c687 h _x27 _x24 _x37 t _x35 h19
  have h22 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h20)
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h21)
  have h24 : ¬ p false 0 3 := fun t => c4881 h _x4 t h22 h8
  have h25 : ¬ p false 0 6 := fun t => c446 h t h8 h7 h23 h15 h12
  exact c1718 h h24 h17 h18 h9 h25 h16 _x20 h13
theorem c14547 (_x36 : p true 2 6) (_x31 : p true 1 5) (_x42 : ¬ p true 5 6) (_x26 : ¬ p true 0 5) (_x35 : p true 2 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p true 0 1 := fun t => c153 h _x24 t _x28 _x36 _x41 _x37
  have h3 : ¬ p true 3 5 := fun t => c363 h _x27 _x24 t _x31 _x28 _x36
  have h4 : ¬ p true 4 5 := fun t => c687 h _x27 _x24 _x37 t _x35 _x36
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c1343 h h2 _x29 _x30 t _x26 h3 h4 _x42)
  have h8 : ¬ p true 2 4 := fun t => c245 h _x27 _x24 _x37 t _x28 h7
  have h9 : ¬ p true 2 3 := fun t => c359 h _x27 _x24 t _x35 _x31 h7
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  exact c46 h h0 h5 h1 h10 h11 h6
theorem c14548 (_x13 : p false 2 4) (_x15 : p false 2 6) (_x39 : p true 3 6) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x35 : p true 2 5) (_x27 : p true 0 6) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 3 5 := fun t => c816 h _x9 _x8 t _x21 _x15 _x13
  have h1 : ¬ p false 0 1 := fun t => c396 h _x5 t _x9 _x13 _x15 _x21
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  exact c267 h _x27 h3 _x28 _x35 h2 _x39
theorem c14549 (_x31 : p true 1 5) (_x39 : p true 3 6) (_x42 : ¬ p true 5 6) (_x26 : ¬ p true 0 5) (_x35 : p true 2 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p true 2 6 := fun t => c14547 h t _x31 _x42 _x26 _x35 _x41 _x27 _x24 _x30 _x37 _x29 _x28
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p false 2 4 := fun t => c14548 h t h5 _x39 h0 h1 _x35 _x27 h2 h3 _x28
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 _x37 h7 _x28 t
  have h9 : ¬ p true 0 1 := fun t => c407 h _x27 t _x31 _x35 h7 _x41
  have h10 : ¬ p true 3 5 := fun t => c691 h _x27 _x24 t _x35 h7 _x41
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c1343 h h9 _x29 _x30 h8 _x26 h10 t _x42)
  have h15 : ¬ p false 2 3 := fun t => c298 h h1 h12 h11 h5 t h13
  have h16 : ¬ p true 2 3 := fun t => c675 h _x27 _x24 t _x35 h14 _x41
  exact c12 h h15 h16
theorem c14550 (_x38 : ¬ p true 3 5) (_x13 : p false 2 4) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x26 : ¬ p true 0 5) (_x41 : p true 4 6) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c1343 h _x22 _x29 _x30 t _x26 _x38 _x40 _x42)
  have h5 : ¬ p false 0 2 := fun t => c90 h h0 t _x13 h1 h2 h3
  have h6 : ¬ p true 0 2 := fun t => c201 h _x24 t _x28 h4 _x41 _x37
  exact c2 h h5 h6
theorem c14551 (_x13 : p false 2 4) (_x36 : p true 2 6) (_x42 : ¬ p true 5 6) (_x26 : ¬ p true 0 5) (_x35 : p true 2 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c687 h _x27 _x24 _x37 t _x35 _x36
  have h1 : ¬ p true 0 1 := fun t => c153 h _x24 t _x28 _x36 _x41 _x37
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c14550 h t _x13 h0 h1 _x42 _x26 _x41 _x24 _x30 _x37 _x29 _x28)
  have h6 : ¬ p true 1 6 := fun t => c365 h _x27 _x24 h5 _x35 _x28 t
  have h7 : ¬ p true 0 2 := fun t => c647 h _x27 t _x35 h5 _x37 _x41
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  exact c444 h h3 h9 _x13 h4 h8 h2
theorem c14552 (_x36 : p true 2 6) (_x42 : ¬ p true 5 6) (_x26 : ¬ p true 0 5) (_x35 : p true 2 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 1 := fun t => c153 h _x24 t _x28 _x36 _x41 _x37
  have h1 : ¬ p true 4 5 := fun t => c687 h _x27 _x24 _x37 t _x35 _x36
  have h2 : ¬ p false 2 4 := fun t => c14551 h t _x36 _x42 _x26 _x35 _x41 _x27 _x24 _x30 _x37 _x29 _x28
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 _x37 h3 _x28 t
  have h5 : ¬ p true 3 5 := fun t => c691 h _x27 _x24 t _x35 h3 _x41
  exact c1343 h h0 _x29 _x30 h4 _x26 h5 h1 _x42
theorem c14553 (_x35 : p true 2 5) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 0 5 := fun t => c14544 h t _x35 _x20 _x27 _x4 _x24 _x30 _x37 _x29 _x28
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p true 5 6 := fun t => c14546 h t _x35 _x20 _x27 _x4 _x24 _x30 _x37 _x29 _x28
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p false 3 6 := fun t => c588 h h4 _x4 h1 h2 t h6
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p true 1 5 := fun t => c14549 h t h8 h5 h3 _x35 h0 _x27 _x24 _x30 _x37 _x29 _x28
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h11 : ¬ p true 2 6 := fun t => c14552 h t h5 h3 _x35 h0 _x27 _x24 _x30 _x37 _x29 _x28
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : ¬ p false 0 2 := fun t => c464 h _x4 t h12 h6 h10 h1
  have h14 : ¬ p false 2 4 := fun t => c14548 h t h12 h8 h6 h4 _x35 _x27 h1 h2 _x28
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h17 : ¬ p true 4 5 := fun t => c653 h _x24 h15 _x35 t h0 h8
  have h18 : ¬ p true 3 5 := fun t => c647 h _x27 h15 _x35 t _x37 h0
  have h19 : ¬ p true 1 6 := fun t => c201 h _x24 h15 _x28 t h0 _x37
  have h20 : ¬ p true 0 1 := fun t => c147 h _x27 t _x28 h16 _x37 h8
  exact c1343 h h20 _x29 _x30 h19 h3 h18 h17 h5
theorem c14554 (_x15 : ¬ p false 2 6) (_x26 : p true 0 5) (_x42 : p true 5 6) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 5 := fun t => c14553 h t _x20 _x27 _x4 _x24 _x30 _x37 _x29 _x28
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : ¬ p true 0 1 := fun t => c153 h _x24 t _x28 h5 h2 _x37
  have h7 : ¬ p true 2 4 := fun t => c685 h _x26 _x24 _x37 t h5 _x42
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h10 : ¬ p false 3 5 := fun t => c42 h _x4 h8 h4 t h1 h9
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : ¬ p true 1 5 := fun t => c363 h _x27 _x24 h11 t _x28 h5
  have h13 : ¬ p true 0 2 := fun t => c663 h _x26 t h5 h2 _x37 h11
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c1211 h h6 _x29 _x30 h12 h13 t h7 h0)
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h17 : ¬ p false 0 3 := fun t => c112 h _x4 t h4 h14 h1 h9
  have h18 : ¬ p true 1 6 := fun t => c381 h _x27 _x26 h11 h15 _x28 t
  have h19 : ¬ p true 4 5 := fun t => c741 h _x27 _x26 t _x37 h15 h5
  have h20 : ¬ p false 3 4 := fun t => c98 h _x4 h16 h1 h14 h4 t
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h19)
  have h23 : ¬ p false 5 6 := fun t => c456 h _x4 h16 h1 t h21 h3
  have h24 : ¬ p false 0 6 := fun t => c478 h t _x4 h9 h1 h14 h21
  have h25 : ¬ p false 2 3 := fun t => c36 h _x4 h8 h4 t h1 h22
  exact c1718 h h17 h25 h20 h10 h24 _x15 _x20 h23
theorem c14555 (_x36 : p true 2 6) (_x15 : p false 2 6) (_x26 : p true 0 5) (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 0 1 := fun t => c153 h _x24 t _x28 _x36 _x41 _x37
  have h3 : ¬ p true 2 4 := fun t => c685 h _x26 _x24 _x37 t _x36 _x42
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h6 : ¬ p false 3 6 := fun t => c162 h _x4 h4 h1 t _x15 h5
  have h7 : ¬ p false 3 5 := fun t => c42 h _x4 h4 h1 t h0 h5
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h10 : ¬ p true 1 5 := fun t => c369 h _x26 _x24 h8 _x36 _x28 t
  have h11 : ¬ p true 4 5 := fun t => c2332 h _x37 h9 _x42 _x41 t h8
  have h12 : ¬ p true 0 2 := fun t => c663 h _x26 t _x36 _x41 _x37 h9
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c1211 h h2 _x29 _x30 h10 h12 t h3 _x35)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h15 : ¬ p true 1 6 := fun t => c381 h _x27 _x26 h9 h13 _x28 t
  have h16 : ¬ p false 1 6 := fun t => c420 h _x4 h4 t _x15 h0 h14
  exact c11 h h16 h15
theorem c14556 (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x26 : p true 0 5) (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 2 3 := fun t => c143 h _x27 _x22 _x28 t _x37 _x41
  have h4 : ¬ p true 1 5 := fun t => c537 h _x24 _x22 t _x42 _x41 _x37
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c1187 h _x29 _x30 h4 t h3 _x34 _x35 _x36)
  have h6 : ¬ p true 3 5 := fun t => c543 h _x26 _x22 h5 _x41 _x37 t
  have h7 : ¬ p true 0 2 := fun t => c201 h _x24 t _x28 h5 _x41 _x37
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  exact c102 h _x4 h9 h0 h8 h2 h1
theorem c14557 (_x34 : ¬ p true 2 4) (_x15 : p false 2 6) (_x26 : p true 0 5) (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 6 := fun t => c14555 h t _x15 _x26 _x42 _x35 _x41 _x27 _x4 _x24 _x30 _x37 _x29 _x28
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p true 0 1 := fun t => c14556 h t _x34 h0 _x26 _x42 _x35 _x41 _x27 _x4 _x24 _x30 _x37 _x29 _x28
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h6 : ¬ p false 3 6 := fun t => c162 h _x4 h5 h2 t _x15 h3
  have h7 : ¬ p false 3 5 := fun t => c42 h _x4 h5 h2 t h1 h3
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h10 : ¬ p true 4 5 := fun t => c2332 h _x37 h9 _x42 _x41 t h8
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p false 1 6 := fun t => c420 h _x4 h5 t _x15 h1 h11
  have h13 : ¬ p false 2 3 := fun t => c36 h _x4 h5 h2 t h1 h11
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  exact c381 h _x27 _x26 h9 h15 _x28 h14
theorem c14558 (_x26 : p true 0 5) (_x42 : p true 5 6) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 5 := fun t => c14553 h t _x20 _x27 _x4 _x24 _x30 _x37 _x29 _x28
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c14554 h t _x26 _x42 _x20 _x27 _x4 _x24 _x30 _x37 _x29 _x28)
  have h6 : ¬ p true 2 6 := fun t => c14555 h t h5 _x26 _x42 h0 h2 _x27 _x4 _x24 _x30 _x37 _x29 _x28
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c14557 h t h5 _x26 _x42 h0 h2 _x27 _x4 _x24 _x30 _x37 _x29 _x28)
  have h8 : ¬ p true 1 5 := fun t => c491 h _x27 _x26 t _x28 h7 h2
  have h9 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 _x37 h7 _x28 t
  have h10 : ¬ p true 0 1 := fun t => c385 h _x26 t _x28 h7 h2 _x42
  have h11 : ¬ p true 2 3 := fun t => c673 h _x26 _x24 t h7 h2 _x42
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c1189 h _x29 _x30 h8 h9 t h11 h0 h6)
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h17 : ¬ p false 0 6 := fun t => c470 h t _x4 h3 h12 h1 h5
  have h18 : ¬ p false 0 5 := fun t => c472 h t _x4 h3 h13 h5 h1
  have h19 : ¬ p false 3 4 := fun t => c178 h _x4 h15 h13 h5 h16 t
  have h20 : ¬ p false 4 5 := fun t => c420 h _x4 h15 h13 h5 h1 t
  have h21 : ¬ p false 0 3 := fun t => c240 h _x4 t h16 h5 h13 h3
  have h22 : ¬ p true 3 5 := fun t => c635 h _x27 h14 h7 _x37 t _x42
  have h23 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h22)
  have h24 : ¬ p false 0 2 := fun t => c102 h _x4 t h1 h23 h4 h3
  have h25 : ¬ p false 2 4 := fun t => c42 h _x4 h15 h4 h23 h1 t
  exact c1012 h h24 h21 h18 h17 h25 h19 h20 _x20
theorem c14559 (_x11 : ¬ p false 1 6) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x15 : ¬ p false 2 6) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x9 : p false 1 4) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c1717 h _x3 _x12 _x16 _x17 _x11 _x15 _x20 t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c1721 h _x3 _x12 _x16 _x17 t _x11 _x15 _x20)
  exact c394 h h1 _x1 _x9 _x13 _x14 h0
theorem c14560 (_x13 : p false 2 4) (_x15 : ¬ p false 2 6) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c132 h _x5 _x4 _x9 _x8 t _x14
  have h1 : ¬ p false 0 3 := fun t => c112 h _x4 t _x8 _x10 _x14 _x13
  have h2 : ¬ p false 3 5 := fun t => c42 h _x4 _x1 _x8 t _x14 _x13
  have h3 : ¬ p false 3 4 := fun t => c38 h _x5 _x1 _x8 t _x13 _x14
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c14559 h t h3 h2 h1 _x13 _x15 _x1 h0 _x14 _x20 _x9)
  have h5 : ¬ p false 0 6 := fun t => c478 h t _x4 _x13 _x14 _x10 h4
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c1718 h h1 h0 h3 h2 h5 _x15 _x20 t)
  exact c426 h _x4 _x1 h4 h6 _x14 _x13
theorem c14561 (_x15 : ¬ p false 2 6) (_x42 : p true 5 6) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p true 2 5 := fun t => c14553 h t _x20 _x27 _x4 _x24 _x30 _x37 _x29 _x28
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p true 0 5 := fun t => c14558 h t _x42 _x20 _x27 _x4 _x24 _x30 _x37 _x29 _x28
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 2 3 := fun t => c132 h h6 _x4 h1 h4 t h3
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : ¬ p true 0 1 := fun t => c143 h _x27 t _x28 h8 _x37 h0
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : ¬ p true 1 5 := fun t => c745 h t _x28 h8 _x37 h0 _x42
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h13 : ¬ p false 2 4 := fun t => c14560 h t _x15 h10 h12 h6 h3 _x20 _x4 h1 h4
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 _x37 h14 _x28 t
  have h16 : ¬ p true 4 5 := fun t => c671 h _x27 _x24 h8 h14 t _x42
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c1346 h h9 _x29 _x30 h15 h5 h2 t h16)
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h20 : ¬ p true 0 2 := fun t => c635 h _x27 t h14 _x37 h18 _x42
  have h21 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h20)
  have h22 : ¬ p false 3 4 := fun t => c98 h _x4 h21 h3 h12 h4 t
  have h23 : ¬ p false 3 5 := fun t => c102 h _x4 h21 h3 t h4 h1
  have h24 : ¬ p false 0 3 := fun t => c4881 h _x4 t h10 h21
  have h25 : ¬ p false 0 6 := fun t => c454 h t h21 h3 h19 h1 h17
  have h26 : ¬ p false 5 6 := fun t => c456 h _x4 h21 h3 t h17 h1
  exact c1718 h h24 h7 h22 h23 h25 _x15 _x20 h26
theorem c14562 (_x42 : p true 5 6) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : ¬ p true 2 5 := fun t => c14553 h t _x20 _x27 _x4 _x24 _x30 h1 _x29 h0
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p true 0 5 := fun t => c14558 h t _x42 _x20 _x27 _x4 _x24 _x30 h1 _x29 h0
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 2 3 := fun t => c132 h h8 _x4 h5 h6 t h3
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p true 1 5 := fun t => c745 h t h0 h10 h1 h4 _x42
  have h12 : ¬ p true 0 1 := fun t => c143 h _x27 t h0 h10 h1 h4
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c14561 h t _x42 _x20 _x27 _x4 _x24 _x30 h1 _x29 h0)
  have h16 : ¬ p false 1 6 := fun t => c472 h h8 _x4 h5 t h15 h3
  have h17 : ¬ p false 0 6 := fun t => c470 h t _x4 h5 h13 h3 h15
  have h18 : ¬ p false 3 6 := fun t => c282 h h8 h14 h6 t h15 h3
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h20 : ¬ p false 3 4 := fun t => c13707 h h3 _x4 h18 h13 h8 _x24 h14 h15 t h6 _x7
  have h21 : ¬ p true 2 4 := fun t => c245 h _x27 _x24 h1 t h0 h19
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  have h23 : ¬ p false 0 3 := fun t => c112 h _x4 t h6 h13 h3 h22
  have h24 : ¬ p false 5 6 := fun t => c414 h _x4 h14 h13 t h15 h22
  have h25 : ¬ p false 3 5 := fun t => c42 h _x4 h14 h6 t h3 h22
  exact c1719 h h23 h9 h20 h25 h17 h16 _x20 h24
theorem c14563 (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x26 : p true 0 5) (_x21 : p false 5 6) (_x35 : ¬ p true 2 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 1 := fun t => c153 h _x24 t _x28 _x36 _x41 _x37
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p false 3 5 := fun t => c42 h _x4 h1 h3 t h2 h4
  have h6 : ¬ p false 1 6 := fun t => c426 h _x4 h1 t _x21 h2 h4
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h9 : ¬ p true 1 5 := fun t => c363 h _x27 _x24 h7 t _x28 _x36
  have h10 : ¬ p true 0 2 := fun t => c663 h _x26 t _x36 _x41 _x37 h7
  have h11 : ¬ p true 2 3 := fun t => c381 h _x27 _x26 h7 t _x28 h8
  exact c1211 h h0 _x29 _x30 h9 h10 h11 _x34 _x35
theorem c14564 (_x36 : p true 2 6) (_x26 : p true 0 5) (_x42 : ¬ p true 5 6) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p true 2 5 := fun t => c14553 h t _x20 _x27 _x4 _x24 _x30 _x37 _x29 _x28
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p true 0 1 := fun t => c153 h _x24 t _x28 _x36 h3 _x37
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c14563 h t _x36 _x26 h0 h1 h3 _x27 _x4 _x24 _x30 _x37 _x29 _x28)
  have h9 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 _x37 h8 _x28 t
  have h10 : ¬ p true 3 5 := fun t => c737 h _x27 _x26 t _x37 h8 _x36
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c1342 h h6 _x29 _x30 h9 h1 h10 t _x42)
  have h14 : ¬ p false 2 4 := fun t => c426 h _x4 h7 h11 h0 h2 t
  have h15 : ¬ p false 0 2 := fun t => c456 h _x4 t h2 h0 h11 h4
  have h16 : ¬ p false 0 6 := fun t => c586 h t _x4 h4 h5 h12 h0
  have h17 : ¬ p false 0 3 := fun t => c576 h _x4 t h12 h0 h11 h4
  have h18 : ¬ p false 3 4 := fun t => c546 h _x4 h7 h11 h0 h12 t
  have h19 : ¬ p true 2 3 := fun t => c741 h _x27 _x26 h13 _x37 t _x36
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h21 : ¬ p false 0 5 := fun t => c132 h t _x4 h4 h5 h20 h2
  have h22 : ¬ p false 4 5 := fun t => c36 h _x4 h7 h5 h20 h2 t
  exact c1012 h h15 h17 h21 h16 h14 h18 h22 _x20
theorem c14565 (_x22 : p true 0 1) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x26 : p true 0 5) (_x35 : ¬ p true 2 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 3 := fun t => c143 h _x27 _x22 _x28 t _x37 _x41
  have h1 : ¬ p true 1 5 := fun t => c527 h _x27 _x22 t _x38 _x37 _x41
  have h2 : ¬ p true 1 6 := fun t => c543 h _x26 _x22 t _x41 _x37 _x38
  exact c1187 h _x29 _x30 h1 h2 h0 _x34 _x35 _x36
theorem c14566 (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x26 : p true 0 5) (_x21 : p false 5 6) (_x35 : ¬ p true 2 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p false 3 5 := fun t => c816 h h2 h3 t _x21 h0 h4
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p true 0 1 := fun t => c14565 h t h6 _x34 _x36 _x26 _x35 _x41 _x27 _x30 _x37 _x29 _x28
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : ¬ p false 1 5 := fun t => c414 h _x4 h8 t _x21 h0 h4
  have h10 : ¬ p false 1 6 := fun t => c426 h _x4 h8 t _x21 h1 h4
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  exact c569 h _x26 _x24 _x37 _x41 h12 h11
theorem c14567 (_x22 : p true 0 1) (_x10 : p false 1 5) (_x34 : p true 2 4) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 _x37 _x34 _x28 t
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : ¬ p false 0 5 := fun t => c472 h t _x4 _x9 h1 _x15 _x14
  have h3 : ¬ p false 0 2 := fun t => c464 h _x4 t _x15 _x21 _x10 _x9
  have h4 : ¬ p false 0 6 := fun t => c470 h t _x4 _x9 _x10 _x14 _x15
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : ¬ p true 2 3 := fun t => c143 h _x27 _x22 _x28 t _x37 h5
  have h7 : ¬ p true 3 6 := fun t => c149 h _x24 _x22 _x28 _x34 h5 t
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h10 : ¬ p false 0 3 := fun t => c120 h _x4 t h8 _x14 _x10 _x9
  have h11 : ¬ p false 4 5 := fun t => c800 h _x9 _x8 h8 _x15 _x21 t
  have h12 : ¬ p false 3 4 := fun t => c836 h _x10 _x9 t h8 _x15 _x21
  have h13 : ¬ p false 2 4 := fun t => c824 h _x9 _x8 h9 _x21 _x14 t
  exact c1012 h h3 h10 h2 h4 h13 h12 h11 _x20
theorem c14568 (_x12 : p false 2 3) (_x19 : ¬ p false 4 5) (_x13 : ¬ p false 2 4) (_x5 : ¬ p false 0 5) (_x10 : p false 1 5) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x4 : p false 0 4) (_x9 : p false 1 4) : False := by
  have h0 : ¬ p false 0 2 := fun t => c464 h _x4 t _x15 _x21 _x10 _x9
  have h1 : ¬ p false 0 6 := fun t => c470 h t _x4 _x9 _x10 _x14 _x15
  have h2 : ¬ p false 0 3 := fun t => c120 h _x4 t _x12 _x14 _x10 _x9
  have h3 : ¬ p false 3 4 := fun t => c836 h _x10 _x9 t _x12 _x15 _x21
  exact c1012 h h0 h2 _x5 h1 _x13 h3 _x19 _x20
theorem c14569 (_x26 : p true 0 5) (_x42 : ¬ p true 5 6) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p true 2 5 := fun t => c14553 h t _x20 _x27 _x4 _x24 _x30 _x37 _x29 _x28
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p true 2 6 := fun t => c14564 h t _x26 _x42 _x20 _x27 _x4 _x24 _x30 _x37 _x29 _x28
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c14566 h t h6 _x26 h0 h1 h3 _x27 _x4 _x24 _x30 _x37 _x29 _x28)
  have h9 : ¬ p true 1 5 := fun t => c491 h _x27 _x26 t _x28 h8 h3
  have h10 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 _x37 h8 _x28 t
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h13 : ¬ p false 0 6 := fun t => c470 h t _x4 h4 h11 h2 h7
  have h14 : ¬ p false 0 2 := fun t => c464 h _x4 t h7 h0 h11 h4
  have h15 : ¬ p false 0 5 := fun t => c472 h t _x4 h4 h12 h7 h2
  have h16 : ¬ p true 0 1 := fun t => c14567 h t h11 h8 h7 h0 h2 _x20 _x27 _x4 _x24 h4 _x37 h5 _x28
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h18 : ¬ p false 2 4 := fun t => c414 h _x4 h17 h11 h0 h7 t
  have h19 : ¬ p false 4 5 := fun t => c420 h _x4 h17 h12 h7 h2 t
  have h20 : ¬ p false 2 3 := fun t => c14568 h t h19 h18 h15 h11 h7 h0 h2 _x20 _x4 h4
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h22 : ¬ p true 3 5 := fun t => c735 h _x27 _x26 t h21 h8 h3
  have h23 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h22)
  have h24 : ¬ p false 0 3 := fun t => c300 h t h17 h12 h7 h2 h23
  have h25 : ¬ p false 3 4 := fun t => c546 h _x4 h17 h12 h0 h23 t
  exact c1012 h h14 h24 h15 h13 h18 h25 h19 _x20
theorem c14570 (_x13 : p false 2 4) (_x15 : ¬ p false 2 6) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c132 h _x5 _x4 _x9 _x8 t _x14
  have h1 : ¬ p false 1 6 := fun t => c426 h _x4 _x1 t _x21 _x14 _x13
  have h2 : ¬ p false 0 3 := fun t => c110 h _x5 t _x8 _x9 _x13 _x14
  have h3 : ¬ p false 3 4 := fun t => c38 h _x5 _x1 _x8 t _x13 _x14
  have h4 : ¬ p false 3 5 := fun t => c42 h _x4 _x1 _x8 t _x14 _x13
  exact c14559 h h1 h3 h4 h2 _x13 _x15 _x1 h0 _x14 _x20 _x9
theorem c14571 (_x15 : ¬ p false 2 6) (_x42 : ¬ p true 5 6) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p true 2 5 := fun t => c14553 h t _x20 _x27 _x4 _x24 _x30 _x37 _x29 _x28
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p true 0 5 := fun t => c14569 h t _x42 _x20 _x27 _x4 _x24 _x30 _x37 _x29 _x28
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 2 3 := fun t => c132 h h6 _x4 h1 h4 t h3
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : ¬ p true 0 1 := fun t => c143 h _x27 t _x28 h8 _x37 h0
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h13 : ¬ p false 2 4 := fun t => c14570 h t _x15 h10 h6 h11 h3 _x20 _x4 h1 h4
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 _x37 h14 _x28 t
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c1344 h h9 _x29 _x30 h15 h5 h2 t _x42)
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c1345 h h9 _x29 _x30 h15 h5 h2 t _x42)
  exact c695 h _x27 _x24 h17 h16 h14 h12
theorem c14572 (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 4 6 := fun t => c14541 h t _x27 _x25 _x24 _x30 _x29 _x7
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : ¬ p true 2 5 := fun t => c14553 h t h5 _x27 h0 _x24 _x30 h2 _x29 h4
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p true 5 6 := fun t => c14562 h t h5 _x27 h0 _x24 _x30 _x29 _x7
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p true 0 5 := fun t => c14569 h t h9 h5 _x27 h0 _x24 _x30 h2 _x29 h4
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 2 3 := fun t => c132 h h12 h0 h1 h3 t h8
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p true 0 1 := fun t => c143 h _x27 t h4 h14 h2 h6
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c14571 h t h9 h5 _x27 h0 _x24 _x30 h2 _x29 h4)
  have h18 : ¬ p false 1 6 := fun t => c472 h h12 h0 h1 t h17 h8
  have h19 : ¬ p false 2 4 := fun t => c396 h h12 h16 h1 t h17 h10
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  exact c245 h _x27 _x24 h2 h21 h4 h20
theorem c14573 (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x6 : p false 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 4 5 := fun t => c33 h _x24 _x22 _x28 _x35 t _x37
  have h3 : ¬ p true 3 6 := fun t => c269 h _x24 _x22 _x28 _x35 _x42 t
  have h4 : ¬ p true 3 5 := fun t => c273 h _x24 _x22 _x28 _x36 _x42 t
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c1638 h _x29 t h4 h3 _x25 _x34 h2 _x41)
  have h8 : ¬ p false 1 5 := fun t => c602 h _x6 h0 h5 t h1 h6
  have h9 : ¬ p true 1 5 := fun t => c295 h _x24 _x22 t _x42 _x36 h7
  exact c10 h h8 h9
theorem c14574 (_x31 : p true 1 5) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x15 : ¬ p false 2 6) (_x26 : p true 0 5) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 2 3 := fun t => c154 h _x6 _x1 h0 t _x13 _x20
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 3 6 := fun t => c369 h _x26 _x24 t h2 h4 _x31
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 0 2 := fun t => c164 h t _x1 h0 h6 _x20 _x13
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p true 4 5 := fun t => c81 h _x24 h8 h4 _x31 t h3
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p false 0 5 := fun t => c510 h t _x1 h0 h6 _x20 h10
  have h12 : ¬ p false 3 5 := fun t => c506 h _x6 _x1 h0 t h10 _x20
  have h13 : ¬ p false 1 5 := fun t => c602 h _x6 _x4 h10 t h0 h6
  exact c1530 h h7 _x7 h1 _x15 h11 h13 h12 _x21
theorem c14575 (_x21 : ¬ p false 5 6) (_x42 : p true 5 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x26 : p true 0 5) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p true 2 4 := fun t => c685 h _x26 _x24 h1 t h2 _x42
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p true 4 6 := fun t => c689 h _x26 _x24 h1 t h2 h6
  have h8 : ¬ p true 0 1 := fun t => c14573 h t h3 _x42 h7 h6 h2 _x6 _x25 _x24 h1 _x29 h0
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h10 : ¬ p false 2 3 := fun t => c154 h _x6 h9 h5 t h4 _x20
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p true 1 6 := fun t => c357 h _x26 _x24 h11 h0 t _x42
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h15 : ¬ p true 1 5 := fun t => c14574 h t _x21 h9 h4 _x15 _x26 _x20 _x6 h14 _x24 _x29 _x7
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c1294 h h8 _x29 h15 h12 _x25 h3 t h7)
  have h18 : ¬ p true 0 2 := fun t => c669 h _x24 t h2 _x42 h17 h1
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h18)
  have h20 : ¬ p false 0 5 := fun t => c448 h t h19 h4 _x20 h13 h16
  have h21 : ¬ p false 0 3 := fun t => c4881 h h14 t h9 h19
  have h22 : ¬ p false 4 5 := fun t => c446 h _x6 h19 h4 t h16 h13
  have h23 : ¬ p false 3 4 := fun t => c214 h _x6 h19 h4 t h5 h13
  have h24 : ¬ p false 3 6 := fun t => c210 h _x6 h19 h4 _x9 h5 t
  exact c1668 h h21 h10 h23 h24 h20 _x14 h22 _x21
theorem c14576 (_x31 : p true 1 5) (_x21 : p false 5 6) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x36 : p true 2 6) (_x26 : p true 0 5) (_x20 : p false 4 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c369 h _x26 _x24 t _x36 _x28 _x31
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : ¬ p false 4 5 := fun t => c512 h _x4 _x1 _x8 h1 _x21 t
  have h3 : ¬ p false 0 2 := fun t => c164 h t _x1 _x8 h1 _x20 _x13
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  exact c81 h _x24 h5 _x28 _x31 h4 _x37
theorem c14577 (_x42 : p true 5 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x26 : p true 0 5) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 4 6 := fun t => c689 h _x26 _x24 h0 t h1 h2
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 2 4 := fun t => c685 h _x26 _x24 h0 t h1 _x42
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p true 0 1 := fun t => c14573 h t h7 _x42 h3 h2 h1 _x6 _x25 _x24 h0 _x29 h6
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : ¬ p false 2 3 := fun t => c154 h _x6 h10 h5 t h8 _x20
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : ¬ p true 1 6 := fun t => c357 h _x26 _x24 h12 h6 t _x42
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c14575 h t _x42 _x14 _x15 _x26 _x20 _x6 _x25 _x24 _x9 _x29 _x7)
  have h15 : ¬ p true 1 5 := fun t => c14576 h t h14 h10 h8 h1 _x26 _x20 h4 _x24 h0 h5 h6
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c1294 h h9 _x29 h15 h13 _x25 h7 t h3)
  have h18 : ¬ p false 0 2 := fun t => c416 h t h10 h16 h14 _x20 h8
  have h19 : ¬ p true 0 2 := fun t => c669 h _x24 t h1 _x42 h17 h0
  exact c2 h h18 h19
theorem c14578 (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x38 : p true 3 5) (_x42 : ¬ p true 5 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x26 : p true 0 5) (_x27 : ¬ p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c33 h _x24 _x22 _x28 _x35 t _x37
  have h1 : ¬ p true 3 6 := fun t => c271 h _x26 _x22 _x28 _x36 t _x38
  have h2 : ¬ p true 1 6 := fun t => c301 h _x24 _x22 t _x36 _x35 _x38
  exact c1854 h _x25 _x30 _x34 h0 _x27 h2 h1 _x42
theorem c14579 (_x34 : ¬ p true 2 4) (_x42 : ¬ p true 5 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x26 : p true 0 5) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : ¬ p false 3 5 := fun t => c586 h h0 h3 h2 h1 t h4
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p true 4 6 := fun t => c689 h _x26 _x24 _x37 t _x36 _x35
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h9 : ¬ p true 0 1 := fun t => c14578 h t _x34 h6 _x42 _x35 _x36 _x26 _x27 _x25 _x24 _x30 _x37 _x28
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : ¬ p true 1 5 := fun t => c14576 h t h4 h10 h8 _x36 _x26 _x20 h3 _x24 _x37 h1 _x28
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c1393 h h9 _x29 _x30 h11 _x27 t h7 _x42)
  have h14 : ¬ p false 0 2 := fun t => c416 h t h10 h12 h4 _x20 h8
  have h15 : ¬ p true 1 6 := fun t => c367 h _x26 _x24 h13 t _x28 _x35
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c1294 h h9 _x29 h11 h15 _x25 _x34 t h7)
  exact c659 h _x26 h16 _x36 h13 _x37 h17
theorem c14580 (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x26 : p true 0 5) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p true 0 6 := fun t => c14572 h t _x25 _x24 _x30 _x29 _x7
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : ¬ p true 4 6 := fun t => c689 h _x26 _x24 h6 t h0 h9
  have h11 : ¬ p true 5 6 := fun t => c14577 h t _x14 _x15 _x26 h2 h3 _x25 _x24 h5 _x29 _x7
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 3 5 := fun t => c586 h h3 h4 h5 h7 t h12
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c14579 h t h11 h9 h0 _x26 h2 h1 _x25 _x24 _x30 h6 _x29 h8)
  have h16 : ¬ p true 1 5 := fun t => c125 h _x26 _x24 h6 h15 h8 t
  have h17 : ¬ p true 0 1 := fun t => c27 h _x26 t h8 h15 h6 h14
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c1393 h h17 _x29 _x30 h16 h1 t h10 h11)
  have h20 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h17)
  have h21 : ¬ p false 0 3 := fun t => c556 h h4 t h7 h18 h12 h2
  have h22 : ¬ p false 3 4 := fun t => c594 h h3 h4 t h7 h18 h12
  have h23 : ¬ p true 1 6 := fun t => c367 h _x26 _x24 h19 t h8 h9
  have h24 : ¬ p true 4 5 := fun t => c699 h _x26 _x24 h19 h0 h15 t
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  have h26 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h24)
  have h27 : ¬ p false 3 6 := fun t => c512 h h4 h20 h7 t h12 h26
  have h28 : p false 2 4 := Classical.byContradiction (fun t => c8871 h h4 t h25 h12 _x15 h20 h21 _x14 h5 _x7 h3 h18 h26 h2)
  have h29 : ¬ p false 0 2 := fun t => c446 h h3 t h28 h26 h18 h25
  exact c1423 h h29 _x7 _x14 _x15 h21 h22 h13 h27
theorem c14581 (_x17 : p false 3 5) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 0 2 := fun t => c102 h _x4 t _x14 _x17 _x8 _x9
  have h1 : ¬ p false 1 6 := fun t => c810 h t _x8 _x17 _x14 _x13 _x20
  have h2 : ¬ p false 0 1 := fun t => c42 h _x4 t _x8 _x17 _x14 _x13
  have h3 : ¬ p false 5 6 := fun t => c586 h _x6 _x4 _x9 _x8 _x17 t
  have h4 : ¬ p false 0 5 := fun t => c614 h _x6 t _x17 _x8 _x9 _x20
  have h5 : ¬ p false 0 3 := fun t => c690 h _x6 t _x17 _x14 _x13 _x20
  have h6 : ¬ p false 3 6 := fun t => c710 h _x6 _x4 _x13 _x14 _x17 t
  exact c1130 h h2 h0 h5 h4 h1 _x15 h6 h3
theorem c14582 (_x42 : p true 5 6) (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x26 : p true 0 5) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 2 4 := fun t => c685 h _x26 _x24 h1 t h0 _x42
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p false 3 5 := fun t => c14581 h t h5 _x14 _x15 _x20 _x6 _x4 _x9 h2
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 0 1 := fun t => c273 h _x24 t h3 h0 _x42 h7
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c394 h _x6 h9 _x9 h5 _x14 t
  have h11 : ¬ p false 1 5 := fun t => c406 h _x6 h9 t _x14 h5 _x20
  have h12 : ¬ p true 1 5 := fun t => c14574 h t h10 h9 h5 _x15 _x26 _x20 _x6 _x4 _x24 _x29 _x7
  exact c10 h h11 h12
theorem c14583 (_x13 : p false 2 4) (_x38 : p true 3 5) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x26 : p true 0 5) (_x6 : p false 0 6) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c824 h _x9 _x8 t _x21 _x14 _x13
  have h1 : ¬ p false 0 1 := fun t => c394 h _x6 t _x9 _x13 _x14 _x21
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  exact c271 h _x26 h3 _x28 _x36 h2 _x38
theorem c14584 (_x15 : ¬ p false 2 6) (_x26 : p true 0 5) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c14572 h t _x25 _x24 _x30 _x29 _x7
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14580 h t _x15 _x26 _x25 _x24 _x30 _x29 _x7)
  have h10 : ¬ p true 5 6 := fun t => c14582 h t h9 _x15 _x26 h1 h2 h3 _x24 h4 _x29 _x7
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p false 3 5 := fun t => c586 h h2 h3 h4 h6 t h11
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : ¬ p false 2 4 := fun t => c14583 h t h13 h11 h9 h8 _x26 h2 h4 h6 h7
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p true 1 5 := fun t => c125 h _x26 _x24 h5 h15 h7 t
  have h17 : ¬ p true 0 1 := fun t => c27 h _x26 t h7 h15 h5 h13
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h17)
  have h20 : ¬ p false 0 2 := fun t => c450 h h2 t h9 h18 h4 h1
  have h21 : ¬ p false 3 4 := fun t => c594 h h2 h3 t h6 h18 h11
  have h22 : p true 0 2 := Classical.byContradiction (fun t => c2 h h20 t)
  have h23 : ¬ p false 4 5 := fun t => c9146 h h21 h3 h1 h14 _x7 h20 h19 h2 h12 _x15 h18 t
  have h24 : ¬ p true 4 6 := fun t => c663 h _x26 h22 h8 t h5 h13
  have h25 : p true 4 5 := Classical.byContradiction (fun t => c19 h h23 t)
  have h26 : p true 3 6 := Classical.byContradiction (fun t => c1393 h h17 _x29 _x30 h16 h0 t h24 h10)
  exact c699 h _x26 _x24 h26 h8 h15 h25
theorem c14585 (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x15 : p false 2 6) (_x26 : p true 0 5) (_x27 : ¬ p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 2 3 := fun t => c252 h h3 h2 h1 _x8 t _x15
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p true 1 6 := fun t => c357 h _x26 _x24 h5 _x28 t _x42
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p true 4 5 := fun t => c23 h _x26 _x22 _x28 h5 _x37 t
  have h9 : ¬ p true 3 6 := fun t => c265 h _x26 _x22 _x28 h5 t _x42
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c8241 h h6 _x30 _x27 h5 _x34 _x22 h9 t _x28 _x25 _x26)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h12 : ¬ p true 3 5 := fun t => c273 h _x24 _x22 _x28 h10 _x42 t
  have h13 : ¬ p false 3 5 := fun t => c814 h h7 _x8 t h11 h0 _x15
  exact c17 h h13 h12
theorem c14586 (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x15 : p false 2 6) (_x26 : p true 0 5) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 2 3 := fun t => c252 h h2 h1 h0 _x8 t _x15
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p true 1 6 := fun t => c357 h _x26 _x24 h4 _x28 t _x42
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : ¬ p false 0 3 := fun t => c230 h h2 t _x8 h0 h7 _x15
  have h9 : ¬ p true 0 1 := fun t => c14585 h t _x34 _x42 _x15 _x26 _x27 _x25 _x24 _x30 _x37 _x8 _x28
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : ¬ p false 3 6 := fun t => c162 h h1 h10 _x8 t _x15 h7
  have h12 : ¬ p false 3 4 := fun t => c158 h h2 h10 _x8 t h7 _x15
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h14 : ¬ p false 1 5 := fun t => c13225 h h11 h0 t h12 h7 h3 h8 h1 _x15 h10 h2
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : ¬ p true 0 2 := fun t => c317 h _x24 t _x28 h15 _x42 h13
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c10138 h h3 h11 h1 h0 h6 t _x15 h12 h10 h2 h7 h17 _x20)
  have h19 : ¬ p false 0 5 := fun t => c472 h t h1 h0 h6 _x15 h18
  have h20 : ¬ p false 5 6 := fun t => c426 h h1 h10 h6 t h18 h7
  have h21 : ¬ p false 4 5 := fun t => c420 h h1 h10 h6 _x15 h18 t
  exact c10206 h h19 h8 h20 h3 h21 h14 h12 h10 h7 h17 _x20
theorem c14587 (_x22 : p true 0 1) (_x34 : p true 2 4) (_x11 : p false 1 6) (_x33 : p true 2 3) (_x26 : p true 0 5) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 5 := fun t => c27 h _x26 _x22 _x28 _x34 _x37 t
  have h1 : ¬ p true 4 5 := fun t => c23 h _x26 _x22 _x28 _x33 _x37 t
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  exact c604 h _x6 _x4 h3 h2 _x8 _x11
theorem c14588 (_x42 : p true 5 6) (_x15 : p false 2 6) (_x26 : p true 0 5) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 2 3 := fun t => c252 h h2 h1 h0 h3 t _x15
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p true 1 6 := fun t => c357 h _x26 _x24 h5 _x28 t _x42
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c14586 h t _x42 _x15 _x26 _x20 _x27 _x25 _x24 _x30 _x37 h3 _x28)
  have h9 : ¬ p true 1 5 := fun t => c125 h _x26 _x24 _x37 h8 _x28 t
  have h10 : ¬ p true 2 6 := fun t => c685 h _x26 _x24 _x37 h8 t _x42
  have h11 : ¬ p true 4 6 := fun t => c673 h _x26 _x24 h5 h8 t _x42
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h13 : ¬ p false 2 5 := fun t => c470 h h2 h1 h0 h12 t _x15
  have h14 : ¬ p true 0 1 := fun t => c14587 h t h8 h7 h5 _x26 h2 h1 _x37 h3 _x28
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c1396 h h14 _x29 _x30 h9 _x27 h10 t h11)
  have h17 : ¬ p true 0 2 := fun t => c637 h _x26 t h8 _x37 h16 _x42
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h19 : ¬ p false 4 5 := fun t => c412 h h18 h15 h12 t _x20 _x15
  have h20 : ¬ p false 0 3 := fun t => c224 h t h18 _x15 _x20 h0 h3
  have h21 : ¬ p false 5 6 := fun t => c464 h h1 h18 _x15 t h12 h0
  have h22 : ¬ p false 3 4 := fun t => c160 h h18 h15 h3 t _x20 _x15
  have h23 : ¬ p false 0 5 := fun t => c462 h t h18 _x15 _x20 h0 h12
  have h24 : ¬ p false 3 6 := fun t => c222 h h1 h18 _x15 t h3 h0
  exact c1668 h h20 h4 h22 h24 h23 h13 h19 h21
theorem c14589 (_x35 : p true 2 5) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x26 : p true 0 5) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c23 h _x26 _x22 _x28 _x33 _x37 t
  have h1 : ¬ p true 2 6 := fun t => c14579 h _x34 _x42 _x35 t _x26 _x20 _x27 _x25 _x24 _x30 _x37 _x29 _x28
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c9291 h _x42 _x34 h1 _x27 t _x33 _x25 _x35 _x22 h0 _x26)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c1855 h _x25 _x30 _x34 h0 _x27 t h1 _x42)
  exact c367 h _x26 _x24 h2 h3 _x28 _x35
theorem c14590 (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c14572 h t _x25 _x24 _x30 _x29 _x7
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c14584 h t _x26 _x25 _x24 _x30 _x29 _x7)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : ¬ p false 0 3 := fun t => c230 h h1 t h2 h3 h5 h4
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h0)
  have h11 : ¬ p true 5 6 := fun t => c14588 h t h4 _x26 h10 h0 _x25 _x24 _x30 h9 _x29 h8
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 3 5 := fun t => c586 h h1 h7 h3 h2 t h12
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : ¬ p false 2 3 := fun t => c252 h h1 h7 h3 h2 t h4
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h17 : ¬ p true 4 5 := fun t => c23 h _x26 _x22 h8 h16 h9 t
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h19 : ¬ p true 2 5 := fun t => c14589 h t _x22 _x34 h11 h16 _x26 h10 h0 _x25 _x24 _x30 h9 _x29 h8
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h21 : ¬ p false 1 5 := fun t => c470 h h1 h7 h3 t h20 h4
  have h22 : ¬ p false 3 6 := fun t => c820 h h3 h2 t h4 h20 h18
  have h23 : ¬ p false 0 1 := fun t => c398 h h1 t h3 h18 h20 h4
  have h24 : ¬ p true 2 6 := fun t => c14583 h h5 h14 h12 h20 t _x26 h1 h3 h2 h8
  have h25 : p true 1 5 := Classical.byContradiction (fun t => c10 h h21 t)
  have h26 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h27 : p false 1 6 := Classical.byContradiction (fun t => c1224 h h23 _x7 h21 t h6 h15 h13 h22)
  have h28 : ¬ p true 0 2 := fun t => c12519 h _x26 h17 _x34 h26 _x25 h11 h16 h24 t h9 h25 h0
  have h29 : ¬ p false 0 2 := fun t => c454 h h1 t h20 h18 h3 h27
  exact c2 h h29 h28
theorem c14591 (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : ¬ p true 0 6 := fun t => c14572 h t _x25 _x24 _x30 _x29 _x7
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h2)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c14584 h t _x26 _x25 _x24 _x30 _x29 _x7)
  have h5 : ¬ p true 5 6 := fun t => c14588 h t h4 _x26 h3 h2 _x25 _x24 _x30 h1 _x29 h0
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : ¬ p false 2 3 := fun t => c252 h h9 h8 h7 h10 t h4
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h14 : ¬ p false 0 3 := fun t => c230 h h9 t h10 h7 h13 h4
  have h15 : ¬ p true 0 1 := fun t => c14590 h t _x34 _x26 _x25 _x24 _x30 _x29 _x7
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h17 : ¬ p false 2 5 := fun t => c394 h h9 h16 h7 h13 t h6
  have h18 : ¬ p false 1 5 := fun t => c414 h h8 h16 t h6 h4 h13
  have h19 : ¬ p false 3 6 := fun t => c162 h h8 h16 h10 t h4 h13
  have h20 : ¬ p false 3 4 := fun t => c158 h h9 h16 h10 t h13 h4
  have h21 : ¬ p false 0 2 := fun t => c10137 h h6 h11 h19 h14 h7 h17 h4 h20 h16 h13 t h3
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h23 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h25 : p true 0 2 := Classical.byContradiction (fun t => c2 h h21 t)
  have h26 : ¬ p true 2 6 := fun t => c14579 h _x34 h5 h22 t _x26 h3 h2 _x25 _x24 _x30 h1 _x29 h0
  have h27 : ¬ p true 4 5 := fun t => c81 h _x24 h25 h0 h23 t h1
  exact c12519 h _x26 h27 _x34 h24 _x25 h5 h12 h26 h25 h1 h23 h2
theorem c14592 (_x36 : p true 2 6) (_x40 : p true 4 5) (_x35 : p true 2 5) (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x34 : p true 2 4) (_x42 : ¬ p true 5 6) (_x26 : p true 0 5) (_x27 : ¬ p true 0 6) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c689 h _x26 _x24 _x37 t _x36 _x35
  have h1 : ¬ p true 3 6 := fun t => c699 h _x26 _x24 t _x36 _x34 _x40
  exact c1393 h _x22 _x29 _x30 _x31 _x27 h1 h0 _x42
theorem c14593 (_x40 : p true 4 5) (_x35 : p true 2 5) (_x29 : ¬ p true 1 3) (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x34 : p true 2 4) (_x42 : ¬ p true 5 6) (_x26 : p true 0 5) (_x27 : ¬ p true 0 6) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 2 6 := fun t => c14592 h t _x40 _x35 _x22 _x31 _x34 _x42 _x26 _x27 _x24 _x30 _x37 _x29
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c1395 h _x22 _x29 _x30 _x31 _x27 h0 t _x42)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c1394 h _x22 _x29 _x30 _x31 _x27 h0 t _x42)
  exact c703 h _x26 _x24 h1 h2 _x34 _x35
theorem c14594 (_x26 : p true 0 5) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c14572 h t _x25 _x24 _x30 _x29 _x7
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c14584 h t _x26 _x25 _x24 _x30 _x29 _x7)
  have h9 : ¬ p true 5 6 := fun t => c14588 h t h8 _x26 h1 h0 _x25 _x24 _x30 h5 _x29 h7
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c586 h h2 h3 h4 h6 t h10
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c14591 h t _x26 _x25 _x24 _x30 _x29 _x7)
  have h14 : ¬ p true 1 5 := fun t => c125 h _x26 _x24 h5 h13 h7 t
  have h15 : ¬ p true 0 1 := fun t => c27 h _x26 t h7 h13 h5 h12
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h18 : ¬ p false 2 5 := fun t => c470 h h2 h3 h4 h16 t h8
  have h19 : ¬ p false 0 2 := fun t => c464 h h3 t h8 h10 h16 h4
  have h20 : ¬ p false 0 3 := fun t => c556 h h3 t h6 h16 h10 h1
  have h21 : ¬ p false 3 4 := fun t => c594 h h2 h3 t h6 h16 h10
  have h22 : ¬ p false 2 4 := fun t => c414 h h3 h17 h16 h10 h8 t
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  have h24 : p false 3 6 := Classical.byContradiction (fun t => c1433 h h19 _x7 h22 h18 h20 h21 h11 t)
  have h25 : ¬ p false 4 5 := fun t => c602 h h2 h3 t h16 h6 h24
  have h26 : p true 4 5 := Classical.byContradiction (fun t => c19 h h25 t)
  exact c14593 h h26 h23 _x29 h15 h14 h13 h9 _x26 h0 _x24 _x30 h5
theorem c14595 (_x35 : p true 2 5) (_x33 : p true 2 3) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x27 : ¬ p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 6 := fun t => c307 h _x24 _x22 t _x42 _x35 _x33
  have h1 : ¬ p true 3 6 := fun t => c269 h _x24 _x22 _x28 _x35 _x42 t
  have h2 : ¬ p true 4 5 := fun t => c33 h _x24 _x22 _x28 _x35 t _x37
  exact c1856 h _x25 _x30 _x34 h2 _x27 h0 _x36 h1
theorem c14596 (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 6 := fun t => c14572 h t _x25 _x24 _x30 _x29 _x7
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p true 0 5 := fun t => c14594 h t _x25 _x24 _x30 _x29 _x7
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 3 5 := fun t => c614 h h3 h7 t h5 h4 h2
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p true 2 6 := fun t => c273 h _x24 _x22 h12 t _x42 h9
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h15 : ¬ p false 2 3 := fun t => c252 h h3 h10 h4 h5 t h14
  have h16 : ¬ p false 0 3 := fun t => c230 h h3 t h5 h4 h0 h14
  have h17 : ¬ p false 1 5 := fun t => c492 h h3 h7 t h4 h0 h14
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h19 : ¬ p true 2 5 := fun t => c14595 h t h18 h13 _x22 _x34 _x42 h1 _x25 _x24 _x30 h11 h12
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h21 : ¬ p false 0 1 := fun t => c402 h h7 t h4 h2 h14 h20
  have h22 : ¬ p false 1 6 := fun t => c496 h h3 h7 h20 h0 h4 t
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c10645 h h14 h2 h4 h21 h15 t h8 h20 h0 h3 h7)
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c1226 h h21 _x7 h17 h22 h16 h15 t h8)
  exact c732 h h3 h7 h20 h0 h24 h23
theorem c14597 (_x40 : p true 4 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c779 h _x31 _x28 _x36 t _x37 _x40
  have h1 : ¬ p true 0 2 := fun t => c81 h _x24 t _x28 _x31 _x40 _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  exact c210 h _x6 h3 _x13 _x9 _x8 h2
theorem c14598 (_x31 : p true 1 5) (_x36 : p true 2 6) (_x33 : p true 2 3) (_x22 : ¬ p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p true 4 6 := fun t => c745 h _x31 _x28 _x33 _x37 t _x42
  have h5 : ¬ p true 4 5 := fun t => c14597 h t _x31 _x36 h0 h2 _x24 h3 _x37 _x8 _x28
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c1049 h _x22 t _x26 _x27 _x30 _x34 h5 h4)
  have h8 : ¬ p false 3 6 := fun t => c618 h h2 h1 h6 h3 _x8 t
  have h9 : ¬ p true 3 6 := fun t => c317 h _x24 h7 _x28 _x31 _x42 t
  exact c18 h h8 h9
theorem c14599 (_x40 : p true 4 5) (_x31 : ¬ p true 1 5) (_x36 : p true 2 6) (_x33 : p true 2 3) (_x42 : p true 5 6) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 2 := fun t => c669 h _x24 t _x36 _x42 _x40 _x37
  have h1 : ¬ p true 1 6 := fun t => c743 h t _x28 _x33 _x37 _x40 _x42
  exact c892 h h0 _x25 _x26 _x27 _x29 _x30 _x31 h1
theorem c14600 (_x14 : ¬ p false 2 5) (_x40 : ¬ p true 4 5) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x22 : ¬ p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x17 : ¬ p false 3 5) (_x26 : ¬ p true 0 5) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c10413 h _x17 _x18 t _x15 _x10 _x20 _x16 h0 h5 _x7 _x14 h4 h3)
  have h9 : ¬ p false 1 6 := fun t => c446 h h4 h8 h1 h0 _x10 t
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p true 4 6 := fun t => c767 h h10 h6 h7 h2 _x37 t
  have h12 : ¬ p true 0 2 := fun t => c321 h _x24 t h6 h10 _x42 h2
  exact c1049 h _x22 h12 _x26 _x27 _x30 _x34 _x40 h11
theorem c14601 (_x15 : ¬ p false 2 6) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 6 := fun t => c14572 h t _x25 _x24 _x30 _x29 _x7
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h1)
  have h5 : ¬ p true 0 1 := fun t => c14596 h t _x34 _x42 _x25 _x24 _x30 _x29 _x7
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : ¬ p false 2 3 := fun t => c154 h h2 h6 h3 t h0 h4
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h10 : ¬ p true 0 5 := fun t => c14594 h t _x25 _x24 _x30 _x29 _x7
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 3 5 := fun t => c614 h h2 h11 t h3 h9 h4
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h17 : ¬ p true 1 5 := fun t => c14598 h t h16 h8 h5 _x34 _x42 h10 h1 _x24 _x30 h14 h3 h15
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h19 : ¬ p false 3 6 := fun t => c608 h h11 h13 h4 t h3 h18
  have h20 : ¬ p false 3 4 := fun t => c610 h h2 h11 h18 h3 t h4
  have h21 : ¬ p true 4 5 := fun t => c14599 h t h17 h16 h8 _x42 h10 h1 _x25 _x24 _x30 h14 _x29 h15
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14600 h t h21 h20 h19 h18 _x15 h5 _x34 _x42 h12 h10 h4 h1 _x24 _x30 h14 _x7)
  exact c406 h h2 h6 h18 h22 h0 h4
theorem c14602 (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c14594 h t _x25 _x24 _x30 _x29 _x7
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p true 0 6 := fun t => c14572 h t _x25 _x24 _x30 _x29 _x7
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h11 : ¬ p true 0 1 := fun t => c14596 h t _x34 _x42 _x25 _x24 _x30 _x29 _x7
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h13 : ¬ p false 2 3 := fun t => c154 h h4 h12 h8 t h10 h3
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c14601 h t _x34 _x42 _x25 _x24 _x30 _x29 _x7)
  have h16 : ¬ p false 1 5 := fun t => c492 h h4 h1 t h6 h10 h15
  have h17 : ¬ p false 3 6 := fun t => c162 h h5 h12 h8 t h15 h10
  have h18 : ¬ p false 3 4 := fun t => c158 h h4 h12 h8 t h10 h15
  have h19 : ¬ p false 2 5 := fun t => c402 h h1 h12 h6 h3 h15 t
  have h20 : ¬ p false 5 6 := fun t => c396 h h1 h12 h6 h10 h15 t
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c10491 h h17 h20 t h16 h15 h6 h18 h13 h19 h10 h4)
  have h24 : ¬ p true 4 6 := fun t => c745 h h21 h9 h14 h7 t _x42
  have h25 : ¬ p true 0 2 := fun t => c317 h _x24 t h9 h21 _x42 h22
  have h26 : ¬ p false 1 6 := fun t => c418 h h1 h12 t h15 h10 h23
  have h27 : p true 4 5 := Classical.byContradiction (fun t => c1049 h h11 h25 h0 h2 _x30 _x34 t h24)
  have h28 : p true 1 6 := Classical.byContradiction (fun t => c11 h h26 t)
  exact c743 h h28 h9 h14 h7 h27 _x42
theorem c14603 (_x31 : p true 1 5) (_x13 : p false 2 4) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x5 : p false 0 5) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 3 5 := fun t => c614 h _x6 _x5 t _x8 _x9 _x20
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h2 : ¬ p true 0 1 := fun t => c273 h _x24 t _x28 _x36 _x42 h1
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c757 h _x31 _x28 _x34 _x37 t _x42
  have h5 : ¬ p true 4 5 := fun t => c14597 h t _x31 _x36 _x13 _x6 _x24 _x9 _x37 _x8 _x28
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  exact c510 h _x5 h3 _x8 h6 _x20 h7
theorem c14604 (_x13 : p false 2 4) (_x15 : ¬ p false 2 6) (_x42 : p true 5 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p true 0 6 := fun t => c14572 h t _x25 _x24 _x30 _x29 _x7
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p true 0 5 := fun t => c14594 h t _x25 _x24 _x30 _x29 _x7
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 3 5 := fun t => c614 h h3 h7 t h5 h4 h2
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c14602 h t _x42 _x25 _x24 _x30 _x29 _x7)
  have h13 : ¬ p true 1 6 := fun t => c755 h t h10 h12 h11 h9 _x42
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h16 : ¬ p false 2 3 := fun t => c256 h h3 h15 _x13 t h5 h14
  have h17 : ¬ p false 2 5 := fun t => c496 h h3 h7 t _x13 h4 h14
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h19 : ¬ p true 1 5 := fun t => c14603 h t _x13 h0 h12 _x42 h7 h2 h3 _x24 h4 h11 h5 h10
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h21 : ¬ p true 4 5 := fun t => c14599 h t h19 h0 h18 _x42 h6 h1 _x25 _x24 _x30 h11 _x29 h10
  have h22 : ¬ p false 3 6 := fun t => c608 h h7 h15 h2 t h5 h20
  have h23 : ¬ p false 3 4 := fun t => c610 h h3 h7 h20 h5 t h2
  have h24 : ¬ p false 0 2 := fun t => c448 h h7 t _x13 h2 h14 h20
  have h25 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h21)
  exact c10413 h h8 h22 h24 _x15 h20 h2 h23 h25 h4 _x7 h17 h3 h7
theorem c14605 (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x1 : p false 0 1) (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x17 : ¬ p false 3 5) (_x5 : p false 0 5) (_x20 : p false 4 6) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 5 6 := fun t => c588 h _x5 _x4 _x9 _x8 _x18 t
  have h1 : ¬ p false 1 5 := fun t => c608 h _x5 _x4 _x20 _x18 _x8 t
  have h2 : ¬ p false 4 5 := fun t => c510 h _x5 _x1 _x8 _x18 _x20 t
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c1522 h t _x7 _x13 _x15 h1 _x17 h2 h0)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c1512 h _x7 t _x13 _x15 h1 _x17 h2 h0)
  exact c204 h _x4 h3 h4 _x8 _x11 _x20
theorem c14606 (_x15 : ¬ p false 2 6) (_x42 : p true 5 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c14572 h t _x25 _x24 _x30 _x29 _x7
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p true 0 5 := fun t => c14594 h t _x25 _x24 _x30 _x29 _x7
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 3 5 := fun t => c614 h h2 h6 t h4 h3 h1
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c14602 h t _x42 _x25 _x24 _x30 _x29 _x7)
  have h12 : ¬ p true 1 6 := fun t => c755 h t h9 h11 h10 h8 _x42
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h16 : ¬ p true 0 1 := fun t => c273 h _x24 t h9 h15 _x42 h8
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h18 : ¬ p false 2 4 := fun t => c14604 h t _x15 _x42 _x25 _x24 _x30 _x29 _x7
  have h19 : ¬ p false 3 6 := fun t => c14605 h t h18 h17 _x15 h13 h7 h6 h1 h14 h3 h4 _x7
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h21 : ¬ p true 1 5 := fun t => c757 h t h9 h11 h10 h20 _x42
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h21)
  have h23 : p true 0 2 := Classical.byContradiction (fun t => c892 h t _x25 h5 h0 _x29 _x30 h21 h12)
  have h24 : ¬ p false 3 4 := fun t => c610 h h2 h6 h22 h4 t h1
  have h25 : ¬ p true 4 5 := fun t => c669 h _x24 h23 h15 _x42 t h10
  have h26 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h25)
  have h27 : p false 0 2 := Classical.byContradiction (fun t => c9146 h h24 h14 h1 h18 _x7 t h17 h2 h7 _x15 h22 h26)
  have h28 : ¬ p false 0 3 := fun t => c554 h h2 t h4 h22 h26 h1
  have h29 : ¬ p false 2 5 := fun t => c452 h h14 h27 t h22 h13 h1
  exact c1413 h _x7 h18 h29 _x15 h28 h24 h7 h19
theorem c14607 (_x22 : p true 0 1) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x5 : p false 0 5) (_x20 : p false 4 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 5 := fun t => c61 h _x24 _x22 t _x35 _x34 _x37
  have h1 : ¬ p true 3 6 := fun t => c269 h _x24 _x22 _x28 _x35 _x42 t
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  exact c608 h _x5 _x4 _x20 h3 _x8 h2
theorem c14610 (_x18 : p false 3 6) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x5 : p false 0 5) (_x20 : p false 4 6) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 4 := fun t => c162 h _x4 _x1 _x8 _x18 _x15 t
  have h1 : ¬ p false 0 2 := fun t => c222 h _x4 t _x15 _x18 _x8 _x9
  have h2 : ¬ p false 5 6 := fun t => c588 h _x5 _x4 _x9 _x8 _x18 t
  have h3 : ¬ p false 1 5 := fun t => c608 h _x5 _x4 _x20 _x18 _x8 t
  have h4 : ¬ p false 4 5 := fun t => c510 h _x5 _x1 _x8 _x18 _x20 t
  exact c1532 h h1 _x7 _x12 h0 h3 _x17 h4 h2
theorem c14611 (_x42 : p true 5 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c14572 h t _x25 _x24 _x30 _x29 _x7
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p true 0 5 := fun t => c14594 h t _x25 _x24 _x30 _x29 _x7
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 3 5 := fun t => c614 h h2 h6 t h4 h3 h1
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c14602 h t _x42 _x25 _x24 _x30 _x29 _x7)
  have h13 : ¬ p true 1 6 := fun t => c755 h t h11 h12 h10 h8 _x42
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c14606 h t _x42 _x25 _x24 _x30 _x29 _x7)
  have h16 : ¬ p false 2 3 := fun t => c252 h h2 h9 h3 h4 t h15
  have h17 : ¬ p false 2 5 := fun t => c472 h h6 h9 h3 h14 h15 t
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h19 : ¬ p true 0 1 := fun t => c14607 h t h18 h12 _x42 h6 h1 h9 _x24 h10 h4 h11
  have h20 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h19)
  have h21 : ¬ p false 3 6 := fun t => c14610 h t h20 h16 h15 h7 h6 h1 h9 h3 h4 _x7
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  have h23 : ¬ p true 1 5 := fun t => c757 h t h11 h12 h10 h22 _x42
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h23)
  have h25 : p true 0 2 := Classical.byContradiction (fun t => c892 h t _x25 h5 h0 _x29 _x30 h23 h13)
  have h26 : ¬ p false 2 4 := fun t => c480 h h6 h9 t h15 h14 h24
  have h27 : ¬ p false 3 4 := fun t => c610 h h2 h6 h24 h4 t h1
  have h28 : ¬ p false 0 2 := fun t => c462 h h6 t h15 h1 h3 h24
  have h29 : ¬ p true 4 5 := fun t => c641 h _x24 h25 h12 t _x42 h22
  have h30 : p false 0 3 := Classical.byContradiction (fun t => c5964 h h26 t h28 h3 h21 _x7 h20 h6 h1 h27 h7)
  have h31 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h29)
  exact c558 h h6 h30 h4 h14 h1 h31
theorem c14612 (_x22 : p true 0 1) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x13 : p false 2 4) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c588 h _x5 _x4 _x9 _x8 t _x21
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : ¬ p false 3 5 := fun t => c614 h _x6 _x5 t _x8 _x9 _x20
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : ¬ p true 2 5 := fun t => c289 h _x24 _x22 _x31 t _x36 h1
  have h5 : ¬ p true 0 2 := fun t => c293 h t _x22 _x31 h3 h1 _x36
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h8 : ¬ p false 0 1 := fun t => c394 h _x6 t _x9 _x13 h6 _x21
  have h9 : ¬ p false 2 3 := fun t => c132 h _x5 _x4 _x9 _x8 t h6
  have h10 : ¬ p false 1 6 := fun t => c496 h _x6 _x5 h6 _x13 _x9 t
  exact c10640 h h7 _x21 _x7 _x20 h10 _x9 h8 h9 h0 h2 h6 _x6
theorem c14613 (_x31 : p true 1 5) (_x15 : ¬ p false 2 6) (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p true 0 5 := fun t => c14594 h t _x25 _x24 _x30 _x29 _x7
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p true 5 6 := fun t => c14611 h t _x25 _x24 _x30 _x29 _x7
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p false 3 6 := fun t => c588 h h4 h6 h2 h5 t h8
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 0 6 := fun t => c14572 h t _x25 _x24 _x30 _x29 _x7
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h11)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h14 : ¬ p false 3 5 := fun t => c614 h h13 h4 t h5 h2 h12
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h18 : ¬ p true 4 6 := fun t => c783 h _x31 h17 h0 t h16 h15
  have h19 : ¬ p true 4 5 := fun t => c779 h _x31 h17 h0 h10 h16 t
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h19)
  have h21 : ¬ p true 0 1 := fun t => c14612 h t _x31 h0 h1 h8 h4 h12 h13 h6 _x24 h2 h5 _x7
  have h22 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h21)
  have h23 : p true 0 2 := Classical.byContradiction (fun t => c1049 h h21 t h3 h11 _x30 _x34 h19 h18)
  have h24 : ¬ p false 3 4 := fun t => c504 h h4 h22 h5 t h12 h8
  have h25 : ¬ p false 2 5 := fun t => c394 h h13 h22 h2 h1 t h8
  have h26 : p false 0 2 := Classical.byContradiction (fun t => c10409 h t h14 _x15 h8 h22 h24 h20 h2 _x7 h25 h13 h4)
  have h27 : ¬ p true 1 6 := fun t => c341 h _x24 h23 h0 t _x31 h15
  have h28 : ¬ p false 1 6 := fun t => c428 h h26 h22 t h8 h20 h1
  exact c11 h h28 h27
theorem c14614 (_x15 : ¬ p false 2 6) (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 5 := fun t => c14594 h t _x25 _x24 _x30 _x29 _x7
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p true 0 6 := fun t => c14572 h t _x25 _x24 _x30 _x29 _x7
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h3)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p true 5 6 := fun t => c14611 h t _x25 _x24 _x30 _x29 _x7
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p false 0 3 := fun t => c552 h h2 t h6 h5 h4 h8
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : ¬ p false 3 6 := fun t => c588 h h2 h10 h5 h6 t h8
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h13 : ¬ p false 3 5 := fun t => c614 h h12 h2 t h6 h5 h4
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h18 : ¬ p true 1 5 := fun t => c14613 h t _x15 _x34 _x25 _x24 _x30 _x29 _x7
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h18)
  have h20 : ¬ p false 3 4 := fun t => c610 h h12 h2 h19 h6 t h4
  have h21 : ¬ p false 0 2 := fun t => c442 h h12 t h0 h5 h19 h8
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c1423 h h21 _x7 t _x15 h9 h20 h13 h11)
  have h23 : ¬ p false 0 1 := fun t => c394 h h12 t h5 h0 h22 h8
  have h24 : ¬ p false 1 6 := fun t => c496 h h12 h2 h22 h0 h5 t
  have h25 : p true 0 1 := Classical.byContradiction (fun t => c1 h h23 t)
  have h26 : p true 1 6 := Classical.byContradiction (fun t => c11 h h24 t)
  have h27 : ¬ p true 4 6 := fun t => c153 h _x24 h25 h16 h17 t h15
  have h28 : ¬ p true 2 5 := fun t => c301 h _x24 h25 h26 h17 t h14
  exact c1805 h _x25 _x30 _x34 h27 h1 h18 h28 h7
theorem c14615 (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p true 0 5 := fun t => c14594 h t _x25 _x24 _x30 _x29 _x7
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p true 5 6 := fun t => c14611 h t _x25 _x24 _x30 _x29 _x7
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p false 3 6 := fun t => c588 h h2 h4 h0 h3 t h6
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p true 0 6 := fun t => c14572 h t _x25 _x24 _x30 _x29 _x7
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h9)
  have h11 : ¬ p false 0 3 := fun t => c552 h h2 t h3 h0 h10 h6
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h13 : ¬ p false 3 5 := fun t => c614 h h12 h2 t h3 h0 h10
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c14614 h t _x34 _x25 _x24 _x30 _x29 _x7)
  have h18 : ¬ p false 2 3 := fun t => c252 h h12 h4 h0 h3 t h17
  have h19 : ¬ p false 1 5 := fun t => c492 h h12 h2 t h0 h16 h17
  have h20 : ¬ p false 0 1 := fun t => c396 h h2 t h0 h16 h17 h6
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h22 : p true 0 1 := Classical.byContradiction (fun t => c1 h h20 t)
  have h23 : ¬ p false 2 5 := fun t => c10645 h h17 h10 h0 h20 h18 h7 h13 t h16 h12 h2
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c1224 h h20 _x7 h19 t h11 h18 h13 h7)
  have h25 : p true 2 5 := Classical.byContradiction (fun t => c14 h h23 t)
  have h26 : ¬ p false 0 2 := fun t => c444 h h2 t h16 h0 h24 h6
  have h27 : ¬ p true 4 5 := fun t => c33 h _x24 h22 h15 h25 t h14
  have h28 : ¬ p true 0 2 := fun t => c10399 h h17 h5 t h22 h14 h27 h0 h8 h21 h25 _x34 h9 h2
  exact c2 h h26 h28
theorem c14616 (_x22 : p true 0 1) (_x13 : p false 2 4) (_x15 : ¬ p false 2 6) (_x34 : p true 2 4) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 3 6 := fun t => c588 h _x5 _x4 _x9 h1 t _x21
  have h3 : ¬ p false 3 5 := fun t => c614 h _x6 _x5 t h1 _x9 _x20
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 1 6 := fun t => c181 h _x24 _x22 t h0 _x34 h5
  have h8 : ¬ p true 4 5 := fun t => c29 h _x24 _x22 h6 _x34 t h4
  have h9 : ¬ p true 1 5 := fun t => c14612 h _x22 t h0 _x13 _x21 _x5 _x20 _x6 _x4 _x24 _x9 h1 _x7
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h13 : ¬ p false 3 4 := fun t => c596 h _x5 _x4 t h1 h10 _x21
  have h14 : ¬ p false 2 5 := fun t => c496 h _x6 _x5 t _x13 _x9 h10
  have h15 : ¬ p false 0 2 := fun t => c444 h _x5 t _x13 _x9 h10 _x21
  exact c10413 h h3 h2 h15 _x15 h12 _x20 h13 h11 _x9 _x7 h14 _x6 _x5
theorem c14617 (_x13 : p false 2 4) (_x15 : ¬ p false 2 6) (_x34 : p true 2 4) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 3 6 := fun t => c588 h _x5 _x4 _x9 h0 t _x21
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : ¬ p false 0 3 := fun t => c552 h _x5 t h0 _x9 _x20 _x21
  have h4 : ¬ p false 3 5 := fun t => c614 h _x6 _x5 t h0 _x9 _x20
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h6 : ¬ p true 0 1 := fun t => c14616 h t _x13 _x15 _x34 _x21 _x5 _x20 _x6 _x4 _x24 _x9 _x29 _x7
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : ¬ p false 3 4 := fun t => c504 h _x5 h7 h0 t _x20 _x21
  have h9 : ¬ p false 2 5 := fun t => c394 h _x6 h7 _x9 _x13 t _x21
  have h10 : ¬ p false 0 2 := fun t => c11047 h _x21 h2 t h5 _x9 h7 _x13 _x34 _x6 _x5
  exact c1423 h h10 _x7 h9 _x15 h3 h8 h4 h1
theorem c14618 (_x22 : p true 0 1) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) (_x34 : p true 2 4) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x5 : p false 0 5) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 3 6 := fun t => c588 h _x5 _x4 _x9 h1 t _x21
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 1 6 := fun t => c181 h _x24 _x22 t h0 _x34 h4
  have h7 : ¬ p true 4 5 := fun t => c29 h _x24 _x22 h5 _x34 t h3
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h10 : ¬ p false 3 4 := fun t => c596 h _x5 _x4 t h1 h8 _x21
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c11333 h h10 h9 _x21 h2 _x7 t _x15 _x9 _x17 _x13 _x6)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c1413 h _x7 _x13 t _x15 _x3 h10 _x17 h2)
  exact c456 h _x4 h11 h12 _x21 h8 _x9
theorem c14619 (_x15 : ¬ p false 2 6) (_x34 : p true 2 4) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 0 3 := fun t => c552 h _x5 t h0 _x9 _x20 _x21
  have h2 : ¬ p false 3 6 := fun t => c588 h _x5 _x4 _x9 h0 t _x21
  have h3 : ¬ p false 3 5 := fun t => c614 h _x6 _x5 t h0 _x9 _x20
  have h4 : ¬ p false 2 4 := fun t => c14617 h t _x15 _x34 _x21 _x5 _x20 _x6 _x4 _x24 _x9 _x29 _x7
  have h5 : ¬ p true 0 1 := fun t => c14618 h t h4 _x15 _x34 h1 _x21 h3 _x5 _x6 _x4 _x24 _x9 _x29 _x7
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : ¬ p false 3 4 := fun t => c504 h _x5 h6 h0 t _x20 _x21
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c1413 h _x7 h4 t _x15 h1 h7 h3 h2)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c5964 h h4 h1 t _x9 h2 _x7 h6 _x5 _x20 h7 h3)
  exact c404 h h9 h6 _x9 _x20 _x21 h8
theorem c14620 (_x13 : p false 2 4) (_x15 : p false 2 6) (_x34 : p true 2 4) (_x42 : ¬ p true 5 6) (_x26 : ¬ p true 0 5) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p false 2 3 := fun t => c252 h h0 _x4 _x9 _x8 t _x15
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h4 : ¬ p false 3 5 := fun t => c614 h h0 h3 t _x8 _x9 _x20
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 1 5 := fun t => c492 h h0 h3 t _x9 _x13 _x15
  have h7 : ¬ p false 0 1 := fun t => c396 h h3 t _x9 _x13 _x15 h2
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c10887 h _x42 _x7 _x9 h4 h7 h1 t h5 _x13 _x34 _x27 _x26)
  exact c14612 h h9 h8 h10 _x13 h2 h3 _x20 h0 _x4 _x24 _x9 _x8 _x7
theorem c14621 (_x14 : ¬ p false 2 5) (_x22 : p true 0 1) (_x13 : ¬ p false 2 4) (_x15 : p false 2 6) (_x34 : p true 2 4) (_x3 : ¬ p false 0 3) (_x18 : ¬ p false 3 6) (_x5 : p false 0 5) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 3 5 := fun t => c614 h _x6 _x5 t h0 _x9 _x20
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 1 5 := fun t => c61 h _x24 _x22 t h3 _x34 h2
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : ¬ p false 3 4 := fun t => c610 h _x6 _x5 h5 h0 t _x20
  have h7 : ¬ p false 0 2 := fun t => c462 h _x5 t _x15 _x20 _x9 h5
  exact c1433 h h7 _x7 _x13 _x14 _x3 h6 h1 _x18
theorem c14622 (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x18 : ¬ p false 3 6) (_x17 : ¬ p false 3 5) (_x5 : p false 0 5) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 5 := fun t => c470 h _x6 _x4 _x9 t _x14 _x15
  have h1 : ¬ p false 0 1 := fun t => c402 h _x5 t _x9 _x20 _x15 _x14
  have h2 : ¬ p false 1 6 := fun t => c472 h _x5 _x4 _x9 t _x15 _x14
  exact c1224 h h1 _x7 h0 h2 _x3 _x12 _x17 _x18
theorem c14623 (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p true 0 6 := fun t => c14572 h t _x25 _x24 _x30 _x29 _x7
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h5)
  have h8 : ¬ p true 0 5 := fun t => c14594 h t _x25 _x24 _x30 _x29 _x7
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 3 5 := fun t => c614 h h6 h9 t h2 h0 h7
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : ¬ p true 5 6 := fun t => c14611 h t _x25 _x24 _x30 _x29 _x7
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 3 6 := fun t => c588 h h9 h4 h0 h2 t h13
  have h15 : ¬ p false 0 3 := fun t => c552 h h9 t h2 h0 h7 h13
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c14615 h t _x25 _x24 _x30 _x29 _x7)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c14619 h t h17 h13 h9 h7 h6 h4 _x24 h0 _x29 _x7)
  have h19 : ¬ p false 2 3 := fun t => c252 h h6 h4 h0 h2 t h18
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h21 : ¬ p false 2 4 := fun t => c14620 h t h18 h17 h12 h8 h7 h5 h4 _x24 h0 h2 _x7
  have h22 : ¬ p false 2 5 := fun t => c14622 h t h19 h18 h15 h14 h10 h9 h7 h6 h4 h0 _x7
  have h23 : ¬ p true 0 1 := fun t => c14621 h h22 t h21 h18 h17 h15 h14 h9 h7 h6 _x24 h0 _x29 _x7
  have h24 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h23)
  have h25 : ¬ p false 3 4 := fun t => c504 h h9 h24 h2 t h7 h13
  have h26 : p false 0 2 := Classical.byContradiction (fun t => c5964 h h21 h15 t h0 h14 _x7 h24 h9 h7 h25 h10)
  have h27 : ¬ p false 1 5 := fun t => c464 h h4 h26 h18 h13 t h0
  have h28 : ¬ p false 4 5 := fun t => c400 h h26 h24 h0 t h13 h18
  have h29 : p true 1 5 := Classical.byContradiction (fun t => c10 h h27 t)
  have h30 : p true 4 5 := Classical.byContradiction (fun t => c19 h h28 t)
  have h31 : ¬ p true 4 6 := fun t => c763 h h29 h3 h17 t h16 h11
  have h32 : ¬ p true 1 6 := fun t => c859 h t h29 h30 h17 h20 h16
  have h33 : ¬ p true 2 6 := fun t => c779 h h29 h3 t h16 h1 h30
  have h34 : ¬ p true 0 2 := fun t => c81 h _x24 t h3 h29 h30 h1
  exact c1149 h h23 h34 _x25 h8 h32 h33 h31 h12
theorem c14624 (_x22 : p true 0 1) (_x33 : ¬ p true 2 3) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c393 h _x25 _x22 _x28 _x36 _x42 t
  have h1 : ¬ p true 3 5 := fun t => c273 h _x24 _x22 _x28 _x36 _x42 t
  have h2 : ¬ p true 4 6 := fun t => c153 h _x24 _x22 _x28 _x36 t _x37
  have h3 : ¬ p true 3 6 := fun t => c151 h _x25 _x22 _x28 _x36 t _x37
  exact c1637 h _x29 _x33 h1 h3 _x30 _x34 h0 h2
theorem c14626 (_x38 : p true 3 5) (_x33 : ¬ p true 2 3) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x36 : p true 2 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 1 := fun t => c14624 h t _x33 _x42 _x36 _x34 _x25 _x24 _x30 _x37 _x29 _x28
  have h1 : ¬ p true 2 5 := fun t => c719 h _x27 _x25 _x37 _x38 t _x36
  have h2 : ¬ p true 1 5 := fun t => c363 h _x27 _x24 _x38 t _x28 _x36
  have h3 : ¬ p true 0 2 := fun t => c667 h _x25 t _x36 _x42 _x38 _x37
  exact c1211 h h0 _x29 _x30 h2 h3 _x33 _x34 h1
theorem c14627 (_x35 : p true 2 5) (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x26 : p true 0 5) (_x27 : p true 0 6) (_x36 : p true 2 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 4 5 := fun t => c687 h _x27 _x24 _x37 t _x35 _x36
  have h1 : ¬ p true 4 6 := fun t => c689 h _x26 _x24 _x37 t _x36 _x35
  have h2 : ¬ p true 3 6 := fun t => c721 h _x26 _x25 _x37 t _x36 _x35
  exact c1637 h _x29 _x33 _x38 h2 _x30 _x34 h0 h1
theorem c14628 (_x31 : p true 1 5) (_x26 : p true 0 5) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x36 : p true 2 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 6 := fun t => c489 h _x26 _x25 t _x36 _x28 _x31
  exact c13924 h _x34 h0 _x24 _x42 _x26 _x31 _x36 _x27 _x29 _x28
theorem c14629 (_x26 : p true 0 5) (_x20 : p false 4 6) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x36 : p true 2 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 2 3 := fun t => c717 h _x26 _x25 _x37 t _x36 _x42
  have h3 : ¬ p true 0 1 := fun t => c14624 h t h2 _x42 _x36 _x34 _x25 _x24 _x30 _x37 _x29 _x28
  have h4 : ¬ p true 3 5 := fun t => c14626 h t h2 _x42 _x27 _x36 _x34 _x25 _x24 _x30 _x37 _x29 _x28
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : ¬ p true 2 5 := fun t => c14627 h t h4 h2 _x26 _x27 _x36 _x34 _x25 _x24 _x30 _x37 _x29
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : ¬ p false 1 6 := fun t => c810 h t h1 h5 h7 h0 _x20
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p true 1 5 := fun t => c14628 h t _x26 _x42 _x27 _x36 _x34 _x25 _x24 _x29 _x28
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c1211 h h3 _x29 _x30 h10 t h2 _x34 h6)
  have h13 : ¬ p false 3 6 := fun t => c822 h h11 h1 t _x20 h0 h7
  have h14 : ¬ p true 3 6 := fun t => c199 h _x25 h12 _x28 h9 t _x37
  exact c18 h h13 h14
theorem c14630 (_x22 : p true 0 1) (_x20 : p false 4 6) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x36 : p true 2 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 3 5 := fun t => c273 h _x24 _x22 _x28 _x36 _x42 t
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c14624 h _x22 t _x42 _x36 _x34 _x25 _x24 _x30 _x37 _x29 _x28)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h5 : ¬ p true 2 5 := fun t => c715 h _x27 _x25 _x37 h3 t _x42
  have h6 : ¬ p true 1 6 := fun t => c261 h _x27 _x25 _x37 h3 _x28 t
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  exact c810 h h8 h1 h4 h7 h0 _x20
theorem c14631 (_x17 : p false 3 5) (_x22 : ¬ p true 0 1) (_x26 : ¬ p true 0 5) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x36 : p true 2 6) (_x13 : p false 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 0 2 := fun t => c90 h h1 t _x13 h2 h3 _x17
  have h5 : ¬ p false 2 3 := fun t => c46 h h1 h0 h2 _x13 t _x17
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h8 : ¬ p true 4 5 := fun t => c669 h _x24 h6 _x36 _x42 t _x37
  have h9 : ¬ p true 3 5 := fun t => c667 h _x25 h6 _x36 _x42 t _x37
  have h10 : ¬ p true 2 5 := fun t => c715 h _x27 _x25 _x37 h7 t _x42
  have h11 : ¬ p true 1 6 := fun t => c261 h _x27 _x25 _x37 h7 _x28 t
  exact c1346 h _x22 _x29 _x30 h11 _x26 h10 h9 h8
theorem c14632 (_x20 : p false 4 6) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x36 : p true 2 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 5 := fun t => c14629 h t _x20 _x42 _x27 _x36 _x34 _x25 _x24 _x30 _x37 _x29 _x28
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p true 0 1 := fun t => c14630 h t _x20 _x42 _x27 _x36 _x34 _x25 _x24 _x30 _x37 _x29 _x28
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : ¬ p false 3 5 := fun t => c14631 h t h3 h1 _x42 _x27 _x36 h0 _x25 _x24 _x30 _x37 _x29 _x28
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p true 2 5 := fun t => c719 h _x27 _x25 _x37 h6 t _x36
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c14626 h h6 t _x42 _x27 _x36 _x34 _x25 _x24 _x30 _x37 _x29 _x28)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h10 : ¬ p true 1 6 := fun t => c261 h _x27 _x25 _x37 h8 _x28 t
  have h11 : ¬ p false 1 6 := fun t => c422 h h2 h4 t _x20 h0 h9
  exact c11 h h11 h10
theorem c14633 (_x26 : p true 0 5) (_x4 : ¬ p false 0 4) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x15 : ¬ p false 2 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p false 4 6 := fun t => c14632 h t _x42 _x27 h0 _x34 _x25 _x24 _x30 _x37 _x29 _x28
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : ¬ p true 0 1 := fun t => c153 h _x24 t _x28 h0 h2 _x37
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p true 2 3 := fun t => c717 h _x26 _x25 _x37 t h0 _x42
  have h9 : ¬ p true 1 5 := fun t => c14628 h t _x26 _x42 _x27 h0 _x34 _x25 _x24 _x29 _x28
  have h10 : ¬ p true 2 5 := fun t => c689 h _x26 _x24 _x37 h2 h0 t
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h12 : ¬ p true 3 5 := fun t => c14626 h t h8 _x42 _x27 h0 _x34 _x25 _x24 _x30 _x37 _x29 _x28
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c1211 h h3 _x29 _x30 h9 t h8 _x34 h10)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h17 : ¬ p true 4 5 := fun t => c669 h _x24 h14 h0 _x42 t _x37
  have h18 : ¬ p true 1 6 := fun t => c201 h _x24 h14 _x28 t h2 _x37
  have h19 : ¬ p false 0 3 := fun t => c48 h t h4 h6 h5 h15 h16
  have h20 : ¬ p false 0 5 := fun t => c46 h t h4 h6 h5 h11 h16
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h23 : ¬ p false 0 2 := fun t => c44 h t h4 h7 h16 h21 h5
  have h24 : ¬ p false 3 6 := fun t => c858 h h22 h13 h21 h5 h11 t
  have h25 : ¬ p false 5 6 := fun t => c790 h h22 h7 h11 h5 h21 t
  exact c1112 h h23 h19 _x4 h20 _x15 h24 h1 h25
theorem c14634 (_x42 : p true 5 6) (_x27 : p true 0 6) (_x15 : ¬ p false 2 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p false 4 6 := fun t => c14632 h t _x42 _x27 h0 _x34 h2 _x24 _x30 h4 _x29 h6
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p false 0 4 := fun t => c14562 h _x42 h7 _x27 t _x24 _x30 _x29 _x7
  have h10 : ¬ p true 0 1 := fun t => c153 h _x24 t h6 h0 h8 h4
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h12 : ¬ p true 0 5 := fun t => c14633 h t h9 _x42 _x27 _x15 _x34 h2 _x24 _x30 h4 _x29 h6
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 3 5 := fun t => c14631 h t h10 h12 _x42 _x27 h0 h1 h2 _x24 _x30 h4 _x29 h6
  have h15 : ¬ p true 2 5 := fun t => c14276 h t _x24 h8 h1 h13 h2 _x42 h0 _x27 h6
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h18 : ¬ p true 0 2 := fun t => c667 h h2 t h0 _x42 h16 h4
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c14626 h h16 t _x42 _x27 h0 _x34 h2 _x24 _x30 h4 _x29 h6)
  have h20 : ¬ p false 0 3 := fun t => c110 h h13 t h5 h3 h1 h17
  have h21 : ¬ p false 3 4 := fun t => c38 h h13 h11 h5 t h1 h17
  have h22 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h18)
  have h23 : ¬ p true 4 5 := fun t => c725 h _x27 h2 t h16 h19 h0
  have h24 : ¬ p true 1 6 := fun t => c261 h _x27 h2 h4 h19 h6 t
  have h25 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h23)
  have h26 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h24)
  have h27 : ¬ p false 2 3 := fun t => c34 h h13 h11 h5 t h1 h25
  have h28 : ¬ p false 0 6 := fun t => c12570 h h25 h17 h3 h19 h2 h22 h8 h6 h5 t
  have h29 : ¬ p false 5 6 := fun t => c444 h h13 h22 h1 h3 h26 t
  exact c1718 h h20 h27 h21 h14 h28 _x15 h7 h29
theorem c14635 (_x4 : p false 0 4) (_x10 : p false 1 5) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x26 : p true 0 5) (_x21 : p false 5 6) (_x15 : ¬ p false 2 6) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 1 := fun t => c508 h _x4 t _x8 _x17 _x21 _x20
  exact c14490 h _x13 h0 _x21 _x15 _x19 _x10 _x26 _x14 _x20 _x4 _x9 _x8 _x7
end A5.SevenCert
