import A5Seven066
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c14636 (_x1 : ¬ p false 0 1) (_x4 : ¬ p false 0 4) (_x12 : ¬ p false 2 3) (_x10 : p false 1 5) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c14230 h _x1 _x12 _x14 _x19 _x20 _x4 t _x10 _x15 _x8 _x7)
  have h1 : ¬ p false 0 6 := fun t => c614 h t h0 _x17 _x8 _x9 _x20
  have h2 : ¬ p false 0 3 := fun t => c552 h h0 t _x8 _x9 _x20 _x21
  exact c929 h _x1 h2 _x4 h1 _x7 _x12 _x14 _x15
theorem c14637 (_x22 : p true 0 1) (_x26 : p true 0 5) (_x27 : p true 0 6) (_x15 : ¬ p false 2 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c14634 h t _x27 _x15 _x34 _x24 _x30 _x29 _x7
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 4 6 := fun t => c153 h _x24 _x22 h8 h2 t h6
  have h10 : ¬ p true 3 6 := fun t => c151 h h4 _x22 h8 h2 t h6
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h13 : ¬ p false 2 5 := fun t => c824 h h5 h7 h12 h1 t h3
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h15 : ¬ p true 4 5 := fun t => c687 h _x27 _x24 h6 t h14 h2
  have h16 : ¬ p true 3 5 := fun t => c719 h _x27 h4 h6 t h14 h2
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c1637 h _x29 t h16 h10 _x30 _x34 h15 h9)
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  have h20 : ¬ p true 1 5 := fun t => c59 h h4 _x22 t h14 h18 h6
  have h21 : ¬ p true 1 6 := fun t => c261 h _x27 h4 h6 h18 h8 t
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h20)
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h24 : ¬ p false 2 3 := fun t => c14239 h t h23 h17 _x22 h14 h11 h3 h22 _x27 h8
  have h25 : ¬ p false 0 4 := fun t => c14635 h t h22 h19 h17 h13 h11 _x26 h1 _x15 h3 h5 h7 _x7
  have h26 : p false 0 1 := Classical.byContradiction (fun t => c14636 h t h25 h24 h22 h19 h17 h13 h11 h1 _x15 h5 h7 _x7)
  have h27 : ¬ p false 0 5 := fun t => c510 h t h26 h7 h12 h11 h17
  have h28 : ¬ p false 0 6 := fun t => c506 h t h26 h7 h19 h17 h11
  exact c9134 h h12 h27 h28 h26 h19 h13 _x15 h23 h22 h17 h11
theorem c14638 (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x26 : p true 0 5) (_x27 : p true 0 6) (_x15 : ¬ p false 2 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c14634 h t _x27 _x15 _x34 _x24 _x30 _x29 _x7
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : ¬ p true 0 1 := fun t => c14637 h t _x26 _x27 _x15 _x34 _x24 _x30 _x29 _x7
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p false 0 3 := fun t => c524 h t h3 h4 _x20 h1 _x17
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 0 4 := fun t => c508 h t h3 h6 _x17 h1 _x20
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h14 : ¬ p true 4 5 := fun t => c687 h _x27 _x24 h11 t h13 h8
  have h15 : ¬ p true 4 6 := fun t => c689 h _x26 _x24 h11 t h8 h13
  have h16 : ¬ p true 3 5 := fun t => c719 h _x27 h10 h11 t h13 h8
  have h17 : ¬ p true 3 6 := fun t => c721 h _x26 h10 h11 t h8 h13
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c1637 h _x29 t h16 h17 _x30 _x34 h14 h15)
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h21 : ¬ p false 0 5 := fun t => c510 h t h3 h6 h20 _x20 h18
  have h22 : ¬ p false 0 6 := fun t => c506 h t h3 h6 _x17 h18 _x20
  have h23 : ¬ p true 1 5 := fun t => c141 h _x26 h10 h11 h19 h12 t
  have h24 : p false 2 3 := Classical.byContradiction (fun t => c914 h h5 h7 h21 h22 _x7 t _x14 _x15)
  have h25 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h23)
  exact c792 h h25 h6 h24 h9 _x20 h1
theorem c14639 (_x17 : p false 3 5) (_x20 : p false 4 6) (_x26 : p true 0 5) (_x27 : p true 0 6) (_x15 : ¬ p false 2 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c14634 h t _x27 _x15 _x34 _x24 _x30 _x29 _x7
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14638 h t _x17 _x20 _x26 _x27 _x15 _x34 _x24 _x30 _x29 _x7)
  have h9 : ¬ p false 1 6 := fun t => c810 h t h6 _x17 h8 h2 _x20
  have h10 : ¬ p false 2 3 := fun t => c796 h h4 h6 t h8 h1 _x20
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  exact c261 h _x27 h3 h5 h12 h7 h11
theorem c14640 (_x20 : p false 4 6) (_x26 : p true 0 5) (_x27 : p true 0 6) (_x15 : ¬ p false 2 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 1 := fun t => c14637 h t _x26 _x27 _x15 _x34 _x24 _x30 _x29 _x7
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : ¬ p true 5 6 := fun t => c14634 h t _x27 _x15 _x34 _x24 _x30 _x29 _x7
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 3 5 := fun t => c14639 h t _x20 _x26 _x27 _x15 _x34 _x24 _x30 _x29 _x7
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : ¬ p true 2 5 := fun t => c719 h _x27 h6 h8 h12 t h4
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h15 : ¬ p false 3 6 := fun t => c824 h h7 h9 t h3 h14 h5
  have h16 : ¬ p false 0 6 := fun t => c394 h t h1 h7 h5 h14 h3
  have h17 : ¬ p false 0 2 := fun t => c404 h t h1 h7 _x20 h3 h14
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h19 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h20 : ¬ p true 4 5 := fun t => c659 h _x26 h19 h4 h18 h8 t
  have h21 : ¬ p true 1 6 := fun t => c199 h h6 h19 h10 t h18 h8
  have h22 : ¬ p false 0 4 := fun t => c14527 h h1 h18 h5 h3 _x26 h14 _x20 t h7 h9 h10
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h20)
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h25 : ¬ p false 0 5 := fun t => c422 h t h1 h24 _x20 h5 h14
  have h26 : ¬ p false 3 4 := fun t => c802 h h24 h9 t h5 h14 h3
  exact c13305 h h25 h22 h15 h26 h24 h23 h14 _x20 h16 h11
theorem c14641 (_x33 : ¬ p true 2 3) (_x17 : p false 3 5) (_x35 : ¬ p true 2 5) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x22 : ¬ p true 0 1) (_x21 : p false 5 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c1211 h _x22 _x29 _x30 _x31 t _x33 _x34 _x35)
  have h4 : ¬ p false 1 6 := fun t => c826 h t h1 h0 h2 _x17 _x21
  have h5 : ¬ p true 1 6 := fun t => c201 h _x24 h3 _x28 t _x41 _x37
  exact c11 h h4 h5
theorem c14642 (_x33 : p true 2 3) (_x35 : ¬ p true 2 5) (_x41 : p true 4 6) (_x22 : ¬ p true 0 1) (_x26 : p true 0 5) (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c741 h _x27 _x26 t _x37 _x33 _x36
  have h1 : ¬ p true 1 6 := fun t => c261 h _x27 _x25 _x37 _x33 _x28 t
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c1342 h _x22 _x29 _x30 h1 _x35 t h0 _x42)
  exact c727 h _x26 _x25 _x41 _x36 _x33 h2
theorem c14643 (_x26 : p true 0 5) (_x27 : p true 0 6) (_x15 : ¬ p false 2 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c14634 h t _x27 _x15 _x34 _x24 _x30 _x29 _x7
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 0 1 := fun t => c14637 h t _x26 _x27 _x15 _x34 _x24 _x30 _x29 _x7
  have h7 : ¬ p false 4 6 := fun t => c14640 h t _x26 _x27 _x15 _x34 _x24 _x30 _x29 _x7
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p true 1 5 := fun t => c489 h _x26 h3 h8 h2 h5 t
  have h10 : ¬ p true 2 5 := fun t => c689 h _x26 _x24 h4 h8 h2 t
  have h11 : ¬ p true 2 3 := fun t => c14642 h t h10 h8 h6 _x26 h0 _x27 h2 h3 _x30 h4 _x29 h5
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c1211 h h6 _x29 _x30 h9 t h11 _x34 h10)
  have h13 : ¬ p false 3 5 := fun t => c14641 h h11 t h10 h9 h8 h6 h1 _x34 _x24 _x30 h4 _x29 h5
  have h14 : ¬ p true 3 5 := fun t => c663 h _x26 h12 h2 h8 h4 t
  exact c17 h h13 h14
theorem c14644 (_x22 : p true 0 1) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x15 : ¬ p false 2 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c14643 h t _x27 _x15 _x34 _x24 _x30 _x29 _x7
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 0 6 := fun t => c614 h t h1 _x17 h3 h2 _x20
  have h5 : ¬ p true 5 6 := fun t => c14634 h t _x27 _x15 _x34 _x24 _x30 _x29 _x7
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c552 h h1 t h3 h2 _x20 h6
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p true 4 6 := fun t => c153 h _x24 _x22 h12 h8 t h11
  have h14 : ¬ p true 3 6 := fun t => c151 h h10 _x22 h12 h8 t h11
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : ¬ p false 2 5 := fun t => c824 h h2 h3 h15 h6 t h9
  have h17 : ¬ p false 0 1 := fun t => c522 h h1 t h2 _x20 h15 _x17
  have h18 : ¬ p false 0 4 := fun t => c588 h h1 t h2 h3 h15 h6
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c929 h h17 h7 h18 h4 _x7 t h16 _x15)
  have h21 : ¬ p true 4 5 := fun t => c687 h _x27 _x24 h11 t h19 h8
  have h22 : ¬ p true 3 5 := fun t => c719 h _x27 h10 h11 t h19 h8
  have h23 : ¬ p false 1 5 := fun t => c792 h t h3 h20 h9 _x20 h6
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c1637 h _x29 t h22 h14 _x30 _x34 h21 h13)
  have h25 : p true 1 5 := Classical.byContradiction (fun t => c10 h h23 t)
  exact c59 h h10 _x22 h25 h19 h24 h11
theorem c14645 (_x17 : p false 3 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x15 : ¬ p false 2 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c14643 h t _x27 _x15 _x34 _x24 _x30 _x29 _x7
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p true 5 6 := fun t => c14634 h t _x27 _x15 _x34 _x24 _x30 _x29 _x7
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 0 6 := fun t => c614 h t h1 _x17 h9 h7 _x20
  have h12 : ¬ p false 0 2 := fun t => c90 h h1 t h5 h7 h9 _x17
  have h13 : ¬ p true 0 1 := fun t => c14644 h t _x17 _x20 _x27 _x15 _x34 _x24 _x30 _x29 _x7
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h15 : ¬ p false 3 4 := fun t => c504 h h1 h14 h9 t _x20 h3
  have h16 : ¬ p false 0 4 := fun t => c508 h t h14 h9 _x17 h3 _x20
  have h17 : ¬ p false 2 3 := fun t => c46 h h1 h14 h7 h5 t _x17
  have h18 : ¬ p false 3 6 := fun t => c522 h h1 h14 h7 _x20 t _x17
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h20 : ¬ p true 1 6 := fun t => c261 h _x27 h6 h8 h19 h10 t
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h22 : ¬ p false 2 5 := fun t => c9166 h h5 h16 h17 h18 h15 h11 h12 h14 _x17 t h21 _x20
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c14 h h22 t)
  have h24 : ¬ p true 4 5 := fun t => c687 h _x27 _x24 h8 t h23 h4
  have h25 : ¬ p true 3 5 := fun t => c719 h _x27 h6 h8 t h23 h4
  exact c1343 h h13 _x29 _x30 h20 h0 h25 h24 h2
theorem c14646 (_x20 : p false 4 6) (_x27 : p true 0 6) (_x15 : ¬ p false 2 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c14643 h t _x27 _x15 _x34 _x24 _x30 _x29 _x7
  have h1 : ¬ p true 5 6 := fun t => c14634 h t _x27 _x15 _x34 _x24 _x30 _x29 _x7
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p false 3 5 := fun t => c14645 h t _x20 _x27 _x15 _x34 _x24 _x30 _x29 _x7
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : ¬ p true 2 5 := fun t => c719 h _x27 h5 h7 h11 t h3
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : ¬ p false 3 6 := fun t => c824 h h6 h8 t h2 h13 h4
  have h15 : ¬ p false 2 3 := fun t => c796 h h6 h8 t h13 h2 _x20
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h18 : ¬ p true 0 1 := fun t => c151 h h5 t h9 h3 h16 h7
  have h19 : ¬ p true 1 6 := fun t => c261 h _x27 h5 h7 h17 h9 t
  have h20 : ¬ p true 4 5 := fun t => c725 h _x27 h5 t h11 h17 h3
  exact c1344 h h18 _x29 _x30 h19 h0 h12 h20 h1
theorem c14647 (_x17 : p false 3 5) (_x35 : ¬ p true 2 5) (_x22 : ¬ p true 0 1) (_x41 : p true 4 6) (_x26 : ¬ p true 0 5) (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) (_x13 : p false 2 4) (_x25 : p true 0 4) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h4 : ¬ p false 3 6 := fun t => c824 h h1 h2 t h0 h3 _x13
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h8 : ¬ p false 0 2 := fun t => c90 h h7 t _x13 h1 h2 _x17
  have h9 : ¬ p false 2 3 := fun t => c46 h h7 h6 h1 _x13 t _x17
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h12 : ¬ p true 1 6 := fun t => c199 h _x25 h10 _x28 t h5 _x37
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c1344 h _x22 _x29 _x30 h12 _x26 _x35 t _x42)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c1345 h _x22 _x29 _x30 h12 _x26 _x35 t _x42)
  exact c627 h _x27 h10 h11 h14 h13 _x41
theorem c14648 (_x33 : ¬ p true 2 3) (_x31 : ¬ p true 1 5) (_x38 : p true 3 5) (_x35 : ¬ p true 2 5) (_x22 : ¬ p true 0 1) (_x41 : p true 4 6) (_x5 : p false 0 5) (_x36 : p true 2 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c1211 h _x22 _x29 _x30 _x31 t _x33 _x34 _x35)
  have h5 : ¬ p false 4 5 := fun t => c34 h _x5 h0 h2 h3 h1 t
  have h6 : ¬ p true 4 5 := fun t => c665 h _x24 h4 _x36 _x41 t _x38
  exact c19 h h5 h6
theorem c14649 (_x27 : p true 0 6) (_x15 : ¬ p false 2 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 5 6 := fun t => c14634 h t _x27 _x15 _x34 _x24 _x30 _x29 _x7
  have h6 : ¬ p true 0 5 := fun t => c14643 h t _x27 _x15 _x34 _x24 _x30 _x29 _x7
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 4 6 := fun t => c14646 h t _x27 _x15 _x34 _x24 _x30 _x29 _x7
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p true 0 1 := fun t => c153 h _x24 t h4 h0 h9 h3
  have h11 : ¬ p true 2 5 := fun t => c14552 h h0 h5 h6 t h9 _x27 _x24 _x30 h3 _x29 h4
  have h12 : ¬ p false 3 5 := fun t => c14647 h t h11 h10 h9 h6 h5 _x27 h1 h2 _x30 h3 _x29 h4
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : ¬ p true 1 5 := fun t => c363 h _x27 _x24 h13 t h4 h0
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c14648 h t h14 h13 h11 h10 h9 h7 h0 _x34 _x24 _x30 _x29)
  have h16 : ¬ p true 1 6 := fun t => c261 h _x27 h2 h3 h15 h4 t
  have h17 : ¬ p true 4 5 := fun t => c725 h _x27 h2 t h13 h15 h0
  exact c1344 h h10 _x29 _x30 h16 h6 h11 h17 h5
theorem c14650 (_x42 : p true 5 6) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x36 : p true 2 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 3 := fun t => c717 h _x26 _x25 _x37 t _x36 _x42
  exact c14624 h _x22 h0 _x42 _x36 _x34 _x25 _x24 _x30 _x37 _x29 _x28
theorem c14651 (_x22 : p true 0 1) (_x17 : p false 3 5) (_x26 : p true 0 5) (_x15 : ¬ p false 2 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c14649 h t _x15 _x34 _x24 _x30 _x29 _x7
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p false 0 5 := fun t => c614 h h2 t _x17 h4 h3 h1
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p true 4 6 := fun t => c153 h _x24 _x22 h10 h6 t h9
  have h12 : ¬ p true 3 6 := fun t => c151 h h8 _x22 h10 h6 t h9
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p true 5 6 := fun t => c14650 h t _x22 _x26 h6 _x34 h8 _x24 _x30 h9 _x29 h10
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : ¬ p false 0 4 := fun t => c586 h h2 t h3 h4 _x17 h15
  have h17 : ¬ p false 2 5 := fun t => c824 h h3 h4 h13 h15 t h7
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h19 : ¬ p true 4 5 := fun t => c33 h _x24 _x22 h10 h18 t h9
  have h20 : ¬ p true 3 5 := fun t => c31 h h8 _x22 h10 h18 t h9
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h19)
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c1637 h _x29 t h20 h12 _x30 _x34 h19 h11)
  have h23 : ¬ p false 0 1 := fun t => c506 h h2 t h4 _x17 h21 h1
  have h24 : ¬ p false 0 3 := fun t => c550 h h2 t h4 h3 h21 h15
  have h25 : ¬ p true 1 5 := fun t => c59 h h8 _x22 t h18 h22 h9
  have h26 : p false 2 3 := Classical.byContradiction (fun t => c934 h h23 h24 h16 h5 _x7 t h17 _x15)
  have h27 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h25)
  exact c792 h h27 h4 h26 h7 h1 h15
theorem c14652 (_x17 : p false 3 5) (_x26 : p true 0 5) (_x15 : ¬ p false 2 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c14649 h t _x15 _x34 _x24 _x30 _x29 _x7
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 0 1 := fun t => c14651 h t _x17 _x26 _x15 _x34 _x24 _x30 _x29 _x7
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : ¬ p false 2 3 := fun t => c154 h h2 h10 h7 t h4 h1
  have h12 : ¬ p false 4 5 := fun t => c506 h h2 h10 h7 _x17 t h1
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h15 : ¬ p true 1 5 := fun t => c141 h _x26 h5 h6 h13 h8 t
  have h16 : ¬ p true 5 6 := fun t => c717 h _x26 h5 h6 h13 h3 t
  have h17 : ¬ p true 4 6 := fun t => c679 h _x26 _x24 h13 h3 t h14
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c1393 h h9 _x29 _x30 h15 h0 t h17 h16)
  have h21 : ¬ p false 0 2 := fun t => c416 h t h10 h18 h19 h1 h4
  have h22 : ¬ p true 0 2 := fun t => c659 h _x26 t h3 h20 h6 h14
  exact c2 h h21 h22
theorem c14653 (_x22 : p true 0 1) (_x38 : p true 3 5) (_x26 : p true 0 5) (_x36 : p true 2 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 3 6 := fun t => c151 h _x25 _x22 _x28 _x36 t _x37
  have h4 : ¬ p true 5 6 := fun t => c14650 h t _x22 _x26 _x36 _x34 _x25 _x24 _x30 _x37 _x29 _x28
  have h5 : ¬ p true 2 5 := fun t => c31 h _x25 _x22 _x28 t _x38 _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  exact c824 h h1 h2 h6 h7 h8 h0
theorem c14654 (_x26 : p true 0 5) (_x15 : ¬ p false 2 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c14649 h t _x15 _x34 _x24 _x30 _x29 _x7
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 3 5 := fun t => c14652 h t _x26 _x15 _x34 _x24 _x30 _x29 _x7
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p true 0 1 := fun t => c14653 h t h10 _x26 h3 _x34 h5 _x24 _x30 h6 _x29 h8
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h13 : ¬ p false 2 3 := fun t => c154 h h2 h12 h7 t h4 h1
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p true 1 5 := fun t => c141 h _x26 h5 h6 h14 h8 t
  have h16 : ¬ p true 5 6 := fun t => c717 h _x26 h5 h6 h14 h3 t
  have h17 : ¬ p true 4 6 := fun t => c727 h _x26 h5 t h3 h14 h10
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c1393 h h11 _x29 _x30 h15 h0 t h17 h16)
  have h20 : ¬ p false 2 5 := fun t => c406 h h2 h12 h18 t h4 h1
  have h21 : ¬ p true 2 5 := fun t => c721 h _x26 h5 h6 h19 h3 t
  exact c14 h h20 h21
theorem c14655 (_x22 : p true 0 1) (_x38 : p true 3 5) (_x36 : p true 2 6) (_x13 : p false 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c151 h _x25 _x22 _x28 _x36 t _x37
  have h1 : ¬ p true 2 5 := fun t => c31 h _x25 _x22 _x28 t _x38 _x37
  have h2 : ¬ p true 5 6 := fun t => c273 h _x24 _x22 _x28 _x36 t _x38
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  exact c824 h _x9 _x8 h3 h5 h4 _x13
theorem c14656 (_x42 : p true 5 6) (_x15 : ¬ p false 2 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 6 := fun t => c14649 h t _x15 _x34 _x24 _x30 _x29 _x7
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h1)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h10 : ¬ p true 0 5 := fun t => c14654 h t _x15 _x34 _x24 _x30 _x29 _x7
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 3 5 := fun t => c614 h h2 h11 t h3 h7 h4
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : ¬ p true 0 1 := fun t => c14655 h t h13 h9 h0 h8 _x24 h7 h6 h3 h5
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h16 : ¬ p false 2 3 := fun t => c154 h h2 h15 h3 t h0 h4
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h18 : ¬ p true 0 2 := fun t => c667 h h8 t h9 _x42 h13 h6
  have h19 : ¬ p true 4 5 := fun t => c681 h h8 _x24 h17 h9 _x42 t
  have h20 : ¬ p true 1 5 := fun t => c14598 h t h9 h17 h14 _x34 _x42 h10 h1 _x24 _x30 h6 h3 h5
  have h21 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h18)
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h19)
  have h23 : p true 4 6 := Classical.byContradiction (fun t => c1049 h h14 h18 h10 h1 _x30 _x34 h19 t)
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h20)
  have h25 : ¬ p false 3 4 := fun t => c94 h h11 h21 h0 t h3 h24
  have h26 : ¬ p false 3 6 := fun t => c164 h h21 h15 h3 t h4 h0
  have h27 : ¬ p false 2 5 := fun t => c12570 h h22 t h7 h17 h8 h21 h23 h5 h3 h2
  exact c14600 h h27 h19 h25 h26 h24 _x15 h14 _x34 _x42 h12 h10 h4 h1 _x24 _x30 h6 _x7
theorem c14657 (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) (_x38 : p true 3 5) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x36 : p true 2 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 0 1 := fun t => c14655 h t _x38 _x36 h1 _x25 _x24 h0 _x37 _x8 _x28
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 4 5 := fun t => c14597 h t _x31 _x36 h1 h3 _x24 h0 _x37 _x8 _x28
  have h5 : ¬ p true 0 2 := fun t => c79 h _x25 t _x28 _x31 _x38 _x37
  exact c1049 h h2 h5 _x26 _x27 _x30 _x34 h4 _x41
theorem c14658 (_x15 : ¬ p false 2 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : ¬ p true 0 6 := fun t => c14649 h t _x15 _x34 _x24 _x30 _x29 _x7
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h7)
  have h10 : ¬ p true 0 5 := fun t => c14654 h t _x15 _x34 _x24 _x30 _x29 _x7
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 3 5 := fun t => c614 h h8 h11 t h4 h2 h9
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : ¬ p true 0 1 := fun t => c14655 h t h13 h6 h0 h1 _x24 h2 h3 h4 h5
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h16 : ¬ p true 5 6 := fun t => c14656 h t _x15 _x34 _x24 _x30 _x29 _x7
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p false 2 5 := fun t => c394 h h8 h15 h2 h0 t h17
  have h19 : ¬ p false 0 3 := fun t => c552 h h11 t h4 h2 h9 h17
  have h20 : ¬ p false 3 4 := fun t => c504 h h11 h15 h4 t h9 h17
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  have h22 : ¬ p true 4 6 := fun t => c693 h h1 _x24 h13 h21 h6 t
  have h23 : ¬ p true 1 5 := fun t => c14657 h t h22 h13 h10 h7 h6 _x34 h1 _x24 _x30 h3 h4 h5
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h23)
  have h25 : p true 3 6 := Classical.byContradiction (fun t => c1393 h h14 _x29 _x30 h23 h7 t h22 h16)
  have h26 : ¬ p false 0 2 := fun t => c416 h t h15 h24 h17 h9 h0
  have h27 : ¬ p true 4 5 := fun t => c701 h h1 _x24 h25 h6 h21 t
  have h28 : ¬ p false 4 5 := fun t => c10400 h h19 h26 h12 _x15 h20 t h2 _x7 h18 h8 h11
  exact c19 h h28 h27
theorem c14659 (_x22 : p true 0 1) (_x26 : p true 0 5) (_x36 : p true 2 6) (_x15 : p false 2 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 5 6 := fun t => c14650 h t _x22 _x26 _x36 _x34 _x25 _x24 _x30 _x37 _x29 _x28
  have h4 : ¬ p true 3 5 := fun t => c14653 h _x22 t _x26 _x36 _x34 _x25 _x24 _x30 _x37 _x29 _x28
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  exact c816 h h1 h2 h6 h5 _x15 h0
theorem c14660 (_x20 : p false 4 6) (_x12 : p false 2 3) (_x42 : p true 5 6) (_x1 : p false 0 1) (_x36 : p true 2 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 0 6 := fun t => c14632 h _x20 _x42 t _x36 _x34 _x25 _x24 _x30 _x37 _x29 _x28
  have h3 : ¬ p false 0 6 := fun t => c154 h t _x1 h1 _x12 h0 _x20
  exact c6 h h3 h2
theorem c14661 (_x17 : p false 3 5) (_x26 : p true 0 5) (_x36 : p true 2 6) (_x15 : p false 2 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 1 := fun t => c14659 h t _x26 _x36 _x15 _x34 _x25 _x24 _x30 _x37 _x29 _x28
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p false 5 6 := fun t => c816 h h3 h4 _x17 t _x15 h2
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p true 2 3 := fun t => c717 h _x26 _x25 _x37 t _x36 h6
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p false 4 6 := fun t => c14660 h t h8 h6 h1 _x36 _x34 _x25 _x24 _x30 _x37 _x29 _x28
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p true 1 5 := fun t => c489 h _x26 _x25 h10 _x36 _x28 t
  have h12 : ¬ p true 2 5 := fun t => c689 h _x26 _x24 _x37 h10 _x36 t
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c1211 h h0 _x29 _x30 h11 t h7 _x34 h12)
  have h14 : ¬ p true 1 6 := fun t => c201 h _x24 h13 _x28 t h10 _x37
  have h15 : ¬ p true 4 5 := fun t => c669 h _x24 h13 _x36 h6 t _x37
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  exact c844 h h16 h3 h17 _x17 h8 _x15
theorem c14662 (_x42 : p true 5 6) (_x26 : p true 0 5) (_x36 : p true 2 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c14658 h t _x34 _x24 _x30 _x29 _x7)
  have h4 : ¬ p false 3 5 := fun t => c14661 h t _x26 _x36 h3 _x34 h2 _x24 _x30 h1 _x29 h0
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p true 0 1 := fun t => c14659 h t _x26 _x36 h3 _x34 h2 _x24 _x30 h1 _x29 h0
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : ¬ p true 2 3 := fun t => c717 h _x26 h2 h1 t _x36 _x42
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p true 0 6 := fun t => c14626 h h5 h8 _x42 t _x36 _x34 h2 _x24 _x30 h1 _x29 h0
  have h11 : ¬ p false 4 6 := fun t => c14660 h t h9 _x42 h7 _x36 _x34 h2 _x24 _x30 h1 _x29 h0
  exact c12692 h h11 _x7 _x29 h10
theorem c14663 (_x27 : p true 0 6) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x1 : p false 0 1) (_x26 : p true 0 5) (_x36 : p true 2 6) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 0 5 := fun t => c396 h t _x1 _x9 _x13 _x15 _x21
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 2 5 := fun t => c719 h _x27 _x25 _x37 h1 t _x36
  have h3 : ¬ p true 1 5 := fun t => c363 h _x27 _x24 h1 t _x28 _x36
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h6 : ¬ p false 3 6 := fun t => c824 h _x9 _x8 t _x21 h4 _x13
  have h7 : ¬ p false 0 6 := fun t => c14583 h _x13 h1 _x21 h4 _x36 _x26 t _x9 _x8 _x28
  have h8 : ¬ p false 2 3 := fun t => c796 h _x9 _x8 t h4 _x21 _x20
  have h9 : ¬ p false 0 2 := fun t => c404 h t _x1 _x9 _x20 _x21 h4
  have h10 : ¬ p false 0 4 := fun t => c408 h t _x1 h5 h4 _x15 _x20
  have h11 : ¬ p false 3 4 := fun t => c808 h h5 _x8 t _x20 _x15 h4
  exact c962 h h9 h10 h0 h7 h8 h11 _x17 h6
theorem c14664 (_x20 : p false 4 6) (_x42 : ¬ p true 5 6) (_x17 : ¬ p false 3 5) (_x22 : ¬ p true 0 1) (_x26 : p true 0 5) (_x36 : p true 2 6) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p true 0 6 := fun t => c14663 h t _x20 h0 _x17 h2 _x26 _x36 _x15 _x13 _x25 _x24 h3 _x37 h4 _x28
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : ¬ p false 2 3 := fun t => c154 h h6 h2 h4 t _x13 _x20
  have h8 : ¬ p false 2 5 := fun t => c394 h h6 h2 h3 _x13 t h0
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h11 : ¬ p true 1 5 := fun t => c141 h _x26 _x25 _x37 h9 _x28 t
  have h12 : ¬ p true 4 6 := fun t => c727 h _x26 _x25 t _x36 h9 h1
  have h13 : ¬ p true 3 6 := fun t => c721 h _x26 _x25 _x37 t _x36 h10
  exact c1393 h _x22 _x29 _x30 h11 h5 h13 h12 _x42
theorem c14665 (_x26 : p true 0 5) (_x36 : p true 2 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c14658 h t _x34 _x24 _x30 _x29 _x7)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 0 1 := fun t => c14659 h t _x26 _x36 h0 _x34 h2 _x24 _x30 h3 _x29 h4
  have h6 : ¬ p false 3 5 := fun t => c14661 h t _x26 _x36 h0 _x34 h2 _x24 _x30 h3 _x29 h4
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 5 6 := fun t => c14662 h t _x26 _x36 _x34 _x24 _x30 _x29 _x7
  have h9 : ¬ p false 4 6 := fun t => c14664 h t h8 h6 h5 _x26 _x36 h0 h1 h2 _x24 _x30 h3 _x29 h4
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p true 1 5 := fun t => c489 h _x26 h2 h10 _x36 h4 t
  have h12 : ¬ p true 2 5 := fun t => c689 h _x26 _x24 h3 h10 _x36 t
  have h13 : ¬ p true 2 3 := fun t => c727 h _x26 h2 h10 _x36 t h7
  have h14 : ¬ p true 0 2 := fun t => c663 h _x26 t _x36 h10 h3 h7
  exact c1211 h h5 _x29 _x30 h11 h14 h13 _x34 h12
theorem c14666 (_x22 : p true 0 1) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x15 : p false 2 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p true 3 6 := fun t => c151 h _x25 _x22 _x28 _x36 t _x37
  have h3 : ¬ p true 3 5 := fun t => c273 h _x24 _x22 _x28 _x36 _x42 t
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c14624 h _x22 t _x42 _x36 _x34 _x25 _x24 _x30 _x37 _x29 _x28)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h7 : ¬ p true 1 5 := fun t => c295 h _x24 _x22 t _x42 _x36 h4
  have h8 : ¬ p false 1 5 := fun t => c832 h t h1 h0 _x15 h5 h6
  exact c10 h h8 h7
theorem c14667 (_x17 : p false 3 5) (_x22 : ¬ p true 0 1) (_x42 : p true 5 6) (_x26 : ¬ p true 0 5) (_x36 : p true 2 6) (_x13 : p false 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 0 6 := fun t => c14631 h _x17 _x22 _x26 _x42 t _x36 _x13 h1 _x24 _x30 h3 _x29 h5
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h6)
  exact c614 h h7 h0 _x17 h4 h2 h8
theorem c14668 (_x20 : p false 4 6) (_x2 : p false 0 2) (_x42 : p true 5 6) (_x26 : ¬ p true 0 5) (_x36 : p true 2 6) (_x15 : p false 2 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 1 := fun t => c14666 h t _x42 _x36 _x15 _x34 _x25 _x24 _x30 _x37 _x29 _x28
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p true 0 6 := fun t => c14632 h _x20 _x42 t _x36 _x34 _x25 _x24 _x30 _x37 _x29 _x28
  have h6 : ¬ p false 2 3 := fun t => c14660 h _x20 t _x42 h1 _x36 _x34 _x25 _x24 _x30 _x37 _x29 _x28
  have h7 : ¬ p false 1 5 := fun t => c462 h h2 _x2 _x15 _x20 h3 t
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  exact c14598 h h9 _x36 h8 h0 _x34 _x42 _x26 h5 _x24 _x30 _x37 h4 _x28
theorem c14669 (_x42 : p true 5 6) (_x36 : p true 2 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c14665 h t _x36 _x34 _x24 _x30 _x29 _x7
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c14658 h t _x34 _x24 _x30 _x29 _x7)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 0 1 := fun t => c14666 h t _x42 _x36 h2 _x34 h4 _x24 _x30 h5 _x29 h6
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : ¬ p false 3 5 := fun t => c14667 h t h7 _x42 h0 _x36 h3 _x24 _x30 _x29 _x7
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p true 0 2 := fun t => c667 h h4 t _x36 _x42 h10 h5
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : ¬ p false 4 6 := fun t => c14668 h t h12 _x42 h0 _x36 h2 _x34 h4 _x24 _x30 h5 _x29 h6
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c12692 h h13 _x7 _x29 t)
  have h16 : ¬ p true 2 5 := fun t => c14276 h t _x24 h14 h3 h1 h4 _x42 _x36 h15 h6
  have h17 : ¬ p true 1 5 := fun t => c783 h t h6 _x36 h14 h5 h10
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c14648 h t h17 h10 h16 h7 h14 h1 _x36 _x34 _x24 _x30 _x29)
  have h19 : ¬ p true 1 6 := fun t => c261 h h15 h4 h5 h18 h6 t
  have h20 : ¬ p true 4 5 := fun t => c725 h h15 h4 t h10 h18 _x36
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h20)
  exact c418 h h1 h8 h21 h2 h3 h22
theorem c14670 (_x36 : p true 2 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c14658 h t _x34 _x24 _x30 _x29 _x7)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 0 5 := fun t => c14665 h t _x36 _x34 _x24 _x30 _x29 _x7
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p true 5 6 := fun t => c14669 h t _x36 _x34 _x24 _x30 _x29 _x7
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c816 h h3 h5 t h10 h0 h1
  have h12 : ¬ p false 0 1 := fun t => c396 h h8 t h3 h1 h0 h10
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h12 t)
  exact c14655 h h14 h13 _x36 h1 h2 _x24 h3 h4 h5 h6
theorem c14671 (_x35 : p true 2 5) (_x17 : p false 3 5) (_x26 : p true 0 5) (_x22 : p true 0 1) (_x42 : p true 5 6) (_x15 : p false 2 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p true 3 6 := fun t => c269 h _x24 _x22 _x28 _x35 _x42 t
  have h3 : ¬ p true 4 5 := fun t => c33 h _x24 _x22 _x28 _x35 t _x37
  have h4 : ¬ p true 3 5 := fun t => c31 h _x25 _x22 _x28 _x35 t _x37
  have h5 : ¬ p true 4 6 := fun t => c389 h _x25 _x22 _x28 _x35 _x42 t
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c1637 h _x29 t h4 h2 _x30 _x34 h3 h5)
  have h8 : ¬ p false 1 5 := fun t => c832 h t h1 h0 _x15 h6 _x17
  have h9 : ¬ p true 1 5 := fun t => c141 h _x26 _x25 _x37 h7 _x28 t
  exact c10 h h8 h9
theorem c14672 (_x17 : p false 3 5) (_x26 : p true 0 5) (_x22 : p true 0 1) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 2 6 := fun t => c14670 h t _x34 _x24 _x30 _x29 _x7
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c14658 h t _x34 _x24 _x30 _x29 _x7)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p false 5 6 := fun t => c816 h h4 h6 _x17 t h1 h2
  have h9 : ¬ p true 2 5 := fun t => c14671 h t _x17 _x26 _x22 _x42 h1 _x34 h3 _x24 _x30 h5 _x29 h7
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : ¬ p false 4 6 := fun t => c812 h h4 h6 _x17 h10 h1 t
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c12692 h h11 _x7 _x29 t)
  have h14 : ¬ p false 0 4 := fun t => c14562 h _x42 h11 h13 t _x24 _x30 _x29 _x7
  have h15 : ¬ p true 2 3 := fun t => c143 h h13 _x22 h7 t h5 h12
  have h16 : ¬ p true 1 5 := fun t => c537 h _x24 _x22 t _x42 h12 h5
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c1187 h _x29 _x30 h16 t h15 _x34 h9 h0)
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h19 : ¬ p true 4 5 := fun t => c549 h _x24 _x22 h17 _x42 t h5
  have h20 : ¬ p true 0 2 := fun t => c201 h _x24 t h7 h17 h12 h5
  have h21 : ¬ p false 3 6 := fun t => c832 h h18 h4 h2 h1 t _x17
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h19)
  have h23 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h20)
  have h24 : ¬ p false 1 6 := fun t => c814 h t h6 _x17 h22 h2 h1
  have h25 : ¬ p false 0 3 := fun t => c92 h t h23 h2 h4 h18 _x17
  have h26 : ¬ p false 0 1 := fun t => c44 h h23 t h6 _x17 h22 h2
  have h27 : ¬ p false 0 5 := fun t => c90 h t h23 h2 h4 h6 _x17
  exact c1118 h h26 h25 h14 h27 h24 h21 h11 h8
theorem c14673 (_x33 : ¬ p true 2 3) (_x20 : p false 4 6) (_x17 : ¬ p false 3 5) (_x22 : p true 0 1) (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x15 : p false 2 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 1 6 := fun t => c547 h _x25 _x22 t _x42 h0 _x37
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : ¬ p true 2 5 := fun t => c31 h _x25 _x22 _x28 t h0 _x37
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c1187 h _x29 _x30 t h1 _x33 _x34 h3 _x36)
  have h10 : ¬ p false 5 6 := fun t => c796 h h6 h7 h8 h4 t _x20
  have h11 : ¬ p false 4 5 := fun t => c794 h h2 h7 h8 h4 t _x20
  have h12 : ¬ p true 3 6 := fun t => c535 h _x25 _x22 h9 _x42 t _x37
  have h13 : ¬ p true 4 6 := fun t => c537 h _x24 _x22 h9 _x42 t _x37
  have h14 : ¬ p true 0 2 := fun t => c79 h _x25 t _x28 h9 h0 _x37
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c1596 h h14 _x33 _x34 h3 t h1 h12 h13)
  have h19 : ¬ p false 0 4 := fun t => c14515 h h15 h8 h9 _x20 h18 t _x24 _x37 h7 _x28
  have h20 : ¬ p false 1 5 := fun t => c848 h t h6 _x20 h16 h8 h4
  have h21 : ¬ p false 0 3 := fun t => c224 h t h17 _x15 _x20 h6 h7
  have h22 : ¬ p false 0 1 := fun t => c164 h h17 t h7 h16 _x20 h5
  have h23 : ¬ p false 0 6 := fun t => c210 h t h17 h5 h6 h7 h16
  exact c1068 h h22 h21 h19 h23 h20 _x17 h11 h10
theorem c14674 (_x20 : p false 4 6) (_x17 : ¬ p false 3 5) (_x26 : p true 0 5) (_x22 : p true 0 1) (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x15 : p false 2 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 2 5 := fun t => c31 h _x25 _x22 _x28 t h0 _x37
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c14673 h t _x20 _x17 _x22 _x42 _x36 _x15 _x34 _x25 _x24 _x30 _x37 _x29 _x28)
  have h6 : ¬ p true 1 5 := fun t => c141 h _x26 _x25 _x37 h5 _x28 t
  have h7 : ¬ p true 3 6 := fun t => c265 h _x26 _x22 _x28 h5 t _x42
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  exact c822 h h8 h4 h9 _x20 h3 h2
theorem c14675 (_x26 : p true 0 5) (_x22 : p true 0 1) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 2 6 := fun t => c14670 h t _x34 _x24 _x30 _x29 _x7
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c14658 h t _x34 _x24 _x30 _x29 _x7)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 3 5 := fun t => c14672 h t _x26 _x22 _x42 _x34 _x24 _x30 _x29 _x7
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p true 2 5 := fun t => c31 h h2 _x22 h4 t h6 h3
  have h8 : ¬ p false 4 6 := fun t => c14674 h t h5 _x26 _x22 _x42 h0 h1 _x34 h2 _x24 _x30 h3 _x29 h4
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c12692 h h8 _x7 _x29 t)
  exact c14565 h _x22 h6 _x34 h0 _x26 h7 h9 h10 _x30 h3 _x29 h4
theorem c14676 (_x20 : p false 4 6) (_x17 : p false 3 5) (_x5 : p false 0 5) (_x22 : p true 0 1) (_x42 : p true 5 6) (_x15 : p false 2 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 2 5 := fun t => c812 h h0 h1 _x17 t _x15 _x20
  have h3 : ¬ p false 0 6 := fun t => c614 h t _x5 _x17 h1 h0 _x20
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h6 : ¬ p true 3 6 := fun t => c269 h _x24 _x22 _x28 h4 _x42 t
  have h7 : ¬ p true 4 5 := fun t => c33 h _x24 _x22 _x28 h4 t _x37
  have h8 : ¬ p true 3 5 := fun t => c31 h _x25 _x22 _x28 h4 t _x37
  have h9 : ¬ p true 4 6 := fun t => c389 h _x25 _x22 _x28 h4 _x42 t
  have h10 : ¬ p true 2 3 := fun t => c715 h h5 _x25 _x37 t h4 _x42
  exact c1637 h _x29 h10 h8 h6 _x30 _x34 h7 h9
theorem c14677 (_x17 : p false 3 5) (_x22 : p true 0 1) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c14675 h t _x22 _x42 _x34 _x24 _x30 _x29 _x7
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p true 2 6 := fun t => c14670 h t _x34 _x24 _x30 _x29 _x7
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c14658 h t _x34 _x24 _x30 _x29 _x7)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p false 0 2 := fun t => c90 h h1 t h4 h6 h8 _x17
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p false 4 6 := fun t => c14676 h t _x17 h1 _x22 _x42 h3 _x34 h5 _x24 _x30 h7 _x29 h9
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c12692 h h12 _x7 _x29 t)
  have h15 : ¬ p true 2 3 := fun t => c143 h h14 _x22 h9 t h7 h13
  have h16 : ¬ p true 1 5 := fun t => c537 h _x24 _x22 t _x42 h13 h7
  have h17 : ¬ p true 2 5 := fun t => c389 h h5 _x22 h9 t _x42 h13
  have h18 : ¬ p true 1 6 := fun t => c201 h _x24 h11 h9 t h13 h7
  exact c1187 h _x29 _x30 h16 h18 h15 _x34 h17 h2
theorem c14678 (_x22 : p true 0 1) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 2 6 := fun t => c14670 h t _x34 _x24 _x30 _x29 _x7
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c14658 h t _x34 _x24 _x30 _x29 _x7)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 0 5 := fun t => c14675 h t _x22 _x42 _x34 _x24 _x30 _x29 _x7
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 3 5 := fun t => c14677 h t _x22 _x42 _x34 _x24 _x30 _x29 _x7
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p true 2 5 := fun t => c31 h h3 _x22 h6 t h10 h5
  have h12 : ¬ p true 1 6 := fun t => c547 h h3 _x22 t _x42 h10 h5
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h15 : ¬ p false 0 6 := fun t => c496 h t h8 h13 h2 h4 h14
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h17 : ¬ p true 2 3 := fun t => c263 h h16 _x22 h6 t h10 _x42
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c1187 h _x29 _x30 t h12 h17 _x34 h11 h0)
  have h19 : ¬ p false 4 6 := fun t => c14673 h h17 t h9 _x22 _x42 h0 h1 _x34 h3 _x24 _x30 h5 _x29 h6
  have h20 : ¬ p true 4 6 := fun t => c537 h _x24 _x22 h18 _x42 t h5
  exact c20 h h19 h20
theorem c14679 (_x40 : p true 4 5) (_x31 : p true 1 5) (_x33 : ¬ p true 2 3) (_x27 : p true 0 6) (_x22 : ¬ p true 0 1) (_x36 : ¬ p true 2 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 6 := fun t => c567 h _x27 _x24 _x37 _x40 _x31 t
  have h1 : ¬ p true 0 2 := fun t => c81 h _x24 t _x28 _x31 _x40 _x37
  exact c1205 h _x22 _x29 _x30 h0 h1 _x33 _x34 _x36
theorem c14680 (_x27 : p true 0 6) (_x20 : p false 4 6) (_x26 : p true 0 5) (_x17 : p false 3 5) (_x22 : ¬ p true 0 1) (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x15 : p false 2 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 2 5 := fun t => c812 h h0 h1 _x17 t _x15 _x20
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p true 2 3 := fun t => c715 h _x27 _x25 _x37 t h3 _x42
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p false 1 5 := fun t => c846 h t h0 _x20 _x15 h6 _x17
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h9 : ¬ p true 4 5 := fun t => c14679 h t h8 h5 _x27 _x22 _x36 _x34 _x24 _x30 _x37 _x29 _x28
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p false 1 6 := fun t => c814 h t h1 _x17 h10 h4 _x15
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p true 3 6 := fun t => c367 h _x26 _x24 t h12 _x28 h3
  have h14 : ¬ p true 4 6 := fun t => c487 h _x26 _x25 t h12 _x28 h3
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c1637 h _x29 h5 t h13 _x30 _x34 h9 h14)
  exact c365 h _x27 _x24 h15 h3 _x28 h12
theorem c14681 (_x20 : p false 4 6) (_x26 : p true 0 5) (_x17 : p false 3 5) (_x22 : ¬ p true 0 1) (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x15 : p false 2 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p false 5 6 := fun t => c816 h h2 h0 _x17 t _x15 h1
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h5 : ¬ p false 2 5 := fun t => c812 h h2 h0 _x17 t _x15 _x20
  have h6 : ¬ p true 0 6 := fun t => c14680 h t _x20 _x26 _x17 _x22 _x42 _x36 _x15 _x34 _x25 _x24 _x30 _x37 _x29 _x28
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h8 : ¬ p false 0 3 := fun t => c230 h h7 t h0 h2 h1 _x15
  have h9 : ¬ p false 2 3 := fun t => c154 h h7 h4 h0 t h1 _x20
  have h10 : ¬ p false 3 4 := fun t => c158 h h7 h4 h0 t h1 _x15
  have h11 : ¬ p false 0 5 := fun t => c614 h h7 t _x17 h0 h2 _x20
  have h12 : ¬ p false 4 5 := fun t => c506 h h7 h4 h0 _x17 t _x20
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c1668 h h8 h9 h10 t h11 h5 h12 h3)
  have h15 : ¬ p true 1 5 := fun t => c141 h _x26 _x25 _x37 h13 _x28 t
  have h16 : ¬ p false 1 5 := fun t => c832 h t h2 h1 _x15 h14 _x17
  exact c10 h h16 h15
theorem c14682 (_x31 : p true 1 5) (_x33 : ¬ p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x22 : ¬ p true 0 1) (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 2 := fun t => c437 h _x25 t _x28 _x31 _x42 _x41
  have h1 : ¬ p true 1 6 := fun t => c569 h _x26 _x24 _x37 _x41 t _x31
  exact c1205 h _x22 _x29 _x30 h1 h0 _x33 _x34 _x36
theorem c14683 (_x33 : ¬ p true 2 3) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x26 : p true 0 5) (_x22 : ¬ p true 0 1) (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c14682 h t _x33 _x41 _x26 _x22 _x42 _x36 _x34 _x25 _x24 _x30 _x37 _x29 _x28
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c1210 h _x22 _x29 _x30 h0 t _x33 _x34 _x36)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c1207 h _x22 _x29 _x30 h0 _x33 _x34 t _x36)
  exact c657 h _x24 h1 h2 _x42 _x41 _x37
theorem c14684 (_x26 : p true 0 5) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 1 := fun t => c14678 h t _x42 _x34 _x24 _x30 _x29 _x7
  have h1 : ¬ p true 2 6 := fun t => c14670 h t _x34 _x24 _x30 _x29 _x7
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c14658 h t _x34 _x24 _x30 _x29 _x7)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 4 6 := fun t => c14681 h t _x26 _x17 h0 _x42 h1 h2 _x34 h3 _x24 _x30 h4 _x29 h5
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c12692 h h6 _x7 _x29 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c14683 h t h7 h5 _x26 h0 _x42 h1 _x34 h3 _x24 _x30 h4 _x29)
  have h10 : ¬ p true 1 5 := fun t => c141 h _x26 h3 h4 h9 h5 t
  have h11 : ¬ p true 2 5 := fun t => c715 h h8 h3 h4 h9 t _x42
  have h12 : ¬ p true 0 2 := fun t => c625 h _x26 t h9 h4 h7 _x42
  exact c1208 h h0 _x29 _x30 h10 h12 _x34 h11 h1
theorem c14685 (_x20 : p false 4 6) (_x33 : p true 2 3) (_x5 : p false 0 5) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x15 : p false 2 6) (_x25 : p true 0 4) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 2 5 := fun t => c812 h _x9 _x8 _x17 t _x15 _x20
  have h1 : ¬ p false 0 6 := fun t => c614 h t _x5 _x17 _x8 _x9 _x20
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h h0 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  exact c715 h h3 _x25 _x37 _x33 h2 _x42
theorem c14686 (_x17 : p false 3 5) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 1 := fun t => c14678 h t _x42 _x34 _x24 _x30 _x29 _x7
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c14658 h t _x34 _x24 _x30 _x29 _x7)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 0 5 := fun t => c14684 h t _x17 _x42 _x34 _x24 _x30 _x29 _x7
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 0 2 := fun t => c90 h h10 t h3 h5 h7 _x17
  have h12 : ¬ p false 2 3 := fun t => c46 h h10 h1 h5 h3 t _x17
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h15 : ¬ p false 4 6 := fun t => c14685 h t h14 h10 _x17 _x42 h2 h4 h5 h6 h7
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c12692 h h15 _x7 _x29 t)
  have h18 : ¬ p true 2 5 := fun t => c657 h _x24 h13 t _x42 h16 h6
  have h19 : ¬ p true 1 6 := fun t => c201 h _x24 h13 h8 t h16 h6
  have h20 : ¬ p true 3 5 := fun t => c629 h h4 h13 h14 t _x42 h16
  have h21 : ¬ p true 4 5 := fun t => c623 h h17 h13 h14 h6 t _x42
  exact c1346 h h0 _x29 _x30 h19 h9 h18 h20 h21
theorem c14687 (_x35 : p true 2 5) (_x33 : ¬ p true 2 3) (_x20 : p false 4 6) (_x17 : ¬ p false 3 5) (_x22 : ¬ p true 0 1) (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x15 : p false 2 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : ¬ p false 0 6 := fun t => c154 h t h1 h2 h3 h0 _x20
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : ¬ p false 0 4 := fun t => c156 h t h1 h2 h3 _x15 _x20
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : ¬ p false 0 3 := fun t => c174 h t h1 h7 _x20 _x15 h3
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : ¬ p true 1 6 := fun t => c365 h h5 _x24 h9 _x35 _x28 t
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c1205 h _x22 _x29 _x30 h10 t _x33 _x34 _x36)
  have h12 : ¬ p true 1 5 := fun t => c79 h _x25 h11 _x28 t h9 _x37
  have h13 : ¬ p true 3 6 := fun t => c655 h _x25 h11 _x35 _x42 t _x37
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h16 : ¬ p false 4 5 := fun t => c798 h h14 h2 h3 _x15 _x20 t
  have h17 : ¬ p false 5 6 := fun t => c792 h h14 h2 h3 h0 _x20 t
  have h18 : ¬ p false 2 5 := fun t => c848 h h14 h7 _x20 h15 h3 t
  have h19 : ¬ p false 0 2 := fun t => c164 h t h1 h2 h15 _x20 h0
  exact c1062 h h19 h8 h6 h4 h18 _x17 h16 h17
theorem c14688 (_x33 : ¬ p true 2 3) (_x20 : p false 4 6) (_x17 : ¬ p false 3 5) (_x22 : ¬ p true 0 1) (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x15 : p false 2 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h5 : ¬ p false 0 6 := fun t => c154 h t h1 h3 h4 h2 _x20
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h7 : ¬ p true 2 5 := fun t => c14687 h t _x33 _x20 _x17 _x22 _x42 _x36 _x15 _x34 _x25 _x24 _x30 _x37 _x29 _x28
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c1207 h _x22 _x29 _x30 t _x33 _x34 h7 _x36)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c1202 h _x22 _x29 _x30 t _x33 _x34 h7 _x36)
  exact c599 h h6 _x25 _x37 h0 h8 h9
theorem c14689 (_x27 : p true 0 6) (_x10 : p false 1 5) (_x32 : ¬ p true 1 6) (_x33 : p true 2 3) (_x20 : p false 4 6) (_x17 : ¬ p false 3 5) (_x22 : ¬ p true 0 1) (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x15 : p false 2 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p true 2 5 := fun t => c715 h _x27 _x25 _x37 _x33 t _x42
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c1203 h _x22 _x29 _x30 _x32 t _x34 h5 _x36)
  have h8 : ¬ p false 0 5 := fun t => c402 h t h1 h3 _x20 _x15 h6
  have h9 : ¬ p false 0 6 := fun t => c406 h t h1 _x10 h6 h2 _x20
  have h10 : ¬ p false 0 4 := fun t => c408 h t h1 _x10 h6 _x15 _x20
  have h11 : ¬ p false 3 4 := fun t => c808 h _x10 h4 t _x20 _x15 h6
  have h12 : ¬ p false 3 6 := fun t => c822 h _x10 h4 t _x20 h2 h6
  have h13 : ¬ p true 4 5 := fun t => c623 h _x27 h7 _x33 _x37 t _x42
  have h14 : ¬ p false 4 5 := fun t => c13305 h h8 h10 h12 h11 h0 t h6 _x20 h9 _x17
  exact c19 h h14 h13
theorem c14690 (_x26 : p true 0 5) (_x20 : p false 4 6) (_x17 : ¬ p false 3 5) (_x22 : ¬ p true 0 1) (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x15 : p false 2 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c14688 h t _x20 _x17 _x22 _x42 _x36 _x15 _x34 _x25 _x24 _x30 _x37 _x29 _x28)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p true 1 5 := fun t => c141 h _x26 _x25 _x37 h0 _x28 t
  have h6 : ¬ p true 1 6 := fun t => c357 h _x26 _x24 h0 _x28 t _x42
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h8 : ¬ p true 0 6 := fun t => c14689 h t h7 h6 h0 _x20 _x17 _x22 _x42 _x36 _x15 _x34 _x25 _x30 _x37 _x29
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : ¬ p false 0 3 := fun t => c230 h h9 t h4 h3 h2 _x15
  have h11 : ¬ p false 2 3 := fun t => c154 h h9 h1 h4 t h2 _x20
  have h12 : ¬ p false 3 4 := fun t => c158 h h9 h1 h4 t h2 _x15
  have h13 : ¬ p false 2 5 := fun t => c406 h h9 h1 h7 t h2 _x20
  have h14 : ¬ p false 0 5 := fun t => c492 h h9 t h7 h3 h2 _x15
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h16 : ¬ p true 4 6 := fun t => c677 h _x25 _x24 h0 h15 _x42 t
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c1396 h _x22 _x29 _x30 h5 h8 _x36 t h16)
  have h18 : ¬ p true 0 2 := fun t => c655 h _x25 t h15 _x42 h17 _x37
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h18)
  have h20 : ¬ p false 5 6 := fun t => c442 h h9 h19 h2 h3 h7 t
  have h21 : ¬ p false 3 6 := fun t => c164 h h19 h1 h4 t _x20 h2
  exact c6363 h h20 h14 h21 h12 h1 _x15 _x20 h10 h13 h11 h19
theorem c14691 (_x20 : p false 4 6) (_x17 : ¬ p false 3 5) (_x22 : ¬ p true 0 1) (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x15 : p false 2 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c14688 h t _x20 _x17 _x22 _x42 _x36 _x15 _x34 _x25 _x24 _x30 _x37 _x29 _x28)
  have h5 : ¬ p true 0 5 := fun t => c14690 h t _x20 _x17 _x22 _x42 _x36 _x15 _x34 _x25 _x24 _x30 _x37 _x29 _x28
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 2 5 := fun t => c402 h h6 h1 h3 _x20 _x15 t
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : ¬ p true 4 6 := fun t => c677 h _x25 _x24 h4 h8 _x42 t
  have h10 : ¬ p true 0 6 := fun t => c715 h t _x25 _x37 h4 h8 _x42
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h12 : ¬ p false 1 5 := fun t => c492 h h11 h6 t h3 h2 _x15
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c117 h _x25 _x24 h4 _x28 h13 t
  have h15 : ¬ p true 0 2 := fun t => c79 h _x25 t _x28 h13 h0 _x37
  exact c1049 h _x22 h15 h5 h10 _x30 _x34 h14 h9
theorem c14692 (_x33 : ¬ p true 2 3) (_x27 : p true 0 6) (_x41 : p true 4 6) (_x38 : p true 3 5) (_x22 : ¬ p true 0 1) (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : ¬ p true 0 5 := fun t => c14683 h _x33 _x41 _x28 t _x22 _x42 _x36 _x34 _x25 _x24 _x30 _x37 _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 4 5 := fun t => c34 h h5 h0 h2 h3 h1 t
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : ¬ p true 1 5 := fun t => c14679 h h7 t _x33 _x27 _x22 _x36 _x34 _x24 _x30 _x37 _x29 _x28
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c1210 h _x22 _x29 _x30 h8 t _x33 _x34 _x36)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c1207 h _x22 _x29 _x30 h8 _x33 _x34 t _x36)
  exact c647 h _x27 h9 h10 _x38 _x37 _x41
theorem c14693 (_x27 : p true 0 6) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x38 : p true 3 5) (_x22 : ¬ p true 0 1) (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c14692 h t _x27 _x41 _x38 _x22 _x42 _x36 _x34 _x25 _x24 _x30 _x37 _x29 _x28)
  have h1 : ¬ p true 1 6 := fun t => c237 h _x25 _x24 h0 _x28 t _x41
  have h2 : ¬ p true 2 5 := fun t => c677 h _x25 _x24 h0 t _x42 _x41
  have h3 : ¬ p true 0 2 := fun t => c629 h _x25 t h0 _x38 _x42 _x41
  exact c1203 h _x22 _x29 _x30 h1 h3 _x34 h2 _x36
theorem c14694 (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 2 6 := fun t => c14670 h t _x34 _x24 _x30 _x29 _x7
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c14658 h t _x34 _x24 _x30 _x29 _x7)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 0 1 := fun t => c14678 h t _x42 _x34 _x24 _x30 _x29 _x7
  have h6 : ¬ p false 3 5 := fun t => c14686 h t _x42 _x34 _x24 _x30 _x29 _x7
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p false 4 6 := fun t => c14691 h t h6 h5 _x42 h0 h1 _x34 h2 _x24 _x30 h3 _x29 h4
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c12692 h h8 _x7 _x29 t)
  exact c14693 h h10 h9 h4 h7 h5 _x42 h0 _x34 h2 _x24 _x30 h3 _x29
theorem c14695 (_x5 : ¬ p false 0 5) (_x1 : ¬ p false 0 1) (_x10 : p false 1 5) (_x16 : ¬ p false 3 4) (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) (_x20 : p false 4 6) (_x18 : ¬ p false 3 6) (_x14 : p false 2 5) (_x17 : ¬ p false 3 5) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x9 : p false 1 4) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c13323 h _x12 _x5 t _x16 _x21 _x9 _x1 _x14 _x13 _x17)
  have h1 : ¬ p false 0 2 := fun t => c452 h h0 t _x14 _x10 _x11 _x20
  have h2 : ¬ p false 0 6 := fun t => c478 h t h0 _x13 _x14 _x10 _x11
  exact c5806 h h2 h1 _x16 _x18 _x1 _x14 _x20 _x15 _x5 _x9 _x12
theorem c14696 (_x1 : ¬ p false 0 1) (_x10 : p false 1 5) (_x9 : p false 1 4) (_x16 : ¬ p false 3 4) (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) (_x20 : p false 4 6) (_x18 : ¬ p false 3 6) (_x14 : p false 2 5) (_x17 : ¬ p false 3 5) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x13 : p false 2 4) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c14695 h t _x1 _x10 _x16 _x11 _x12 _x20 _x18 _x14 _x17 _x21 _x15 _x13 _x9)
  have h1 : ¬ p false 0 6 := fun t => c496 h t h0 _x14 _x13 _x9 _x11
  have h2 : ¬ p false 0 4 := fun t => c472 h h0 t _x9 _x11 _x15 _x14
  have h3 : ¬ p false 0 2 := fun t => c444 h h0 t _x13 _x9 _x11 _x21
  exact c977 h _x1 h3 h2 h1 _x12 _x16 _x17 _x18
theorem c14697 (_x1 : p false 0 1) (_x16 : ¬ p false 3 4) (_x11 : p false 1 6) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x18 : ¬ p false 3 6) (_x14 : p false 2 5) (_x17 : ¬ p false 3 5) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x9 : p false 1 4) : False := by
  have h0 : ¬ p false 0 5 := fun t => c396 h t _x1 _x9 _x13 _x15 _x21
  have h1 : ¬ p false 0 6 := fun t => c394 h t _x1 _x9 _x13 _x14 _x21
  have h2 : ¬ p false 0 4 := fun t => c426 h t _x1 _x11 _x21 _x14 _x13
  exact c13305 h h0 h2 _x18 _x16 _x11 _x19 _x14 _x20 h1 _x17
theorem c14698 (_x27 : p true 0 6) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x25 : p true 0 4) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c796 h _x9 _x8 t _x14 _x21 _x20
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p false 3 6 := fun t => c824 h _x9 _x8 t _x21 _x14 _x13
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p false 3 5 := fun t => c816 h _x9 _x8 t _x21 _x15 _x13
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p true 1 6 := fun t => c261 h _x27 _x25 _x37 h1 _x28 t
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p false 3 4 := fun t => c802 h h7 _x8 t _x13 _x14 _x21
  have h9 : ¬ p false 0 1 := fun t => c14697 h t h8 h7 _x19 _x20 h2 _x14 h4 _x21 _x15 _x13 _x9
  have h10 : ¬ p false 1 5 := fun t => c14696 h h9 t _x9 h8 h7 h0 _x20 h2 _x14 h4 _x21 _x15 _x13
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p true 0 5 := fun t => c371 h _x27 t h11 _x28 h1 h3
  have h13 : ¬ p true 0 2 := fun t => c79 h _x25 t _x28 h11 h5 _x37
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  exact c444 h h14 h15 _x13 _x9 h7 _x21
theorem c14699 (_x20 : p false 4 6) (_x22 : p true 0 1) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x25 : p true 0 4) (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 3 5 := fun t => c816 h _x9 h0 t _x21 _x15 _x13
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : ¬ p true 2 5 := fun t => c31 h _x25 _x22 h3 t h2 h4
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : ¬ p false 3 6 := fun t => c824 h _x9 h0 t _x21 h6 _x13
  have h8 : ¬ p false 2 3 := fun t => c796 h _x9 h0 t h6 _x21 _x20
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : ¬ p true 4 5 := fun t => c25 h _x25 _x22 h3 h9 h2 t
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p true 0 6 := fun t => c14698 h t h11 _x20 h6 _x21 _x15 _x13 _x25 _x9 h4 h0 h3
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h12)
  have h14 : ¬ p false 0 1 := fun t => c398 h h13 t _x9 h11 h6 _x15
  have h15 : ¬ p false 0 5 := fun t => c10642 h _x15 h11 _x7 _x9 h14 h8 h7 h1 h6 _x13 h13 t
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h17 : ¬ p true 1 5 := fun t => c141 h h16 _x25 h4 h9 h3 t
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h19 : ¬ p false 3 4 := fun t => c804 h h18 h0 t _x13 _x15 _x21
  have h20 : ¬ p false 0 4 := fun t => c470 h h13 t _x9 h18 h6 _x15
  exact c13323 h h8 h15 h20 h19 _x21 _x9 h14 h6 _x13 h1
theorem c14700 (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c14658 h t _x34 _x24 _x30 _x29 _x7)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p true 5 6 := fun t => c14694 h t _x34 _x24 _x30 _x29 _x7
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p false 3 5 := fun t => c816 h h3 h0 t h5 h1 h2
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 2 6 := fun t => c14670 h t _x34 _x24 _x30 _x29 _x7
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p true 2 5 := fun t => c31 h h9 _x22 h11 t h7 h10
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : ¬ p false 3 6 := fun t => c824 h h3 h0 t h5 h13 h2
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p false 4 6 := fun t => c14699 h t _x22 h5 h1 h2 h9 h3 _x29 _x7
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c12692 h h16 _x7 _x29 t)
  have h19 : ¬ p true 1 5 := fun t => c527 h h18 _x22 t h7 h10 h17
  have h20 : ¬ p true 2 3 := fun t => c145 h h9 _x22 h11 t h15 h17
  have h21 : ¬ p true 0 5 := fun t => c14565 h _x22 h7 _x34 h8 t h12 h17 h18 _x30 h10 _x29 h11
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c1187 h _x29 _x30 h19 t h20 _x34 h12 h8)
  exact c10828 h h22 h4 h9 _x24 h19 h10 h8 h11 _x22 h17 _x34 h21
theorem c14701 (_x33 : ¬ p true 2 3) (_x20 : p false 4 6) (_x22 : ¬ p true 0 1) (_x21 : p false 5 6) (_x36 : ¬ p true 2 6) (_x15 : p false 2 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h5 : ¬ p false 0 6 := fun t => c154 h t h0 h3 h4 h1 _x20
  have h6 : ¬ p false 4 5 := fun t => c800 h h2 h3 h4 _x15 _x21 t
  have h7 : ¬ p false 1 5 := fun t => c792 h t h3 h4 h1 _x20 _x21
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  exact c14679 h h9 h10 _x33 h8 _x22 _x36 _x34 _x24 _x30 _x37 _x29 _x28
theorem c14702 (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x12 : ¬ p false 2 3) (_x10 : p false 1 5) (_x5 : ¬ p false 0 5) (_x1 : p false 0 1) (_x17 : ¬ p false 3 5) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c818 h _x10 _x8 t _x15 _x13 _x19
  have h1 : ¬ p false 0 6 := fun t => c410 h t _x1 _x10 _x19 _x13 _x15
  exact c962 h _x2 _x4 _x5 h1 _x12 _x16 _x17 h0
theorem c14703 (_x14 : p false 2 5) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x12 : ¬ p false 2 3) (_x5 : ¬ p false 0 5) (_x1 : p false 0 1) (_x17 : ¬ p false 3 5) (_x21 : p false 5 6) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c824 h _x9 _x8 t _x21 _x14 _x13
  have h1 : ¬ p false 0 6 := fun t => c394 h t _x1 _x9 _x13 _x14 _x21
  exact c962 h _x2 _x4 _x5 h1 _x12 _x16 _x17 h0
theorem c14704 (_x27 : p true 0 6) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x22 : ¬ p true 0 1) (_x38 : p true 3 5) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c627 h _x27 _x23 _x33 _x38 _x40 t
  have h1 : ¬ p true 3 6 := fun t => c723 h _x27 _x25 _x40 _x35 _x33 t
  exact c1392 h _x22 _x29 _x30 _x31 _x36 h1 h0 _x42
theorem c14705 (_x35 : p true 2 5) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x23 : p true 0 2) (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x22 : ¬ p true 0 1) (_x38 : p true 3 5) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x30 : ¬ p true 1 4) : False := by
  have h0 : ¬ p true 0 6 := fun t => c14704 h t _x35 _x40 _x23 _x31 _x33 _x22 _x38 _x42 _x36 _x25 _x30 _x29
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c1394 h _x22 _x29 _x30 _x31 h0 _x36 t _x42)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c1395 h _x22 _x29 _x30 _x31 h0 _x36 t _x42)
  exact c649 h _x25 _x23 _x35 _x38 h2 h1
theorem c14706 (_x20 : p false 4 6) (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x15 : p false 2 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h4 : ¬ p false 0 5 := fun t => c396 h t h3 h2 h0 _x15 h1
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 3 5 := fun t => c816 h h2 h6 t h1 _x15 h0
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c14701 h t _x20 _x22 h1 _x36 _x15 _x34 _x24 _x30 _x37 _x29 _x28)
  have h10 : ¬ p true 1 5 := fun t => c141 h h5 _x25 _x37 h9 _x28 t
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : ¬ p false 2 3 := fun t => c792 h h11 h6 t h0 _x20 h1
  have h13 : ¬ p false 3 4 := fun t => c804 h h11 h6 t h0 _x15 h1
  have h14 : ¬ p false 0 4 := fun t => c414 h t h3 h11 h1 _x15 h0
  have h15 : ¬ p false 0 2 := fun t => c416 h t h3 h11 h1 _x20 h0
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : ¬ p false 4 5 := fun t => c14702 h t h15 h14 h13 h12 h11 h4 h3 h7 _x15 h0 h6
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h19 : ¬ p false 2 5 := fun t => c14703 h t h15 h14 h13 h12 h4 h3 h7 h1 h0 h2 h6
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  exact c14705 h h20 h18 _x29 h16 h10 h9 _x22 h8 _x42 _x36 _x25 _x30
theorem c14707 (_x33 : ¬ p true 2 3) (_x27 : p true 0 6) (_x41 : p true 4 6) (_x22 : ¬ p true 0 1) (_x21 : p false 5 6) (_x36 : ¬ p true 2 6) (_x15 : p false 2 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p false 3 5 := fun t => c816 h h2 h0 t _x21 _x15 h1
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h6 : ¬ p false 4 5 := fun t => c800 h h2 h0 h5 _x15 _x21 t
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : ¬ p true 1 5 := fun t => c14679 h h7 t _x33 _x27 _x22 _x36 _x34 _x24 _x30 _x37 _x29 _x28
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c1210 h _x22 _x29 _x30 h8 t _x33 _x34 _x36)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c1207 h _x22 _x29 _x30 h8 _x33 _x34 t _x36)
  exact c647 h _x27 h9 h10 h4 _x37 _x41
theorem c14708 (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c14658 h t _x34 _x24 _x30 _x29 _x7)
  have h7 : ¬ p true 2 6 := fun t => c14670 h t _x34 _x24 _x30 _x29 _x7
  have h8 : ¬ p true 5 6 := fun t => c14694 h t _x34 _x24 _x30 _x29 _x7
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p false 3 5 := fun t => c816 h h1 h3 t h9 h6 h5
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : ¬ p true 0 1 := fun t => c14700 h t _x34 _x24 _x30 _x29 _x7
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h14 : ¬ p false 0 5 := fun t => c396 h t h13 h1 h5 h6 h9
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h16 : ¬ p false 4 6 := fun t => c14706 h t h12 h8 h7 h6 _x34 h0 _x24 _x30 h2 _x29 h4
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c12692 h h16 _x7 _x29 t)
  have h19 : ¬ p false 0 4 := fun t => c14569 h h15 h8 h16 h18 t _x24 _x30 h2 _x29 h4
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c14707 h t h18 h17 h12 h9 h7 h6 _x34 _x24 _x30 h2 _x29 h4)
  have h21 : ¬ p true 1 5 := fun t => c141 h h15 h0 h2 h20 h4 t
  have h22 : ¬ p true 1 6 := fun t => c237 h h0 _x24 h20 h4 t h17
  have h23 : ¬ p true 2 5 := fun t => c731 h h18 h15 t h20 h2 h17
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h21)
  have h25 : p true 0 2 := Classical.byContradiction (fun t => c1203 h h12 _x29 _x30 h22 t _x34 h23 h7)
  have h26 : ¬ p false 3 4 := fun t => c804 h h24 h3 t h5 h6 h9
  have h27 : ¬ p true 4 5 := fun t => c627 h h18 h25 h20 h11 t h17
  have h28 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h27)
  have h29 : ¬ p false 2 3 := fun t => c800 h h1 h3 t h6 h9 h28
  have h30 : ¬ p false 0 2 := fun t => c400 h t h13 h1 h28 h9 h6
  exact c14702 h h28 h30 h19 h26 h29 h24 h14 h13 h10 h6 h5 h3
theorem c14709 (_x15 : ¬ p false 2 6) (_x22 : p true 0 1) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p true 0 5 := fun t => c685 h t _x24 h0 _x34 h3 _x42
  have h5 : ¬ p true 3 5 := fun t => c697 h _x25 _x24 t _x42 h3 _x34
  have h6 : ¬ p true 1 6 := fun t => c181 h _x24 _x22 t h3 _x34 h0
  have h7 : ¬ p true 4 6 := fun t => c153 h _x24 _x22 h2 h3 t h0
  have h8 : ¬ p true 3 6 := fun t => c151 h _x25 _x22 h2 h3 t h0
  have h9 : ¬ p true 4 5 := fun t => c393 h _x25 _x22 h2 h3 _x42 t
  have h10 : ¬ p true 1 5 := fun t => c415 h _x25 _x22 t _x42 h3 _x34
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h18 : ¬ p false 0 6 := fun t => c614 h t h11 h12 h1 _x9 h14
  have h19 : ¬ p false 0 4 := fun t => c606 h h11 t h14 h13 h1 h12
  have h20 : ¬ p false 0 3 := fun t => c558 h h11 t h1 h13 h14 h16
  have h21 : ¬ p false 0 1 := fun t => c522 h h11 t _x9 h14 h15 h12
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c8909 h _x7 h19 h21 t h20 h15 h13 _x15 h18 h17 h16)
  have h23 : ¬ p false 2 4 := fun t => c810 h h13 h1 h12 h22 t h14
  exact c14284 h h15 _x9 h21 h20 h22 h18 h14 h23 h11 h17 _x15 h1 _x7
theorem c14710 (_x31 : p true 1 5) (_x20 : p false 4 6) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c475 h t _x25 _x34 _x28 _x31 _x42
  have h1 : ¬ p true 0 5 := fun t => c125 h t _x24 _x37 _x34 _x28 _x31
  have h2 : ¬ p true 3 5 := fun t => c127 h _x25 _x24 t _x31 _x28 _x34
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  exact c614 h h3 h4 h5 _x8 _x9 _x20
theorem c14711 (_x17 : p false 3 5) (_x20 : p false 4 6) (_x22 : p true 0 1) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : ¬ p true 1 5 := fun t => c14710 h t _x20 _x42 _x34 _x25 _x24 _x9 h2 h1 h0
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c14709 h t _x22 _x42 _x34 _x25 _x24 _x9 _x29 _x7)
  have h6 : ¬ p false 2 5 := fun t => c812 h _x9 h1 _x17 t h5 _x20
  have h7 : ¬ p false 2 3 := fun t => c846 h h4 _x9 _x20 h5 t _x17
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h10 : ¬ p true 3 6 := fun t => c269 h _x24 _x22 h0 h8 _x42 t
  have h11 : ¬ p true 4 5 := fun t => c33 h _x24 _x22 h0 h8 t h2
  have h12 : ¬ p true 1 6 := fun t => c427 h _x25 _x22 t _x42 h8 _x34
  have h13 : ¬ p true 0 6 := fun t => c683 h t _x24 h2 _x34 h8 _x42
  have h14 : ¬ p false 0 5 := fun t => c14685 h _x20 h9 t _x17 _x42 h5 _x25 _x9 h2 h1
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h13)
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c12988 h _x17 _x9 h6 h14 h17 h5 t h16 _x7 h1 h18)
  exact c518 h h18 h19 _x9 h16 _x17 h15
theorem c14712 (_x20 : p false 4 6) (_x22 : p true 0 1) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c14709 h t _x22 _x42 _x34 _x25 _x24 _x9 _x29 _x7)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 1 5 := fun t => c14710 h t _x20 _x42 _x34 _x25 _x24 _x9 h1 h2 h3
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : ¬ p false 3 5 := fun t => c14711 h t _x20 _x22 _x42 _x34 _x25 _x24 _x9 _x29 _x7
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 2 6 := fun t => c697 h _x25 _x24 h7 _x42 t _x34
  have h9 : ¬ p true 1 6 := fun t => c755 h t h3 _x34 h1 h7 _x42
  have h10 : ¬ p true 0 5 := fun t => c27 h t _x22 h3 _x34 h1 h7
  have h11 : ¬ p true 4 5 := fun t => c29 h _x24 _x22 h3 _x34 t h7
  have h12 : ¬ p true 2 5 := fun t => c31 h _x25 _x22 h3 t h7 h1
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h17 : ¬ p false 0 2 := fun t => c458 h h14 t h0 h13 _x9 h15
  have h18 : ¬ p false 2 3 := fun t => c798 h h5 h2 t h0 _x20 h15
  have h19 : ¬ p false 3 6 := fun t => c820 h _x9 h2 t h0 h16 h15
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h23 : ¬ p true 0 6 := fun t => c635 h t h20 _x34 h1 h7 _x42
  exact c7587 h h21 h8 h23 h12 h10 _x25 _x22 h9 h22 _x34 h3 h7
theorem c14713 (_x22 : p true 0 1) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c14709 h t _x22 _x42 _x34 _x25 _x24 _x9 _x29 _x7)
  have h3 : ¬ p false 4 6 := fun t => c14712 h t _x22 _x42 _x34 _x25 _x24 _x9 _x29 _x7
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c12692 h h3 _x7 _x29 t)
  have h6 : ¬ p true 3 6 := fun t => c149 h _x24 _x22 h1 _x34 h4 t
  have h7 : ¬ p true 2 5 := fun t => c389 h _x25 _x22 h1 t _x42 h4
  have h8 : ¬ p true 4 5 := fun t => c383 h h5 _x22 h1 _x34 t _x42
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  exact c820 h _x9 h0 h9 h2 h10 h11
theorem c14714 (_x20 : p false 4 6) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) (_x22 : ¬ p true 0 1) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p true 3 5 := fun t => c697 h _x25 _x24 t _x42 h0 _x34
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : ¬ p true 0 5 := fun t => c685 h t _x24 _x37 _x34 h0 _x42
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p false 0 6 := fun t => c614 h t h4 h2 h7 h6 _x20
  have h9 : ¬ p false 3 6 := fun t => c522 h h4 h5 h6 _x20 t h2
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h11 : ¬ p true 2 5 := fun t => c683 h h10 _x24 _x37 _x34 t _x42
  have h12 : ¬ p true 1 6 := fun t => c245 h h10 _x24 _x37 _x34 _x28 t
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h15 : ¬ p true 2 3 := fun t => c14422 h _x42 h11 _x22 h12 t _x30 _x25 _x34 h3 _x24 h0 _x29
  have h16 : ¬ p false 3 4 := fun t => c542 h h4 h5 h14 _x20 t h2
  have h17 : ¬ p false 0 4 := fun t => c606 h h4 t _x20 h14 h7 h2
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h19 : ¬ p false 5 6 := fun t => c796 h h6 h7 h18 h13 t _x20
  have h20 : ¬ p false 4 5 := fun t => c794 h h14 h7 h18 h13 t _x20
  exact c1818 h h17 _x13 h16 h20 h8 _x15 h9 h19
theorem c14715 (_x15 : ¬ p false 2 6) (_x42 : p true 5 6) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c14708 h t _x24 _x30 _x29 _x7)
  have h3 : ¬ p true 0 1 := fun t => c14713 h t _x42 h2 h1 _x24 h0 _x29 _x7
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : ¬ p true 0 5 := fun t => c685 h t _x24 h5 h2 h8 _x42
  have h10 : ¬ p true 3 5 := fun t => c697 h h1 _x24 t _x42 h8 h2
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h13 : ¬ p false 2 4 := fun t => c14667 h h12 h3 _x42 h9 h8 t _x24 _x30 _x29 _x7
  have h14 : ¬ p false 4 6 := fun t => c14714 h t h13 _x15 h3 _x42 h2 h1 _x24 _x30 h5 _x29 h7
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c12692 h h14 _x7 _x29 t)
  have h16 : ¬ p false 0 4 := fun t => c14562 h _x42 h14 h15 t _x24 _x30 _x29 _x7
  have h17 : ¬ p true 2 5 := fun t => c683 h h15 _x24 h5 h2 t _x42
  have h18 : ¬ p true 1 6 := fun t => c245 h h15 _x24 h5 h2 h7 t
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c1346 h h3 _x29 _x30 h18 h9 h17 h10 t)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h22 : ¬ p true 2 3 := fun t => c14422 h _x42 h17 h3 h18 t _x30 h1 h2 h9 _x24 h8 _x29
  have h23 : ¬ p true 0 2 := fun t => c669 h _x24 t h8 _x42 h20 h5
  have h24 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h22)
  have h25 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h23)
  have h26 : ¬ p false 0 6 := fun t => c376 h t h11 h19 h24 h6 h21
  have h27 : ¬ p false 3 4 := fun t => c50 h h11 h4 h0 t h24 h19
  have h28 : ¬ p false 3 6 := fun t => c302 h h11 h4 h21 t h24 h19
  have h29 : ¬ p false 5 6 := fun t => c308 h h25 h4 h21 t h12 h24
  have h30 : ¬ p false 4 5 := fun t => c82 h h11 h25 h24 h6 h0 t
  exact c1818 h h16 h13 h27 h30 h26 _x15 h28 h29
theorem c14716 (_x27 : p true 0 6) (_x20 : p false 4 6) (_x15 : p false 2 6) (_x22 : ¬ p true 0 1) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p true 1 5 := fun t => c14710 h t _x20 _x42 _x34 _x25 _x24 h0 _x37 _x8 _x28
  have h2 : ¬ p true 2 5 := fun t => c683 h _x27 _x24 _x37 _x34 t _x42
  have h3 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 _x37 _x34 _x28 t
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h5 : ¬ p false 3 5 := fun t => c812 h h0 _x8 t h4 _x15 _x20
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p true 2 6 := fun t => c697 h _x25 _x24 h6 _x42 t _x34
  have h8 : ¬ p true 0 2 := fun t => c635 h _x27 t _x34 _x37 h6 _x42
  have h9 : ¬ p true 2 3 := fun t => c707 h _x27 _x25 _x34 t h6 _x42
  exact c1194 h _x22 _x30 h1 h3 h8 h9 h2 h7
theorem c14717 (_x17 : p false 3 5) (_x27 : ¬ p true 0 6) (_x31 : ¬ p true 1 5) (_x20 : p false 4 6) (_x15 : p false 2 6) (_x22 : ¬ p true 0 1) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 2 5 := fun t => c812 h h2 h3 _x17 t _x15 _x20
  have h5 : ¬ p false 0 5 := fun t => c614 h h0 t _x17 h3 h2 _x20
  have h6 : ¬ p false 2 3 := fun t => c846 h h1 h2 _x20 _x15 t _x17
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h10 : ¬ p true 3 6 := fun t => c705 h _x25 _x24 t _x42 h7 _x34
  have h11 : ¬ p true 2 6 := fun t => c717 h h8 _x25 _x37 h9 t _x42
  have h12 : ¬ p true 4 6 := fun t => c673 h h8 _x24 h9 _x34 t _x42
  exact c1396 h _x22 _x29 _x30 _x31 _x27 h11 h10 h12
theorem c14718 (_x35 : p true 2 5) (_x38 : p true 3 5) (_x27 : ¬ p true 0 6) (_x31 : ¬ p true 1 5) (_x20 : p false 4 6) (_x22 : ¬ p true 0 1) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c697 h _x25 _x24 _x38 _x42 t _x34
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p true 3 6 := fun t => c705 h _x25 _x24 t _x42 _x35 _x34
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c1396 h _x22 _x29 _x30 _x31 _x27 h0 h3 t)
  have h6 : ¬ p true 0 2 := fun t => c645 h _x24 t _x34 h5 _x42 _x38
  have h7 : ¬ p true 2 3 := fun t => c677 h _x25 _x24 t _x35 _x42 h5
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  exact c176 h h8 h1 h2 _x20 h4 h9
theorem c14719 (_x20 : p false 4 6) (_x15 : p false 2 6) (_x22 : ¬ p true 0 1) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 1 5 := fun t => c14710 h t _x20 _x42 _x34 _x25 _x24 h1 _x37 h2 _x28
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : ¬ p true 0 6 := fun t => c14716 h t _x20 _x15 _x22 _x42 _x34 _x25 _x24 _x30 _x37 h2 _x28
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : ¬ p false 3 5 := fun t => c14717 h t h5 h3 _x20 _x15 _x22 _x42 _x34 _x25 _x24 _x30 _x37 _x29
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : ¬ p true 2 6 := fun t => c697 h _x25 _x24 h8 _x42 t _x34
  have h10 : ¬ p true 2 5 := fun t => c14718 h t h8 h5 h3 _x20 _x22 _x42 _x34 _x25 _x24 _x30 _x29
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : ¬ p false 0 5 := fun t => c402 h t h0 h1 _x20 _x15 h11
  have h13 : ¬ p false 0 2 := fun t => c450 h h6 t h11 h4 h1 _x20
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h16 : ¬ p true 3 6 := fun t => c637 h h14 h15 _x34 _x37 t _x42
  have h17 : ¬ p true 4 6 := fun t => c645 h _x24 h15 _x34 t _x42 h8
  exact c1396 h _x22 _x29 _x30 h3 h5 h9 h16 h17
theorem c14720 (_x33 : ¬ p true 2 3) (_x17 : p false 3 5) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x35 : ¬ p true 2 5) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : ¬ p false 0 3 := fun t => c300 h t _x1 h1 _x15 h0 _x17
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p false 3 4 := fun t => c838 h h1 h3 t _x17 h0 _x15
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p false 0 6 := fun t => c278 h t _x1 h5 _x17 h0 _x15
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h9 : ¬ p false 4 5 := fun t => c844 h h1 h3 t _x17 h8 _x15
  have h10 : ¬ p false 0 5 := fun t => c298 h t _x1 h1 _x15 h8 _x17
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : ¬ p true 2 6 := fun t => c685 h h11 _x24 _x37 _x34 t _x42
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c1189 h _x29 _x30 _x31 _x32 t _x33 _x35 h12)
  have h14 : ¬ p true 3 6 := fun t => c637 h h11 h13 _x34 _x37 t _x42
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : ¬ p false 0 2 := fun t => c292 h t _x1 h7 _x17 h15 _x15
  have h17 : ¬ p false 2 4 := fun t => c832 h h7 h3 t _x15 h15 _x17
  exact c1012 h h16 h2 h10 h6 h17 h4 h9 _x20
theorem c14721 (_x33 : p true 2 3) (_x32 : ¬ p true 1 6) (_x35 : ¬ p true 2 5) (_x27 : p true 0 6) (_x41 : p true 4 6) (_x22 : ¬ p true 0 1) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 3 5 := fun t => c707 h _x27 _x25 _x34 _x33 t _x42
  have h1 : ¬ p true 4 5 := fun t => c671 h _x27 _x24 _x33 _x34 t _x42
  have h2 : ¬ p true 0 5 := fun t => c673 h t _x24 _x33 _x34 _x41 _x42
  exact c1346 h _x22 _x29 _x30 _x32 h2 _x35 h0 h1
theorem c14722 (_x42 : p true 5 6) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c14708 h t _x24 _x30 _x29 _x7)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 0 1 := fun t => c14713 h t _x42 h0 h1 _x24 h2 _x29 _x7
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c14715 h t _x42 _x24 _x30 _x29 _x7)
  have h8 : ¬ p false 4 6 := fun t => c14719 h t h7 h5 _x42 h0 h1 _x24 _x30 h3 _x29 h4
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c12692 h h8 _x7 _x29 t)
  have h11 : ¬ p true 2 5 := fun t => c683 h h10 _x24 h3 h0 t _x42
  have h12 : ¬ p true 1 6 := fun t => c245 h h10 _x24 h3 h0 h4 t
  have h13 : ¬ p true 1 5 := fun t => c475 h h10 h1 h0 h4 t _x42
  have h14 : ¬ p true 2 3 := fun t => c14721 h t h12 h11 h10 h9 h5 _x42 h0 h1 _x24 _x30 _x29
  have h15 : ¬ p true 3 5 := fun t => c13812 h t h14 _x42 h13 h9 _x24 h5 h1 h0 h12 h10 _x29
  have h16 : ¬ p false 3 5 := fun t => c14720 h h14 t h13 h12 h11 h8 h7 h6 _x42 h0 _x24 _x30 h3 _x29
  exact c17 h h16 h15
theorem c14723 (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x7 : ¬ p false 1 2) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x9 : p false 1 4) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x17 : p false 3 5) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c13967 h _x12 t _x9 _x21 _x17 _x18 _x19 _x20 _x11 _x5 _x15 _x8 _x7)
  exact c13965 h _x12 h0 _x9 _x21 _x17 _x18 _x19 _x20 _x11 _x5 _x15 _x8 _x7
theorem c14724 (_x12 : p false 2 3) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c14723 h t _x12 _x7 _x18 _x19 _x21 _x9 _x20 _x11 _x17 _x15 _x8)
  have h1 : ¬ p false 0 6 := fun t => c614 h t h0 _x17 _x8 _x9 _x20
  have h2 : ¬ p false 0 4 := fun t => c606 h h0 t _x20 _x11 _x8 _x17
  have h3 : ¬ p false 0 3 := fun t => c582 h h0 t _x18 _x20 _x9 _x10
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c14027 h _x12 h3 t _x20 h1 _x19 h2 _x21 _x11 _x15 _x8 _x7)
  exact c510 h h0 h4 _x8 _x18 _x20 _x19
theorem c14725 (_x14 : ¬ p false 2 5) (_x26 : p true 0 5) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c14636 h _x1 t _x12 _x10 _x17 _x19 _x14 _x20 _x21 _x15 _x9 h0 _x7)
  exact c14491 h _x1 _x21 _x15 _x19 _x10 _x26 _x14 _x20 h1 _x24 _x9 _x29 _x7
theorem c14726 (_x5 : ¬ p false 0 5) (_x1 : ¬ p false 0 1) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 2 3 := fun t => c14724 h t _x10 _x19 _x17 _x18 _x20 _x11 _x15 _x21 _x9 h0 _x7
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14725 h t h2 _x1 h1 _x10 _x19 _x17 _x20 _x15 _x21 _x24 _x9 _x29 _x7)
  have h4 : ¬ p false 2 4 := fun t => c824 h _x9 h0 _x18 _x21 h3 t
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c14259 h _x1 _x19 h1 _x20 h4 t _x5 _x10 _x15 h0 _x7)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c13969 h _x1 h4 h1 t _x17 _x19 _x11 _x5 _x15 h0 _x7)
  exact c560 h h5 h6 h0 _x11 _x21 _x19
theorem c14727 (_x1 : ¬ p false 0 1) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 2 3 := fun t => c14724 h t _x10 _x19 _x17 _x18 _x20 _x11 _x15 _x21 _x9 h0 _x7
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c14726 h t _x1 _x10 _x19 _x17 _x18 _x20 _x11 _x15 _x21 _x24 _x9 _x29 _x7)
  have h3 : ¬ p false 0 6 := fun t => c614 h t h2 _x17 h0 _x9 _x20
  have h4 : ¬ p false 0 4 := fun t => c606 h h2 t _x20 _x11 h0 _x17
  have h5 : ¬ p false 0 3 := fun t => c582 h h2 t _x18 _x20 _x9 _x10
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14636 h _x1 h4 h1 _x10 _x17 _x19 t _x20 _x21 _x15 _x9 h0 _x7)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c930 h _x1 h5 h4 h3 _x7 h1 t _x15)
  exact c824 h _x9 h0 _x18 _x21 h6 h7
theorem c14728 (_x35 : p true 2 5) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x15 : ¬ p false 2 6) (_x22 : p true 0 1) (_x21 : p false 5 6) (_x34 : p true 2 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p true 4 6 := fun t => c153 h _x24 _x22 h1 h2 t h0
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p true 1 6 := fun t => c181 h _x24 _x22 t h2 _x34 h0
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p true 4 5 := fun t => c33 h _x24 _x22 h1 _x35 t h0
  have h9 : ¬ p true 1 5 := fun t => c61 h _x24 _x22 t _x35 _x34 h0
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h12 : ¬ p false 2 3 := fun t => c14724 h t h11 h10 _x17 _x18 h4 h6 _x15 _x21 _x9 h7 _x7
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c14727 h t h11 h10 _x17 _x18 h4 h6 _x15 _x21 _x24 _x9 _x29 _x7)
  have h14 : ¬ p false 0 4 := fun t => c508 h t h13 h7 _x17 _x21 h4
  have h15 : ¬ p false 0 3 := fun t => c524 h t h13 _x9 h4 _x21 _x17
  have h16 : ¬ p false 0 5 := fun t => c522 h t h13 _x9 h4 _x18 _x17
  have h17 : ¬ p false 0 6 := fun t => c518 h t h13 _x9 h10 _x17 _x18
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c915 h h15 h14 h16 h17 _x7 h12 t _x15)
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c9134 h _x18 h16 h17 h13 _x17 t _x15 h6 h11 h10 h4)
  exact c810 h h6 h7 _x17 h19 h18 h4
theorem c14729 (_x31 : p true 1 5) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 2 4 := fun t => c824 h _x9 h0 _x18 _x21 _x14 t
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 0 5 := fun t => c125 h t _x24 h3 _x34 h4 _x31
  have h6 : ¬ p true 4 5 := fun t => c483 h _x27 _x25 t _x31 h4 h2
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h9 : ¬ p false 0 6 := fun t => c614 h t h7 _x17 h0 _x9 _x20
  have h10 : ¬ p false 0 4 := fun t => c606 h h7 t _x20 _x11 h0 _x17
  have h11 : ¬ p false 0 1 := fun t => c510 h h7 t h0 _x18 _x20 h8
  exact c14390 h _x9 h10 h1 _x14 h11 h9 _x20 h7 _x21 _x15 h0 _x7
theorem c14730 (_x1 : ¬ p false 0 1) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 2 3 := fun t => c796 h _x9 h0 t _x14 _x21 _x20
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : ¬ p false 2 4 := fun t => c824 h _x9 h0 _x18 _x21 _x14 t
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h6 : ¬ p false 4 5 := fun t => c14727 h _x1 _x10 t _x17 _x18 _x20 _x11 _x15 _x21 _x24 _x9 _x29 _x7
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : ¬ p true 0 5 := fun t => c741 h _x27 t h7 h5 h2 h4
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 0 6 := fun t => c614 h t h9 _x17 h0 _x9 _x20
  have h11 : ¬ p false 0 4 := fun t => c606 h h9 t _x20 _x11 h0 _x17
  exact c14390 h _x9 h11 h3 _x14 _x1 h10 _x20 h9 _x21 _x15 h0 _x7
theorem c14731 (_x17 : p false 3 5) (_x27 : p true 0 6) (_x15 : ¬ p false 2 6) (_x22 : p true 0 1) (_x21 : p false 5 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p true 3 6 := fun t => c151 h _x25 _x22 h1 h2 t h0
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p true 4 6 := fun t => c153 h _x24 _x22 h1 h2 t h0
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p true 1 6 := fun t => c181 h _x24 _x22 t h2 _x34 h0
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : ¬ p true 2 5 := fun t => c14728 h t _x17 h4 _x15 _x22 _x21 _x34 _x24 _x9 _x29 _x7
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : ¬ p false 2 4 := fun t => c824 h _x9 h9 h4 _x21 h11 t
  have h13 : ¬ p false 2 3 := fun t => c796 h _x9 h9 t h11 _x21 h6
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p true 1 5 := fun t => c14729 h t h11 _x17 _x27 h4 h6 h8 _x15 _x21 _x34 _x25 _x24 _x9 _x29 _x7
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c14730 h t h16 h11 _x17 _x27 h4 h6 h8 _x15 _x21 _x24 _x9 _x29 _x7)
  have h18 : ¬ p false 0 4 := fun t => c508 h t h17 h9 _x17 _x21 h6
  have h19 : ¬ p false 0 3 := fun t => c524 h t h17 _x9 h6 _x21 _x17
  have h20 : ¬ p false 0 5 := fun t => c522 h t h17 _x9 h6 h4 _x17
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c5 h h20 t)
  have h22 : p false 0 6 := Classical.byContradiction (fun t => c915 h h19 h18 h20 t _x7 h13 h12 _x15)
  have h23 : ¬ p true 4 5 := fun t => c23 h h21 _x22 h1 h14 h0 t
  have h24 : ¬ p false 4 5 := fun t => c506 h h22 h17 h9 _x17 t h6
  exact c19 h h24 h23
theorem c14732 (_x27 : p true 0 6) (_x15 : ¬ p false 2 6) (_x22 : p true 0 1) (_x21 : p false 5 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p true 3 6 := fun t => c151 h _x25 _x22 h1 h2 t h0
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p true 4 6 := fun t => c153 h _x24 _x22 h1 h2 t h0
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p false 3 5 := fun t => c14731 h t _x27 _x15 _x22 _x21 _x34 _x25 _x24 _x9 _x29 _x7
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : ¬ p true 1 5 := fun t => c127 h _x25 _x24 h9 t h1 _x34
  have h11 : ¬ p true 4 5 := fun t => c695 h _x27 _x24 h9 t _x34 h2
  have h12 : ¬ p true 0 5 := fun t => c737 h _x27 t h9 h0 _x34 h2
  have h13 : ¬ p false 2 4 := fun t => c14655 h _x22 h9 h2 t _x25 _x24 _x9 h0 h7 h1
  have h14 : ¬ p true 2 5 := fun t => c719 h _x27 _x25 h0 h9 t h2
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h19 : ¬ p false 0 4 := fun t => c608 h h17 t h6 h4 h7 h15
  have h20 : ¬ p false 0 6 := fun t => c618 h t h17 h16 _x9 h7 h4
  have h21 : ¬ p false 0 1 := fun t => c510 h h17 t h7 h4 h6 h16
  exact c14390 h _x9 h19 h13 h18 h21 h20 h6 h17 _x21 _x15 h7 _x7
theorem c14733 (_x17 : p false 3 5) (_x27 : ¬ p true 0 6) (_x39 : ¬ p true 3 6) (_x15 : ¬ p false 2 6) (_x22 : p true 0 1) (_x21 : p false 5 6) (_x34 : p true 2 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : ¬ p true 4 6 := fun t => c153 h _x24 _x22 h3 h4 t h2
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p true 1 6 := fun t => c181 h _x24 _x22 t h4 _x34 h2
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : ¬ p true 2 5 := fun t => c14728 h t _x17 h1 _x15 _x22 _x21 _x34 _x24 _x9 _x29 _x7
  have h10 : ¬ p false 0 5 := fun t => c614 h h0 t _x17 h8 _x9 h6
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h13 : ¬ p false 2 3 := fun t => c796 h _x9 h8 t h11 _x21 h6
  have h14 : ¬ p true 1 5 := fun t => c125 h h12 _x24 h2 _x34 h3 t
  have h15 : ¬ p true 3 5 := fun t => c27 h h12 _x22 h3 _x34 h2 t
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c1889 h h14 h9 h15 t _x27 h7 _x39 h5)
  exact c23 h h12 _x22 h3 h16 h2 h17
theorem c14734 (_x15 : ¬ p false 2 6) (_x22 : p true 0 1) (_x21 : p false 5 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p true 1 6 := fun t => c181 h _x24 _x22 t h2 _x34 h0
  have h4 : ¬ p true 4 6 := fun t => c153 h _x24 _x22 h1 h2 t h0
  have h5 : ¬ p true 3 6 := fun t => c151 h _x25 _x22 h1 h2 t h0
  have h6 : ¬ p true 0 6 := fun t => c14732 h t _x15 _x22 _x21 _x34 _x25 _x24 _x9 _x29 _x7
  have h7 : ¬ p false 3 5 := fun t => c14733 h t h6 h5 _x15 _x22 _x21 _x34 _x24 _x9 _x29 _x7
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : ¬ p true 1 5 := fun t => c127 h _x25 _x24 h8 t h1 _x34
  have h10 : ¬ p true 0 5 := fun t => c27 h t _x22 h1 _x34 h0 h8
  have h11 : ¬ p true 4 5 := fun t => c29 h _x24 _x22 h1 _x34 t h8
  have h12 : ¬ p true 2 5 := fun t => c31 h _x25 _x22 h1 t h8 h0
  exact c1904 h h10 h9 h12 h11 h6 h3 h5 h4
theorem c14735 (_x1 : ¬ p false 0 1) (_x5 : ¬ p false 0 5) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 2 3 := fun t => c798 h _x10 h1 t _x15 _x20 _x19
  have h3 : ¬ p false 2 5 := fun t => c812 h _x9 h1 _x17 t _x15 _x20
  have h4 : ¬ p false 2 4 := fun t => c816 h _x9 h1 _x17 _x21 _x15 t
  have h5 : ¬ p false 0 4 := fun t => c14497 h _x1 _x21 _x15 _x19 _x10 h0 h3 _x20 _x27 t _x24 _x9 _x29 _x7
  have h6 : ¬ p false 0 6 := fun t => c12988 h _x17 _x9 h3 _x5 _x11 _x15 _x1 _x19 _x7 h1 t
  exact c921 h _x1 h5 _x5 h6 _x7 h2 h4 h3
theorem c14736 (_x5 : ¬ p false 0 5) (_x27 : p true 0 6) (_x18 : p false 3 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 2 3 := fun t => c798 h _x10 h0 t _x15 _x20 _x19
  have h2 : ¬ p false 2 5 := fun t => c812 h _x9 h0 _x17 t _x15 _x20
  have h3 : ¬ p false 2 4 := fun t => c816 h _x9 h0 _x17 _x21 _x15 t
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c14735 h t _x5 _x27 _x11 _x10 _x19 _x20 _x17 _x15 _x21 _x24 _x9 _x29 _x7)
  have h5 : ¬ p false 0 4 := fun t => c508 h t h4 h0 _x17 _x21 _x20
  have h6 : ¬ p false 0 3 := fun t => c524 h t h4 _x9 _x20 _x21 _x17
  have h7 : ¬ p false 0 6 := fun t => c518 h t h4 _x9 _x19 _x17 _x18
  exact c916 h h6 h5 _x5 h7 _x7 h1 h3 h2
theorem c14737 (_x5 : p false 0 5) (_x18 : p false 3 6) (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) (_x19 : p false 4 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x13 : ¬ p false 2 4) (_x17 : p false 3 5) (_x21 : p false 5 6) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 6 := fun t => c614 h t _x5 _x17 _x8 _x9 _x20
  have h1 : ¬ p false 0 4 := fun t => c606 h _x5 t _x20 _x11 _x8 _x17
  have h2 : ¬ p false 0 1 := fun t => c510 h _x5 t _x8 _x18 _x20 _x19
  have h3 : ¬ p false 0 3 := fun t => c552 h _x5 t _x8 _x9 _x20 _x21
  exact c931 h h2 h3 h1 h0 _x7 _x12 _x13 _x14
theorem c14739 (_x27 : p true 0 6) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x21 : p false 5 6) (_x34 : p true 2 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 2 5 := fun t => c812 h _x9 h1 _x17 t _x15 _x20
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : ¬ p true 1 5 := fun t => c61 h _x24 _x22 t h3 _x34 h0
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 4 5 := fun t => c33 h _x24 _x22 h6 h3 t h0
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p false 2 3 := fun t => c798 h h5 h1 t _x15 _x20 h8
  have h10 : ¬ p false 2 4 := fun t => c816 h _x9 h1 _x17 _x21 _x15 t
  have h11 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 h0 _x34 h6 t
  have h12 : ¬ p true 3 6 := fun t => c147 h _x27 _x22 h6 _x34 h0 t
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h15 : ¬ p false 0 5 := fun t => c14737 h t h14 h13 h9 h8 h2 _x20 h10 _x17 _x21 _x9 h1 _x7
  exact c14736 h h15 _x27 h14 h13 h5 h8 _x20 _x17 _x15 _x21 _x24 _x9 _x29 _x7
theorem c14740 (_x20 : p false 4 6) (_x17 : p false 3 5) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x21 : p false 5 6) (_x34 : p true 2 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 2 4 := fun t => c816 h _x9 h0 _x17 _x21 _x15 t
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 2 5 := fun t => c812 h _x9 h0 _x17 t _x15 _x20
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : ¬ p true 4 5 := fun t => c33 h _x24 _x22 h3 h5 t h2
  have h7 : ¬ p true 1 5 := fun t => c61 h _x24 _x22 t h5 _x34 h2
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h10 : ¬ p false 2 3 := fun t => c798 h h9 h0 t _x15 _x20 h8
  have h11 : ¬ p true 0 6 := fun t => c14739 h t _x20 _x17 _x15 _x22 _x21 _x34 _x24 _x9 _x29 _x7
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h13 : ¬ p false 0 5 := fun t => c614 h h12 t _x17 h0 _x9 _x20
  have h14 : ¬ p false 0 4 := fun t => c586 h h12 t _x9 h0 _x17 _x21
  have h15 : ¬ p false 0 1 := fun t => c506 h h12 t h0 _x17 h8 _x20
  have h16 : ¬ p false 0 3 := fun t => c550 h h12 t h0 _x9 h8 _x21
  exact c936 h h15 h16 h14 h13 _x7 h10 h1 h4
theorem c14741 (_x31 : p true 1 5) (_x40 : p true 4 5) (_x11 : p false 1 6) (_x17 : p false 3 5) (_x15 : p false 2 6) (_x34 : p true 2 4) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c125 h t _x24 _x37 _x34 _x28 _x31
  have h1 : ¬ p true 0 2 := fun t => c81 h _x24 t _x28 _x31 _x40 _x37
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  exact c338 h h2 h3 _x15 _x11 _x8 _x17
theorem c14742 (_x1 : ¬ p false 0 1) (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x31 : ¬ p true 1 5) (_x16 : ¬ p false 3 4) (_x14 : p false 2 5) (_x19 : ¬ p false 4 5) (_x11 : p false 1 6) (_x18 : p false 3 6) (_x36 : ¬ p true 2 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : ¬ p false 0 6 := fun t => c12242 h _x5 _x4 _x17 _x14 _x31 _x36 h0 _x1 _x20 _x28 _x29 t
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c1022 h _x1 t _x5 h1 _x13 _x16 _x19 _x20)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c1017 h _x1 t _x5 h1 _x13 _x16 _x19 _x20)
  exact c332 h h3 h2 _x14 h0 _x11 _x18
theorem c14743 (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x31 : ¬ p true 1 5) (_x16 : ¬ p false 3 4) (_x14 : p false 2 5) (_x19 : ¬ p false 4 5) (_x12 : p false 2 3) (_x11 : p false 1 6) (_x18 : p false 3 6) (_x36 : ¬ p true 2 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x17 : p false 3 5) (_x21 : p false 5 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c14742 h t _x5 _x4 _x31 _x16 _x14 _x19 _x11 _x18 _x36 _x20 _x13 _x17 _x29 _x28)
  have h3 : ¬ p false 0 2 := fun t => c296 h t h2 h0 _x21 _x18 _x12
  have h4 : ¬ p false 0 3 := fun t => c306 h t h2 _x11 _x21 _x14 _x12
  have h5 : ¬ p false 0 6 := fun t => c274 h t h2 h1 _x12 _x14 _x21
  exact c1012 h h3 h4 _x5 h5 _x13 _x16 _x19 _x20
theorem c14744 (_x17 : p false 3 5) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x21 : p false 5 6) (_x34 : p true 2 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 2 4 := fun t => c816 h _x9 h1 _x17 _x21 _x15 t
  have h4 : ¬ p false 4 6 := fun t => c14740 h t _x17 _x15 _x22 _x21 _x34 _x24 _x9 _x29 _x7
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c12692 h h4 _x7 _x29 t)
  have h7 : ¬ p true 2 6 := fun t => c153 h _x24 _x22 h2 t h5 h0
  have h8 : ¬ p true 3 6 := fun t => c149 h _x24 _x22 h2 _x34 h5 t
  have h9 : ¬ p true 1 6 := fun t => c245 h h6 _x24 h0 _x34 h2 t
  have h10 : ¬ p true 2 3 := fun t => c143 h h6 _x22 h2 t h0 h5
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h14 : ¬ p false 4 5 := fun t => c844 h h12 _x9 t _x17 h13 _x15
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h16 : ¬ p true 2 5 := fun t => c33 h _x24 _x22 h2 t h15 h0
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h18 : ¬ p false 3 4 := fun t => c838 h h12 _x9 t _x17 h17 _x15
  have h19 : ¬ p true 1 5 := fun t => c14741 h t h15 h12 _x17 _x15 _x34 _x24 h0 h1 h2
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h21 : ¬ p false 0 4 := fun t => c14567 h _x22 h20 _x34 _x15 _x21 h17 h4 h6 t _x24 _x9 h0 h1 h2
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c14743 h t h21 h19 h18 h17 h14 h13 h12 h11 h7 h4 h3 _x17 _x21 _x29 h2)
  have h23 : ¬ p false 0 1 := fun t => c298 h h22 t h12 _x15 h13 _x17
  have h24 : ¬ p false 0 2 := fun t => c338 h h22 t _x15 h12 h1 _x17
  have h25 : ¬ p false 0 3 := fun t => c352 h h22 t h1 h12 _x15 h17
  have h26 : ¬ p false 0 6 := fun t => c376 h t h22 h17 h13 h1 h12
  exact c1027 h h23 h24 h25 h26 h3 h18 h14 h4
theorem c14745 (_x22 : p true 0 1) (_x21 : p false 5 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c14734 h t _x22 _x21 _x34 _x25 _x24 _x9 _x29 _x7)
  have h4 : ¬ p false 3 5 := fun t => c14744 h t h3 _x22 _x21 _x34 _x24 _x9 _x29 _x7
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p true 0 5 := fun t => c27 h t _x22 h2 _x34 h0 h5
  have h7 : ¬ p true 4 5 := fun t => c29 h _x24 _x22 h2 _x34 t h5
  have h8 : ¬ p true 2 5 := fun t => c31 h _x25 _x22 h2 t h5 h0
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h11 : ¬ p false 2 3 := fun t => c800 h _x9 h1 t h3 _x21 h9
  have h12 : ¬ p false 3 6 := fun t => c820 h _x9 h1 t h3 h10 h9
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h15 : ¬ p true 2 6 := fun t => c151 h _x25 _x22 h2 t h14 h0
  have h16 : ¬ p true 1 6 := fun t => c247 h _x25 _x24 h14 t h2 _x34
  have h17 : ¬ p true 0 6 := fun t => c147 h t _x22 h2 _x34 h0 h14
  exact c7587 h h13 h15 h17 h8 h6 _x25 _x22 h16 h14 _x34 h2 h5
theorem c14746 (_x35 : p true 2 5) (_x27 : p true 0 6) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x15 : ¬ p false 2 6) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c14708 h t _x24 _x30 _x29 _x7)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 h1 h0 h2 t
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h7 : ¬ p true 5 6 := fun t => c14722 h t _x24 _x30 _x29 _x7
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p true 0 1 := fun t => c14745 h t h8 h0 h6 _x24 h5 _x29 _x7
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : ¬ p false 0 4 := fun t => c508 h t h10 h11 _x17 h8 _x20
  have h13 : ¬ p false 0 3 := fun t => c524 h t h10 h5 _x20 h8 _x17
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h15 : ¬ p true 4 5 := fun t => c687 h _x27 _x24 h1 t _x35 h14
  have h16 : ¬ p true 3 5 := fun t => c719 h _x27 h6 h1 t _x35 h14
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c1343 h h9 _x29 _x30 h3 t h16 h15 h7)
  have h19 : ¬ p false 0 6 := fun t => c506 h t h10 h11 _x17 h17 _x20
  have h20 : ¬ p true 1 5 := fun t => c125 h h18 _x24 h1 h0 h2 t
  have h21 : ¬ p true 3 6 := fun t => c733 h _x27 h18 _x35 h0 h1 t
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h20)
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h21)
  have h24 : ¬ p false 2 3 := fun t => c14724 h t h22 h17 _x17 h23 _x20 h4 _x15 h8 h5 h11 _x7
  have h25 : ¬ p false 0 5 := fun t => c510 h t h10 h11 h23 _x20 h17
  have h26 : p false 2 4 := Classical.byContradiction (fun t => c915 h h13 h12 h25 h19 _x7 h24 t _x15)
  have h27 : p false 2 5 := Classical.byContradiction (fun t => c9134 h h23 h25 h19 h10 _x17 t _x15 h4 h22 h17 _x20)
  exact c810 h h4 h11 _x17 h27 h26 _x20
theorem c14747 (_x31 : p true 1 5) (_x35 : ¬ p true 2 5) (_x27 : p true 0 6) (_x36 : p true 2 6) (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 _x37 _x34 _x28 t
  have h1 : ¬ p true 0 5 := fun t => c125 h t _x24 _x37 _x34 _x28 _x31
  have h2 : ¬ p true 4 5 := fun t => c483 h _x27 _x25 t _x31 _x28 _x36
  exact c1344 h _x22 _x29 _x30 h0 h1 _x35 h2 _x42
theorem c14748 (_x40 : p true 4 5) (_x33 : p true 2 3) (_x35 : ¬ p true 2 5) (_x32 : ¬ p true 1 6) (_x27 : p true 0 6) (_x36 : p true 2 6) (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c741 h _x27 t _x40 _x37 _x33 _x36
  have h1 : ¬ p true 3 5 := fun t => c695 h _x27 _x24 t _x40 _x34 _x36
  exact c1345 h _x22 _x29 _x30 _x32 h0 _x35 h1 _x42
theorem c14749 (_x33 : p true 2 3) (_x35 : ¬ p true 2 5) (_x29 : ¬ p true 1 3) (_x32 : ¬ p true 1 6) (_x27 : p true 0 6) (_x36 : p true 2 6) (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 4 5 := fun t => c14748 h t _x33 _x35 _x32 _x27 _x36 _x22 _x42 _x34 _x24 _x30 _x37 _x29
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c1342 h _x22 _x29 _x30 _x32 _x35 t h0 _x42)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c1344 h _x22 _x29 _x30 _x32 t _x35 h0 _x42)
  exact c737 h _x27 h2 h1 _x37 _x34 _x36
theorem c14750 (_x27 : p true 0 6) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x15 : ¬ p false 2 6) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c14708 h t _x24 _x30 _x29 _x7)
  have h4 : ¬ p true 5 6 := fun t => c14722 h t _x24 _x30 _x29 _x7
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p true 0 1 := fun t => c14745 h t h5 h3 h2 _x24 h1 _x29 _x7
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 h7 h3 h9 t
  have h11 : ¬ p true 2 5 := fun t => c14746 h t _x27 _x20 _x17 _x15 _x24 _x30 _x29 _x7
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h13 : ¬ p false 2 3 := fun t => c796 h h1 h8 t h12 h5 _x20
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  exact c14749 h h14 h11 _x29 h10 _x27 h0 h6 h4 h3 _x24 _x30 h7
theorem c14751 (_x20 : p false 4 6) (_x17 : p false 3 5) (_x15 : ¬ p false 2 6) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c14708 h t _x24 _x30 _x29 _x7)
  have h4 : ¬ p true 5 6 := fun t => c14722 h t _x24 _x30 _x29 _x7
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p true 0 1 := fun t => c14745 h t h5 h3 h2 _x24 h1 _x29 _x7
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p true 0 6 := fun t => c14750 h t _x20 _x17 _x15 _x24 _x30 _x29 _x7
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h13 : ¬ p false 0 5 := fun t => c614 h h12 t _x17 h9 h1 _x20
  have h14 : ¬ p false 4 5 := fun t => c506 h h12 h7 h9 _x17 t _x20
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h17 : ¬ p true 1 5 := fun t => c125 h h15 _x24 h8 h3 h10 t
  have h18 : ¬ p true 3 6 := fun t => c699 h h15 _x24 t h0 h3 h16
  have h19 : ¬ p true 2 5 := fun t => c14593 h h16 t _x29 h6 h17 h3 h4 h15 h11 _x24 _x30 h8
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c1393 h h6 _x29 _x30 h17 h11 h18 t h4)
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h22 : ¬ p true 2 3 := fun t => c679 h h15 _x24 t h0 h20 h16
  have h23 : ¬ p false 2 3 := fun t => c796 h h1 h9 t h21 h5 _x20
  exact c12 h h23 h22
theorem c14752 (_x35 : p true 2 5) (_x27 : p true 0 6) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x42 : ¬ p true 5 6) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c689 h t _x24 _x37 _x41 _x36 _x35
  exact c14552 h _x36 _x42 h0 _x35 _x41 _x27 _x24 _x30 _x37 _x29 _x28
theorem c14753 (_x18 : p false 3 6) (_x16 : ¬ p false 3 4) (_x2 : ¬ p false 0 2) (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x13 : ¬ p false 2 4) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x1 : p false 0 1) (_x9 : p false 1 4) : False := by
  have h0 : ¬ p false 4 5 := fun t => c842 h _x11 _x9 t _x14 _x12 _x18
  have h1 : ¬ p false 0 5 := fun t => c302 h t _x1 _x11 _x18 _x12 _x14
  exact c1012 h _x2 _x3 h1 _x6 _x13 _x16 h0 _x20
theorem c14754 (_x40 : p true 4 5) (_x39 : p true 3 6) (_x35 : ¬ p true 2 5) (_x32 : ¬ p true 1 6) (_x27 : p true 0 6) (_x36 : p true 2 6) (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 3 5 := fun t => c695 h _x27 _x24 t _x40 _x34 _x36
  have h1 : ¬ p true 0 5 := fun t => c699 h t _x24 _x39 _x36 _x34 _x40
  exact c1345 h _x22 _x29 _x30 _x32 h1 _x35 h0 _x42
theorem c14755 (_x17 : p false 3 5) (_x15 : ¬ p false 2 6) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c14708 h t _x24 _x30 _x29 _x7)
  have h4 : ¬ p true 5 6 := fun t => c14722 h t _x24 _x30 _x29 _x7
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p true 0 1 := fun t => c14745 h t h5 h3 h2 _x24 h1 _x29 _x7
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 4 6 := fun t => c14751 h t _x17 _x15 _x24 _x30 _x29 _x7
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c12692 h h11 _x7 _x29 t)
  have h14 : ¬ p true 1 6 := fun t => c245 h h13 _x24 h8 h3 h10 t
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : ¬ p true 2 5 := fun t => c14752 h t h13 h12 h0 h4 _x24 _x30 h8 _x29 h10
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h18 : ¬ p true 2 3 := fun t => c14749 h t h16 _x29 h14 h13 h0 h6 h4 h3 _x24 _x30 h8
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h20 : ¬ p false 2 4 := fun t => c826 h h15 h1 t h19 _x17 h5
  have h21 : ¬ p false 0 3 := fun t => c306 h t h7 h15 h5 h17 h19
  have h22 : ¬ p false 0 6 := fun t => c274 h t h7 h9 h19 h17 h5
  have h23 : ¬ p false 0 2 := fun t => c308 h t h7 h15 h5 _x17 h19
  have h24 : ¬ p false 3 4 := fun t => c834 h h15 h1 t h19 h17 h5
  have h25 : ¬ p false 3 6 := fun t => c14753 h t h24 h23 h22 h21 h20 h19 h17 h15 h11 h7 h1
  have h26 : p true 3 6 := Classical.byContradiction (fun t => c18 h h25 t)
  have h27 : ¬ p true 4 5 := fun t => c14754 h t h26 h16 h14 h13 h0 h6 h4 h3 _x24 _x30 _x29
  have h28 : p true 3 5 := Classical.byContradiction (fun t => c1342 h h6 _x29 _x30 h14 h16 t h27 h4)
  have h29 : p true 0 5 := Classical.byContradiction (fun t => c1344 h h6 _x29 _x30 h14 t h16 h27 h4)
  exact c737 h h13 h29 h28 h8 h3 h0
theorem c14756 (_x27 : p true 0 6) (_x38 : p true 3 5) (_x36 : p true 2 6) (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 _x37 _x34 _x28 t
  have h1 : ¬ p true 4 5 := fun t => c695 h _x27 _x24 _x38 t _x34 _x36
  have h2 : ¬ p true 0 5 := fun t => c737 h _x27 t _x38 _x37 _x34 _x36
  have h3 : ¬ p true 2 5 := fun t => c719 h _x27 _x25 _x37 _x38 t _x36
  exact c1344 h _x22 _x29 _x30 h0 h2 h3 h1 _x42
theorem c14758 (_x14 : ¬ p false 2 5) (_x3 : ¬ p false 0 3) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x39 : p true 3 6) (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) (_x15 : ¬ p false 2 6) (_x1 : p false 0 1) (_x21 : p false 5 6) (_x34 : p true 2 4) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c10409 h t _x17 _x15 _x21 _x1 _x16 _x19 _x9 _x7 _x14 _x6 _x5)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c2661 h _x15 _x9 _x21 _x16 _x14 _x18 _x17 _x6 _x19 t _x3)
  exact c11047 h _x21 _x39 h0 _x37 _x9 _x1 h1 _x34 _x6 _x5
theorem c14759 (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c14708 h t _x24 _x30 _x29 _x7)
  have h4 : ¬ p true 5 6 := fun t => c14722 h t _x24 _x30 _x29 _x7
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h7 : ¬ p true 0 1 := fun t => c14745 h t h6 h3 h2 _x24 h5 _x29 _x7
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : ¬ p false 3 5 := fun t => c14755 h t _x15 _x24 _x30 _x29 _x7
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p true 0 6 := fun t => c14756 h t h10 h8 h7 h4 h3 h2 _x24 _x30 h1 _x29 h0
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h11)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h14 : ¬ p true 1 5 := fun t => c127 h h2 _x24 h10 t h0 h3
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h17 : ¬ p true 4 6 := fun t => c693 h h2 _x24 h10 _x35 h8 t
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c1393 h h7 _x29 _x30 h14 h11 t h17 h4)
  have h19 : ¬ p true 1 6 := fun t => c247 h h2 _x24 h18 t h0 h3
  have h20 : ¬ p true 0 5 := fun t => c721 h t h2 h1 h18 h8 _x35
  have h21 : ¬ p true 4 5 := fun t => c701 h h2 _x24 h18 h8 _x35 t
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  have h24 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h21)
  have h25 : ¬ p false 3 6 := fun t => c510 h h23 h15 h16 t h12 h24
  have h26 : ¬ p false 3 4 := fun t => c504 h h23 h15 h16 t h12 h6
  have h27 : ¬ p false 0 3 := fun t => c552 h h23 t h16 h5 h12 h6
  have h28 : p false 2 5 := Classical.byContradiction (fun t => c14758 h t h27 h26 h25 h24 h23 h18 h13 h9 _x15 h15 h6 h3 h5 h1 _x7)
  have h29 : ¬ p false 0 2 := fun t => c404 h t h15 h5 h12 h6 h28
  have h30 : ¬ p false 2 4 := fun t => c422 h h23 h15 h22 h12 t h28
  exact c1428 h h29 _x7 h30 _x15 h27 h26 h9 h25
theorem c14760 (_x40 : p true 4 5) (_x23 : p true 0 2) (_x27 : ¬ p true 0 6) (_x31 : ¬ p true 1 5) (_x38 : p true 3 5) (_x36 : p true 2 6) (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c661 h _x25 _x23 _x36 t _x38 _x40
  have h1 : ¬ p true 4 6 := fun t => c665 h _x24 _x23 _x36 t _x40 _x38
  exact c1393 h _x22 _x29 _x30 _x31 _x27 h0 h1 _x42
theorem c14761 (_x15 : ¬ p false 2 6) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c14708 h t _x24 _x30 _x29 _x7)
  have h3 : ¬ p true 5 6 := fun t => c14722 h t _x24 _x30 _x29 _x7
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : ¬ p true 0 1 := fun t => c14745 h t h4 h2 h1 _x24 h0 _x29 _x7
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h11 : ¬ p false 3 5 := fun t => c14755 h t _x15 _x24 _x30 _x29 _x7
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : ¬ p true 1 5 := fun t => c127 h h1 _x24 h12 t h9 h2
  have h14 : ¬ p true 0 6 := fun t => c14756 h t h12 h10 h5 h3 h2 h1 _x24 _x30 h7 _x29 h9
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h14)
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h14)
  have h17 : ¬ p true 2 5 := fun t => c14759 h t _x15 _x24 _x30 _x29 _x7
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h19 : ¬ p false 0 2 := fun t => c404 h t h6 h0 h16 h4 h18
  have h20 : ¬ p false 2 4 := fun t => c394 h h15 h6 h0 t h18 h4
  have h21 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h22 : ¬ p true 4 5 := fun t => c14760 h t h21 h14 h13 h12 h10 h5 h3 h1 _x24 _x30 _x29
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h22)
  have h24 : ¬ p false 3 4 := fun t => c502 h h15 h6 h8 t h23 h4
  have h25 : p false 3 6 := Classical.byContradiction (fun t => c11333 h h24 h23 h4 t _x7 h19 _x15 h0 h11 h20 h15)
  have h26 : ¬ p false 0 5 := fun t => c618 h h15 t h23 h0 h8 h25
  have h27 : ¬ p true 4 6 := fun t => c12642 h h25 h23 h10 h7 h0 h21 h6 t h8 h15
  have h28 : p true 0 5 := Classical.byContradiction (fun t => c5 h h26 t)
  have h29 : p true 3 6 := Classical.byContradiction (fun t => c1393 h h5 _x29 _x30 h13 h14 t h27 h3)
  exact c713 h h28 h1 h2 h10 h29 h12
theorem c14762 (_x35 : p true 2 5) (_x36 : p true 2 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c14708 h t _x24 _x30 _x29 _x7)
  have h4 : ¬ p true 5 6 := fun t => c14722 h t _x24 _x30 _x29 _x7
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h7 : ¬ p true 0 1 := fun t => c14745 h t h6 h3 h2 _x24 h5 _x29 _x7
  have h8 : ¬ p true 3 5 := fun t => c14756 h _x27 t _x36 h7 h4 h3 h2 _x24 _x30 h1 _x29 h0
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c14761 h t _x24 _x30 _x29 _x7)
  have h11 : ¬ p false 2 4 := fun t => c816 h h5 h9 _x17 h6 h10 t
  have h12 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 h1 h3 h0 t
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h15 : ¬ p true 4 5 := fun t => c687 h _x27 _x24 h1 t _x35 _x36
  have h16 : ¬ p true 4 6 := fun t => c14752 h _x35 _x27 t _x36 h4 _x24 _x30 h1 _x29 h0
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c1343 h h7 _x29 _x30 h12 t h8 h15 h4)
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h20 : ¬ p false 2 3 := fun t => c844 h h13 h5 h17 _x17 t h10
  have h21 : ¬ p false 0 3 := fun t => c544 h t h14 h13 h19 h17 _x17
  have h22 : ¬ p false 0 6 := fun t => c506 h t h14 h9 _x17 h17 h19
  have h23 : ¬ p true 3 6 := fun t => c733 h _x27 h18 _x35 h3 h1 t
  have h24 : ¬ p false 2 5 := fun t => c812 h h5 h9 _x17 t h10 h19
  have h25 : ¬ p false 0 4 := fun t => c508 h t h14 h9 _x17 h6 h19
  have h26 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h23)
  have h27 : p false 0 5 := Classical.byContradiction (fun t => c916 h h21 h25 t h22 _x7 h20 h11 h24)
  exact c510 h h27 h14 h9 h26 h19 h17
theorem c14763 (_x36 : p true 2 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c14761 h t _x24 _x30 _x29 _x7)
  have h1 : ¬ p true 5 6 := fun t => c14722 h t _x24 _x30 _x29 _x7
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c14708 h t _x24 _x30 _x29 _x7)
  have h6 : ¬ p true 0 1 := fun t => c14745 h t h2 h5 h4 _x24 h3 _x29 _x7
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : ¬ p false 0 2 := fun t => c280 h t h7 h8 _x17 h2 h0
  have h10 : ¬ p false 2 4 := fun t => c816 h h3 h8 _x17 h2 h0 t
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 h11 h5 h12 t
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p true 3 5 := fun t => c14756 h _x27 t _x36 h6 h1 h5 h4 _x24 _x30 h11 _x29 h12
  have h16 : ¬ p true 2 5 := fun t => c14762 h t _x36 _x17 _x27 _x24 _x30 _x29 _x7
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h18 : ¬ p true 2 3 := fun t => c14749 h t h16 _x29 h13 _x27 _x36 h6 h1 h5 _x24 _x30 h11
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c1342 h h6 _x29 _x30 h13 h16 h15 t h1)
  have h20 : ¬ p false 4 6 := fun t => c812 h h3 h8 _x17 h17 h0 t
  have h21 : ¬ p false 3 4 := fun t => c838 h h14 h3 t _x17 h17 h0
  have h22 : ¬ p false 0 6 := fun t => c278 h t h7 h8 _x17 h17 h0
  have h23 : ¬ p false 0 3 := fun t => c300 h t h7 h14 h0 h17 _x17
  have h24 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h25 : ¬ p true 3 6 := fun t => c14754 h h19 t h16 h13 _x27 _x36 h6 h1 h5 _x24 _x30 _x29
  have h26 : ¬ p false 3 6 := fun t => c14753 h t h21 h9 h22 h23 h10 h24 h17 h14 h20 h7 h3
  exact c18 h h26 h25
theorem c14764 (_x40 : p true 4 5) (_x20 : p false 4 6) (_x35 : p true 2 5) (_x36 : ¬ p true 2 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x15 : p false 2 6) (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 0 2 := fun t => c280 h t h1 h2 _x17 h0 _x15
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 _x37 _x34 _x28 t
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : ¬ p true 1 5 := fun t => c14741 h t _x40 h6 _x17 _x15 _x34 _x24 _x37 h2 _x28
  have h9 : ¬ p true 3 6 := fun t => c651 h _x27 h4 _x35 _x40 _x37 t
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c1392 h _x22 _x29 _x30 h8 _x36 h9 t _x42)
  have h12 : ¬ p false 2 3 := fun t => c846 h h10 h7 _x20 _x15 t _x17
  have h13 : ¬ p true 2 3 := fun t => c675 h _x27 _x24 t _x35 _x40 h11
  exact c12 h h12 h13
theorem c14765 (_x20 : p false 4 6) (_x35 : p true 2 5) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 2 6 := fun t => c14763 h t _x17 _x27 _x24 _x30 _x29 _x7
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c14761 h t _x24 _x30 _x29 _x7)
  have h3 : ¬ p true 5 6 := fun t => c14722 h t _x24 _x30 _x29 _x7
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p false 2 4 := fun t => c816 h h5 h1 _x17 h4 h2 t
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c14708 h t _x24 _x30 _x29 _x7)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 h8 h7 h9 t
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h13 : ¬ p true 0 1 := fun t => c14745 h t h4 h7 h12 _x24 h5 _x29 _x7
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h15 : ¬ p false 2 5 := fun t => c812 h h5 h1 _x17 t h2 _x20
  have h16 : ¬ p false 0 3 := fun t => c524 h t h14 h5 _x20 h4 _x17
  have h17 : ¬ p false 0 4 := fun t => c508 h t h14 h1 _x17 h4 _x20
  have h18 : ¬ p true 4 5 := fun t => c14764 h t _x20 _x35 h0 _x17 _x27 h2 h13 h3 h7 _x24 _x30 h8 _x29 h9
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h20 : ¬ p false 2 3 := fun t => c844 h h11 h5 h19 _x17 t h2
  have h21 : ¬ p false 0 6 := fun t => c506 h t h14 h1 _x17 h19 _x20
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c916 h h16 h17 t h21 _x7 h20 h6 h15)
  have h23 : ¬ p false 3 6 := fun t => c522 h h22 h14 h5 _x20 t _x17
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h23 t)
  have h25 : ¬ p true 3 5 := fun t => c711 h _x27 h12 h7 _x35 t h24
  have h26 : ¬ p true 0 5 := fun t => c733 h _x27 t _x35 h7 h8 h24
  exact c1343 h h13 _x29 _x30 h10 h26 h25 h18 h3
theorem c14766 (_x40 : p true 4 5) (_x20 : ¬ p false 4 6) (_x35 : p true 2 5) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x21 : p false 5 6) (_x34 : p true 2 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : ¬ p false 0 2 := fun t => c280 h t _x1 _x8 _x17 _x21 _x15
  have h2 : ¬ p false 2 4 := fun t => c816 h _x9 _x8 _x17 _x21 _x15 t
  have h3 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 _x37 _x34 _x28 t
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : ¬ p true 1 5 := fun t => c14741 h t _x40 h4 _x17 _x15 _x34 _x24 _x37 _x8 _x28
  have h6 : ¬ p true 2 3 := fun t => c675 h _x27 _x24 t _x35 _x40 h0
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h9 : ¬ p false 0 3 := fun t => c294 h t _x1 h7 _x21 _x15 h8
  have h10 : ¬ p false 4 5 := fun t => c844 h h4 _x9 t _x17 h8 _x15
  have h11 : ¬ p false 3 4 := fun t => c836 h h7 _x9 t h8 _x15 _x21
  have h12 : ¬ p false 0 5 := fun t => c298 h t _x1 h4 _x15 h8 _x17
  have h13 : ¬ p false 0 6 := fun t => c290 h t _x1 h7 _x17 h8 _x15
  exact c1012 h h1 h9 h12 h13 h2 h11 h10 _x20
theorem c14767 (_x35 : p true 2 5) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c14708 h t _x24 _x30 _x29 _x7)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 h1 h0 h2 t
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c14761 h t _x24 _x30 _x29 _x7)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h8 : ¬ p true 5 6 := fun t => c14722 h t _x24 _x30 _x29 _x7
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p true 0 1 := fun t => c14745 h t h9 h0 h7 _x24 h6 _x29 _x7
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : ¬ p false 4 6 := fun t => c14765 h t _x35 _x17 _x27 _x24 _x30 _x29 _x7
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : ¬ p true 3 5 := fun t => c691 h _x27 _x24 t _x35 h0 h14
  have h16 : ¬ p true 4 5 := fun t => c14766 h t h13 _x35 _x17 _x27 h5 h11 h9 h0 _x24 h6 h1 h12 h2
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c1343 h h10 _x29 _x30 h3 t h15 h16 h8)
  have h19 : ¬ p false 2 3 := fun t => c844 h h4 h6 h17 _x17 t h5
  have h20 : ¬ p true 2 3 := fun t => c731 h _x27 h18 _x35 t h1 h14
  exact c12 h h19 h20
theorem c14768 (_x12 : p false 2 3) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x2 : ¬ p false 0 2) (_x13 : ¬ p false 2 4) (_x17 : p false 3 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x9 : p false 1 4) : False := by
  have h0 : ¬ p false 4 5 := fun t => c844 h _x11 _x9 t _x17 _x12 _x15
  have h1 : ¬ p false 0 5 := fun t => c298 h t _x1 _x11 _x15 _x12 _x17
  exact c1012 h _x2 _x3 h1 _x6 _x13 _x16 h0 _x20
theorem c14769 (_x18 : p false 3 6) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) (_x2 : ¬ p false 0 2) (_x13 : ¬ p false 2 4) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 4 5 := fun t => c820 h _x9 _x8 _x18 _x15 _x14 t
  have h1 : ¬ p false 0 5 := fun t => c282 h t _x1 _x8 _x18 _x15 _x14
  exact c1012 h _x2 _x3 h1 _x6 _x13 _x16 h0 _x20
theorem c14770 (_x17 : p false 3 5) (_x27 : p true 0 6) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c14708 h t _x24 _x30 _x29 _x7)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 h1 h0 h2 t
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c14761 h t _x24 _x30 _x29 _x7)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h8 : ¬ p true 5 6 := fun t => c14722 h t _x24 _x30 _x29 _x7
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p true 0 1 := fun t => c14745 h t h9 h0 h7 _x24 h6 _x29 _x7
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : ¬ p false 2 4 := fun t => c816 h h6 h12 _x17 h9 h5 t
  have h14 : ¬ p false 0 2 := fun t => c280 h t h11 h12 _x17 h9 h5
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : ¬ p true 2 5 := fun t => c14767 h t _x17 _x27 _x24 _x30 _x29 _x7
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h18 : ¬ p false 4 6 := fun t => c812 h h6 h12 _x17 h17 h5 t
  have h19 : ¬ p false 3 4 := fun t => c838 h h4 h6 t _x17 h17 h5
  have h20 : ¬ p false 0 6 := fun t => c278 h t h11 h12 _x17 h17 h5
  have h21 : ¬ p false 0 3 := fun t => c300 h t h11 h4 h5 h17 _x17
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h23 : ¬ p false 2 3 := fun t => c14768 h t h21 h20 h19 h18 h14 h13 _x17 h4 h5 h11 h6
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h23 t)
  have h25 : ¬ p false 3 6 := fun t => c14769 h t h21 h20 h19 h18 h17 h14 h13 h5 h11 h6 h12
  have h26 : p true 3 6 := Classical.byContradiction (fun t => c18 h h25 t)
  have h27 : p true 3 5 := Classical.byContradiction (fun t => c12646 h h0 h8 _x29 _x30 _x24 t h10 h3 h26 h24 h15 h22)
  have h28 : ¬ p true 4 5 := fun t => c639 h _x27 h15 h0 t h27 h26
  have h29 : ¬ p true 0 5 := fun t => c735 h _x27 t h27 h24 h0 h22
  exact c1344 h h10 _x29 _x30 h3 h29 h16 h28 h8
theorem c14771 (_x35 : p true 2 5) (_x36 : ¬ p true 2 6) (_x31 : ¬ p true 1 5) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c691 h _x27 _x24 _x38 _x35 _x34 t
  have h1 : ¬ p true 3 6 := fun t => c711 h _x27 _x25 _x34 _x35 _x38 t
  exact c1392 h _x22 _x29 _x30 _x31 _x36 h1 h0 _x42
theorem c14772 (_x20 : p false 4 6) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x31 : ¬ p true 1 5) (_x17 : ¬ p false 3 5) (_x11 : p false 1 6) (_x27 : p true 0 6) (_x15 : p false 2 6) (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p false 0 4 := fun t => c408 h t h2 h0 _x14 _x15 _x20
  have h7 : ¬ p false 2 3 := fun t => c796 h h4 h5 t _x14 h3 _x20
  have h8 : ¬ p false 0 2 := fun t => c404 h t h2 h4 _x20 h3 _x14
  have h9 : ¬ p false 0 5 := fun t => c402 h t h2 h4 _x20 _x15 _x14
  have h10 : ¬ p false 3 4 := fun t => c808 h h0 h5 t _x20 _x15 _x14
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h14 : ¬ p true 4 6 := fun t => c735 h _x27 h13 h1 h11 _x34 t
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c1392 h _x22 _x29 _x30 _x31 _x36 t h14 _x42)
  have h16 : ¬ p true 4 5 := fun t => c639 h _x27 h12 _x34 t h1 h15
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h18 : ¬ p false 3 6 := fun t => c820 h h4 h5 t _x15 _x14 h17
  have h19 : ¬ p false 0 6 := fun t => c398 h t h2 h4 h17 _x14 _x15
  exact c13305 h h9 h6 h18 h10 _x11 h17 _x14 _x20 h19 _x17
theorem c14773 (_x23 : ¬ p true 0 2) (_x20 : ¬ p false 4 6) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x31 : ¬ p true 1 5) (_x17 : ¬ p false 3 5) (_x32 : ¬ p true 1 6) (_x27 : p true 0 6) (_x15 : p false 2 6) (_x22 : ¬ p true 0 1) (_x21 : p false 5 6) (_x30 : ¬ p true 1 4) (_x8 : p false 1 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h7 : ¬ p true 0 5 := fun t => c6694 h _x35 _x36 _x32 _x31 h0 _x30 t _x22 _x23 h2 _x27
  have h8 : ¬ p false 0 4 := fun t => c456 h t h6 h1 _x21 h3 h5
  have h9 : ¬ p false 0 3 := fun t => c336 h t h6 h1 _x21 h3 _x8
  have h10 : ¬ p false 3 6 := fun t => c284 h h6 h4 _x8 t _x21 h1
  have h11 : ¬ p false 4 5 := fun t => c400 h h6 h4 h5 t _x21 _x15
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h13 : ¬ p false 2 3 := fun t => c276 h h12 h4 _x8 t _x15 _x21
  have h14 : ¬ p false 2 4 := fun t => c396 h h12 h4 h5 t _x15 _x21
  exact c1618 h h9 h13 _x17 h10 h8 h14 h11 _x20
theorem c14774 (_x40 : p true 4 5) (_x23 : p true 0 2) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) (_x10 : p false 1 5) (_x38 : p true 3 5) (_x11 : p false 1 6) (_x27 : p true 0 6) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x21 : p false 5 6) (_x34 : p true 2 4) (_x9 : p false 1 4) (_x8 : p false 1 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : ¬ p true 2 3 := fun t => c627 h _x27 _x23 t _x38 _x40 h0
  have h2 : ¬ p true 3 6 := fun t => c639 h _x27 _x23 _x34 _x40 _x38 t
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h5 : ¬ p false 2 4 := fun t => c828 h _x10 _x9 t h3 h4 _x21
  have h6 : ¬ p false 3 4 := fun t => c836 h _x10 _x9 t h3 _x15 _x21
  have h7 : ¬ p false 0 3 := fun t => c306 h t _x1 _x11 _x21 _x14 h3
  have h8 : ¬ p false 0 6 := fun t => c286 h t _x1 _x10 _x14 h3 h4
  have h9 : ¬ p false 0 2 := fun t => c284 h t _x1 _x8 h4 _x21 _x14
  exact c14753 h h4 h6 h9 h8 h7 h5 h3 _x14 _x11 _x20 _x1 _x9
theorem c14775 (_x27 : p true 0 6) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c14761 h t _x24 _x30 _x29 _x7)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c14708 h t _x24 _x30 _x29 _x7)
  have h4 : ¬ p true 5 6 := fun t => c14722 h t _x24 _x30 _x29 _x7
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p true 0 1 := fun t => c14745 h t h5 h3 h2 _x24 h1 _x29 _x7
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 h8 h3 h10 t
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p false 3 5 := fun t => c14770 h t _x27 _x24 _x30 _x29 _x7
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : ¬ p true 1 5 := fun t => c127 h h2 _x24 h14 t h10 h3
  have h16 : ¬ p true 2 6 := fun t => c14756 h _x27 h14 t h6 h4 h3 h2 _x24 _x30 h8 _x29 h10
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h18 : ¬ p true 2 5 := fun t => c14771 h t h16 h15 h14 _x27 h6 h4 h3 h2 _x24 _x30 _x29
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h20 : ¬ p false 4 6 := fun t => c14772 h t h19 h16 h15 h13 h12 _x27 h0 h6 h4 h3 _x30 _x29
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h20 t)
  have h22 : p true 0 2 := Classical.byContradiction (fun t => c14773 h t h20 h18 h16 h15 h13 h11 _x27 h0 h6 h5 _x30 h9)
  have h23 : ¬ p true 4 5 := fun t => c14774 h t h22 h20 h19 h17 h14 h12 _x27 h0 h7 h5 h3 h1 h9
  have h24 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h23)
  have h25 : p true 0 5 := Classical.byContradiction (fun t => c1344 h h6 _x29 _x30 h11 t h18 h23 h4)
  have h26 : ¬ p false 2 3 := fun t => c800 h h1 h9 t h0 h5 h24
  have h27 : ¬ p true 2 3 := fun t => c735 h _x27 h25 h14 t h3 h21
  exact c12 h h26 h27
theorem c14776 (_x17 : p false 3 5) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x15 : p false 2 6) (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 2 5 := fun t => c278 h h0 h1 h3 _x17 t _x15
  have h5 : ¬ p false 0 5 := fun t => c614 h h0 t _x17 h3 h2 _x20
  have h6 : ¬ p false 4 5 := fun t => c506 h h0 h1 h3 _x17 t _x20
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h10 : ¬ p true 1 5 := fun t => c125 h h8 _x24 _x37 _x34 _x28 t
  exact c14593 h h9 h7 _x29 _x22 h10 _x34 _x42 h8 _x27 _x24 _x30 _x37
theorem c14777 (_x40 : p true 4 5) (_x35 : p true 2 5) (_x31 : ¬ p true 1 5) (_x38 : p true 3 5) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x15 : p false 2 6) (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p true 0 5 := fun t => c14593 h _x40 _x35 _x29 _x22 _x31 _x34 _x42 t _x27 _x24 _x30 _x37
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 2 3 := fun t => c276 h h6 h1 h4 t _x15 h2
  have h8 : ¬ p false 0 2 := fun t => c462 h h6 t _x15 _x20 h3 h0
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c14705 h _x35 _x40 _x29 h10 _x31 h9 _x22 _x38 _x42 t _x25 _x30)
  exact c14760 h _x40 h10 _x27 _x31 _x38 h11 _x22 _x42 _x25 _x24 _x30 _x29
theorem c14778 (_x36 : p true 2 6) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x31 : ¬ p true 1 5) (_x27 : ¬ p true 0 6) (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c689 h _x26 _x24 _x37 t _x36 _x35
  have h1 : ¬ p true 3 6 := fun t => c721 h _x26 _x25 _x37 t _x36 _x35
  exact c1393 h _x22 _x29 _x30 _x31 _x27 h1 h0 _x42
theorem c14779 (_x35 : p true 2 5) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c14708 h t _x24 _x30 _x29 _x7)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : ¬ p true 5 6 := fun t => c14722 h t _x24 _x30 _x29 _x7
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h7 : ¬ p true 0 1 := fun t => c14745 h t h6 h2 h1 _x24 h5 _x29 _x7
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c14761 h t _x24 _x30 _x29 _x7)
  have h9 : ¬ p true 0 6 := fun t => c14775 h t _x24 _x30 _x29 _x7
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h9)
  have h11 : ¬ p false 3 5 := fun t => c14776 h t h10 h9 h8 h7 h4 h2 _x24 _x30 h3 _x29 h0
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : ¬ p true 1 5 := fun t => c127 h h1 _x24 h12 t h0 h2
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h18 : ¬ p true 4 5 := fun t => c14777 h t _x35 h13 h12 h10 h9 h8 h7 h4 h2 h1 _x24 _x30 h3 _x29
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h20 : ¬ p false 0 2 := fun t => c400 h t h16 h5 h19 h6 h8
  have h21 : ¬ p false 2 5 := fun t => c398 h h15 h16 h5 h19 t h8
  have h22 : ¬ p false 3 4 := fun t => c502 h h15 h16 h17 t h19 h6
  have h23 : ¬ p false 0 3 := fun t => c550 h h15 t h17 h5 h19 h6
  have h24 : ¬ p false 2 4 := fun t => c410 h h15 h16 h14 h19 t h8
  have h25 : p true 0 2 := Classical.byContradiction (fun t => c2 h h20 t)
  have h26 : p false 3 6 := Classical.byContradiction (fun t => c1433 h h20 _x7 h24 h21 h23 h22 h11 t)
  have h27 : ¬ p false 0 5 := fun t => c11232 h h26 h20 h6 h21 h19 h16 _x7 h5 h11 h24 h15 t
  have h28 : p true 0 5 := Classical.byContradiction (fun t => c5 h h27 t)
  have h29 : ¬ p true 2 6 := fun t => c14778 h t h28 _x35 h13 h9 h7 h4 h1 _x24 _x30 h3 _x29
  have h30 : p true 4 6 := Classical.byContradiction (fun t => c1394 h h7 _x29 _x30 h13 h9 h29 t h4)
  have h31 : p true 3 6 := Classical.byContradiction (fun t => c1395 h h7 _x29 _x30 h13 h9 h29 t h4)
  exact c649 h h1 h25 _x35 h12 h31 h30
theorem c14780 (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c14623 h t _x24 _x30 _x29 _x7)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c14708 h t _x24 _x30 _x29 _x7)
  have h5 : ¬ p true 5 6 := fun t => c14722 h t _x24 _x30 _x29 _x7
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p true 0 1 := fun t => c14745 h t h6 h4 h3 _x24 h0 _x29 _x7
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c14761 h t _x24 _x30 _x29 _x7)
  have h10 : ¬ p true 0 6 := fun t => c14775 h t _x24 _x30 _x29 _x7
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h10)
  have h13 : ¬ p false 3 5 := fun t => c14776 h t h12 h10 h9 h7 h5 h4 _x24 _x30 h1 _x29 h2
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : ¬ p true 1 5 := fun t => c127 h h3 _x24 h14 t h2 h4
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h17 : ¬ p true 2 5 := fun t => c14779 h t _x24 _x30 _x29 _x7
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h19 : ¬ p false 4 5 := fun t => c398 h h11 h8 h0 t h18 h9
  have h20 : ¬ p false 0 2 := fun t => c450 h h11 t h18 h16 h0 h12
  have h21 : ¬ p false 0 5 := fun t => c402 h t h8 h0 h12 h9 h18
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c19 h h19 t)
  have h23 : p true 0 2 := Classical.byContradiction (fun t => c2 h h20 t)
  have h24 : p true 0 5 := Classical.byContradiction (fun t => c5 h h21 t)
  have h25 : ¬ p true 2 6 := fun t => c14760 h h22 h23 h10 h15 h14 t h7 h5 h3 _x24 _x30 _x29
  have h26 : p true 4 6 := Classical.byContradiction (fun t => c1394 h h7 _x29 _x30 h15 h10 h25 t h5)
  have h27 : p true 3 6 := Classical.byContradiction (fun t => c1395 h h7 _x29 _x30 h15 h10 h25 t h5)
  exact c643 h h24 h23 h4 h26 h27 h14
theorem c14781 (_x38 : ¬ p true 3 5) (_x40 : p true 4 5) (_x25 : ¬ p true 0 4) (_x35 : p true 2 5) (_x27 : p true 0 6) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 6 := fun t => c387 h _x27 _x22 _x28 _x35 _x40 t
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c1650 h _x24 _x29 _x38 t _x25 _x30 _x34 h0)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c1660 h _x24 _x29 t _x38 _x25 _x30 _x34 h0)
  have h3 : ¬ p true 0 2 := fun t => c651 h _x27 t _x35 _x40 _x37 h1
  have h4 : ¬ p true 1 6 := fun t => c771 h t _x28 _x35 _x40 _x37 h1
  have h5 : ¬ p true 0 5 := fun t => c265 h t _x22 _x28 h2 h1 _x42
  have h6 : ¬ p true 1 5 := fun t => c287 h _x27 _x22 t _x35 h2 h1
  exact c907 h h3 _x24 _x25 h5 _x29 _x30 h6 h4
theorem c14782 (_x40 : p true 4 5) (_x25 : ¬ p true 0 4) (_x35 : p true 2 5) (_x27 : p true 0 6) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 6 := fun t => c387 h _x27 _x22 _x28 _x35 _x40 t
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c14781 h t _x40 _x25 _x35 _x27 _x22 _x34 _x42 _x24 _x30 _x37 _x29 _x28)
  have h2 : ¬ p true 2 3 := fun t => c263 h _x27 _x22 _x28 t h1 _x42
  have h3 : ¬ p true 3 6 := fun t => c267 h _x27 _x22 _x28 _x35 h1 t
  exact c1655 h _x24 _x29 h2 h3 _x25 _x30 _x34 h0
theorem c14783 (_x38 : ¬ p true 3 5) (_x25 : ¬ p true 0 4) (_x20 : p false 4 6) (_x21 : ¬ p false 5 6) (_x35 : p true 2 5) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h3 : ¬ p true 4 5 := fun t => c14782 h t _x25 _x35 _x27 _x22 _x34 _x42 h2 _x30 h1 _x29 h0
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c1651 h h2 _x29 _x38 t _x25 _x30 _x34 h3)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c1661 h h2 _x29 t _x38 _x25 _x30 _x34 h3)
  have h11 : ¬ p true 0 5 := fun t => c265 h t _x22 h0 h10 h9 _x42
  have h12 : ¬ p true 1 5 := fun t => c287 h _x27 _x22 t _x35 h10 h9
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h15 : ¬ p false 1 6 := fun t => c606 h h13 h4 _x20 t h8 _x17
  have h16 : ¬ p false 0 6 := fun t => c614 h t h13 _x17 h8 h7 _x20
  have h17 : ¬ p false 3 6 := fun t => c582 h h13 h6 t _x20 h7 h14
  have h18 : ¬ p false 0 2 := fun t => c90 h h13 t h5 h7 h8 _x17
  have h19 : ¬ p false 2 5 := fun t => c110 h h13 h6 h8 h7 h5 t
  have h20 : ¬ p false 2 3 := fun t => c118 h h13 h6 t h5 h7 h14
  exact c1580 h h18 _x7 h20 h19 h16 h15 h17 _x21
theorem c14784 (_x25 : ¬ p true 0 4) (_x20 : p false 4 6) (_x21 : ¬ p false 5 6) (_x35 : p true 2 5) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 4 5 := fun t => c14782 h t _x25 _x35 _x27 _x22 _x34 _x42 h0 _x30 h1 _x29 h2
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c14783 h t _x25 _x20 _x21 _x35 _x17 _x27 _x22 _x34 _x42 _x30 _x29 _x7)
  have h5 : ¬ p true 2 3 := fun t => c263 h _x27 _x22 h2 t h4 _x42
  have h6 : ¬ p true 3 6 := fun t => c267 h _x27 _x22 h2 _x35 h4 t
  exact c1656 h h0 _x29 h5 h6 _x25 _x30 _x34 h3
theorem c14785 (_x25 : p true 0 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x27 : p true 0 6) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 5 := fun t => c31 h _x25 _x22 _x28 _x35 t _x37
  have h1 : ¬ p true 4 6 := fun t => c389 h _x25 _x22 _x28 _x35 _x42 t
  have h2 : ¬ p true 2 3 := fun t => c715 h _x27 _x25 _x37 t _x35 _x42
  have h3 : ¬ p true 3 6 := fun t => c151 h _x25 _x22 _x28 _x36 t _x37
  have h4 : ¬ p true 4 5 := fun t => c393 h _x25 _x22 _x28 _x36 _x42 t
  exact c1642 h _x24 h2 h0 h3 _x30 _x34 h4 h1
theorem c14786 (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x35 : p true 2 5) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 4 5 := fun t => c14782 h t _x25 _x35 _x27 _x22 _x34 _x42 h0 _x30 h1 _x29 h2
  have h4 : ¬ p false 4 6 := fun t => c14784 h _x25 t _x21 _x35 _x17 _x27 _x22 _x34 _x42 _x30 _x29 _x7
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : ¬ p true 2 3 := fun t => c143 h _x27 _x22 h2 t h1 h5
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c1661 h h0 _x29 h6 t _x25 _x30 _x34 h3)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c1656 h h0 _x29 h6 t _x25 _x30 _x34 h3)
  exact c267 h _x27 _x22 h2 _x35 h7 h8
theorem c14787 (_x21 : ¬ p false 5 6) (_x35 : p true 2 5) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c14786 h t _x21 _x35 _x17 _x27 _x22 _x34 _x42 _x30 _x29 _x7)
  have h8 : ¬ p true 3 5 := fun t => c31 h h7 _x22 h6 _x35 t h4
  have h9 : ¬ p true 4 6 := fun t => c389 h h7 _x22 h6 _x35 _x42 t
  have h10 : ¬ p true 2 3 := fun t => c715 h _x27 h7 h4 t _x35 _x42
  have h11 : ¬ p true 2 6 := fun t => c14785 h h7 t _x35 _x27 _x22 _x34 _x42 h1 _x30 h4 h6
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c1657 h h1 _x29 h10 h8 _x30 _x34 t h9)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h16 : ¬ p false 0 2 := fun t => c224 h h2 t h15 h12 h3 h5
  have h17 : ¬ p false 2 5 := fun t => c812 h h3 h5 _x17 t h15 h12
  have h18 : ¬ p false 1 5 := fun t => c846 h t h3 h12 h15 h13 _x17
  have h19 : ¬ p false 0 1 := fun t => c174 h h2 t h3 h12 h15 h13
  have h20 : ¬ p true 1 6 := fun t => c485 h _x27 h7 h14 _x35 h6 t
  have h21 : ¬ p false 1 6 := fun t => c13724 h _x21 h2 h16 h17 h0 h19 h7 h18 t h15 _x27 h5 h6
  exact c11 h h21 h20
theorem c14788 (_x20 : p false 4 6) (_x40 : ¬ p true 4 5) (_x25 : ¬ p true 0 4) (_x21 : p false 5 6) (_x35 : p true 2 5) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 1 6 := fun t => c576 h h2 h0 _x17 _x21 t h1
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : ¬ p false 2 6 := fun t => c816 h h1 h5 _x17 _x21 t h6
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p false 0 5 := fun t => c552 h t h0 h5 h1 _x20 _x21
  have h10 : ¬ p false 0 2 := fun t => c644 h h0 t h6 _x20 _x21 _x17
  have h11 : ¬ p false 1 5 := fun t => c556 h h2 h0 h5 t _x21 _x20
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c13943 h _x30 _x24 t _x40 _x25 _x34 h4 h12 h8 _x29 _x28)
  have h16 : ¬ p true 4 6 := fun t => c14429 h _x35 h4 _x22 h12 t _x25 _x30 _x24 h8 _x29 _x28
  exact c14079 h _x22 _x30 _x34 h16 h13 _x25 _x42 h15 _x24 h14 h8 _x27 _x29
theorem c14789 (_x35 : p true 2 5) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c14787 h t _x35 _x17 _x27 _x22 _x34 _x42 _x30 _x29 _x7)
  have h8 : ¬ p false 2 6 := fun t => c816 h h3 h5 _x17 h7 t h0
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p true 0 4 := fun t => c14785 h t h9 _x35 _x27 _x22 _x34 _x42 h1 _x30 h4 h6
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : ¬ p true 4 5 := fun t => c14782 h t h10 _x35 _x27 _x22 _x34 _x42 h1 _x30 h4 _x29 h6
  have h13 : ¬ p false 1 6 := fun t => c576 h h11 h2 _x17 h7 t h3
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p false 4 6 := fun t => c14788 h t h12 h10 h7 _x35 _x17 _x27 _x22 _x34 _x42 h1 _x30 _x29 h6
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h17 : ¬ p true 2 3 := fun t => c143 h _x27 _x22 h6 t h4 h16
  have h18 : ¬ p true 3 5 := fun t => c767 h h14 h6 _x35 t h4 h16
  exact c1661 h h1 _x29 h17 h18 h10 _x30 _x34 h12
theorem c14790 (_x40 : p true 4 5) (_x31 : p true 1 5) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x26 : p true 0 5) (_x27 : p true 0 6) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 3 := fun t => c23 h _x26 _x22 _x28 t _x37 _x40
  have h1 : ¬ p true 4 6 := fun t => c435 h _x27 _x23 _x28 _x31 _x40 t
  have h2 : ¬ p true 3 6 := fun t => c531 h _x27 _x22 _x31 _x40 _x37 t
  exact c1655 h _x24 _x29 h0 h2 _x25 _x30 _x34 h1
theorem c14791 (_x20 : p false 4 6) (_x25 : ¬ p true 0 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 0 5 := fun t => c110 h t h0 h3 h1 h2 _x14
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p false 0 2 := fun t => c102 h h6 t _x14 _x17 h3 h1
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p false 1 5 := fun t => c112 h h6 h0 h3 t _x14 h2
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h11 : ¬ p true 4 5 := fun t => c14790 h t h10 h8 _x25 h5 _x27 _x22 _x34 _x24 _x30 _x37 _x29 _x28
  have h12 : ¬ p false 2 6 := fun t => c812 h h1 h3 _x17 _x14 t _x20
  have h13 : ¬ p false 1 6 := fun t => c810 h t h3 _x17 _x14 h2 _x20
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c13911 h t _x30 h8 _x25 _x34 h11 _x22 _x42 h5 h10 h14 _x27 _x29 _x28)
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c13519 h _x24 _x30 _x42 _x25 h5 t _x34 h8 h10 _x22 h15 _x29 _x28)
  exact c143 h _x27 _x22 _x28 h16 _x37 h17
theorem c14792 (_x25 : ¬ p true 0 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 0 5 := fun t => c110 h t h0 h3 h1 h2 _x14
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p false 0 2 := fun t => c102 h h6 t _x14 _x17 h3 h1
  have h8 : ¬ p false 1 5 := fun t => c112 h h6 h0 h3 t _x14 h2
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h11 : ¬ p true 4 5 := fun t => c14790 h t h10 h9 _x25 h5 _x27 _x22 _x34 _x24 _x30 _x37 _x29 _x28
  have h12 : ¬ p false 4 6 := fun t => c14791 h t _x25 _x14 _x17 _x27 _x22 _x34 _x42 _x24 _x30 _x37 _x29 _x28
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : ¬ p true 2 3 := fun t => c143 h _x27 _x22 _x28 t _x37 h13
  have h15 : ¬ p true 3 5 := fun t => c527 h _x27 _x22 h10 t _x37 h13
  exact c1661 h _x24 _x29 h14 h15 _x25 _x30 _x34 h11
theorem c14793 (_x31 : p true 1 5) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x35 : ¬ p true 2 5) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c535 h _x25 _x22 _x31 _x42 t _x37
  have h1 : ¬ p true 0 2 := fun t => c437 h _x25 t _x28 _x31 _x42 _x41
  exact c1444 h h1 _x34 _x35 _x36 _x24 _x29 _x38 h0
theorem c14794 (_x40 : p true 4 5) (_x35 : ¬ p true 2 5) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c14792 h t h0 _x17 _x27 _x22 _x34 _x42 _x24 _x30 _x37 _x29 _x28)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p false 0 5 := fun t => c110 h t h2 h5 h3 h4 h0
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p true 2 6 := fun t => c393 h h1 _x22 _x28 t _x42 _x40
  have h9 : ¬ p true 2 3 := fun t => c23 h h7 _x22 _x28 t _x37 _x40
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h12 : ¬ p false 4 6 := fun t => c812 h h3 h5 _x17 h0 h10 t
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : ¬ p true 3 5 := fun t => c14565 h _x22 t _x34 h8 h7 _x35 h13 _x27 _x30 _x37 _x29 _x28
  have h15 : ¬ p true 1 5 := fun t => c14793 h t h14 h13 h8 h1 _x35 _x22 _x34 _x42 _x24 _x37 _x29 _x28
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c1187 h _x29 _x30 h15 t h9 _x34 _x35 h8)
  have h18 : ¬ p false 3 6 := fun t => c13075 h h4 h11 h0 h16 t h2 _x17 h3
  have h19 : ¬ p true 3 6 := fun t => c539 h h7 _x22 h17 t _x37 _x40
  exact c18 h h18 h19
theorem c14795 (_x20 : p false 4 6) (_x23 : p true 0 2) (_x25 : p true 0 4) (_x26 : p true 0 5) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x22 : p true 0 1) (_x13 : p false 2 4) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 2 6 := fun t => c812 h h0 h1 _x17 _x14 t _x20
  have h3 : ¬ p false 1 6 := fun t => c810 h t h1 _x17 _x14 _x13 _x20
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h6 : ¬ p true 3 6 := fun t => c151 h _x25 _x22 _x28 h4 t _x37
  have h7 : ¬ p true 2 3 := fun t => c717 h _x26 _x25 _x37 t h4 _x42
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h9 : ¬ p true 1 5 := fun t => c13000 h _x26 _x30 t h7 h5 h4 _x25 _x23 _x28 _x29
  have h10 : ¬ p false 1 5 := fun t => c822 h t h1 h8 _x20 _x13 _x14
  exact c10 h h10 h9
theorem c14796 (_x17 : p false 3 5) (_x27 : p true 0 6) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 2 5 := fun t => c14789 h t _x17 _x27 _x22 _x34 _x42 _x30 _x29 _x7
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c110 h t h2 h5 h3 h0 h8
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c14792 h t h8 _x17 _x27 _x22 _x34 _x42 h1 _x30 h4 _x29 h6)
  have h12 : ¬ p true 4 5 := fun t => c14794 h t h7 _x17 _x27 _x22 _x34 _x42 h1 _x30 h4 _x29 h6
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p false 0 2 := fun t => c104 h h2 t h8 h13 h3 h5
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : ¬ p false 4 6 := fun t => c14795 h t h15 h11 h10 h8 _x17 _x22 h0 _x42 _x30 h4 _x29 h6
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h18 : ¬ p true 2 3 := fun t => c143 h _x27 _x22 h6 t h4 h17
  have h19 : ¬ p true 1 5 := fun t => c437 h h11 h15 h6 t _x42 h17
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h22 : ¬ p false 3 6 := fun t => c13075 h h0 h20 h8 h21 t h2 _x17 h3
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h24 : ¬ p true 2 6 := fun t => c151 h h11 _x22 h6 t h23 h4
  have h25 : ¬ p true 1 6 := fun t => c199 h h11 h15 h6 t h23 h4
  exact c1187 h _x29 _x30 h19 h25 h18 _x34 h7 h24
theorem c14797 (_x35 : p true 2 5) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 3 := fun t => c263 h _x27 _x22 _x28 t _x38 _x42
  have h1 : ¬ p true 0 4 := fun t => c31 h t _x22 _x28 _x35 _x38 _x37
  have h2 : ¬ p true 3 6 := fun t => c267 h _x27 _x22 _x28 _x35 _x38 t
  have h3 : ¬ p true 4 5 := fun t => c14782 h t h1 _x35 _x27 _x22 _x34 _x42 _x24 _x30 _x37 _x29 _x28
  exact c1656 h _x24 _x29 h0 h2 h1 _x30 _x34 h3
theorem c14798 (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x33 : ¬ p true 2 3) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h5 : ¬ p false 0 5 := fun t => c110 h t h0 h3 h1 h2 h4
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : ¬ p false 1 5 := fun t => c112 h h7 h0 h3 t h4 h2
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h10 : ¬ p true 4 6 := fun t => c527 h _x27 _x22 h9 _x38 _x37 t
  have h11 : ¬ p true 2 6 := fun t => c12827 h _x33 h6 _x30 t _x24 h10 _x34 _x22 _x25 _x28 _x29
  have h12 : ¬ p true 0 2 := fun t => c13947 h _x34 _x24 t _x33 _x30 _x25 h10 h9 _x27 _x29 _x28
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c1655 h _x24 _x29 _x33 t _x25 _x30 _x34 h10)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c1494 h h12 _x33 _x35 h11 _x25 _x30 t h10)
  exact c531 h _x27 _x22 h9 h14 _x37 h13
theorem c14799 (_x36 : ¬ p true 2 6) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x35 : ¬ p true 2 5) (_x33 : ¬ p true 2 3) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h5 : ¬ p false 0 5 := fun t => c110 h t _x3 h3 h1 h2 h4
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p true 4 6 := fun t => c14565 h _x22 _x38 _x34 _x36 h6 _x35 t _x27 _x30 _x37 _x29 _x28
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c1187 h _x29 _x30 t _x32 _x33 _x34 _x35 _x36)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h10 : ¬ p true 0 2 := fun t => c79 h _x25 t _x28 h8 _x38 _x37
  have h11 : ¬ p false 0 2 := fun t => c216 h _x3 t h2 h9 h0 h3
  exact c2 h h11 h10
theorem c14800 (_x27 : p true 0 6) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 3 5 := fun t => c14796 h t _x27 _x22 _x34 _x42 _x30 _x29 _x7
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p true 2 3 := fun t => c263 h _x27 _x22 h4 t h6 _x42
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p true 2 5 := fun t => c14797 h t h6 _x27 _x22 _x34 _x42 h0 _x30 h3 _x29 h4
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c14798 h t h9 h7 h6 _x27 _x22 _x34 h0 _x30 h3 _x29 h4)
  have h12 : ¬ p true 1 6 := fun t => c547 h h11 _x22 t _x42 h6 h3
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c14799 h t h12 h11 h9 h7 h6 _x27 _x22 _x34 h1 _x30 h3 _x29 h4)
  have h15 : ¬ p true 3 6 := fun t => c151 h h11 _x22 h4 h14 t h3
  have h16 : ¬ p true 4 5 := fun t => c393 h h11 _x22 h4 h14 _x42 t
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  exact c842 h h13 h2 h18 h10 h8 h17
theorem c14801 (_x40 : p true 4 5) (_x25 : ¬ p true 0 4) (_x26 : p true 0 5) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 3 := fun t => c23 h _x26 _x22 _x28 t _x37 _x40
  have h1 : ¬ p true 4 6 := fun t => c391 h _x26 _x22 _x28 _x36 t _x40
  exact c12827 h h0 _x26 _x30 _x36 _x24 h1 _x34 _x22 _x25 _x28 _x29
theorem c14802 (_x25 : ¬ p true 0 4) (_x17 : p false 3 5) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c14800 h t _x22 _x34 _x42 _x30 _x29 _x7
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h3 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p false 1 5 := fun t => c570 h h2 h4 _x17 t h5 h1
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : ¬ p false 0 5 := fun t => c614 h h2 t _x17 h8 h5 h1
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h12 : ¬ p false 2 6 := fun t => c230 h h2 h4 h8 h5 h11 t
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h17 : ¬ p true 4 5 := fun t => c14801 h t _x25 h10 h13 _x22 _x34 h3 _x30 h14 _x29 h15
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c13907 h _x30 h3 t _x25 _x34 h17 _x22 h10 h13 _x29 h15)
  have h20 : ¬ p false 1 6 := fun t => c604 h h2 h16 h18 _x17 h8 t
  have h21 : ¬ p false 0 1 := fun t => c506 h h2 t h8 _x17 h18 h1
  have h22 : ¬ p true 4 6 := fun t => c12103 h h16 h9 h19 _x17 h7 h21 t _x7 _x29 h0
  have h23 : ¬ p true 3 6 := fun t => c265 h h10 _x22 h15 h19 t _x42
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h25 : p true 3 5 := Classical.byContradiction (fun t => c1647 h h3 _x29 t h23 _x30 _x34 h17 h22)
  exact c299 h h10 _x22 h24 h13 h19 h25
theorem c14803 (_x17 : p false 3 5) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : ¬ p true 0 6 := fun t => c14800 h t _x22 _x34 _x42 _x30 _x29 _x7
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : ¬ p false 2 6 := fun t => c230 h h6 h4 h1 h2 h0 t
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h5)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p false 0 5 := fun t => c614 h h6 t _x17 h1 h2 h9
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c14802 h t _x17 _x22 _x34 _x42 _x30 _x29 _x7)
  have h15 : ¬ p true 3 5 := fun t => c31 h h14 _x22 h11 _x35 t h10
  have h16 : ¬ p true 4 6 := fun t => c389 h h14 _x22 h11 _x35 _x42 t
  have h17 : ¬ p true 3 6 := fun t => c721 h h13 h14 h10 t h8 _x35
  have h18 : ¬ p true 4 5 := fun t => c393 h h14 _x22 h11 h8 _x42 t
  exact c1647 h h3 _x29 h15 h17 _x30 _x34 h18 h16
theorem c14804 (_x12 : p false 2 3) (_x40 : p true 4 5) (_x25 : ¬ p true 0 4) (_x35 : p true 2 5) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 1 6 := fun t => c238 h _x6 h1 _x12 h0 h2 t
  have h5 : ¬ p false 0 2 := fun t => c202 h _x6 t _x12 h3 h2 _x20
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h8 : ¬ p true 4 6 := fun t => c425 h h7 _x22 h6 t _x40 _x35
  have h9 : ¬ p true 3 6 := fun t => c771 h h6 _x28 _x35 _x40 _x37 t
  exact c13518 h h9 _x24 _x30 _x42 _x25 h8 _x34 h7 _x22 h6 _x29
theorem c14805 (_x40 : p true 4 5) (_x25 : ¬ p true 0 4) (_x35 : p true 2 5) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p false 2 6 := fun t => c230 h h4 h3 h1 h2 h0 t
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : ¬ p true 0 5 := fun t => c14801 h _x40 _x25 t h6 _x22 _x34 _x24 _x30 _x37 _x29 _x28
  have h8 : ¬ p false 2 3 := fun t => c14804 h t _x40 _x25 _x35 _x20 h4 _x22 _x34 _x42 _x24 _x30 _x37 _x29 _x28
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : ¬ p true 1 6 := fun t => c743 h t _x28 h9 _x37 _x40 _x42
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c887 h _x24 _x25 h7 _x27 _x29 _x30 t h10)
  have h13 : ¬ p false 0 2 := fun t => c216 h h3 t h0 _x20 h11 h1
  have h14 : ¬ p true 0 2 := fun t => c69 h t _x22 h12 _x40 _x37 h9
  exact c2 h h13 h14
theorem c14806 (_x33 : ¬ p true 2 3) (_x41 : ¬ p true 4 6) (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x25 : ¬ p true 0 4) (_x38 : p true 3 5) (_x27 : ¬ p true 0 6) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p false 2 6 := fun t => c230 h h4 h3 h1 h2 h0 t
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : ¬ p true 0 5 := fun t => c13907 h _x30 _x24 _x33 _x25 _x34 _x40 _x22 t h6 _x29 _x28
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c1656 h _x24 _x29 _x33 t _x25 _x30 _x34 _x40)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c1039 h t _x24 h7 _x27 _x30 _x34 _x40 _x41)
  exact c293 h h9 _x22 _x31 _x38 h8 h6
theorem c14807 (_x26 : p true 0 5) (_x33 : p true 2 3) (_x10 : ¬ p false 1 5) (_x19 : p false 4 5) (_x38 : p true 3 5) (_x6 : p false 0 6) (_x22 : p true 0 1) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 6 := fun t => c230 h _x6 _x3 _x8 _x9 _x13 t
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 3 6 := fun t => c271 h _x26 _x22 h2 h1 t _x38
  have h4 : ¬ p true 1 6 := fun t => c299 h _x26 _x22 t h1 _x33 _x38
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h7 : ¬ p false 0 2 := fun t => c210 h _x6 t _x13 _x9 _x8 h5
  have h8 : ¬ p false 0 5 := fun t => c618 h _x6 t _x19 _x9 _x8 h5
  have h9 : ¬ p false 2 3 := fun t => c238 h _x6 _x3 t _x13 _x9 h6
  exact c13019 h _x3 h9 _x9 _x10 h8 h6 h0 _x19 h7 _x7 _x8 _x6
theorem c14808 (_x35 : p true 2 5) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : ¬ p true 0 6 := fun t => c14800 h t _x22 _x34 _x42 _x30 _x29 _x7
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : ¬ p false 2 6 := fun t => c230 h h6 h4 h1 h2 h0 t
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h5)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p false 3 5 := fun t => c14803 h t _x35 _x22 _x34 _x42 _x30 _x29 _x7
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : ¬ p true 0 4 := fun t => c31 h t _x22 h11 _x35 h13 h10
  have h15 : ¬ p true 4 5 := fun t => c14805 h t h14 _x35 h9 h5 _x22 _x34 _x42 h3 _x30 h10 _x29 h11
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : ¬ p false 1 5 := fun t => c554 h h6 h4 h1 t h16 h9
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h19 : ¬ p true 4 6 := fun t => c783 h h18 h11 h8 t h10 h13
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c14806 h t h19 h18 h15 h14 h13 h5 _x22 _x34 h3 _x30 _x29 h11)
  have h21 : ¬ p true 0 5 := fun t => c14807 h t h20 h17 h16 h13 h6 _x22 h0 h4 h2 h1 _x7
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  have h23 : p true 0 2 := Classical.byContradiction (fun t => c1039 h t h3 h21 h5 _x30 _x34 h15 h19)
  have h24 : ¬ p false 1 6 := fun t => c558 h h22 h4 h1 t h9 h16
  have h25 : ¬ p true 1 6 := fun t => c309 h h23 _x22 t _x42 h13 h20
  exact c11 h h24 h25
theorem c14809 (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 0 6 := fun t => c14800 h t _x22 _x34 _x42 _x30 _x29 _x7
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h7)
  have h10 : ¬ p false 2 6 := fun t => c230 h h8 h2 h5 h3 h0 t
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p true 2 5 := fun t => c14808 h t _x22 _x34 _x42 _x30 _x29 _x7
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : ¬ p false 0 5 := fun t => c110 h t h2 h5 h3 h0 h13
  have h15 : ¬ p false 3 5 := fun t => c690 h h8 h2 t h13 h0 h9
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  have h18 : ¬ p false 5 6 := fun t => c14583 h h0 h17 t h13 h11 h16 h8 h3 h5 h6
  have h19 : ¬ p true 3 6 := fun t => c271 h h16 _x22 h6 h11 t h17
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h21 : ¬ p false 0 2 := fun t => c210 h h8 t h0 h3 h5 h20
  have h22 : ¬ p false 1 5 := fun t => c822 h t h5 h20 h9 h0 h13
  have h23 : p true 0 2 := Classical.byContradiction (fun t => c2 h h21 t)
  have h24 : p false 2 3 := Classical.byContradiction (fun t => c1530 h h21 _x7 t h10 h14 h22 h15 h18)
  have h25 : ¬ p true 0 4 := fun t => c667 h t h23 h11 _x42 h17 h4
  have h26 : ¬ p true 4 6 := fun t => c663 h h16 h23 h11 t h4 h17
  have h27 : ¬ p true 1 6 := fun t => c13518 h h19 h1 _x30 _x42 h25 h26 _x34 h23 _x22 t _x29
  have h28 : ¬ p false 1 6 := fun t => c238 h h8 h2 h24 h0 h3 t
  exact c11 h h28 h27
theorem c14810 (_x40 : p true 4 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p false 0 2 := fun t => c4881 h h1 h0 _x1 t
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : ¬ p false 2 5 := fun t => c48 h h0 _x1 h4 h5 t _x17
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : ¬ p true 3 6 := fun t => c651 h _x27 h3 h7 _x40 _x37 t
  have h10 : ¬ p true 2 3 := fun t => c623 h _x27 h3 t _x37 _x40 _x42
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c1655 h _x24 _x29 h10 h9 _x25 _x30 _x34 t)
  have h14 : ¬ p false 2 6 := fun t => c168 h h0 _x1 h4 h5 t h11
  have h15 : ¬ p false 0 5 := fun t => c46 h t _x1 h4 h5 h12 _x17
  have h16 : ¬ p false 1 6 := fun t => c182 h h1 _x1 t h11 h12 h5
  have h17 : ¬ p false 1 5 := fun t => c62 h h1 _x1 t _x17 h12 h5
  exact c13941 h _x40 h13 h16 h15 h17 h14 _x27 h8 _x28
theorem c14812 (_x10 : p false 1 5) (_x6 : ¬ p false 0 6) (_x21 : ¬ p false 5 6) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 6 := fun t => c544 h _x3 _x1 t _x20 _x19 _x17
  have h1 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h2 : ¬ p false 2 3 := fun t => c62 h _x4 _x1 _x10 _x17 t _x13
  have h3 : ¬ p false 3 6 := fun t => c532 h _x3 _x1 _x10 _x19 _x20 t
  exact c1580 h h1 _x7 h2 _x14 _x6 h0 h3 _x21
theorem c14813 (_x5 : p false 0 5) (_x11 : ¬ p false 1 6) (_x21 : ¬ p false 5 6) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 6 := fun t => c506 h t _x1 _x8 _x17 _x19 _x20
  have h1 : ¬ p false 3 6 := fun t => c522 h _x5 _x1 _x9 _x20 t _x17
  have h2 : ¬ p false 2 3 := fun t => c34 h _x5 _x1 _x8 t _x13 _x19
  exact c1580 h _x2 _x7 h2 _x14 h0 _x11 h1 _x21
theorem c14814 (_x20 : p false 4 6) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x17 : p false 3 5) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h3 : ¬ p true 0 1 := fun t => c14809 h t _x34 _x42 _x30 _x29 _x7
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : ¬ p true 4 5 := fun t => c14810 h t _x27 _x25 _x17 h4 _x34 _x42 h2 _x30 h1 _x29 h0
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : ¬ p false 0 2 := fun t => c4881 h h8 h7 h4 t
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h13 : ¬ p false 2 5 := fun t => c48 h h7 h4 h11 h12 t _x17
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h15 : ¬ p false 5 6 := fun t => c524 h h7 h4 h11 _x20 t _x17
  have h16 : ¬ p false 0 6 := fun t => c506 h t h4 h14 _x17 h6 _x20
  have h17 : ¬ p false 1 6 := fun t => c544 h h7 h4 t _x20 h6 _x17
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : ¬ p false 1 5 := fun t => c14812 h t h16 h15 _x20 h6 h8 h13 _x17 h4 h12 h7 _x7
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h21 : ¬ p false 0 5 := fun t => c14813 h t h17 h15 _x20 h6 h9 h13 _x17 h4 h12 h11 h14 _x7
  have h22 : p true 0 5 := Classical.byContradiction (fun t => c5 h h21 t)
  have h23 : ¬ p false 2 6 := fun t => c13635 h h12 h10 _x25 _x42 h20 h22 h4 h18 t _x27 _x29 h0
  have h24 : p true 2 6 := Classical.byContradiction (fun t => c15 h h23 t)
  have h25 : p true 4 6 := Classical.byContradiction (fun t => c13920 h t h4 h7 _x42 h18 h22 h20 h23 _x27 _x29 h0)
  have h26 : p true 2 3 := Classical.byContradiction (fun t => c13943 h _x30 h2 t h5 _x25 _x34 h18 h22 h24 _x29 h0)
  exact c745 h h20 h0 h26 h1 h25 _x42
theorem c14815 (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x12 : ¬ p false 2 3) (_x20 : ¬ p false 4 6) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c1579 h _x2 _x7 _x12 _x14 _x6 _x11 _x20 t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c1581 h _x2 _x7 _x12 _x14 _x6 _x11 t _x20)
  exact c520 h _x3 _x1 _x9 _x19 h0 h1
theorem c14816 (_x11 : ¬ p false 1 6) (_x36 : p true 2 6) (_x12 : ¬ p false 2 3) (_x20 : ¬ p false 4 6) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : ¬ p false 0 2 := fun t => c4881 h _x4 h2 _x1 t
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c14815 h t _x11 _x12 _x20 _x19 h3 _x14 _x1 h2 h5 _x7)
  have h9 : ¬ p false 3 6 := fun t => c12642 h t _x19 _x36 h6 h5 h4 _x1 h0 h7 h8
  have h10 : ¬ p false 5 6 := fun t => c586 h h8 _x4 h5 h7 _x17 t
  exact c1577 h h3 _x7 _x12 _x14 _x11 h9 _x20 h10
theorem c14817 (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) (_x5 : p false 0 5) (_x20 : ¬ p false 4 6) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 6 := fun t => c574 h t _x3 _x17 _x19 _x9 _x11
  have h1 : ¬ p false 5 6 := fun t => c576 h _x4 _x3 _x17 t _x11 _x9
  have h2 : ¬ p false 3 6 := fun t => c592 h _x5 _x4 _x9 _x11 t _x17
  exact c1578 h _x2 _x7 _x12 _x14 h0 h2 _x20 h1
theorem c14818 (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x17 : p false 3 5) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : ¬ p true 0 1 := fun t => c14809 h t _x34 _x42 _x30 _x29 _x7
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p false 0 2 := fun t => c4881 h h4 h1 h3 t
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h9 : ¬ p false 2 5 := fun t => c48 h h1 h3 h7 h8 t _x17
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : ¬ p true 4 5 := fun t => c14810 h t _x27 _x25 _x17 h3 _x34 _x42 h0 _x30 h11 _x29 h13
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p false 4 6 := fun t => c14814 h t _x27 _x25 _x17 _x34 _x42 _x30 _x29 _x7
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h18 : ¬ p true 3 5 := fun t => c647 h _x27 h6 h10 t h11 h17
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c1661 h h0 _x29 t h18 _x25 _x30 _x34 h14)
  have h20 : ¬ p true 0 5 := fun t => c731 h _x27 t h10 h19 h11 h17
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  have h22 : ¬ p false 2 3 := fun t => c34 h h21 h3 h12 t h8 h15
  have h23 : ¬ p false 1 6 := fun t => c14817 h t h22 h21 h16 h15 h5 h4 h9 _x17 h1 h7 _x7
  have h24 : p false 0 6 := Classical.byContradiction (fun t => c14815 h t h23 h22 h16 h15 h5 h9 h3 h1 h7 _x7)
  have h25 : ¬ p true 2 6 := fun t => c14816 h h23 t h22 h16 h15 h4 h9 _x17 h3 _x30 _x29 _x7
  have h26 : ¬ p false 2 6 := fun t => c230 h h24 h1 h12 h7 h8 t
  exact c15 h h26 h25
theorem c14819 (_x25 : ¬ p true 0 4) (_x17 : p false 3 5) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 1 := fun t => c14809 h t _x34 _x42 _x30 _x29 _x7
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : ¬ p false 0 2 := fun t => c4881 h h7 h4 h1 t
  have h9 : ¬ p true 0 6 := fun t => c14818 h t _x25 _x17 _x34 _x42 _x30 _x29 _x7
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h9)
  have h12 : ¬ p false 2 6 := fun t => c230 h h10 h4 h6 h5 h2 t
  have h13 : ¬ p false 0 5 := fun t => c614 h h10 t _x17 h6 h5 h11
  have h14 : ¬ p false 1 5 := fun t => c570 h h10 h4 _x17 t h5 h11
  have h15 : ¬ p false 5 6 := fun t => c586 h h10 h7 h5 h6 _x17 t
  have h16 : ¬ p false 4 5 := fun t => c506 h h10 h1 h6 _x17 t h11
  have h17 : ¬ p false 2 3 := fun t => c154 h h10 h1 h6 t h2 h11
  exact c1529 h h8 _x7 h17 h12 h13 h14 h16 h15
theorem c14820 (_x36 : p true 2 6) (_x40 : p true 4 5) (_x26 : p true 0 5) (_x33 : ¬ p true 2 3) (_x27 : p true 0 6) (_x25 : p true 0 4) (_x35 : p true 2 5) (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 6 := fun t => c485 h _x27 _x25 _x40 _x35 _x28 t
  have h1 : ¬ p true 3 6 := fun t => c721 h _x26 _x25 _x37 t _x36 _x35
  have h2 : ¬ p true 3 5 := fun t => c719 h _x27 _x25 _x37 t _x35 _x36
  have h3 : ¬ p true 1 5 := fun t => c483 h _x27 _x25 _x40 t _x28 _x36
  exact c1244 h _x22 _x30 h3 h0 _x24 _x33 h2 h1
theorem c14821 (_x40 : p true 4 5) (_x26 : p true 0 5) (_x27 : p true 0 6) (_x25 : p true 0 4) (_x35 : p true 2 5) (_x22 : ¬ p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 3 := fun t => c715 h _x27 _x25 _x37 t _x35 _x42
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p true 1 6 := fun t => c485 h _x27 _x25 _x40 _x35 _x28 t
  have h6 : ¬ p true 2 6 := fun t => c14820 h t _x40 _x26 h0 _x27 _x25 _x35 _x22 _x24 _x30 _x37 _x28
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c1205 h _x22 _x29 _x30 h5 t h0 _x34 h6)
  have h9 : ¬ p false 3 6 := fun t => c168 h h3 h1 h4 h2 h7 t
  have h10 : ¬ p true 3 6 := fun t => c655 h _x25 h8 _x35 _x42 t _x37
  exact c18 h h9 h10
theorem c14822 (_x27 : p true 0 6) (_x25 : p true 0 4) (_x17 : p false 3 5) (_x22 : ¬ p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h4 : ¬ p false 2 5 := fun t => c48 h h2 h3 h0 h1 t _x17
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p true 2 3 := fun t => c715 h _x27 _x25 _x37 t h5 _x42
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c46 h t h3 h0 h1 h8 _x17
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p true 4 5 := fun t => c14821 h t h10 _x27 _x25 h5 _x22 _x34 _x42 _x24 _x30 _x37 _x29 _x28
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : ¬ p false 0 2 := fun t => c44 h t h3 h6 _x17 h12 h1
  have h14 : ¬ p false 1 5 := fun t => c66 h h2 h3 t h12 h1 h8
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h17 : ¬ p true 3 6 := fun t => c655 h _x25 h15 h5 _x42 t _x37
  have h18 : ¬ p true 4 6 := fun t => c437 h _x25 h15 _x28 h16 _x42 t
  have h19 : ¬ p true 3 5 := fun t => c79 h _x25 h15 _x28 h16 t _x37
  exact c1647 h _x24 _x29 h19 h17 _x30 _x34 h11 h18
theorem c14823 (_x17 : p false 3 5) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 1 := fun t => c14809 h t _x34 _x42 _x30 _x29 _x7
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c14819 h t _x17 _x34 _x42 _x30 _x29 _x7)
  have h10 : ¬ p true 0 6 := fun t => c14822 h t h9 _x17 h0 _x34 _x42 h3 _x30 h6 _x29 h8
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h10)
  have h13 : ¬ p false 2 6 := fun t => c230 h h11 h4 h7 h5 h2 t
  have h14 : ¬ p false 0 5 := fun t => c614 h h11 t _x17 h7 h5 h12
  have h15 : ¬ p false 2 3 := fun t => c154 h h11 h1 h7 t h2 h12
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  exact c717 h h17 h9 h6 h18 h16 _x42
theorem c14824 (_x32 : p true 1 6) (_x26 : p true 0 5) (_x33 : ¬ p true 2 3) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 6 := fun t => c439 h _x26 _x23 _x28 _x32 t _x40
  have h1 : ¬ p true 3 6 := fun t => c319 h _x26 _x23 _x28 _x32 t _x38
  exact c1655 h _x24 _x29 _x33 h1 _x25 _x30 _x34 h0
theorem c14825 (_x26 : p true 0 5) (_x33 : ¬ p true 2 3) (_x40 : p true 4 5) (_x25 : ¬ p true 0 4) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x34 : ¬ p true 2 4) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 0 2 := fun t => c4881 h h2 h1 _x1 t
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : ¬ p true 1 6 := fun t => c14824 h t _x26 _x33 _x40 h4 _x25 _x38 _x34 _x24 _x30 _x29 _x28
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : ¬ p false 4 6 := fun t => c186 h h1 _x1 h8 t h5 h0
  have h10 : ¬ p false 2 6 := fun t => c240 h h2 h1 h0 t h8 h6
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  exact c663 h _x26 h4 h12 h11 _x37 _x38
theorem c14826 (_x40 : p true 4 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p false 0 2 := fun t => c4881 h h1 h0 _x1 t
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p true 2 3 := fun t => c623 h _x27 h3 t _x37 _x40 _x42
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p true 0 5 := fun t => c14825 h t h7 _x40 _x25 _x38 _x1 _x34 _x24 _x30 _x37 _x29 _x28
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 2 5 := fun t => c110 h h10 h0 h6 h5 h4 t
  have h12 : ¬ p false 1 5 := fun t => c118 h h10 h0 h8 h4 h5 t
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h15 : ¬ p true 4 6 := fun t => c647 h _x27 h3 h13 _x38 _x37 t
  exact c13947 h _x34 _x24 h3 h7 _x30 _x25 h15 h14 _x27 _x29 _x28
theorem c14827 (_x33 : ¬ p true 2 3) (_x40 : ¬ p true 4 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x34 : ¬ p true 2 4) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 0 2 := fun t => c4881 h h2 h1 _x1 t
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c1656 h _x24 _x29 _x33 t _x25 _x30 _x34 _x40)
  have h8 : ¬ p false 1 5 := fun t => c66 h h1 _x1 t h0 h5 h6
  have h9 : ¬ p true 1 5 := fun t => c315 h _x27 h4 _x28 t _x38 h7
  exact c10 h h8 h9
theorem c14828 (_x26 : p true 0 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x17 : ¬ p false 3 5) (_x22 : ¬ p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x3 : p false 0 3) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 0 2 := fun t => c4881 h h2 _x3 h1 t
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 4 6 := fun t => c625 h _x26 h4 _x33 h7 t _x42
  have h11 : ¬ p true 1 6 := fun t => c381 h _x27 _x26 h5 _x33 h9 t
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c1294 h _x22 _x29 t h11 _x25 _x34 _x40 h10)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h15 : ¬ p true 3 6 := fun t => c315 h _x27 h4 h9 h13 h5 t
  have h16 : ¬ p false 2 3 := fun t => c186 h _x3 h1 h14 h12 h6 t
  have h17 : ¬ p false 2 6 := fun t => c232 h h2 _x3 h8 h14 t h6
  have h18 : ¬ p false 0 5 := fun t => c558 h t _x3 h8 h14 h12 h0
  have h19 : ¬ p false 5 6 := fun t => c560 h h2 _x3 h8 h14 t h0
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c1530 h h3 _x7 h16 h17 h18 t _x17 h19)
  exact c532 h _x3 h1 h21 h0 h12 h20
theorem c14829 (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : ¬ p true 0 1 := fun t => c14809 h t _x34 _x42 _x30 _x29 _x7
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p false 0 2 := fun t => c4881 h h4 h1 h3 t
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : ¬ p false 3 5 := fun t => c14823 h t _x34 _x42 _x30 _x29 _x7
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : ¬ p true 4 5 := fun t => c14826 h t _x27 _x25 h8 h3 _x34 _x42 h0 _x30 h11 _x29 h13
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c14827 h t h14 _x27 _x25 h8 h3 _x34 h0 _x30 _x29 h13)
  have h17 : ¬ p true 0 5 := fun t => c14828 h t h16 h14 _x27 _x25 h7 h2 _x34 _x42 h1 _x29 _x7
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h19 : ¬ p false 2 5 := fun t => c110 h h18 h1 h12 h10 h9 t
  have h20 : ¬ p false 2 3 := fun t => c34 h h18 h3 h12 t h9 h15
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h22 : ¬ p true 4 6 := fun t => c647 h _x27 h6 h21 h8 h11 t
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h22)
  have h24 : ¬ p false 1 6 := fun t => c558 h h18 h1 h12 t h23 h15
  have h25 : ¬ p false 5 6 := fun t => c552 h h18 h1 h12 h10 h23 t
  have h26 : ¬ p false 3 6 := fun t => c510 h h18 h3 h12 t h23 h15
  have h27 : p true 1 6 := Classical.byContradiction (fun t => c11 h h24 t)
  have h28 : p false 0 6 := Classical.byContradiction (fun t => c1580 h h5 _x7 h20 h19 t h24 h26 h25)
  have h29 : ¬ p true 1 5 := fun t => c327 h _x27 h6 h16 h8 t h27
  have h30 : ¬ p false 1 5 := fun t => c554 h h28 h1 h12 t h15 h23
  exact c10 h h30 h29
theorem c14830 (_x19 : ¬ p false 4 5) (_x5 : ¬ p false 0 5) (_x12 : ¬ p false 2 3) (_x15 : ¬ p false 2 6) (_x20 : p false 4 6) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c1528 h _x2 _x7 _x12 _x15 _x5 _x17 _x19 t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c1531 h _x2 _x7 _x12 _x15 _x5 t _x17 _x19)
  exact c556 h _x4 _x3 _x8 h1 h0 _x20
theorem c14831 (_x5 : ¬ p false 0 5) (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) (_x15 : ¬ p false 2 6) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c14830 h t _x5 _x12 _x15 _x20 _x2 _x4 _x17 _x3 _x8 _x7)
  have h1 : ¬ p false 1 5 := fun t => c554 h _x6 _x3 _x8 t h0 _x20
  exact c13019 h _x3 _x12 _x9 h1 _x5 _x11 _x15 h0 _x2 _x7 _x8 _x6
theorem c14832 (_x18 : p false 3 6) (_x5 : p false 0 5) (_x12 : ¬ p false 2 3) (_x15 : ¬ p false 2 6) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 5 6 := fun t => c552 h _x5 _x3 _x8 _x9 _x20 t
  have h1 : ¬ p false 4 5 := fun t => c618 h _x6 _x5 t _x9 _x8 _x18
  have h2 : ¬ p false 1 5 := fun t => c582 h _x5 _x3 _x18 _x20 _x9 t
  exact c1527 h _x2 _x7 _x12 _x15 h2 _x17 h1 h0
theorem c14833 (_x40 : p true 4 5) (_x12 : ¬ p false 2 3) (_x15 : ¬ p false 2 6) (_x27 : ¬ p true 0 6) (_x2 : ¬ p false 0 2) (_x25 : ¬ p true 0 4) (_x17 : ¬ p false 3 5) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p true 1 6 := fun t => c743 h t h11 h0 h9 _x40 _x42
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c14831 h t h13 _x12 _x15 h2 h3 _x2 h5 _x17 h7 h8 h10 _x7)
  have h15 : ¬ p false 3 6 := fun t => c14832 h t h14 _x12 _x15 h2 h3 _x2 _x17 h7 h8 h10 _x7
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : ¬ p true 0 5 := fun t => c659 h t h4 h1 h16 h9 _x40
  have h18 : ¬ p true 1 5 := fun t => c779 h t h11 h1 h16 h9 _x40
  exact c887 h h6 _x25 h17 _x27 _x29 _x30 h18 h12
theorem c14834 (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 3 5 := fun t => c14823 h t _x34 _x42 _x30 _x29 _x7
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h2 : ¬ p true 0 1 := fun t => c14809 h t _x34 _x42 _x30 _x29 _x7
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : ¬ p false 0 2 := fun t => c4881 h h11 h6 h3 t
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p true 0 6 := fun t => c14829 h t _x25 _x34 _x42 _x30 _x29 _x7
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h14)
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h14)
  have h17 : ¬ p false 2 6 := fun t => c230 h h15 h6 h9 h7 h4 t
  have h18 : ¬ p false 2 3 := fun t => c154 h h15 h3 h9 t h4 h16
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h20 : ¬ p true 4 5 := fun t => c14833 h t h18 h17 h14 h12 _x25 h0 _x42 _x30 _x29 _x7
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h20)
  have h22 : ¬ p false 1 5 := fun t => c554 h h15 h6 h9 t h21 h16
  have h23 : ¬ p false 5 6 := fun t => c550 h h15 h6 h9 h7 h21 t
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c10 h h22 t)
  have h25 : p false 0 5 := Classical.byContradiction (fun t => c1530 h h12 _x7 h18 h17 t h22 h0 h23)
  have h26 : ¬ p true 4 6 := fun t => c745 h h24 h10 h19 h8 t _x42
  have h27 : ¬ p false 3 6 := fun t => c618 h h15 h25 h21 h7 h9 t
  have h28 : ¬ p false 1 6 := fun t => c558 h h25 h6 h9 t h16 h21
  have h29 : p true 0 5 := Classical.byContradiction (fun t => c1044 h h2 h5 t h14 _x30 _x34 h20 h26)
  have h30 : p true 3 6 := Classical.byContradiction (fun t => c18 h h27 t)
  have h31 : p true 1 6 := Classical.byContradiction (fun t => c11 h h28 t)
  exact c319 h h29 h13 h10 h31 h30 h1
theorem c14835 (_x32 : p true 1 6) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x25 : p true 0 4) (_x38 : p true 3 5) (_x22 : ¬ p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 3 := fun t => c261 h _x27 _x25 _x37 t _x28 _x32
  have h1 : ¬ p true 2 5 := fun t => c485 h _x27 _x25 _x40 t _x28 _x32
  have h2 : ¬ p true 0 2 := fun t => c441 h _x25 t _x28 _x32 _x42 _x40
  have h3 : ¬ p true 1 5 := fun t => c599 h _x27 _x25 _x37 _x38 t _x32
  exact c1211 h _x22 _x29 _x30 h3 h2 h0 _x34 h1
theorem c14836 (_x18 : p false 3 6) (_x11 : p false 1 6) (_x25 : p true 0 4) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x42 : p true 5 6) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 2 6 := fun t => c168 h _x3 _x1 _x9 _x13 t _x18
  have h1 : ¬ p false 0 2 := fun t => c212 h _x3 t _x13 _x9 _x11 _x18
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  exact c667 h _x25 h3 h2 _x42 _x38 _x37
theorem c14837 (_x40 : p true 4 5) (_x27 : p true 0 6) (_x25 : p true 0 4) (_x38 : p true 3 5) (_x22 : ¬ p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p true 1 6 := fun t => c14835 h t _x40 _x27 _x25 _x38 _x22 _x34 _x42 _x30 _x37 _x29 _x28
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p false 3 6 := fun t => c14836 h t h5 _x25 _x38 h0 h1 _x42 _x3 h2 _x37
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : ¬ p true 4 6 := fun t => c2332 h _x37 _x38 _x42 t _x40 h7
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 2 3 := fun t => c186 h _x3 h0 h5 h9 h1 t
  have h11 : ¬ p false 0 2 := fun t => c216 h _x3 t h1 h9 h5 h3
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  exact c623 h _x27 h13 h12 _x37 _x40 _x42
theorem c14838 (_x12 : p false 2 3) (_x27 : p true 0 6) (_x25 : p true 0 4) (_x38 : p true 3 5) (_x22 : ¬ p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c14837 h t _x27 _x25 _x38 _x22 _x34 _x42 _x3 _x30 _x37 _x29 _x28
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p false 2 5 := fun t => c54 h _x3 h2 h4 h1 t _x12
  have h6 : ¬ p false 1 5 := fun t => c66 h _x3 h2 t h1 h3 _x12
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h9 : ¬ p true 2 6 := fun t => c719 h _x27 _x25 _x37 _x38 h7 t
  have h10 : ¬ p true 2 3 := fun t => c715 h _x27 _x25 _x37 t h7 _x42
  have h11 : ¬ p true 0 2 := fun t => c79 h _x25 t _x28 h8 _x38 _x37
  have h12 : ¬ p true 1 6 := fun t => c599 h _x27 _x25 _x37 _x38 h8 t
  exact c1205 h _x22 _x29 _x30 h12 h11 h10 _x34 h9
end A5.SevenCert
