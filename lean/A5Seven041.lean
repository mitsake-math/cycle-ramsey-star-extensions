import A5Seven040
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c9121 (_x16 : p false 3 4) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p false 0 3 := fun t => c566 h _x6 t _x16 _x19 _x10 _x11
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p false 5 6 := fun t => c9120 h t _x16 _x6 _x1 _x17 _x14 _x15 _x11 _x10 _x19 _x26 _x29
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : ¬ p true 1 2 := fun t => c349 h _x26 h5 _x29 t h1 h7
  have h9 : ¬ p true 2 3 := fun t => c277 h _x26 h0 _x29 t h1 h7
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h8)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  exact c746 h _x11 h10 h11 _x17 _x19 h3
theorem c9122 (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 3 6 := fun t => c283 h _x26 h2 _x29 t h1 h0
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 3 4 := fun t => c9121 h t _x6 _x1 _x17 _x14 _x15 _x11 _x10 _x19 _x26 _x29
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c39 h _x26 h2 _x29 h8 t h0
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p false 2 3 := fun t => c854 h _x11 _x10 _x17 t h10 h6
  have h12 : ¬ p false 1 2 := fun t => c762 h _x10 t h10 h6 h4 _x17
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h h12 t)
  have h15 : ¬ p true 1 4 := fun t => c51 h _x26 h2 t h8 h13 h0
  have h16 : ¬ p true 0 4 := fun t => c139 h _x26 t h8 _x29 h14 h0
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  exact c590 h _x6 h18 h17 _x10 _x17 h4
theorem c9123 (_x4 : p false 0 4) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p true 3 6 := fun t => c283 h _x26 h4 _x29 t h3 h2
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 1 2 := fun t => c762 h _x10 t _x13 h1 h6 _x17
  have h8 : ¬ p false 0 6 := fun t => c9122 h t _x1 _x17 _x14 _x15 _x11 _x10 _x19 _x26 _x29
  have h9 : ¬ p false 0 3 := fun t => c572 h _x4 t _x17 _x10 _x11 h1
  have h10 : ¬ p false 0 5 := fun t => c600 h t _x4 _x16 h6 _x11 _x10
  exact c8876 h _x15 h10 h7 _x1 _x14 h9 _x13 h8 _x10 _x19 _x26 _x29
theorem c9124 (_x13 : p false 2 4) (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c9122 h t _x1 _x17 _x14 _x15 _x11 _x10 _x19 _x26 _x29
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 3 6 := fun t => c283 h _x26 h3 _x29 t h2 h1
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 2 3 := fun t => c854 h _x11 _x10 _x17 t _x13 h7
  have h9 : ¬ p false 1 2 := fun t => c762 h _x10 t _x13 h7 h5 _x17
  have h10 : ¬ p false 0 4 := fun t => c9123 h t _x13 _x16 _x1 _x17 _x14 _x15 _x11 _x10 _x19 _x26 _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c919 h _x1 h10 t h0 h9 h8 _x14 _x15)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c8909 h h9 h10 _x1 _x14 t h5 _x11 _x15 h0 _x10 _x19)
  exact c568 h h11 h12 _x16 h7 _x11 _x10
theorem c9125 (_x4 : p false 0 4) (_x13 : ¬ p false 2 4) (_x16 : p false 3 4) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c572 h _x4 t _x17 _x10 _x11 _x20
  have h1 : ¬ p false 0 5 := fun t => c600 h t _x4 _x16 _x18 _x11 _x10
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c922 h _x1 h0 h1 _x6 t _x13 _x14 _x15)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c923 h _x1 h0 h1 _x6 t _x13 _x14 _x15)
  exact c750 h _x10 h3 h2 _x18 _x20 _x19
theorem c9126 (_x7 : ¬ p false 1 2) (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x16 : p false 3 4) (_x6 : ¬ p false 0 6) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x20 : p false 4 6) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c928 h _x1 t _x4 _x6 _x7 _x13 _x14 _x15)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c918 h _x1 _x4 t _x6 _x7 _x13 _x14 _x15)
  exact c568 h h1 h0 _x16 _x20 _x11 _x10
theorem c9127 (_x13 : ¬ p false 2 4) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x19 : p false 4 5) : False := by
  have h0 : ¬ p false 0 4 := fun t => c9125 h t _x13 _x16 _x6 _x18 _x1 _x17 _x14 _x15 _x11 _x10 _x19 _x20
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c9126 h t h0 _x13 _x16 _x6 _x1 _x14 _x15 _x11 _x10 _x20)
  have h2 : ¬ p false 2 3 := fun t => c746 h _x11 h1 t _x17 _x19 _x20
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c917 h _x1 h0 t _x6 h2 _x13 _x14 _x15)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c927 h _x1 t h0 _x6 h2 _x13 _x14 _x15)
  exact c568 h h3 h4 _x16 _x20 _x11 _x10
theorem c9128 (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c9122 h t _x1 _x17 _x14 _x15 _x11 _x10 _x19 _x26 _x29
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 3 6 := fun t => c283 h _x26 h3 _x29 t h2 h1
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 2 4 := fun t => c9124 h t _x16 _x1 _x17 _x14 _x15 _x11 _x10 _x19 _x26 _x29
  exact c9127 h h8 _x16 h7 h0 h5 _x1 _x17 _x14 _x15 _x11 _x10 _x19
theorem c9129 (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p true 3 6 := fun t => c283 h _x26 h4 _x29 t h1 h0
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 0 6 := fun t => c9122 h t _x1 _x17 _x14 _x15 _x11 _x10 _x19 _x26 _x29
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h9 : ¬ p true 3 5 := fun t => c279 h h8 h4 _x29 t h0 h1
  have h10 : ¬ p false 3 4 := fun t => c9128 h t _x1 _x17 _x14 _x15 _x11 _x10 _x19 _x26 _x29
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p true 2 4 := fun t => c39 h _x26 h4 _x29 h11 t h0
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h14 : ¬ p false 2 3 := fun t => c854 h _x11 _x10 _x17 t h13 h3
  have h15 : ¬ p false 1 2 := fun t => c762 h _x10 t h13 h3 h6 _x17
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c7 h h15 t)
  have h18 : ¬ p true 5 6 := fun t => c277 h _x26 h4 _x29 h16 h1 t
  have h19 : ¬ p true 1 4 := fun t => c171 h h8 h4 t h11 h16 h1
  have h20 : ¬ p true 0 4 := fun t => c139 h _x26 t h11 _x29 h17 h0
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  exact c6832 h h11 h4 _x26 h0 h20 h1 h9 h19 _x23 h21 h8 _x29
theorem c9130 (_x18 : p false 3 6) (_x6 : p false 0 6) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x35 : p true 2 5) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 3 4 := fun t => c526 h _x6 _x1 _x10 _x17 t h1
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : ¬ p false 0 4 := fun t => c528 h t _x1 _x10 _x17 _x18 h1
  have h5 : ¬ p false 1 4 := fun t => c518 h _x6 _x1 t _x19 _x17 _x18
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h8 : ¬ p true 1 2 := fun t => c139 h _x26 h6 h3 _x29 t _x35
  have h9 : ¬ p true 2 3 := fun t => c133 h _x26 h6 h7 _x29 t _x35
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h8)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  exact c746 h _x11 h10 h11 _x17 _x19 h1
theorem c9131 (_x42 : p true 5 6) (_x25 : ¬ p true 0 4) (_x22 : ¬ p true 0 1) (_x39 : p true 3 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : ¬ p true 1 2 := fun t => c313 h _x26 h1 t _x29 _x39 _x42
  exact c9110 h _x25 h3 _x42 _x22 _x39 h0 h1 _x31 _x40 h2 _x26
theorem c9132 (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c9118 h t _x14 _x31 _x40 _x26 _x29)
  have h4 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h8 : ¬ p false 2 6 := fun t => c9104 h t _x31 _x40 _x26 _x29
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c9129 h t h3 _x14 h8 h5 h7 h6 h0 _x26 _x29)
  have h10 : ¬ p false 0 3 := fun t => c544 h t h9 h5 h2 h0 h3
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h13 : ¬ p false 3 4 := fun t => c526 h _x6 h9 h6 h3 t h2
  have h14 : ¬ p false 1 3 := fun t => c506 h _x6 h9 t h3 h0 h2
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h16 : ¬ p false 3 6 := fun t => c9130 h t _x6 h9 h3 h11 h5 h6 h0 _x26 _x29
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h18 : ¬ p true 0 1 := fun t => c283 h _x26 t _x29 h17 h12 h11
  have h19 : ¬ p true 0 4 := fun t => c721 h _x26 t h15 h17 h12 h11
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  have h21 : ¬ p true 5 6 := fun t => c9131 h t h19 h18 h17 _x31 _x40 _x26 _x29
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h23 : ¬ p false 2 4 := fun t => c9112 h t h22 h14 h10 h20 h13 h9 _x6 _x14 h8 h5 h6 h0
  have h24 : p false 0 2 := Classical.byContradiction (fun t => c1420 h t h23 _x14 h8 h10 h14 h13 h16)
  have h25 : p false 1 2 := Classical.byContradiction (fun t => c1415 h t h23 _x14 h8 h10 h14 h13 h16)
  exact c434 h _x6 h24 h25 h6 h0 h2
theorem c9133 (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x18 : p false 3 6) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 2 3 := fun t => c854 h _x11 _x10 _x17 t _x13 _x20
  have h1 : ¬ p false 1 2 := fun t => c762 h _x10 t _x13 _x20 _x18 _x17
  exact c914 h _x3 _x4 _x5 _x6 h1 h0 _x14 _x15
theorem c9134 (_x18 : p false 3 6) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c544 h t _x1 _x11 _x20 _x19 _x17
  have h1 : ¬ p false 0 4 := fun t => c528 h t _x1 _x10 _x17 _x18 _x20
  have h2 : ¬ p false 2 4 := fun t => c9133 h t h1 _x18 _x5 _x6 h0 _x17 _x14 _x15 _x11 _x10 _x20
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c912 h h0 h1 _x5 _x6 t h2 _x14 _x15)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c913 h h0 h1 _x5 _x6 t h2 _x14 _x15)
  exact c750 h _x10 h4 h3 _x18 _x20 _x19
theorem c9135 (_x42 : p true 5 6) (_x39 : p true 3 6) (_x14 : ¬ p false 2 5) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c9118 h t _x14 _x31 _x40 _x26 _x29)
  have h1 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 0 6 := fun t => c9132 h t _x14 _x31 _x40 _x26 _x29
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : ¬ p true 1 2 := fun t => c375 h h7 _x26 h8 t _x29 _x39
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h11 : ¬ p false 2 3 := fun t => c746 h h2 h10 t h0 h3 h5
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : ¬ p false 2 6 := fun t => c9104 h t _x31 _x40 _x26 _x29
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : ¬ p true 0 1 := fun t => c283 h _x26 t _x29 _x39 h14 h8
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c9129 h t h0 _x14 h13 h2 h17 h16 h3 _x26 _x29)
  have h19 : ¬ p false 0 3 := fun t => c544 h t h18 h2 h5 h3 h0
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c9110 h t h9 _x42 h15 _x39 h1 h17 _x31 _x40 h4 _x26)
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c6085 h h8 h4 t h1 _x40 h9 _x31 _x42 h21 h12 h7 _x29)
  exact c705 h h21 h20 _x39 _x42 h8 h22
theorem c9136 (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c9132 h t _x14 _x31 _x40 _x26 _x29
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c9118 h t _x14 _x31 _x40 _x26 _x29)
  have h6 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h10 : ¬ p false 2 6 := fun t => c9104 h t _x31 _x40 _x26 _x29
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c9129 h t h5 _x14 h10 h7 h9 h8 h2 _x26 _x29)
  have h12 : ¬ p false 0 3 := fun t => c544 h t h11 h7 h4 h2 h5
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h14 : ¬ p false 0 5 := fun t => c542 h t h11 h7 h4 _x16 h5
  have h15 : ¬ p false 3 6 := fun t => c9134 h t h14 h0 h11 h5 _x14 h10 h7 h8 h2 h4
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : ¬ p true 1 2 := fun t => c375 h h1 _x26 h13 t _x29 h16
  have h18 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h17)
  have h19 : ¬ p false 2 3 := fun t => c746 h h7 h18 t h5 h2 h4
  have h20 : ¬ p true 5 6 := fun t => c9135 h t h16 _x14 _x31 _x40 _x26 _x29
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h22 : ¬ p false 0 4 := fun t => c546 h t h11 h7 h21 h5 _x16
  have h23 : ¬ p false 2 4 := fun t => c754 h h7 h18 t _x16 h5 h21
  exact c912 h h12 h22 h14 h0 h19 h23 _x14 h10
theorem c9137 (_x18 : p false 3 6) (_x37 : p true 3 4) (_x6 : ¬ p false 0 6) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 0 4 := fun t => c528 h t _x1 _x10 _x17 _x18 h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c9134 h _x18 t _x6 _x1 _x17 _x14 _x15 _x11 _x10 _x19 h2)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h6 : ¬ p false 1 4 := fun t => c522 h h4 _x1 t h2 _x18 _x17
  have h7 : ¬ p true 1 2 := fun t => c139 h _x26 h5 _x37 _x29 t h0
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h7)
  have h10 : ¬ p true 2 3 := fun t => c133 h _x26 h5 h8 _x29 t h0
  have h11 : ¬ p false 2 3 := fun t => c746 h _x11 h9 t _x17 _x19 h2
  exact c12 h h11 h10
theorem c9138 (_x14 : ¬ p false 2 5) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 6 := fun t => c9104 h t _x31 _x40 _x26 _x29
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c9118 h t _x14 _x31 _x40 _x26 _x29)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c9129 h t h9 _x14 h0 h3 h4 h5 h6 _x26 _x29)
  have h11 : ¬ p false 0 6 := fun t => c9132 h t _x14 _x31 _x40 _x26 _x29
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h13 : ¬ p false 3 4 := fun t => c9136 h t _x14 _x31 _x40 _x26 _x29
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : ¬ p false 3 6 := fun t => c9137 h t h14 h11 h10 h9 _x14 h0 h3 h5 h6 _x26 _x29
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : ¬ p true 0 1 := fun t => c283 h _x26 t _x29 h16 h1 h8
  have h18 : ¬ p true 1 2 := fun t => c375 h h12 _x26 h8 t _x29 h16
  have h19 : ¬ p true 0 4 := fun t => c721 h _x26 t h14 h16 h1 h8
  have h20 : ¬ p true 2 4 := fun t => c733 h h12 _x26 h8 t h14 h16
  exact c1299 h h17 h18 _x31 h2 h19 h20 _x40 h7
theorem c9139 (_x18 : p false 3 6) (_x16 : p false 3 4) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x11 : p false 1 6) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : ¬ p false 0 3 := fun t => c566 h h0 t _x16 _x19 _x10 _x11
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p false 1 2 := fun t => c770 h _x11 t _x14 _x19 _x16 _x18
  have h5 : ¬ p false 2 4 := fun t => c852 h _x11 _x10 _x14 t _x16 _x18
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h4 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h8 : ¬ p true 0 6 := fun t => c379 h t _x26 h3 _x29 h6 _x36
  have h9 : ¬ p true 3 4 := fun t => c27 h _x26 _x22 h6 h7 t h3
  have h10 : ¬ p true 1 4 := fun t => c91 h _x26 _x23 h7 t _x29 h3
  exact c5225 h _x18 h7 _x36 h2 _x10 h8 h0 h9 h10 h6 _x29 _x23 h3
theorem c9140 (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x17 : ¬ p false 3 5) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h2 : ¬ p false 2 6 := fun t => c9104 h t _x31 _x40 _x26 _x29
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p true 5 6 := fun t => c281 h h1 h4 _x29 h0 t h3
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 h1
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c9138 h t _x31 _x40 _x26 _x29)
  have h10 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h14 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h16 : ¬ p false 3 6 := fun t => c9139 h t _x16 h4 _x17 h9 h3 h11 h1 h12 h13 _x26 _x29
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h18 : ¬ p true 1 2 := fun t => c271 h _x26 h4 t h3 h17 h0
  have h19 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h18)
  have h20 : ¬ p false 0 2 := fun t => c434 h h8 t h19 h12 h13 h15
  have h21 : ¬ p false 0 4 := fun t => c484 h h8 t h13 h9 h19 h11
  have h22 : ¬ p false 1 3 := fun t => c776 h t h19 h9 h6 h15 _x16
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c984 h _x1 h20 h21 t h22 h7 _x17 h16)
  have h24 : ¬ p false 1 4 := fun t => c494 h h8 h23 h9 h19 t h15
  exact c7935 h h14 _x40 h1 h23 h17 _x29 h24 _x17
theorem c9141 (_x28 : p true 1 2) (_x1 : ¬ p false 0 1) (_x17 : ¬ p false 3 5) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 4 := fun t => c9140 h t _x1 _x17 _x31 _x40 _x26 _x29
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h4 : ¬ p false 2 6 := fun t => c9104 h t _x31 _x40 _x26 _x29
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 5 6 := fun t => c281 h h3 h6 _x29 h2 t h5
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p false 2 3 := fun t => c5792 h t _x29 h2 h3
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c9138 h t _x31 _x40 _x26 _x29)
  have h12 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h15 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h18 : ¬ p true 0 6 := fun t => c379 h t _x26 h2 _x29 _x28 h5
  have h19 : ¬ p true 3 6 := fun t => c271 h _x26 h6 _x28 h5 t h2
  have h20 : ¬ p true 1 4 := fun t => c75 h _x26 h3 _x28 t h1 h2
  have h21 : ¬ p true 2 4 := fun t => c27 h _x26 h6 _x28 t h1 h2
  have h22 : ¬ p false 0 2 := fun t => c450 h h10 t h11 h14 h17 h16
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c1854 h t h20 h21 _x40 h18 h12 h19 h7)
  have h24 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  have h25 : ¬ p false 0 4 := fun t => c5827 h t h10 h11 h24 h13 h23 h1 _x29 h3 h2
  have h26 : p false 0 5 := Classical.byContradiction (fun t => c8442 h h0 h22 t h17 h11 h25 _x1 h9 _x17 h8 h24)
  exact c496 h h10 h26 h11 h24 h17 h13
theorem c9142 (_x5 : p false 0 5) (_x7 : p false 1 2) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x10 : p false 1 5) (_x20 : p false 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : ¬ p false 1 4 := fun t => c494 h h0 _x5 _x14 _x7 t _x20
  have h2 : ¬ p false 2 4 := fun t => c490 h h0 _x5 _x10 _x7 t _x20
  exact c7543 h h2 _x29 h1 _x17
theorem c9143 (_x1 : ¬ p false 0 1) (_x17 : ¬ p false 3 5) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 h0
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c9138 h t _x31 _x40 _x26 _x29)
  have h5 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 3 4 := fun t => c9140 h t _x1 _x17 _x31 _x40 _x26 _x29
  have h12 : ¬ p true 1 2 := fun t => c9141 h t _x1 _x17 _x31 _x40 _x26 _x29
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h12)
  have h14 : ¬ p false 0 2 := fun t => c434 h h3 t h13 h7 h8 h10
  have h15 : ¬ p false 0 4 := fun t => c484 h h3 t h8 h4 h13 h6
  have h16 : ¬ p false 0 5 := fun t => c9142 h t h13 _x17 h4 h7 h10 _x29
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c9057 h _x17 h11 h16 h14 h15 t _x1 h0 _x29)
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c986 h _x1 h14 h15 h16 t h2 h11 _x17)
  exact c772 h h18 h13 h4 h8 h10 h17
theorem c9144 (_x16 : p false 3 4) (_x13 : ¬ p false 2 4) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x17 : ¬ p false 3 5) (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : ¬ p true 0 4 := fun t => c135 h _x26 t h2 h1 _x29 h0
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : ¬ p false 0 3 := fun t => c566 h h5 t _x16 _x19 _x10 _x11
  have h8 : ¬ p false 3 6 := fun t => c530 h h5 _x1 _x10 _x19 _x16 t
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c1429 h _x2 _x7 _x13 _x15 h7 t _x17 h8)
  have h11 : ¬ p true 5 6 := fun t => c349 h _x26 h9 _x29 h1 h6 t
  have h12 : ¬ p false 5 6 := fun t => c594 h h5 h4 _x16 h10 _x10 t
  exact c21 h h12 h11
theorem c9145 (_x18 : p false 3 6) (_x16 : ¬ p false 3 4) (_x4 : p false 0 4) (_x13 : ¬ p false 2 4) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) (_x15 : ¬ p false 2 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c532 h t _x1 _x10 _x19 _x20 _x18
  have h1 : ¬ p false 1 3 := fun t => c602 h _x6 _x4 _x19 _x10 t _x18
  exact c1431 h _x2 _x7 _x13 _x15 h0 h1 _x16 _x17
theorem c9146 (_x16 : ¬ p false 3 4) (_x4 : p false 0 4) (_x20 : p false 4 6) (_x13 : ¬ p false 2 4) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) (_x15 : ¬ p false 2 6) (_x10 : p false 1 5) (_x19 : p false 4 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c9145 h t _x16 _x4 _x13 _x7 _x2 _x1 _x6 _x17 _x15 _x10 _x19 _x20
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c1428 h _x2 _x7 _x13 _x15 t _x16 _x17 h0)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c1427 h _x2 _x7 _x13 _x15 t _x16 _x17 h0)
  exact c554 h _x6 h1 h2 _x10 _x19 _x20
theorem c9147 (_x17 : ¬ p false 3 5) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c9138 h t _x31 _x40 _x26 _x29)
  have h1 : ¬ p false 2 6 := fun t => c9104 h t _x31 _x40 _x26 _x29
  have h2 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c9143 h t _x17 _x31 _x40 _x26 _x29)
  have h11 : ¬ p false 0 2 := fun t => c424 h t h10 h3 h7 h5 h0
  have h12 : ¬ p false 1 2 := fun t => c386 h h9 h10 t h0 h5 h7
  have h13 : ¬ p false 2 4 := fun t => c406 h h9 h10 h4 h0 t h7
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h h12 t)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h16 : ¬ p true 0 4 := fun t => c135 h _x26 t h15 h14 _x29 h8
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h18 : ¬ p false 3 4 := fun t => c9144 h t h13 h12 h11 h10 _x17 h1 h3 h4 h5 _x26 _x29
  exact c9146 h h18 h17 h7 h13 h12 h11 h10 h9 _x17 h1 h4 h5
theorem c9148 (_x18 : p false 3 6) (_x16 : p false 3 4) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c9147 h t _x31 _x40 _x26 _x29)
  have h1 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c9138 h t _x31 _x40 _x26 _x29)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 1 2 := fun t => c766 h h2 t h3 h0 _x16 h5
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h9 : ¬ p false 0 4 := fun t => c598 h _x6 t _x16 h0 h8 h2
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p false 2 3 := fun t => c850 h h2 h8 h3 t _x16 h5
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h14 : ¬ p false 0 3 := fun t => c566 h _x6 t _x16 h13 h8 h2
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h16 : ¬ p false 2 6 := fun t => c9104 h t _x31 _x40 _x26 _x29
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : ¬ p false 2 4 := fun t => c852 h h2 h8 h3 t _x16 _x18
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c935 h _x1 h14 h9 t h6 h11 h18 h16)
  have h21 : ¬ p true 3 5 := fun t => c135 h _x26 h10 h19 h7 _x29 t
  have h22 : ¬ p true 3 6 := fun t => c163 h h10 h15 _x29 t h17 h19
  have h23 : ¬ p false 1 4 := fun t => c612 h _x6 h20 h8 t _x16 _x18
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h23 t)
  have h25 : ¬ p true 2 5 := fun t => c133 h _x26 h10 h24 _x29 h12 t
  exact c9074 h h22 h21 h24 h12 h10 h25 h1 _x31 _x40 h4 _x29
theorem c9149 (_x16 : p false 3 4) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c9147 h t _x31 _x40 _x26 _x29)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c9138 h t _x31 _x40 _x26 _x29)
  have h3 : ¬ p false 2 6 := fun t => c9104 h t _x31 _x40 _x26 _x29
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 2 3 := fun t => c850 h h6 h7 h2 t _x16 h10
  have h12 : ¬ p false 0 4 := fun t => c598 h _x6 t _x16 h1 h7 h6
  have h13 : ¬ p false 0 3 := fun t => c566 h _x6 t _x16 h8 h7 h6
  have h14 : ¬ p false 1 2 := fun t => c766 h h6 t h2 h1 _x16 h10
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c7 h h14 t)
  have h19 : ¬ p true 5 6 := fun t => c277 h _x26 h0 _x29 h15 h4 t
  have h20 : ¬ p false 3 6 := fun t => c9148 h t _x16 _x6 _x1 _x31 _x40 _x26 _x29
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h22 : ¬ p true 3 5 := fun t => c271 h _x26 h0 h18 h4 h21 t
  have h23 : ¬ p true 1 4 := fun t => c249 h h16 h17 h21 h4 h18 t
  have h24 : ¬ p true 2 4 := fun t => c163 h h16 h0 _x29 h21 h4 t
  have h25 : ¬ p true 3 4 := fun t => c151 h h16 h0 h18 h4 h21 t
  have h26 : ¬ p true 2 5 := fun t => c283 h _x26 h0 _x29 h21 h4 t
  exact c1787 h h23 h24 h25 h9 _x31 h26 h22 h19
theorem c9150 (_x4 : p false 0 4) (_x28 : p true 1 2) (_x18 : p false 3 6) (_x37 : p true 3 4) (_x6 : p false 0 6) (_x22 : p true 0 1) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c9147 h t _x31 _x40 _x26 _x29)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c9138 h t _x31 _x40 _x26 _x29)
  have h2 : ¬ p false 2 6 := fun t => c9104 h t _x31 _x40 _x26 _x29
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : ¬ p false 2 4 := fun t => c478 h _x6 _x4 t h1 h7 h5
  have h10 : ¬ p false 1 4 := fun t => c590 h _x6 _x4 t h7 h0 _x18
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h13 : ¬ p true 3 5 := fun t => c27 h _x26 _x22 _x28 h11 _x37 t
  have h14 : ¬ p true 2 5 := fun t => c39 h _x26 _x22 _x29 _x37 h11 t
  have h15 : ¬ p true 0 6 := fun t => c159 h t _x22 _x29 _x37 h11 h3
  have h16 : ¬ p true 3 6 := fun t => c173 h h6 _x22 h12 _x37 t h3
  exact c1889 h _x31 h14 h13 _x40 h15 h4 h16 h8
theorem c9151 (_x28 : p true 1 2) (_x18 : p false 3 6) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 4 := fun t => c9149 h t _x6 _x1 _x31 _x40 _x26 _x29
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c9147 h t _x31 _x40 _x26 _x29)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c9138 h t _x31 _x40 _x26 _x29)
  have h5 : ¬ p false 2 6 := fun t => c9104 h t _x31 _x40 _x26 _x29
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h12 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h13 : ¬ p false 0 4 := fun t => c9150 h t _x28 _x18 h1 _x6 h2 _x31 _x40 _x26 _x29
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p true 3 5 := fun t => c9077 h t h13 h0 h3 _x6 _x28 _x1 h4 h8 h9 h10 h11 _x26 _x29
  have h16 : ¬ p true 2 5 := fun t => c139 h _x26 h14 h1 _x29 _x28 t
  have h17 : ¬ p true 3 6 := fun t => c151 h h14 h2 _x28 h6 t h1
  exact c9078 h h17 h15 h14 h1 h16 _x28 h7 _x31 _x40 h12 _x29
theorem c9152 (_x18 : p false 3 6) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 4 := fun t => c9149 h t _x6 _x1 _x31 _x40 _x26 _x29
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c9147 h t _x31 _x40 _x26 _x29)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c9138 h t _x31 _x40 _x26 _x29)
  have h5 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p true 1 2 := fun t => c9151 h t _x18 _x6 _x1 _x31 _x40 _x26 _x29
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h12)
  have h14 : ¬ p false 0 4 := fun t => c484 h _x6 t h9 h4 h13 h6
  have h15 : ¬ p false 2 4 := fun t => c762 h h8 h13 t h11 _x18 h3
  have h16 : ¬ p true 3 5 := fun t => c9089 h _x18 t h3 h13 h4 h7 h8 _x26 _x29
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c9091 h _x18 h16 h3 t h17 h13 h2 h4 h5 h7 _x31 _x40 h10 _x29)
  exact c39 h _x26 h2 _x29 h1 h18 h19
theorem c9153 (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x2 : ¬ p false 0 2) (_x18 : ¬ p false 3 6) (_x16 : ¬ p false 3 4) (_x6 : p false 0 6) (_x22 : p true 0 1) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x19 : p false 4 5) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 0 4 := fun t => c151 h t _x22 h3 h2 h0 h1
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : ¬ p false 2 4 := fun t => c478 h _x6 h5 t _x14 _x10 _x11
  have h7 : ¬ p false 1 3 := fun t => c604 h _x6 h5 _x19 _x17 t _x11
  exact c1430 h _x2 _x7 h6 _x15 _x3 h7 _x16 _x18
theorem c9154 (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c9147 h t _x31 _x40 _x26 _x29)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c9138 h t _x31 _x40 _x26 _x29)
  have h3 : ¬ p false 2 6 := fun t => c9104 h t _x31 _x40 _x26 _x29
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 3 4 := fun t => c9149 h t _x6 _x1 _x31 _x40 _x26 _x29
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p false 3 6 := fun t => c9152 h t _x6 _x1 _x31 _x40 _x26 _x29
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 1 4 := fun t => c173 h h7 h0 t h13 h15 h4
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h18 : ¬ p false 0 2 := fun t => c450 h _x6 t h2 h8 h17 h11
  have h19 : ¬ p false 0 3 := fun t => c570 h _x6 t h1 h8 h17 h11
  have h20 : p false 1 2 := Classical.byContradiction (fun t => c9153 h t h19 h18 h14 h12 _x6 h0 h1 h2 h3 h6 h8 h9)
  have h21 : ¬ p false 0 4 := fun t => c484 h _x6 t h9 h2 h20 h6
  have h22 : ¬ p false 2 3 := fun t => c746 h h6 h20 t h1 h9 h11
  have h23 : ¬ p false 0 5 := fun t => c494 h _x6 t h2 h20 h17 h11
  have h24 : p true 0 4 := Classical.byContradiction (fun t => c4 h h21 t)
  have h25 : p false 1 3 := Classical.byContradiction (fun t => c985 h _x1 h18 h21 h23 t h22 h12 h14)
  have h26 : ¬ p true 2 4 := fun t => c163 h h24 h0 _x29 h15 h4 t
  have h27 : ¬ p false 2 4 := fun t => c810 h h6 h25 h1 h2 t h11
  exact c13 h h27 h26
theorem c9155 (_x4 : p false 0 4) (_x13 : ¬ p false 2 4) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x16 : p false 3 4) (_x6 : ¬ p false 0 6) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c572 h _x4 t _x17 _x10 _x11 _x20
  have h1 : ¬ p false 0 5 := fun t => c600 h t _x4 _x16 _x18 _x11 _x10
  exact c925 h _x1 h0 h1 _x6 _x7 _x12 _x13 _x15
theorem c9156 (_x13 : ¬ p false 2 4) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x16 : p false 3 4) (_x6 : ¬ p false 0 6) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x10 : p false 1 5) : False := by
  have h0 : ¬ p false 0 4 := fun t => c9155 h t _x13 _x18 _x7 _x12 _x16 _x6 _x1 _x17 _x15 _x11 _x10 _x20
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c930 h _x1 t h0 _x6 _x7 _x12 _x13 _x15)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c920 h _x1 h0 t _x6 _x7 _x12 _x13 _x15)
  exact c568 h h2 h1 _x16 _x20 _x11 _x10
theorem c9157 (_x18 : p false 3 6) (_x16 : p false 3 4) (_x6 : ¬ p false 0 6) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 2 := fun t => c766 h _x11 t _x14 _x17 _x16 _x20
  have h1 : ¬ p false 2 3 := fun t => c850 h _x11 _x10 _x14 t _x16 _x20
  have h2 : ¬ p false 2 4 := fun t => c852 h _x11 _x10 _x14 t _x16 _x18
  exact c9156 h h2 _x18 _x20 h0 h1 _x16 _x6 _x1 _x17 _x15 _x11 _x10
theorem c9158 (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) (_x22 : p true 0 1) (_x36 : p true 2 6) (_x23 : p true 0 2) (_x31 : ¬ p true 1 5) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c6830 h _x35 _x25 _x36 _x38 _x22 t _x23 _x42 _x27 _x29)
  have h1 : ¬ p true 2 4 := fun t => c211 h _x27 _x23 t h0 _x29 _x39
  have h2 : ¬ p true 3 4 := fun t => c173 h _x23 _x22 h0 t _x39 _x36
  exact c1792 h _x25 h1 h2 _x41 _x31 _x35 _x38 _x42
theorem c9159 (_x16 : p false 3 4) (_x6 : ¬ p false 0 6) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x23 : p true 0 2) (_x31 : ¬ p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 2 3 := fun t => c850 h _x11 h3 _x14 t _x16 h5
  have h7 : ¬ p false 1 2 := fun t => c766 h _x11 t _x14 _x17 _x16 h5
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h7 t)
  have h10 : ¬ p true 5 6 := fun t => c277 h _x26 h1 _x29 h8 h2 t
  have h11 : ¬ p true 3 5 := fun t => c379 h h0 _x26 t _x29 h9 h2
  have h12 : ¬ p false 3 6 := fun t => c9157 h t _x16 _x6 _x1 _x17 _x14 _x15 _x11 h3 h5
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p true 2 5 := fun t => c283 h _x26 h1 _x29 h13 h2 t
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c9158 h t h14 h13 h11 h10 h0 h1 h2 _x23 _x31 h4 _x29)
  have h16 : ¬ p true 3 4 := fun t => c151 h h15 h1 h9 h2 h13 t
  have h17 : ¬ p true 2 4 := fun t => c163 h h15 h1 _x29 h13 h2 t
  have h18 : ¬ p true 1 4 := fun t => c223 h h15 _x23 h2 h13 _x29 t
  exact c1787 h h18 h17 h16 h4 _x31 h14 h11 h10
theorem c9160 (_x1 : ¬ p false 0 1) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c9147 h t _x31 _x40 _x26 _x29)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c9138 h t _x31 _x40 _x26 _x29)
  have h2 : ¬ p false 2 6 := fun t => c9104 h t _x31 _x40 _x26 _x29
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p false 0 6 := fun t => c9154 h t _x1 _x31 _x40 _x26 _x29
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h13 : ¬ p false 3 4 := fun t => c9159 h t h11 _x1 h0 h1 h2 h5 h6 _x31 _x26 _x29
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : ¬ p true 2 4 := fun t => c159 h h12 h10 _x29 h14 t h3
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h17 : ¬ p false 1 3 := fun t => c810 h h5 t h0 h1 h16 h9
  have h18 : ¬ p false 2 3 := fun t => c854 h h5 h7 h0 t h16 h9
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h20 : ¬ p true 5 6 := fun t => c277 h _x26 h10 _x29 h19 h3 t
  have h21 : ¬ p true 1 4 := fun t => c171 h h12 h10 t h14 h19 h3
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h24 : ¬ p false 3 6 := fun t => c830 h h5 h23 h16 h1 h0 t
  have h25 : p true 3 6 := Classical.byContradiction (fun t => c18 h h24 t)
  have h26 : ¬ p true 2 5 := fun t => c283 h _x26 h10 _x29 h25 h3 t
  have h27 : ¬ p true 1 2 := fun t => c8886 h t h21 h26 h20 h3 h15 h12 _x31 _x26 _x29
  have h28 : ¬ p false 0 2 := fun t => c8887 h h21 h26 h20 h23 h3 _x1 h15 h11 t _x31 _x26 _x29
  have h29 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h27)
  have h30 : p false 0 4 := Classical.byContradiction (fun t => c980 h _x1 h28 t h11 h17 h18 h13 h24)
  have h31 : p false 0 5 := Classical.byContradiction (fun t => c975 h _x1 h28 t h11 h17 h18 h13 h24)
  exact c476 h h31 h30 h16 h29 h5 h22
theorem c9161 (_x6 : p false 0 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c9147 h t _x31 _x40 _x26 _x29)
  have h4 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c9160 h t _x31 _x40 _x26 _x29)
  have h7 : ¬ p false 0 3 := fun t => c544 h t h6 h5 h2 h0 h3
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c9138 h t _x31 _x40 _x26 _x29)
  have h10 : ¬ p false 0 2 := fun t => c424 h t h6 h5 h2 h0 h9
  have h11 : ¬ p false 2 6 := fun t => c9104 h t _x31 _x40 _x26 _x29
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h14 : ¬ p false 1 2 := fun t => c386 h _x6 h6 t h9 h0 h2
  have h15 : ¬ p false 2 4 := fun t => c406 h _x6 h6 h13 h9 t h2
  have h16 : ¬ p false 3 4 := fun t => c526 h _x6 h6 h13 h3 t h2
  have h17 : ¬ p false 1 3 := fun t => c506 h _x6 h6 t h3 h0 h2
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c7 h h14 t)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c1430 h h10 h14 h15 h11 h7 h17 h16 t)
  have h21 : ¬ p false 0 4 := fun t => c528 h t h6 h13 h3 h20 h2
  have h22 : ¬ p false 2 3 := fun t => c286 h _x6 h6 h13 h9 t h20
  have h23 : ¬ p false 1 4 := fun t => c518 h _x6 h6 t h0 h3 h20
  have h24 : ¬ p true 2 5 := fun t => c9130 h h20 _x6 h6 h3 t h5 h13 h0 _x26 _x29
  have h25 : p true 0 4 := Classical.byContradiction (fun t => c4 h h21 t)
  have h26 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h27 : p true 1 4 := Classical.byContradiction (fun t => c9 h h23 t)
  have h28 : ¬ p true 3 5 := fun t => c135 h _x26 h25 h19 h18 _x29 t
  have h29 : p true 3 6 := Classical.byContradiction (fun t => c9074 h t h28 h27 h26 h25 h24 h4 _x31 _x40 h1 _x29)
  exact c249 h h25 h8 h29 h12 h18 h27
theorem c9162 (_x16 : p false 3 4) (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x31 : ¬ p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 2 3 := fun t => c850 h _x11 h3 _x14 t _x16 h5
  have h7 : ¬ p false 0 5 := fun t => c542 h t _x1 _x11 h5 _x16 _x17
  have h8 : ¬ p false 1 2 := fun t => c766 h _x11 t _x14 _x17 _x16 h5
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h11 : ¬ p true 5 6 := fun t => c349 h _x26 h1 _x29 h10 h2 t
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c546 h t _x1 _x11 h12 _x17 _x16
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c915 h _x3 h13 h7 _x6 h8 h6 t _x15)
  have h16 : ¬ p true 1 4 := fun t => c253 h h0 h14 t _x29 h9 h2
  have h17 : ¬ p false 3 6 := fun t => c852 h _x11 h3 _x14 h15 _x16 t
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : ¬ p true 2 5 := fun t => c375 h h0 _x26 t h10 _x29 h18
  have h20 : ¬ p true 2 4 := fun t => c255 h h0 h14 t h10 _x29 h18
  exact c8886 h h10 h16 h19 h11 h2 h20 h0 _x31 _x26 _x29
theorem c9163 (_x18 : p false 3 6) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c528 h t _x1 _x10 _x17 _x18 _x20
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : ¬ p true 1 2 := fun t => c259 h _x27 h1 _x37 _x29 t _x36
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : ¬ p false 2 3 := fun t => c746 h _x11 h3 t _x17 _x19 _x20
  have h5 : ¬ p false 1 4 := fun t => c768 h t h3 _x14 _x17 _x18 _x20
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  exact c253 h _x27 h1 h7 _x29 h6 _x36
theorem c9164 (_x7 : ¬ p false 1 2) (_x18 : ¬ p false 3 6) (_x16 : ¬ p false 3 4) (_x27 : p true 0 6) (_x3 : ¬ p false 0 3) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 5 6 := fun t => c349 h _x26 h1 _x29 h5 h2 t
  have h7 : ¬ p true 0 4 := fun t => c259 h _x27 t h0 _x29 h5 h2
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h10 : ¬ p false 2 4 := fun t => c426 h h9 _x1 _x11 h8 _x14 t
  have h11 : ¬ p false 1 3 := fun t => c508 h h9 _x1 t _x17 h8 h4
  exact c1430 h _x2 _x7 h10 _x15 _x3 h11 _x16 _x18
theorem c9165 (_x42 : p true 5 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c9147 h t _x31 _x40 _x26 _x29)
  have h1 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 2 6 := fun t => c9104 h t _x31 _x40 _x26 _x29
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c9138 h t _x31 _x40 _x26 _x29)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c9160 h t _x31 _x40 _x26 _x29)
  have h9 : ¬ p false 0 2 := fun t => c424 h t h8 h2 h5 h3 h7
  have h10 : ¬ p false 0 3 := fun t => c544 h t h8 h2 h5 h3 h0
  have h11 : ¬ p false 0 6 := fun t => c9161 h t _x31 _x40 _x26 _x29
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h13 : ¬ p false 3 4 := fun t => c9162 h t h11 h10 h8 h0 h7 h6 h2 _x31 _x26 _x29
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h17 : ¬ p false 3 6 := fun t => c9163 h t h16 h12 h8 h0 h7 h15 h2 h14 h3 h5 _x29
  have h18 : p false 1 2 := Classical.byContradiction (fun t => c9164 h t h17 h13 h12 h10 h9 h8 h0 h7 h6 h2 _x26 _x29)
  have h19 : ¬ p false 2 3 := fun t => c746 h h2 h18 t h0 h3 h5
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h22 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h23 : ¬ p true 1 2 := fun t => c313 h _x26 h22 t _x29 h21 _x42
  have h24 : ¬ p true 0 1 := fun t => c277 h _x26 t _x29 h20 h15 _x42
  have h25 : p true 0 4 := Classical.byContradiction (fun t => c9110 h t h23 _x42 h24 h21 h1 h22 _x31 _x40 h4 _x26)
  exact c717 h _x26 h25 h16 h20 h15 _x42
theorem c9166 (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x12 : ¬ p false 2 3) (_x18 : ¬ p false 3 6) (_x16 : ¬ p false 3 4) (_x6 : ¬ p false 0 6) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x11 : p false 1 6) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c810 h _x11 t _x17 _x14 _x13 _x20
  have h1 : ¬ p false 0 5 := fun t => c422 h t _x1 _x11 _x20 _x13 _x14
  exact c965 h _x2 _x4 h1 _x6 h0 _x12 _x16 _x18
theorem c9167 (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h5 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : ¬ p false 2 6 := fun t => c9104 h t _x31 _x40 _x26 _x29
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c9138 h t _x31 _x40 _x26 _x29)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c9147 h t _x31 _x40 _x26 _x29)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c9160 h t _x31 _x40 _x26 _x29)
  have h12 : ¬ p false 0 2 := fun t => c424 h t h11 h6 h2 h0 h9
  have h13 : ¬ p false 0 3 := fun t => c544 h t h11 h6 h2 h0 h10
  have h14 : ¬ p false 0 6 := fun t => c9161 h t _x31 _x40 _x26 _x29
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h16 : ¬ p false 3 4 := fun t => c9162 h t h14 h13 h11 h10 h9 h7 h6 _x31 _x26 _x29
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p false 3 6 := fun t => c9163 h t h17 h15 h11 h10 h9 h8 h6 h3 h0 h2 _x29
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h20 : p false 1 2 := Classical.byContradiction (fun t => c9164 h t h18 h16 h15 h13 h12 h11 h10 h9 h7 h6 _x26 _x29)
  have h21 : ¬ p false 2 3 := fun t => c746 h h6 h20 t h10 h0 h2
  have h22 : ¬ p true 5 6 := fun t => c9165 h t _x31 _x40 _x26 _x29
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h22)
  have h24 : ¬ p false 0 4 := fun t => c388 h t h11 h20 h9 h23 h2
  have h25 : p true 0 4 := Classical.byContradiction (fun t => c4 h h24 t)
  have h26 : ¬ p true 1 2 := fun t => c259 h h15 h25 h17 _x29 t h8
  have h27 : ¬ p true 2 5 := fun t => c721 h _x26 h25 h17 h19 h8 t
  have h28 : ¬ p true 1 4 := fun t => c223 h h25 h4 h8 h19 _x29 t
  have h29 : ¬ p false 2 4 := fun t => c9166 h t h24 h21 h18 h16 h14 h12 h11 h10 h9 h6 h2
  have h30 : p true 2 4 := Classical.byContradiction (fun t => c13 h h29 t)
  have h31 : ¬ p true 3 5 := fun t => c737 h h15 _x26 t h17 h30 h8
  have h32 : ¬ p true 0 1 := fun t => c159 h h15 t _x29 h17 h30 h8
  exact c1347 h h32 h26 h28 h5 h27 h31 _x40 h22
theorem c9168 (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x32 : p true 1 6) (_x38 : p true 3 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c365 h t _x24 _x38 _x35 _x28 _x32
  have h1 : ¬ p true 3 6 := fun t => c367 h _x26 _x24 t _x32 _x28 _x35
  have h2 : ¬ p true 2 6 := fun t => c353 h _x26 _x24 _x29 _x32 t _x35
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c5134 h _x32 _x40 _x24 _x25 h0 _x37 t _x26 _x28 _x29 _x23 _x38)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c1848 h _x25 t _x37 _x40 h0 h2 h1 _x42)
  exact c111 h _x26 _x24 _x29 h4 h3 _x35
theorem c9169 (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x32 : p true 1 6) (_x38 : p true 3 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c365 h t _x24 _x38 _x35 _x28 _x32
  have h1 : ¬ p true 3 6 := fun t => c367 h _x26 _x24 t _x32 _x28 _x35
  have h2 : ¬ p true 2 6 := fun t => c353 h _x26 _x24 _x29 _x32 t _x35
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c9168 h t _x25 _x42 _x23 _x24 _x32 _x38 _x28 _x35 _x40 _x26 _x29)
  have h5 : ¬ p true 2 4 := fun t => c95 h _x26 _x23 t h4 _x29 h3
  have h6 : ¬ p true 1 4 := fun t => c53 h _x23 _x22 t h4 _x38 _x35
  exact c1853 h _x25 h6 h5 _x40 h0 h2 h1 _x42
theorem c9170 (_x4 : p false 0 4) (_x18 : p false 3 6) (_x11 : ¬ p false 1 6) (_x16 : p false 3 4) (_x17 : ¬ p false 3 5) (_x7 : ¬ p false 1 2) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h0 _x29 t _x17)
  have h2 : ¬ p false 0 5 := fun t => c612 h _x6 t _x10 h1 _x16 _x18
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : ¬ p false 1 3 := fun t => c602 h _x6 _x4 h8 _x10 t _x18
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c1330 h _x1 _x7 h9 _x11 h2 _x14 _x17 t)
  have h11 : ¬ p false 0 3 := fun t => c8418 h _x17 h10 h0 t _x16 _x10 _x29
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p true 2 6 := fun t => c353 h _x26 h12 _x29 h3 t h5
  have h14 : ¬ p true 3 6 := fun t => c367 h _x26 h12 t h3 h0 h5
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h16 : ¬ p false 2 3 := fun t => c836 h _x10 h1 _x16 t h15 h10
  have h17 : ¬ p false 0 2 := fun t => c464 h _x4 t h15 h10 _x10 h1
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h19 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h20 : ¬ p true 5 6 := fun t => c325 h _x26 h19 h18 _x29 h3 t
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c9169 h t h20 h19 h12 h3 h4 h0 h5 h6 _x40 _x26 _x29)
  have h22 : ¬ p true 2 4 := fun t => c137 h _x26 h21 t h18 _x29 h7
  have h23 : ¬ p true 3 4 := fun t => c141 h _x26 h21 t h18 h0 h7
  exact c8958 h h23 h4 h5 h20 h22 h13 h14 h3 h19 _x40 _x29
theorem c9171 (_x21 : p false 5 6) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x18 : p false 3 6) (_x32 : p true 1 6) (_x16 : p false 3 4) (_x17 : ¬ p false 3 5) (_x28 : p true 1 2) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 0 3 := fun t => c8418 h _x17 _x21 _x28 t _x16 _x10 _x29
  have h4 : ¬ p false 2 3 := fun t => c828 h _x10 h1 h0 t _x18 _x21
  have h5 : ¬ p false 0 2 := fun t => c442 h _x6 t h0 h1 _x10 _x21
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h9 : ¬ p true 2 6 := fun t => c353 h _x26 h6 _x29 _x32 t _x35
  have h10 : ¬ p true 3 6 := fun t => c367 h _x26 h6 t _x32 _x28 _x35
  have h11 : ¬ p true 5 6 := fun t => c325 h _x26 h8 h7 _x29 _x32 t
  exact c8958 h _x37 h2 _x35 h11 _x34 h9 h10 _x32 h8 _x40 _x29
theorem c9172 (_x18 : p false 3 6) (_x11 : ¬ p false 1 6) (_x16 : p false 3 4) (_x17 : ¬ p false 3 5) (_x7 : ¬ p false 1 2) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h1 _x29 t _x17)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 0 5 := fun t => c612 h _x6 t _x10 h2 _x16 _x18
  have h9 : ¬ p false 0 4 := fun t => c9170 h t _x18 _x11 _x16 _x17 _x7 _x10 _x6 _x14 _x1 _x40 _x26 _x29
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p true 3 4 := fun t => c139 h _x26 h10 t _x29 h1 h4
  have h12 : ¬ p true 2 4 := fun t => c135 h _x26 h10 t h1 _x29 h3
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h14 : ¬ p false 5 6 := fun t => c9171 h t h12 h11 _x18 h0 _x16 _x17 h1 _x10 _x6 h4 _x40 _x26 _x29
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c1330 h _x1 _x7 t _x11 h8 _x14 _x17 h14)
  have h16 : ¬ p false 0 3 := fun t => c554 h _x6 t h15 _x10 h5 h7
  have h17 : ¬ p false 2 6 := fun t => c818 h _x10 h15 _x18 t h13 h5
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  exact c353 h _x26 h18 _x29 h0 h19 h4
theorem c9173 (_x11 : ¬ p false 1 6) (_x16 : p false 3 4) (_x17 : ¬ p false 3 5) (_x7 : ¬ p false 1 2) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h0 _x29 t _x17)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h9 : ¬ p false 3 6 := fun t => c9172 h t _x11 _x16 _x17 _x7 _x10 _x6 _x14 _x1 _x40 _x26 _x29
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 0 2 := fun t => c319 h _x26 t h0 h8 h10 h2
  have h12 : ¬ p true 2 6 := fun t => c283 h _x26 h4 _x29 h10 t h3
  have h13 : ¬ p true 2 3 := fun t => c303 h _x26 h4 h8 h10 t h3
  have h14 : ¬ p true 0 3 := fun t => c367 h _x26 t h10 h8 h0 h3
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h19 : ¬ p false 1 3 := fun t => c202 h _x6 h15 h17 t h1 h7
  exact c6424 h h5 _x7 _x1 h19 h7 _x14 _x11 _x16 h16 h18 h17 h15 _x17
theorem c9174 (_x32 : p true 1 6) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x17 : ¬ p false 3 5) (_x7 : ¬ p false 1 2) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h0 _x29 t _x17)
  have h2 : ¬ p false 0 5 := fun t => c612 h _x6 t _x10 h1 _x16 _x18
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c9173 h t _x16 _x17 _x7 _x10 _x6 _x14 _x1 _x40 _x26 _x29)
  have h5 : ¬ p false 2 3 := fun t => c860 h h4 _x10 h3 _x16 t _x15
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : ¬ p false 0 3 := fun t => c566 h _x6 t _x16 h3 _x10 h4
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p true 5 6 := fun t => c357 h _x26 h8 h6 h0 _x32 t
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 0 2 := fun t => c8866 h h13 h2 _x15 _x16 _x1 h7 _x14 h1 _x7 _x6 t _x10
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c9169 h t h12 h15 h8 _x32 h9 h0 h10 h11 _x40 _x26 _x29)
  have h17 : ¬ p true 3 4 := fun t => c139 h _x26 h16 t _x29 h0 h10
  have h18 : ¬ p true 2 4 := fun t => c135 h _x26 h16 t h0 _x29 h9
  exact c9171 h h13 h18 h17 _x18 _x32 _x16 _x17 h0 _x10 _x6 h10 _x40 _x26 _x29
theorem c9175 (_x39 : p true 3 6) (_x36 : ¬ p true 2 6) (_x23 : p true 0 2) (_x32 : ¬ p true 1 6) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x38 : p true 3 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c267 h t _x22 _x28 _x35 _x38 _x39
  have h1 : ¬ p true 5 6 := fun t => c285 h _x23 _x22 _x29 _x39 t _x35
  exact c9035 h _x36 h1 _x29 _x26 h0 _x33 _x38 _x22 _x28 _x24 _x35 _x32 _x40
theorem c9176 (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x29 : p true 1 3) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x24 : p true 0 3) (_x26 : p true 0 5) (_x28 : p true 1 2) (_x22 : p true 0 1) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c9028 h _x36 t _x29 _x39 _x33 _x38 _x22 _x28 _x24 _x35 _x32 _x40 _x26)
  have h1 : ¬ p true 3 4 := fun t => c139 h _x26 h0 t _x29 _x28 _x35
  have h2 : ¬ p true 2 4 := fun t => c135 h _x26 h0 t _x28 _x29 _x38
  have h3 : ¬ p true 1 4 := fun t => c129 h h0 _x24 _x38 _x35 _x28 t
  exact c9031 h _x36 h2 h3 h1 _x39 _x33 _x38 _x22 _x28 _x32 _x40
theorem c9177 (_x36 : ¬ p true 2 6) (_x23 : p true 0 2) (_x29 : p true 1 3) (_x32 : ¬ p true 1 6) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x38 : p true 3 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 3 6 := fun t => c9175 h t _x36 _x23 _x32 _x33 _x24 _x38 _x28 _x35 _x22 _x40 _x26 _x29
  exact c9176 h h0 _x36 _x29 _x38 _x32 _x24 _x26 _x28 _x22 _x35 _x33 _x40
theorem c9178 (_x36 : p true 2 6) (_x32 : ¬ p true 1 6) (_x5 : ¬ p false 0 5) (_x12 : ¬ p false 2 3) (_x3 : ¬ p false 0 3) (_x11 : p false 1 6) (_x17 : ¬ p false 3 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h4 : ¬ p true 0 6 := fun t => c373 h t _x26 h3 _x29 h0 _x36
  have h5 : ¬ p true 5 6 := fun t => c295 h h1 _x22 h3 t _x36 h0
  have h6 : ¬ p true 3 6 := fun t => c289 h h1 _x22 h3 _x35 _x36 t
  have h7 : ¬ p true 2 4 := fun t => c9106 h t h6 h4 h5 _x22 h0 h2 _x35 _x32 _x40 _x26 _x29
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p true 1 4 := fun t => c7793 h _x11 _x12 _x35 _x5 _x3 h7 _x28 h8 _x29 t _x17
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c1854 h t h9 h7 _x40 h4 _x32 h6 h5)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c1839 h h9 h7 t _x40 h4 _x32 h6 h5)
  exact c139 h _x26 h10 h11 _x29 _x28 _x35
theorem c9179 (_x2 : p false 0 2) (_x12 : ¬ p false 2 3) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x11 : p false 1 6) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) : False := by
  have h0 : ¬ p false 2 4 := fun t => c446 h _x6 _x2 t _x19 _x10 _x11
  exact c8868 h _x15 _x12 h0 _x11 _x1 _x3 _x14 _x9 _x7 _x2 _x10 _x19
theorem c9180 (_x32 : p true 1 6) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x17 : ¬ p false 3 5) (_x7 : ¬ p false 1 2) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c9173 h t _x16 _x17 _x7 _x10 _x6 _x14 _x1 _x40 _x26 _x29)
  have h2 : ¬ p false 0 3 := fun t => c566 h _x6 t _x16 h0 _x10 h1
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p true 3 6 := fun t => c367 h _x26 h3 t _x32 h4 h5
  have h7 : ¬ p false 3 6 := fun t => c9174 h _x32 t _x15 _x16 _x17 _x7 _x10 _x6 _x14 _x1 _x40 _x26 _x29
  exact c18 h h7 h6
theorem c9181 (_x15 : p false 2 6) (_x16 : p false 3 4) (_x17 : ¬ p false 3 5) (_x7 : ¬ p false 1 2) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c9173 h t _x16 _x17 _x7 _x10 _x6 _x14 _x1 _x40 _x26 _x29)
  have h2 : ¬ p false 0 3 := fun t => c566 h _x6 t _x16 h0 _x10 h1
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h4 _x29 t _x17)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h10 : ¬ p false 2 3 := fun t => c860 h h1 _x10 h0 _x16 t _x15
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p false 0 2 := fun t => c9179 h t h10 _x15 h2 h1 h5 _x7 _x10 _x6 _x14 _x1 h0
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p true 1 6 := fun t => c9180 h t _x15 _x16 _x17 _x7 _x10 _x6 _x14 _x1 _x40 _x26 _x29
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c9177 h t h13 _x29 h14 h11 h3 h6 h4 h7 h8 _x40 _x26)
  have h16 : ¬ p true 3 6 := fun t => c289 h h3 h8 h9 h7 h15 t
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c9178 h h15 h14 t h10 h2 h1 _x17 h4 h7 h8 _x40 _x26 _x29)
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  exact c612 h _x6 h17 _x10 h5 _x16 h18
theorem c9182 (_x16 : p false 3 4) (_x17 : ¬ p false 3 5) (_x7 : ¬ p false 1 2) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h0 _x29 t _x17)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c9173 h t _x16 _x17 _x7 _x10 _x6 _x14 _x1 _x40 _x26 _x29)
  have h8 : ¬ p false 0 3 := fun t => c566 h _x6 t _x16 h6 _x10 h7
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p false 2 6 := fun t => c9181 h t _x16 _x17 _x7 _x10 _x6 _x14 _x1 _x40 _x26 _x29
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p true 1 6 := fun t => c353 h _x26 h9 _x29 t h11 h3
  have h13 : ¬ p true 3 6 := fun t => c289 h h9 h4 h5 h3 h11 t
  have h14 : ¬ p true 5 6 := fun t => c349 h _x26 h9 _x29 h0 h11 t
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : ¬ p false 0 5 := fun t => c612 h _x6 t _x10 h1 _x16 h15
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c9178 h h11 h12 h17 t h8 h7 _x17 h0 h3 h4 _x40 _x26 _x29)
  have h19 : ¬ p true 0 2 := fun t => c5792 h h18 _x29 h2 t
  have h20 : ¬ p false 0 2 := fun t => c622 h _x6 t h18 _x16 h6 h16
  exact c2 h h20 h19
theorem c9183 (_x18 : p false 3 6) (_x11 : ¬ p false 1 6) (_x32 : p true 1 6) (_x5 : ¬ p false 0 5) (_x17 : ¬ p false 3 5) (_x7 : ¬ p false 1 2) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 3 4 := fun t => c9182 h t _x17 _x7 _x10 _x6 _x14 _x1 _x40 _x26 _x29
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : ¬ p true 0 4 := fun t => c139 h _x26 t h3 _x29 h1 h0
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 2 4 := fun t => c39 h _x26 h6 _x29 h3 t h0
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h1 _x29 t _x17)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h12 : ¬ p false 1 3 := fun t => c602 h _x6 h5 h11 _x10 t _x18
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c1330 h _x1 _x7 h12 _x11 _x5 _x14 _x17 t)
  have h14 : ¬ p false 0 3 := fun t => c584 h h5 t _x18 h13 _x10 h9
  have h15 : ¬ p false 0 2 := fun t => c442 h _x6 t h8 h9 _x10 h13
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h18 : ¬ p true 5 6 := fun t => c321 h h16 h17 h1 _x32 t h10
  exact c9169 h h4 h18 h17 h16 _x32 h10 h1 h0 h6 _x40 _x26 _x29
theorem c9184 (_x39 : p true 3 6) (_x32 : p true 1 6) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x7 : ¬ p false 1 2) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x22 : p true 0 1) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 0 2 := fun t => c319 h _x26 t h1 _x32 _x39 h0
  have h4 : ¬ p true 2 3 := fun t => c303 h _x26 _x22 _x32 _x39 t h2
  have h5 : ¬ p true 0 3 := fun t => c367 h _x26 t _x39 _x32 h1 h2
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h9 : ¬ p false 1 3 := fun t => c202 h _x6 h6 h7 t _x9 _x20
  exact c8863 h _x13 _x9 _x14 _x17 h7 h9 h8 _x7 _x6 h6 _x10 _x19
theorem c9185 (_x32 : p true 1 6) (_x5 : ¬ p false 0 5) (_x17 : ¬ p false 3 5) (_x7 : ¬ p false 1 2) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 3 4 := fun t => c9182 h t _x17 _x7 _x10 _x6 _x14 _x1 _x40 _x26 _x29
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : ¬ p true 0 4 := fun t => c139 h _x26 t h3 _x29 h1 h0
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 2 4 := fun t => c39 h _x26 h6 _x29 h3 t h0
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h1 _x29 t _x17)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h12 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p true 3 6 := fun t => c9184 h t _x32 h8 h9 _x17 _x7 _x10 _x6 _x14 h6 h11 h13 _x26
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c9183 h h15 t _x32 _x5 _x17 _x7 _x10 _x6 _x14 _x1 _x40 _x26 _x29)
  have h17 : ¬ p false 0 2 := fun t => c446 h _x6 t h8 h11 _x10 h16
  have h18 : ¬ p false 0 3 := fun t => c580 h h5 t h15 h16 _x10 h11
  have h19 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h21 : ¬ p true 5 6 := fun t => c321 h h20 h19 h1 _x32 t h10
  exact c9169 h h4 h21 h19 h20 _x32 h10 h1 h0 h6 _x40 _x26 _x29
theorem c9186 (_x3 : ¬ p false 0 3) (_x30 : ¬ p true 1 4) (_x23 : p true 0 2) (_x32 : ¬ p true 1 6) (_x5 : ¬ p false 0 5) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x17 : ¬ p false 3 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h2 : ¬ p true 0 6 := fun t => c6045 h h1 _x30 _x34 _x40 _x28 _x26 _x23 h0 t _x29
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : ¬ p true 2 6 := fun t => c9178 h t _x32 _x5 h3 _x3 h4 _x17 _x28 _x35 _x22 _x40 _x26 _x29
  have h7 : ¬ p true 3 6 := fun t => c8357 h _x28 _x34 _x32 t _x40 h5 _x30 _x23 _x25 h1 _x26 _x29
  exact c5355 h _x30 _x25 h7 _x32 h5 h6 _x34 h1 h2 _x28 _x29 _x23
theorem c9187 (_x5 : ¬ p false 0 5) (_x17 : ¬ p false 3 5) (_x7 : ¬ p false 1 2) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 3 4 := fun t => c9182 h t _x17 _x7 _x10 _x6 _x14 _x1 _x40 _x26 _x29
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : ¬ p true 0 4 := fun t => c139 h _x26 t h3 _x29 h1 h0
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 2 4 := fun t => c39 h _x26 h6 _x29 h3 t h0
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h12 : ¬ p true 1 6 := fun t => c9185 h t _x5 _x17 _x7 _x10 _x6 _x14 _x1 _x40 _x26 _x29
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p false 0 2 := fun t => c446 h _x6 t h8 h11 _x10 h13
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : ¬ p true 1 4 := fun t => c53 h h15 h6 t h3 h9 h0
  have h17 : ¬ p true 0 6 := fun t => c6045 h h10 h16 h7 _x40 h1 _x26 h15 h9 t _x29
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c9186 h t h16 h15 h12 _x5 h4 h7 _x17 h1 h0 h6 _x40 _x26 _x29)
  have h19 : ¬ p false 3 6 := fun t => c580 h h5 h18 t h13 _x10 h11
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h21 : ¬ p true 2 6 := fun t => c283 h _x26 h6 _x29 h20 t h0
  have h22 : ¬ p true 5 6 := fun t => c285 h h15 h6 _x29 h20 t h0
  exact c1855 h h4 h16 h7 _x40 h17 h12 h21 h22
theorem c9188 (_x17 : ¬ p false 3 5) (_x7 : ¬ p false 1 2) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h0 _x29 t _x17)
  have h7 : ¬ p false 3 4 := fun t => c9182 h t _x17 _x7 _x10 _x6 _x14 _x1 _x40 _x26 _x29
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c39 h _x26 h2 _x29 h8 t h1
  have h10 : ¬ p true 0 4 := fun t => c139 h _x26 t h8 _x29 h0 h1
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c9187 h t _x17 _x7 _x10 _x6 _x14 _x1 _x40 _x26 _x29)
  have h14 : ¬ p false 2 6 := fun t => c492 h _x6 h13 _x10 h6 h11 t
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h16 : ¬ p true 3 6 := fun t => c283 h _x26 h2 _x29 t h15 h1
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h18 : ¬ p false 1 3 := fun t => c602 h _x6 h12 h3 _x10 t h17
  have h19 : ¬ p false 0 3 := fun t => c582 h h13 t h17 h5 h6 _x10
  have h20 : ¬ p false 2 3 := fun t => c738 h _x6 h13 h3 h11 t h17
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h22 : p false 0 2 := Classical.byContradiction (fun t => c1426 h t _x7 _x14 h14 h19 h18 h7 _x17)
  exact c8850 h h11 h20 h21 _x6 h22 _x10 h3 _x26 _x29
theorem c9189 (_x38 : p true 3 5) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x32 : p true 1 6) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c337 h _x24 _x23 _x35 t _x32 _x29
  have h1 : ¬ p true 3 6 := fun t => c367 h _x26 _x24 t _x32 _x28 _x35
  have h2 : ¬ p true 2 6 := fun t => c353 h _x26 _x24 _x29 _x32 t _x35
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c9169 h t h0 _x23 _x24 _x32 _x38 _x28 _x35 _x22 _x40 _x26 _x29)
  have h4 : ¬ p true 3 4 := fun t => c139 h _x26 h3 t _x29 _x28 _x35
  have h5 : ¬ p true 2 4 := fun t => c135 h _x26 h3 t _x28 _x29 _x38
  exact c8958 h h4 _x38 _x35 h0 h5 h2 h1 _x32 _x23 _x40 _x29
theorem c9190 (_x4 : p false 0 4) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x24 : p true 0 3) (_x32 : p true 1 6) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c353 h _x26 _x24 _x29 _x32 t _x35
  have h1 : ¬ p false 1 4 := fun t => c590 h _x6 _x4 t _x10 _x17 _x18
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c8957 h _x17 _x4 _x35 _x42 t h0 _x39 _x32 _x10 _x40 _x26 _x29)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  exact c111 h _x26 _x24 _x29 h3 h2 _x35
theorem c9191 (_x42 : ¬ p true 5 6) (_x16 : p false 3 4) (_x24 : p true 0 3) (_x11 : ¬ p false 1 6) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x7 : ¬ p false 1 2) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 3 6 := fun t => c367 h _x26 _x24 t _x32 h0 _x35
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : ¬ p false 0 4 := fun t => c9190 h t _x42 h1 _x24 _x32 _x18 _x17 _x10 _x6 _x35 _x40 _x26 _x29
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p true 2 3 := fun t => c8969 h t h6 _x17 _x7 h7 _x35 _x15 _x18 _x32 _x10 _x26 _x29
  have h10 : ¬ p true 2 4 := fun t => c113 h h8 _x24 _x29 h2 _x35 t
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h13 : ¬ p false 1 4 := fun t => c846 h _x10 t h5 _x15 h11 _x17
  have h14 : ¬ p false 1 3 := fun t => c798 h _x10 t h11 _x15 h5 h3
  exact c8955 h _x6 _x11 h13 _x17 _x7 _x16 h7 h14 h12 _x15 _x18 h3
theorem c9192 (_x42 : p true 5 6) (_x24 : p true 0 3) (_x32 : p true 1 6) (_x17 : p false 3 5) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c307 h _x24 _x22 _x32 _x42 _x35 t
  have h1 : ¬ p true 0 2 := fun t => c337 h _x24 t _x35 _x42 _x32 _x29
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  exact c626 h _x6 h3 h2 _x17 _x19 _x20
theorem c9193 (_x24 : p true 0 3) (_x11 : ¬ p false 1 6) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x7 : ¬ p false 1 2) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c367 h _x26 _x24 t _x32 h0 _x35
  have h5 : ¬ p true 5 6 := fun t => c9192 h t _x24 _x32 _x17 _x6 _x35 _x22 h1 h3 _x29
  have h6 : ¬ p false 0 4 := fun t => c9190 h t h5 h4 _x24 _x32 _x18 _x17 _x10 _x6 _x35 _x40 _x26 _x29
  have h7 : ¬ p false 3 4 := fun t => c9191 h h5 t _x24 _x11 _x32 _x15 _x18 _x17 _x7 _x10 _x6 _x35 _x40 _x26 _x29
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  exact c139 h _x26 h8 h9 _x29 h0 _x35
theorem c9194 (_x11 : ¬ p false 1 6) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c9188 h t _x7 _x10 _x6 _x14 _x1 _x40 _x26 _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p true 0 3 := fun t => c9193 h t _x11 _x32 _x15 _x18 h0 _x7 _x10 _x6 h1 h2 _x40 _x26 _x29
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : ¬ p false 1 3 := fun t => c554 h _x6 h8 t _x10 h4 h6
  have h10 : ¬ p false 0 2 := fun t => c664 h h8 t _x15 h6 h4 h0
  have h11 : ¬ p false 1 4 := fun t => c570 h _x6 h8 h0 _x10 t h6
  have h12 : ¬ p false 2 4 := fun t => c694 h _x6 h8 h0 h4 t _x15
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h16 : ¬ p false 0 4 := fun t => c8937 h h10 h12 _x11 h9 _x1 t _x14 _x6 h11 h0 h4
  have h17 : ¬ p true 0 6 := fun t => c497 h t _x26 h1 h15 h14 _x32
  have h18 : ¬ p true 5 6 := fun t => c445 h _x26 h13 h15 h14 _x32 t
  have h19 : ¬ p true 3 4 := fun t => c39 h _x26 h2 _x29 t h15 h1
  have h20 : ¬ p true 3 5 := fun t => c91 h _x26 h13 h15 h14 _x29 t
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h22 : ¬ p true 2 3 := fun t => c137 h _x26 h21 h15 t _x29 h3
  have h23 : ¬ p true 2 6 := fun t => c481 h _x26 h21 h15 t _x32 h3
  exact c1743 h h7 h22 h19 h20 h17 h23 h5 h18
theorem c9195 (_x11 : p false 1 6) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x28 : p true 1 2) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c9038 h _x18 _x6 _x17 _x1 _x28 t _x14 _x15 _x11 _x10 _x19 _x26 _x29)
  have h5 : ¬ p false 3 4 := fun t => c9065 h t _x1 h4 _x14 _x15 _x11 _x10 _x19 h3 _x29
  have h6 : ¬ p false 2 4 := fun t => c694 h _x6 h4 _x17 _x19 t _x15
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  exact c39 h _x26 h1 _x29 h7 h8 h0
theorem c9196 (_x15 : p false 2 6) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c9188 h t _x7 _x10 _x6 _x14 _x1 _x40 _x26 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p false 1 6 := fun t => c9195 h t _x15 _x18 h0 h1 _x10 _x6 _x14 _x1 h2 _x26 _x29
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  exact c9194 h h3 h4 _x15 _x18 _x7 _x10 _x6 _x14 _x1 _x40 _x26 _x29
theorem c9197 (_x2 : ¬ p false 0 2) (_x9 : ¬ p false 1 4) (_x8 : ¬ p false 1 3) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p true 0 4 := fun t => c473 h _x26 t h3 h0 h2 h1
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : ¬ p true 0 3 := fun t => c353 h _x26 t _x29 h0 h2 h1
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p true 3 6 := fun t => c283 h _x26 h8 _x29 t h2 h1
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c1178 h _x1 _x8 _x9 _x11 _x2 t _x14 _x15)
  have h13 : ¬ p true 3 5 := fun t => c339 h _x26 h11 h2 h0 _x29 t
  have h14 : ¬ p false 5 6 := fun t => c8936 h h12 t _x11 _x8 _x1 h5 h7 _x14 _x6 _x9 _x17 _x18 h10
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c8935 h t _x11 _x8 _x1 h4 h6 _x14 _x6 _x9 h13 h9 h0 h11 _x40 _x26 _x29)
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  exact c445 h _x26 h11 h15 h3 h0 h16
theorem c9198 (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c9188 h t _x7 _x10 _x6 _x14 _x1 _x40 _x26 _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 2 6 := fun t => c9196 h t _x18 _x7 _x10 _x6 _x14 _x1 _x40 _x26 _x29
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : ¬ p false 1 6 := fun t => c9122 h _x6 _x1 h0 _x14 h5 t _x10 h2 _x26 _x29
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p true 0 3 := fun t => c353 h _x26 t _x29 h8 h6 h1
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p false 1 3 := fun t => c554 h _x6 h10 t _x10 h2 h4
  have h12 : ¬ p false 1 4 := fun t => c570 h _x6 h10 h0 _x10 t h4
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c9197 h t h12 h11 h7 h5 _x18 h0 _x6 _x14 _x1 _x40 _x26 _x29)
  have h14 : ¬ p false 2 4 := fun t => c638 h _x6 h13 t h2 h0 _x18
  have h15 : ¬ p false 2 3 := fun t => c626 h _x6 h13 t h0 h2 h4
  exact c1177 h _x1 h11 h12 h7 h15 h14 _x14 h5
theorem c9199 (_x32 : p true 1 6) (_x39 : p true 3 6) (_x17 : p false 3 5) (_x28 : p true 1 2) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c283 h _x26 _x22 _x29 _x39 t _x35
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : ¬ p true 0 6 := fun t => c375 h t _x26 _x35 _x28 _x29 _x39
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p true 2 3 := fun t => c303 h _x26 _x22 _x32 _x39 t _x35
  have h6 : ¬ p true 0 3 := fun t => c367 h _x26 t _x39 _x32 _x28 _x35
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h9 : ¬ p false 1 4 := fun t => c846 h _x10 t h4 h1 h7 _x17
  have h10 : ¬ p false 0 4 := fun t => c724 h _x6 t _x19 _x17 h7 h1
  have h11 : ¬ p false 2 4 := fun t => c694 h _x6 h8 _x17 _x19 t h1
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h15 : ¬ p true 5 6 := fun t => c589 h _x26 h13 h12 _x29 _x39 t
  have h16 : ¬ p true 3 4 := fun t => c139 h _x26 h13 t _x29 _x28 _x35
  have h17 : ¬ p true 3 5 := fun t => c135 h _x26 h13 h14 _x28 _x29 t
  exact c1743 h h6 h5 h16 h17 h2 h0 h3 h15
theorem c9200 (_x25 : ¬ p true 0 4) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x17 : p false 3 5) (_x28 : p true 1 2) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 1 6 := fun t => c9199 h t _x39 _x17 _x28 _x10 _x6 _x35 _x22 h0 _x26 _x29
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p false 3 4 := fun t => c598 h _x6 h4 t _x17 _x10 h2
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : ¬ p true 2 4 := fun t => c39 h _x26 _x22 _x29 h6 t _x35
  have h8 : ¬ p true 1 4 := fun t => c123 h _x26 _x24 h6 t _x28 _x35
  exact c8357 h _x28 h7 h1 _x39 _x40 _x24 h8 _x23 _x25 h3 _x26 _x29
theorem c9201 (_x25 : p true 0 4) (_x24 : p true 0 3) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x17 : p false 3 5) (_x28 : p true 1 2) (_x10 : p false 1 5) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c139 h _x26 _x25 t _x29 _x28 _x35
  have h1 : ¬ p true 2 4 := fun t => c113 h _x25 _x24 _x29 _x31 _x35 t
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  exact c856 h _x11 _x10 _x17 h2 h3 _x15
theorem c9202 (_x24 : p true 0 3) (_x39 : p true 3 6) (_x17 : p false 3 5) (_x28 : p true 1 2) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 1 6 := fun t => c9199 h t _x39 _x17 _x28 _x10 _x6 _x35 _x22 h0 _x26 _x29
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : ¬ p true 2 6 := fun t => c283 h _x26 _x22 _x29 _x39 t _x35
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h6 : ¬ p true 0 4 := fun t => c9201 h t _x24 h2 h4 _x17 _x28 _x10 _x35 h5 _x26 _x29
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : ¬ p true 0 2 := fun t => c9200 h h6 t _x24 _x39 _x17 _x28 _x10 _x6 _x35 _x22 _x40 _x26 _x29
  have h9 : ¬ p false 0 2 := fun t => c460 h h7 t h4 h2 _x10 h0
  exact c2 h h9 h8
theorem c9203 (_x7 : ¬ p false 1 2) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c9188 h t _x7 _x10 _x6 _x14 _x1 _x40 _x26 _x29)
  have h7 : ¬ p false 3 6 := fun t => c9198 h t _x7 _x10 _x6 _x14 _x1 _x40 _x26 _x29
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p true 2 6 := fun t => c283 h _x26 h1 _x29 h8 t h0
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : ¬ p true 1 6 := fun t => c9199 h t h8 h6 h5 _x10 _x6 h0 h1 h2 _x26 _x29
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p true 0 3 := fun t => c9202 h t h8 h6 h5 _x10 _x6 h0 h1 _x40 _x26 _x29
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p false 0 4 := fun t => c572 h t h14 h6 _x10 h12 h4
  have h16 : ¬ p false 3 4 := fun t => c9065 h t _x1 h14 _x14 h10 h12 _x10 h2 h4 _x29
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  exact c139 h _x26 h17 h18 _x29 h5 h0
theorem c9204 (_x15 : p false 2 6) (_x18 : p false 3 6) (_x33 : p true 2 3) (_x7 : p false 1 2) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p false 0 4 := fun t => c482 h _x6 t h1 _x10 _x7 _x15
  have h5 : ¬ p false 2 4 := fun t => c9055 h _x18 t _x1 _x7 _x15 _x10 h1 h3 _x29
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  exact c137 h _x26 h6 h7 _x33 _x29 h0
theorem c9205 (_x18 : p false 3 6) (_x38 : p true 3 5) (_x7 : p false 1 2) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 0 2 := fun t => c434 h _x6 t _x7 _x10 h0 h2
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 h4
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 2 6 := fun t => c9204 h t _x18 h6 _x7 _x10 _x6 _x1 _x40 _x26 _x29
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p true 3 6 := fun t => c283 h _x26 h7 _x29 t h9 _x35
  have h11 : ¬ p true 1 6 := fun t => c339 h _x26 h4 h9 t _x29 _x38
  have h12 : ¬ p true 0 6 := fun t => c279 h t h7 _x29 _x38 _x35 h9
  have h13 : ¬ p true 5 6 := fun t => c281 h h4 h7 _x29 _x38 t h9
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h15 : ¬ p true 2 4 := fun t => c9106 h t h10 h12 h13 h7 h6 _x38 _x35 h11 _x40 _x26 _x29
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h18 : ¬ p false 0 4 := fun t => c474 h _x6 t h17 _x7 _x10 h16
  have h19 : ¬ p false 3 4 := fun t => c756 h _x10 _x7 h17 t _x18 h16
  have h20 : ¬ p false 1 3 := fun t => c760 h t _x7 h17 h0 h16 _x18
  have h21 : ¬ p false 0 5 := fun t => c490 h _x6 t _x10 _x7 h17 h2
  exact c5845 h h20 _x7 h19 h3 h0 h18 h21 _x1 h17 h14 h5
theorem c9206 (_x38 : p true 3 5) (_x7 : p false 1 2) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 0 2 := fun t => c434 h _x6 t _x7 _x10 h0 h2
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h7 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 h4
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : ¬ p false 3 6 := fun t => c9205 h t _x38 _x7 _x10 _x6 _x35 _x1 _x40 _x26 _x29
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 2 6 := fun t => c283 h _x26 h5 _x29 h10 t _x35
  have h12 : ¬ p true 5 6 := fun t => c285 h h4 h5 _x29 h10 t _x35
  have h13 : ¬ p true 1 6 := fun t => c305 h h4 h5 t h10 _x38 _x35
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h17 : ¬ p false 0 4 := fun t => c482 h _x6 t h0 _x10 _x7 h14
  have h18 : ¬ p false 2 4 := fun t => c9058 h _x6 h15 t _x1 _x7 h14 h16 h4 _x10 h0 h2 _x29
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  exact c137 h _x26 h19 h20 h8 _x29 h6
theorem c9207 (_x18 : p false 3 6) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c9203 h t _x10 _x6 _x14 _x1 _x40 _x26 _x29)
  have h2 : ¬ p true 3 5 := fun t => c9206 h t h1 _x10 _x6 h0 _x1 _x40 _x26 _x29
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 0 2 := fun t => c434 h _x6 t h1 _x10 h4 h6
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h9 : ¬ p false 2 4 := fun t => c762 h _x10 h1 t h6 _x18 h3
  have h10 : ¬ p false 2 3 := fun t => c750 h _x10 h1 t _x18 h6 h4
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h13 : ¬ p true 0 4 := fun t => c137 h _x26 t h11 h12 _x29 h8
  have h14 : ¬ p false 2 6 := fun t => c9204 h t _x18 h12 h1 _x10 _x6 _x1 _x40 _x26 _x29
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h16 : ¬ p false 1 6 := fun t => c9122 h _x6 _x1 h3 _x14 h14 t _x10 h4 _x26 _x29
  have h17 : ¬ p false 1 4 := fun t => c590 h _x6 h15 t _x10 h3 _x18
  have h18 : ¬ p false 1 3 := fun t => c602 h _x6 h15 h4 _x10 t _x18
  exact c8937 h h7 h9 h16 h18 _x1 h15 _x14 _x6 h17 h3 h4
theorem c9208 (_x10 : p false 1 5) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c9203 h t _x10 _x6 _x14 _x1 _x40 _x26 _x29)
  have h7 : ¬ p false 0 2 := fun t => c434 h _x6 t h6 _x10 h3 h5
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p true 3 5 := fun t => c9206 h t h6 _x10 _x6 h0 _x1 _x40 _x26 _x29
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : ¬ p false 3 6 := fun t => c9207 h t _x10 _x6 _x14 _x1 _x40 _x26 _x29
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 2 6 := fun t => c283 h _x26 h1 _x29 h12 t h0
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h15 : ¬ p false 0 4 := fun t => c482 h _x6 t h3 _x10 h6 h14
  have h16 : ¬ p false 3 4 := fun t => c782 h _x10 h6 h14 h5 t h10
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  exact c99 h h17 h8 h0 h2 _x29 h18
theorem c9209 (_x33 : p true 2 3) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x38 : p true 3 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c365 h t _x24 _x38 _x35 _x28 _x32
  have h1 : ¬ p true 2 6 := fun t => c353 h _x26 _x24 _x29 _x32 t _x35
  have h2 : ¬ p true 5 6 := fun t => c357 h _x26 _x24 _x33 _x28 _x32 t
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c7790 h _x22 _x40 _x38 _x33 t _x25 _x35 _x26 _x24 _x34 _x28 _x29)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c1853 h _x25 t _x34 _x40 h0 h1 _x39 h2)
  exact c123 h _x26 _x24 h3 h4 _x28 _x35
theorem c9210 (_x34 : ¬ p true 2 4) (_x8 : ¬ p false 1 3) (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x11 : ¬ p false 1 6) (_x32 : p true 1 6) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 0 2 := fun t => c9189 h h2 t _x24 _x32 h3 h1 h0 _x40 _x26 _x29
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h9 : ¬ p true 2 3 := fun t => c9209 h t _x34 _x24 _x39 _x25 _x32 h2 h3 h1 h0 _x40 _x26 _x29
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c632 h h6 h5 h10 _x18 t h7
  have h12 : ¬ p false 0 5 := fun t => c738 h _x6 t h7 h8 h10 _x18
  exact c1330 h _x1 _x7 _x8 _x11 h12 _x14 _x17 h11
theorem c9211 (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x11 : ¬ p false 1 6) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h1 _x29 t _x17)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p true 2 6 := fun t => c353 h _x26 _x24 _x29 _x32 t h4
  have h8 : ¬ p true 0 6 := fun t => c365 h t _x24 h3 h4 h1 _x32
  have h9 : ¬ p true 0 2 := fun t => c9189 h h3 t _x24 _x32 h1 h4 h5 _x40 _x26 _x29
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : ¬ p false 1 3 := fun t => c222 h h0 h10 _x15 _x18 t h2
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c9210 h t h11 _x24 _x39 _x25 _x11 _x32 _x17 _x18 _x7 _x6 _x14 _x1 _x40 _x26 _x29)
  have h13 : ¬ p true 3 4 := fun t => c39 h _x26 h5 _x29 t h12 h4
  have h14 : ¬ p true 1 4 := fun t => c49 h _x24 h5 t h12 h4 h3
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c1848 h _x25 h14 h13 _x40 h8 h7 _x39 t)
  have h17 : ¬ p false 0 5 := fun t => c658 h t h10 _x15 _x18 h15 h6
  have h18 : ¬ p true 2 3 := fun t => c307 h _x24 h5 _x32 h16 h4 t
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c1330 h _x1 _x7 h11 _x11 h17 _x14 _x17 t)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  exact c622 h _x6 h10 h20 h15 h6 h19
theorem c9212 (_x34 : ¬ p true 2 4) (_x13 : p false 2 4) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x27 : ¬ p true 0 6) (_x23 : p true 0 2) (_x3 : p false 0 3) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x38 : p true 3 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c7803 h _x40 _x25 _x36 _x35 _x26 _x42 _x39 _x3 _x34 _x28 _x13 _x6 _x29 t _x38
  exact c8180 h h0 _x34 _x42 _x27 _x36 _x23 _x22 _x39 _x35 _x25 _x29
theorem c9213 (_x13 : p false 2 4) (_x42 : ¬ p true 5 6) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x27 : ¬ p true 0 6) (_x23 : p true 0 2) (_x3 : p false 0 3) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x38 : p true 3 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c9212 h t _x13 _x42 _x36 _x27 _x23 _x3 _x39 _x25 _x38 _x28 _x6 _x35 _x22 _x40 _x26 _x29)
  have h1 : ¬ p true 3 4 := fun t => c39 h _x26 _x22 _x29 t h0 _x35
  have h2 : ¬ p true 1 4 := fun t => c91 h _x26 _x23 h0 t _x29 _x38
  exact c1848 h _x25 h2 h1 _x40 _x27 _x36 _x39 _x42
theorem c9214 (_x2 : ¬ p false 0 2) (_x3 : p false 0 3) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x11 : ¬ p false 1 6) (_x32 : p true 1 6) (_x17 : ¬ p false 3 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 1 5 := fun t => c9208 h t _x6 _x14 _x1 _x40 _x26 _x29
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 h6
  have h8 : ¬ p true 0 6 := fun t => c335 h t h6 h3 h1 _x29 _x32
  have h9 : ¬ p true 2 6 := fun t => c339 h _x26 h6 t _x32 _x29 h1
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h11 : ¬ p true 5 6 := fun t => c325 h _x26 h6 h10 _x29 _x32 t
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 1 3 := fun t => c550 h _x6 _x3 t h0 h5 h12
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c1176 h _x1 h13 h2 _x11 _x2 h7 t _x14)
  exact c9213 h h14 h11 _x29 h9 h8 h6 _x3 _x39 _x25 h1 _x28 _x6 h3 h4 _x40 _x26
theorem c9216 (_x13 : p false 2 4) (_x8 : ¬ p false 1 3) (_x2 : p false 0 2) (_x3 : p false 0 3) (_x11 : ¬ p false 1 6) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) : False := by
  have h0 : ¬ p false 5 6 := fun t => c640 h _x3 _x2 _x13 _x19 t _x18
  have h1 : ¬ p false 0 5 := fun t => c698 h t _x3 _x18 _x15 _x13 _x19
  exact c1330 h _x1 _x7 _x8 _x11 h1 _x14 _x17 h0
theorem c9217 (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x11 : ¬ p false 1 6) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h1 _x29 t _x17)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p true 0 3 := fun t => c9211 h t _x39 _x25 _x11 _x32 _x15 _x17 _x18 _x7 _x6 _x14 _x1 _x40 _x26 _x29
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c9214 h t h9 _x39 _x25 _x11 _x32 _x17 h1 _x6 _x14 _x1 _x40 _x26 _x29)
  have h11 : ¬ p false 1 3 := fun t => c224 h h9 h10 _x15 h7 h2 t
  have h12 : ¬ p false 2 4 := fun t => c9216 h t h11 h10 h9 _x11 _x15 _x17 _x18 _x7 _x14 _x1 h5
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h14 : ¬ p true 3 4 := fun t => c39 h _x26 h4 _x29 t h13 h3
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c6891 h _x6 h5 _x17 h9 t h0 h10 h7 _x15 _x1 h15)
  exact c658 h h16 h10 _x15 _x18 h15 h5
theorem c9218 (_x25 : ¬ p true 0 4) (_x11 : ¬ p false 1 6) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h0 _x29 t _x17)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c9217 h t _x25 _x11 _x32 _x15 _x17 _x18 _x7 _x6 _x14 _x1 _x40 _x26 _x29)
  have h10 : ¬ p true 0 2 := fun t => c305 h t h4 _x32 h9 h2 h3
  have h11 : ¬ p true 2 3 := fun t => c303 h _x26 h4 _x32 h9 t h3
  have h12 : ¬ p true 0 3 := fun t => c367 h _x26 t h9 _x32 h0 h3
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h16 : ¬ p false 1 3 := fun t => c224 h h15 h13 _x15 h7 h1 t
  have h17 : ¬ p false 0 5 := fun t => c678 h t h15 h14 _x15 h7 h5
  have h18 : ¬ p false 5 6 := fun t => c632 h h8 h13 h14 _x18 t h5
  exact c1330 h _x1 _x7 h16 _x11 h17 _x14 _x17 h18
theorem c9219 (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x11 : ¬ p false 1 6) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c9218 h t _x11 _x32 _x15 _x17 _x18 _x7 _x6 _x14 _x1 _x40 _x26 _x29)
  have h3 : ¬ p true 3 4 := fun t => c139 h _x26 h2 t _x29 h1 h0
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p true 2 4 := fun t => c135 h _x26 h2 t h1 _x29 h5
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h1 _x29 t _x17)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h11 : ¬ p true 2 6 := fun t => c353 h _x26 _x24 _x29 _x32 t h0
  have h12 : ¬ p true 0 6 := fun t => c365 h t _x24 h5 h0 h1 _x32
  have h13 : ¬ p true 0 2 := fun t => c9189 h h5 t _x24 _x32 h1 h0 h9 _x40 _x26 _x29
  have h14 : ¬ p true 1 4 := fun t => c129 h h2 _x24 h5 h0 h1 t
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c1838 h h14 h6 h3 _x40 h12 h11 _x39 t)
  have h17 : ¬ p false 1 3 := fun t => c210 h _x6 h15 h7 h8 t _x18
  have h18 : ¬ p false 0 5 := fun t => c658 h t h15 _x15 _x18 h4 h10
  have h19 : ¬ p true 2 3 := fun t => c307 h _x24 h9 _x32 h16 h0 t
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c1330 h _x1 _x7 h17 _x11 h18 _x14 _x17 t)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  exact c622 h _x6 h15 h21 h4 h10 h20
theorem c9220 (_x39 : ¬ p true 3 6) (_x11 : ¬ p false 1 6) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c9218 h t _x11 _x32 _x15 _x17 _x18 _x7 _x6 _x14 _x1 _x40 _x26 _x29)
  have h3 : ¬ p true 2 4 := fun t => c135 h _x26 h2 t h1 _x29 h0
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p true 3 4 := fun t => c139 h _x26 h2 t _x29 h1 h5
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h1 _x29 t _x17)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : ¬ p true 0 3 := fun t => c9219 h t _x39 _x11 _x32 _x15 _x17 _x18 _x7 _x6 _x14 _x1 _x40 _x26 _x29
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p false 1 3 := fun t => c230 h _x6 h10 t h7 h4 _x15
  have h12 : ¬ p false 0 5 := fun t => c698 h t h10 _x18 _x15 h4 h8
  have h13 : ¬ p false 0 2 := fun t => c9216 h h4 h11 t h10 _x11 _x15 _x17 _x18 _x7 _x14 _x1 h8
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c1330 h _x1 _x7 h11 _x11 h12 _x14 _x17 t)
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h16 : ¬ p false 2 3 := fun t => c670 h _x6 h10 t h4 h8 h14
  have h17 : ¬ p true 2 6 := fun t => c339 h _x26 h15 t _x32 _x29 h0
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c8958 h h6 h0 h5 t h3 h17 _x39 _x32 h15 _x40 _x29)
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  exact c325 h _x26 h15 h19 _x29 _x32 h18
theorem c9221 (_x11 : ¬ p false 1 6) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h0 _x29 t _x17)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c9218 h t _x11 _x32 _x15 _x17 _x18 _x7 _x6 _x14 _x1 _x40 _x26 _x29)
  have h9 : ¬ p true 2 4 := fun t => c135 h _x26 h8 t h0 _x29 h2
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c9220 h t _x11 _x32 _x15 _x17 _x18 _x7 _x6 _x14 _x1 _x40 _x26 _x29)
  have h12 : ¬ p true 0 2 := fun t => c305 h t h4 _x32 h11 h2 h3
  have h13 : ¬ p true 0 3 := fun t => c367 h _x26 t h11 _x32 h0 h3
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h16 : ¬ p false 1 3 := fun t => c224 h h15 h14 _x15 h7 h1 t
  exact c9216 h h10 h16 h14 h15 _x11 _x15 _x17 _x18 _x7 _x14 _x1 h5
theorem c9222 (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x11 : p false 1 6) (_x32 : p true 1 6) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 0 2 := fun t => c9189 h h0 t _x24 _x32 _x28 _x35 _x22 _x40 _x26 _x29
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 0 6 := fun t => c365 h t _x24 h0 _x35 _x28 _x32
  have h4 : ¬ p true 2 6 := fun t => c353 h _x26 _x24 _x29 _x32 t _x35
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p false 2 3 := fun t => c208 h h6 h2 t _x18 _x11 h5
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : ¬ p true 5 6 := fun t => c357 h _x26 _x24 h8 _x28 _x32 t
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c9209 h h8 t _x24 _x39 _x25 _x32 h0 _x28 _x35 _x22 _x40 _x26 _x29)
  have h11 : ¬ p true 1 4 := fun t => c47 h _x26 _x22 t h10 h8 h0
  have h12 : ¬ p true 3 4 := fun t => c39 h _x26 _x22 _x29 t h10 _x35
  exact c1848 h _x25 h11 h12 _x40 h3 h4 _x39 h9
theorem c9223 (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x11 : p false 1 6) (_x32 : p true 1 6) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 2 6 := fun t => c353 h _x26 _x24 _x29 _x32 t _x35
  have h3 : ¬ p true 0 6 := fun t => c365 h t _x24 h1 _x35 _x28 _x32
  have h4 : ¬ p true 0 2 := fun t => c9189 h h1 t _x24 _x32 _x28 _x35 _x22 _x40 _x26 _x29
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c9222 h t _x24 _x39 _x11 _x32 _x17 _x18 _x28 _x35 _x22 _x40 _x26 _x29)
  have h7 : ¬ p true 2 4 := fun t => c135 h _x26 h6 t _x28 _x29 h1
  have h8 : ¬ p true 3 4 := fun t => c139 h _x26 h6 t _x29 _x28 _x35
  have h9 : ¬ p true 1 4 := fun t => c129 h h6 _x24 h1 _x35 _x28 t
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c1838 h h9 h7 h8 _x40 h3 h2 _x39 t)
  have h12 : ¬ p false 2 3 := fun t => c206 h _x6 h5 t h10 h0 _x11
  have h13 : ¬ p true 2 3 := fun t => c307 h _x24 _x22 _x32 h11 _x35 t
  exact c12 h h12 h13
theorem c9224 (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x26 : p true 0 5) (_x27 : ¬ p true 0 6) (_x3 : p false 0 3) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x38 : p true 3 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) : False := by
  have h0 : ¬ p false 2 4 := fun t => c9213 h t _x42 _x29 _x36 _x27 _x23 _x3 _x39 _x25 _x38 _x28 _x6 _x35 _x22 _x40 _x26
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h h0 t)
  have h2 : ¬ p true 3 4 := fun t => c39 h _x26 _x22 _x29 t h1 _x35
  have h3 : ¬ p true 1 4 := fun t => c91 h _x26 _x23 h1 t _x29 _x38
  exact c1848 h _x25 h3 h2 _x40 _x27 _x36 _x39 _x42
theorem c9225 (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x33 : p true 2 3) (_x3 : p false 0 3) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x38 : p true 3 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c377 h t _x26 _x35 _x33 _x29 _x32
  have h1 : ¬ p true 2 6 := fun t => c299 h _x26 _x22 _x32 t _x33 _x38
  have h2 : ¬ p true 5 6 := fun t => c325 h _x26 _x23 _x33 _x29 _x32 t
  exact c9224 h h2 _x23 _x29 h1 _x26 h0 _x3 _x39 _x25 _x38 _x28 _x6 _x35 _x22 _x40
theorem c9226 (_x2 : p false 0 2) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x18 : p false 3 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 4 := fun t => c220 h _x3 _x2 _x15 _x11 _x9 t
  have h1 : ¬ p false 2 4 := fun t => c212 h _x3 _x2 t _x9 _x11 _x18
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  exact c39 h _x26 _x22 _x29 h2 h3 _x35
theorem c9227 (_x39 : ¬ p true 3 6) (_x11 : p false 1 6) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 0 3 := fun t => c9223 h t _x39 _x11 _x32 _x17 _x18 _x28 _x6 _x35 _x22 _x40 _x26 _x29
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : ¬ p false 2 3 := fun t => c5205 h _x11 h3 _x26 _x15 _x6 h0 _x28 t _x29 h1
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p true 2 6 := fun t => c299 h _x26 _x22 _x32 t h5 h1
  have h7 : ¬ p false 0 2 := fun t => c9226 h t h3 _x11 _x15 h0 _x18 _x35 _x22 _x26 _x29
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p true 5 6 := fun t => c325 h _x26 h8 h5 _x29 _x32 t
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c9225 h h8 t h5 h3 _x39 _x32 h1 _x28 _x6 _x35 _x22 _x40 _x26 _x29)
  have h11 : ¬ p true 2 4 := fun t => c135 h _x26 h10 t _x28 _x29 h1
  have h12 : ¬ p true 3 4 := fun t => c139 h _x26 h10 t _x29 _x28 _x35
  exact c8958 h h12 h1 _x35 h9 h11 h6 _x39 _x32 h8 _x40 _x29
theorem c9228 (_x32 : p true 1 6) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h0 _x29 t _x17)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c9221 h t _x32 _x15 _x17 _x18 _x7 _x6 _x14 _x1 _x40 _x26 _x29)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c9227 h t h5 _x32 _x15 _x17 _x18 h0 _x6 h3 h4 _x40 _x26 _x29)
  have h7 : ¬ p true 0 2 := fun t => c305 h t h4 _x32 h6 h2 h3
  have h8 : ¬ p true 0 3 := fun t => c367 h _x26 t h6 _x32 h0 h3
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  exact c9226 h h9 h10 h5 _x15 h1 _x18 h3 h4 _x26 _x29
theorem c9229 (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c9177 h t _x23 _x29 _x32 h1 _x24 _x38 _x28 _x35 _x22 _x40 _x26)
  have h3 : ¬ p true 0 6 := fun t => c279 h t _x22 _x29 _x38 _x35 h2
  have h4 : ¬ p true 5 6 := fun t => c281 h _x23 _x22 _x29 _x38 t h2
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c9029 h t h2 _x25 _x39 _x38 _x22 _x28 _x24 _x35 _x23 _x40 _x26 _x29)
  have h6 : ¬ p true 2 4 := fun t => c9106 h t _x39 h3 h4 _x22 h1 _x38 _x35 _x32 _x40 _x26 _x29
  have h7 : ¬ p true 1 4 := fun t => c123 h _x26 _x24 h5 t _x28 _x35
  exact c1854 h _x25 h7 h6 _x40 h3 _x32 _x39 h4
theorem c9230 (_x25 : ¬ p true 0 4) (_x3 : ¬ p false 0 3) (_x39 : ¬ p true 3 6) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p true 0 2 := fun t => c9229 h t _x25 h0 _x39 _x32 h3 _x28 _x35 _x22 _x40 _x26 _x29
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p false 0 5 := fun t => c458 h t h7 _x15 h1 h2 h4
  have h9 : ¬ p false 2 3 := fun t => c208 h h5 h7 t _x18 h1 h2
  have h10 : ¬ p true 2 6 := fun t => c9178 h t _x32 h8 h9 _x3 h1 _x17 _x28 _x35 _x22 _x40 _x26 _x29
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  exact c9176 h _x39 h10 _x29 h3 _x32 h0 _x26 _x28 _x22 _x35 h11 _x40
theorem c9231 (_x27 : ¬ p true 0 6) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x32 : ¬ p true 1 6) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c1839 h _x30 _x34 _x37 _x40 _x27 _x32 _x39 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c1841 h _x30 _x34 _x37 _x40 _x27 _x32 t _x39)
  exact c349 h _x26 _x24 _x29 _x28 h1 h0
theorem c9232 (_x3 : ¬ p false 0 3) (_x39 : ¬ p true 3 6) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c9230 h t _x3 _x39 _x32 _x15 _x17 _x18 _x28 _x35 _x22 _x40 _x26 _x29)
  have h4 : ¬ p true 2 4 := fun t => c135 h _x26 h3 t _x28 _x29 h0
  have h5 : ¬ p true 3 4 := fun t => c139 h _x26 h3 t _x29 _x28 _x35
  have h6 : ¬ p true 1 4 := fun t => c129 h h3 h2 h0 _x35 _x28 t
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c9231 h t h6 h5 h4 h2 _x39 _x32 _x28 _x40 _x26 _x29)
  have h8 : ¬ p true 2 6 := fun t => c363 h h7 h2 h0 h1 _x28 t
  exact c6549 h _x35 h1 h5 _x40 h8 _x28 _x32 h6 h2 _x22 h0 h7 _x29
theorem c9233 (_x24 : p true 0 3) (_x23 : p true 0 2) (_x33 : p true 2 3) (_x39 : ¬ p true 3 6) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c9177 h t _x23 _x29 _x32 _x33 _x24 _x38 _x28 _x35 _x22 _x40 _x26)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c9229 h _x23 t _x24 _x39 _x32 _x38 _x28 _x35 _x22 _x40 _x26 _x29)
  have h2 : ¬ p true 0 6 := fun t => c279 h t _x22 _x29 _x38 _x35 h0
  have h3 : ¬ p true 5 6 := fun t => c281 h _x23 _x22 _x29 _x38 t h0
  have h4 : ¬ p true 2 4 := fun t => c135 h _x26 h1 t _x28 _x29 _x38
  have h5 : ¬ p true 3 4 := fun t => c139 h _x26 h1 t _x29 _x28 _x35
  have h6 : ¬ p true 1 4 := fun t => c129 h h1 _x24 _x38 _x35 _x28 t
  exact c1839 h h6 h4 h5 _x40 h2 _x32 _x39 h3
theorem c9234 (_x36 : ¬ p true 2 6) (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x23 : p true 0 2) (_x12 : ¬ p false 2 3) (_x3 : p false 0 3) (_x39 : ¬ p true 3 6) (_x32 : ¬ p true 1 6) (_x17 : ¬ p false 3 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c8254 h t _x32 h1 h2 _x34 _x23 _x22 _x39 _x36 _x28 _x35 _x25 h3 _x26 _x29)
  have h6 : ¬ p true 0 6 := fun t => c275 h t _x22 _x29 h1 _x35 h5
  have h7 : ¬ p true 1 4 := fun t => c7835 h h4 _x26 _x12 h5 _x39 _x3 _x34 _x28 h0 _x29 t _x17
  exact c8241 h _x32 h7 h6 h1 _x34 _x22 _x39 _x36 _x28 _x25 _x26
theorem c9235 (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x23 : p true 0 2) (_x12 : ¬ p false 2 3) (_x3 : p false 0 3) (_x39 : ¬ p true 3 6) (_x32 : ¬ p true 1 6) (_x17 : ¬ p false 3 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c9234 h t _x34 _x25 _x23 _x12 _x3 _x39 _x32 _x17 _x28 _x35 _x22 _x40 _x26 _x29)
  have h2 : ¬ p true 0 6 := fun t => c279 h t _x22 _x29 h0 _x35 h1
  have h3 : ¬ p true 5 6 := fun t => c281 h _x23 _x22 _x29 h0 t h1
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c1844 h _x25 _x34 t _x40 h2 _x32 _x39 h3)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c1854 h _x25 t _x34 _x40 h2 _x32 _x39 h3)
  exact c53 h _x23 _x22 h5 h4 h0 _x35
theorem c9236 (_x25 : ¬ p true 0 4) (_x23 : p true 0 2) (_x12 : ¬ p false 2 3) (_x3 : p false 0 3) (_x39 : ¬ p true 3 6) (_x32 : ¬ p true 1 6) (_x17 : ¬ p false 3 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c9235 h t _x25 _x23 _x12 _x3 _x39 _x32 _x17 _x28 _x35 _x22 _x40 _x26 _x29)
  have h4 : ¬ p true 3 4 := fun t => c39 h _x26 _x22 _x29 t h3 _x35
  have h5 : ¬ p true 1 4 := fun t => c91 h _x26 _x23 h3 t _x29 h1
  have h6 : ¬ p true 2 6 := fun t => c8172 h h1 _x40 h4 h5 t _x23 _x22 _x39 _x35 _x25 _x26 _x29
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c8245 h h1 t _x32 h3 _x23 _x22 _x39 h6 _x25 h2 _x26 _x29)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c1851 h _x25 h5 h4 _x40 t _x32 h6 _x39)
  exact c275 h h8 _x22 _x29 h0 _x35 h7
theorem c9237 (_x39 : ¬ p true 3 6) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c9232 h t _x39 _x32 _x15 _x17 _x18 _x28 _x35 _x22 _x40 _x26 _x29)
  have h5 : ¬ p false 2 3 := fun t => c5205 h h0 h4 _x26 _x15 _x6 h1 _x28 t _x29 h2
  have h6 : ¬ p false 0 2 := fun t => c9226 h t h4 h0 _x15 h1 _x18 _x35 _x22 _x26 _x29
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c9236 h t h8 h5 h4 _x39 _x32 _x17 _x28 _x35 _x22 _x40 _x26 _x29)
  have h10 : ¬ p true 2 4 := fun t => c135 h _x26 h9 t _x28 _x29 h2
  have h11 : ¬ p true 3 4 := fun t => c139 h _x26 h9 t _x29 _x28 _x35
  have h12 : ¬ p true 1 4 := fun t => c89 h h9 h8 h7 h2 h3 t
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c9031 h t h10 h12 h11 _x39 h7 h2 _x22 _x28 _x32 _x40)
  have h14 : ¬ p true 0 6 := fun t => c6045 h h3 h12 h10 _x40 _x28 _x26 h8 h2 t _x29
  have h15 : ¬ p true 5 6 := fun t => c281 h h8 _x22 _x29 h2 t h13
  exact c1839 h h12 h10 h11 _x40 h14 _x32 _x39 h15
theorem c9238 (_x12 : p false 2 3) (_x11 : p false 1 6) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h1 t
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : ¬ p false 0 4 := fun t => c208 h t h3 _x12 _x18 _x11 h0
  have h5 : ¬ p false 3 4 := fun t => c206 h _x6 h3 _x12 t h0 _x11
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  exact c139 h _x26 h6 h7 _x29 _x28 _x35
theorem c9239 (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x23 : p true 0 2) (_x42 : ¬ p true 5 6) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c1845 h _x25 _x34 t _x40 _x27 _x32 _x36 _x42)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c1855 h _x25 t _x34 _x40 _x27 _x32 _x36 _x42)
  exact c53 h _x23 _x22 h1 h0 _x38 _x35
theorem c9240 (_x25 : ¬ p true 0 4) (_x23 : p true 0 2) (_x42 : ¬ p true 5 6) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c9239 h t _x25 _x23 _x42 _x27 _x36 _x32 _x38 _x35 _x22 _x40)
  have h1 : ¬ p true 3 4 := fun t => c39 h _x26 _x22 _x29 t h0 _x35
  have h2 : ¬ p true 1 4 := fun t => c91 h _x26 _x23 h0 t _x29 _x38
  exact c1850 h _x25 h2 h1 _x40 _x27 _x32 _x36 _x42
theorem c9241 (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h0 _x29 t _x17)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h6 : ¬ p true 1 6 := fun t => c9228 h t _x15 _x17 _x18 _x7 _x6 _x14 _x1 _x40 _x26 _x29
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c9237 h t h6 _x15 _x17 _x18 h0 _x6 h3 h4 _x40 _x26 _x29)
  have h9 : ¬ p true 2 6 := fun t => c283 h _x26 h4 _x29 h8 t h3
  have h10 : ¬ p true 0 6 := fun t => c267 h t h4 h0 h3 h2 h8
  have h11 : ¬ p false 2 3 := fun t => c9238 h t h7 _x17 _x18 h0 _x6 h3 _x26 _x29
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c265 h _x26 h4 h0 h12 h8 t
  have h14 : ¬ p true 0 3 := fun t => c9035 h h9 h13 _x29 _x26 h10 h12 h2 h4 h0 t h3 h6 _x40
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : ¬ p false 0 2 := fun t => c9226 h t h15 h7 _x15 h1 _x18 h3 h4 _x26 _x29
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c9240 h t h17 h13 h10 h9 h6 h2 h3 h4 _x40 _x26 _x29)
  have h19 : ¬ p true 2 4 := fun t => c135 h _x26 h18 t h0 _x29 h2
  have h20 : ¬ p true 3 4 := fun t => c139 h _x26 h18 t _x29 h0 h3
  have h21 : ¬ p true 1 4 := fun t => c89 h h18 h17 h12 h2 h5 t
  exact c1840 h h21 h19 h20 _x40 h10 h6 h9 h13
theorem c9242 (_x32 : p true 1 6) (_x36 : p true 2 6) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h0 _x29 t _x17)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p true 0 2 := fun t => c339 h _x26 t _x36 _x32 _x29 h2
  have h8 : ¬ p true 2 3 := fun t => c299 h _x26 h4 _x32 _x36 t h2
  have h9 : ¬ p true 0 3 := fun t => c353 h _x26 t _x29 _x32 _x36 h3
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h13 : ¬ p false 0 5 := fun t => c630 h t h10 h11 _x18 h6 _x19
  have h14 : ¬ p false 1 3 := fun t => c202 h _x6 h10 h11 t h1 h6
  have h15 : ¬ p false 1 6 := fun t => c9238 h h11 t _x17 _x18 h0 _x6 h3 _x26 _x29
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c1330 h _x1 _x7 h14 h15 h13 _x14 _x17 t)
  have h17 : ¬ p false 2 4 := fun t => c640 h h12 h10 t _x19 h16 _x18
  have h18 : ¬ p false 3 4 := fun t => c622 h _x6 h10 h11 t _x19 h16
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  exact c39 h _x26 h4 _x29 h20 h19 h3
theorem c9243 (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x32 : ¬ p true 1 6) (_x36 : p true 2 6) (_x17 : ¬ p false 3 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 0 6 := fun t => c279 h t _x22 _x29 h0 _x35 _x36
  have h2 : ¬ p true 3 6 := fun t => c283 h _x26 _x22 _x29 t _x36 _x35
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p true 5 6 := fun t => c277 h _x26 _x22 _x29 h3 _x36 t
  have h5 : ¬ p true 2 4 := fun t => c9106 h t h2 h1 h4 _x22 h3 h0 _x35 _x32 _x40 _x26 _x29
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c9178 h _x36 _x32 t _x12 _x3 h8 _x17 _x28 _x35 _x22 _x40 _x26 _x29)
  have h12 : ¬ p true 0 2 := fun t => c9233 h h10 t h3 h2 _x32 h0 _x28 _x35 _x22 _x40 _x26 _x29
  have h13 : ¬ p false 0 2 := fun t => c444 h h11 t h6 h9 h8 h7
  exact c2 h h13 h12
theorem c9244 (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h0 _x29 t _x17)
  have h7 : ¬ p false 2 6 := fun t => c9241 h t _x17 _x18 _x7 _x6 _x14 _x1 _x40 _x26 _x29
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p true 3 6 := fun t => c283 h _x26 h2 _x29 t h8 h1
  have h10 : ¬ p true 0 6 := fun t => c279 h t h2 _x29 h5 h1 h8
  have h11 : ¬ p true 1 6 := fun t => c9242 h t h8 _x17 _x18 _x7 _x6 _x14 _x1 h4 _x26 _x29
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p false 2 3 := fun t => c9238 h t h12 _x17 _x18 h0 _x6 h1 _x26 _x29
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c277 h _x26 h2 _x29 h14 h8 t
  have h16 : ¬ p true 2 4 := fun t => c9106 h t h9 h10 h15 h2 h14 h5 h1 h11 _x40 _x26 _x29
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c9243 h t h13 h11 h8 _x17 h0 h1 h2 _x40 _x26 _x29)
  have h19 : ¬ p false 0 2 := fun t => c212 h h18 t h17 h6 h12 _x18
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c9236 h t h20 h13 h18 h9 h11 _x17 h0 h1 h2 _x40 _x26 _x29)
  have h22 : ¬ p true 3 4 := fun t => c139 h _x26 h21 t _x29 h0 h1
  have h23 : ¬ p true 1 4 := fun t => c89 h h21 h20 h14 h5 h3 t
  exact c1839 h h23 h16 h22 _x40 h10 h11 h9 h15
theorem c9246 (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x25 : ¬ p true 0 4) (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x24 : p true 0 3) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c1843 h _x25 _x34 t _x40 _x27 _x36 _x39 _x42)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c8180 h t _x34 _x42 _x27 _x36 _x23 _x22 _x39 _x35 _x25 _x29)
  exact c123 h _x26 _x24 h0 h1 _x28 _x35
theorem c9247 (_x25 : ¬ p true 0 4) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x15 : p false 2 6) (_x32 : p true 1 6) (_x17 : p false 3 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c367 h _x26 _x24 t _x32 _x28 _x35
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p true 5 6 := fun t => c9192 h t _x24 _x32 _x17 _x6 _x35 _x22 h3 h2 _x29
  have h5 : ¬ p true 2 6 := fun t => c353 h _x26 _x24 _x29 _x32 t _x35
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : ¬ p false 2 3 := fun t => c724 h _x6 h7 h3 _x17 t _x15
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : ¬ p true 0 6 := fun t => c377 h t _x26 _x35 h9 _x29 _x32
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c9246 h t h10 _x25 _x23 h0 h4 h5 _x24 _x28 _x35 _x22 _x40 _x26 _x29)
  have h12 : ¬ p true 3 4 := fun t => c39 h _x26 _x22 _x29 t h11 _x35
  have h13 : ¬ p true 1 4 := fun t => c119 h _x26 _x24 h9 h11 t h6
  exact c1848 h _x25 h13 h12 _x40 h10 h5 h0 h4
theorem c9248 (_x33 : p true 2 3) (_x37 : ¬ p true 3 4) (_x25 : p true 0 4) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) (_x24 : p true 0 3) (_x32 : p true 1 6) (_x35 : p true 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : ¬ p true 2 4 := fun t => c113 h _x25 _x24 _x29 h0 _x35 t
  have h2 : ¬ p true 2 6 := fun t => c353 h _x26 _x24 _x29 _x32 t _x35
  have h3 : ¬ p true 0 6 := fun t => c377 h t _x26 _x35 _x33 _x29 _x32
  have h4 : ¬ p true 1 4 := fun t => c121 h _x25 _x24 _x33 _x35 h0 t
  exact c1838 h h4 h1 _x37 _x40 h3 h2 _x39 _x42
theorem c9249 (_x11 : ¬ p false 1 6) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x2 : ¬ p false 0 2) (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x15 : p false 2 6) (_x17 : p false 3 5) (_x7 : ¬ p false 1 2) (_x10 : ¬ p false 1 5) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c884 h _x2 _x3 _x4 _x5 _x7 t _x10 _x11)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c883 h _x2 _x3 _x4 _x5 _x7 t _x10 _x11)
  exact c816 h h1 h0 _x17 _x21 _x15 _x13
theorem c9250 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x15 : p false 2 6) (_x32 : p true 1 6) (_x17 : p false 3 5) (_x7 : ¬ p false 1 2) (_x10 : ¬ p false 1 5) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p true 5 6 := fun t => c9192 h t h3 _x32 _x17 _x6 _x35 _x22 h2 h1 _x29
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 3 6 := fun t => c367 h _x26 h3 t _x32 h6 _x35
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c9247 h t h9 h3 _x15 _x32 _x17 h6 _x6 _x35 _x22 _x40 _x26 _x29)
  have h11 : ¬ p true 2 4 := fun t => c113 h h10 h3 _x29 h8 _x35 t
  have h12 : ¬ p true 3 4 := fun t => c139 h _x26 h10 t _x29 h6 _x35
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h15 : ¬ p false 0 5 := fun t => c736 h _x6 t _x17 h14 h13 _x15
  have h16 : ¬ p true 2 3 := fun t => c9248 h t h12 h10 h7 h4 h3 _x32 _x35 _x40 _x26 _x29
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h18 : ¬ p false 0 4 := fun t => c724 h _x6 t h2 _x17 h17 _x15
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c9249 h t h18 h15 h13 _x2 h5 _x3 _x15 _x17 _x7 _x10)
  have h20 : ¬ p false 1 3 := fun t => c814 h h19 t _x17 h2 h13 _x15
  have h21 : ¬ p false 1 4 := fun t => c826 h h19 t h13 h17 _x17 h5
  exact c886 h _x2 _x3 h18 h15 _x7 h20 h21 _x10
theorem c9251 (_x2 : p false 0 2) (_x15 : p false 2 6) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x6 : p false 0 6) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p false 2 4 := fun t => c638 h _x6 _x2 t h1 _x17 _x18
  have h5 : ¬ p false 2 3 := fun t => c626 h _x6 _x2 t _x17 h1 h3
  have h6 : ¬ p false 0 4 := fun t => c660 h t _x2 _x15 _x18 _x17 h1
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  exact c137 h _x26 h9 h7 h8 _x29 h0
theorem c9252 (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : ¬ p false 0 2) (_x15 : p false 2 6) (_x32 : p true 1 6) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 4 := fun t => c694 h _x6 _x3 _x17 _x19 t _x15
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : ¬ p false 2 3 := fun t => c724 h _x6 _x4 _x19 _x17 t _x15
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p true 5 6 := fun t => c325 h _x26 h1 h3 _x29 _x32 t
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c7454 h _x1 _x3 _x14 _x10 h2 _x2 _x4 _x19 h5 h0 t)
  have h7 : ¬ p false 1 6 := fun t => c574 h _x6 _x3 _x17 _x19 h6 t
  have h8 : ¬ p false 1 3 := fun t => c586 h _x6 _x4 h6 t _x17 h5
  exact c1176 h _x1 h8 _x10 h7 _x2 h2 h0 _x14
theorem c9253 (_x15 : p false 2 6) (_x32 : p true 1 6) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c9244 h t _x18 _x7 _x6 _x14 _x1 _x40 _x26 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 1 5 := fun t => c9208 h t _x6 _x14 _x1 _x40 _x26 _x29
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : ¬ p false 0 2 := fun t => c9251 h t _x15 h0 _x18 _x6 _x40 _x26 _x29
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c9250 h h8 t _x15 _x32 h0 _x7 h2 _x6 h3 h4 _x40 _x26 _x29)
  have h10 : ¬ p false 2 4 := fun t => c694 h _x6 h9 h0 h6 t _x15
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p true 3 4 := fun t => c39 h _x26 h4 _x29 t h11 h3
  have h13 : ¬ p false 0 4 := fun t => c9252 h t h9 h8 _x15 _x32 h0 h2 _x6 _x14 _x1 h6 _x26 _x29
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p true 3 5 := fun t => c135 h _x26 h14 h11 h1 _x29 t
  have h16 : ¬ p true 0 3 := fun t => c113 h h14 t _x29 h5 h3 h11
  have h17 : ¬ p true 0 6 := fun t => c479 h t h14 h11 h3 h5 _x32
  have h18 : ¬ p true 2 3 := fun t => c137 h _x26 h14 h11 t _x29 h5
  have h19 : ¬ p true 2 6 := fun t => c481 h _x26 h14 h11 t _x32 h5
  have h20 : ¬ p true 5 6 := fun t => c477 h _x26 h14 h11 h1 _x32 t
  exact c1743 h h16 h18 h12 h15 h17 h19 h7 h20
theorem c9254 (_x11 : ¬ p false 1 6) (_x12 : ¬ p false 2 3) (_x21 : p false 5 6) (_x4 : p false 0 4) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c7549 h _x10 _x14 _x2 _x18 _x15 _x11 _x4 _x19 _x21 _x12 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1174 h _x1 t _x10 _x11 _x2 _x12 _x14 _x15)
  exact c586 h _x6 _x4 h0 h1 _x17 _x21
theorem c9255 (_x12 : ¬ p false 2 3) (_x21 : p false 5 6) (_x33 : p true 2 3) (_x4 : p false 0 4) (_x2 : ¬ p false 0 2) (_x3 : p false 0 3) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x31 : p true 1 5) (_x19 : p false 4 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c9254 h t _x12 _x21 _x4 _x2 _x15 _x17 _x18 _x10 _x6 _x14 _x1 _x19)
  have h2 : ¬ p false 1 4 := fun t => c8374 h _x17 h1 _x33 _x19 _x3 t h0 _x4 _x31 _x29
  have h3 : ¬ p false 1 3 := fun t => c604 h _x6 _x4 _x19 _x17 t h1
  exact c1184 h _x1 h3 h2 _x10 _x2 _x12 _x14 _x15
theorem c9256 (_x11 : ¬ p false 1 6) (_x13 : ¬ p false 2 4) (_x21 : p false 5 6) (_x4 : p false 0 4) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c1168 h _x1 t _x10 _x11 _x2 _x13 _x14 _x15)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1173 h _x1 t _x10 _x11 _x2 _x13 _x14 _x15)
  exact c586 h _x6 _x4 h0 h1 _x17 _x21
theorem c9257 (_x33 : p true 2 3) (_x4 : p false 0 4) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x32 : p true 1 6) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p true 0 3 := fun t => c353 h _x26 t _x29 _x32 h2 h1
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : ¬ p false 1 5 := fun t => c9208 h t _x6 _x14 _x1 _x40 _x26 _x29
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p true 5 6 := fun t => c325 h _x26 h0 _x33 _x29 _x32 t
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c9255 h t h9 _x33 _x4 _x2 h4 _x15 _x17 _x18 h5 _x6 _x14 _x1 h6 h7 _x29)
  have h11 : ¬ p false 2 4 := fun t => c706 h _x6 _x4 t h10 _x17 h9
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c9256 h t h11 h9 _x4 _x2 _x15 _x17 h5 _x6 _x14 _x1)
  have h13 : ¬ p false 1 4 := fun t => c8374 h _x17 h12 _x33 h7 h4 t h0 _x4 h6 _x29
  have h14 : ¬ p false 1 3 := fun t => c604 h _x6 _x4 h7 _x17 t h12
  exact c1183 h _x1 h14 h13 h5 _x2 h11 _x14 _x15
theorem c9258 (_x25 : ¬ p true 0 4) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x32 : p true 1 6) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : ¬ p true 3 5 := fun t => c339 h _x26 h1 h0 _x32 _x29 t
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 0 3 := fun t => c353 h _x26 t _x29 _x32 h0 h3
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 3 6 := fun t => c283 h _x26 h6 _x29 t h0 h3
  have h8 : ¬ p false 1 5 := fun t => c9208 h t _x6 _x14 _x1 _x40 _x26 _x29
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : ¬ p true 2 3 := fun t => c9257 h t h11 _x2 _x15 _x32 _x17 _x18 _x6 _x14 _x1 _x40 _x26 _x29
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c1644 h h4 h12 h2 h7 _x25 t _x40 h10)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c1643 h h4 h12 h2 h7 _x25 t _x40 h10)
  have h16 : ¬ p true 5 6 := fun t => c445 h _x26 h1 h15 h14 _x32 t
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p false 2 4 := fun t => c706 h _x6 h11 t h13 _x17 h17
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c9256 h t h18 h17 h11 _x2 _x15 _x17 h8 _x6 _x14 _x1)
  have h20 : ¬ p false 1 4 := fun t => c574 h _x6 h5 _x17 h9 t h19
  have h21 : ¬ p false 1 3 := fun t => c604 h _x6 h11 h9 _x17 t h19
  exact c1183 h _x1 h21 h20 h8 _x2 h18 _x14 _x15
theorem c9259 (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x32 : p true 1 6) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p true 0 3 := fun t => c353 h _x26 t _x29 _x32 h1 h0
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p true 3 6 := fun t => c283 h _x26 h4 _x29 t h1 h0
  have h6 : ¬ p false 1 5 := fun t => c9208 h t _x6 _x14 _x1 _x40 _x26 _x29
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h11 : ¬ p true 3 5 := fun t => c339 h _x26 h10 h1 _x32 _x29 t
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c9258 h t _x2 _x15 _x32 _x17 _x18 _x6 _x14 _x1 _x40 _x26 _x29)
  have h13 : ¬ p true 2 4 := fun t => c481 h _x26 h12 t h1 _x32 h7
  have h14 : ¬ p true 1 4 := fun t => c473 h _x26 h12 t _x32 h1 h0
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c1642 h h2 t h11 h5 h14 h13 _x40 h9)
  have h18 : ¬ p false 1 6 := fun t => c574 h _x6 h3 _x17 h8 h16 t
  have h19 : ¬ p true 5 6 := fun t => c325 h _x26 h10 h17 _x29 _x32 t
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h21 : ¬ p false 2 3 := fun t => c670 h _x6 h3 t h15 h8 h20
  have h22 : ¬ p false 1 3 := fun t => c550 h _x6 h3 t h16 h8 h20
  exact c1174 h _x1 h22 h6 h18 _x2 h21 _x14 _x15
theorem c9260 (_x32 : p true 1 6) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c9244 h t _x18 _x7 _x6 _x14 _x1 _x40 _x26 _x29)
  have h1 : ¬ p false 1 5 := fun t => c9208 h t _x6 _x14 _x1 _x40 _x26 _x29
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 2 6 := fun t => c9253 h t _x32 _x18 _x7 _x6 _x14 _x1 _x40 _x26 _x29
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p true 0 3 := fun t => c353 h _x26 t _x29 _x32 h9 h2
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c9259 h t h8 _x32 h0 _x18 _x6 _x14 _x1 _x40 _x26 _x29)
  have h13 : ¬ p false 2 4 := fun t => c638 h _x6 h12 t h5 h0 _x18
  have h14 : ¬ p false 2 3 := fun t => c626 h _x6 h12 t h0 h5 h7
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h17 : ¬ p true 0 4 := fun t => c481 h _x26 t h15 h9 _x32 h4
  have h18 : ¬ p true 5 6 := fun t => c277 h _x26 h3 _x29 h16 h9 t
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c7448 h h1 h8 _x14 h11 _x1 h14 h19 h5 h20 h13 t)
  have h22 : ¬ p false 1 3 := fun t => c586 h _x6 h19 h21 t h0 h20
  have h23 : ¬ p false 1 6 := fun t => c574 h _x6 h11 h0 h5 h21 t
  exact c1172 h _x1 h22 h1 h23 h14 h13 _x14 h8
theorem c9261 (_x36 : ¬ p true 2 6) (_x34 : ¬ p true 2 4) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x25 : ¬ p true 0 4) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x32 : ¬ p true 1 6) (_x17 : p false 3 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c8248 h _x42 _x32 _x17 _x34 _x23 t _x36 _x28 _x35 _x25 h0 _x26 _x29)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c7692 h _x42 t _x35 _x33 h0 _x22 _x32 _x36 _x40 _x25 _x34)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c8357 h _x28 _x34 _x32 h1 _x40 _x24 t _x23 _x25 h0 _x26 _x29)
  exact c123 h _x26 _x24 h2 h3 _x28 _x35
theorem c9262 (_x34 : ¬ p true 2 4) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x25 : ¬ p true 0 4) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x32 : ¬ p true 1 6) (_x17 : p false 3 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c9261 h t _x34 _x42 _x33 _x25 _x23 _x24 _x32 _x17 _x28 _x35 _x22 _x40 _x26 _x29)
  have h2 : ¬ p true 3 6 := fun t => c283 h _x26 _x22 _x29 t h1 _x35
  have h3 : ¬ p true 0 6 := fun t => c351 h t _x24 _x29 h0 _x35 h1
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c1844 h _x25 _x34 t _x40 h3 _x32 h2 _x42)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c1854 h _x25 t _x34 _x40 h3 _x32 h2 _x42)
  exact c123 h _x26 _x24 h4 h5 _x28 _x35
theorem c9263 (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x42 : ¬ p true 5 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x32 : ¬ p true 1 6) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c9041 h _x37 _x36 _x25 _x42 t _x24 _x35 _x32 _x40 _x26 _x29)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c1850 h _x25 _x30 _x37 _x40 t _x32 _x36 _x42)
  exact c375 h h1 _x26 _x35 _x28 _x29 h0
theorem c9264 (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x25 : ¬ p true 0 4) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x32 : ¬ p true 1 6) (_x17 : p false 3 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c9262 h t _x42 _x33 _x25 _x23 _x24 _x32 _x17 _x28 _x35 _x22 _x40 _x26 _x29)
  have h2 : ¬ p true 3 4 := fun t => c39 h _x26 _x22 _x29 t h1 _x35
  have h3 : ¬ p true 1 4 := fun t => c119 h _x26 _x24 _x33 h1 t h0
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c9263 h t h3 h2 _x42 _x25 _x24 _x32 _x28 _x35 _x40 _x26 _x29)
  have h5 : ¬ p true 3 6 := fun t => c283 h _x26 _x22 _x29 t h4 _x35
  have h6 : ¬ p true 0 6 := fun t => c351 h t _x24 _x29 h0 _x35 h4
  exact c8361 h h2 h6 _x32 h5 _x40 _x24 h3 _x23 _x25 h0 _x29
theorem c9265 (_x34 : ¬ p true 2 4) (_x39 : ¬ p true 3 6) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x32 : ¬ p true 1 6) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c347 h t _x24 _x29 _x28 _x35 _x42
  have h1 : ¬ p true 2 6 := fun t => c349 h _x26 _x24 _x29 _x28 t _x42
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c7787 h _x42 _x39 _x40 _x33 t _x25 _x35 _x26 _x24 _x34 _x28 _x29)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c1856 h _x25 t _x34 _x40 h0 _x32 h1 _x39)
  exact c123 h _x26 _x24 h2 h3 _x28 _x35
theorem c9266 (_x25 : ¬ p true 0 4) (_x15 : p false 2 6) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x32 : ¬ p true 1 6) (_x17 : p false 3 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 2 3 := fun t => c724 h _x6 h2 h1 _x17 t _x15
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c9264 h t h4 _x25 _x23 _x24 _x32 _x17 _x28 _x35 _x22 _x40 _x26 _x29)
  have h6 : ¬ p true 3 6 := fun t => c297 h _x23 _x22 h0 h5 t h4
  have h7 : ¬ p true 2 6 := fun t => c349 h _x26 _x24 _x29 _x28 t h5
  have h8 : ¬ p true 0 6 := fun t => c347 h t _x24 _x29 _x28 _x35 h5
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c9265 h t h6 h5 h4 _x25 _x24 _x32 _x28 _x35 _x40 _x26 _x29)
  have h10 : ¬ p true 3 4 := fun t => c39 h _x26 _x22 _x29 t h9 _x35
  have h11 : ¬ p true 1 4 := fun t => c119 h _x26 _x24 h4 h9 t h0
  exact c5202 h h6 _x25 _x32 _x24 h7 h0 h8 h10 h11 _x29 _x23
theorem c9267 (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x32 : ¬ p true 1 6) (_x17 : p false 3 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p true 3 4 := fun t => c139 h _x26 _x25 t _x29 _x28 _x35
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c8112 h _x34 h1 _x32 _x17 _x42 _x23 h2 h0 _x36 t _x25 h3 _x26 _x29)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c1840 h _x30 _x34 h1 _x40 t _x32 _x36 _x42)
  exact c375 h h5 _x26 _x35 _x28 _x29 h4
theorem c9268 (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x32 : ¬ p true 1 6) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c139 h _x26 _x25 t _x29 _x28 _x35
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h2 : ¬ p true 2 4 := fun t => c113 h _x25 _x24 _x29 h1 _x35 t
  have h3 : ¬ p true 3 6 := fun t => c283 h _x26 _x22 _x29 t _x36 _x35
  have h4 : ¬ p true 0 6 := fun t => c351 h t _x24 _x29 h1 _x35 _x36
  exact c9231 h h4 _x30 h0 h2 _x24 h3 _x32 _x28 _x40 _x26 _x29
theorem c9269 (_x33 : p true 2 3) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x32 : ¬ p true 1 6) (_x17 : p false 3 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c139 h _x26 _x25 t _x29 _x28 _x35
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h2 : ¬ p true 2 4 := fun t => c113 h _x25 _x24 _x29 h1 _x35 t
  have h3 : ¬ p true 1 4 := fun t => c121 h _x25 _x24 _x33 _x35 h1 t
  have h4 : ¬ p true 2 6 := fun t => c9268 h t h3 _x25 _x24 _x32 _x28 _x35 _x22 _x40 _x26 _x29
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c9267 h h4 t h3 h2 _x25 _x23 _x32 _x17 _x28 _x35 _x40 _x26 _x29)
  have h6 : ¬ p true 3 6 := fun t => c297 h _x23 _x22 h1 h5 t _x33
  have h7 : ¬ p true 0 6 := fun t => c347 h t _x24 _x29 _x28 _x35 h5
  exact c1841 h h3 h2 h0 _x40 h7 _x32 h4 h6
theorem c9270 (_x15 : p false 2 6) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x32 : ¬ p true 1 6) (_x17 : p false 3 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c9266 h t _x15 h0 h1 _x32 _x17 h3 _x6 _x35 _x22 _x40 _x26 _x29)
  have h7 : ¬ p true 2 4 := fun t => c113 h h6 h1 _x29 h4 _x35 t
  have h8 : ¬ p true 3 4 := fun t => c139 h _x26 h6 t _x29 h3 _x35
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h11 : ¬ p false 1 3 := fun t => c814 h h2 t _x17 h5 h9 _x15
  have h12 : ¬ p true 2 3 := fun t => c9269 h t h6 h0 h1 _x32 _x17 h3 _x35 _x22 _x40 _x26 _x29
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p false 0 4 := fun t => c724 h _x6 t h5 _x17 h13 _x15
  have h15 : ¬ p false 1 4 := fun t => c844 h h2 t h5 _x17 h13 _x15
  exact c8101 h h9 _x3 _x2 h14 _x6 h11 _x7 h2 h10 _x17 h15 _x15
theorem c9271 (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x32 : ¬ p true 1 6) (_x17 : p false 3 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p true 2 3 := fun t => c9264 h _x42 t _x25 _x23 _x24 _x32 _x17 _x28 _x35 _x22 _x40 _x26 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : ¬ p false 2 4 := fun t => c706 h _x6 h1 t h3 _x17 h0
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : ¬ p true 3 4 := fun t => c39 h _x26 _x22 _x29 t h5 _x35
  have h7 : ¬ p true 1 4 := fun t => c111 h _x26 _x24 _x29 t h5 _x35
  exact c1849 h _x25 h7 h6 _x40 _x27 _x32 _x39 _x42
theorem c9272 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x32 : ¬ p true 1 6) (_x17 : p false 3 5) (_x7 : ¬ p false 1 2) (_x10 : ¬ p false 1 5) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : ¬ p false 2 6 := fun t => c9270 h t _x2 _x3 _x32 _x17 _x7 _x6 _x35 _x22 _x40 _x26 _x29
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p true 3 6 := fun t => c283 h _x26 _x22 _x29 t h9 _x35
  have h11 : ¬ p true 5 6 := fun t => c349 h _x26 h0 _x29 h2 h9 t
  have h12 : ¬ p true 0 6 := fun t => c351 h t h0 _x29 h3 _x35 h9
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c9271 h t h12 h11 h10 h7 h0 _x32 _x17 h2 _x6 _x35 _x22 _x40 _x26 _x29)
  have h15 : ¬ p true 2 4 := fun t => c113 h h14 h0 _x29 h3 _x35 t
  have h16 : ¬ p true 2 3 := fun t => c9269 h t h14 h7 h0 _x32 _x17 h2 _x35 _x22 _x40 _x26 _x29
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h19 : ¬ p false 0 4 := fun t => c706 h _x6 t h17 h18 _x17 h13
  have h20 : ¬ p false 0 5 := fun t => c734 h _x6 t _x17 h18 h17 h6
  have h21 : ¬ p false 1 3 := fun t => c790 h h1 t h18 h17 h4 h13
  have h22 : ¬ p false 1 4 := fun t => c826 h h1 t h17 h18 _x17 h13
  exact c886 h _x2 _x3 h19 h20 _x7 h21 h22 _x10
theorem c9273 (_x3 : ¬ p false 0 3) (_x32 : ¬ p true 1 6) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x10 : ¬ p false 1 5) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c9272 h t _x3 _x32 _x17 _x7 _x10 _x6 _x35 _x22 _x40 _x26 _x29)
  have h7 : ¬ p false 2 4 := fun t => c638 h _x6 h6 t h2 _x17 _x18
  have h8 : ¬ p false 2 3 := fun t => c626 h _x6 h6 t _x17 h2 h4
  have h9 : ¬ p false 2 6 := fun t => c9251 h h6 t _x17 _x18 _x6 _x40 _x26 _x29
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h13 : ¬ p true 3 4 := fun t => c39 h _x26 _x22 _x29 t h10 _x35
  have h14 : ¬ p true 1 4 := fun t => c119 h _x26 h5 h11 h10 t h1
  have h15 : ¬ p true 0 4 := fun t => c113 h t h5 _x29 h1 _x35 h10
  have h16 : ¬ p true 3 6 := fun t => c283 h _x26 _x22 _x29 t h12 _x35
  have h17 : ¬ p true 5 6 := fun t => c349 h _x26 h5 _x29 h0 h12 t
  have h18 : ¬ p true 0 6 := fun t => c351 h t h5 _x29 h1 _x35 h12
  exact c1849 h h15 h14 h13 _x40 h18 _x32 h16 h17
theorem c9274 (_x15 : p false 2 6) (_x2 : ¬ p false 0 2) (_x8 : ¬ p false 1 3) (_x4 : p false 0 4) (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) : False := by
  have h0 : ¬ p false 2 4 := fun t => c694 h _x6 _x3 _x17 _x19 t _x15
  have h1 : ¬ p false 2 3 := fun t => c724 h _x6 _x4 _x19 _x17 t _x15
  exact c1186 h _x1 _x8 _x9 _x10 _x2 h1 h0 _x14
theorem c9275 (_x2 : ¬ p false 0 2) (_x8 : ¬ p false 1 3) (_x25 : ¬ p true 0 4) (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : ¬ p false 1 5 := fun t => c9208 h t _x6 _x14 _x1 _x40 _x26 _x29
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : ¬ p false 2 6 := fun t => c9274 h t _x2 _x8 h0 _x9 _x3 _x17 h2 _x6 _x14 _x1 h5
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c1184 h _x1 _x8 _x9 h2 _x2 t _x14 h8)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c1183 h _x1 _x8 _x9 h2 _x2 t _x14 h8)
  have h12 : ¬ p true 3 6 := fun t => c283 h _x26 h4 _x29 t h9 h3
  have h13 : ¬ p true 3 5 := fun t => c5792 h h10 _x29 t h7
  have h14 : ¬ p false 5 6 := fun t => c670 h _x6 _x3 h10 h11 h5 t
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p true 0 3 := fun t => c349 h _x26 t _x29 _x28 h9 h15
  have h17 : ¬ p true 2 3 := fun t => c277 h _x26 h4 _x29 t h9 h15
  have h18 : ¬ p true 2 4 := fun t => c397 h _x26 h4 h1 t h9 h15
  exact c1643 h h16 h17 h13 h12 _x25 h18 _x40 h6
theorem c9276 (_x25 : ¬ p true 0 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p false 1 4 := fun t => c574 h _x6 _x3 _x17 h0 t _x11
  have h2 : ¬ p false 1 5 := fun t => c9208 h t _x6 _x14 _x1 _x40 _x26 _x29
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 1 3 := fun t => c604 h _x6 h5 h0 _x17 t _x11
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c9275 h t h6 _x25 h1 _x3 _x17 _x28 _x6 _x14 _x1 _x40 _x26 _x29)
  have h8 : ¬ p false 2 6 := fun t => c664 h _x3 h7 t h4 h0 _x17
  have h9 : ¬ p false 2 4 := fun t => c638 h _x6 h7 t h0 _x17 _x18
  have h10 : ¬ p false 2 3 := fun t => c626 h _x6 h7 t _x17 h0 h4
  exact c1182 h _x1 h6 h1 h2 h10 h9 _x14 h8
theorem c9277 (_x42 : ¬ p true 5 6) (_x24 : ¬ p true 0 3) (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c1742 h _x24 _x33 _x37 _x38 _x32 t _x41 _x42)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c1744 h _x24 _x33 _x37 _x38 t _x32 _x41 _x42)
  exact c471 h h1 _x25 _x30 _x31 _x35 h0
theorem c9278 (_x34 : p true 2 4) (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x32 : ¬ p true 1 6) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c113 h _x25 t _x29 _x31 _x35 _x34
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c9277 h t h0 _x38 _x33 _x37 _x25 _x30 _x32 _x35 _x31 _x41)
  have h2 : ¬ p true 2 6 := fun t => c415 h _x25 _x22 _x31 h1 t _x34
  exact c6896 h h1 _x38 _x33 h2 h0 _x41 _x34 _x25 _x28 _x35 _x30 _x22 _x37
theorem c9279 (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p false 1 5 := fun t => c9208 h t _x6 _x14 _x1 _x40 _x26 _x29
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c9244 h t _x18 _x7 _x6 _x14 _x1 _x40 _x26 _x29)
  have h9 : ¬ p true 1 6 := fun t => c9260 h t _x18 _x7 _x6 _x14 _x1 _x40 _x26 _x29
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c9273 h t h9 h8 _x18 _x7 h1 _x6 h2 h3 _x40 _x26 _x29)
  have h12 : ¬ p false 1 4 := fun t => c574 h _x6 h11 h8 h5 t h10
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c9276 h t h11 h10 h8 _x18 h0 _x6 _x14 _x1 _x40 _x26 _x29)
  have h15 : ¬ p true 3 4 := fun t => c139 h _x26 h14 t _x29 h0 h2
  have h16 : ¬ p true 2 3 := fun t => c133 h _x26 h14 h13 _x29 t h2
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h18 : ¬ p false 0 2 := fun t => c626 h _x6 t h17 h8 h5 h7
  have h19 : p true 0 2 := Classical.byContradiction (fun t => c2 h h18 t)
  have h20 : ¬ p true 3 5 := fun t => c103 h h14 h19 h2 t _x29 h13
  have h21 : ¬ p true 2 4 := fun t => c9278 h t h20 h16 h15 h14 h13 h9 h0 h2 h3 h4 h6 _x29
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  have h23 : ¬ p false 2 6 := fun t => c694 h _x6 h11 h8 h5 h22 t
  have h24 : ¬ p false 5 6 := fun t => c670 h _x6 h11 h17 h22 h5 t
  have h25 : p true 2 6 := Classical.byContradiction (fun t => c15 h h23 t)
  have h26 : p true 5 6 := Classical.byContradiction (fun t => c21 h h24 t)
  exact c469 h _x26 h14 h13 h0 h25 h26
theorem c9280 (_x32 : p true 1 6) (_x17 : ¬ p false 3 5) (_x39 : p true 3 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h0 _x29 t _x17)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p true 2 6 := fun t => c283 h _x26 h3 _x29 _x39 t h4
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p true 2 3 := fun t => c303 h _x26 h3 _x32 _x39 t h4
  have h10 : ¬ p true 0 3 := fun t => c367 h _x26 t _x39 _x32 h0 h4
  have h11 : ¬ p true 0 2 := fun t => c319 h _x26 t h0 _x32 _x39 h2
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h15 : ¬ p false 1 3 := fun t => c202 h _x6 h14 h12 t h1 h8
  have h16 : ¬ p false 0 5 := fun t => c678 h t h13 h12 h6 h8 _x19
  have h17 : ¬ p false 1 6 := fun t => c5205 h t h13 _x26 h6 _x6 h1 h0 h12 _x29 h2
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c1330 h _x1 _x7 h15 h17 h16 _x14 _x17 t)
  have h19 : ¬ p false 3 4 := fun t => c6424 h _x19 _x7 _x1 h15 h8 _x14 h17 t h6 h13 h12 h14 _x17
  have h20 : ¬ p false 2 4 := fun t => c670 h _x6 h13 h12 t _x19 h18
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c16 h h19 t)
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  exact c39 h _x26 h3 _x29 h21 h22 h4
theorem c9281 (_x24 : p true 0 3) (_x32 : ¬ p true 1 6) (_x9 : p false 1 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : ¬ p true 0 6 := fun t => c375 h t _x26 _x35 _x28 _x29 _x39
  have h2 : ¬ p true 2 6 := fun t => c283 h _x26 _x22 _x29 _x39 t _x35
  have h3 : ¬ p true 5 6 := fun t => c269 h _x24 _x22 _x28 _x35 t _x39
  have h4 : ¬ p true 2 3 := fun t => c9035 h h2 h3 _x29 _x26 h1 t _x38 _x22 _x28 _x24 _x35 _x32 _x40
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : ¬ p true 0 2 := fun t => c5792 h h5 _x29 _x38 t
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p false 3 4 := fun t => c206 h _x6 h7 h5 t _x9 h0
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : ¬ p true 2 4 := fun t => c39 h _x26 _x22 _x29 h9 t _x35
  have h11 : ¬ p true 0 4 := fun t => c139 h _x26 t h9 _x29 _x28 _x35
  have h12 : ¬ p true 1 4 := fun t => c123 h _x26 _x24 h9 t _x28 _x35
  exact c1855 h h11 h12 h10 _x40 h1 _x32 h2 h3
theorem c9282 (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c139 h _x26 _x25 t _x29 _x28 _x35
  have h1 : ¬ p true 1 4 := fun t => c133 h _x26 _x25 t _x29 _x33 _x35
  have h2 : ¬ p true 2 4 := fun t => c135 h _x26 _x25 t _x28 _x29 _x38
  exact c1840 h h1 h2 h0 _x40 _x27 _x32 _x36 _x42
theorem c9283 (_x17 : ¬ p false 3 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p false 3 6 := fun t => c9279 h t _x7 _x6 _x14 _x1 _x40 _x26 _x29
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p true 2 6 := fun t => c283 h _x26 h0 _x29 h3 t h1
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 0 6 := fun t => c375 h t _x26 h1 h6 _x29 h3
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h6 _x29 t _x17)
  have h11 : ¬ p true 1 6 := fun t => c9280 h t _x17 h3 _x7 _x6 _x14 _x1 h8 _x26 _x29
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p true 0 3 := fun t => c9281 h t h11 h10 h9 h3 h6 _x6 h1 h0 _x40 _x26 _x29
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p false 2 3 := fun t => c5205 h h12 h14 _x26 h5 _x6 h10 h6 t _x29 h9
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h17 : ¬ p true 5 6 := fun t => c265 h _x26 h0 h6 h16 h3 t
  have h18 : ¬ p true 0 4 := fun t => c9282 h t h17 h16 h11 h9 h7 h4 h6 h1 _x40 _x26 _x29
  have h19 : ¬ p true 0 2 := fun t => c9240 h h18 t h17 h7 h4 h11 h9 h1 h0 _x40 _x26 _x29
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h19)
  have h21 : ¬ p false 3 4 := fun t => c220 h h14 h20 h5 h12 h10 t
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c16 h h21 t)
  have h23 : ¬ p true 2 4 := fun t => c39 h _x26 h0 _x29 h22 t h1
  have h24 : ¬ p true 1 4 := fun t => c51 h _x26 h0 t h22 h16 h1
  exact c1855 h h18 h24 h23 _x40 h7 h11 h4 h17
theorem c9284 (_x32 : p true 1 6) (_x17 : p false 3 5) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c283 h _x26 _x22 _x29 _x39 t _x35
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : ¬ p true 0 6 := fun t => c375 h t _x26 _x35 _x28 _x29 _x39
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p true 2 3 := fun t => c303 h _x26 _x22 _x32 _x39 t _x35
  have h6 : ¬ p true 0 3 := fun t => c367 h _x26 t _x39 _x32 _x28 _x35
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h8 : ¬ p false 0 2 := fun t => c626 h _x6 t h7 _x17 _x19 h4
  have h9 : ¬ p false 0 4 := fun t => c724 h _x6 t _x19 _x17 h7 h1
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h12 : ¬ p true 3 5 := fun t => c5792 h h7 _x29 t h10
  have h13 : ¬ p true 5 6 := fun t => c285 h h10 _x22 _x29 _x39 t _x35
  have h14 : ¬ p true 3 4 := fun t => c139 h _x26 h11 t _x29 _x28 _x35
  exact c1743 h h6 h5 h14 h12 h2 h0 h3 h13
theorem c9285 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 3 6 := fun t => c9279 h t _x7 _x6 _x14 _x1 _x40 _x26 _x29
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c9283 h t _x7 _x6 _x14 _x1 _x40 _x26 _x29)
  have h7 : ¬ p true 1 6 := fun t => c9284 h t h6 h5 h3 _x6 h2 h1 h0 _x26 _x29
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : ¬ p true 2 6 := fun t => c283 h _x26 h1 _x29 h5 t h2
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h12 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c9270 h h10 _x2 t h7 h6 _x7 _x6 h2 h1 _x40 _x26 _x29)
  have h15 : ¬ p true 5 6 := fun t => c285 h h13 h1 _x29 h5 t h2
  have h16 : ¬ p false 2 4 := fun t => c694 h _x6 h14 h6 h0 t h10
  have h17 : ¬ p false 1 4 := fun t => c574 h _x6 h14 h6 h0 t h8
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h20 : ¬ p true 3 4 := fun t => c39 h _x26 h1 _x29 t h18 h2
  have h21 : ¬ p true 3 5 := fun t => c91 h _x26 h13 h18 h19 _x29 t
  have h22 : ¬ p true 0 3 := fun t => c111 h _x26 t _x29 h19 h18 h2
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c1742 h h22 t h20 h21 h7 h9 h12 h15)
  have h24 : ¬ p true 0 4 := fun t => c137 h _x26 t h18 h23 _x29 h11
  have h25 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h24)
  have h26 : p false 1 3 := Classical.byContradiction (fun t => c9275 h _x2 t h24 h17 h14 h6 h3 _x6 _x14 _x1 _x40 _x26 _x29)
  exact c604 h _x6 h25 h0 h6 h26 h8
theorem c9286 (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x2 : p false 0 2) (_x32 : ¬ p true 1 6) (_x17 : p false 3 5) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 0 3 := fun t => c664 h t _x2 h2 h4 h1 _x17
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : ¬ p false 3 4 := fun t => c666 h h7 _x2 h2 h0 _x17 t
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : ¬ p true 2 4 := fun t => c39 h _x26 _x22 _x29 h9 t _x35
  have h11 : ¬ p true 1 4 := fun t => c123 h _x26 h6 h9 t _x28 _x35
  exact c1855 h _x25 h11 h10 _x40 _x27 _x32 _x36 _x42
theorem c9287 (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p false 3 6 := fun t => c9279 h t _x7 _x6 _x14 _x1 _x40 _x26 _x29
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p true 2 6 := fun t => c283 h _x26 h1 _x29 h8 t h0
  have h10 : ¬ p true 0 6 := fun t => c375 h t _x26 h0 h6 _x29 h8
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c9283 h t _x7 _x6 _x14 _x1 _x40 _x26 _x29)
  have h13 : ¬ p true 1 6 := fun t => c9284 h t h12 h8 h6 _x6 h0 h1 h3 _x26 _x29
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c9285 h t _x7 _x6 _x14 _x1 _x40 _x26 _x29)
  have h15 : ¬ p false 0 3 := fun t => c664 h t h14 h11 h5 h3 h12
  have h16 : ¬ p false 2 3 := fun t => c626 h _x6 h14 t h12 h3 h5
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h19 : ¬ p true 5 6 := fun t => c269 h h17 h1 h6 h0 t h8
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c9286 h t h19 h14 h13 h12 h10 h9 h6 h0 h1 _x40 _x26 _x29)
  have h21 : ¬ p true 3 4 := fun t => c139 h _x26 h20 t _x29 h6 h0
  have h22 : ¬ p true 1 4 := fun t => c133 h _x26 h20 t _x29 h18 h0
  have h23 : ¬ p true 2 4 := fun t => c113 h h20 h17 _x29 h2 h0 t
  exact c1840 h h22 h23 h21 _x40 h10 h13 h9 h19
theorem c9288 (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x27 : ¬ p true 0 6) (_x39 : ¬ p true 3 6) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c1853 h _x25 t _x34 _x40 _x27 _x36 _x39 _x42)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c1843 h _x25 _x34 t _x40 _x27 _x36 _x39 _x42)
  exact c53 h _x23 _x22 h0 h1 _x38 _x35
theorem c9289 (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x27 : ¬ p true 0 6) (_x39 : ¬ p true 3 6) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c9288 h t _x25 _x42 _x36 _x27 _x39 _x23 _x38 _x35 _x22 _x40)
  have h1 : ¬ p true 3 4 := fun t => c39 h _x26 _x22 _x29 t h0 _x35
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c1848 h _x25 t h1 _x40 _x27 _x36 _x39 _x42)
  exact c91 h _x26 _x23 h0 h2 _x29 _x38
theorem c9290 (_x23 : p true 0 2) (_x32 : p true 1 6) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : ¬ p true 3 6 := fun t => c305 h _x23 _x22 _x32 t _x38 _x35
  have h2 : ¬ p true 0 6 := fun t => c335 h t _x23 _x35 _x38 _x29 _x32
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h4 : ¬ p true 2 6 := fun t => c339 h _x26 _x23 t _x32 _x29 _x38
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h6 : ¬ p true 5 6 := fun t => c325 h _x26 _x23 h5 _x29 _x32 t
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c9289 h t h6 h4 h2 h1 _x23 _x38 _x35 _x22 _x40 _x26 _x29)
  have h8 : ¬ p true 3 4 := fun t => c59 h h7 _x22 h0 _x35 h5 t
  have h9 : ¬ p true 2 4 := fun t => c43 h h7 _x22 _x29 _x38 _x35 t
  exact c8958 h h8 _x38 _x35 h6 h9 h4 h1 _x32 _x23 _x40 _x29
theorem c9291 (_x42 : ¬ p true 5 6) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x27 : ¬ p true 0 6) (_x39 : ¬ p true 3 6) (_x33 : p true 2 3) (_x25 : ¬ p true 0 4) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c1853 h _x25 t _x34 _x40 _x27 _x36 _x39 _x42)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c1843 h _x25 _x34 t _x40 _x27 _x36 _x39 _x42)
  exact c51 h _x26 _x22 h0 h1 _x33 _x35
theorem c9292 (_x34 : ¬ p true 2 4) (_x8 : ¬ p false 1 3) (_x27 : ¬ p true 0 6) (_x33 : p true 2 3) (_x25 : ¬ p true 0 4) (_x2 : p false 0 2) (_x32 : p true 1 6) (_x17 : ¬ p false 3 5) (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 2 6 := fun t => c299 h _x26 h1 _x32 t _x33 h0
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p true 3 6 := fun t => c303 h _x26 h1 _x32 t _x33 h4
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c9291 h t _x34 h2 _x27 h5 _x33 _x25 h4 h1 _x40 _x26)
  have h11 : ¬ p true 0 3 := fun t => c307 h t h1 _x32 h10 h4 _x33
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : ¬ p false 1 4 := fun t => c248 h h7 h12 h6 h3 _x7 t
  have h14 : ¬ p false 1 6 := fun t => c246 h h7 h12 h6 t _x7 h9
  have h15 : ¬ p false 0 5 := fun t => c698 h t h12 h6 h3 h9 h8
  have h16 : ¬ p false 5 6 := fun t => c640 h h12 _x2 h9 h8 t h6
  exact c1320 h _x1 _x8 h13 h14 h15 _x14 _x17 h16
theorem c9293 (_x33 : p true 2 3) (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p true 0 2 := fun t => c9290 h t _x32 h3 h2 h1 _x40 _x26 _x29
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c9287 h t _x6 _x14 _x1 _x40 _x26 _x29)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p true 3 6 := fun t => c303 h _x26 h1 _x32 t _x33 h2
  have h10 : ¬ p true 0 6 := fun t => c377 h t _x26 h2 _x33 _x29 _x32
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h12 : ¬ p false 1 3 := fun t => c192 h h0 h5 h6 t h11 h8
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c9292 h t h12 h10 _x33 _x25 h5 _x32 _x17 h6 _x14 _x1 _x40 _x26)
  have h14 : ¬ p true 3 4 := fun t => c39 h _x26 h1 _x29 t h13 h2
  have h15 : ¬ p true 1 4 := fun t => c47 h _x26 h1 t h13 _x33 h3
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  exact c194 h _x6 h5 h6 h17 h16 h11
theorem c9294 (_x21 : p false 5 6) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c430 h _x6 _x2 _x7 t _x19 _x21
  have h1 : ¬ p false 1 6 := fun t => c440 h _x4 _x2 _x7 t _x21 _x19
  have h2 : ¬ p false 3 6 := fun t => c632 h _x4 _x2 _x12 t _x21 _x19
  exact c7987 h _x21 _x10 h2 _x12 h1 _x19 _x1 _x2 _x29 h0 _x17
theorem c9295 (_x18 : p false 3 6) (_x21 : ¬ p false 5 6) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x32 : p true 1 6) (_x17 : ¬ p false 3 5) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : ¬ p false 1 3 := fun t => c192 h _x4 _x2 _x7 t _x18 _x20
  have h2 : ¬ p false 1 4 := fun t => c250 h _x6 _x4 t _x7 _x12 _x18
  have h3 : ¬ p false 0 5 := fun t => c630 h t _x2 _x12 _x18 _x20 _x19
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c1320 h _x1 h1 h2 t h3 _x14 _x17 _x21)
  have h6 : ¬ p false 0 3 := fun t => c236 h _x4 t _x12 _x7 h5 _x20
  have h7 : ¬ p false 3 4 := fun t => c198 h _x4 _x2 _x7 h5 _x18 t
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  exact c565 h _x26 h8 h9 h4 _x32 h0
theorem c9296 (_x37 : ¬ p true 3 4) (_x36 : ¬ p true 2 6) (_x21 : ¬ p false 5 6) (_x33 : ¬ p true 2 3) (_x25 : ¬ p true 0 4) (_x23 : ¬ p true 0 2) (_x32 : p true 1 6) (_x17 : ¬ p false 3 5) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h6 : ¬ p false 3 6 := fun t => c9295 h t _x21 h5 h4 h3 _x32 _x17 _x7 _x6 _x14 _x1 h2 h1 _x26
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c1503 h _x23 t _x33 _x36 _x25 _x37 _x40 _x41)
  have h11 : ¬ p false 1 3 := fun t => c258 h _x6 h4 h9 t _x7 h0
  have h12 : ¬ p false 0 5 := fun t => c740 h _x6 t h2 h9 h5 h0
  have h13 : ¬ p false 0 3 := fun t => c6890 h h11 _x14 _x6 _x21 _x17 t h12 h3 h1 h0 _x1 h9
  have h14 : ¬ p true 0 3 := fun t => c367 h _x26 t h7 _x32 h10 h8
  exact c3 h h13 h14
theorem c9297 (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 0 2 := fun t => c9290 h t _x32 h2 h1 h0 _x40 _x26 _x29
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c9287 h t _x6 _x14 _x1 _x40 _x26 _x29)
  have h6 : ¬ p false 1 5 := fun t => c9208 h t _x6 _x14 _x1 _x40 _x26 _x29
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : ¬ p true 2 3 := fun t => c9293 h t _x25 _x32 _x17 _x6 _x14 _x1 _x40 _x26 _x29
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c9294 h t h12 h10 h4 _x17 h5 h6 _x6 _x1 h7 _x29
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : ¬ p false 3 6 := fun t => c9295 h t h13 h12 h10 h4 _x32 _x17 h5 _x6 _x14 _x1 h7 h9 _x26
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : ¬ p true 2 6 := fun t => c283 h _x26 h0 _x29 h16 t h1
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c9296 h t h17 h13 h11 _x25 h3 _x32 _x17 h5 _x6 _x14 _x1 _x40 h8 _x26)
  have h19 : ¬ p true 1 4 := fun t => c517 h _x26 h0 t h18 h16 h14
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h21 : p true 1 2 := Classical.byContradiction (fun t => c1504 h h3 t h11 h17 _x25 h19 _x40 h8)
  have h22 : ¬ p false 0 3 := fun t => c234 h _x6 t h12 h5 h20 h9
  have h23 : ¬ p true 0 3 := fun t => c367 h _x26 t h16 _x32 h21 h1
  exact c3 h h22 h23
theorem c9298 (_x33 : p true 2 3) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x32 : p true 1 6) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c303 h _x26 _x22 _x32 t _x33 _x35
  have h1 : ¬ p true 3 4 := fun t => c59 h _x25 _x22 _x31 _x35 _x33 t
  have h2 : ¬ p true 1 4 := fun t => c133 h _x26 _x25 t _x29 _x33 _x35
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  exact c194 h _x6 _x2 _x7 h5 h4 h3
theorem c9299 (_x18 : p false 3 6) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x32 : p true 1 6) (_x17 : ¬ p false 3 5) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 5 6 := fun t => c622 h _x6 _x2 _x12 _x16 _x19 t
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : ¬ p false 1 3 := fun t => c190 h _x6 _x2 _x7 t _x16 _x20
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p false 0 5 := fun t => c630 h t _x2 _x12 _x18 _x20 _x19
  have h5 : ¬ p false 1 4 := fun t => c194 h _x6 _x2 _x7 t _x16 _x18
  have h6 : ¬ p false 0 3 := fun t => c6889 h h5 h2 _x14 h0 _x17 t h4 _x2 _x20 _x1 _x16
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  exact c577 h _x25 h8 h3 h1 _x32 h7
theorem c9300 (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c9287 h t _x6 _x14 _x1 _x40 _x26 _x29)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 0 2 := fun t => c9290 h t _x32 h4 h2 h1 _x40 _x26 _x29
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c9297 h t _x32 _x17 _x6 _x14 _x1 _x40 _x26 _x29)
  have h8 : ¬ p true 2 3 := fun t => c9298 h t h7 h6 _x32 h3 _x6 h2 h1 h0 _x26 _x29
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h11 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h14 : ¬ p false 1 3 := fun t => c190 h _x6 h6 h3 t h13 h12
  have h15 : ¬ p false 5 6 := fun t => c622 h _x6 h6 h9 h13 h10 t
  have h16 : ¬ p false 3 6 := fun t => c9299 h t h13 h9 h7 h6 _x32 _x17 h3 _x6 _x14 _x1 h10 h12
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h18 : ¬ p true 2 6 := fun t => c283 h _x26 h1 _x29 h17 t h2
  have h19 : ¬ p true 1 4 := fun t => c5721 h h7 h10 _x26 h17 h13 t h3 h9 _x29 h4
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h21 : p true 1 2 := Classical.byContradiction (fun t => c1502 h h5 t h8 h18 h19 _x37 _x40 h11)
  have h22 : ¬ p false 0 5 := fun t => c740 h _x6 t h10 h13 h9 h20
  have h23 : ¬ p false 0 3 := fun t => c6890 h h14 _x14 _x6 h15 _x17 t h22 h6 h12 h20 _x1 h13
  have h24 : ¬ p true 0 3 := fun t => c367 h _x26 t h17 _x32 h21 h2
  exact c3 h h23 h24
theorem c9301 (_x32 : p true 1 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c9287 h t _x6 _x14 _x1 _x40 _x26 _x29)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : ¬ p true 0 2 := fun t => c9290 h t _x32 h0 h2 h3 _x40 _x26 _x29
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c9297 h t _x32 _x17 _x6 _x14 _x1 _x40 _x26 _x29)
  have h9 : ¬ p true 2 4 := fun t => c43 h h8 h3 _x29 h0 h2 t
  have h10 : ¬ p true 2 3 := fun t => c9298 h t h8 h7 _x32 h1 _x6 h2 h3 h4 _x26 _x29
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c9300 h t _x32 _x17 _x6 _x14 _x1 _x40 _x26 _x29)
  have h12 : ¬ p true 1 2 := fun t => c139 h _x26 h8 h11 _x29 t h2
  have h13 : ¬ p true 3 6 := fun t => c601 h _x26 h8 h11 t _x32 h4
  have h14 : ¬ p true 5 6 := fun t => c597 h _x26 h8 h11 _x29 _x32 t
  have h15 : ¬ p true 0 6 := fun t => c599 h t h8 h11 h0 h4 _x32
  exact c1608 h h6 h12 h10 h9 h15 h13 h5 h14
theorem c9302 (_x27 : ¬ p true 0 6) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) (_x37 : ¬ p true 3 4) (_x33 : p true 2 3) (_x25 : ¬ p true 0 4) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 4 := fun t => c9106 h t _x39 _x27 _x42 _x22 _x33 _x38 _x35 _x32 _x40 _x26 _x29
  exact c1844 h _x25 h0 _x37 _x40 _x27 _x32 _x39 _x42
theorem c9303 (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) (_x37 : ¬ p true 3 4) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c9302 h t _x39 _x42 _x37 h1 _x25 _x32 _x38 _x35 _x22 _x40 _x26 _x29)
  have h4 : ¬ p true 2 6 := fun t => c279 h h3 _x22 _x29 _x38 _x35 t
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c1842 h _x25 t _x37 _x40 _x32 h4 _x39 _x42)
  exact c8245 h _x38 _x42 _x32 h5 _x23 _x22 _x39 h4 _x25 h2 _x26 _x29
theorem c9304 (_x42 : ¬ p true 5 6) (_x37 : ¬ p true 3 4) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c9303 h t _x42 _x37 _x23 _x25 _x32 _x38 _x35 _x22 _x40 _x26 _x29)
  have h2 : ¬ p true 2 6 := fun t => c283 h _x26 _x22 _x29 h1 t _x35
  have h3 : ¬ p true 0 6 := fun t => c331 h t _x23 _x35 h0 _x29 h1
  exact c9240 h _x25 _x23 _x42 h3 h2 _x32 _x38 _x35 _x22 _x40 _x26 _x29
theorem c9305 (_x37 : ¬ p true 3 4) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c9304 h t _x37 _x23 _x25 _x32 _x38 _x35 _x22 _x40 _x26 _x29)
  have h4 : ¬ p true 3 6 := fun t => c297 h _x23 _x22 h2 h3 t h1
  have h5 : ¬ p true 2 6 := fun t => c277 h _x26 _x22 _x29 h1 t h3
  have h6 : ¬ p true 0 6 := fun t => c275 h t _x22 _x29 h1 _x35 h3
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c1851 h _x25 t _x37 _x40 h6 _x32 h5 h4)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c1846 h _x25 t _x37 _x40 h6 _x32 h5 h4)
  exact c91 h _x26 _x23 h8 h7 _x29 _x38
theorem c9306 (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c1852 h _x25 _x30 _x34 _x40 _x32 t _x39 _x42)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c1854 h _x25 _x30 _x34 _x40 t _x32 _x39 _x42)
  exact c279 h h1 _x22 _x29 _x38 _x35 h0
theorem c9307 (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c9305 h t _x23 _x25 _x32 _x38 _x35 _x22 _x40 _x26 _x29)
  have h1 : ¬ p true 1 4 := fun t => c53 h _x23 _x22 t h0 _x38 _x35
  have h2 : ¬ p true 2 4 := fun t => c39 h _x26 _x22 _x29 h0 t _x35
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c9306 h t _x42 h1 h2 _x25 _x32 _x38 _x35 _x22 _x40 _x29)
  have h5 : ¬ p true 2 6 := fun t => c283 h _x26 _x22 _x29 h4 t _x35
  have h6 : ¬ p true 0 6 := fun t => c331 h t _x23 _x35 h3 _x29 h4
  exact c9240 h _x25 _x23 _x42 h6 h5 _x32 _x38 _x35 _x22 _x40 _x26 _x29
theorem c9308 (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c9305 h t _x23 _x25 _x32 _x38 _x35 _x22 _x40 _x26 _x29)
  have h4 : ¬ p true 2 4 := fun t => c39 h _x26 _x22 _x29 h3 t _x35
  have h5 : ¬ p true 1 4 := fun t => c53 h _x23 _x22 t h3 _x38 _x35
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c9307 h t _x23 _x25 _x32 _x38 _x35 _x22 _x40 _x26 _x29)
  have h7 : ¬ p true 3 6 := fun t => c297 h _x23 _x22 h0 h6 t h2
  have h8 : ¬ p true 2 6 := fun t => c277 h _x26 _x22 _x29 h2 t h6
  have h9 : ¬ p true 0 6 := fun t => c275 h t _x22 _x29 h2 _x35 h6
  exact c1856 h _x25 h5 h4 _x40 h9 _x32 h8 h7
theorem c9309 (_x16 : p false 3 4) (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x11 : p false 1 6) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c190 h _x6 _x2 _x7 t _x16 _x20
  have h1 : ¬ p false 2 3 := fun t => c260 h _x6 _x4 _x16 t _x7 _x11
  have h2 : ¬ p false 0 3 := fun t => c200 h t _x2 _x7 _x11 _x20 _x16
  have h3 : ¬ p false 3 6 := fun t => c198 h _x4 _x2 _x7 _x11 t _x16
  exact c1680 h h2 h0 h1 h3 _x5 _x10 _x14 _x21
theorem c9310 (_x39 : ¬ p true 3 6) (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x23 : ¬ p true 0 2) (_x4 : p false 0 4) (_x32 : ¬ p true 1 6) (_x17 : ¬ p false 3 5) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : ¬ p false 3 4 := fun t => c9309 h t _x21 _x5 h4 _x4 h3 _x7 _x10 _x6 _x14 h2
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : ¬ p true 2 4 := fun t => c39 h _x26 _x22 _x29 h6 t h0
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h12 : ¬ p false 1 3 := fun t => c192 h _x4 h4 _x7 t h11 h2
  have h13 : ¬ p false 0 3 := fun t => c246 h _x4 t h11 h3 _x7 h8
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c1685 h h13 h12 t h5 _x5 _x10 _x14 _x21)
  have h15 : ¬ p true 1 2 := fun t => c9238 h h14 h3 _x17 h11 t _x6 h0 _x26 _x29
  have h16 : ¬ p false 1 4 := fun t => c208 h _x4 h4 h14 h11 h3 t
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p true 2 3 := fun t => c51 h _x26 _x22 h17 h6 t h0
  have h19 : ¬ p true 0 6 := fun t => c515 h t _x22 h17 h6 h10 h9
  exact c1611 h _x23 h15 h18 h7 h19 _x32 _x39 h1
theorem c9311 (_x18 : p false 3 6) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x16 : ¬ p false 3 4) (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x11 : p false 1 6) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c192 h _x4 _x2 _x7 t _x18 _x20
  have h1 : ¬ p false 0 3 := fun t => c246 h _x4 t _x18 _x11 _x7 _x13
  exact c1685 h h1 h0 _x12 _x16 _x5 _x10 _x14 _x21
theorem c9312 (_x12 : ¬ p false 2 3) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x16 : ¬ p false 3 4) (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x11 : p false 1 6) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 3 6 := fun t => c9311 h t _x12 _x13 _x16 _x21 _x5 _x2 _x4 _x11 _x7 _x10 _x14 _x20
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1665 h t _x12 _x16 h0 _x5 _x10 _x14 _x21)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c1670 h t _x12 _x16 h0 _x5 _x10 _x14 _x21)
  exact c232 h _x4 h2 h1 _x11 _x15 _x13
theorem c9313 (_x25 : ¬ p true 0 4) (_x32 : ¬ p true 1 6) (_x17 : ¬ p false 3 5) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p true 0 2 := fun t => c9308 h t _x25 _x32 h1 h2 _x22 _x40 _x26 _x29
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c438 h t h8 _x7 h0 h5 h3
  have h10 : ¬ p false 5 6 := fun t => c440 h h6 h8 _x7 h0 t h3
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p false 3 4 := fun t => c9309 h t h10 h9 h8 h6 h0 _x7 _x10 _x6 _x14 h5
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 2 4 := fun t => c39 h _x26 _x22 _x29 h13 t h2
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c9310 h t h10 h9 h7 h6 _x32 _x17 _x7 _x10 _x6 _x14 _x22 _x26 _x29)
  have h17 : ¬ p true 2 6 := fun t => c283 h _x26 _x22 _x29 h16 t h2
  have h18 : ¬ p true 1 4 := fun t => c517 h _x26 _x22 t h13 h16 h11
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c9312 h t h19 h15 h12 h10 h9 h8 h6 h0 _x7 _x10 _x14 h5)
  have h22 : ¬ p false 0 3 := fun t => c236 h h6 t h21 _x7 h0 h5
  have h23 : ¬ p false 1 3 := fun t => c204 h h6 h8 h21 t h0 h5
  have h24 : ¬ p false 3 6 := fun t => c208 h h6 h8 h21 t h0 h20
  exact c1675 h h22 h23 h12 h24 h9 _x10 _x14 h10
theorem c9314 (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c1839 h _x30 _x34 _x37 _x40 t _x32 _x39 _x42)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c1837 h _x30 _x34 _x37 _x40 _x32 t _x39 _x42)
  exact c279 h h0 _x22 _x29 _x38 _x35 h1
theorem c9315 (_x39 : ¬ p true 3 6) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x23 : p true 0 2) (_x34 : ¬ p true 2 4) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c9314 h t _x39 _x30 _x37 _x34 _x32 _x38 _x35 _x22 _x40 _x29)
  have h3 : ¬ p true 2 6 := fun t => c281 h _x23 _x22 _x29 _x38 h2 t
  have h4 : ¬ p true 0 6 := fun t => c275 h t _x22 _x29 h1 _x35 h2
  exact c1841 h _x30 _x34 _x37 _x40 h4 _x32 h3 _x39
theorem c9316 (_x23 : p true 0 2) (_x25 : p true 0 4) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 4 := fun t => c43 h _x25 _x22 _x29 _x38 _x35 t
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h2 : ¬ p true 3 4 := fun t => c99 h _x25 _x23 _x35 h1 _x29 t
  have h3 : ¬ p true 1 4 := fun t => c103 h _x25 _x23 _x35 _x38 _x29 t
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c9315 h t h3 h2 _x23 h0 _x32 _x38 _x35 _x22 _x40 _x29)
  have h5 : ¬ p true 2 6 := fun t => c283 h _x26 _x22 _x29 h4 t _x35
  have h6 : ¬ p true 0 6 := fun t => c331 h t _x23 _x35 h1 _x29 h4
  have h7 : ¬ p true 5 6 := fun t => c285 h _x23 _x22 _x29 h4 t _x35
  exact c1840 h h3 h0 h2 _x40 h6 _x32 h5 h7
theorem c9317 (_x39 : ¬ p true 3 6) (_x16 : p false 3 4) (_x23 : ¬ p true 0 2) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x32 : ¬ p true 1 6) (_x17 : ¬ p false 3 5) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : ¬ p false 0 3 := fun t => c200 h t h2 _x7 h0 h1 _x16
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : ¬ p false 1 4 := fun t => c194 h _x6 h2 _x7 t _x16 h6
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : ¬ p true 1 2 := fun t => c7932 h t _x29 h7 _x17
  have h10 : ¬ p true 2 3 := fun t => c121 h _x25 h4 t _x35 _x31 h8
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c1607 h _x23 h9 h10 _x34 _x32 _x39 _x41 t)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c1611 h _x23 h9 h10 _x34 t _x32 _x39 _x41)
  exact c587 h h12 _x25 h8 _x29 h5 h11
theorem c9318 (_x21 : p false 5 6) (_x24 : p true 0 3) (_x16 : p false 3 4) (_x2 : p false 0 2) (_x25 : p true 0 4) (_x11 : p false 1 6) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x19 : p false 4 5) : False := by
  have h0 : ¬ p false 1 4 := fun t => c430 h _x6 _x2 _x7 t _x19 _x21
  have h1 : ¬ p false 2 3 := fun t => c742 h _x11 _x7 t _x16 _x19 _x21
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  exact c121 h _x25 _x24 h3 _x35 _x31 h2
theorem c9319 (_x16 : p false 3 4) (_x25 : p true 0 4) (_x32 : ¬ p true 1 6) (_x17 : ¬ p false 3 5) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 0 2 := fun t => c9316 h t _x25 _x32 h0 _x35 _x22 _x40 _x26 _x29
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 2 4 := fun t => c43 h _x25 _x22 _x29 h0 _x35 t
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 1 3 := fun t => c190 h _x6 h2 _x7 t _x16 h8
  have h10 : ¬ p false 0 3 := fun t => c200 h t h2 _x7 h4 h8 _x16
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c9317 h t _x16 h1 h3 _x25 _x32 _x17 _x7 _x6 _x35 h5 h7 _x29)
  have h13 : ¬ p true 2 6 := fun t => c283 h _x26 _x22 _x29 h12 t _x35
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h15 : ¬ p false 5 6 := fun t => c9318 h t h11 _x16 h2 _x25 h4 _x7 _x6 _x35 h5 h6
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : ¬ p true 1 4 := fun t => c589 h _x26 _x25 t _x29 h12 h16
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h19 : ¬ p false 3 6 := fun t => c194 h _x6 h2 _x7 h18 _x16 t
  exact c8266 h h18 h15 h9 _x16 h14 _x10 h2 h4 _x6 h19 h6
theorem c9320 (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x28 : ¬ p true 1 2) (_x37 : p true 3 4) (_x23 : ¬ p true 0 2) (_x34 : ¬ p true 2 4) (_x32 : ¬ p true 1 6) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x31 : p true 1 5) (_x19 : p false 4 5) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c1609 h _x23 _x28 _x33 _x34 t _x32 _x41 _x42)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c1607 h _x23 _x28 _x33 _x34 _x32 t _x41 _x42)
  have h4 : ¬ p false 1 4 := fun t => c430 h _x6 h0 _x7 t _x19 h1
  have h5 : ¬ p true 1 4 := fun t => c613 h h2 _x26 _x31 t _x37 h3
  exact c9 h h4 h5
theorem c9321 (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c9287 h t _x6 _x14 _x1 _x40 _x26 _x29)
  have h1 : ¬ p false 1 5 := fun t => c9208 h t _x6 _x14 _x1 _x40 _x26 _x29
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p true 1 6 := fun t => c9301 h t _x17 _x6 _x14 _x1 _x40 _x26 _x29
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c9313 h t h8 _x17 h0 h1 _x6 _x14 h3 _x40 _x26 _x29)
  have h10 : ¬ p true 2 4 := fun t => c43 h h9 h3 _x29 h7 h2 t
  have h11 : ¬ p true 0 2 := fun t => c9316 h t h9 h8 h7 h2 h3 _x40 _x26 _x29
  have h12 : ¬ p false 3 4 := fun t => c9319 h t h9 h8 _x17 h0 h1 _x6 h2 h3 _x40 _x26 _x29
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 1 2 := fun t => c139 h _x26 h9 h13 _x29 t h2
  have h15 : ¬ p true 2 3 := fun t => c59 h h9 h3 h4 h2 t h13
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c9320 h t h15 h14 h13 h11 h10 h8 h0 _x6 h4 h5 h6 _x26)
  have h17 : ¬ p true 3 6 := fun t => c535 h h9 h3 h4 h16 t h13
  have h18 : ¬ p true 0 6 := fun t => c595 h t h9 h13 _x29 h4 h16
  exact c1611 h h11 h14 h15 h10 h18 h8 h17 h6
theorem c9322 (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c9321 h t _x6 _x14 _x1 _x40 _x26 _x29)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c9287 h t _x6 _x14 _x1 _x40 _x26 _x29)
  have h3 : ¬ p false 1 5 := fun t => c9208 h t _x6 _x14 _x1 _x40 _x26 _x29
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c9259 h _x2 t _x32 h1 h7 _x6 _x14 _x1 _x40 _x26 _x29)
  have h9 : ¬ p false 1 4 := fun t => c780 h t h2 h8 h7 h1 h6
  have h10 : ¬ p false 2 3 := fun t => c724 h _x6 h0 h6 h1 t h8
  have h11 : ¬ p false 0 3 := fun t => c9252 h h0 t _x2 h8 _x32 h1 h3 _x6 _x14 _x1 h6 _x26 _x29
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h15 : ¬ p true 2 4 := fun t => c111 h _x26 h14 _x29 h12 t h4
  have h16 : ¬ p true 0 6 := fun t => c377 h t _x26 h4 h13 _x29 _x32
  have h17 : ¬ p true 2 6 := fun t => c353 h _x26 h14 _x29 _x32 t h4
  exact c9291 h _x42 h15 h17 h16 _x39 h13 _x25 h4 h5 _x40 _x26
end A5.SevenCert
