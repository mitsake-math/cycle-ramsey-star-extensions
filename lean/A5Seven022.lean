import A5Seven021
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c4941 (_x34 : p true 2 4) (_x27 : p true 0 6) (_x28 : ¬ p true 1 2) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x25 : p true 0 4) : False := by
  have h0 : ¬ p true 3 4 := fun t => c719 h _x27 _x25 t _x38 _x35 _x36
  have h1 : ¬ p true 2 3 := fun t => c727 h _x26 _x25 _x41 _x36 t _x38
  have h2 : ¬ p true 0 3 := fun t => c693 h _x25 t _x38 _x35 _x36 _x41
  have h3 : ¬ p true 3 6 := fun t => c713 h _x26 _x25 _x34 _x36 t _x38
  have h4 : ¬ p true 1 5 := fun t => c4940 h t _x34 _x27 _x28 h1 _x38 _x41 _x35 _x36 _x25
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c4939 h h4 t h3 h0 _x28 h1 _x40 h2 _x35 _x36 _x25)
  have h6 : ¬ p true 1 6 := fun t => c473 h _x26 _x25 h5 t _x36 _x35
  have h7 : ¬ p true 0 1 := fun t => c403 h _x26 t h5 _x41 _x36 _x35
  exact c1250 h h7 _x28 h4 h6 h2 h1 h0 h3
theorem c4942 (_x10 : p false 1 5) (_x26 : p true 0 5) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x19 : ¬ p false 4 5) (_x18 : p false 3 6) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p true 1 2 := fun t => c4937 h t _x26 _x16 h4 _x18 _x38 h3 h2 h1 h0 _x2 _x1
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  have h7 : ¬ p true 2 3 := fun t => c727 h _x26 h0 h3 h1 t _x38
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p false 5 6 := fun t => c296 h _x2 _x1 _x10 t _x18 h8
  have h10 : ¬ p false 0 5 := fun t => c4933 h _x10 h8 h6 t _x16 _x8 _x19 _x18 _x15 _x4 _x2
  have h11 : ¬ p false 0 6 := fun t => c4938 h t h10 h9 _x10 h6 _x16 _x18 _x20 _x14 _x4 _x2 _x1
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h13 : ¬ p true 2 4 := fun t => c4941 h t h12 h5 _x26 h4 _x38 h3 h2 h1 h0
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c184 h _x2 _x1 t _x18 _x16 h14
  have h16 : ¬ p false 3 5 := fun t => c64 h _x2 _x1 _x10 t _x16 h14
  exact c2378 h _x20 _x1 h16 h10 _x19 h6 h15 h14 _x14 _x15 _x16
theorem c4943 (_x5 : p false 0 5) (_x11 : p false 1 6) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x10 : ¬ p false 1 5) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x18 : p false 3 6) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 5 6 := fun t => c324 h _x5 _x2 _x12 _x8 _x11 t
  have h1 : ¬ p false 3 5 := fun t => c318 h _x5 _x2 _x7 _x11 _x18 t
  exact c1777 h _x4 _x9 _x13 _x20 _x10 _x14 h1 h0
theorem c4944 (_x6 : p false 0 6) (_x10 : ¬ p false 1 5) (_x7 : p false 1 2) (_x26 : p true 0 5) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x18 : p false 3 6) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x36 : p true 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : ¬ p true 2 3 := fun t => c727 h _x26 h3 h1 _x36 t _x38
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p false 2 4 := fun t => c146 h _x6 _x1 _x7 t _x16 _x18
  have h8 : ¬ p false 1 4 := fun t => c194 h _x6 _x2 _x7 t _x16 _x18
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h10 : ¬ p true 1 6 := fun t => c481 h _x26 h3 h9 _x36 t h0
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : ¬ p false 0 5 := fun t => c4943 h t h11 h8 h7 _x10 _x7 h5 _x8 _x18 _x20 _x14 h2 _x2
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c2266 h h7 h2 t h8 _x2 h12 _x14 _x7 _x10 _x8 _x6)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c1780 h h2 h8 h7 _x20 h12 _x10 _x14 t)
  exact c4377 h _x7 _x6 _x38 h14 h13 h1 h6 h9 _x3 _x2
theorem c4945 (_x29 : ¬ p true 1 3) (_x19 : ¬ p false 4 5) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c4909 h t _x38 _x20 _x14 _x15 _x3 _x2 _x1)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c4922 h t _x29 _x19 _x38 _x20 _x14 _x15 _x3 _x2 _x1)
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c4936 h t _x29 _x19 _x38 _x20 _x14 _x15 _x3 _x2 _x1)
  have h10 : ¬ p true 1 2 := fun t => c4937 h t h9 h8 h0 h1 _x38 h2 h3 h4 h6 _x2 _x1
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h10)
  have h12 : ¬ p false 1 5 := fun t => c4942 h t h9 h8 h7 _x19 h1 _x38 _x20 _x14 _x15 h5 _x2 _x1
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : ¬ p false 0 6 := fun t => c4944 h t h12 h11 h9 h8 h7 h1 _x38 _x20 _x14 h4 _x3 _x2 _x1
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h16 : ¬ p true 2 4 := fun t => c4941 h t h15 h10 h9 h0 _x38 h2 h3 h4 h6
  have h17 : ¬ p true 1 4 := fun t => c471 h h15 h6 t h13 h3 h4
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h20 : ¬ p false 1 6 := fun t => c184 h _x2 _x1 t h1 h8 h18
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c4676 h _x15 h19 _x20 h20 h11 h12 _x14 _x19 h8 t _x2)
  exact c4136 h h19 _x19 h20 h18 h7 h8 _x14 h14 h21 _x2 _x1
theorem c4946 (_x16 : ¬ p false 3 4) (_x29 : p true 1 3) (_x40 : p true 4 5) (_x18 : p false 3 6) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x36 : p true 2 6) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : ¬ p true 1 2 := fun t => c785 h _x29 t _x36 h0 _x40 _x38
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 1 4 := fun t => c813 h t _x29 _x38 h3 _x36 h0
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h8 : ¬ p true 0 6 := fun t => c719 h t h6 h7 _x38 h3 _x36
  have h9 : ¬ p true 1 5 := fun t => c809 h t _x29 h7 h0 _x36 h3
  have h10 : ¬ p true 1 6 := fun t => c807 h t _x29 h7 _x40 h3 _x36
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h14 : ¬ p false 3 5 := fun t => c314 h h11 _x2 h2 h12 t _x18
  have h15 : ¬ p false 5 6 := fun t => c316 h _x3 _x2 h2 h12 t _x18
  have h16 : ¬ p false 2 4 := fun t => c212 h _x3 _x2 t h5 h13 _x18
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c1768 h _x4 h16 _x16 _x20 t _x14 h14 h15)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h20 : ¬ p true 2 3 := fun t => c3002 h h17 h0 t _x36 _x40 h19 _x38 h7 h3
  have h21 : ¬ p false 2 3 := fun t => c328 h h18 _x2 t _x18 h13 h12
  exact c12 h h21 h20
theorem c4947 (_x19 : ¬ p false 4 5) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c4909 h t _x38 _x20 _x14 _x15 _x3 _x2 _x1)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : ¬ p true 0 3 := fun t => c693 h h3 t _x38 h1 h4 h5
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c4945 h t _x19 _x38 _x20 _x14 _x15 _x3 _x2 _x1)
  have h9 : ¬ p true 1 4 := fun t => c813 h t h8 _x38 h1 h4 h5
  have h10 : ¬ p true 1 2 := fun t => c785 h h8 t h4 h5 h7 _x38
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h10)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c4946 h t h8 h7 h0 _x38 _x20 _x14 h4 h2 _x3 _x2)
  have h14 : ¬ p false 0 6 := fun t => c194 h t _x2 h12 h11 h13 h0
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h16 : ¬ p true 3 4 := fun t => c719 h h15 h3 t _x38 h1 h4
  have h17 : ¬ p true 2 3 := fun t => c725 h h15 h3 h7 _x38 t h4
  have h18 : ¬ p true 1 6 := fun t => c605 h h15 h3 h7 _x38 h8 t
  have h19 : ¬ p true 0 1 := fun t => c507 h h15 t h8 _x38 h7 h5
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c1255 h h19 h10 h9 h18 h6 h17 h16 t)
  have h22 : ¬ p false 2 4 := fun t => c184 h _x2 _x1 h20 h0 h13 t
  have h23 : ¬ p true 2 4 := fun t => c711 h h15 h3 t h1 _x38 h21
  exact c13 h h22 h23
theorem c4948 (_x28 : p true 1 2) (_x8 : p false 1 3) (_x16 : ¬ p false 3 4) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c4947 h t _x38 _x20 _x14 _x15 _x3 _x2 _x1)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c4909 h t _x38 _x20 _x14 _x15 _x3 _x2 _x1)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h7 : ¬ p true 1 5 := fun t => c783 h t _x28 h5 h3 h0 _x38
  have h8 : ¬ p true 1 6 := fun t => c767 h t _x28 h4 _x38 h0 h3
  have h9 : ¬ p true 0 5 := fun t => c4920 h _x28 t _x16 _x8 h2 _x38 _x20 _x14 h5 h6 _x2 _x1
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h13 : ¬ p false 1 4 := fun t => c578 h h12 _x3 h2 h11 t h1
  have h14 : ¬ p false 2 3 := fun t => c4912 h _x28 t h12 h0 h2 _x38 h3 h4 h5 _x2
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h16 : p false 1 2 := Classical.byContradiction (fun t => c1465 h t h14 _x14 _x15 h6 h13 _x16 _x20)
  have h17 : ¬ p true 5 6 := fun t => c787 h h15 _x28 h5 t _x38 h0
  have h18 : ¬ p false 5 6 := fun t => c316 h _x3 _x2 h16 h10 t h2
  exact c21 h h18 h17
theorem c4949 (_x26 : ¬ p true 0 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x18 : p false 3 6) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x36 : p true 2 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h5 : ¬ p true 0 6 := fun t => c719 h t h2 h4 _x38 h3 _x36
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h8 : ¬ p true 0 3 := fun t => c693 h h2 t _x38 h3 _x36 h7
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h10 : ¬ p false 1 4 := fun t => c618 h h6 h9 _x19 t h1 _x18
  have h11 : ¬ p false 5 6 := fun t => c312 h h9 _x2 h0 h1 _x18 t
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h14 : ¬ p true 1 6 := fun t => c839 h t h12 h4 _x38 h3 _x36
  have h15 : ¬ p true 0 2 := fun t => c667 h h2 t _x36 h13 _x38 h4
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c899 h h15 h8 _x26 h5 _x28 _x29 t h14)
  have h18 : ¬ p false 2 3 := fun t => c4921 h h9 h0 h16 h10 t _x16 h1 _x18 _x20 _x14 _x4 _x2
  have h19 : ¬ p true 2 3 := fun t => c847 h h17 h12 h7 _x36 t _x38
  exact c12 h h18 h19
theorem c4950 (_x5 : p false 0 5) (_x12 : p false 2 3) (_x7 : p false 1 2) (_x8 : p false 1 3) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x18 : p false 3 6) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x36 : p true 2 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : ¬ p true 0 6 := fun t => c719 h t h0 h2 _x38 h1 _x36
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : ¬ p false 1 4 := fun t => c618 h h4 _x5 _x19 t _x8 _x18
  have h6 : ¬ p false 1 6 := fun t => c4921 h _x5 _x7 t h5 _x12 _x16 _x8 _x18 _x20 _x14 _x4 _x2
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  exact c839 h h8 h7 h2 _x38 h1 _x36
theorem c4951 (_x29 : ¬ p true 1 3) (_x16 : ¬ p false 3 4) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h5 : ¬ p true 0 6 := fun t => c719 h t h1 h4 _x38 h2 h3
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c4947 h t _x38 _x20 _x14 _x15 _x3 _x2 _x1)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c4909 h t _x38 _x20 _x14 _x15 _x3 _x2 _x1)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : ¬ p true 1 2 := fun t => c4948 h t h10 _x16 _x38 _x20 _x14 _x15 _x3 _x2 _x1
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h11)
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c4949 h t h11 _x29 _x16 h7 h8 _x38 _x20 _x14 h3 h0 _x2)
  have h14 : ¬ p true 2 3 := fun t => c727 h h13 h1 h9 h3 t _x38
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p false 0 5 := fun t => c4950 h t h15 h12 h10 _x16 h7 h8 _x38 _x20 _x14 h3 h0 _x2
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c4917 h t h12 h16 h15 h6 _x16 h10 h8 _x20 _x14 h0 _x2 _x1)
  have h18 : ¬ p false 5 6 := fun t => c640 h _x3 _x2 h17 h7 t h8
  have h19 : ¬ p false 1 4 := fun t => c210 h h6 _x2 h17 t h10 h8
  have h20 : ¬ p false 1 5 := fun t => c96 h _x3 _x2 h17 h7 t h10
  exact c1775 h h0 h19 _x16 _x20 h16 h20 _x14 h18
theorem c4952 (_x16 : ¬ p false 3 4) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c4947 h t _x38 _x20 _x14 _x15 _x3 _x2 _x1)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c4909 h t _x38 _x20 _x14 _x15 _x3 _x2 _x1)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h8 : ¬ p true 0 6 := fun t => c719 h t h6 h7 _x38 h3 h4
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : p true 1 3 := Classical.byContradiction (fun t => c4951 h t _x16 _x38 _x20 _x14 _x15 _x3 _x2 _x1)
  have h11 : ¬ p true 1 4 := fun t => c813 h t h10 _x38 h3 h4 h2
  have h12 : ¬ p false 2 4 := fun t => c4905 h _x16 h0 h10 t _x38 _x20 h3 _x15 _x3 _x2 _x1
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h15 : ¬ p false 5 6 := fun t => c520 h _x3 _x1 h13 h0 t h1
  have h16 : ¬ p false 3 5 := fun t => c518 h h9 _x1 h13 h0 t h1
  have h17 : ¬ p false 0 5 := fun t => c3124 h _x38 h14 h4 h1 h0 h2 h3 h10 t _x3
  exact c1768 h h5 h12 _x16 _x20 h17 _x14 h16 h15
theorem c4953 (_x6 : p false 0 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x18 : p false 3 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 1 5 := fun t => c530 h _x6 _x1 t _x19 _x16 _x18
  have h2 : ¬ p false 5 6 := fun t => c502 h _x6 _x1 h0 _x16 _x19 t
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h1 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h5 : ¬ p true 0 1 := fun t => c409 h _x25 t h3 _x35 _x36 _x41
  have h6 : ¬ p true 0 5 := fun t => c489 h t _x25 _x41 _x36 _x28 h3
  have h7 : ¬ p true 3 4 := fun t => c783 h h3 _x28 _x36 _x41 t _x38
  have h8 : ¬ p true 0 2 := fun t => c437 h _x25 t _x28 h3 h4 _x41
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h10 : ¬ p false 1 6 := fun t => c538 h h9 _x1 t _x18 _x16 _x19
  have h11 : ¬ p false 1 4 := fun t => c618 h _x6 h9 _x19 t h0 _x18
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h14 : ¬ p true 3 6 := fun t => c769 h h13 _x28 _x35 _x38 t _x41
  exact c4688 h h13 h5 _x28 _x29 _x36 _x41 h3 h12 h8 h14 h7 _x35
theorem c4954 (_x9 : p false 1 4) (_x40 : ¬ p true 4 5) (_x26 : ¬ p true 0 5) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x19 : p false 4 5) (_x18 : p false 3 6) (_x24 : ¬ p true 0 3) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : ¬ p false 5 6 := fun t => c520 h _x3 _x1 _x9 _x19 t _x18
  have h4 : ¬ p false 2 3 := fun t => c82 h h0 _x2 t _x8 _x9 _x19
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h7 : ¬ p true 0 1 := fun t => c389 h h2 t _x28 _x35 h5 _x41
  have h8 : ¬ p true 1 4 := fun t => c467 h _x27 h2 t _x28 _x35 h5
  have h9 : ¬ p true 0 2 := fun t => c629 h h2 t h6 _x38 h5 _x41
  have h10 : ¬ p true 2 4 := fun t => c707 h _x27 h2 t h6 _x38 h5
  exact c1061 h h7 h9 _x24 _x26 h8 h10 _x37 _x40
theorem c4955 (_x26 : ¬ p true 0 5) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x18 : p false 3 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : ¬ p false 0 6 := fun t => c4953 h t _x28 _x29 _x16 _x19 _x18 _x38 _x41 _x35 _x36 h1 _x1
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h4 : ¬ p true 3 4 := fun t => c719 h h3 h1 t _x38 _x35 _x36
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p true 0 3 := fun t => c693 h h1 t _x38 _x35 _x36 _x41
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h8 : ¬ p false 1 6 := fun t => c538 h h7 _x1 t _x18 _x16 _x19
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p true 4 5 := fun t => c485 h h3 h1 t _x35 _x28 h9
  have h11 : ¬ p false 1 4 := fun t => c4954 h t h10 _x26 h4 h3 _x28 h5 _x19 _x18 h6 _x38 _x41 _x35 _x3 _x2 _x1
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p true 3 6 := fun t => c769 h h12 _x28 _x35 _x38 t _x41
  have h14 : ¬ p true 1 5 := fun t => c471 h h3 h1 h12 t _x35 _x36
  have h15 : ¬ p true 5 6 := fun t => c467 h h3 h1 h12 _x28 _x35 t
  exact c1699 h h6 _x29 h4 h13 _x26 h14 h10 h15
theorem c4956 (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x18 : p false 3 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c4955 h t _x28 _x29 _x16 _x19 _x18 _x38 _x41 _x35 _x36 _x3 _x2 _x1)
  have h3 : ¬ p true 2 3 := fun t => c727 h h2 h1 _x41 _x36 t _x38
  have h4 : ¬ p true 1 5 := fun t => c489 h h2 h1 _x41 _x36 _x28 t
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  exact c68 h _x2 _x1 h6 _x19 _x16 h5
theorem c4957 (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c4952 h t _x38 _x20 _x14 _x15 _x3 _x2 _x1)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c4947 h t _x38 _x20 _x14 _x15 _x3 _x2 _x1)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c4909 h t _x38 _x20 _x14 _x15 _x3 _x2 _x1)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : ¬ p true 1 2 := fun t => c4956 h t _x29 h0 h1 h2 _x38 h3 h4 h5 _x3 _x2 _x1
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h11 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 h10 t h1 h0
  have h12 : ¬ p false 0 5 := fun t => c70 h t _x2 h10 h8 h0 h1
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h15 : ¬ p true 2 3 := fun t => c727 h h14 h7 h3 h5 t _x38
  have h16 : ¬ p false 0 6 := fun t => c4944 h t h11 h10 h14 h0 h8 h2 _x38 _x20 _x14 h5 _x3 _x2 _x1
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h16 t)
  have h18 : ¬ p true 1 4 := fun t => c471 h h17 h7 t h13 h4 h5
  have h19 : ¬ p true 2 4 := fun t => c4940 h h13 t h17 h9 h15 _x38 h3 h4 h5 h7
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h19)
  have h22 : ¬ p false 3 5 := fun t => c76 h _x3 _x2 h10 h20 h1 t
  have h23 : ¬ p false 1 6 := fun t => c212 h _x3 _x2 h21 h20 t h2
  exact c2384 h _x20 h22 h12 h11 _x1 h10 h23 h21 _x14 _x15 h0
theorem c4958 (_x28 : p true 1 2) (_x42 : p true 5 6) (_x29 : p true 1 3) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 0 1 := fun t => c509 h _x25 t _x29 _x38 _x42 _x41
  have h1 : ¬ p true 1 4 := fun t => c813 h t _x29 _x38 _x35 _x36 _x41
  have h2 : ¬ p true 0 3 := fun t => c693 h _x25 t _x38 _x35 _x36 _x41
  have h3 : ¬ p true 2 4 := fun t => c765 h _x29 _x28 t _x41 _x42 _x38
  have h4 : ¬ p true 4 5 := fun t => c785 h _x29 _x28 _x36 _x41 t _x38
  have h5 : ¬ p true 3 4 := fun t => c777 h _x29 _x28 _x35 _x42 _x41 t
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h7 : ¬ p false 1 6 := fun t => c184 h _x2 _x1 t _x18 _x16 h6
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p true 0 5 := fun t => c487 h t _x25 _x41 h8 _x28 _x35
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c3542 h h9 t h0 h4 h1 h5 h8 _x38 h3 _x35 _x28)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c1046 h h0 h2 h9 t h1 h3 h5 h4)
  exact c335 h h11 h10 _x35 _x38 _x29 h8
theorem c4959 (_x5 : p false 0 5) (_x27 : p true 0 6) (_x31 : p true 1 5) (_x7 : p false 1 2) (_x42 : p true 5 6) (_x29 : p true 1 3) (_x19 : p false 4 5) (_x18 : p false 3 6) (_x24 : ¬ p true 0 3) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c809 h _x31 _x29 t _x41 _x36 _x35
  have h1 : ¬ p true 1 4 := fun t => c813 h t _x29 _x38 _x35 _x36 _x41
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h3 : ¬ p true 2 4 := fun t => c3124 h _x38 t _x36 _x18 _x19 _x41 _x35 _x29 _x5 _x3
  have h4 : ¬ p false 2 3 := fun t => c114 h _x5 _x3 t _x7 h2 _x19
  have h5 : ¬ p true 2 3 := fun t => c4283 h t _x24 _x29 _x31 h0 _x41 h3 _x36 _x35 _x42 _x27
  exact c12 h h4 h5
theorem c4960 (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : ¬ p true 0 3 := fun t => c693 h h4 t _x38 h1 h2 h0
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c4909 h t _x38 _x20 _x14 _x15 _x3 _x2 _x1)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c4947 h t _x38 _x20 _x14 _x15 _x3 _x2 _x1)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c4952 h t _x38 _x20 _x14 _x15 _x3 _x2 _x1)
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c4957 h t _x38 _x20 _x14 _x15 _x3 _x2 _x1)
  have h10 : ¬ p true 1 4 := fun t => c813 h t h9 _x38 h1 h2 h0
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h12 : ¬ p false 5 6 := fun t => c520 h _x3 _x1 h11 h7 t h6
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 0 1 := fun t => c509 h h4 t h9 _x38 h13 h0
  have h15 : ¬ p true 1 2 := fun t => c4958 h t h13 h9 h8 h6 _x38 h0 h1 h2 h4 _x2 _x1
  have h16 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h15)
  have h17 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 h16 t h7 h8
  have h18 : ¬ p false 0 6 := fun t => c194 h t _x2 h16 h11 h8 h6
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h20 : p true 0 6 := Classical.byContradiction (fun t => c6 h h18 t)
  have h21 : ¬ p true 3 4 := fun t => c809 h h19 h9 t h0 h2 h1
  have h22 : ¬ p false 0 5 := fun t => c4959 h t h20 h19 h16 h13 h9 h7 h6 h5 _x38 h0 h1 h2 _x3
  have h23 : p true 0 5 := Classical.byContradiction (fun t => c5 h h22 t)
  have h24 : ¬ p true 1 6 := fun t => c607 h h23 h4 h0 t h9 _x38
  have h25 : ¬ p true 2 3 := fun t => c727 h h23 h4 h0 h2 t _x38
  have h26 : ¬ p true 3 6 := fun t => c609 h h23 h4 h0 t h9 h19
  exact c1255 h h14 h15 h10 h24 h5 h25 h21 h26
theorem c4961 (_x6 : p false 0 6) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x39 : p true 3 6) (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : ¬ p true 1 6 := fun t => c771 h t _x28 h0 h1 h2 _x39
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : ¬ p true 1 5 := fun t => c779 h t _x28 h5 _x39 h2 h1
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : ¬ p false 2 3 := fun t => c326 h _x6 _x2 t _x17 h7 h4
  have h10 : ¬ p true 5 6 := fun t => c4393 h h7 h1 h4 _x6 _x39 t _x17 h8 h0 _x34 h2 _x3 _x2
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c1463 h t h9 _x14 _x15 _x4 _x16 _x19 _x20)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  exact c310 h _x6 _x2 h11 _x8 _x17 h12
theorem c4962 (_x13 : ¬ p false 2 4) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x18 : ¬ p false 3 6) (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : ¬ p true 1 6 := fun t => c771 h t _x28 h0 h1 h3 h2
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : ¬ p true 0 5 := fun t => c721 h t h6 h3 h2 h7 h0
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h11 : ¬ p false 0 6 := fun t => c4961 h t h10 _x28 _x8 _x16 _x19 h2 _x17 _x20 _x14 _x15 _x4 _x3 _x2
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c1818 h _x4 _x13 _x16 _x19 h11 _x15 _x18 t)
  have h14 : ¬ p true 2 3 := fun t => c723 h h12 h6 h1 h0 t h2
  have h15 : ¬ p false 2 3 := fun t => c324 h h9 _x2 t _x8 h5 h13
  exact c12 h h15 h14
theorem c4963 (_x28 : p true 1 2) (_x8 : p false 1 3) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x18 : ¬ p false 3 6) (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h5 : ¬ p true 0 5 := fun t => c721 h t h0 h4 h1 h2 h3
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p true 1 5 := fun t => c779 h t _x28 h2 h1 h4 h7
  have h9 : ¬ p true 1 6 := fun t => c771 h t _x28 h3 h7 h4 h1
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c4962 h t _x28 _x8 _x16 _x19 _x18 _x17 _x20 _x14 _x15 _x4 _x3 _x2)
  have h13 : ¬ p false 1 4 := fun t => c92 h _x3 _x2 h12 t h10 _x17
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c775 h h14 _x28 h3 t h1 h4
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p false 2 3 := fun t => c324 h h6 _x2 t _x8 h11 h16
  have h18 : ¬ p false 1 2 := fun t => c320 h _x3 _x2 t h11 h16 _x17
  exact c1463 h h18 h17 _x14 _x15 _x4 _x16 _x19 _x20
theorem c4964 (_x6 : p false 0 6) (_x13 : ¬ p false 2 4) (_x7 : p false 1 2) (_x29 : ¬ p true 1 3) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x18 : ¬ p false 3 6) (_x17 : p false 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h6 : ¬ p true 0 5 := fun t => c721 h t h2 h5 h3 h4 _x35
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : ¬ p false 5 6 := fun t => c310 h _x6 _x2 _x7 h1 _x17 t
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c1817 h _x4 _x13 _x16 _x19 t _x15 _x18 h9)
  have h12 : ¬ p true 2 3 := fun t => c3011 h _x29 h3 h10 h0 h4 _x41 h8 h5 _x35 t
  have h13 : ¬ p false 2 3 := fun t => c380 h _x6 h7 _x17 t _x7 h11
  exact c12 h h13 h12
theorem c4965 (_x13 : ¬ p false 2 4) (_x7 : p false 1 2) (_x29 : ¬ p true 1 3) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x18 : ¬ p false 3 6) (_x17 : p false 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h5 : ¬ p true 0 5 := fun t => c721 h t h1 h4 h2 h3 _x35
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 0 6 := fun t => c4964 h t _x13 _x7 _x29 _x16 _x19 _x18 _x17 _x41 _x35 _x15 _x4 _x2
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c1818 h _x4 _x13 _x16 _x19 h7 _x15 _x18 t)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c2017 h _x18 _x4 _x16 _x19 t _x13 h7 h0 _x3 h6 _x7)
  exact c320 h _x3 _x2 _x7 h9 h8 _x17
theorem c4966 (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x18 : ¬ p false 3 6) (_x17 : p false 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p true 1 5 := fun t => c841 h t h3 h1 h2 h0 _x35
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h8 : ¬ p true 0 5 := fun t => c721 h t h7 h1 h2 h0 _x35
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : ¬ p true 0 3 := fun t => c701 h h7 t h2 h0 _x35 h10
  have h12 : ¬ p false 5 6 := fun t => c310 h _x6 _x2 h5 h6 _x17 t
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c1822 h _x4 _x9 _x16 _x19 t _x15 _x18 h12)
  have h15 : ¬ p true 0 2 := fun t => c655 h h7 t _x35 h13 h2 h1
  have h16 : ¬ p false 2 3 := fun t => c380 h _x6 h9 _x17 t h5 h14
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h18 : ¬ p true 0 6 := fun t => c723 h t h7 h10 _x35 h17 h2
  have h19 : ¬ p true 1 6 := fun t => c835 h t h3 h1 h17 _x35 h13
  exact c3024 h h15 h19 h4 h18 _x28 _x29 h11 h2 _x41 _x35 h17
theorem c4967 (_x29 : ¬ p true 1 3) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x18 : ¬ p false 3 6) (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h5 : ¬ p true 0 5 := fun t => c721 h t h0 h4 h1 h2 h3
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : ¬ p true 1 2 := fun t => c4963 h t h8 _x16 _x19 _x18 _x17 _x20 _x14 _x15 _x4 _x3 _x2
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c4965 h t h10 _x29 _x16 _x19 _x18 _x17 h7 h3 _x15 _x4 _x3 _x2)
  have h12 : ¬ p false 1 4 := fun t => c90 h h6 _x2 h11 t h8 _x17
  have h13 : ¬ p false 0 6 := fun t => c4966 h t h12 h9 _x29 _x16 _x19 _x18 _x17 h7 h3 _x15 _x4 _x2
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c1826 h _x4 h12 _x16 _x19 h13 t _x15 _x18)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c1823 h _x4 h12 _x16 _x19 h13 _x15 _x18 t)
  exact c320 h _x3 _x2 h10 h14 h15 _x17
theorem c4968 (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x18 : ¬ p false 3 6) (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c4967 h t _x16 _x19 _x18 _x17 _x20 _x14 _x15 _x4 _x3 _x2)
  have h7 : ¬ p true 1 4 := fun t => c821 h t h6 h1 h4 h3 h0
  have h8 : ¬ p true 1 2 := fun t => c773 h h6 t h3 h0 h2 h1
  have h9 : ¬ p true 1 6 := fun t => c807 h t h6 h5 h0 h3 h4
  have h10 : ¬ p true 1 5 := fun t => c809 h t h6 h5 h2 h4 h3
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h8)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h15 : ¬ p false 5 6 := fun t => c320 h _x3 _x2 h12 h13 t _x17
  have h16 : ¬ p false 2 4 := fun t => c92 h _x3 _x2 t h11 h14 _x17
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c1818 h _x4 h16 _x16 _x19 t _x15 _x18 h15)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  exact c4393 h h14 h0 h13 h18 h1 h17 _x17 h2 h3 h19 h5 _x3 _x2
theorem c4969 (_x6 : p false 0 6) (_x5 : p false 0 5) (_x9 : p false 1 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x16 : p false 3 4) (_x40 : p true 4 5) (_x18 : ¬ p false 3 6) (_x38 : ¬ p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : ¬ p false 2 4 := fun t => c90 h _x5 _x2 t _x9 h0 h1
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : ¬ p false 1 2 := fun t => c74 h _x5 _x2 t _x9 _x16 h1
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p false 1 6 := fun t => c616 h _x6 _x5 h1 _x16 _x9 t
  have h9 : ¬ p false 5 6 := fun t => c514 h _x6 _x1 _x9 _x16 h1 t
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c1562 h h4 t h2 _x14 h8 _x18 _x20 h9)
  have h13 : ¬ p true 0 5 := fun t => c487 h t _x25 h6 h10 _x28 h7
  have h14 : ¬ p true 3 4 := fun t => c771 h h10 _x28 h7 _x40 t h5
  have h15 : ¬ p true 0 6 := fun t => c485 h t _x25 _x40 h7 _x28 h10
  have h16 : ¬ p true 0 1 := fun t => c421 h _x25 t h10 _x36 h7 _x40
  have h17 : ¬ p true 0 2 := fun t => c441 h _x25 t _x28 h10 h11 _x40
  have h18 : ¬ p false 1 5 := fun t => c86 h _x5 _x2 h12 _x16 _x9 t
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c1001 h h16 h17 h13 h15 _x29 t h14 _x38)
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  exact c859 h h10 h20 _x40 h3 h19 h5
theorem c4970 (_x5 : p false 0 5) (_x9 : p false 1 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x16 : p false 3 4) (_x40 : p true 4 5) (_x18 : ¬ p false 3 6) (_x38 : ¬ p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p false 0 6 := fun t => c4969 h t _x5 _x9 _x28 _x29 _x16 _x40 _x18 _x38 _x20 _x14 _x36 _x25 _x2 _x1
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h4 : ¬ p true 1 5 := fun t => c483 h h3 _x25 _x40 t _x28 _x36
  have h5 : ¬ p true 2 3 := fun t => c723 h h3 _x25 _x40 h1 t h0
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  exact c86 h _x5 _x2 h7 _x16 _x9 h6
theorem c4971 (_x26 : p true 0 5) (_x28 : p true 1 2) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c701 h _x25 t _x39 _x36 _x35 _x40
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : ¬ p true 2 3 := fun t => c729 h _x26 _x25 _x41 _x39 t _x35
  have h3 : ¬ p true 1 6 := fun t => c487 h _x26 _x25 _x41 t _x28 _x35
  have h4 : ¬ p true 1 5 := fun t => c489 h _x26 _x25 _x41 _x36 _x28 t
  have h5 : ¬ p true 0 1 := fun t => c391 h _x26 t _x28 _x36 _x41 _x40
  have h6 : ¬ p true 3 4 := fun t => c721 h _x26 _x25 t _x39 _x36 _x35
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c1246 h h5 t h4 h3 h0 h2 h6 _x38)
  have h11 : ¬ p false 0 6 := fun t => c326 h t _x2 h7 h1 h9 h8
  have h12 : ¬ p true 0 6 := fun t => c495 h t _x26 _x35 _x28 h10 _x41
  exact c6 h h11 h12
theorem c4972 (_x21 : p false 5 6) (_x11 : p false 1 6) (_x9 : ¬ p false 1 4) (_x5 : p false 0 5) (_x8 : p false 1 3) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c324 h _x5 _x2 t _x8 _x11 _x21
  have h1 : ¬ p false 1 2 := fun t => c320 h _x3 _x2 t _x11 _x21 _x17
  exact c1464 h h1 h0 _x14 _x15 _x4 _x9 _x19 _x20
theorem c4973 (_x11 : p false 1 6) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x39 : p true 3 6) (_x38 : ¬ p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : ¬ p true 0 5 := fun t => c4971 h t _x28 h5 _x39 _x38 h4 h3 h2 h1 _x2
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h10 : ¬ p false 2 4 := fun t => c214 h _x6 _x2 t _x16 h8 _x11
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p false 5 6 := fun t => c4972 h t _x11 _x9 h7 h8 _x19 h9 _x20 _x14 _x15 _x4 _x3 _x2
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 3 4 := fun t => c775 h h0 _x28 h3 h13 _x39 t
  have h15 : ¬ p true 2 3 := fun t => c753 h h0 _x28 t _x39 h13 h5
  have h16 : ¬ p true 1 5 := fun t => c3317 h h0 t _x28 h13 h14 h4 h5 _x38 _x29 h11 h2 h3
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  exact c326 h _x6 _x2 h17 h9 h18 _x11
theorem c4974 (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x39 : p true 3 6) (_x38 : ¬ p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : ¬ p true 0 5 := fun t => c4971 h t _x28 h5 _x39 _x38 h4 h3 h2 h1 _x2
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p false 1 6 := fun t => c4973 h t _x6 _x9 _x28 _x29 _x16 _x19 _x39 _x38 _x20 _x14 _x15 _x4 _x3 _x2
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p true 3 4 := fun t => c771 h h9 _x28 h3 h5 t _x39
  have h11 : ¬ p true 0 6 := fun t => c485 h t h1 h5 h3 _x28 h9
  have h12 : ¬ p true 0 1 := fun t => c421 h h1 t h9 h2 h3 h5
  have h13 : ¬ p true 2 3 := fun t => c843 h h9 h0 h5 h3 t _x39
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c1001 h h12 t h6 h11 _x29 h13 h10 _x38)
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h16 : ¬ p true 5 6 := fun t => c3594 h h13 h4 _x28 h9 h10 h5 h0 _x29 t _x38 h2 h3
  have h17 : ¬ p true 1 5 := fun t => c453 h h1 h14 h3 t h9 h4
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  exact c322 h _x6 _x2 h15 h7 h19 h18
theorem c4975 (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x19 : ¬ p false 4 5) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h2 : ¬ p true 3 5 := fun t => c4960 h t _x20 _x14 _x15 _x3 _x2 _x1
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c4968 h t _x19 _x18 h3 _x20 _x14 _x15 h1 _x3 _x2)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h11 : ¬ p true 0 5 := fun t => c4971 h t _x28 h5 h6 h2 h7 h8 h9 h10 _x2
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 1 4 := fun t => c4970 h h12 t _x28 _x29 h4 h5 _x18 h2 _x20 _x14 h9 h10 _x2 _x1
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p false 0 6 := fun t => c4974 h t h13 _x28 _x29 h4 _x19 h6 h2 _x20 _x14 _x15 h1 _x3 _x2
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h17 : ¬ p true 1 6 := fun t => c485 h h16 h10 h5 h8 _x28 t
  have h18 : ¬ p true 5 6 := fun t => c467 h h16 h10 h14 _x28 h8 t
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  exact c4972 h h20 h19 h13 h12 h0 _x19 h3 _x20 _x14 _x15 h1 _x3 _x2
theorem c4976 (_x6 : p false 0 6) (_x9 : p false 1 4) (_x28 : ¬ p true 1 2) (_x19 : ¬ p false 4 5) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p true 3 5 := fun t => c4960 h t _x20 _x14 _x15 _x3 _x2 _x1
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c4968 h t _x19 _x18 h6 _x20 _x14 _x15 h2 _x3 _x2)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h9 : ¬ p false 0 5 := fun t => c74 h t _x2 h8 _x9 h7 h6
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p true 2 3 := fun t => c729 h h10 h3 h1 h0 t h4
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h14 : ¬ p true 3 4 := fun t => c721 h h10 h3 t h0 h13 h4
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h16 : ¬ p true 0 3 := fun t => c701 h h3 t h0 h13 h4 h15
  have h17 : ¬ p false 2 4 := fun t => c4898 h _x6 h8 h7 _x19 t _x18 _x20 _x14 _x15 _x3 _x2 _x1
  have h18 : ¬ p false 1 6 := fun t => c206 h _x6 _x2 h12 h7 _x9 t
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h21 : ¬ p true 1 5 := fun t => c481 h h10 h3 h19 h13 h20 t
  have h22 : ¬ p true 0 1 := fun t => c419 h h10 t h20 h13 h19 h15
  have h23 : ¬ p true 1 4 := fun t => c473 h h10 h3 t h20 h13 h4
  exact c1261 h h22 _x28 h23 h21 h16 h11 h14 h5
theorem c4977 (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x34 : p true 2 4) (_x37 : ¬ p true 3 4) (_x33 : ¬ p true 2 3) (_x26 : p true 0 5) (_x28 : ¬ p true 1 2) (_x24 : ¬ p true 0 3) (_x40 : p true 4 5) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c1241 h _x28 _x30 _x31 t _x24 _x33 _x37 _x38)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1261 h t _x28 _x30 _x31 _x24 _x33 _x37 _x38)
  exact c419 h _x26 h1 h0 _x36 _x34 _x40
theorem c4978 (_x31 : ¬ p true 1 5) (_x34 : p true 2 4) (_x37 : ¬ p true 3 4) (_x33 : ¬ p true 2 3) (_x26 : p true 0 5) (_x28 : ¬ p true 1 2) (_x24 : ¬ p true 0 3) (_x40 : p true 4 5) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x25 : p true 0 4) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c4977 h t _x31 _x34 _x37 _x33 _x26 _x28 _x24 _x40 _x38 _x36)
  have h1 : ¬ p true 1 6 := fun t => c473 h _x26 _x25 h0 t _x36 _x35
  have h2 : ¬ p true 0 1 := fun t => c403 h _x26 t h0 _x41 _x36 _x35
  exact c1251 h h2 _x28 _x31 h1 _x24 _x33 _x37 _x38
theorem c4979 (_x9 : p false 1 4) (_x28 : ¬ p true 1 2) (_x19 : ¬ p false 4 5) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h2 : ¬ p true 3 5 := fun t => c4960 h t _x20 _x14 _x15 _x3 _x2 _x1
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c4968 h t _x19 _x18 h3 _x20 _x14 _x15 h1 _x3 _x2)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : ¬ p true 0 3 := fun t => c701 h h8 t h5 h7 h6 h9
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h12 : ¬ p false 0 5 := fun t => c74 h t _x2 h0 _x9 h4 h3
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : ¬ p true 2 3 := fun t => c729 h h13 h8 h11 h5 t h6
  have h15 : ¬ p true 3 4 := fun t => c721 h h13 h8 t h5 h7 h6
  have h16 : ¬ p false 0 6 := fun t => c4976 h t _x9 _x28 _x19 _x18 _x20 _x14 _x15 _x3 _x2 _x1
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h16 t)
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c1878 h h12 t _x14 _x19 h16 _x15 _x18 _x20)
  have h19 : ¬ p false 2 4 := fun t => c64 h _x2 _x1 h18 h3 h4 t
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c4978 h t h20 h15 h14 h13 _x28 h10 h9 h2 h11 h6 h7 h8)
  have h22 : ¬ p true 0 1 := fun t => c409 h h8 t h21 h6 h7 h11
  have h23 : ¬ p true 1 6 := fun t => c481 h h13 h8 h20 h7 t h21
  have h24 : ¬ p true 1 4 := fun t => c471 h h17 h8 t h21 h6 h7
  exact c1256 h h22 _x28 h24 h23 h10 h14 h15 h2
theorem c4980 (_x6 : p false 0 6) (_x13 : ¬ p false 2 4) (_x5 : p false 0 5) (_x9 : ¬ p false 1 4) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x40 : p true 4 5) (_x18 : ¬ p false 3 6) (_x17 : p false 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h7 : ¬ p true 0 3 := fun t => c701 h h6 t h4 h5 _x35 _x40
  have h8 : ¬ p false 5 6 := fun t => c310 h _x6 _x2 h2 h3 _x17 t
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c2010 h _x4 _x9 _x13 _x15 h8 _x18 t h3 _x5 h2 _x2)
  have h11 : ¬ p false 2 3 := fun t => c380 h _x6 _x5 _x17 t h2 h10
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : ¬ p true 0 6 := fun t => c723 h t h6 _x40 _x35 h12 h4
  have h14 : ¬ p true 1 5 := fun t => c829 h t h1 h0 h12 h4 h9
  have h15 : ¬ p true 1 6 := fun t => c843 h t h1 _x40 _x35 h12 h4
  have h16 : ¬ p true 0 2 := fun t => c633 h h6 t h12 h4 h9 _x40
  exact c3024 h h16 h15 h14 h13 _x28 _x29 h7 h4 _x41 _x35 h12
theorem c4981 (_x5 : p false 0 5) (_x9 : ¬ p false 1 4) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x18 : ¬ p false 3 6) (_x17 : p false 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h4 : ¬ p false 2 4 := fun t => c26 h _x5 _x1 h0 t _x16 _x17
  have h5 : ¬ p false 0 6 := fun t => c4980 h t h4 _x5 _x9 _x28 _x29 h2 _x18 _x17 _x41 _x35 _x15 h3 _x2
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c2004 h h3 _x9 h4 _x15 h5 t h1 _x18 _x5 h0 _x2)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c1831 h h3 _x9 h4 _x19 h5 t _x15 _x18)
  exact c320 h _x3 _x2 h0 h7 h6 _x17
theorem c4982 (_x29 : ¬ p true 1 3) (_x19 : ¬ p false 4 5) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h1 : ¬ p true 3 5 := fun t => c4960 h t _x20 _x14 _x15 _x3 _x2 _x1
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c4968 h t _x19 _x18 h2 _x20 _x14 _x15 h0 _x3 _x2)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : ¬ p true 0 3 := fun t => c701 h h7 t h4 h6 h5 h8
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h11 : ¬ p true 1 2 := fun t => c4975 h t _x29 _x19 _x18 _x20 _x14 _x15 _x3 _x2 _x1
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h11)
  have h13 : ¬ p false 1 4 := fun t => c4979 h t h11 _x19 _x18 _x20 _x14 _x15 _x3 _x2 _x1
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p false 0 5 := fun t => c4981 h t h13 h11 _x29 h3 _x19 _x18 h2 h10 h5 _x15 _x3 _x2 _x1
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h17 : ¬ p true 2 3 := fun t => c729 h h16 h7 h10 h4 t h5
  have h18 : ¬ p true 3 4 := fun t => c721 h h16 h7 t h4 h6 h5
  have h19 : ¬ p true 1 6 := fun t => c473 h h16 h7 h14 t h6 h5
  have h20 : ¬ p true 0 1 := fun t => c403 h h16 t h14 h10 h6 h5
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h23 : p true 1 5 := Classical.byContradiction (fun t => c1251 h h20 h11 t h19 h9 h17 h18 h1)
  have h24 : ¬ p false 5 6 := fun t => c320 h _x3 _x2 h12 h22 t h2
  have h25 : ¬ p true 0 6 := fun t => c471 h t h7 h14 h23 h5 h6
  have h26 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h25)
  have h27 : ¬ p false 2 4 := fun t => c4898 h h26 h12 h3 _x19 t _x18 _x20 _x14 _x15 _x3 _x2 _x1
  have h28 : ¬ p false 1 5 := fun t => c326 h h26 _x2 h21 h2 t h22
  exact c1780 h h0 h13 h27 _x20 h15 h28 _x14 h24
theorem c4983 (_x19 : ¬ p false 4 5) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c4982 h t _x19 _x18 _x20 _x14 _x15 _x3 _x2 _x1)
  have h6 : ¬ p true 1 4 := fun t => c821 h t h5 h0 h3 h2 h4
  have h7 : ¬ p true 1 2 := fun t => c773 h h5 t h2 h4 h1 h0
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  exact c4979 h h8 h7 _x19 _x18 _x20 _x14 _x15 _x3 _x2 _x1
theorem c4984 (_x40 : p true 4 5) (_x33 : p true 2 3) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x28 : p true 1 2) (_x19 : p false 4 5) (_x39 : p true 3 6) (_x17 : p false 3 5) (_x35 : p true 2 5) (_x25 : p true 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c771 h t _x28 _x35 _x40 _x37 _x39
  have h1 : ¬ p true 0 6 := fun t => c723 h t _x25 _x40 _x35 _x33 _x39
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  exact c574 h h3 _x3 _x17 _x19 _x9 h2
theorem c4985 (_x6 : p false 0 6) (_x12 : ¬ p false 2 3) (_x7 : ¬ p false 1 2) (_x9 : p false 1 4) (_x13 : ¬ p false 2 4) (_x8 : p false 1 3) (_x19 : p false 4 5) (_x18 : ¬ p false 3 6) (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p false 1 6 := fun t => c574 h _x6 _x3 _x17 _x19 _x9 t
  have h1 : ¬ p false 5 6 := fun t => c550 h _x6 _x3 _x8 _x9 _x19 t
  exact c1562 h _x7 _x12 _x13 _x14 h0 _x18 _x20 h1
theorem c4986 (_x9 : p false 1 4) (_x22 : ¬ p true 0 1) (_x26 : ¬ p true 0 5) (_x37 : p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x19 : p false 4 5) (_x18 : ¬ p false 3 6) (_x38 : ¬ p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 2 4 := fun t => c44 h _x2 _x1 h1 h0 _x19 t
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : ¬ p false 1 2 := fun t => c76 h _x3 _x2 t _x9 _x19 h0
  have h8 : ¬ p false 2 3 := fun t => c56 h _x2 _x1 _x9 _x19 h0 t
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : ¬ p true 4 5 := fun t => c4984 h t h9 _x9 _x37 _x28 _x19 h3 h0 h4 h6 _x3
  have h11 : ¬ p false 0 6 := fun t => c4985 h t h8 h7 _x9 h2 h1 _x19 _x18 h0 _x20 _x14 _x3
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h13 : ¬ p true 1 6 := fun t => c261 h h12 h6 _x37 h9 _x28 t
  have h14 : ¬ p true 1 4 := fun t => c251 h h12 h6 t _x28 h9 h3
  have h15 : ¬ p true 5 6 := fun t => c715 h h12 h6 _x37 h9 h4 t
  exact c1343 h _x22 _x29 h14 h13 _x26 _x38 h10 h15
theorem c4987 (_x6 : p false 0 6) (_x10 : p false 1 5) (_x21 : p false 5 6) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 1 2 := fun t => c310 h _x6 _x2 t _x8 _x17 _x21
  have h1 : ¬ p false 2 3 := fun t => c322 h _x6 _x2 t _x8 _x10 _x21
  exact c1465 h h0 h1 _x14 _x15 _x4 _x9 _x16 _x20
theorem c4988 (_x16 : ¬ p false 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 5 := fun t => c4960 h t _x20 _x14 _x15 _x3 _x2 _x1
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c4983 h t _x18 _x20 _x14 _x15 _x3 _x2 _x1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 2 4 := fun t => c44 h _x2 _x1 h3 h1 h2 t
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h11 : ¬ p true 0 5 := fun t => c721 h t h9 h10 h5 h7 h6
  have h12 : ¬ p true 0 1 := fun t => c151 h h9 t _x28 h7 h5 h10
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h14 : ¬ p false 1 4 := fun t => c4986 h t h12 h11 h10 _x28 _x29 h2 _x18 h0 _x20 _x14 _x3 _x2 _x1
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c775 h h15 _x28 h6 t h5 h10
  have h17 : ¬ p true 1 5 := fun t => c841 h t h15 h10 h5 h7 h6
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h20 : ¬ p false 0 6 := fun t => c4987 h t h19 h18 h14 _x16 h3 h1 _x20 _x14 _x15 h8 _x2
  have h21 : p true 0 6 := Classical.byContradiction (fun t => c6 h h20 t)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c1836 h h8 h14 h4 _x16 h20 t _x15 _x18)
  have h23 : ¬ p true 2 3 := fun t => c251 h h21 h9 h15 _x28 t h5
  have h24 : ¬ p false 2 3 := fun t => c324 h h13 _x2 t h3 h22 h18
  exact c12 h h24 h23
theorem c4989 (_x9 : p false 1 4) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x19 : p false 4 5) (_x18 : ¬ p false 3 6) (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 2 4 := fun t => c44 h _x2 _x1 _x8 _x17 _x19 t
  have h1 : ¬ p false 1 2 := fun t => c76 h _x3 _x2 t _x9 _x19 _x17
  have h2 : ¬ p false 2 3 := fun t => c56 h _x2 _x1 _x9 _x19 _x17 t
  have h3 : ¬ p false 0 6 := fun t => c4985 h t h2 h1 _x9 h0 _x8 _x19 _x18 _x17 _x20 _x14 _x3
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c1563 h h1 h2 h0 _x14 h3 _x18 _x20 t)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c1566 h h1 h2 h0 _x14 h3 t _x18 _x20)
  exact c548 h _x3 _x1 h5 h4 _x19 _x16
theorem c4990 (_x6 : p false 0 6) (_x30 : p true 1 4) (_x16 : p false 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x19 : p false 4 5) (_x18 : ¬ p false 3 6) (_x38 : ¬ p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 2 4 := fun t => c44 h _x2 _x1 h1 h0 _x19 t
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p false 5 6 := fun t => c502 h _x6 _x1 h1 _x16 _x19 t
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p true 0 5 := fun t => c469 h t _x25 _x30 _x28 _x36 h8
  have h10 : ¬ p true 0 1 := fun t => c389 h _x25 t _x28 h6 h8 h5
  have h11 : ¬ p true 3 4 := fun t => c775 h _x30 _x28 h6 h8 h4 t
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h13 : ¬ p false 1 2 := fun t => c70 h h12 _x2 t h1 _x16 _x19
  have h14 : ¬ p false 1 6 := fun t => c620 h _x6 h12 _x19 _x16 h1 t
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c1562 h h13 t h2 _x14 h14 _x18 _x20 h7)
  have h17 : ¬ p true 0 2 := fun t => c457 h _x25 t h6 h8 h15 _x30
  have h18 : ¬ p false 1 5 := fun t => c68 h _x2 _x1 t _x19 _x16 h16
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c3704 h h17 h10 _x30 t h11 _x38 h3 h15 _x29 h5 h8 h6 _x28)
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  exact c829 h h20 _x30 h3 h19 h4 h8
theorem c4991 (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c4983 h t _x18 _x20 _x14 _x15 _x3 _x2 _x1)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : ¬ p true 3 5 := fun t => c4960 h t _x20 _x14 _x15 _x3 _x2 _x1
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c4988 h t _x28 _x29 _x18 _x20 _x14 _x15 _x3 _x2 _x1)
  have h10 : ¬ p false 1 4 := fun t => c4989 h t h9 h0 h1 _x18 h4 _x20 _x14 _x3 _x2 _x1
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : ¬ p false 0 6 := fun t => c4990 h t h11 h9 _x28 _x29 h1 _x18 h3 _x20 _x14 h6 h8 _x2 _x1
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h14 : ¬ p true 2 3 := fun t => c251 h h13 h8 h11 _x28 t h2
  have h15 : ¬ p true 1 5 := fun t => c471 h h13 h8 h11 t h5 h6
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  exact c68 h _x2 _x1 h17 h1 h9 h16
theorem c4992 (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x9 : ¬ p false 1 4) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x29 : ¬ p true 1 3) (_x18 : ¬ p false 3 6) (_x17 : p false 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : ¬ p true 0 5 := fun t => c721 h t h0 h3 h1 h2 _x35
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : ¬ p false 5 6 := fun t => c310 h _x6 _x2 _x7 h8 _x17 t
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c1832 h _x4 _x9 _x13 _x16 t _x15 _x18 h9)
  have h12 : ¬ p false 2 3 := fun t => c380 h _x6 h5 _x17 t _x7 h11
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : ¬ p true 1 6 := fun t => c835 h t h6 h3 h13 _x35 h10
  have h15 : ¬ p true 0 6 := fun t => c715 h t h0 h3 h13 _x35 h10
  exact c2260 h h13 h14 _x35 _x29 h7 h15 h6 h3 h1 _x41 h10
theorem c4993 (_x16 : ¬ p false 3 4) (_x9 : ¬ p false 1 4) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x29 : ¬ p true 1 3) (_x18 : ¬ p false 3 6) (_x17 : p false 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 0 6 := fun t => c4992 h t _x16 _x9 _x7 _x13 _x29 _x18 _x17 _x41 _x35 _x15 _x4 _x2
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c1836 h _x4 _x9 _x13 _x16 h0 t _x15 _x18)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c1833 h _x4 _x9 _x13 _x16 h0 _x15 _x18 t)
  exact c320 h _x3 _x2 _x7 h1 h2 _x17
theorem c4994 (_x29 : ¬ p true 1 3) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c4983 h t _x18 _x20 _x14 _x15 _x3 _x2 _x1)
  have h1 : ¬ p true 3 5 := fun t => c4960 h t _x20 _x14 _x15 _x3 _x2 _x1
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : ¬ p false 2 4 := fun t => c44 h _x2 _x1 h8 h2 h0 t
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p true 1 2 := fun t => c4991 h t _x29 _x18 _x20 _x14 _x15 _x3 _x2 _x1
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h11)
  have h13 : ¬ p false 1 4 := fun t => c76 h _x3 _x2 h12 t h0 h2
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c4993 h t h13 h12 h9 _x29 _x18 h2 h3 h4 _x15 h6 _x3 _x2)
  have h15 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 h12 t h0 h14
  have h16 : ¬ p false 0 5 := fun t => c70 h t _x2 h12 h8 h14 h0
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c1780 h h6 h13 h9 _x20 h16 h15 _x14 t)
  have h20 : ¬ p true 1 6 := fun t => c481 h h18 h7 h10 h5 t h17
  have h21 : ¬ p false 1 6 := fun t => c548 h _x3 _x1 t h19 h0 h14
  exact c11 h h21 h20
theorem c4995 (_x37 : p true 3 4) (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x25 : p true 0 4) : False := by
  have h0 : ¬ p true 0 3 := fun t => c229 h _x25 t _x29 _x28 _x36 _x41
  have h1 : ¬ p true 1 5 := fun t => c809 h t _x29 _x37 _x41 _x36 _x35
  have h2 : ¬ p true 5 6 := fun t => c777 h _x29 _x28 _x35 t _x41 _x37
  have h3 : ¬ p true 0 6 := fun t => c259 h t _x25 _x37 _x29 _x28 _x36
  exact c1103 h _x22 _x23 h0 h3 h1 _x38 _x40 h2
theorem c4996 (_x6 : p false 0 6) (_x37 : ¬ p true 3 4) (_x5 : p false 0 5) (_x7 : ¬ p false 1 2) (_x9 : p false 1 4) (_x29 : p true 1 3) (_x39 : p true 3 6) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : ¬ p false 1 6 := fun t => c616 h _x6 _x5 h1 h0 _x9 t
  have h3 : ¬ p false 5 6 := fun t => c514 h _x6 _x1 _x9 h0 h1 t
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h6 : ¬ p true 2 4 := fun t => c3455 h _x39 _x29 _x37 h1 h5 t _x36 _x35 _x7 _x6 _x5 _x3 _x2 _x1
  exact c3606 h _x41 _x37 h4 _x29 h5 _x38 h6 _x36 _x35 _x7 _x6 _x5 _x2 _x1
theorem c4997 (_x9 : p false 1 4) (_x29 : p true 1 3) (_x19 : p false 4 5) (_x39 : p true 3 6) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : ¬ p false 1 2 := fun t => c76 h _x3 _x2 t _x9 _x19 h0
  have h4 : ¬ p false 2 3 := fun t => c56 h _x2 _x1 _x9 _x19 h0 t
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h7 : ¬ p true 0 3 := fun t => c229 h h2 t _x29 h5 _x36 _x41
  have h8 : ¬ p true 0 2 := fun t => c193 h h2 t h5 _x29 _x39 _x41
  have h9 : ¬ p true 4 5 := fun t => c773 h _x29 h5 _x35 t _x41 _x39
  have h10 : ¬ p true 0 5 := fun t => c729 h t h2 _x41 _x39 h6 _x35
  have h11 : ¬ p true 0 1 := fun t => c157 h h2 t _x29 h6 _x36 _x41
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h13 : ¬ p true 3 4 := fun t => c4995 h t h11 h9 h8 h5 _x29 _x38 _x41 _x35 _x36 h2
  have h14 : ¬ p false 0 6 := fun t => c4996 h t h13 h12 h3 _x9 _x29 _x39 _x38 _x41 _x35 _x36 _x3 _x2 _x1
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h16 : ¬ p true 2 4 := fun t => c255 h h15 h2 t h5 _x29 _x39
  have h17 : ¬ p true 1 4 := fun t => c251 h h15 h2 t h5 h6 _x39
  exact c1061 h h11 h8 h7 h10 h17 h16 h13 h9
theorem c4998 (_x37 : p true 3 4) (_x28 : p true 1 2) (_x23 : ¬ p true 0 2) (_x40 : ¬ p true 4 5) (_x29 : p true 1 3) (_x39 : p true 3 6) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x25 : p true 0 4) : False := by
  have h0 : ¬ p true 0 1 := fun t => c151 h _x25 t _x28 _x36 _x39 _x37
  exact c4995 h _x37 h0 _x40 _x23 _x28 _x29 _x38 _x41 _x35 _x36 _x25
theorem c4999 (_x7 : p false 1 2) (_x16 : p false 3 4) (_x29 : p true 1 3) (_x19 : p false 4 5) (_x39 : p true 3 6) (_x17 : p false 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 2 4 := fun t => c28 h _x3 _x1 _x7 t _x19 _x17
  have h1 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 _x7 t _x19 _x16
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h0 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h1 t)
  exact c823 h h3 _x29 _x39 _x41 h2 _x35
theorem c5000 (_x33 : p true 2 3) (_x24 : ¬ p true 0 3) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x39 : p true 3 6) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x25 : p true 0 4) : False := by
  have h0 : ¬ p true 0 2 := fun t => c223 h _x25 t _x36 _x39 _x29 _x30
  have h1 : ¬ p true 4 5 := fun t => c821 h _x30 _x29 _x39 _x36 _x35 t
  have h2 : ¬ p true 0 1 := fun t => c157 h _x25 t _x29 _x33 _x36 _x41
  have h3 : ¬ p true 0 6 := fun t => c253 h t _x25 _x30 _x29 _x33 _x36
  have h4 : ¬ p true 5 6 := fun t => c797 h _x30 _x29 _x33 _x35 t _x41
  have h5 : ¬ p true 1 5 := fun t => c849 h t _x30 _x41 _x39 _x33 _x35
  exact c1103 h h2 h0 _x24 h3 h5 _x38 h1 h4
theorem c5001 (_x28 : p true 1 2) (_x29 : p true 1 3) (_x19 : p false 4 5) (_x18 : ¬ p false 3 6) (_x38 : ¬ p true 3 5) (_x20 : ¬ p false 4 6) (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : ¬ p false 1 4 := fun t => c4997 h t _x29 _x19 h2 _x38 h4 _x35 h3 _x3 _x2 _x1
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : ¬ p true 0 2 := fun t => c223 h h1 t h3 h2 _x29 h6
  have h8 : ¬ p true 4 5 := fun t => c821 h h6 _x29 h2 h3 _x35 t
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h10 : ¬ p true 0 3 := fun t => c229 h h1 t _x29 _x28 h3 h4
  have h11 : ¬ p true 3 4 := fun t => c4998 h t _x28 h7 h8 _x29 h2 _x38 h4 _x35 h3 h1
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h13 : ¬ p false 1 2 := fun t => c4999 h t h12 _x29 _x19 h2 h9 h4 _x35 _x3 _x2 _x1
  have h14 : ¬ p true 2 3 := fun t => c5000 h t h10 h6 _x29 h2 _x38 h4 _x35 h3 h1
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p false 1 5 := fun t => c68 h _x2 _x1 t _x19 h12 h15
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h18 : ¬ p true 2 4 := fun t => c823 h h17 _x29 h2 h4 t _x35
  have h19 : ¬ p true 0 6 := fun t => c471 h t h1 h6 h17 _x35 h3
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h19)
  have h22 : ¬ p false 5 6 := fun t => c670 h h21 _x3 h15 h20 _x19 t
  have h23 : ¬ p false 1 3 := fun t => c44 h _x2 _x1 t h9 _x19 h20
  exact c1362 h h13 h23 h5 h16 _x15 _x18 _x20 h22
theorem c5002 (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 5 := fun t => c4960 h t _x20 _x14 _x15 _x3 _x2 _x1
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c4983 h t _x18 _x20 _x14 _x15 _x3 _x2 _x1)
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c4994 h t _x18 _x20 _x14 _x15 _x3 _x2 _x1)
  have h9 : ¬ p false 1 4 := fun t => c4997 h t h8 h7 h6 h0 h2 h3 h4 _x3 _x2 _x1
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : ¬ p true 4 5 := fun t => c821 h h10 h8 h6 h4 h3 t
  have h12 : ¬ p true 1 2 := fun t => c5001 h t h8 h7 _x18 h0 _x20 h3 _x15 _x3 _x2 _x1
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h12)
  have h14 : ¬ p false 2 4 := fun t => c28 h _x3 _x1 h13 t h7 h1
  have h15 : ¬ p false 3 4 := fun t => c4999 h h13 t h8 h7 h6 h1 h2 h3 _x3 _x2 _x1
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h18 : ¬ p true 1 5 := fun t => c823 h t h8 h6 h2 h16 h3
  have h19 : ¬ p true 5 6 := fun t => c825 h h10 h8 h6 t h3 h16
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h21 : ¬ p false 1 6 := fun t => c320 h _x3 _x2 h13 t h20 h1
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h23 : p false 0 6 := Classical.byContradiction (fun t => c1836 h h5 h9 h14 h15 t h21 _x15 _x18)
  have h24 : ¬ p true 2 3 := fun t => c3113 h h22 h19 h8 h10 h0 h17 t h4 h18 h16 h6 h11 h2
  have h25 : ¬ p false 2 3 := fun t => c262 h h23 _x1 h13 t h1 h20
  exact c12 h h25 h24
theorem c5023 (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x24 : p true 0 3) (_x35 : ¬ p true 2 5) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c1490 h _x28 _x33 _x35 _x36 _x25 _x30 _x37 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c1491 h _x28 _x33 _x35 _x36 _x25 _x30 _x37 t)
  exact c545 h _x24 _x22 _x32 h0 h1 _x38
theorem c5024 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x35 : ¬ p true 2 5) (_x26 : p true 0 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c5023 h t _x25 _x30 _x36 _x38 _x22 _x33 _x32 _x28 _x24 _x35)
  have h1 : ¬ p true 4 5 := fun t => c621 h _x27 _x26 t h0 _x29 _x32
  have h2 : ¬ p true 4 6 := fun t => c505 h _x26 _x22 _x29 h0 t _x42
  exact c1489 h _x28 _x33 _x35 _x36 _x25 _x30 h1 h2
theorem c5025 (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x26 : p true 0 5) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c5024 h t _x30 _x36 _x38 _x22 _x33 _x32 _x28 _x29 _x42 _x24 _x27 _x35 _x26)
  have h1 : ¬ p true 4 5 := fun t => c561 h h0 _x24 _x29 _x32 _x42 t
  have h2 : ¬ p true 3 4 := fun t => c597 h _x26 h0 t _x29 _x32 _x42
  have h3 : ¬ p true 4 6 := fun t => c607 h _x26 h0 t _x32 _x29 _x38
  exact c1487 h _x28 _x33 _x35 _x36 _x30 h2 h1 h3
theorem c5026 (_x1 : ¬ p false 0 1) (_x10 : p false 1 5) (_x11 : ¬ p false 1 6) (_x29 : p true 1 3) (_x2 : ¬ p false 0 2) (_x21 : ¬ p false 5 6) (_x3 : ¬ p false 0 3) (_x16 : p false 3 4) (_x27 : p true 0 6) (_x35 : ¬ p true 2 5) (_x18 : ¬ p false 3 6) (_x5 : ¬ p false 0 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : ¬ p true 2 3 := fun t => c325 h h1 h2 t _x29 h3 h0
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h6 : ¬ p true 1 2 := fun t => c313 h h1 h2 t _x29 h5 h0
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h6)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c1130 h _x1 _x2 _x3 _x5 _x11 t _x18 _x21)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c1128 h _x1 _x2 _x3 _x5 _x11 _x18 t _x21)
  have h12 : ¬ p false 3 5 := fun t => c782 h _x10 h7 h10 h11 _x16 t
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : ¬ p true 2 6 := fun t => c339 h h1 h2 t h3 _x29 h13
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c5025 h t h14 h1 h13 h9 h4 h3 h6 _x29 h0 h8 _x27 _x35)
  have h16 : ¬ p true 0 4 := fun t => c593 h h1 t h15 h3 h5 h13
  have h17 : ¬ p true 4 5 := fun t => c519 h _x27 h9 h15 t h13 h5
  have h18 : ¬ p true 4 6 := fun t => c615 h _x27 h1 h13 _x29 h15 t
  have h19 : ¬ p true 3 4 := fun t => c565 h h1 h8 t h15 h3 h0
  exact c1488 h h6 h4 _x35 h14 h16 h19 h17 h18
theorem c5027 (_x10 : p false 1 5) (_x11 : ¬ p false 1 6) (_x29 : p true 1 3) (_x2 : ¬ p false 0 2) (_x21 : ¬ p false 5 6) (_x3 : ¬ p false 0 3) (_x16 : p false 3 4) (_x27 : p true 0 6) (_x35 : ¬ p true 2 5) (_x18 : ¬ p false 3 6) (_x5 : ¬ p false 0 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : ¬ p true 2 3 := fun t => c325 h h1 h2 t _x29 h3 h0
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h7 : ¬ p true 1 2 := fun t => c313 h h1 h2 t _x29 h6 h0
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h7)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c5026 h t _x10 _x11 _x29 _x2 _x21 _x3 _x16 _x27 _x35 _x18 _x5)
  have h12 : ¬ p false 0 4 := fun t => c58 h t h11 _x10 h10 h5 _x16
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c1115 h _x2 _x3 h12 _x5 _x11 t _x18 _x21)
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c1113 h _x2 _x3 h12 _x5 _x11 _x18 t _x21)
  have h16 : ¬ p true 4 5 := fun t => c561 h h13 h9 _x29 h3 h0 t
  have h17 : ¬ p true 1 4 := fun t => c589 h h1 h13 t _x29 h6 h0
  have h18 : ¬ p true 3 4 := fun t => c597 h h1 h13 t _x29 h3 h0
  have h19 : ¬ p false 3 5 := fun t => c782 h _x10 h8 h14 h15 _x16 t
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c17 h h19 t)
  have h21 : ¬ p true 2 6 := fun t => c339 h h1 h2 t h3 _x29 h20
  have h22 : ¬ p true 4 6 := fun t => c607 h h1 h13 t h3 _x29 h20
  exact c1487 h h7 h4 _x35 h21 h17 h18 h16 h22
theorem c5028 (_x41 : ¬ p true 4 6) (_x28 : ¬ p true 1 2) (_x42 : p true 5 6) (_x37 : ¬ p true 3 4) (_x25 : p true 0 4) (_x30 : ¬ p true 1 4) (_x17 : ¬ p false 3 5) (_x36 : ¬ p true 2 6) (_x33 : ¬ p true 2 3) (_x1 : p false 0 1) (_x32 : p true 1 6) (_x3 : ¬ p false 0 3) (_x35 : ¬ p true 2 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : ¬ p false 0 6 := fun t => c170 h t _x1 h1 h4 h3 h2
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c1487 h _x28 _x33 _x35 _x36 _x30 _x37 t _x41)
  have h10 : ¬ p true 1 3 := fun t => c561 h _x25 h6 t _x32 _x42 h9
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : ¬ p false 0 2 := fun t => c160 h t _x1 h11 h4 h8 h2
  have h13 : ¬ p false 0 4 := fun t => c156 h t _x1 h11 h3 h2 h8
  have h14 : ¬ p false 1 5 := fun t => c808 h t h11 h4 h8 h2 h7
  have h15 : ¬ p false 5 6 := fun t => c776 h h11 h0 h7 t h8 h4
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c1063 h h12 _x3 h13 h5 h14 _x17 t h15)
  have h18 : ¬ p true 3 6 := fun t => c581 h _x25 h6 t _x32 h16 h9
  have h19 : ¬ p false 3 6 := fun t => c820 h h1 h11 t h2 h7 h17
  exact c18 h h19 h18
theorem c5029 (_x42 : p true 5 6) (_x37 : ¬ p true 3 4) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x30 : ¬ p true 1 4) (_x17 : ¬ p false 3 5) (_x36 : ¬ p true 2 6) (_x26 : p true 0 5) (_x33 : ¬ p true 2 3) (_x1 : p false 0 1) (_x11 : ¬ p false 1 6) (_x3 : ¬ p false 0 3) (_x35 : ¬ p true 2 5) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p false 0 5 := fun t => c50 h t _x1 h1 h3 h0 h2
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h9 : ¬ p true 1 2 := fun t => c321 h h8 _x23 t h7 _x42 h5
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c5028 h t h9 _x42 _x37 _x25 _x30 _x17 _x36 _x33 _x1 h7 _x3 _x35)
  have h11 : ¬ p true 2 4 := fun t => c645 h h8 _x23 t h10 _x42 h5
  have h12 : ¬ p true 1 3 := fun t => c607 h _x26 _x25 h10 h7 t h5
  have h13 : ¬ p true 1 5 := fun t => c573 h _x25 h8 h5 t h7 h10
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1207 h t h12 _x30 h13 _x33 h11 _x35 _x36)
  have h18 : ¬ p false 5 6 := fun t => c804 h h16 h15 h3 h14 h6 t
  have h19 : ¬ p false 3 6 := fun t => c840 h h16 h1 h3 t h6 h2
  have h20 : ¬ p false 4 6 := fun t => c808 h h16 h15 h3 t h6 h2
  have h21 : ¬ p false 0 4 := fun t => c58 h t _x1 h16 h2 h0 h3
  have h22 : ¬ p true 4 5 := fun t => c545 h h8 h17 h7 h10 t h5
  have h23 : p false 0 2 := Classical.byContradiction (fun t => c1113 h t _x3 h21 h4 _x11 h19 h20 h18)
  have h24 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h22)
  exact c68 h h23 _x1 h16 h24 h3 h0
theorem c5030 (_x37 : ¬ p true 3 4) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x30 : ¬ p true 1 4) (_x17 : ¬ p false 3 5) (_x36 : ¬ p true 2 6) (_x26 : p true 0 5) (_x33 : ¬ p true 2 3) (_x1 : p false 0 1) (_x11 : ¬ p false 1 6) (_x3 : ¬ p false 0 3) (_x35 : ¬ p true 2 5) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : ¬ p false 0 5 := fun t => c50 h t _x1 h0 h7 h3 h6
  have h9 : ¬ p false 0 6 := fun t => c170 h t _x1 h0 h7 h3 h2
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h11 : ¬ p true 5 6 := fun t => c5029 h t _x37 _x25 _x23 _x30 _x17 _x36 _x26 _x33 _x1 _x11 _x3 _x35
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 1 5 := fun t => c836 h t h0 h7 h3 h2 h12
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h15 : ¬ p true 4 6 := fun t => c573 h _x25 h5 h1 h14 h4 t
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : ¬ p false 1 3 := fun t => c796 h h0 t h3 h6 h12 h16
  have h18 : ¬ p false 0 2 := fun t => c404 h t _x1 h0 h16 h12 h6
  have h19 : p true 1 3 := Classical.byContradiction (fun t => c8 h h17 t)
  have h20 : p false 1 2 := Classical.byContradiction (fun t => c874 h h18 _x3 h8 h9 t h17 h13 _x11)
  have h21 : ¬ p true 4 5 := fun t => c605 h h10 _x25 t h1 h19 h4
  have h22 : ¬ p false 3 6 := fun t => c774 h h0 h20 h6 h12 t h7
  have h23 : p true 1 2 := Classical.byContradiction (fun t => c1487 h t _x33 _x35 _x36 _x30 _x37 h21 h15)
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  exact c319 h _x26 _x23 h23 h4 h24 h1
theorem c5033 (_x29 : p true 1 3) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x9 : p false 1 4) (_x38 : p true 3 5) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x32 : p true 1 6) (_x24 : p true 0 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c607 h t _x25 _x41 _x32 _x29 _x38
  have h1 : ¬ p true 2 4 := fun t => c217 h _x24 _x23 t _x41 _x32 _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  exact c396 h h2 _x1 _x9 h3 _x15 _x21
theorem c5042 (_x25 : p true 0 4) (_x38 : p true 3 5) (_x11 : ¬ p false 1 6) (_x27 : ¬ p true 0 6) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x33 : ¬ p true 2 3) (_x23 : p true 0 2) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x36 : ¬ p true 2 6) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p true 3 4 := fun t => c79 h _x25 _x23 h2 h1 _x38 t
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : ¬ p false 4 5 := fun t => c686 h _x6 _x3 h5 t _x14 h3
  have h7 : ¬ p false 2 4 := fun t => c682 h _x6 _x3 h5 t _x14 _x21
  have h8 : ¬ p false 0 4 := fun t => c714 h _x6 t h5 _x12 _x14 _x21
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c1274 h _x1 _x7 _x10 _x11 h8 h7 h6 t)
  have h12 : ¬ p true 5 6 := fun t => c441 h _x25 _x23 h2 h0 t h9
  have h13 : ¬ p true 1 3 := fun t => c73 h _x25 _x23 h2 t _x38 h9
  have h14 : ¬ p true 0 3 := fun t => c127 h _x25 t _x38 h1 h2 h10
  have h15 : ¬ p false 0 5 := fun t => c730 h _x6 t _x14 _x12 h5 h11
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c1758 h h14 h13 _x33 h4 _x27 _x36 t h12)
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  exact c439 h h17 _x23 h2 h0 h16 h9
theorem c5043 (_x38 : p true 3 5) (_x11 : ¬ p false 1 6) (_x27 : ¬ p true 0 6) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x33 : ¬ p true 2 3) (_x23 : p true 0 2) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x8 : p false 1 3) (_x21 : p false 5 6) (_x36 : ¬ p true 2 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p false 1 5 := fun t => c350 h _x6 _x3 _x8 t _x14 h0
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h h1 t)
  have h3 : ¬ p false 0 1 := fun t => c274 h _x6 t _x8 _x12 _x14 _x21
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h5 : ¬ p false 1 2 := fun t => c346 h _x6 _x3 _x8 t _x14 _x21
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h5 t)
  have h7 : ¬ p true 0 4 := fun t => c5042 h t _x38 _x11 _x27 h1 h3 h5 _x6 _x3 _x33 _x23 _x12 _x14 _x21 _x36
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : ¬ p false 3 4 := fun t => c714 h _x6 h8 t _x12 _x14 _x21
  have h10 : ¬ p false 1 4 := fun t => c252 h _x6 h8 t _x8 _x12 h0
  have h11 : ¬ p false 4 5 := fun t => c680 h h8 _x3 _x12 h0 _x21 t
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h15 : ¬ p true 2 5 := fun t => c53 h _x23 h4 h13 h12 _x38 t
  have h16 : ¬ p true 2 4 := fun t => c65 h _x23 h4 h2 _x38 h12 t
  have h17 : ¬ p true 0 5 := fun t => c75 h t _x23 h6 h13 h12 _x38
  have h18 : ¬ p true 0 3 := fun t => c77 h t _x23 h6 h13 h14 _x38
  exact c937 h h18 h7 h17 _x27 _x33 h16 h15 _x36
theorem c5044 (_x4 : p false 0 4) (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 2 4 := fun t => c706 h _x6 _x4 t _x12 _x17 _x21
  have h1 : ¬ p false 3 4 := fun t => c714 h _x6 _x4 t _x12 _x14 _x21
  have h2 : ¬ p false 4 5 := fun t => c680 h _x4 _x3 _x12 _x15 _x21 t
  have h3 : ¬ p false 4 6 := fun t => c676 h _x4 _x3 _x12 _x14 _x21 t
  exact c1272 h _x1 _x7 _x10 _x11 h0 h1 h2 h3
theorem c5045 (_x19 : ¬ p false 4 5) (_x16 : ¬ p false 3 4) (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x14 : p false 2 5) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c1273 h _x1 _x7 _x10 _x11 _x4 _x16 _x19 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c1276 h _x1 _x7 _x10 _x11 _x4 t _x16 _x19)
  exact c690 h _x6 _x3 _x17 _x14 h1 h0
theorem c5046 (_x16 : ¬ p false 3 4) (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x21 : p false 5 6) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c5045 h t _x16 _x4 _x17 _x11 _x10 _x1 _x7 _x6 _x3 _x14)
  have h1 : ¬ p false 2 4 := fun t => c670 h _x6 _x3 _x12 t h0 _x21
  have h2 : ¬ p false 4 6 := fun t => c674 h _x6 _x3 _x12 _x14 h0 t
  exact c1275 h _x1 _x7 _x10 _x11 _x4 h1 _x16 h2
theorem c5047 (_x37 : p true 3 4) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x41 : ¬ p true 4 6) (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x31 : p true 1 5) (_x28 : p true 1 2) (_x36 : ¬ p true 2 6) : False := by
  have h0 : ¬ p true 0 3 := fun t => c125 h _x26 t _x37 _x34 _x28 _x31
  have h1 : ¬ p true 1 3 := fun t => c95 h _x26 _x23 _x34 _x37 t _x31
  exact c1753 h h0 h1 _x33 _x38 _x27 _x36 _x41 _x42
theorem c5048 (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x41 : ¬ p true 4 6) (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x28 : p true 1 2) (_x36 : ¬ p true 2 6) : False := by
  have h0 : ¬ p true 3 4 := fun t => c5047 h t _x33 _x38 _x41 _x27 _x42 _x26 _x23 _x34 _x31 _x28 _x36
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c1738 h t _x33 h0 _x38 _x27 _x36 _x41 _x42)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c1743 h t _x33 h0 _x38 _x27 _x36 _x41 _x42)
  exact c107 h _x26 h2 h1 _x28 _x34 _x40
theorem c5049 (_x38 : ¬ p true 3 5) (_x41 : ¬ p true 4 6) (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x30 : p true 1 4) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x36 : ¬ p true 2 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c5048 h t _x38 _x41 _x27 _x42 _x26 _x23 _x34 _x40 _x31 _x28 _x36)
  have h1 : ¬ p true 1 3 := fun t => c83 h _x26 _x23 h0 t _x30 _x40
  have h2 : ¬ p true 3 4 := fun t => c23 h _x26 _x22 _x28 h0 t _x40
  have h3 : ¬ p true 0 3 := fun t => c67 h t _x22 _x31 _x40 _x34 h0
  exact c1748 h h3 h1 h2 _x38 _x27 _x36 _x41 _x42
theorem c5050 (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x8 : p false 1 3) (_x21 : p false 5 6) (_x36 : ¬ p true 2 6) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p false 1 5 := fun t => c350 h _x6 _x3 _x8 t _x14 h1
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : ¬ p false 0 1 := fun t => c274 h _x6 t _x8 _x12 _x14 _x21
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h6 : ¬ p false 1 2 := fun t => c346 h _x6 _x3 _x8 t _x14 _x21
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h8 : ¬ p false 0 4 := fun t => c5044 h t _x17 _x11 h2 h4 h6 _x6 _x3 _x12 _x14 _x21 h1
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c5046 h t h8 _x17 _x11 h2 h4 h6 _x6 _x3 _x12 _x14 _x21)
  have h10 : ¬ p false 4 5 := fun t => c686 h _x6 _x3 h9 t _x14 h1
  have h11 : ¬ p false 2 4 := fun t => c682 h _x6 _x3 h9 t _x14 _x21
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c1274 h h4 h6 h2 _x11 h8 h11 h10 t)
  have h15 : ¬ p false 1 4 := fun t => c812 h t _x8 _x17 _x14 h1 h14
  have h16 : ¬ p false 0 2 := fun t => c656 h _x3 t _x14 _x21 h14 h9
  have h17 : ¬ p false 0 5 := fun t => c730 h _x6 t _x14 _x12 h9 h14
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h19 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h21 : ¬ p true 5 6 := fun t => c445 h h20 h19 h13 h18 h0 t
  have h22 : ¬ p true 0 6 := fun t => c447 h t h19 h13 h12 h3 h0
  have h23 : ¬ p true 4 6 := fun t => c439 h h20 h19 h7 h0 t h12
  have h24 : p true 3 5 := Classical.byContradiction (fun t => c5049 h t h23 h22 h21 h20 h19 h18 h13 h12 h3 h5 h7 _x36)
  have h25 : ¬ p true 2 3 := fun t => c57 h h19 h5 h18 h12 h24 t
  exact c5043 h h24 _x11 h22 _x6 _x3 h25 h19 _x12 _x14 _x8 _x21 _x36
theorem c5055 (_x25 : p true 0 4) (_x29 : p true 1 3) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x15 : p false 2 6) (_x34 : p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 3 4 := fun t => c79 h _x25 _x23 _x28 _x31 _x38 t
  have h1 : ¬ p true 0 5 := fun t => c135 h t _x25 _x34 _x28 _x29 _x38
  have h2 : ¬ p true 4 5 := fun t => c73 h _x25 _x23 _x28 _x29 _x38 t
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  exact c740 h _x6 h4 h5 h3 _x12 _x15
theorem c5056 (_x16 : p false 3 4) (_x5 : p false 0 5) (_x29 : p true 1 3) (_x9 : p false 1 4) (_x6 : p false 0 6) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x15 : p false 2 6) (_x34 : p true 2 4) : False := by
  have h0 : ¬ p false 0 1 := fun t => c170 h _x6 t _x9 _x16 _x12 _x15
  have h1 : ¬ p false 4 5 := fun t => c740 h _x6 _x5 t _x16 _x12 _x15
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h0 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  exact c45 h _x23 h2 _x29 _x38 h3 _x34
theorem c5060 (_x20 : p false 4 6) (_x1 : p false 0 1) (_x7 : ¬ p false 1 2) (_x16 : ¬ p false 3 4) (_x5 : p false 0 5) (_x8 : ¬ p false 1 3) (_x9 : p false 1 4) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x2 : ¬ p false 0 2) (_x15 : p false 2 6) (_x13 : ¬ p false 2 4) : False := by
  have h0 : ¬ p false 3 5 := fun t => c726 h _x5 _x4 _x20 _x15 _x12 t
  have h1 : ¬ p false 0 3 := fun t => c174 h t _x1 _x9 _x20 _x15 _x12
  have h2 : ¬ p false 2 5 := fun t => c402 h _x5 _x1 _x9 _x20 _x15 t
  exact c1436 h _x2 _x7 _x13 h2 h1 _x8 _x16 h0
theorem c5061 (_x14 : ¬ p false 2 5) (_x18 : p false 3 6) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x16 : ¬ p false 3 4) (_x5 : p false 0 5) (_x8 : ¬ p false 1 3) (_x9 : p false 1 4) (_x4 : p false 0 4) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x2 : ¬ p false 0 2) (_x38 : p true 3 5) (_x15 : p false 2 6) (_x13 : ¬ p false 2 4) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p true 1 6 := fun t => c767 h t _x28 h1 _x38 h0 _x41
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : ¬ p false 0 3 := fun t => c240 h _x4 t _x12 _x15 h3 _x9
  have h5 : ¬ p false 3 5 := fun t => c592 h _x5 _x4 _x9 h3 _x18 t
  exact c1436 h _x2 _x7 _x13 _x14 h4 _x8 _x16 h5
theorem c5063 (_x18 : p false 3 6) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x4 : p false 0 4) (_x6 : p false 0 6) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x34 : p true 2 4) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p false 4 5 := fun t => c722 h _x6 _x4 t _x14 _x12 _x18
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  have h3 : ¬ p true 0 1 := fun t => c45 h _x23 t _x29 _x38 h2 _x34
  have h4 : ¬ p true 0 3 := fun t => c77 h t _x23 h0 _x30 h2 _x38
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  exact c3838 h _x18 _x12 _x8 _x21 _x14 _x7 _x6 _x4 h6 h5
theorem c5064 (_x41 : p true 4 6) (_x39 : p true 3 6) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x15 : p false 2 6) (_x34 : p true 2 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c763 h t _x28 _x34 _x41 _x39 _x38
  have h1 : ¬ p true 0 3 := fun t => c197 h t _x23 _x28 _x30 _x41 _x39
  have h2 : ¬ p true 0 1 := fun t => c165 h _x23 t _x29 _x39 _x41 _x34
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  exact c294 h h4 h5 h3 _x21 _x15 _x12
theorem c5065 (_x21 : p false 5 6) (_x14 : p false 2 5) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x4 : p false 0 4) (_x37 : p true 3 4) (_x6 : p false 0 6) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x36 : ¬ p true 2 6) (_x34 : p true 2 4) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 0 5 := fun t => c91 h t _x23 _x34 _x30 _x29 _x38
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p false 3 6 := fun t => c5063 h t _x21 _x14 _x7 _x8 _x4 _x6 _x30 _x29 _x12 _x23 _x38 _x34
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : ¬ p true 4 6 := fun t => c5064 h t h4 _x21 h0 _x30 _x29 _x12 _x23 _x38 h2 _x34
  have h6 : ¬ p true 0 6 := fun t => c195 h t _x23 h0 _x30 _x37 h4
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h8 : ¬ p false 0 3 := fun t => c676 h _x4 t _x12 _x14 _x21 h7
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p true 4 5 := fun t => c77 h h9 _x23 h0 _x30 t _x38
  have h11 : ¬ p true 1 6 := fun t => c213 h h9 _x23 _x34 _x30 t h4
  have h12 : ¬ p true 1 5 := fun t => c93 h h9 _x23 _x34 _x30 t _x38
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c1905 h h1 h12 t h10 h6 h11 _x36 h5)
  have h16 : ¬ p false 0 1 := fun t => c420 h _x4 t h14 h2 _x14 h13
  have h17 : ¬ p true 0 1 := fun t => c53 h _x23 t _x30 _x37 _x38 h15
  exact c1 h h16 h17
theorem c5066 (_x14 : p false 2 5) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x4 : p false 0 4) (_x37 : p true 3 4) (_x6 : p false 0 6) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x36 : ¬ p true 2 6) (_x34 : p true 2 4) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 0 5 := fun t => c91 h t _x23 _x34 _x30 _x29 _x38
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 5 6 := fun t => c5065 h t _x14 _x7 _x8 _x4 _x37 _x6 _x30 _x29 _x12 _x23 _x38 _x36 _x34
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p true 0 6 := fun t => c311 h t _x23 h0 _x29 _x38 h4
  have h6 : ¬ p true 4 6 := fun t => c765 h _x29 h0 _x34 t h4 _x38
  have h7 : ¬ p true 1 6 := fun t => c755 h t h0 _x34 _x37 _x38 h4
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h9 : ¬ p false 3 6 := fun t => c728 h h2 _x4 h8 t _x12 _x14
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 1 5 := fun t => c757 h t h0 _x34 _x37 h10 h4
  have h12 : ¬ p true 4 5 := fun t => c761 h _x29 h0 _x34 t h4 h10
  have h13 : ¬ p true 2 5 := fun t => c775 h _x30 h0 t h4 h10 _x37
  exact c1905 h h1 h11 h13 h12 h5 h7 _x36 h6
theorem c5067 (_x39 : p true 3 6) (_x27 : ¬ p true 0 6) (_x42 : p true 5 6) (_x28 : p true 1 2) (_x26 : ¬ p true 0 5) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x12 : p false 2 3) (_x38 : p true 3 5) (_x34 : p true 2 4) : False := by
  have h0 : ¬ p true 2 6 := fun t => c817 h _x30 _x29 _x38 _x42 t _x34
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 _x34 t _x42 _x38
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h5 : ¬ p true 4 5 := fun t => c761 h _x29 _x28 _x34 t _x42 _x39
  have h6 : ¬ p true 2 5 := fun t => c825 h _x30 _x29 _x39 _x42 t _x34
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h8 : ¬ p false 3 4 := fun t => c740 h h2 h4 h7 t _x12 h1
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : ¬ p true 1 6 := fun t => c755 h t _x28 _x34 h9 _x38 _x42
  have h11 : ¬ p true 1 5 := fun t => c757 h t _x28 _x34 h9 _x39 _x42
  exact c1905 h _x26 h11 h6 h5 _x27 h10 h0 h3
theorem c5068 (_x40 : ¬ p true 4 5) (_x31 : ¬ p true 1 5) (_x42 : p true 5 6) (_x7 : ¬ p false 1 2) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x12 : p false 2 3) (_x2 : ¬ p false 0 2) (_x38 : p true 3 5) (_x13 : ¬ p false 2 4) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : ¬ p true 0 6 := fun t => c311 h t h1 h0 _x29 _x38 _x42
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : ¬ p true 2 6 := fun t => c817 h _x30 _x29 _x38 _x42 t h4
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : ¬ p true 0 5 := fun t => c91 h t h1 h4 _x30 _x29 _x38
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h10 : ¬ p false 1 3 := fun t => c372 h h3 h8 h9 t _x12 h6
  have h11 : ¬ p true 3 6 := fun t => c5067 h t h2 _x42 h0 h7 _x30 _x29 _x12 _x38 h4
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p true 4 6 := fun t => c765 h _x29 h0 h4 t _x42 _x38
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c1903 h h7 _x31 t _x40 h2 h5 h11 h13)
  have h17 : ¬ p false 3 4 := fun t => c740 h h3 h8 h15 t _x12 h6
  have h18 : ¬ p false 0 3 := fun t => c678 h h8 t _x12 h6 h14 h15
  have h19 : ¬ p true 0 4 := fun t => c103 h t h1 h16 _x38 _x29 _x30
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  have h21 : ¬ p false 3 5 := fun t => c726 h h8 h20 h14 h6 _x12 t
  have h22 : ¬ p false 2 5 := fun t => c722 h h3 h20 h15 t _x12 h12
  exact c1436 h _x2 _x7 _x13 h22 h18 h10 h17 h21
theorem c5069 (_x31 : ¬ p true 1 5) (_x21 : ¬ p false 5 6) (_x7 : ¬ p false 1 2) (_x9 : ¬ p false 1 4) (_x29 : p true 1 3) (_x12 : p false 2 3) (_x2 : ¬ p false 0 2) (_x38 : p true 3 5) (_x13 : ¬ p false 2 4) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p true 0 5 := fun t => c91 h t h2 h0 h1 _x29 _x38
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : ¬ p true 0 6 := fun t => c311 h t h2 h4 _x29 _x38 h5
  have h7 : ¬ p true 3 6 := fun t => c5067 h t h6 h5 h4 h3 h1 _x29 _x12 _x38 h0
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p true 2 6 := fun t => c817 h h1 _x29 _x38 h5 t h0
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : ¬ p true 4 6 := fun t => c765 h _x29 h4 h0 t h5 _x38
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h16 : ¬ p false 1 3 := fun t => c372 h h13 h14 h15 t _x12 h10
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c5068 h t _x31 h5 _x7 h1 _x29 _x12 _x2 _x38 _x13)
  have h18 : ¬ p true 0 4 := fun t => c73 h t h2 h4 _x29 _x38 h17
  have h19 : ¬ p true 0 1 := fun t => c45 h h2 t _x29 _x38 h17 h0
  have h20 : ¬ p true 0 3 := fun t => c77 h t h2 h4 h1 h17 _x38
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h22 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h19)
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h24 : ¬ p false 3 5 := fun t => c726 h h14 h21 h12 h10 _x12 t
  have h25 : ¬ p false 2 5 := fun t => c728 h h14 h21 h12 h8 _x12 t
  have h26 : ¬ p false 4 5 := fun t => c532 h h23 h22 h15 t h12 h8
  have h27 : ¬ p false 1 6 := fun t => c360 h h14 h23 _x12 h10 t h15
  exact c1312 h _x7 h16 _x9 h27 h25 h24 h26 _x21
theorem c5070 (_x21 : ¬ p false 5 6) (_x7 : ¬ p false 1 2) (_x9 : ¬ p false 1 4) (_x29 : p true 1 3) (_x12 : p false 2 3) (_x2 : ¬ p false 0 2) (_x38 : p true 3 5) (_x13 : ¬ p false 2 4) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p true 0 5 := fun t => c91 h t h1 h2 h3 _x29 _x38
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h7 : ¬ p true 0 6 := fun t => c311 h t h1 h0 _x29 _x38 h6
  have h8 : ¬ p true 4 6 := fun t => c765 h _x29 h0 h2 t h6 _x38
  have h9 : ¬ p true 2 6 := fun t => c817 h h3 _x29 _x38 h6 t h2
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h13 : ¬ p true 3 6 := fun t => c5067 h t h7 h6 h0 h4 h3 _x29 _x12 _x38 h2
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c5069 h t _x21 _x7 _x9 _x29 _x12 _x2 _x38 _x13)
  have h16 : ¬ p true 0 3 := fun t => c93 h t h1 h2 h3 h15 _x38
  have h17 : ¬ p true 0 4 := fun t => c5055 h t _x29 h0 h10 _x12 h1 _x38 h12 h2 h15
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h20 : ¬ p false 4 5 := fun t => c678 h h5 h18 _x12 h12 h11 t
  have h21 : ¬ p false 3 5 := fun t => c726 h h5 h19 h11 h12 _x12 t
  have h22 : ¬ p false 2 5 := fun t => c728 h h5 h19 h11 h14 _x12 t
  have h23 : p true 4 5 := Classical.byContradiction (fun t => c19 h h20 t)
  have h24 : ¬ p true 0 1 := fun t => c45 h h1 t _x29 _x38 h23 h2
  have h25 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h24)
  have h26 : p true 1 6 := Classical.byContradiction (fun t => c1146 h h24 h16 h17 h4 t h9 h13 h8)
  have h27 : ¬ p false 1 3 := fun t => c156 h h19 h25 t _x12 h12 h11
  have h28 : ¬ p true 3 4 := fun t => c755 h h26 h0 h2 t _x38 h6
  have h29 : p false 1 6 := Classical.byContradiction (fun t => c1312 h _x7 h27 _x9 t h22 h21 h20 _x21)
  have h30 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h28)
  exact c178 h h19 h25 h29 h12 _x12 h30
theorem c5071 (_x42 : p true 5 6) (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x26 : ¬ p true 0 5) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x12 : p false 2 3) (_x38 : p true 3 5) (_x34 : p true 2 4) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 _x34 t _x42 _x38
  have h3 : ¬ p true 2 6 := fun t => c817 h _x30 _x29 _x38 _x42 t _x34
  have h4 : ¬ p true 3 6 := fun t => c761 h _x29 _x28 _x34 _x40 _x42 t
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c1146 h _x22 _x24 _x25 _x26 t h3 h4 h2)
  have h7 : ¬ p false 3 4 := fun t => c716 h h1 h0 t _x12 h5 _x21
  have h8 : ¬ p true 3 4 := fun t => c755 h h6 _x28 _x34 t _x38 _x42
  exact c16 h h7 h8
theorem c5072 (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x39 : ¬ p true 3 6) (_x37 : p true 3 4) (_x42 : ¬ p true 5 6) (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x28 : p true 1 2) (_x26 : ¬ p true 0 5) (_x38 : p true 3 5) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c1142 h _x22 _x24 _x25 _x26 _x36 _x39 t _x42)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c1145 h _x22 _x24 _x25 _x26 t _x36 _x39 _x42)
  exact c767 h h1 _x28 _x35 _x38 _x37 h0
theorem c5073 (_x39 : ¬ p true 3 6) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x6 : p false 0 6) (_x31 : p true 1 5) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x12 : p false 2 3) (_x38 : p true 3 5) (_x34 : p true 2 4) : False := by
  have h0 : ¬ p true 0 5 := fun t => c91 h t _x23 _x34 _x30 _x29 _x38
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 0 4 := fun t => c73 h t _x23 h2 _x29 _x38 _x40
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : ¬ p false 3 4 := fun t => c716 h h1 h4 t _x12 _x15 _x21
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : ¬ p true 0 1 := fun t => c45 h _x23 t _x29 _x38 _x40 _x34
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : ¬ p false 1 3 := fun t => c276 h h1 h8 t _x12 _x15 _x21
  have h10 : ¬ p true 0 3 := fun t => c93 h t _x23 _x34 _x30 _x31 _x38
  have h11 : ¬ p true 5 6 := fun t => c5071 h t h7 h3 _x40 h10 _x21 h2 h0 _x30 _x29 _x12 _x38 _x34
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h13 : ¬ p false 2 5 := fun t => c5063 h h12 _x21 t _x7 h9 h4 _x6 _x30 _x29 _x12 _x23 _x38 _x34
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c5072 h t h14 _x39 h6 h11 h7 h3 h10 h2 h0 _x38)
  have h16 : ¬ p true 1 6 := fun t => c807 h t _x29 h6 _x40 h14 h15
  have h17 : ¬ p true 4 6 := fun t => c783 h _x31 h2 h15 t h6 _x38
  exact c3320 h h0 h3 h7 _x39 h17 _x40 _x31 h6 h11 _x29 h16 h14 h2
theorem c5074 (_x39 : p true 3 6) (_x42 : ¬ p true 5 6) (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x31 : p true 1 5) (_x28 : p true 1 2) (_x26 : ¬ p true 0 5) (_x30 : p true 1 4) (_x38 : p true 3 5) (_x34 : p true 2 4) : False := by
  have h0 : ¬ p true 4 6 := fun t => c763 h _x31 _x28 _x34 t _x39 _x38
  have h1 : ¬ p true 2 6 := fun t => c781 h _x30 _x28 t _x39 _x38 _x40
  have h2 : ¬ p true 1 6 := fun t => c759 h t _x28 _x34 _x40 _x38 _x39
  exact c1144 h _x22 _x24 _x25 _x26 h2 h1 h0 _x42
theorem c5075 (_x40 : p true 4 5) (_x6 : p false 0 6) (_x31 : p true 1 5) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x12 : p false 2 3) (_x38 : p true 3 5) (_x34 : p true 2 4) : False := by
  have h0 : ¬ p true 0 3 := fun t => c93 h t _x23 _x34 _x30 _x31 _x38
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 0 5 := fun t => c91 h t _x23 _x34 _x30 _x29 _x38
  have h3 : ¬ p true 0 4 := fun t => c73 h t _x23 h1 _x29 _x38 _x40
  have h4 : ¬ p true 0 1 := fun t => c45 h _x23 t _x29 _x38 _x40 _x34
  have h5 : ¬ p true 5 6 := fun t => c5071 h t h4 h3 _x40 h0 _x21 h1 h2 _x30 _x29 _x12 _x38 _x34
  have h6 : ¬ p true 3 6 := fun t => c5074 h t h5 h4 h3 _x40 h0 _x31 h1 h2 _x30 _x38 _x34
  have h7 : ¬ p false 2 6 := fun t => c5073 h h6 t _x40 _x6 _x31 _x21 _x7 _x30 _x29 _x23 _x12 _x38 _x34
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p true 1 6 := fun t => c815 h t _x29 _x38 _x40 _x34 h8
  have h10 : ¬ p true 4 6 := fun t => c785 h _x29 h1 h8 t _x40 _x38
  exact c3325 h h2 h3 h4 h6 _x40 h10 _x30 h5 _x38 h9 h1
theorem c5076 (_x41 : ¬ p true 4 6) (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x34 : p true 2 4) (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x19 : p false 4 5) (_x31 : p true 1 5) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h3 : ¬ p false 1 3 := fun t => c512 h h0 h2 t h1 _x21 _x19
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h5 : ¬ p false 1 4 := fun t => c520 h h4 h2 t _x19 _x21 h1
  have h6 : ¬ p false 0 2 := fun t => c632 h h0 t _x12 h1 _x21 _x19
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h8 : ¬ p false 2 4 := fun t => c708 h h7 h0 t _x12 h1 _x21
  have h9 : ¬ p false 2 6 := fun t => c680 h h0 h4 _x12 t _x21 _x19
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c1143 h _x22 _x24 _x25 _x26 t _x39 _x41 _x42)
  have h13 : ¬ p false 2 5 := fun t => c676 h h0 h4 _x12 t _x21 h11
  have h14 : ¬ p false 1 5 := fun t => c532 h h4 h2 t _x19 h11 h1
  have h15 : ¬ p true 3 4 := fun t => c857 h h12 _x31 _x38 t _x34 h10
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c1163 h h3 h5 h14 t h6 h8 h13 h9)
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  exact c538 h h7 h2 h16 h1 h17 _x19
theorem c5077 (_x41 : p true 4 6) (_x39 : ¬ p true 3 6) (_x36 : p true 2 6) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x42 : ¬ p true 5 6) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 3 4 := fun t => c783 h _x31 _x28 _x36 _x41 t _x38
  have h1 : ¬ p true 2 5 := fun t => c813 h _x30 _x29 _x38 t _x36 _x41
  have h2 : ¬ p true 2 3 := fun t => c847 h _x31 _x30 _x41 _x36 t _x38
  exact c1693 h _x24 h2 h0 _x39 _x26 h1 _x40 _x42
theorem c5078 (_x1 : p false 0 1) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x2 : ¬ p false 0 2) (_x13 : ¬ p false 2 4) (_x18 : p false 3 6) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x21 : p false 5 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c532 h _x3 _x1 t _x19 _x20 _x18
  have h1 : ¬ p false 1 6 := fun t => c548 h _x3 _x1 t _x21 _x19 _x16
  exact c1163 h _x8 _x9 h0 h1 _x2 _x13 _x14 _x15
theorem c5079 (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x2 : ¬ p false 0 2) (_x13 : ¬ p false 2 4) (_x18 : p false 3 6) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x19 : p false 4 5) (_x21 : p false 5 6) : False := by
  have h0 : ¬ p false 0 1 := fun t => c5078 h t _x8 _x9 _x16 _x14 _x20 _x2 _x13 _x18 _x15 _x3 _x19 _x21
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c1183 h h0 _x8 _x9 t _x2 _x13 _x14 _x15)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c1178 h h0 _x8 _x9 t _x2 _x13 _x14 _x15)
  exact c600 h _x5 _x4 _x16 _x18 h2 h1
theorem c5080 (_x9 : ¬ p false 1 4) (_x16 : p false 3 4) (_x21 : p false 5 6) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x2 : ¬ p false 0 2) (_x13 : ¬ p false 2 4) (_x18 : p false 3 6) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c5079 h t _x9 _x16 _x14 _x20 _x2 _x13 _x18 _x15 _x3 _x5 _x4 _x19 _x21)
  have h1 : ¬ p false 1 6 := fun t => c596 h _x5 _x4 _x16 h0 t _x21
  have h2 : ¬ p false 0 1 := fun t => c512 h _x4 t h0 _x18 _x21 _x19
  have h3 : ¬ p false 1 5 := fun t => c608 h _x5 _x4 _x20 _x18 h0 t
  exact c1168 h h2 _x9 h3 h1 _x2 _x13 _x14 _x15
theorem c5081 (_x34 : p true 2 4) (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p true 0 5 := fun t => c91 h t _x23 _x34 _x30 _x29 _x38
  have h3 : ¬ p true 0 3 := fun t => c93 h t _x23 _x34 _x30 _x31 _x38
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h6 : ¬ p false 2 6 := fun t => c680 h h0 h5 _x12 t _x21 h1
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : ¬ p true 3 6 := fun t => c833 h _x31 _x30 _x34 h7 t _x38
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 2 4 := fun t => c708 h h4 h0 t _x12 h9 _x21
  have h11 : ¬ p false 0 2 := fun t => c632 h h0 t _x12 h9 _x21 h1
  have h12 : ¬ p true 4 6 := fun t => c5077 h t h8 h7 h3 h2 _x42 _x40 _x31 _x30 _x28 _x29 _x38
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c5076 h h12 t h8 h3 h2 _x34 _x25 _x42 h1 _x31 _x21 _x12 _x38)
  have h15 : ¬ p false 2 5 := fun t => c676 h h0 h5 _x12 t _x21 h13
  have h16 : ¬ p true 3 4 := fun t => c65 h _x23 h14 _x31 _x38 t _x34
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h19 : ¬ p true 0 6 := fun t => c279 h t h14 _x29 _x38 h17 h7
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h19)
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c5080 h t h18 _x21 h15 h13 h11 h10 h9 h6 h5 h4 h0 h1)
  have h22 : ¬ p false 1 3 := fun t => c550 h h20 h5 t h21 h1 _x21
  have h23 : ¬ p false 1 6 := fun t => c578 h h4 h5 h9 t h21 h1
  have h24 : ¬ p false 0 1 := fun t => c520 h h5 t h21 h1 _x21 h9
  have h25 : ¬ p false 1 5 := fun t => c584 h h0 h5 h9 _x21 t h21
  exact c1173 h h24 h22 h25 h23 h11 h10 h15 h6
theorem c5082 (_x3 : p false 0 3) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x19 : p false 4 5) (_x31 : p true 1 5) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 2 6 := fun t => c680 h _x4 _x3 _x12 t _x21 _x19
  have h1 : ¬ p false 0 6 := fun t => c670 h t _x3 _x12 _x13 _x19 _x21
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h4 : ¬ p true 0 5 := fun t => c379 h h3 t _x38 _x29 _x28 h2
  have h5 : ¬ p true 3 6 := fun t => c315 h h3 _x23 _x28 _x31 _x38 t
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  exact c708 h h6 _x4 _x13 _x12 h7 _x21
theorem c5083 (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) (_x39 : ¬ p true 3 6) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 6 := fun t => c341 h _x24 _x23 _x36 t _x31 _x38
  have h1 : ¬ p true 0 6 := fun t => c379 h t _x26 _x38 _x29 _x28 _x36
  exact c1844 h _x25 _x34 _x37 _x40 h1 h0 _x39 _x42
theorem c5084 (_x9 : p false 1 4) (_x6 : ¬ p false 0 6) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x2 : ¬ p false 0 2) (_x5 : ¬ p false 0 5) (_x18 : p false 3 6) (_x3 : ¬ p false 0 3) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 1 3 := fun t => c800 h _x9 t _x12 _x15 _x21 _x19
  have h1 : ¬ p false 1 6 := fun t => c842 h t _x9 _x19 _x14 _x12 _x18
  have h2 : ¬ p false 1 5 := fun t => c848 h t _x9 _x20 _x18 _x12 _x14
  exact c874 h _x2 _x3 _x5 _x6 _x7 h0 h2 h1
theorem c5085 (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x6 : ¬ p false 0 6) (_x2 : ¬ p false 0 2) (_x5 : ¬ p false 0 5) (_x18 : p false 3 6) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c875 h _x2 _x3 _x5 _x6 _x7 _x8 _x9 t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c876 h _x2 _x3 _x5 _x6 _x7 _x8 _x9 t)
  exact c858 h h0 h1 _x19 _x13 _x12 _x18
theorem c5086 (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p true 2 4 := fun t => c5081 h t _x25 _x42 _x40 _x31 _x30 _x21 h0 _x12 _x29 _x23 _x38
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p false 0 3 := fun t => c5082 h t h4 h2 h1 _x31 _x21 h0 _x12 _x29 _x23 _x38
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h8 : ¬ p false 0 5 := fun t => c708 h t h2 h4 _x12 h7 _x21
  have h9 : ¬ p false 0 2 := fun t => c632 h h2 t _x12 h7 _x21 h1
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h11 : ¬ p true 3 4 := fun t => c75 h h10 _x23 h0 _x30 t _x38
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h13 : ¬ p true 2 6 := fun t => c5083 h t h11 h10 _x39 h6 h3 _x25 _x42 _x40 _x31 h0 _x29 _x23 _x38
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c1843 h _x25 h3 h11 _x40 t h13 _x39 _x42)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c1842 h _x25 h3 h11 _x40 t h13 _x39 _x42)
  have h17 : ¬ p true 2 5 := fun t => c365 h h15 h6 _x38 t h0 h16
  have h18 : ¬ p true 4 6 := fun t => c615 h h15 h10 _x38 _x29 _x30 t
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h21 : ¬ p false 0 6 := fun t => c714 h t h2 h12 _x12 h19 _x21
  have h22 : ¬ p false 1 4 := fun t => c5084 h t h21 h20 h19 h14 h9 h8 h7 h5 h1 _x21 _x7 _x12
  have h23 : p false 1 3 := Classical.byContradiction (fun t => c5085 h t h22 h21 h9 h8 h7 h5 h4 h1 _x7 _x12)
  have h24 : ¬ p false 1 6 := fun t => c794 h t h23 _x12 h19 h1 h20
  have h25 : ¬ p false 1 5 := fun t => c798 h t h23 _x12 h14 h20 h1
  exact c873 h h9 h5 h8 h21 _x7 h22 h25 h24
theorem c5087 (_x26 : p true 0 5) (_x39 : p true 3 6) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 6 := fun t => c315 h t _x23 _x28 _x31 _x38 _x39
  have h1 : ¬ p true 2 6 := fun t => c369 h _x26 _x24 _x39 t _x28 _x31
  have h2 : ¬ p true 3 4 := fun t => c75 h _x26 _x23 _x28 _x30 t _x38
  have h3 : ¬ p true 1 6 := fun t => c319 h _x26 _x23 _x28 t _x39 _x38
  exact c1845 h _x25 _x34 h2 _x40 h0 h3 h1 _x42
theorem c5088 (_x11 : p false 1 6) (_x14 : p false 2 5) (_x16 : ¬ p false 3 4) (_x15 : p false 2 6) (_x18 : ¬ p false 3 6) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 4 := fun t => c496 h _x6 _x5 _x14 _x13 t _x11
  have h1 : ¬ p false 0 1 := fun t => c422 h _x5 t _x11 _x20 _x13 _x14
  have h2 : ¬ p false 1 5 := fun t => c480 h _x5 _x4 _x13 _x15 _x11 t
  exact c1233 h h1 _x7 h0 h2 _x3 _x16 _x17 _x18
theorem c5089 (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x16 : ¬ p false 3 4) (_x15 : p false 2 6) (_x18 : ¬ p false 3 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c1213 h _x7 _x9 t _x11 _x3 _x16 _x17 _x18)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1228 h t _x7 _x9 _x11 _x3 _x16 _x17 _x18)
  exact c410 h _x6 h1 h0 _x19 _x13 _x15
theorem c5090 (_x15 : p false 2 6) (_x5 : p false 0 5) (_x6 : p false 0 6) (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x19 : p false 4 5) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c738 h _x6 _x5 _x19 _x13 _x12 t
  have h1 : ¬ p false 3 5 := fun t => c706 h _x6 _x4 _x13 _x12 t _x21
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : ¬ p false 3 4 := fun t => c716 h _x5 _x4 t _x12 _x15 _x21
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : ¬ p true 2 5 := fun t => c101 h h2 _x23 t _x31 _x30 h4
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : ¬ p false 1 6 := fun t => c5088 h t h6 h3 _x15 h0 _x5 h1 _x6 _x20 _x3 _x13 _x4 _x7
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c5089 h t h7 h3 _x15 h0 h1 _x6 _x3 _x13 _x19 _x7)
  have h9 : ¬ p false 0 1 := fun t => c394 h _x6 t h8 _x13 h6 _x21
  have h10 : ¬ p false 1 5 := fun t => c470 h _x6 _x4 h8 t h6 _x15
  exact c1223 h h9 _x7 h10 h7 _x3 h3 h1 h0
theorem c5091 (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p true 2 4 := fun t => c5081 h t _x25 _x42 _x40 _x31 _x30 _x21 h1 _x12 _x29 _x23 _x38
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p false 0 3 := fun t => c5082 h t h4 h2 h0 _x31 _x21 h1 _x12 _x29 _x23 _x38
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c5086 h t _x25 _x42 _x40 _x31 _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h8 : ¬ p true 4 6 := fun t => c197 h h6 _x23 h1 _x30 t h7
  have h9 : ¬ p true 0 6 := fun t => c315 h t _x23 h1 _x31 _x38 h7
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h12 : ¬ p false 3 5 := fun t => c706 h h11 h2 h4 _x12 t _x21
  have h13 : ¬ p true 0 5 := fun t => c5087 h t h7 h6 h3 _x25 _x42 _x40 _x31 _x30 h1 _x23 _x38
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 3 6 := fun t => c738 h h11 h14 h0 h4 _x12 t
  have h16 : ¬ p false 2 6 := fun t => c5090 h t h14 h11 h10 h5 h4 h2 h0 _x31 _x30 _x21 _x7 _x12 _x23
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : ¬ p true 1 6 := fun t => c341 h h6 _x23 h17 t _x31 _x38
  have h19 : ¬ p true 0 1 := fun t => c293 h _x23 t _x31 _x38 h7 h17
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h19)
  have h22 : ¬ p false 1 3 := fun t => c256 h h11 h2 h4 _x12 t h20
  have h23 : ¬ p false 0 2 := fun t => c428 h t h21 h20 _x21 h0 h4
  have h24 : ¬ p false 2 5 := fun t => c426 h h2 h21 h20 _x21 t h4
  exact c1424 h h23 _x7 h24 h16 h5 h22 h12 h15
theorem c5092 (_x6 : p false 0 6) (_x13 : p false 2 4) (_x24 : p true 0 3) (_x5 : p false 0 5) (_x14 : p false 2 5) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c738 h _x6 _x5 _x19 _x13 _x12 t
  have h1 : ¬ p false 4 6 := fun t => c730 h _x6 _x5 _x14 _x12 _x16 t
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  exact c197 h _x24 _x23 _x28 _x30 h3 h2
theorem c5093 (_x11 : p false 1 6) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x6 : ¬ p false 0 6) (_x13 : p false 2 4) (_x3 : ¬ p false 0 3) (_x14 : p false 2 5) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 1 3 := fun t => c2823 h _x14 _x3 _x20 _x6 _x4 _x2 _x11 _x18 _x16 _x12 t _x13
  have h1 : ¬ p false 1 5 := fun t => c858 h _x11 t _x19 _x13 _x12 _x18
  have h2 : ¬ p false 1 4 := fun t => c842 h _x11 t _x19 _x14 _x12 _x18
  exact c881 h _x2 _x3 _x4 _x6 _x7 h0 h2 h1
theorem c5094 (_x8 : ¬ p false 1 3) (_x11 : ¬ p false 1 6) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x14 : p false 2 5) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c880 h _x2 _x3 _x4 _x6 _x7 _x8 t _x11)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c879 h _x2 _x3 _x4 _x6 _x7 _x8 t _x11)
  exact c848 h h1 h0 _x20 _x18 _x12 _x14
theorem c5095 (_x3 : ¬ p false 0 3) (_x5 : p false 0 5) (_x14 : p false 2 5) (_x25 : p true 0 4) (_x19 : p false 4 5) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 3 4 := fun t => c79 h _x25 _x23 h0 _x31 _x38 t
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p true 2 4 := fun t => c93 h h3 _x23 t _x30 _x31 _x38
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p false 0 6 := fun t => c5092 h t h5 h3 _x5 _x14 h2 _x19 _x30 h0 _x12 _x23
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : ¬ p true 4 6 := fun t => c571 h h7 h3 _x38 _x31 _x30 t
  have h9 : ¬ p true 3 6 := fun t => c591 h h7 _x25 _x30 _x31 _x38 t
  have h10 : ¬ p true 2 6 := fun t => c363 h h7 h3 _x38 _x31 h0 t
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h14 : ¬ p false 0 2 := fun t => c624 h _x5 t _x12 h2 h11 _x21
  have h15 : ¬ p false 0 4 := fun t => c708 h _x5 t h5 _x12 h12 _x21
  have h16 : ¬ p false 1 6 := fun t => c5093 h t h15 h14 h12 h11 h6 h5 _x3 _x14 h2 _x19 _x7 _x12
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c5094 h t h16 h15 h14 h12 h11 h6 _x3 _x14 _x7 _x12)
  have h18 : ¬ p false 1 4 := fun t => c796 h t h17 _x12 _x14 _x21 h11
  have h19 : ¬ p false 1 5 := fun t => c798 h t h17 _x12 h13 h11 _x19
  exact c878 h h14 _x3 h15 h6 _x7 h18 h19 h16
theorem c5096 (_x13 : p false 2 4) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p false 0 6 := fun t => c670 h t _x3 _x12 _x13 h0 _x21
  have h2 : ¬ p false 2 6 := fun t => c684 h _x5 _x3 _x16 _x13 t _x21
  have h3 : ¬ p false 4 6 := fun t => c672 h _x5 _x3 _x12 _x13 t _x21
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h7 : ¬ p true 3 6 := fun t => c591 h h4 _x25 _x30 _x31 _x38 t
  have h8 : ¬ p true 0 5 := fun t => c379 h h4 t _x38 _x29 _x28 h5
  have h9 : ¬ p true 0 3 := fun t => c363 h h4 t _x38 _x31 _x28 h5
  exact c5077 h h6 h7 h5 h9 h8 _x42 _x40 _x31 _x30 _x28 _x29 _x38
theorem c5097 (_x5 : p false 0 5) (_x42 : ¬ p true 5 6) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c5091 h t _x42 _x40 _x31 _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 2 5 := fun t => c103 h h0 _x23 t _x38 _x29 _x30
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 3 4 := fun t => c79 h h0 _x23 h3 _x31 _x38 t
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : ¬ p true 2 3 := fun t => c89 h h0 _x23 t _x38 _x31 _x30
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c5095 h t _x5 h2 h0 h7 _x31 _x30 _x21 _x7 _x12 _x23 _x38)
  have h9 : ¬ p false 2 4 := fun t => c5096 h t h8 _x5 h5 h0 _x42 _x40 _x31 _x30 _x21 h3 _x12 _x29 _x38
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p true 0 5 := fun t => c91 h t _x23 h10 _x30 _x29 _x38
  have h12 : ¬ p true 0 3 := fun t => c93 h t _x23 h10 _x30 _x31 _x38
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c1693 h h12 h6 h4 t h11 h1 _x40 _x42)
  have h14 : ¬ p true 4 6 := fun t => c763 h _x31 h3 h10 t h13 _x38
  have h15 : ¬ p true 0 6 := fun t => c255 h t h0 h10 h3 _x29 h13
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h15)
  exact c674 h h17 h8 _x12 h2 h7 h16
theorem c5098 (_x8 : p false 1 3) (_x11 : ¬ p false 1 6) (_x2 : ¬ p false 0 2) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c796 h t _x8 _x12 _x14 _x21 _x20
  have h1 : ¬ p false 1 5 := fun t => c798 h t _x8 _x12 _x15 _x20 _x19
  exact c868 h _x2 _x4 _x5 _x6 _x7 h0 h1 _x11
theorem c5099 (_x11 : ¬ p false 1 6) (_x2 : ¬ p false 0 2) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x18 : p false 3 6) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 1 3 := fun t => c5098 h t _x11 _x2 _x15 _x20 _x6 _x4 _x5 _x14 _x19 _x21 _x7 _x12
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c870 h _x2 _x4 _x5 _x6 _x7 h0 t _x11)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c869 h _x2 _x4 _x5 _x6 _x7 h0 t _x11)
  exact c848 h h2 h1 _x20 _x18 _x12 _x14
theorem c5100 (_x3 : p false 0 3) (_x5 : ¬ p false 0 5) (_x25 : p true 0 4) (_x19 : p false 4 5) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p true 2 4 := fun t => c135 h h1 _x25 t h0 _x29 _x38
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p true 2 5 := fun t => c103 h _x25 _x23 t _x38 _x29 _x30
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : ¬ p true 3 4 := fun t => c79 h _x25 _x23 h0 _x31 _x38 t
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : ¬ p false 0 4 := fun t => c5082 h _x3 h3 t _x19 _x31 _x21 h0 _x12 _x29 _x23 _x38
  have h9 : ¬ p false 0 6 := fun t => c670 h t _x3 _x12 h3 _x19 _x21
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h11 : ¬ p true 3 6 := fun t => c591 h h10 _x25 _x30 _x31 _x38 t
  have h12 : ¬ p true 4 6 := fun t => c615 h h10 h1 _x38 _x29 _x30 t
  have h13 : ¬ p true 2 6 := fun t => c379 h h10 h1 _x38 _x29 h0 t
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h17 : ¬ p false 0 2 := fun t => c640 h _x3 t h3 _x19 _x21 h14
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c5099 h t h17 h16 h15 h14 h9 h8 _x5 h5 _x19 _x21 _x7 _x12)
  have h19 : ¬ p false 1 5 := fun t => c858 h h18 t _x19 h3 _x12 h14
  have h20 : ¬ p false 1 4 := fun t => c842 h h18 t _x19 h5 _x12 h14
  have h21 : ¬ p false 1 3 := fun t => c806 h h18 t h7 _x19 h5 h16
  exact c871 h h17 h8 _x5 h9 _x7 h21 h20 h19
theorem c5101 (_x11 : p false 1 6) (_x4 : ¬ p false 0 4) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x14 : p false 2 5) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 1 5 := fun t => c858 h _x11 t _x19 _x13 _x12 _x18
  have h1 : ¬ p false 1 4 := fun t => c842 h _x11 t _x19 _x14 _x12 _x18
  have h2 : ¬ p false 1 3 := fun t => c806 h _x11 t _x16 _x19 _x14 _x15
  exact c866 h _x3 _x4 _x5 _x6 _x7 h2 h1 h0
theorem c5102 (_x8 : ¬ p false 1 3) (_x11 : ¬ p false 1 6) (_x4 : ¬ p false 0 4) (_x20 : p false 4 6) (_x18 : p false 3 6) (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x14 : p false 2 5) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c865 h _x3 _x4 _x5 _x6 _x7 _x8 t _x11)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c864 h _x3 _x4 _x5 _x6 _x7 _x8 t _x11)
  exact c848 h h1 h0 _x20 _x18 _x12 _x14
theorem c5103 (_x4 : ¬ p false 0 4) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x18 : p false 3 6) (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x14 : p false 2 5) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 1 6 := fun t => c5101 h t _x4 _x15 _x18 _x6 _x3 _x13 _x5 _x14 _x16 _x19 _x7 _x12
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c5102 h t h0 _x4 _x20 _x18 _x6 _x3 _x5 _x14 _x7 _x12)
  have h2 : ¬ p false 1 4 := fun t => c796 h t h1 _x12 _x14 _x21 _x20
  have h3 : ¬ p false 1 5 := fun t => c798 h t h1 _x12 _x15 _x20 _x19
  exact c863 h _x3 _x4 _x5 _x6 _x7 h2 h3 h0
theorem c5104 (_x15 : p false 2 6) (_x20 : p false 4 6) (_x12 : p false 2 3) (_x18 : p false 3 6) (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x14 : p false 2 5) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c5103 h t _x15 _x20 _x18 _x6 _x3 _x13 _x5 _x14 _x16 _x19 _x21 _x7 _x12)
  have h1 : ¬ p false 0 2 := fun t => c632 h h0 t _x12 _x18 _x21 _x19
  have h2 : ¬ p false 1 4 := fun t => c5084 h t _x6 _x20 _x14 _x15 h1 _x5 _x18 _x3 _x19 _x21 _x7 _x12
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c5085 h t h2 _x6 h1 _x5 _x18 _x3 _x13 _x19 _x7 _x12)
  have h4 : ¬ p false 1 6 := fun t => c794 h t h3 _x12 _x14 _x19 _x20
  have h5 : ¬ p false 1 5 := fun t => c798 h t h3 _x12 _x15 _x20 _x19
  exact c873 h h1 _x3 _x5 _x6 _x7 h2 h5 h4
theorem c5105 (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x14 : p false 2 5) (_x16 : p false 3 4) (_x25 : p true 0 4) (_x19 : p false 4 5) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p true 2 4 := fun t => c135 h h1 _x25 t h0 _x29 _x38
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p true 3 6 := fun t => c591 h h4 _x25 _x30 _x31 _x38 t
  have h6 : ¬ p true 4 6 := fun t => c615 h h4 h1 _x38 _x29 _x30 t
  have h7 : ¬ p true 2 6 := fun t => c379 h h4 h1 _x38 _x29 h0 t
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  exact c5104 h h10 h9 _x12 h8 _x6 _x3 h3 _x5 _x14 _x16 _x19 _x21 _x7
theorem c5106 (_x8 : p false 1 3) (_x11 : ¬ p false 1 6) (_x20 : p false 4 6) (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c796 h t _x8 _x12 _x14 _x21 _x20
  have h1 : ¬ p false 1 5 := fun t => c798 h t _x8 _x12 _x15 _x20 _x19
  exact c883 h _x2 _x3 _x4 _x5 _x7 h0 h1 _x11
theorem c5107 (_x11 : ¬ p false 1 6) (_x20 : p false 4 6) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 1 3 := fun t => c5106 h t _x11 _x20 _x15 _x4 _x2 _x3 _x5 _x14 _x19 _x21 _x7 _x12
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c885 h _x2 _x3 _x4 _x5 _x7 h0 t _x11)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c884 h _x2 _x3 _x4 _x5 _x7 h0 t _x11)
  exact c848 h h2 h1 _x20 _x18 _x12 _x14
theorem c5108 (_x11 : p false 1 6) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x14 : p false 2 5) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 1 5 := fun t => c858 h _x11 t _x19 _x13 _x12 _x18
  have h1 : ¬ p false 1 4 := fun t => c842 h _x11 t _x19 _x14 _x12 _x18
  have h2 : ¬ p false 1 3 := fun t => c806 h _x11 t _x16 _x19 _x14 _x15
  exact c886 h _x2 _x3 _x4 _x5 _x7 h2 h1 h0
theorem c5109 (_x18 : p false 3 6) (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x14 : p false 2 5) (_x16 : p false 3 4) (_x25 : p true 0 4) (_x19 : p false 4 5) (_x31 : p true 1 5) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p false 1 6 := fun t => c5108 h t _x18 _x15 _x4 _x2 _x3 _x13 _x5 _x14 _x16 _x19 _x7 _x12
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h3 : ¬ p false 4 6 := fun t => c5107 h h1 t _x18 _x15 _x4 _x2 _x3 _x5 _x14 _x19 _x21 _x7 _x12
  have h4 : ¬ p true 4 6 := fun t => c573 h _x25 h0 _x38 _x31 h2 t
  exact c20 h h3 h4
theorem c5110 (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x14 : p false 2 5) (_x16 : p false 3 4) (_x25 : p true 0 4) (_x19 : p false 4 5) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p false 3 6 := fun t => c5109 h t _x15 _x4 _x2 _x3 _x13 _x5 _x14 _x16 _x25 _x19 _x31 _x21 _x7 _x12 _x38
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : ¬ p true 1 6 := fun t => c593 h h0 _x25 _x30 t h2 _x38
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : ¬ p false 1 3 := fun t => c806 h h4 t _x16 _x19 _x14 _x15
  have h6 : ¬ p false 1 5 := fun t => c860 h h4 t _x19 _x16 _x12 _x15
  have h7 : ¬ p false 1 4 := fun t => c834 h h4 t _x16 _x12 _x14 _x21
  exact c886 h _x2 _x3 _x4 _x5 _x7 h5 h7 h6
theorem c5111 (_x42 : ¬ p true 5 6) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c5091 h t _x42 _x40 _x31 _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h3 : ¬ p true 3 4 := fun t => c79 h h2 _x23 h1 _x31 _x38 t
  have h4 : ¬ p true 2 5 := fun t => c103 h h2 _x23 t _x38 _x29 _x30
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h7 : ¬ p false 0 5 := fun t => c5097 h t _x42 _x40 _x31 _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c135 h h8 h2 t h1 _x29 _x38
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p false 0 3 := fun t => c5100 h t h7 h2 h0 _x31 _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c5105 h t h11 h7 h6 h5 h2 h0 _x31 _x30 _x21 _x7 _x12 _x29 _x38)
  have h14 : ¬ p false 0 2 := fun t => c622 h h13 t _x12 h5 h0 _x21
  have h15 : ¬ p false 0 4 := fun t => c714 h h13 t h5 _x12 h6 _x21
  have h16 : ¬ p false 2 6 := fun t => c5110 h t h15 h14 h11 h10 h7 h6 h5 h2 h0 _x31 _x30 _x21 _x7 _x12 _x38
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : ¬ p true 3 6 := fun t => c249 h h2 h12 t h17 h1 _x30
  have h19 : ¬ p true 4 6 := fun t => c463 h h8 _x23 h17 t _x30 _x31
  have h20 : ¬ p true 1 6 := fun t => c339 h h8 _x23 h17 t _x29 _x38
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h19)
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h24 : ¬ p false 1 5 := fun t => c858 h h23 t h0 h10 _x12 h21
  have h25 : ¬ p false 1 4 := fun t => c842 h h23 t h0 h6 _x12 h21
  have h26 : ¬ p false 1 3 := fun t => c794 h h23 t _x12 h6 h0 h22
  exact c886 h h14 h11 h15 h7 _x7 h26 h25 h24
theorem c5112 (_x5 : ¬ p false 0 5) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c5111 h t _x40 _x31 _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 0 6 := fun t => c311 h t _x23 h0 _x29 _x38 h1
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : ¬ p true 3 6 := fun t => c313 h h5 _x23 h0 _x29 t h1
  have h7 : ¬ p true 2 4 := fun t => c91 h h5 _x23 t _x30 _x29 _x38
  have h8 : ¬ p true 3 4 := fun t => c75 h h5 _x23 h0 _x30 t _x38
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h12 : ¬ p false 0 3 := fun t => c670 h h3 t _x12 h10 h4 _x21
  have h13 : ¬ p false 0 2 := fun t => c622 h h3 t _x12 h11 h4 _x21
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h15 : ¬ p true 1 6 := fun t => c321 h h14 _x23 h0 t h1 _x38
  have h16 : ¬ p true 2 6 := fun t => c345 h h14 _x23 t h1 _x31 _x29
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c1846 h t h7 h8 _x40 h2 h15 h16 h6)
  have h19 : ¬ p true 2 5 := fun t => c103 h h18 _x23 t _x38 _x29 _x30
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h21 : ¬ p false 0 4 := fun t => c714 h h3 t h11 _x12 h20 _x21
  exact c5109 h h9 h17 h21 h13 h12 h10 _x5 h20 h11 h18 h4 _x31 _x21 _x7 _x12 _x38
theorem c5113 (_x24 : p true 0 3) (_x5 : p false 0 5) (_x6 : p false 0 6) (_x42 : p true 5 6) (_x19 : p false 4 5) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 4 := fun t => c93 h _x24 _x23 t _x30 _x31 _x38
  have h1 : ¬ p true 3 6 := fun t => c317 h _x24 _x23 _x28 _x31 _x42 t
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  exact c738 h _x6 _x5 _x19 h2 _x12 h3
theorem c5114 (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c5111 h t _x40 _x31 _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h3 : ¬ p true 0 6 := fun t => c311 h t _x23 h0 _x29 _x38 h2
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5112 h t _x40 _x31 _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h6 : ¬ p true 0 3 := fun t => c5113 h t h5 h4 h2 h1 _x31 _x30 h0 _x12 _x23 _x38
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : ¬ p false 2 4 := fun t => c670 h h4 h7 _x12 t h1 _x21
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h10 : ¬ p true 4 6 := fun t => c765 h _x29 h0 h9 t h2 _x38
  have h11 : ¬ p true 2 6 := fun t => c817 h _x30 _x29 _x38 h2 t h9
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  exact c678 h h5 h7 _x12 h13 h12 h1
theorem c5115 (_x19 : p false 4 5) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c77 h t _x23 _x28 _x30 _x40 _x38
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : ¬ p true 0 4 := fun t => c73 h t _x23 _x28 _x29 _x38 _x40
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : ¬ p false 2 6 := fun t => c680 h h3 h1 _x12 t _x21 _x19
  have h5 : ¬ p false 2 4 := fun t => c5082 h h1 t h3 _x19 _x31 _x21 _x28 _x12 _x29 _x23 _x38
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h8 : ¬ p true 3 6 := fun t => c819 h _x31 _x29 t h6 h7 _x40
  have h9 : ¬ p true 1 6 := fun t => c815 h t _x29 _x38 _x40 h7 h6
  have h10 : ¬ p true 4 6 := fun t => c785 h _x29 _x28 h6 t _x40 _x38
  have h11 : ¬ p true 0 5 := fun t => c91 h t _x23 h7 _x30 _x29 _x38
  have h12 : ¬ p true 5 6 := fun t => c817 h _x30 _x29 _x38 t h6 h7
  have h13 : ¬ p true 0 1 := fun t => c45 h _x23 t _x29 _x38 _x40 h7
  exact c3325 h h11 h2 h13 h8 _x40 h10 _x30 h12 _x38 h9 _x28
theorem c5116 (_x34 : p true 2 4) (_x42 : ¬ p true 5 6) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c5114 h t _x31 _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 0 3 := fun t => c77 h t _x23 h0 _x30 h1 _x38
  have h3 : ¬ p true 0 4 := fun t => c73 h t _x23 h0 _x29 _x38 h1
  have h4 : ¬ p true 0 5 := fun t => c91 h t _x23 _x34 _x30 _x29 _x38
  have h5 : ¬ p true 0 1 := fun t => c45 h _x23 t _x29 _x38 h1 _x34
  have h6 : ¬ p false 0 6 := fun t => c5075 h h1 t _x31 _x21 _x7 _x30 _x29 _x23 _x12 _x38 _x34
  have h7 : ¬ p true 3 6 := fun t => c5074 h t _x42 h5 h3 h1 h2 _x31 h0 h4 _x30 _x38 _x34
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h9 : ¬ p true 4 6 := fun t => c435 h h8 _x23 h0 _x31 h1 t
  have h10 : ¬ p true 1 6 := fun t => c447 h h8 _x23 _x34 h1 _x31 t
  exact c1143 h h5 h2 h3 h4 h10 h7 h9 _x42
theorem c5117 (_x34 : ¬ p true 2 4) (_x5 : p false 0 5) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c77 h t _x23 _x28 _x30 _x40 _x38
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : ¬ p true 0 4 := fun t => c73 h t _x23 _x28 _x29 _x38 _x40
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p false 4 6 := fun t => c672 h _x5 h1 _x12 h4 t _x21
  have h6 : ¬ p false 3 6 := fun t => c708 h _x5 h3 h4 _x12 t _x21
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h9 : ¬ p true 2 6 := fun t => c785 h _x29 _x28 t h7 _x40 _x38
  have h10 : ¬ p true 0 6 := fun t => c435 h t _x23 _x28 _x31 _x40 h7
  have h11 : ¬ p true 2 5 := fun t => c769 h _x30 _x28 t _x38 h8 h7
  have h12 : ¬ p true 2 3 := fun t => c751 h _x31 _x28 t h8 h7 _x40
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c952 h t h0 h2 h10 h12 _x34 h11 h9)
  exact c2205 h h13 h12 h11 _x31 _x34 h2 h10 _x29 h9 h8 _x40 h7
theorem c5118 (_x34 : p true 2 4) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c5114 h t _x31 _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 0 3 := fun t => c77 h t _x23 h0 _x30 h1 _x38
  have h3 : ¬ p true 0 4 := fun t => c73 h t _x23 h0 _x29 _x38 h1
  have h4 : ¬ p true 0 5 := fun t => c91 h t _x23 _x34 _x30 _x29 _x38
  have h5 : ¬ p true 0 1 := fun t => c45 h _x23 t _x29 _x38 h1 _x34
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c5116 h _x34 t _x31 _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  exact c5071 h h6 h5 h3 h1 h2 _x21 h0 h4 _x30 _x29 _x12 _x38 _x34
theorem c5119 (_x1 : p false 0 1) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x18 : p false 3 6) (_x6 : p false 0 6) (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 1 3 := fun t => c154 h _x6 _x1 t _x12 _x13 _x20
  have h1 : ¬ p false 1 6 := fun t => c182 h _x4 _x1 t _x18 _x12 _x13
  have h2 : ¬ p false 1 4 := fun t => c166 h _x6 _x1 t _x13 _x12 _x18
  exact c1316 h _x7 h0 h2 h1 _x5 _x14 _x17 _x19
theorem c5120 (_x11 : ¬ p false 1 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x5 : ¬ p false 0 5) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c1331 h _x1 _x7 t _x11 _x5 _x14 _x17 _x19)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c1326 h _x1 _x7 t _x11 _x5 _x14 _x17 _x19)
  exact c252 h _x6 _x4 h1 h0 _x12 _x15
theorem c5122 (_x11 : p false 1 6) (_x1 : ¬ p false 0 1) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x4 : p false 0 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c238 h _x6 _x3 _x12 _x13 t _x11
  have h1 : ¬ p false 1 3 := fun t => c256 h _x6 _x4 _x13 _x12 t _x11
  exact c1336 h _x1 _x7 h1 h0 _x5 _x14 _x17 _x19
theorem c5123 (_x1 : ¬ p false 0 1) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x4 : p false 0 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p false 1 6 := fun t => c5122 h t _x1 _x17 _x14 _x6 _x5 _x13 _x19 _x3 _x4 _x7 _x12
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h3 : ¬ p false 2 6 := fun t => c5120 h h1 t _x1 _x17 _x14 _x6 _x5 _x19 _x4 _x7 _x12
  have h4 : ¬ p true 2 6 := fun t => c339 h h0 _x23 t h2 _x29 _x38
  exact c15 h h3 h4
theorem c5124 (_x20 : p false 4 6) (_x1 : p false 0 1) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x4 : p false 0 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 1 6 := fun t => c186 h _x3 _x1 t _x20 _x13 _x12
  have h3 : ¬ p false 3 6 := fun t => c5119 h _x1 _x17 _x14 _x20 t _x6 _x5 _x13 _x19 _x4 _x7 _x12
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  exact c319 h h0 _x23 h1 h4 h5 _x38
theorem c5125 (_x6 : p false 0 6) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x40 : p true 4 5) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 0 4 := fun t => c73 h t _x23 h1 _x29 _x38 _x40
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : ¬ p false 2 5 := fun t => c714 h _x6 h3 _x16 _x12 t _x21
  have h5 : ¬ p false 3 5 := fun t => c706 h _x6 h3 _x13 _x12 t _x21
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c5123 h t h5 h4 _x6 _x5 _x13 _x19 _x3 h3 _x7 _x12 _x29 _x23 _x38)
  have h7 : ¬ p false 4 6 := fun t => c5124 h t h6 h5 h4 _x6 _x5 _x13 _x19 _x3 h3 _x7 _x12 _x23 _x38
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p true 2 6 := fun t => c785 h _x29 h1 t h8 _x40 _x38
  have h10 : ¬ p true 1 6 := fun t => c439 h h0 _x23 h1 t h8 _x40
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  exact c178 h h3 h6 h12 h11 _x12 _x16
theorem c5126 (_x31 : p true 1 5) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c5114 h t _x31 _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 0 4 := fun t => c73 h t _x23 h0 _x29 _x38 h1
  have h3 : ¬ p true 0 3 := fun t => c77 h t _x23 h0 _x30 h1 _x38
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h6 : ¬ p false 4 5 := fun t => c5115 h t h1 _x31 _x30 _x21 h0 _x12 _x29 _x23 _x38
  have h7 : ¬ p true 2 4 := fun t => c5118 h t _x31 _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c5117 h h7 t h1 _x31 _x30 _x21 h0 _x12 _x29 _x23 _x38
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p true 3 4 := fun t => c75 h h10 _x23 h0 _x30 t _x38
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h13 : ¬ p false 0 6 := fun t => c5125 h t h12 h9 h8 h6 h5 h1 _x21 _x7 _x12 _x29 _x23 _x38
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h15 : ¬ p true 4 6 := fun t => c435 h h14 _x23 h0 _x31 h1 t
  have h16 : ¬ p true 2 6 := fun t => c499 h h14 h10 h1 _x30 h0 t
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h19 : ¬ p false 2 5 := fun t => c676 h h4 h5 _x12 t _x21 h17
  have h20 : ¬ p false 3 5 := fun t => c696 h h4 h5 t _x21 h18 h8
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h22 : ¬ p true 1 6 := fun t => c335 h h14 _x23 h21 _x38 _x29 t
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h22)
  have h24 : ¬ p false 0 1 := fun t => c180 h h5 t h23 h18 h8 h12
  have h25 : ¬ p false 1 4 := fun t => c240 h h4 h5 _x12 h18 h23 t
  have h26 : ¬ p false 1 3 := fun t => c232 h h4 h5 t h23 h18 h8
  exact c1336 h h24 _x7 h26 h25 h9 h19 h20 h6
theorem c5127 (_x19 : ¬ p false 4 5) (_x1 : ¬ p false 0 1) (_x4 : p false 0 4) (_x9 : ¬ p false 1 4) (_x8 : ¬ p false 1 3) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 0 3 := fun t => c77 h t _x23 h0 _x30 h1 _x38
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : ¬ p false 2 5 := fun t => c676 h _x4 h3 _x12 t _x21 _x20
  have h5 : ¬ p false 3 5 := fun t => c696 h _x4 h3 t _x21 _x15 _x13
  exact c1336 h _x1 _x7 _x8 _x9 _x5 h4 h5 _x19
theorem c5128 (_x4 : p false 0 4) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x10 : p false 1 5) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p true 3 4 := fun t => c75 h h1 _x23 h0 _x30 t _x38
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : ¬ p false 1 4 := fun t => c836 h _x10 t h3 _x12 _x15 _x21
  have h5 : ¬ p false 1 3 := fun t => c792 h _x10 t _x12 _x13 _x20 _x21
  have h6 : ¬ p false 0 1 := fun t => c414 h _x4 t _x10 _x21 _x15 _x13
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c5127 h t h6 _x4 h4 h5 _x15 _x20 _x13 _x5 _x30 _x21 _x7 _x12 _x23 _x38)
  have h8 : ¬ p false 0 3 := fun t => c680 h _x4 t _x12 _x15 _x21 h7
  have h9 : ¬ p false 1 6 := fun t => c860 h t _x10 h7 h3 _x12 _x15
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h12 : ¬ p true 2 5 := fun t => c365 h _x27 h10 _x38 t h0 h11
  have h13 : ¬ p true 3 6 := fun t => c319 h h1 _x23 h0 h11 t _x38
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h16 : ¬ p false 0 6 := fun t => c714 h t _x4 h3 _x12 h14 _x21
  exact c5104 h _x15 _x20 _x12 h15 h16 h8 _x13 _x5 h14 h3 h7 _x21 _x7
theorem c5129 (_x3 : ¬ p false 0 3) (_x11 : ¬ p false 1 6) (_x19 : p false 4 5) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x8 : ¬ p false 1 3) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c885 h t _x3 _x4 _x5 _x7 _x8 _x9 _x11)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c865 h _x3 _x4 _x5 t _x7 _x8 _x9 _x11)
  exact c622 h h1 h0 _x12 _x16 _x19 _x21
theorem c5130 (_x27 : p true 0 6) (_x5 : ¬ p false 0 5) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p true 3 4 := fun t => c75 h h1 _x23 h0 _x30 t _x38
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : ¬ p true 2 4 := fun t => c91 h h1 _x23 t _x30 _x29 _x38
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p true 1 5 := fun t => c5126 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : ¬ p true 4 6 := fun t => c615 h _x27 h1 _x38 _x29 _x30 t
  have h9 : ¬ p true 2 6 := fun t => c379 h _x27 h1 _x38 _x29 h0 t
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h12 : ¬ p false 1 3 := fun t => c792 h h7 t _x12 h5 h10 _x21
  have h13 : ¬ p false 1 4 := fun t => c836 h h7 t h3 _x12 h11 _x21
  have h14 : ¬ p false 0 4 := fun t => c5128 h t h11 h10 _x27 h5 _x5 h7 _x30 _x21 _x7 _x12 _x23 _x38
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h16 : ¬ p true 4 5 := fun t => c73 h h15 _x23 h0 _x29 _x38 t
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h18 : ¬ p false 1 6 := fun t => c860 h t h7 h17 h3 _x12 h11
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c5129 h t h18 h17 h14 h13 h12 h3 _x5 _x21 _x7 _x12)
  have h20 : ¬ p false 0 6 := fun t => c670 h t h19 _x12 h5 h17 _x21
  have h21 : ¬ p false 0 2 := fun t => c668 h h19 t h11 _x21 h17 h3
  exact c870 h h21 h14 _x5 h20 _x7 h12 h13 h18
theorem c5131 (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x4 : ¬ p false 0 4) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x10 : p false 1 5) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 1 3 := fun t => c792 h _x10 t _x12 _x13 _x20 _x21
  have h3 : ¬ p false 1 6 := fun t => c850 h t _x10 _x14 _x12 _x16 _x20
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c5129 h _x3 h3 _x19 _x4 t h2 _x16 _x5 _x21 _x7 _x12)
  have h6 : ¬ p true 3 6 := fun t => c319 h h0 _x23 h1 h4 t _x38
  have h7 : ¬ p false 3 6 := fun t => c848 h _x10 h5 _x20 t _x12 _x14
  exact c18 h h7 h6
theorem c5132 (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 6 := fun t => c5130 h t _x5 _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p true 3 4 := fun t => c75 h h3 _x23 h2 _x30 t _x38
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : ¬ p true 2 4 := fun t => c91 h h3 _x23 t _x30 _x29 _x38
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p true 1 5 := fun t => c5126 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h11 : ¬ p true 4 5 := fun t => c73 h h10 _x23 h2 _x29 _x38 t
  have h12 : ¬ p true 2 5 := fun t => c103 h h10 _x23 t _x38 _x29 _x30
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h15 : ¬ p false 0 3 := fun t => c670 h h1 t _x12 h7 h13 _x21
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h17 : ¬ p false 4 6 := fun t => c5131 h t h15 h14 h13 _x4 h5 h7 _x5 h9 _x21 _x7 _x12 _x23 _x38
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h19 : ¬ p true 2 6 := fun t => c225 h h16 _x23 t h18 _x30 _x29
  have h20 : ¬ p true 1 6 := fun t => c607 h h3 h10 h18 t _x29 _x38
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  exact c860 h h22 h9 h13 h5 _x12 h21
theorem c5134 (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 5 6 := fun t => c321 h _x24 _x23 _x28 _x32 t _x38
  have h1 : ¬ p true 3 6 := fun t => c319 h _x26 _x23 _x28 _x32 t _x38
  have h2 : ¬ p true 2 6 := fun t => c339 h _x26 _x23 t _x32 _x29 _x38
  exact c1843 h _x25 _x34 _x37 _x40 _x27 h2 h1 h0
theorem c5135 (_x19 : p false 4 5) (_x5 : ¬ p false 0 5) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 6 := fun t => c5130 h t _x5 _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p true 3 4 := fun t => c75 h h3 _x23 h2 _x30 t _x38
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c5132 h t _x5 _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h7 : ¬ p false 2 5 := fun t => c714 h h1 h6 h5 _x12 t _x21
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : ¬ p true 0 4 := fun t => c103 h t _x23 h8 _x38 _x29 _x30
  have h10 : ¬ p true 1 5 := fun t => c5126 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : ¬ p false 1 3 := fun t => c594 h h1 h6 h5 t h11 _x21
  have h13 : ¬ p true 2 4 := fun t => c91 h h3 _x23 t _x30 _x29 _x38
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : ¬ p false 3 5 := fun t => c706 h h1 h6 h14 _x12 t _x21
  have h16 : ¬ p false 0 3 := fun t => c670 h h1 t _x12 h14 _x19 _x21
  have h17 : ¬ p false 0 2 := fun t => c622 h h1 t _x12 h5 _x19 _x21
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h19 : ¬ p true 4 5 := fun t => c77 h h18 _x23 h2 _x30 t _x38
  have h20 : ¬ p true 1 6 := fun t => c5134 h t h19 h18 h9 h0 h4 h13 h3 h2 _x29 _x23 _x38
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h22 : ¬ p false 3 6 := fun t => c858 h h21 h11 _x19 h14 _x12 t
  have h23 : ¬ p false 2 6 := fun t => c860 h h21 h11 _x19 h5 _x12 t
  exact c1424 h h17 _x7 h7 h23 h16 h12 h15 h22
theorem c5136 (_x5 : ¬ p false 0 5) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p true 2 4 := fun t => c91 h h1 _x23 t _x30 _x29 _x38
  have h3 : ¬ p true 3 4 := fun t => c75 h h1 _x23 h0 _x30 t _x38
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h6 : ¬ p true 0 6 := fun t => c5130 h t _x5 _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h8 : ¬ p false 4 5 := fun t => c5135 h t _x5 _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : ¬ p false 0 3 := fun t => c5125 h h7 h5 _x5 h4 h8 t h9 _x21 _x7 _x12 _x29 _x23 _x38
  have h11 : ¬ p true 0 3 := fun t => c77 h t _x23 h0 _x30 h9 _x38
  exact c3 h h10 h11
theorem c5137 (_x6 : p false 0 6) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x19 : p false 4 5) (_x3 : ¬ p false 0 3) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 3 6 := fun t => c738 h _x6 _x5 _x19 _x13 _x12 t
  have h3 : ¬ p false 0 2 := fun t => c622 h _x6 t _x12 _x16 _x19 _x21
  have h4 : ¬ p false 2 6 := fun t => c740 h _x6 _x5 _x19 _x16 _x12 t
  have h5 : ¬ p false 2 5 := fun t => c5092 h _x6 _x13 h0 _x5 t _x16 _x19 _x30 h1 _x12 _x23
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h7 : ¬ p true 4 6 := fun t => c197 h h0 _x23 h1 _x30 t h6
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 3 5 := fun t => c734 h _x6 _x5 t _x12 _x13 h8
  have h10 : ¬ p false 1 3 := fun t => c792 h _x10 t _x12 _x13 h8 _x21
  exact c1424 h h3 _x7 h5 h4 _x3 h10 h9 h2
theorem c5138 (_x26 : p true 0 5) (_x3 : ¬ p false 0 3) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p true 4 5 := fun t => c77 h h1 _x23 h0 _x30 t _x38
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5136 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h5 : ¬ p true 1 5 := fun t => c5126 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : ¬ p true 2 4 := fun t => c91 h _x26 _x23 t _x30 _x29 _x38
  have h8 : ¬ p true 3 4 := fun t => c75 h _x26 _x23 h0 _x30 t _x38
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h11 : ¬ p false 0 6 := fun t => c5137 h t h10 h9 h3 _x3 h4 h6 _x30 _x21 _x7 _x12 _x23
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h13 : ¬ p true 4 6 := fun t => c615 h h12 _x26 _x38 _x29 _x30 t
  have h14 : ¬ p true 2 6 := fun t => c379 h h12 _x26 _x38 _x29 h0 t
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h17 : ¬ p false 0 2 := fun t => c624 h h4 t _x12 h10 h15 _x21
  have h18 : ¬ p false 1 3 := fun t => c792 h h6 t _x12 h9 h15 _x21
  have h19 : ¬ p false 0 4 := fun t => c716 h h4 t h10 _x12 h16 _x21
  have h20 : ¬ p false 1 4 := fun t => c836 h h6 t h10 _x12 h16 _x21
  have h21 : ¬ p false 1 6 := fun t => c860 h t h6 h3 h10 _x12 h16
  exact c880 h h17 _x3 h19 h11 _x7 h18 h20 h21
theorem c5139 (_x15 : p false 2 6) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x3 : ¬ p false 0 3) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) : False := by
  have h0 : ¬ p false 0 6 := fun t => c5137 h t _x16 _x13 _x19 _x3 _x5 _x10 _x30 _x21 _x7 _x12 _x23
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 0 4 := fun t => c716 h _x5 t _x16 _x12 _x15 _x21
  have h4 : ¬ p false 1 4 := fun t => c836 h _x10 t _x16 _x12 _x15 _x21
  have h5 : ¬ p false 1 3 := fun t => c804 h _x10 t _x16 _x13 _x15 _x21
  have h6 : ¬ p false 1 6 := fun t => c860 h t _x10 _x19 _x16 _x12 _x15
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c880 h t _x3 h3 h0 _x7 h5 h4 h6)
  have h8 : ¬ p false 4 6 := fun t => c624 h _x5 h7 _x12 _x16 t _x21
  have h9 : ¬ p false 3 6 := fun t => c658 h _x5 h7 _x15 t _x16 _x19
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  exact c197 h h1 _x23 h2 _x30 h10 h11
theorem c5140 (_x11 : ¬ p false 1 6) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x3 : ¬ p false 0 3) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 1 5 := fun t => c5126 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5136 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 4 5 := fun t => c77 h h3 _x23 h5 _x30 t _x38
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : ¬ p false 2 6 := fun t => c5139 h t h0 h8 h7 _x3 h4 h2 _x30 _x21 _x7 _x12 _x23
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : ¬ p true 4 6 := fun t => c225 h h3 _x23 h10 t _x30 _x29
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p false 1 3 := fun t => c792 h h2 t _x12 h0 h12 _x21
  have h14 : ¬ p false 0 2 := fun t => c624 h h4 t _x12 h8 h12 _x21
  have h15 : ¬ p false 0 6 := fun t => c5137 h t h8 h0 h7 _x3 h4 h2 _x30 _x21 _x7 _x12 _x23
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h17 : ¬ p true 5 6 := fun t => c311 h h16 _x23 h5 _x29 _x38 t
  have h18 : ¬ p true 0 5 := fun t => c5138 h t _x3 _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h20 : ¬ p true 2 5 := fun t => c335 h h16 _x23 t _x38 _x29 h19
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c1795 h t _x34 _x37 h11 h18 h1 h20 h17)
  have h23 : ¬ p true 3 6 := fun t => c249 h h22 h3 t h10 h5 _x30
  have h24 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h23)
  have h25 : ¬ p false 0 4 := fun t => c708 h h4 t h0 _x12 h24 _x21
  exact c5094 h h13 _x11 h25 h14 h24 h12 h15 _x3 h21 _x7 _x12
theorem c5141 (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x3 : ¬ p false 0 3) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : ¬ p true 4 5 := fun t => c77 h h2 _x23 h1 _x30 t _x38
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5136 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h6 : ¬ p true 1 5 := fun t => c5126 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h9 : ¬ p false 2 6 := fun t => c5139 h t h8 h0 h4 _x3 h5 h7 _x30 _x21 _x7 _x12 _x23
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : ¬ p true 4 6 := fun t => c225 h h2 _x23 h10 t _x30 _x29
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p false 0 2 := fun t => c624 h h5 t _x12 h0 h12 _x21
  have h14 : ¬ p false 1 3 := fun t => c792 h h7 t _x12 h8 h12 _x21
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c5140 h t _x34 _x37 _x3 _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h16 : ¬ p false 3 6 := fun t => c858 h h15 h7 h4 h8 _x12 t
  have h17 : ¬ p false 2 5 := fun t => c850 h h15 h7 t _x12 h0 h12
  have h18 : ¬ p false 3 5 := fun t => c854 h h15 h7 t _x12 h8 h12
  exact c1424 h h13 _x7 h17 h9 _x3 h14 h18 h16
theorem c5142 (_x13 : p false 2 4) (_x34 : p true 2 4) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x3 : ¬ p false 0 3) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p false 0 6 := fun t => c5137 h t _x16 _x13 _x19 _x3 _x5 _x10 _x30 _x21 _x7 _x12 _x23
  have h2 : ¬ p false 2 6 := fun t => c5139 h t _x13 _x16 _x19 _x3 _x5 _x10 _x30 _x21 _x7 _x12 _x23
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  exact c231 h h3 h0 _x29 _x30 _x34 h4
theorem c5143 (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x3 : ¬ p false 0 3) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 5 := fun t => c5126 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5136 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : ¬ p true 4 5 := fun t => c77 h h4 _x23 h3 _x30 t _x38
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c5141 h t _x37 _x3 _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h9 : ¬ p false 2 4 := fun t => c5142 h t h8 h7 h6 _x3 h2 h1 _x30 _x21 _x7 _x12 _x29 _x23
  have h10 : ¬ p true 0 6 := fun t => c231 h t h4 _x29 _x30 h8 _x36
  have h11 : ¬ p true 4 6 := fun t => c225 h h4 _x23 _x36 t _x30 _x29
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h14 : ¬ p false 2 6 := fun t => c740 h h12 h2 h6 h7 _x12 t
  have h15 : ¬ p false 2 5 := fun t => c730 h h12 h2 t _x12 h7 h13
  have h16 : ¬ p false 1 3 := fun t => c610 h h12 h2 h1 t h7 h13
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h18 : ¬ p true 0 4 := fun t => c103 h t _x23 h17 _x38 _x29 _x30
  have h19 : ¬ p true 0 1 := fun t => c49 h h4 t _x30 h8 h17 _x38
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h19)
  have h22 : ¬ p false 3 6 := fun t => c534 h h20 h21 h1 _x21 t h7
  have h23 : ¬ p false 3 5 := fun t => c526 h h12 h21 h1 t h7 h13
  exact c1414 h _x7 h9 h15 h14 _x3 h16 h23 h22
theorem c5144 (_x37 : ¬ p true 3 4) (_x3 : ¬ p false 0 3) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p true 4 5 := fun t => c77 h h1 _x23 h0 _x30 t _x38
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5136 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h5 : ¬ p true 1 5 := fun t => c5126 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c5141 h t _x37 _x3 _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h9 : ¬ p true 2 6 := fun t => c5143 h t _x37 _x3 _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c716 h h4 t h7 _x12 h10 _x21
  have h12 : ¬ p false 0 6 := fun t => c740 h t h4 h3 h7 _x12 h10
  have h13 : ¬ p false 1 6 := fun t => c860 h t h6 h3 h7 _x12 h10
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h16 : ¬ p true 2 5 := fun t => c103 h h14 _x23 t _x38 _x29 _x30
  have h17 : ¬ p true 3 6 := fun t => c211 h h15 _x23 h8 _x30 _x29 t
  have h18 : ¬ p true 4 6 := fun t => c227 h h15 h1 _x29 h0 h8 t
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h22 : ¬ p false 1 3 := fun t => c808 h h6 t h7 h21 h10 h19
  have h23 : ¬ p false 0 2 := fun t => c630 h h4 t _x12 h20 h21 h3
  exact c5094 h h22 h13 h11 h23 h20 h21 h12 _x3 h19 _x7 _x12
theorem c5145 (_x16 : p false 3 4) (_x15 : p false 2 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x19 : p false 4 5) (_x24 : p true 0 3) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x28 : p true 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c740 h t _x5 _x19 _x16 _x12 _x15
  have h1 : ¬ p false 1 6 := fun t => c860 h t _x10 _x19 _x16 _x12 _x15
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  exact c245 h h2 _x24 _x37 _x34 _x28 h3
theorem c5146 (_x27 : p true 0 6) (_x36 : ¬ p true 2 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : ¬ p true 0 5) (_x3 : ¬ p false 0 3) (_x5 : p false 0 5) (_x31 : ¬ p true 1 5) (_x30 : p true 1 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : ¬ p true 4 5 := fun t => c77 h h2 _x23 h0 _x30 t _x38
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 3 4 := fun t => c5145 h t h5 _x34 _x37 h4 h2 _x5 h1 h0 _x12
  have h7 : ¬ p true 1 6 := fun t => c245 h _x27 h2 _x37 _x34 h0 t
  have h8 : ¬ p true 3 6 := fun t => c211 h _x27 _x23 _x34 _x30 _x29 t
  have h9 : ¬ p true 4 6 := fun t => c227 h _x27 h2 _x29 h0 _x34 t
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c1902 h _x26 _x31 t h3 h7 _x36 h8 h9)
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h14 : ¬ p false 0 2 := fun t => c328 h _x5 t _x12 h11 h10 h1
  have h15 : ¬ p false 2 4 := fun t => c858 h h10 h1 h4 t _x12 h11
  have h16 : ¬ p true 0 4 := fun t => c103 h t _x23 h12 _x38 _x29 _x30
  have h17 : ¬ p false 1 3 := fun t => c798 h h1 t _x12 h5 h13 h4
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h19 : ¬ p false 2 5 := fun t => c728 h _x5 h18 h13 h11 _x12 t
  have h20 : ¬ p false 3 5 := fun t => c726 h _x5 h18 h13 h5 _x12 t
  exact c1436 h h14 _x7 h15 h19 _x3 h17 h6 h20
theorem c5147 (_x35 : p true 2 5) (_x11 : p false 1 6) (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x15 : p false 2 6) (_x37 : p true 3 4) (_x3 : ¬ p false 0 3) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x30 : p true 1 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c372 h _x6 _x5 _x10 t _x12 _x15
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : ¬ p true 4 5 := fun t => c77 h h2 _x23 h1 _x30 t _x38
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : ¬ p true 0 4 := fun t => c103 h t _x23 _x35 _x38 _x29 _x30
  have h6 : ¬ p true 0 1 := fun t => c53 h _x23 t _x30 _x37 _x38 _x35
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h9 : ¬ p false 3 5 := fun t => c724 h _x6 h7 h4 t _x12 _x15
  have h10 : ¬ p false 2 4 := fun t => c480 h _x5 h7 t _x15 _x11 _x10
  have h11 : ¬ p false 2 5 := fun t => c420 h h7 h8 _x11 _x15 t h4
  have h12 : ¬ p false 0 2 := fun t => c460 h h7 t _x15 _x11 _x10 h4
  exact c1436 h h12 _x7 h10 h11 _x3 h0 _x16 h9
theorem c5148 (_x32 : ¬ p true 1 6) (_x35 : ¬ p true 2 5) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x26 : ¬ p true 0 5) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x31 : ¬ p true 1 5) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x23 : p true 0 2) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c1905 h _x26 _x31 _x35 _x40 _x27 _x32 _x36 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c1906 h _x26 _x31 _x35 _x40 _x27 _x32 _x36 t)
  exact c197 h _x24 _x23 _x28 _x30 h0 h1
theorem c5149 (_x35 : ¬ p true 2 5) (_x8 : ¬ p false 1 3) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : ¬ p true 0 5) (_x24 : p true 0 3) (_x31 : ¬ p true 1 5) (_x30 : p true 1 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 4 5 := fun t => c77 h _x24 _x23 h1 _x30 t _x38
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h4 : ¬ p false 0 4 := fun t => c5066 h h3 _x7 _x8 t _x37 h0 _x30 _x29 _x12 _x23 _x38 _x36 _x34
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c5148 h t _x35 _x27 _x36 _x26 h2 _x24 _x31 _x30 h1 _x23)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h7 : ¬ p true 4 6 := fun t => c217 h _x24 _x23 _x34 t h5 _x29
  have h8 : ¬ p true 3 6 := fun t => c247 h h6 _x24 t h5 h1 _x34
  exact c1903 h _x26 _x31 _x35 h2 _x27 _x36 h8 h7
theorem c5150 (_x36 : ¬ p true 2 6) (_x34 : p true 2 4) (_x3 : ¬ p false 0 3) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c5144 h t _x3 _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 0 5 := fun t => c5138 h t _x3 _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p true 4 5 := fun t => c77 h h3 _x23 h2 _x30 t _x38
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5136 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h7 : ¬ p true 1 5 := fun t => c5126 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : ¬ p false 3 4 := fun t => c5145 h t h9 _x34 h0 h5 h3 h6 h8 h2 _x12
  have h11 : ¬ p true 0 6 := fun t => c5146 h t _x36 _x34 h0 h1 _x3 h6 h7 _x30 _x7 _x12 _x29 _x23 _x38
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h13 : ¬ p false 1 3 := fun t => c372 h h12 h6 h8 t _x12 h9
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c5149 h t h13 h11 _x36 _x34 h0 h1 h3 h7 _x30 _x7 _x12 _x29 _x23 _x38)
  have h15 : ¬ p true 0 4 := fun t => c103 h t _x23 h14 _x38 _x29 _x30
  have h16 : ¬ p true 0 1 := fun t => c53 h _x23 t _x30 h0 _x38 h14
  have h17 : ¬ p false 1 6 := fun t => c5147 h h14 t h12 h10 h9 h0 _x3 h6 h8 _x30 _x7 _x12 _x29 _x23 _x38
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h21 : ¬ p false 3 5 := fun t => c724 h h12 h18 h5 t _x12 h9
  have h22 : ¬ p false 2 5 := fun t => c5066 h t _x7 h13 h18 h0 h12 _x30 _x29 _x12 _x23 _x38 _x36 _x34
  have h23 : ¬ p false 2 4 := fun t => c414 h h18 h19 h8 _x21 h9 t
  have h24 : ¬ p true 4 6 := fun t => c217 h h3 _x23 _x34 t h20 _x29
  have h25 : ¬ p true 3 6 := fun t => c213 h h3 _x23 _x34 _x30 h20 t
  have h26 : p false 0 2 := Classical.byContradiction (fun t => c1436 h t _x7 h23 h22 _x3 h13 h10 h21)
  have h27 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h24)
  have h28 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h25)
  exact c630 h h6 h26 _x12 h28 h27 h5
theorem c5151 (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : ¬ p true 0 5) (_x3 : ¬ p false 0 3) (_x5 : p false 0 5) (_x31 : ¬ p true 1 5) (_x30 : p true 1 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p true 4 6 := fun t => c225 h h0 _x23 _x36 t _x30 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p true 1 6 := fun t => c221 h h0 _x23 _x36 t _x30 _x37
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 0 6 := fun t => c243 h t h0 _x37 _x30 h5 _x36
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h8 : ¬ p true 4 5 := fun t => c77 h h0 _x23 h5 _x30 t _x38
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h10 : ¬ p true 2 5 := fun t => c5147 h t h4 h7 _x16 _x15 _x37 _x3 _x5 h9 _x30 _x7 _x12 _x29 _x23 _x38
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c1904 h _x26 _x31 h10 h8 h6 h3 t h1)
  have h13 : ¬ p true 0 4 := fun t => c223 h t _x23 _x36 h12 _x29 _x30
  have h14 : ¬ p true 0 1 := fun t => c169 h h0 t _x30 _x34 _x36 h12
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  exact c408 h h15 h16 h9 h11 _x15 h2
theorem c5152 (_x35 : ¬ p true 2 5) (_x15 : ¬ p false 2 6) (_x16 : ¬ p false 3 4) (_x32 : ¬ p true 1 6) (_x27 : ¬ p true 0 6) (_x36 : p true 2 6) (_x26 : ¬ p true 0 5) (_x40 : ¬ p true 4 5) (_x3 : ¬ p false 0 3) (_x5 : p false 0 5) (_x31 : ¬ p true 1 5) (_x30 : p true 1 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p true 4 6 := fun t => c225 h h0 _x23 _x36 t _x30 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c1904 h _x26 _x31 _x35 _x40 _x27 _x32 t h1)
  have h9 : ¬ p false 1 3 := fun t => c376 h h4 _x5 h7 _x12 t h3
  have h10 : ¬ p true 0 4 := fun t => c223 h t _x23 _x36 h8 _x29 _x30
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c722 h h4 h11 h5 h7 _x12 t
  have h13 : ¬ p false 2 4 := fun t => c478 h h4 h11 t h7 h6 h3
  have h14 : ¬ p false 0 2 := fun t => c452 h h11 t h7 h6 h3 h2
  exact c1430 h h14 _x7 h13 _x15 _x3 h9 _x16 h12
theorem c5153 (_x14 : p false 2 5) (_x4 : p false 0 4) (_x15 : ¬ p false 2 6) (_x16 : ¬ p false 3 4) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x6 : p false 0 6) (_x19 : p false 4 5) (_x3 : ¬ p false 0 3) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 1 3 := fun t => c376 h _x6 _x5 _x14 _x12 t _x11
  have h1 : ¬ p false 3 6 := fun t => c722 h _x6 _x4 _x19 _x14 _x12 t
  have h2 : ¬ p false 2 4 := fun t => c478 h _x6 _x4 t _x14 _x10 _x11
  have h3 : ¬ p false 0 2 := fun t => c452 h _x4 t _x14 _x10 _x11 _x20
  exact c1430 h h3 _x7 h2 _x15 _x3 h0 _x16 h1
theorem c5154 (_x2 : ¬ p false 0 2) (_x8 : ¬ p false 1 3) (_x14 : ¬ p false 2 5) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x15 : ¬ p false 2 6) (_x16 : ¬ p false 3 4) (_x11 : p false 1 6) (_x19 : p false 4 5) (_x3 : ¬ p false 0 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c1426 h _x2 _x7 _x14 _x15 _x3 _x8 _x16 t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c1425 h _x2 _x7 _x14 _x15 _x3 _x8 _x16 t)
  exact c540 h _x4 _x1 _x11 h1 h0 _x19
theorem c5155 (_x8 : ¬ p false 1 3) (_x14 : ¬ p false 2 5) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x15 : ¬ p false 2 6) (_x16 : ¬ p false 3 4) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x6 : p false 0 6) (_x19 : p false 4 5) (_x3 : ¬ p false 0 3) (_x5 : p false 0 5) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c5154 h t _x8 _x14 _x1 _x4 _x15 _x16 _x11 _x19 _x3 _x7)
  have h1 : ¬ p false 3 6 := fun t => c630 h _x5 h0 _x12 t _x20 _x19
  have h2 : ¬ p false 3 5 := fun t => c626 h _x6 h0 _x12 t _x19 _x20
  have h3 : ¬ p false 2 4 := fun t => c428 h h0 _x1 _x11 _x21 _x19 t
  exact c1414 h _x7 h3 _x14 _x15 _x3 _x8 h2 h1
theorem c5156 (_x16 : ¬ p false 3 4) (_x34 : p true 2 4) (_x3 : ¬ p false 0 3) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c5150 h t _x34 _x3 _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 4 6 := fun t => c225 h h0 _x23 h1 t _x30 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c5144 h t _x3 _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h5 : ¬ p true 1 6 := fun t => c221 h h0 _x23 h1 t _x30 h4
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 0 6 := fun t => c243 h t h0 h4 _x30 h7 h1
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : ¬ p true 0 5 := fun t => c5138 h t _x3 _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h11 : ¬ p true 4 5 := fun t => c77 h h0 _x23 h7 _x30 t _x38
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5136 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h14 : ¬ p true 1 5 := fun t => c5126 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  have h16 : ¬ p false 2 6 := fun t => c5151 h t _x16 h1 _x34 h4 h10 _x3 h13 h14 _x30 _x7 _x12 _x29 _x23 _x38
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c5152 h t h16 _x16 h5 h8 h1 h10 h11 _x3 h13 h14 _x30 _x7 _x12 _x29 _x23)
  have h18 : ¬ p true 0 4 := fun t => c103 h t _x23 h17 _x38 _x29 _x30
  have h19 : ¬ p true 0 1 := fun t => c53 h _x23 t _x30 h4 _x38 h17
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h19)
  have h22 : ¬ p false 2 5 := fun t => c5153 h t h20 h16 _x16 h3 h6 h9 h12 _x3 h13 h15 _x7 _x12
  have h23 : p false 1 3 := Classical.byContradiction (fun t => c5155 h t h22 h21 h20 h16 _x16 h3 h6 h9 h12 _x3 h13 _x21 _x7 _x12)
  have h24 : ¬ p false 0 2 := fun t => c204 h h20 t _x12 h23 h6 h3
  have h25 : ¬ p false 3 6 := fun t => c512 h h20 h21 h23 t _x21 h12
  have h26 : ¬ p false 2 4 := fun t => c136 h h13 h20 t _x12 h23 h15
  have h27 : ¬ p false 3 5 := fun t => c604 h h9 h20 h12 t h23 h6
  exact c1428 h h24 _x7 h26 h16 _x3 _x16 h27 h25
theorem c5157 (_x34 : p true 2 4) (_x3 : ¬ p false 0 3) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c5144 h t _x3 _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : ¬ p true 4 5 := fun t => c77 h h2 _x23 h1 _x30 t _x38
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5136 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h6 : ¬ p true 1 5 := fun t => c5126 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c5150 h t _x34 _x3 _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h9 : ¬ p true 0 6 := fun t => c243 h t h2 h0 _x30 h1 h8
  have h10 : ¬ p true 1 6 := fun t => c221 h h2 _x23 h8 t _x30 h0
  have h11 : ¬ p true 4 6 := fun t => c225 h h2 _x23 h8 t _x30 _x29
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c5156 h t _x34 _x3 _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h16 : ¬ p false 2 4 := fun t => c5142 h t _x34 h15 h4 _x3 h5 h7 _x30 _x21 _x7 _x12 _x29 _x23
  have h17 : ¬ p false 2 6 := fun t => c740 h h12 h5 h4 h15 _x12 t
  have h18 : ¬ p false 1 3 := fun t => c620 h h12 h5 h4 h15 t h13
  have h19 : ¬ p false 2 5 := fun t => c850 h h13 h7 t _x12 h15 h14
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h21 : ¬ p true 0 4 := fun t => c103 h t _x23 h20 _x38 _x29 _x30
  have h22 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h21)
  have h23 : ¬ p false 3 6 := fun t => c600 h h5 h22 h15 t h13 h7
  have h24 : ¬ p false 3 5 := fun t => c598 h h12 h22 h15 t h7 h13
  exact c1414 h _x7 h16 h19 h17 _x3 h18 h24 h23
theorem c5158 (_x36 : p true 2 6) (_x13 : p false 2 4) (_x37 : p true 3 4) (_x19 : p false 4 5) (_x3 : ¬ p false 0 3) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 0 6 := fun t => c243 h t h0 _x37 _x30 h1 _x36
  have h3 : ¬ p true 1 6 := fun t => c221 h h0 _x23 _x36 t _x30 _x37
  have h4 : ¬ p true 4 6 := fun t => c225 h h0 _x23 _x36 t _x30 _x29
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h8 : ¬ p false 3 4 := fun t => c5137 h h5 t _x13 _x19 _x3 _x5 _x10 _x30 _x21 _x7 _x12 _x23
  have h9 : ¬ p false 3 6 := fun t => c738 h h5 _x5 _x19 _x13 _x12 t
  have h10 : ¬ p false 1 3 := fun t => c790 h h6 t _x12 _x13 _x19 _x21
  have h11 : ¬ p false 0 2 := fun t => c446 h h5 t _x13 _x19 _x10 h6
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h13 : ¬ p true 0 4 := fun t => c223 h t _x23 _x36 h12 _x29 _x30
  have h14 : ¬ p true 0 1 := fun t => c173 h _x23 t _x30 _x37 h12 _x36
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h17 : ¬ p false 2 6 := fun t => c480 h _x5 h15 _x13 t h6 _x10
  have h18 : ¬ p false 2 5 := fun t => c5153 h t h15 h17 h8 h7 h6 h5 _x19 _x3 _x5 _x10 _x7 _x12
  exact c5154 h h11 h10 h18 h16 h15 h17 h8 h6 _x19 _x3 _x7
theorem c5159 (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x36 : ¬ p true 2 6) (_x13 : p false 2 4) (_x37 : p true 3 4) (_x26 : ¬ p true 0 5) (_x3 : ¬ p false 0 3) (_x5 : p false 0 5) (_x31 : ¬ p true 1 5) (_x30 : p true 1 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : ¬ p true 4 5 := fun t => c77 h h2 _x23 h1 _x30 t _x38
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h6 : ¬ p false 3 6 := fun t => c738 h _x6 _x5 h4 _x13 _x12 t
  have h7 : ¬ p false 0 1 := fun t => c410 h _x6 t h5 h4 _x13 h0
  have h8 : ¬ p false 1 4 := fun t => c492 h _x6 _x5 h5 t _x13 h0
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h11 : ¬ p true 4 6 := fun t => c197 h h2 _x23 h1 _x30 t h9
  have h12 : ¬ p true 0 6 := fun t => c195 h t _x23 h1 _x30 _x37 h9
  have h13 : ¬ p true 2 5 := fun t => c53 h _x23 h10 _x30 _x37 _x38 t
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c1905 h _x26 _x31 h13 h3 h12 t _x36 h11)
  have h16 : ¬ p false 3 5 := fun t => c734 h _x6 _x5 t _x12 _x13 h14
  have h17 : ¬ p true 0 4 := fun t => c199 h t _x23 h1 h15 h9 _x37
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c5089 h h8 t _x16 h0 h6 h16 _x6 _x3 _x13 h4 _x7)
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  exact c480 h _x5 h19 _x13 h0 h18 h5
theorem c5160 (_x3 : ¬ p false 0 3) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5136 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 1 5 := fun t => c5126 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : ¬ p true 4 5 := fun t => c77 h h4 _x23 h3 _x30 t _x38
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p true 0 5 := fun t => c5138 h t _x3 _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c5144 h t _x3 _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h9 : ¬ p true 2 4 := fun t => c5157 h t _x3 _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p true 2 6 := fun t => c5158 h t h10 h8 h6 _x3 h0 h2 _x30 _x21 _x7 _x12 _x29 _x23
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : ¬ p false 3 4 := fun t => c5139 h h12 h10 t h6 _x3 h0 h2 _x30 _x21 _x7 _x12 _x23
  have h14 : ¬ p false 0 6 := fun t => c5159 h t h13 h11 h10 h8 h7 _x3 h0 h1 _x30 _x7 _x12 _x23 _x38
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h16 : ¬ p true 3 6 := fun t => c195 h h15 _x23 h3 _x30 h8 t
  have h17 : ¬ p true 4 6 := fun t => c191 h h15 _x23 h3 _x29 h8 t
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h20 : ¬ p false 0 2 := fun t => c630 h h0 t _x12 h18 h19 h6
  have h21 : ¬ p false 1 6 := fun t => c858 h t h2 h6 h10 _x12 h18
  have h22 : ¬ p false 1 3 := fun t => c818 h h2 t h18 h12 h10 h6
  have h23 : ¬ p false 0 4 := fun t => c708 h h0 t h10 _x12 h18 _x21
  have h24 : ¬ p false 1 4 := fun t => c828 h h2 t h10 _x12 h18 _x21
  exact c880 h h20 _x3 h23 h14 _x7 h22 h24 h21
theorem c5161 (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 5 := fun t => c75 h t _x23 _x28 _x30 _x37 _x38
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p false 4 6 := fun t => c672 h _x5 _x3 _x12 h1 t _x21
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : ¬ p true 0 6 := fun t => c191 h t _x23 _x28 _x29 _x37 h3
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : ¬ p false 4 5 := fun t => c670 h h5 _x3 _x12 h1 t _x21
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : ¬ p true 0 4 := fun t => c73 h t _x23 _x28 _x29 _x38 h7
  have h9 : ¬ p true 0 3 := fun t => c77 h t _x23 _x28 _x30 h7 _x38
  have h10 : ¬ p true 2 6 := fun t => c785 h _x29 _x28 t h3 h7 _x38
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h13 : ¬ p false 1 6 := fun t => c480 h _x5 h11 h1 h12 t _x10
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p true 2 5 := fun t => c3663 h _x38 h3 h14 _x29 _x21 h12 t _x28 _x5 _x3
  have h16 : ¬ p true 2 3 := fun t => c747 h h14 _x28 t _x38 h7 h3
  exact c937 h h9 h8 h0 h4 h16 _x34 h15 h10
theorem c5162 (_x15 : p false 2 6) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 1 5 := fun t => c5126 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5136 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c5160 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c5161 h t _x37 h4 h3 h2 _x30 _x21 h0 _x12 _x29 _x23 _x38)
  have h6 : ¬ p false 0 1 := fun t => c294 h h4 t h2 _x21 _x15 _x12
  have h7 : ¬ p false 1 6 := fun t => c360 h h3 h4 _x12 _x15 t h2
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h10 : ¬ p true 4 5 := fun t => c45 h _x23 h8 _x29 _x38 t h5
  have h11 : ¬ p true 2 5 := fun t => c53 h _x23 h8 _x30 _x37 _x38 t
  have h12 : ¬ p true 0 6 := fun t => c215 h t _x23 h5 _x37 _x29 h9
  have h13 : ¬ p true 3 6 := fun t => c185 h _x23 h8 h9 t _x37 h5
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h12)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h18 : ¬ p false 0 4 := fun t => c680 h t h4 _x12 _x15 _x21 h14
  have h19 : ¬ p false 2 4 := fun t => c698 h h3 h4 h17 _x15 t h14
  have h20 : ¬ p false 4 6 := fun t => c678 h h3 h4 _x12 _x15 t h14
  have h21 : ¬ p false 1 3 := fun t => c350 h h16 h4 t h2 h15 _x15
  have h22 : ¬ p false 3 4 := fun t => c686 h h16 h4 t h14 h15 _x15
  exact c1280 h h6 _x7 h21 h7 h18 h19 h22 h20
theorem c5163 (_x32 : p true 1 6) (_x6 : p false 0 6) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x3 : p false 0 3) (_x31 : ¬ p true 1 5) (_x30 : p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 5 6 := fun t => c817 h _x30 _x29 _x38 t _x36 _x34
  have h1 : ¬ p true 0 3 := fun t => c221 h t _x23 _x36 _x32 _x30 _x37
  have h2 : ¬ p true 4 5 := fun t => c815 h _x32 _x29 _x38 t _x34 _x36
  have h3 : ¬ p true 2 5 := fun t => c839 h _x32 _x30 _x37 _x38 t _x36
  have h4 : ¬ p true 0 6 := fun t => c215 h t _x23 _x34 _x37 _x29 _x32
  have h5 : ¬ p true 0 4 := fun t => c219 h t _x23 _x36 _x32 _x29 _x37
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1094 h t h1 h5 h4 _x31 h3 h2 h0)
  have h9 : ¬ p false 4 6 := fun t => c674 h _x6 _x3 _x12 h7 h6 t
  have h10 : ¬ p true 4 6 := fun t => c161 h _x23 h8 _x29 _x37 t _x36
  exact c20 h h9 h10
theorem c5164 (_x6 : p false 0 6) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 1 5 := fun t => c5126 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5136 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c5160 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c5161 h t _x37 h4 h3 h2 _x30 _x21 h0 _x12 _x29 _x23 _x38)
  have h6 : ¬ p false 2 6 := fun t => c5162 h t _x37 _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : ¬ p true 5 6 := fun t => c817 h _x30 _x29 _x38 t h7 h5
  have h9 : ¬ p true 0 5 := fun t => c75 h t _x23 h0 _x30 _x37 _x38
  have h10 : ¬ p true 1 6 := fun t => c5163 h t _x6 h7 h5 _x37 h4 h1 _x30 _x12 _x29 _x23 _x38
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : ¬ p false 2 5 := fun t => c358 h _x6 h4 _x12 t h2 h11
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h14 : ¬ p true 0 4 := fun t => c103 h t _x23 h13 _x38 _x29 _x30
  have h15 : ¬ p true 0 1 := fun t => c53 h _x23 t _x30 _x37 _x38 h13
  have h16 : ¬ p true 4 6 := fun t => c813 h _x30 _x29 _x38 h13 h7 t
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h20 : ¬ p false 1 3 := fun t => c556 h h17 h4 t h2 _x21 h19
  have h21 : ¬ p false 3 5 := fun t => c572 h h17 h4 t h2 h11 h19
  have h22 : ¬ p false 0 2 := fun t => c4176 h h12 _x38 h3 h17 h4 t h18
  have h23 : ¬ p false 2 4 := fun t => c672 h h3 h4 _x12 t h19 _x21
  have h24 : ¬ p false 3 4 := fun t => c536 h h4 h18 h2 _x21 h19 t
  have h25 : p false 3 6 := Classical.byContradiction (fun t => c1427 h h22 _x7 h23 h6 h20 h24 h21 t)
  have h26 : ¬ p false 4 5 := fun t => c580 h h17 h4 h25 h11 h2 t
  have h27 : p true 4 5 := Classical.byContradiction (fun t => c19 h h26 t)
  have h28 : ¬ p true 3 6 := fun t => c781 h _x30 h0 h7 t _x38 h27
  exact c3325 h h9 h14 h15 h28 h27 h16 _x30 h8 _x38 h10 h0
theorem c5165 (_x37 : p true 3 4) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c5160 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5136 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 1 5 := fun t => c5126 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 0 5 := fun t => c75 h t _x23 h4 _x30 _x37 _x38
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c5161 h t _x37 h0 h1 h3 _x30 _x21 h4 _x12 _x29 _x23 _x38)
  have h7 : ¬ p false 2 6 := fun t => c5162 h t _x37 _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p true 5 6 := fun t => c817 h _x30 _x29 _x38 t h8 h6
  have h10 : ¬ p false 0 6 := fun t => c5164 h t _x37 _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h12 : ¬ p true 3 6 := fun t => c211 h h11 _x23 h6 _x30 _x29 t
  have h13 : ¬ p true 0 3 := fun t => c243 h h11 t _x37 _x30 h4 h8
  have h14 : ¬ p true 1 6 := fun t => c215 h h11 _x23 h6 _x37 _x29 t
  have h15 : ¬ p true 4 6 := fun t => c191 h h11 _x23 h4 _x29 _x37 t
  have h16 : ¬ p true 0 4 := fun t => c259 h h11 t _x37 _x29 h4 h8
  have h17 : ¬ p true 0 1 := fun t => c159 h h11 t _x29 _x37 h6 h8
  exact c1143 h h17 h13 h16 h5 h14 h12 h15 h9
theorem c5166 (_x41 : p true 4 6) (_x24 : ¬ p true 0 3) (_x39 : ¬ p true 3 6) (_x27 : p true 0 6) (_x42 : ¬ p true 5 6) (_x36 : p true 2 6) (_x26 : ¬ p true 0 5) (_x37 : ¬ p true 3 4) (_x31 : ¬ p true 1 5) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 3 := fun t => c203 h _x27 _x23 t _x29 _x30 _x41
  have h1 : ¬ p true 4 5 := fun t => c785 h _x29 _x28 _x36 _x41 t _x38
  exact c1694 h _x24 h0 _x37 _x39 _x26 _x31 h1 _x42
theorem c5167 (_x27 : p true 0 6) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x37 : ¬ p true 3 4) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x31 : ¬ p true 1 5) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 5 6 := fun t => c817 h _x30 _x29 _x38 t _x36 _x34
  have h1 : ¬ p true 0 5 := fun t => c91 h t _x23 _x34 _x30 _x29 _x38
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : ¬ p true 3 6 := fun t => c211 h _x27 _x23 _x34 _x30 _x29 t
  have h5 : ¬ p true 0 3 := fun t => c231 h _x27 t _x29 _x30 _x34 _x36
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h7 : ¬ p true 4 6 := fun t => c5166 h t h5 h4 _x27 h0 _x36 h1 _x37 _x31 _x30 _x28 _x29 _x23 _x38
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 0 1 := fun t => c536 h _x3 t h3 _x21 h8 h2
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h11 : ¬ p true 4 5 := fun t => c45 h _x23 h10 _x29 _x38 t _x34
  have h12 : ¬ p true 2 5 := fun t => c279 h _x27 h10 _x29 _x38 t _x36
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c1692 h h5 t _x37 h4 _x31 h12 h11 h0)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h15 : ¬ p true 0 4 := fun t => c253 h _x27 t _x30 _x29 h13 _x36
  have h16 : ¬ p false 0 4 := fun t => c728 h _x5 t h8 h6 _x12 h14
  exact c4 h h16 h15
theorem c5168 (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : p false 0 6) (_x16 : p false 3 4) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x21 : p false 5 6) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c562 h _x6 _x3 _x16 t _x10 _x21
  have h1 : ¬ p false 2 4 := fun t => c672 h _x5 _x3 _x12 t _x20 _x21
  have h2 : ¬ p false 0 1 := fun t => c536 h _x3 t _x10 _x21 _x20 _x16
  have h3 : ¬ p false 1 6 := fun t => c568 h _x5 _x3 _x16 _x20 t _x10
  have h4 : ¬ p false 0 2 := fun t => c624 h _x5 t _x12 _x16 _x20 _x21
  have h5 : ¬ p false 2 5 := fun t => c730 h _x6 _x5 t _x12 _x16 _x20
  have h6 : ¬ p false 1 3 := fun t => c610 h _x6 _x5 _x10 t _x16 _x20
  exact c1178 h h2 h6 h0 h3 h4 h1 h5 _x15
theorem c5169 (_x41 : p true 4 6) (_x6 : p false 0 6) (_x42 : ¬ p true 5 6) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x3 : p false 0 3) (_x31 : ¬ p true 1 5) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : ¬ p true 4 5 := fun t => c785 h _x29 _x28 _x36 _x41 t _x38
  have h3 : ¬ p true 0 3 := fun t => c225 h t _x23 _x36 _x41 _x30 _x29
  have h4 : ¬ p true 2 5 := fun t => c813 h _x30 _x29 _x38 t _x36 _x41
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h7 : ¬ p false 1 6 := fun t => c566 h _x6 _x3 h0 h5 h1 t
  have h8 : ¬ p false 0 4 := fun t => c714 h _x6 t h0 _x12 h6 _x21
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h11 : ¬ p true 3 6 := fun t => c223 h h10 _x23 _x36 t _x29 _x30
  have h12 : ¬ p true 2 3 := fun t => c205 h h10 _x23 t _x29 h9 _x41
  exact c1692 h h3 h12 _x37 h11 _x31 h4 h2 _x42
theorem c5170 (_x36 : p true 2 6) (_x34 : p true 2 4) (_x37 : ¬ p true 3 4) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x31 : ¬ p true 1 5) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : ¬ p true 5 6 := fun t => c817 h _x30 _x29 _x38 t _x36 _x34
  have h3 : ¬ p true 0 6 := fun t => c5167 h t _x36 _x34 _x37 _x3 _x5 _x31 _x30 _x21 _x28 _x12 _x29 _x23 _x38
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : ¬ p true 4 6 := fun t => c5169 h t h4 h2 _x36 _x37 _x3 _x31 _x30 _x21 _x28 _x12 _x29 _x23 _x38
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 0 1 := fun t => c536 h _x3 t h1 _x21 h6 h0
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c5168 h h6 t h4 h0 _x3 _x5 h1 _x21 _x12)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h10 : ¬ p false 4 5 := fun t => c740 h h4 _x5 t h0 _x12 h8
  have h11 : ¬ p true 4 5 := fun t => c45 h _x23 h9 _x29 _x38 t _x34
  exact c19 h h10 h11
theorem c5171 (_x34 : p true 2 4) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 3 4 := fun t => c5165 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c5160 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5136 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h4 : ¬ p true 1 5 := fun t => c5126 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 0 5 := fun t => c91 h t _x23 _x34 _x30 _x29 _x38
  have h8 : ¬ p true 2 6 := fun t => c5170 h t _x34 h0 h2 h3 h4 _x30 _x21 h6 _x12 _x29 _x23 _x38
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : ¬ p false 0 1 := fun t => c294 h h2 t h5 _x21 h9 _x12
  have h11 : ¬ p false 2 4 := fun t => c684 h h3 h2 h1 t h9 _x21
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h13 : ¬ p true 4 5 := fun t => c45 h _x23 h12 _x29 _x38 t _x34
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c678 h h3 h2 _x12 h9 t h14
  have h16 : ¬ p false 0 2 := fun t => c668 h h2 t h9 _x21 h14 h1
  have h17 : ¬ p false 0 6 := fun t => c740 h t h3 h14 h1 _x12 h9
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h19 : ¬ p true 5 6 := fun t => c5068 h h13 h4 t _x7 _x30 _x29 _x12 h16 _x38 h11
  have h20 : p true 0 6 := Classical.byContradiction (fun t => c6 h h17 t)
  have h21 : ¬ p true 0 3 := fun t => c227 h h20 t _x29 h6 _x34 h18
  have h22 : ¬ p true 2 3 := fun t => c203 h h20 _x23 t _x29 _x30 h18
  have h23 : ¬ p true 3 6 := fun t => c5064 h h18 t _x21 h6 _x30 _x29 _x12 _x23 _x38 h9 _x34
  exact c1694 h h21 h22 h0 h23 h7 h4 h13 h19
theorem c5172 (_x30 : p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 1 5 := fun t => c5126 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5136 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c5160 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38)
  have h5 : ¬ p true 3 4 := fun t => c5165 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p true 2 4 := fun t => c5171 h t _x30 _x21 _x7 _x12 _x29 _x23 _x38
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p false 4 6 := fun t => c672 h h3 h4 _x12 h8 t _x21
  have h10 : ¬ p false 1 4 := fun t => c118 h h3 h4 _x12 h8 t h2
  have h11 : ¬ p false 2 6 := fun t => c684 h h3 h4 h6 h8 t _x21
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h14 : ¬ p true 4 5 := fun t => c785 h _x29 h0 h13 h12 t _x38
  have h15 : ¬ p true 0 3 := fun t => c225 h t _x23 h13 h12 _x30 _x29
  have h16 : ¬ p true 2 5 := fun t => c813 h _x30 _x29 _x38 t h13 h12
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h19 : ¬ p false 0 6 := fun t => c670 h t h4 _x12 h8 h17 _x21
  have h20 : ¬ p false 0 1 := fun t => c66 h h4 t h2 h17 h8 _x12
  have h21 : p true 0 6 := Classical.byContradiction (fun t => c6 h h19 t)
  have h22 : ¬ p true 5 6 := fun t => c311 h h21 _x23 h0 _x29 _x38 t
  have h23 : ¬ p true 0 5 := fun t => c615 h h21 t _x38 _x29 _x30 h12
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c5166 h h12 h15 t h21 h22 h13 h23 h5 h1 _x30 h0 _x29 _x23 _x38)
  have h25 : ¬ p true 0 4 := fun t => c193 h t _x23 h0 _x29 h24 h12
  have h26 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h25)
  have h27 : ¬ p false 3 6 := fun t => c704 h h26 h4 t _x21 h18 h8
  have h28 : ¬ p false 1 3 := fun t => c136 h h3 h26 h8 _x12 t h2
  exact c1386 h h20 _x7 h28 h10 h19 h11 h27 h9
theorem c5173 (_x3 : p false 0 3) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : ¬ p false 2 6 := fun t => c836 h h1 _x9 h0 _x12 t _x21
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : ¬ p true 0 5 := fun t => c379 h _x27 t _x38 _x29 _x28 h3
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p true 4 5 := fun t => c785 h _x29 _x28 h3 _x41 t _x38
  have h7 : ¬ p true 5 6 := fun t => c311 h _x27 _x23 _x28 _x29 _x38 t
  have h8 : ¬ p false 2 4 := fun t => c118 h h5 _x3 _x12 t _x9 h1
  have h9 : ¬ p false 1 6 := fun t => c564 h h5 _x3 h0 _x9 t _x21
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h12 : ¬ p true 0 3 := fun t => c227 h _x27 t _x29 _x28 h10 _x41
  have h13 : ¬ p true 2 5 := fun t => c335 h _x27 _x23 t _x38 _x29 h11
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h15 : ¬ p false 0 4 := fun t => c120 h t _x3 _x12 h14 h1 _x9
  have h16 : ¬ p false 0 1 := fun t => c50 h h5 t _x9 h0 _x12 h14
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h h16 t)
  have h19 : ¬ p true 3 6 := fun t => c163 h h17 h18 _x29 t h3 h10
  have h20 : ¬ p true 2 3 := fun t => c205 h h17 _x23 t _x29 h11 _x41
  exact c1692 h h12 h20 _x37 h19 _x31 h13 h6 h7
theorem c5174 (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 5 6 := fun t => c311 h _x27 _x23 h0 _x29 _x38 t
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h6 : ¬ p false 2 6 := fun t => c836 h h5 h4 h2 _x12 t _x21
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : ¬ p true 0 5 := fun t => c379 h _x27 t _x38 _x29 h0 h7
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 0 2 := fun t => c86 h h9 t _x12 h2 h4 h5
  have h11 : ¬ p false 0 3 := fun t => c5173 h t _x31 _x41 _x27 _x37 h4 _x21 h0 _x12 _x29 _x23 _x38
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p true 0 4 := fun t => c229 h t h12 _x29 h0 h7 _x41
  have h14 : ¬ p true 2 4 := fun t => c227 h _x27 h12 _x29 h0 t _x41
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c1810 h h13 h3 h14 _x37 h8 _x31 t h1)
  have h18 : ¬ p false 3 6 := fun t => c708 h h9 h15 h16 _x12 t _x21
  have h19 : ¬ p false 1 3 := fun t => c136 h h9 h15 h16 _x12 t h5
  have h20 : ¬ p true 1 6 := fun t => c335 h _x27 _x23 h17 _x38 _x29 t
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h22 : ¬ p false 3 5 := fun t => c826 h h21 h4 h16 _x12 t _x21
  have h23 : ¬ p false 2 5 := fun t => c834 h h21 h4 h2 _x12 t _x21
  exact c1424 h h10 _x7 h23 h6 h11 h19 h22 h18
theorem c5175 (_x3 : ¬ p false 0 3) (_x41 : p true 4 6) (_x6 : ¬ p false 0 6) (_x37 : ¬ p true 3 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c5174 h t _x41 h1 _x37 _x21 _x7 _x12 _x29 _x23 _x38)
  have h3 : ¬ p true 4 5 := fun t => c435 h h1 _x23 h0 h2 t _x41
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : ¬ p true 3 6 := fun t => c315 h h1 _x23 h0 h2 _x38 t
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p true 5 6 := fun t => c311 h h1 _x23 h0 _x29 _x38 t
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h12 : ¬ p true 2 4 := fun t => c227 h h1 h11 _x29 h0 t _x41
  have h13 : ¬ p true 2 6 := fun t => c363 h h1 h11 _x38 h2 h0 t
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c1837 h h9 h12 _x37 h3 t h13 h5 h7)
  have h17 : ¬ p false 1 5 := fun t => c828 h t h10 h14 _x12 h6 _x21
  have h18 : ¬ p false 1 3 := fun t => c800 h h10 t _x12 h15 _x21 h4
  have h19 : ¬ p true 0 4 := fun t => c573 h t h11 _x38 h2 h16 _x41
  have h20 : ¬ p true 2 5 := fun t => c335 h h1 _x23 t _x38 _x29 h16
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h23 : ¬ p false 0 5 := fun t => c716 h t h21 h8 _x12 h15 _x21
  have h24 : ¬ p false 0 2 := fun t => c654 h h21 t h22 _x21 h6 h8
  have h25 : ¬ p false 1 6 := fun t => c834 h t h10 h8 _x12 h22 _x21
  exact c874 h h24 _x3 h23 _x6 _x7 h18 h17 h25
theorem c5176 (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x40 : ¬ p true 4 5) (_x39 : ¬ p true 3 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x21 : p false 5 6) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c1837 h _x30 _x34 _x37 _x40 t _x36 _x39 _x42)
  have h4 : ¬ p false 0 5 := fun t => c684 h t _x3 h1 h0 h2 _x21
  have h5 : ¬ p true 0 5 := fun t => c607 h t _x25 _x41 h3 _x29 _x38
  exact c5 h h4 h5
theorem c5177 (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 4 5 := fun t => c435 h _x27 _x23 _x28 _x31 t _x41
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : ¬ p true 3 6 := fun t => c315 h _x27 _x23 _x28 _x31 _x38 t
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p false 0 1 := fun t => c520 h _x3 t h4 h1 _x21 h3
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : ¬ p true 5 6 := fun t => c311 h _x27 _x23 _x28 _x29 _x38 t
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h9 : ¬ p false 0 4 := fun t => c5082 h _x3 h8 t h1 _x31 _x21 _x28 _x12 _x29 _x23 _x38
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c5176 h t h10 _x34 _x3 h0 h2 _x41 h7 _x37 _x30 _x21 _x29 _x38)
  have h12 : ¬ p true 0 3 := fun t => c363 h _x27 t _x38 _x31 _x28 h11
  have h13 : ¬ p true 0 5 := fun t => c489 h t h10 _x41 h11 _x28 _x31
  have h14 : ¬ p true 2 3 := fun t => c291 h _x27 h6 _x31 _x38 t h11
  have h15 : ¬ p true 2 5 := fun t => c279 h _x27 h6 _x29 _x38 t h11
  exact c1693 h h12 h14 _x37 h2 h13 h15 h0 h7
theorem c5178 (_x41 : p true 4 6) (_x6 : ¬ p false 0 6) (_x37 : ¬ p true 3 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p true 5 6 := fun t => c311 h h1 _x23 h0 _x29 _x38 t
  have h3 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c5174 h t _x41 h1 _x37 _x21 _x7 _x12 _x29 _x23 _x38)
  have h6 : ¬ p true 3 6 := fun t => c315 h h1 _x23 h0 h5 _x38 t
  have h7 : ¬ p true 4 5 := fun t => c435 h h1 _x23 h0 h5 t _x41
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c5175 h t _x41 _x6 _x37 _x21 _x7 _x12 _x29 _x23 _x38)
  have h11 : ¬ p false 0 1 := fun t => c520 h h10 t h4 h9 _x21 h8
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c5177 h t h10 h5 _x41 h1 _x37 h3 _x21 h0 _x12 _x29 _x23 _x38)
  have h14 : ¬ p true 0 3 := fun t => c227 h h1 t _x29 h0 h13 _x41
  have h15 : ¬ p true 0 5 := fun t => c491 h h1 t h5 h0 h13 _x41
  have h16 : ¬ p true 2 3 := fun t => c155 h h1 h12 _x29 t h13 _x41
  have h17 : ¬ p true 2 5 := fun t => c407 h h1 h12 h5 t h13 _x41
  exact c1693 h h14 h16 _x37 h6 h15 h17 h7 h2
theorem c5179 (_x26 : ¬ p true 0 5) (_x40 : ¬ p true 4 5) (_x3 : p false 0 3) (_x31 : p true 1 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 3 6 := fun t => c315 h _x27 _x23 _x28 _x31 _x38 t
  have h2 : ¬ p true 5 6 := fun t => c311 h _x27 _x23 _x28 _x29 _x38 t
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h5 : ¬ p false 1 6 := fun t => c564 h h4 _x3 h3 _x9 t _x21
  have h6 : ¬ p false 2 6 := fun t => c678 h h4 _x3 _x12 t _x20 h0
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h9 : ¬ p true 2 3 := fun t => c327 h _x27 _x23 t _x38 _x31 h7
  have h10 : ¬ p true 2 5 := fun t => c335 h _x27 _x23 t _x38 _x29 h7
  have h11 : ¬ p true 0 3 := fun t => c363 h _x27 t _x38 _x31 _x28 h8
  exact c1693 h h11 h9 _x37 h1 _x26 h10 _x40 h2
theorem c5180 (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x31 : p true 1 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5179 h t _x40 _x3 _x31 _x20 _x27 _x37 _x9 _x21 _x28 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 2 6 := fun t => c379 h _x27 h1 _x38 _x29 _x28 t
  have h3 : ¬ p true 0 4 := fun t => c135 h h1 t _x34 _x28 _x29 _x38
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  exact c680 h h5 _x3 _x12 h4 _x21 h0
end A5.SevenCert
