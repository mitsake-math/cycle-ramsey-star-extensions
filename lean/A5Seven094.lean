import A5Seven093
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c20311 (_x17 : ¬ p false 3 5) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c20309 h t _x25 _x29 _x39 _x37)
  have h2 : ¬ p true 2 3 := fun t => c20303 h t _x25 _x29 _x39 _x37
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c20296 h t _x25 _x29 _x39 _x37)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : ¬ p true 2 5 := fun t => c20242 h t h1 _x17 _x25 _x29 _x39 _x37
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h13 : ¬ p true 4 5 := fun t => c20310 h t h11 h10 h1 h2 _x25 h5 _x29 h7 h9 _x39
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p false 0 5 := fun t => c18921 h h4 h8 h6 h14 t
  have h16 : ¬ p false 0 1 := fun t => c66 h h4 t h0 h14 h8 h3
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h h16 t)
  have h19 : ¬ p true 1 6 := fun t => c617 h h5 h17 h10 _x37 h9 t
  have h20 : ¬ p true 4 6 := fun t => c523 h h17 h18 h9 t _x39 h10
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h20)
  exact c794 h h21 h6 h3 h12 h14 h22
theorem c20312 (_x19 : p false 4 5) (_x17 : p false 3 5) (_x28 : ¬ p true 1 2) (_x23 : p true 0 2) (_x33 : ¬ p true 2 3) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x8 : p false 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h6 : ¬ p false 0 5 := fun t => c18921 h _x3 h4 _x8 _x19 t
  have h7 : ¬ p false 1 6 := fun t => c20299 h _x17 _x19 t _x23 _x3 _x8 _x39 _x37
  have h8 : ¬ p false 0 1 := fun t => c66 h _x3 t h0 _x19 h4 h2
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h12 : ¬ p true 3 5 := fun t => c593 h h9 _x25 h5 h10 _x39 t
  have h13 : ¬ p true 5 6 := fun t => c517 h h9 h11 h5 _x37 _x39 t
  have h14 : ¬ p true 2 6 := fun t => c173 h _x23 h11 h5 _x37 _x39 t
  have h15 : ¬ p true 4 5 := fun t => c539 h h9 h11 h10 _x39 _x37 t
  exact c1537 h _x28 _x33 h3 h14 h1 h12 h15 h13
theorem c20313 (_x26 : p true 0 5) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x6 : ¬ p false 0 6) (_x14 : p false 2 5) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h5 : ¬ p true 1 6 := fun t => c539 h _x26 _x22 t _x39 _x37 h1
  have h6 : ¬ p true 5 6 := fun t => c517 h _x26 _x22 h4 _x37 _x39 t
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h9 : ¬ p false 0 2 := fun t => c340 h _x3 t _x15 h7 h0 _x17
  have h10 : ¬ p false 4 6 := fun t => c810 h h7 _x8 _x17 _x14 h3 t
  have h11 : ¬ p false 0 5 := fun t => c352 h t _x3 _x8 h7 _x15 _x14
  have h12 : ¬ p false 0 1 := fun t => c300 h _x3 t h7 _x15 _x14 _x17
  have h13 : ¬ p false 3 4 := fun t => c856 h h7 h0 _x17 t h3 _x15
  have h14 : ¬ p false 1 4 := fun t => c826 h h7 t h3 _x12 _x17 h8
  exact c1023 h h12 h9 h11 _x6 h14 h13 _x19 h10
theorem c20314 (_x22 : p true 0 1) (_x14 : p false 2 5) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 6 := fun t => c20217 h _x3 _x23 _x14 t _x8 _x39 _x37
  have h2 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p false 0 4 := fun t => c19003 h h0 _x3 t _x17 h3
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h6 : ¬ p true 2 6 := fun t => c173 h _x23 _x22 h5 _x37 _x39 t
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : ¬ p true 0 5 := fun t => c20313 h t h7 _x22 h1 _x14 _x19 _x17 _x12 _x3 _x8 _x39 _x37
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 3 4 := fun t => c18922 h h0 t h3 _x3 h9
  have h11 : ¬ p false 1 4 := fun t => c118 h h9 _x3 _x12 h3 t h0
  have h12 : ¬ p false 5 6 := fun t => c18940 h _x3 t h7 _x8 h9
  have h13 : ¬ p false 1 6 := fun t => c360 h h9 _x3 _x12 h7 t h0
  have h14 : ¬ p false 3 6 := fun t => c18923 h h0 t _x3 h9 h7
  exact c1824 h h4 h11 h10 _x19 h1 h13 h14 h12
theorem c20315 (_x5 : p false 0 5) (_x1 : p false 0 1) (_x6 : ¬ p false 0 6) (_x14 : p false 2 5) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x13 : p false 2 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 1 4 := fun t => c48 h _x3 _x1 t _x13 _x14 _x17
  have h2 : ¬ p false 3 4 := fun t => c60 h _x3 _x1 h0 _x14 _x13 t
  have h3 : ¬ p false 0 4 := fun t => c19003 h h0 _x3 t _x17 _x13
  have h4 : ¬ p false 2 6 := fun t => c17535 h _x3 _x14 _x1 _x17 _x13 h3 _x5 _x8 t _x19
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c20021 h _x6 h4 _x5 _x3 t _x12 _x17 _x1 _x8 h3 _x19 _x14)
  have h6 : ¬ p false 1 6 := fun t => c306 h _x3 _x1 t h5 _x14 _x12
  have h7 : ¬ p false 3 6 := fun t => c18897 h t h5 _x1 _x12 _x5
  exact c18910 h h1 _x5 h7 h3 _x3 h2 h6 _x6 _x19 _x8
theorem c20316 (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c20296 h t _x25 _x29 _x39 _x37)
  have h7 : ¬ p true 2 3 := fun t => c20303 h t _x25 _x29 _x39 _x37
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c20309 h t _x25 _x29 _x39 _x37)
  have h10 : ¬ p true 1 2 := fun t => c195 h h1 h9 t h5 _x37 _x39
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c20311 h t _x25 _x29 _x39 _x37)
  have h12 : ¬ p false 0 4 := fun t => c19003 h h0 h6 t h11 h4
  have h13 : ¬ p false 4 5 := fun t => c20312 h t h11 h10 h9 h7 h6 _x25 h2 _x39 _x37
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h15 : ¬ p true 2 5 := fun t => c651 h h1 h9 t h14 _x37 _x39
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 0 6 := fun t => c20217 h h6 h9 h16 t h2 _x39 _x37
  have h18 : ¬ p true 0 1 := fun t => c20314 h t h16 h13 h11 h9 h8 h6 h2 _x39 _x37
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h18)
  have h20 : ¬ p false 3 4 := fun t => c60 h h6 h19 h0 h16 h4 t
  have h21 : ¬ p false 1 4 := fun t => c48 h h6 h19 t h4 h16 h11
  have h22 : ¬ p false 0 5 := fun t => c20315 h t h19 h17 h16 h13 h11 h8 h6 h2 h4
  have h23 : p true 0 5 := Classical.byContradiction (fun t => c5 h h22 t)
  have h24 : ¬ p true 2 6 := fun t => c659 h h23 h9 t _x39 _x37 h14
  have h25 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h24)
  have h26 : ¬ p false 3 6 := fun t => c288 h h6 h19 h0 h16 h25 t
  have h27 : ¬ p false 5 6 := fun t => c18985 h t h6 h19 h25 h11
  have h28 : ¬ p false 1 6 := fun t => c300 h h6 h19 t h25 h16 h11
  exact c1824 h h12 h21 h20 h13 h17 h28 h26 h27
theorem c20317 (_x17 : p false 3 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h4 : ¬ p true 1 2 := fun t => c195 h h2 _x23 t h3 _x37 _x39
  have h5 : ¬ p true 0 4 := fun t => c20316 h t _x29 _x39 _x37
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h5 t)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p false 2 5 := fun t => c42 h h7 h6 h8 _x17 t h10
  have h12 : ¬ p false 2 3 := fun t => c62 h h7 h6 h0 _x17 t h10
  have h13 : ¬ p false 0 5 := fun t => c18938 h h10 t h8 h7 _x17
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h17 : ¬ p true 4 5 := fun t => c651 h h2 _x23 h14 t _x37 _x39
  have h18 : ¬ p true 4 6 := fun t => c731 h h2 h16 h14 h15 _x37 t
  have h19 : ¬ p true 0 1 := fun t => c51 h h16 t h3 _x37 h15 h14
  exact c1309 h h19 h4 _x29 h1 h5 h9 h17 h18
theorem c20318 (_x35 : p true 2 5) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p false 3 5 := fun t => c20317 h t _x23 _x29 _x39 _x37
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h5 : ¬ p true 1 2 := fun t => c195 h h3 _x23 t h4 _x37 _x39
  have h6 : ¬ p true 0 4 := fun t => c20316 h t _x29 _x39 _x37
  have h7 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h8 : ¬ p true 4 5 := fun t => c651 h h3 _x23 _x35 t _x37 _x39
  exact c16278 h h7 h0 _x23 h8 _x32 h2 h3 h5 _x29 _x35 h6
theorem c20319 (_x26 : p true 0 5) (_x33 : p true 2 3) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h2 : ¬ p true 0 4 := fun t => c20316 h t _x29 _x39 _x37
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h2 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h8 : ¬ p true 1 6 := fun t => c207 h h1 _x23 _x33 _x37 h7 t
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : ¬ p true 2 5 := fun t => c20318 h t h8 _x23 _x29 _x39 _x37
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : ¬ p false 5 6 := fun t => c426 h h3 h6 h9 t h11 h5
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c623 h h1 _x23 _x33 _x37 t h13
  have h15 : ¬ p true 1 2 := fun t => c195 h h1 _x23 t h7 _x37 _x39
  have h16 : ¬ p true 4 6 := fun t => c625 h _x26 _x23 _x33 _x37 t h13
  exact c16795 h h16 h14 h8 h13 h15 h0 _x39 _x23 _x26 _x29 h2
theorem c20320 (_x33 : p true 2 3) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 3 5 := fun t => c20317 h t _x23 _x29 _x39 _x37
  have h2 : ¬ p true 0 4 := fun t => c20316 h t _x29 _x39 _x37
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h2 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h10 : ¬ p true 1 6 := fun t => c207 h h5 _x23 _x33 _x37 h9 t
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : ¬ p true 2 5 := fun t => c20318 h t h10 _x23 _x29 _x39 _x37
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c112 h h4 t h6 h0 h13 h8
  have h15 : ¬ p false 5 6 := fun t => c426 h h4 h3 h11 t h13 h8
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : ¬ p true 4 5 := fun t => c623 h h5 _x23 _x33 _x37 t h16
  have h18 : ¬ p true 0 5 := fun t => c20319 h t _x33 _x23 _x29 _x39 _x37
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h21 : ¬ p false 4 6 := fun t => c18941 h t h20 h13 h11 h4
  have h22 : ¬ p false 3 4 := fun t => c38 h h20 h3 h6 t h8 h13
  exact c18725 h h20 h22 h21 h15 h11 h3 h1 h14 h8 h19
theorem c20321 (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 4 := fun t => c20316 h t _x29 _x39 _x37
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h1 t)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h9 : ¬ p false 3 5 := fun t => c20317 h t _x23 _x29 _x39 _x37
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p true 2 3 := fun t => c20320 h t _x23 _x29 _x39 _x37
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h13 : ¬ p false 0 5 := fun t => c136 h t h3 h7 h12 h5 h0
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h15 : ¬ p true 1 6 := fun t => c617 h h4 h14 h10 _x37 h8 t
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : ¬ p true 2 5 := fun t => c20318 h t h15 _x23 _x29 _x39 _x37
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h19 : ¬ p false 0 3 := fun t => c112 h h3 t h5 h0 h18 h7
  have h20 : ¬ p false 5 6 := fun t => c426 h h3 h2 h16 t h18 h7
  have h21 : ¬ p false 4 5 := fun t => c18831 h h1 h18 h12 h5 t
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c19 h h21 t)
  exact c20286 h h15 h24 h23 h11 h22 _x29 _x39 _x37
theorem c20322 (_x33 : ¬ p true 2 3) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 0 4 := fun t => c20316 h t _x29 _x39 _x37
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p true 0 2 := fun t => c20321 h t _x29 _x39 _x37
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c18026 h h3 t h6 h4
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h2 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h11 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h15 : ¬ p false 0 5 := fun t => c136 h t h3 h12 h14 h4 h0
  have h16 : ¬ p false 3 5 := fun t => c62 h h3 h9 h0 t h14 h12
  have h17 : ¬ p false 4 5 := fun t => c84 h h3 h6 h14 h4 h0 t
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h21 : ¬ p true 1 6 := fun t => c617 h h10 h18 h19 _x37 h13 t
  have h22 : ¬ p true 0 1 := fun t => c519 h h10 t h13 h20 h19 _x39
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c1200 h h22 _x29 h1 h21 h5 _x33 h11 t)
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c1201 h h22 _x29 h1 h21 h5 _x33 h11 t)
  exact c687 h h10 h8 _x37 h20 h24 h23
theorem c20323 (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c20322 h t _x29 _x39 _x37)
  have h4 : ¬ p true 0 4 := fun t => c20316 h t _x29 _x39 _x37
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p true 0 2 := fun t => c20321 h t _x29 _x39 _x37
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p false 0 3 := fun t => c18026 h h5 t h8 h6
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h4 t)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h13 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h16 : ¬ p true 2 6 := fun t => c741 h h12 _x26 _x40 _x37 h3 t
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h18 : ¬ p false 5 6 := fun t => c414 h h5 h11 h1 t h17 h14
  have h19 : ¬ p false 3 6 := fun t => c162 h h5 h11 h6 t h17 h14
  have h20 : ¬ p false 0 5 := fun t => c480 h t h5 h14 h17 h2 h1
  have h21 : ¬ p false 3 4 := fun t => c218 h h5 h8 h17 h2 h6 t
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h23 : ¬ p true 0 1 := fun t => c517 h _x26 t h15 _x37 _x39 h22
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c1198 h h23 _x29 h0 _x32 h7 h13 t h16)
  have h25 : ¬ p true 4 6 := fun t => c675 h h12 h10 h3 h24 _x40 t
  have h26 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h25)
  have h27 : ¬ p false 2 3 := fun t => c17592 h h5 t h26 h6 h17
  have h28 : ¬ p false 2 5 := fun t => c408 h h5 h11 h1 t h17 h26
  exact c6363 h h18 h20 h19 h21 h11 h17 h26 h9 h28 h27 h8
theorem c20324 (_x32 : ¬ p true 1 6) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 2 := fun t => c20321 h t _x29 _x39 _x37
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 0 4 := fun t => c20316 h t _x29 _x39 _x37
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h11 : ¬ p true 0 5 := fun t => c20323 h t _x32 _x40 _x29 _x39 _x37
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 3 5 := fun t => c18938 h h8 h12 h6 h4 t
  have h14 : ¬ p false 5 6 := fun t => c18929 h t h8 h12 h10 h4
  have h15 : ¬ p false 4 6 := fun t => c448 h h12 h2 h8 t h10 h0
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  exact c2371 h h9 h5 h16 _x39 _x40 h18 h17
theorem c20325 (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c20322 h t _x29 _x39 _x37)
  have h1 : ¬ p true 0 4 := fun t => c20316 h t _x29 _x39 _x37
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p true 0 2 := fun t => c20321 h t _x29 _x39 _x37
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p false 0 3 := fun t => c18026 h h2 t h5 h3
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h1 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h10 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c20324 h t _x40 _x29 _x39 _x37)
  have h14 : ¬ p true 2 5 := fun t => c843 h h13 h12 _x40 t h0 _x39
  have h15 : ¬ p true 3 5 := fun t => c575 h h9 h7 t _x40 h12 h13
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h15)
  exact c42 h h2 h8 h3 h17 h16 h11
theorem c20326 (_x11 : p false 1 6) (_x16 : ¬ p false 3 4) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x19 : p false 4 5) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x13 : p false 2 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 5 6 := fun t => c428 h _x2 _x1 _x11 t _x19 _x13
  have h2 : ¬ p false 4 6 := fun t => c448 h _x5 _x2 _x13 t _x11 h0
  exact c18725 h _x5 _x16 h2 h1 _x11 _x1 _x17 _x3 _x13 _x19
theorem c20327 (_x21 : ¬ p false 5 6) (_x16 : ¬ p false 3 4) (_x5 : p false 0 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x19 : p false 4 5) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x13 : p false 2 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 1 6 := fun t => c20326 h t _x16 _x5 _x17 _x19 _x3 _x2 _x1 _x13
  have h2 : ¬ p false 0 6 := fun t => c19772 h t _x16 _x5 _x19 _x4 _x3 _x21 _x17 _x13
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c1720 h _x3 _x12 _x16 _x17 h2 h1 t _x21)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c1719 h _x3 _x12 _x16 _x17 h2 h1 t _x21)
  exact c412 h _x2 _x1 h0 _x19 h4 h3
theorem c20328 (_x5 : p false 0 5) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x13 : p false 2 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 3 := fun t => c84 h _x4 _x2 t _x8 h0 _x19
  have h2 : ¬ p false 3 5 := fun t => c18992 h _x4 t _x8 _x19 _x2
  have h3 : ¬ p false 0 3 := fun t => c18026 h _x4 t _x2 _x8
  have h4 : ¬ p false 3 4 := fun t => c94 h _x5 _x2 _x13 t _x8 h0
  have h5 : ¬ p false 1 6 := fun t => c20326 h t h4 _x5 h2 _x19 h3 _x2 _x1 _x13
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c20327 h t h4 _x5 h1 h2 _x19 h3 _x2 _x1 _x4 _x13)
  have h7 : ¬ p false 4 6 := fun t => c18906 h t h6 _x5 _x13 _x1
  have h8 : ¬ p false 0 6 := fun t => c18970 h h0 h6 _x4 _x13 t
  have h9 : ¬ p false 2 6 := fun t => c414 h _x4 _x1 h0 h6 t _x13
  exact c1721 h h3 h1 h4 h2 h8 h5 h9 h7
theorem c20329 (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h7 : ¬ p true 0 4 := fun t => c20316 h t _x29 _x39 _x37
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h7 t)
  have h10 : ¬ p true 0 2 := fun t => c20321 h t _x29 _x39 _x37
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : ¬ p false 0 3 := fun t => c18026 h h8 t h11 h5
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p true 1 2 := fun t => c15225 h h2 h9 h11 h13 h6 h4 _x37 _x29 t
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c20322 h t _x29 _x39 _x37)
  have h16 : ¬ p true 4 5 := fun t => c20325 h t _x29 _x39 _x37
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h18 : ¬ p false 3 5 := fun t => c18992 h h8 t h5 h17 h11
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h18 t)
  have h20 : ¬ p false 0 5 := fun t => c20328 h t h17 h11 h9 h8 h5 h3
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c5 h h20 t)
  have h22 : ¬ p true 1 6 := fun t => c617 h h6 h21 h19 _x37 h4 t
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h22)
  have h24 : p true 4 6 := Classical.byContradiction (fun t => c1289 h h14 _x29 h0 h22 h7 h2 h16 t)
  have h25 : ¬ p false 0 6 := fun t => c446 h t h11 h3 h17 h1 h23
  have h26 : ¬ p false 2 6 := fun t => c460 h h8 h11 t h23 h1 h17
  have h27 : ¬ p true 2 5 := fun t => c731 h h6 h21 t h15 _x37 h24
  have h28 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h27)
  have h29 : ¬ p false 3 4 := fun t => c98 h h8 h11 h28 h1 h5 t
  exact c17025 h h11 h23 h29 h25 h17 h28 h1 h26 h8 h5
theorem c20330 (_x4 : p false 0 4) (_x8 : p false 1 3) (_x19 : p false 4 5) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c20329 h t _x39 _x37)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c10884 h h4 t h1)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  have h9 : ¬ p false 3 5 := fun t => c18938 h h6 h3 _x8 _x4 t
  have h10 : ¬ p false 2 3 := fun t => c136 h h3 _x4 h6 t _x8 h0
  have h11 : ¬ p false 0 2 := fun t => c20328 h h3 _x19 t h8 _x4 _x8 h6
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h9 t h1)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h15 : ¬ p false 1 6 := fun t => c18930 h h12 h6 t _x19 h3
  have h16 : ¬ p true 1 6 := fun t => c207 h h5 h14 h13 _x37 h7 t
  exact c11 h h15 h16
theorem c20331 (_x17 : ¬ p false 3 5) (_x8 : p false 1 3) (_x19 : p false 4 5) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 4 := fun t => c20330 h t _x8 _x19 _x39 _x37
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c20329 h t _x39 _x37)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p false 0 3 := fun t => c18921 h t h7 _x8 _x19 h5
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c10884 h h6 t h3)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t h3)
  have h14 : ¬ p true 5 6 := fun t => c587 h h10 h2 h11 h3 h12 t
  have h15 : ¬ p false 4 6 := fun t => c18928 h h0 t h13 h7 h5
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h18 : ¬ p false 0 1 := fun t => c18949 h h13 h16 t _x19 h7
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h h18 t)
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c13060 h _x39 t h3 h18 _x17)
  have h21 : ¬ p true 0 2 := fun t => c20247 h h19 h17 t h12 h9 h10 _x39 _x37
  have h22 : ¬ p false 0 2 := fun t => c18946 h h20 h13 h16 _x19 t
  exact c2 h h22 h21
theorem c20332 (_x23 : p true 0 2) (_x22 : p true 0 1) (_x8 : p false 1 3) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c20331 h t _x8 h0 _x39 _x37)
  have h2 : ¬ p false 0 4 := fun t => c20330 h t _x8 h0 _x39 _x37
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c20329 h t _x39 _x37)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c10884 h h4 t h5)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h8 : ¬ p true 2 6 := fun t => c223 h h3 _x23 t _x39 h5 h7
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : ¬ p false 4 6 := fun t => c19024 h t h9 h1 h0 _x8
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : ¬ p true 2 3 := fun t => c203 h h6 _x23 t h5 h7 h11
  exact c19884 h h12 h4 h11 h5 h3 _x22 h6 _x40 h8 _x37
theorem c20333 (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c20331 h t _x8 h2 _x39 _x37)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c20329 h t _x39 _x37)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p false 0 3 := fun t => c18921 h t h8 _x8 h2 h6
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c10884 h h7 t h4)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : ¬ p true 0 2 := fun t => c20332 h t h12 _x8 _x40 _x39 _x37
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h15 : ¬ p false 3 4 := fun t => c94 h h6 h14 h8 t _x8 h1
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c13066 h t h4 h13 h11 h15 h0 _x40)
  have h17 : ¬ p false 2 6 := fun t => c20114 h h3 _x8 t h14 h12 h16 _x39 _x37
  have h18 : ¬ p false 5 6 := fun t => c18976 h t h16 h3 h14 _x8
  have h19 : ¬ p false 2 5 := fun t => c20196 h h3 h13 t h16 _x8 _x39 _x37
  have h20 : ¬ p false 4 6 := fun t => c18928 h h1 t h16 h8 h6
  have h21 : ¬ p true 2 5 := fun t => c17257 h h18 h9 h14 h3 h2 t h20 h17 h10 _x8 _x1
  exact c14 h h19 h21
theorem c20334 (_x8 : p false 1 3) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c20329 h t _x39 _x37)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c10884 h h4 t h1)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h8 : ¬ p false 0 4 := fun t => c20330 h t _x8 h0 _x39 _x37
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c20331 h t _x8 h0 _x39 _x37)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c20333 h t _x8 _x40 _x39 _x37)
  have h12 : ¬ p false 2 3 := fun t => c34 h h3 h11 _x8 t h6 h0
  have h13 : ¬ p false 0 2 := fun t => c44 h t h11 _x8 h10 h0 h6
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h16 : ¬ p true 1 6 := fun t => c207 h h5 h15 h14 _x37 h7 t
  have h17 : ¬ p true 2 6 := fun t => c253 h h5 h9 h7 h1 h14 t
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  exact c418 h h3 h11 h18 h19 h6 h0
theorem c20335 (_x32 : p true 1 6) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c20329 h t _x39 _x37)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c10884 h h1 t h2)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h5 : ¬ p true 1 2 := fun t => c195 h h3 _x23 t h4 _x37 _x39
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h7 : ¬ p true 2 3 := fun t => c207 h h3 _x23 t _x37 h4 _x32
  have h8 : ¬ p true 2 6 := fun t => c221 h _x24 _x23 t _x32 h4 _x37
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c1541 h h5 h7 h1 h8 h6 h0 t _x40)
  exact c5792 h h9 h2 h10 _x23
theorem c20336 (_x23 : p true 0 2) (_x24 : p true 0 3) (_x1 : p false 0 1) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c20329 h t _x39 _x37)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c10884 h h5 t h2)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h9 : ¬ p true 1 2 := fun t => c195 h h6 _x23 t h8 _x37 _x39
  have h10 : ¬ p true 1 6 := fun t => c20335 h t _x23 _x24 _x40 _x39 _x37
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : ¬ p false 2 6 := fun t => c418 h h4 _x1 h11 t h7 h1
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p true 0 1 := fun t => c173 h _x23 t h8 _x37 _x39 h13
  have h15 : ¬ p true 0 4 := fun t => c223 h t _x23 h13 _x39 h2 h8
  have h16 : ¬ p true 4 6 := fun t => c225 h _x24 _x23 h13 t h8 h2
  exact c1299 h h14 h9 h0 h10 h15 h5 _x40 h16
theorem c20337 (_x1 : p false 0 1) (_x17 : p false 3 5) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p false 1 3 := fun t => c20334 h t _x40 _x39 _x37
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c20329 h t _x39 _x37)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h10 : ¬ p false 3 4 := fun t => c18931 h t _x1 _x17 h8 h6
  have h11 : ¬ p false 0 3 := fun t => c19026 h _x1 t h3 h8 _x17
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p true 0 2 := fun t => c20336 h t h12 _x1 _x40 _x39 _x37
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c13066 h t h4 h13 h9 h10 h0 _x40)
  have h15 : ¬ p false 1 6 := fun t => c18930 h h14 h8 t h3 h6
  have h16 : ¬ p false 4 6 := fun t => c18928 h h1 t h14 h8 h6
  have h17 : ¬ p false 5 6 := fun t => c18949 h h14 t _x1 h3 h8
  have h18 : ¬ p false 2 6 := fun t => c410 h h14 _x1 h1 h3 h8 t
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c1732 h h11 h2 t h10 h15 h18 h16 h17)
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h22 : ¬ p false 0 4 := fun t => c62 h t _x1 h1 _x17 h20 h8
  have h23 : ¬ p true 0 4 := fun t => c13313 h h12 t h21 h9 h19 h7 _x39 h4
  exact c4 h h22 h23
theorem c20338 (_x36 : p true 2 6) (_x23 : ¬ p true 0 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c20329 h t _x39 _x37)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c10884 h h3 t h4)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h8 : ¬ p true 1 2 := fun t => c259 h h5 h1 _x37 h4 t _x36
  have h9 : ¬ p true 2 3 := fun t => c171 h h5 h2 h7 _x37 t _x36
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c1559 h _x23 h8 h9 h3 h6 h0 _x40 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c1561 h _x23 h8 h9 h3 h6 h0 t _x40)
  exact c515 h h5 h2 h7 _x37 h11 h10
theorem c20339 (_x38 : ¬ p true 3 5) (_x36 : ¬ p true 2 6) (_x23 : ¬ p true 0 2) (_x25 : p true 0 4) (_x40 : ¬ p true 4 5) (_x27 : p true 0 6) (_x26 : ¬ p true 0 5) (_x34 : ¬ p true 2 4) (_x30 : p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c1551 h _x23 t _x34 _x36 _x26 h0 _x38 _x40)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c1546 h _x23 t _x34 _x36 _x26 h0 _x38 _x40)
  exact c251 h _x27 _x25 _x30 h1 h2 _x39
theorem c20340 (_x23 : ¬ p true 0 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c20329 h t _x39 _x37)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c10884 h h2 t h3)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h7 : ¬ p true 2 6 := fun t => c20338 h t _x23 _x1 _x40 _x39 _x37
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c20339 h t h7 _x23 h1 _x40 h4 h5 h2 h6 _x39)
  have h9 : ¬ p true 5 6 := fun t => c587 h h4 h1 h6 h3 h8 t
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c1549 h _x23 t h2 h7 h5 h0 _x40 h9)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c1544 h _x23 t h2 h7 h5 h0 _x40 h9)
  exact c251 h h4 h1 h6 h10 h11 _x39
theorem c20341 (_x42 : ¬ p true 5 6) (_x17 : p false 3 5) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h3 : ¬ p false 0 1 := fun t => c20337 h t _x17 _x40 _x39 _x37
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c20340 h t h3 _x40 _x39 _x37)
  have h6 : ¬ p true 2 6 := fun t => c173 h h5 h4 h2 _x37 _x39 t
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c20329 h t _x39 _x37)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c10884 h h8 t h9)
  have h11 : ¬ p true 1 2 := fun t => c195 h h10 h5 t h2 _x37 _x39
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h3)
  have h13 : ¬ p false 1 3 := fun t => c20334 h t _x40 _x39 _x37
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h15 : ¬ p true 0 5 := fun t => c10284 h t h9
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c1539 h h11 t h8 h6 h15 h0 _x40 _x42)
  have h20 : ¬ p false 0 4 := fun t => c19336 h t _x17 h7 h12 h18 h19 h16 h17 h5
  have h21 : ¬ p true 1 6 := fun t => c207 h h10 h5 h19 _x37 h2 t
  have h22 : ¬ p true 4 6 := fun t => c203 h h10 h5 h19 h9 h2 t
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h24 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h22)
  have h25 : ¬ p false 0 6 := fun t => c18930 h t h17 h23 h14 h16
  have h26 : ¬ p false 3 6 := fun t => c18955 h t h17 h14 h23 _x17
  have h27 : ¬ p false 3 4 := fun t => c856 h h23 h1 _x17 t h17 h7
  have h28 : ¬ p false 2 3 := fun t => c19023 h h24 t h14 _x17 h23
  have h29 : ¬ p false 0 2 := fun t => c448 h h16 t h17 h24 h23 h1
  exact c980 h h3 h29 h20 h25 h13 h28 h27 h26
theorem c20342 (_x17 : p false 3 5) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p false 1 3 := fun t => c20334 h t _x40 _x39 _x37
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c20329 h t _x39 _x37)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c10884 h h7 t h4)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h11 : ¬ p false 0 1 := fun t => c20337 h t _x17 _x40 _x39 _x37
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c20340 h t h11 _x40 _x39 _x37)
  have h14 : ¬ p true 1 2 := fun t => c195 h h8 h13 t h10 _x37 _x39
  have h15 : ¬ p true 2 6 := fun t => c173 h h13 h12 h10 _x37 _x39 t
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c20341 h t _x17 _x40 _x39 _x37)
  have h18 : ¬ p true 3 5 := fun t => c515 h h8 h12 h10 _x37 t h17
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c1541 h h14 t h7 h15 h5 h0 h18 _x40)
  have h20 : ¬ p true 1 6 := fun t => c207 h h8 h13 h19 _x37 h10 t
  have h21 : ¬ p true 4 6 := fun t => c203 h h8 h13 h19 h4 h10 t
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h21)
  have h24 : ¬ p false 0 6 := fun t => c18930 h t h9 h22 h3 h6
  have h25 : ¬ p false 3 6 := fun t => c18955 h t h9 h3 h22 _x17
  have h26 : ¬ p false 3 4 := fun t => c856 h h22 h1 _x17 t h9 h16
  have h27 : ¬ p false 0 4 := fun t => c480 h h6 t h9 h16 h22 h1
  have h28 : ¬ p false 2 3 := fun t => c19023 h h23 t h3 _x17 h22
  have h29 : ¬ p false 0 2 := fun t => c448 h h6 t h9 h23 h22 h1
  exact c980 h h11 h29 h27 h24 h2 h28 h26 h25
theorem c20343 (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c20329 h t _x39 _x37)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p false 3 5 := fun t => c20342 h t _x40 _x39 _x37
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h6 t h0)
  have h8 : ¬ p false 1 6 := fun t => c18930 h h7 h5 t h3 h2
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c10884 h h4 t h0)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h13 : ¬ p false 2 3 := fun t => c5792 h t h0 h10 _x23
  have h14 : ¬ p true 2 3 := fun t => c207 h h11 _x23 t _x37 h12 h9
  exact c12 h h13 h14
theorem c20344 (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c20329 h t _x39 _x37)
  have h2 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p false 3 5 := fun t => c20342 h t _x40 _x39 _x37
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h5 t h1)
  have h7 : ¬ p true 0 2 := fun t => c20343 h t _x40 _x39 _x37
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c20340 h h7 t _x40 _x39 _x37)
  have h9 : ¬ p false 5 6 := fun t => c18949 h h6 t h8 h4 h3
  have h10 : ¬ p false 2 6 := fun t => c410 h h6 h8 h0 h4 h3 t
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c13310 h h11 _x39 t h5 h1)
  exact c19674 h h7 h1 h2 h12 h13 _x39 _x37
theorem c20345 (_x15 : ¬ p false 2 6) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x13 : p false 2 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 4 5 := fun t => c19026 h _x1 _x3 t _x13 _x17
  have h2 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h3 : ¬ p false 3 4 := fun t => c64 h _x2 _x1 h0 _x17 t _x13
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c19984 h _x13 _x15 t _x12 _x3 _x17 _x1 _x2 _x5 h2 h1 _x14)
  have h5 : ¬ p false 1 6 := fun t => c308 h _x2 _x1 t h4 _x17 _x12
  have h6 : ¬ p false 3 6 := fun t => c18897 h t h4 _x1 _x12 _x5
  have h7 : ¬ p false 0 6 := fun t => c18975 h t h4 _x12 _x17 _x1
  exact c1826 h h2 _x9 h3 h1 h7 h5 _x15 h6
theorem c20346 (_x42 : p true 5 6) (_x1 : p false 0 1) (_x9 : ¬ p false 1 4) (_x36 : p true 2 6) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x13 : p false 2 4) (_x30 : p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 2 5 := fun t => c821 h _x30 _x29 _x39 _x36 t _x40
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c13310 h _x42 _x39 _x9 t _x29)
  have h6 : ¬ p true 0 3 := fun t => c551 h _x27 t _x29 _x30 _x40 _x42
  have h7 : ¬ p true 2 3 := fun t => c801 h _x30 _x29 t _x36 _x42 _x40
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h10 : ¬ p false 0 4 := fun t => c4881 h t h8 _x1 _x2
  have h11 : ¬ p false 4 5 := fun t => c19026 h _x1 h8 t _x13 h5
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c20345 h t h9 h8 h5 _x1 h2 _x9 _x2 h4 _x13)
  have h13 : ¬ p false 3 6 := fun t => c292 h _x2 _x1 h0 h5 t h12
  have h14 : ¬ p false 1 6 := fun t => c298 h h4 _x1 t h12 h9 h5
  have h15 : ¬ p false 0 6 := fun t => c19016 h h0 t h5 h8 h12
  have h16 : ¬ p false 5 6 := fun t => c18985 h t h8 _x1 h12 h5
  exact c20013 h _x13 h14 h4 h9 h13 h15 h16 h5 _x1 h10 h11
theorem c20347 (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x36 : p true 2 6) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c20329 h t _x39 _x37)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c10884 h h5 t h2)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c20344 h t _x39 _x37)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h11 : ¬ p false 1 4 := fun t => c19674 h _x23 h2 h5 _x36 t _x39 _x37
  have h12 : ¬ p true 5 6 := fun t => c20346 h t _x1 h11 _x36 h10 h9 h8 h2 h6 h7 _x39
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 4 6 := fun t => c18906 h t h13 h4 h6 _x1
  have h15 : ¬ p false 1 3 := fun t => c280 h h10 _x1 t _x17 h13 _x15
  have h16 : ¬ p false 3 6 := fun t => c292 h h10 _x1 h0 _x17 t _x15
  have h17 : ¬ p false 0 3 := fun t => c18985 h h13 t _x1 _x15 _x17
  have h18 : ¬ p false 0 4 := fun t => c414 h t _x1 h0 h13 _x15 h6
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c1629 h h17 h15 t h16 h18 h11 _x19 h14)
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h22 : ¬ p false 1 6 := fun t => c308 h h10 _x1 t h13 _x17 h19
  have h23 : ¬ p true 1 2 := fun t => c243 h h8 h20 _x37 h7 t _x36
  have h24 : ¬ p true 2 3 := fun t => c253 h h8 h21 h7 h2 t _x36
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  have h26 : p true 3 5 := Classical.byContradiction (fun t => c1560 h _x23 h23 h24 h5 h3 h1 t h12)
  exact c18179 h h2 h26 h25 h21 h5 h9
theorem c20348 (_x12 : p false 2 3) (_x15 : ¬ p false 2 6) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x21 : p false 5 6) (_x1 : p false 0 1) (_x9 : ¬ p false 1 4) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x13 : p false 2 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 3 4 := fun t => c64 h _x2 _x1 h0 _x17 t _x13
  have h2 : ¬ p false 0 4 := fun t => c62 h t _x1 h0 _x17 _x12 _x13
  have h3 : ¬ p false 1 6 := fun t => c308 h _x2 _x1 t _x21 _x17 _x12
  have h4 : ¬ p false 3 6 := fun t => c18897 h t _x21 _x1 _x12 _x5
  have h5 : ¬ p false 0 6 := fun t => c18975 h t _x21 _x12 _x17 _x1
  exact c1826 h h2 _x9 h1 _x19 h5 h3 _x15 h4
theorem c20349 (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x36 : p true 2 6) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : ¬ p false 3 4 := fun t => c64 h h3 _x1 h0 _x17 t h2
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c20329 h t _x39 _x37)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c10884 h h1 t h5)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c20344 h t _x39 _x37)
  have h11 : ¬ p false 1 4 := fun t => c19674 h _x23 h5 h1 _x36 t _x39 _x37
  have h12 : ¬ p true 5 6 := fun t => c20346 h t _x1 h11 _x36 h3 h10 h9 h5 h2 h8 _x39
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 4 6 := fun t => c18906 h t h13 h7 h2 _x1
  have h15 : ¬ p false 2 6 := fun t => c20347 h t _x19 _x17 _x1 _x36 _x23 _x39 _x37
  have h16 : ¬ p false 2 3 := fun t => c20348 h t h15 _x19 _x17 h13 _x1 h11 h3 h7 h2
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h18 : ¬ p true 0 4 := fun t => c253 h h9 t h8 h5 h17 _x36
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h20 : ¬ p false 0 3 := fun t => c17407 h h18 t h3
  have h21 : ¬ p false 1 3 := fun t => c18938 h h2 h7 t h19 _x17
  have h22 : ¬ p false 1 6 := fun t => c18929 h h13 h2 h7 t h19
  have h23 : ¬ p false 0 6 := fun t => c18970 h h0 h13 h19 h2 t
  exact c1736 h h20 h21 h16 h4 h23 h22 h15 h14
theorem c20350 (_x17 : p false 3 5) (_x1 : p false 0 1) (_x36 : p true 2 6) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h3 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c20329 h t _x39 _x37)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c10884 h h3 t h5)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c20344 h t _x39 _x37)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h9 : ¬ p false 1 4 := fun t => c19674 h _x23 h5 h3 _x36 t _x39 _x37
  have h10 : ¬ p true 5 6 := fun t => c20346 h t _x1 h9 _x36 h8 h7 h6 h5 h4 h2 _x39
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h13 : ¬ p false 3 4 := fun t => c64 h h8 _x1 h1 _x17 t h4
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c20349 h t _x17 _x1 _x36 _x23 _x39 _x37)
  have h15 : ¬ p false 1 3 := fun t => c44 h h8 _x1 t _x17 h14 h4
  have h16 : ¬ p false 0 3 := fun t => c19026 h _x1 t h14 h4 _x17
  have h17 : ¬ p false 1 6 := fun t => c428 h h8 _x1 t h11 h14 h4
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h20 : ¬ p true 1 2 := fun t => c243 h h6 h18 _x37 h2 t _x36
  have h21 : ¬ p true 3 5 := fun t => c575 h h6 h18 t h7 h2 h19
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c1560 h _x23 h20 t h3 h12 h0 h21 h10)
  have h23 : ¬ p true 0 4 := fun t => c253 h h6 t h2 h5 h22 _x36
  have h24 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h23)
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c18701 h h11 t h24 h13 _x1 h15 h16 h4 h8 h14)
  exact c62 h h24 _x1 h1 _x17 h25 h4
theorem c20351 (_x1 : p false 0 1) (_x36 : p true 2 6) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c20329 h t _x39 _x37)
  have h2 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h3 : ¬ p false 1 4 := fun t => c19674 h _x23 h1 h2 _x36 t _x39 _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c20344 h t _x39 _x37)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c10884 h h2 t h1)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h11 : ¬ p true 5 6 := fun t => c20346 h t _x1 h3 _x36 h4 h5 h8 h1 h9 h10 _x39
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 4 6 := fun t => c18906 h t h12 h7 h9 _x1
  have h14 : ¬ p false 3 5 := fun t => c20350 h t _x1 _x36 _x23 _x39 _x37
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h14 t h1)
  have h17 : ¬ p false 0 4 := fun t => c13067 h t h9 h14 h4 h12 h0 h1
  have h18 : ¬ p false 4 5 := fun t => c18949 h h16 h12 _x1 t h9
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h20 : ¬ p true 2 3 := fun t => c253 h h8 h19 h10 h1 t _x36
  have h21 : ¬ p true 1 6 := fun t => c18179 h h1 h15 t h19 h2 h5
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h24 : ¬ p false 3 6 := fun t => c18897 h t h12 _x1 h22 h7
  exact c19216 h h24 h22 h7 h14 h9 h23 h18 h12 h4 h13
theorem c20352 (_x36 : p true 2 6) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c20344 h t _x39 _x37)
  have h2 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c20329 h t _x39 _x37)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c10884 h h2 t h3)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h7 : ¬ p false 0 1 := fun t => c20351 h t _x36 _x23 _x39 _x37
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h7)
  have h10 : ¬ p true 3 5 := fun t => c519 h h4 h8 h6 h1 t _x39
  have h11 : ¬ p true 5 6 := fun t => c503 h h4 h8 h3 _x37 h1 t
  have h12 : ¬ p true 1 2 := fun t => c151 h h9 h8 t _x36 _x39 _x37
  have h13 : ¬ p true 2 3 := fun t => c171 h h4 h8 h6 _x37 t _x36
  exact c1560 h _x23 h12 h13 h2 h5 h0 h10 h11
theorem c20353 (_x1 : ¬ p false 0 1) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 2 6 := fun t => c20352 h t _x23 _x39 _x37
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c20344 h t _x39 _x37)
  have h3 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c20329 h t _x39 _x37)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c10884 h h3 t h4)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h10 : ¬ p true 3 5 := fun t => c519 h h5 h8 h7 h2 t _x39
  have h11 : ¬ p true 5 6 := fun t => c503 h h5 h8 h4 _x37 h2 t
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c1545 h _x23 t h3 h1 h6 h0 h10 h11)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c1550 h _x23 t h3 h1 h6 h0 h10 h11)
  exact c251 h h5 h9 h7 h13 h12 _x39
theorem c20354 (_x42 : ¬ p true 5 6) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x1 : p false 0 1) (_x36 : ¬ p true 2 6) (_x23 : ¬ p true 0 2) (_x40 : p true 4 5) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c1550 h _x23 _x28 _x34 _x36 h5 h0 t _x42)
  have h10 : ¬ p false 4 6 := fun t => c18906 h t h8 h6 h7 _x1
  have h11 : ¬ p false 1 4 := fun t => c396 h h6 _x1 t h7 h3 h8
  have h12 : ¬ p false 0 4 := fun t => c414 h t _x1 h1 h8 h3 h7
  have h13 : ¬ p true 1 6 := fun t => c18179 h _x29 h9 t _x25 _x34 _x40
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p false 4 5 := fun t => c428 h h4 _x1 h14 h8 t h7
  have h16 : ¬ p false 2 3 := fun t => c19120 h h8 h6 h14 h7 t _x1 h3
  have h17 : ¬ p false 0 3 := fun t => c13367 h t h14 _x1 h4 h6 h2 h8 h1 h3 h7
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c13096 h _x35 h13 h12 h15 h17 h10 h16 h11 t)
  have h19 : ¬ p false 3 6 := fun t => c282 h h6 _x1 h18 t h3 h2
  have h20 : ¬ p false 3 5 := fun t => c280 h h4 _x1 h18 t h8 h3
  exact c19993 h h6 h20 h19 h8 h14 h17 h4 _x1 h18 h12 h15
theorem c20355 (_x25 : p true 0 4) (_x33 : p true 2 3) (_x1 : p false 0 1) (_x36 : ¬ p true 2 6) (_x23 : ¬ p true 0 2) (_x40 : p true 4 5) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x30 : p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c10884 h _x34 t _x29)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : ¬ p true 2 5 := fun t => c723 h h5 _x25 _x40 t _x33 _x39
  have h8 : ¬ p true 1 2 := fun t => c251 h h5 _x25 _x30 t _x33 _x39
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c20354 h t h8 h7 _x25 _x1 _x36 _x23 _x40 _x29 _x34)
  have h11 : ¬ p true 0 3 := fun t => c551 h h5 t _x29 _x30 _x40 h10
  have h12 : ¬ p true 3 5 := fun t => c13316 h _x30 _x40 h10 _x34 t _x29
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h15 : ¬ p false 0 4 := fun t => c4881 h t h13 _x1 h2
  have h16 : ¬ p false 3 4 := fun t => c18922 h h0 t h6 h13 h4
  have h17 : ¬ p false 4 5 := fun t => c19026 h _x1 h13 t h6 h14
  have h18 : ¬ p false 1 4 := fun t => c48 h h13 _x1 t h6 h9 h14
  have h19 : ¬ p false 0 6 := fun t => c19016 h h0 t h14 h13 h1
  have h20 : ¬ p false 1 6 := fun t => c340 h h13 h2 h1 t h0 h14
  have h21 : ¬ p false 3 6 := fun t => c18923 h h0 t h13 h4 h1
  have h22 : ¬ p false 5 6 := fun t => c18985 h t h13 _x1 h1 h14
  exact c1824 h h15 h18 h16 h17 h19 h20 h21 h22
theorem c20356 (_x25 : ¬ p true 0 4) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x13 : p false 2 4) (_x30 : p true 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p false 0 3 := fun t => c17407 h _x25 t _x2
  have h3 : ¬ p false 5 6 := fun t => c414 h h1 _x1 h0 t _x15 _x13
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  exact c551 h _x27 h4 _x29 _x30 _x40 h5
theorem c20357 (_x42 : p true 5 6) (_x12 : p false 2 3) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x30 : p true 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c10884 h _x34 t _x29)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p true 0 3 := fun t => c551 h h3 t _x29 _x30 _x40 _x42
  have h6 : ¬ p true 3 5 := fun t => c13316 h _x30 _x40 _x42 _x34 t _x29
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h9 : ¬ p false 0 4 := fun t => c4881 h t h7 _x1 _x2
  have h10 : ¬ p false 3 4 := fun t => c18922 h h0 t h4 h7 h2
  have h11 : ¬ p false 4 5 := fun t => c19026 h _x1 h7 t h4 h8
  have h12 : ¬ p false 1 4 := fun t => c92 h h7 _x2 h4 t h0 h8
  have h13 : ¬ p false 0 6 := fun t => c19016 h h0 t h8 h7 _x15
  have h14 : ¬ p false 1 6 := fun t => c340 h h7 _x2 _x15 t h0 h8
  have h15 : ¬ p false 3 6 := fun t => c18923 h h0 t h7 h2 _x15
  have h16 : ¬ p false 5 6 := fun t => c294 h h7 _x1 h0 t _x15 _x12
  exact c1824 h h9 h12 h10 h11 h13 h14 h15 h16
theorem c20358 (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c20344 h t _x39 _x37)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c20329 h t _x39 _x37)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c10884 h h5 t h2)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h10 : ¬ p true 2 6 := fun t => c20352 h t _x23 _x39 _x37
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c20353 h t _x23 _x39 _x37)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c20356 h t h12 h11 h9 h1 h6 h2 h7 h8)
  have h14 : ¬ p true 2 3 := fun t => c20355 h h13 t h12 h10 _x23 h1 h2 h5 h8 _x39
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p true 5 6 := fun t => c20357 h t h15 h12 h11 h9 h1 h2 h5 h8
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c1545 h _x23 h14 h5 h10 h3 h0 t h16)
  have h19 : ¬ p false 1 6 := fun t => c19120 h h17 h4 t h7 h15 h12 h11
  have h20 : ¬ p true 1 6 := fun t => c18179 h h2 h18 t h13 h5 h1
  exact c11 h h19 h20
theorem c20359 (_x33 : ¬ p true 2 3) (_x1 : p false 0 1) (_x36 : ¬ p true 2 6) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c20329 h t _x39 _x37)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c10884 h h3 t h4)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c20358 h t _x39 _x37)
  have h8 : ¬ p true 1 2 := fun t => c195 h h5 h7 t h6 _x37 _x39
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c20344 h t _x39 _x37)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h14 : ¬ p true 3 5 := fun t => c5792 h h13 h4 t h7
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c1540 h h8 _x33 h3 _x36 h10 h0 h14 t)
  have h17 : ¬ p false 3 4 := fun t => c18931 h t _x1 h15 h12 h11
  have h18 : ¬ p false 3 6 := fun t => c18908 h t h2 h15 h11 _x1
  have h19 : ¬ p false 1 4 := fun t => c19805 h h4 _x1 h7 h15 h3 h9 h2 t _x37
  have h20 : ¬ p false 0 4 := fun t => c62 h t _x1 h1 h15 h13 h12
  have h21 : ¬ p false 0 6 := fun t => c290 h t _x1 h1 h15 h13 h2
  have h22 : ¬ p false 1 6 := fun t => c298 h h11 _x1 t h2 h13 h15
  have h23 : ¬ p true 0 3 := fun t => c551 h h5 t h4 h6 h9 h16
  have h24 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h23)
  have h25 : ¬ p false 4 5 := fun t => c19026 h _x1 h24 t h12 h15
  have h26 : ¬ p false 5 6 := fun t => c294 h h24 _x1 h1 t h2 h13
  exact c1824 h h20 h19 h17 h25 h21 h22 h18 h26
theorem c20360 (_x1 : p false 0 1) (_x36 : ¬ p true 2 6) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c20344 h t _x39 _x37)
  have h1 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c20329 h t _x39 _x37)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c10884 h h1 t h2)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c20358 h t _x39 _x37)
  have h5 : ¬ p true 2 5 := fun t => c651 h h3 h4 t h0 _x37 _x39
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c20359 h t _x1 _x36 _x39 _x37)
  have h12 : ¬ p true 1 6 := fun t => c207 h h3 h4 h11 _x37 h10 t
  have h13 : ¬ p true 4 6 := fun t => c203 h h3 h4 h11 h2 h10 t
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  exact c422 h h8 _x1 h14 h15 h9 h6
theorem c20361 (_x36 : ¬ p true 2 6) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c20329 h t _x39 _x37)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c10884 h h2 t h3)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c20358 h t _x39 _x37)
  have h7 : ¬ p true 1 2 := fun t => c195 h h4 h6 t h5 _x37 _x39
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c20344 h t _x39 _x37)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h13 : ¬ p false 0 1 := fun t => c20360 h t _x36 _x39 _x37
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h13)
  have h16 : ¬ p true 3 5 := fun t => c519 h h4 h14 h5 h8 t _x39
  have h17 : ¬ p true 5 6 := fun t => c503 h h4 h14 h3 _x37 h8 t
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c1540 h h7 t h2 _x36 h9 h0 h16 h17)
  have h21 : ¬ p false 0 4 := fun t => c19336 h t h18 h12 h15 h19 h20 h10 h11 h6
  have h22 : ¬ p true 1 6 := fun t => c207 h h4 h6 h20 _x37 h5 t
  have h23 : ¬ p true 4 6 := fun t => c203 h h4 h6 h20 h3 h5 t
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h22)
  have h25 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h23)
  have h26 : ¬ p false 3 4 := fun t => c18979 h h19 t h24 h11 h18
  have h27 : ¬ p false 1 3 := fun t => c18980 h h25 h19 t h11 h18
  have h28 : ¬ p false 0 6 := fun t => c18928 h h1 h25 t h11 h10
  have h29 : ¬ p false 2 3 := fun t => c854 h h24 h1 h18 t h11 h25
  have h30 : ¬ p false 0 2 := fun t => c448 h h10 t h11 h25 h24 h1
  have h31 : ¬ p false 3 6 := fun t => c19014 h h1 h25 t h11 h18
  exact c980 h h13 h30 h21 h28 h27 h29 h26 h31
theorem c20362 (_x33 : p true 2 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c20329 h t _x39 _x37)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c20358 h t _x39 _x37)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c20361 h t _x39 _x37)
  have h4 : ¬ p true 0 4 := fun t => c223 h t h2 h3 _x39 h1 h0
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c20344 h t _x39 _x37)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c10884 h h9 t h1)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h12 : ¬ p true 1 6 := fun t => c207 h h10 h2 _x33 _x37 h0 t
  have h13 : ¬ p true 5 6 := fun t => c801 h h0 h1 _x33 h3 t h6
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  exact c18929 h h15 h11 h8 h14 h5
theorem c20363 (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h2 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c20329 h t _x39 _x37)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c20358 h t _x39 _x37)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c20361 h t _x39 _x37)
  have h7 : ¬ p true 0 1 := fun t => c173 h h5 t h1 _x37 _x39 h6
  have h8 : ¬ p true 0 4 := fun t => c223 h t h5 h6 _x39 h4 h1
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h11 : ¬ p true 2 3 := fun t => c20362 h t _x39 _x37
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h13 : ¬ p true 3 5 := fun t => c5792 h h12 h4 t h5
  have h14 : ¬ p false 3 5 := fun t => c62 h h10 h9 h0 t h12 h3
  exact c17 h h14 h13
theorem c20364 (_x13 : p false 2 4) (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x36 : p true 2 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h7 : ¬ p false 0 6 := fun t => c18918 h h1 t h3 h5 h6
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h9 : ¬ p true 3 5 := fun t => c5792 h h6 _x29 t _x23
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : ¬ p false 4 6 := fun t => c19014 h h1 t h5 _x13 h10
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c225 h t _x23 _x36 h12 _x30 _x29
  have h14 : ¬ p true 1 2 := fun t => c191 h h8 _x23 t _x29 _x37 h12
  have h15 : ¬ p true 0 1 := fun t => c161 h _x23 t _x29 _x37 h12 _x36
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c1249 h h15 h14 h0 t h13 _x33 h9 h4)
  have h18 : ¬ p false 0 4 := fun t => c19003 h h1 h16 t h10 _x13
  have h19 : ¬ p true 0 4 := fun t => c219 h t _x23 _x36 h17 _x29 _x37
  exact c4 h h18 h19
theorem c20365 (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x36 : p true 2 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h7 : ¬ p false 0 6 := fun t => c18918 h h0 t h3 h5 h6
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h9 : ¬ p true 3 5 := fun t => c5792 h h6 _x29 t _x23
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : ¬ p false 2 4 := fun t => c20364 h t _x30 _x33 _x36 _x29 _x23 _x37
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p true 1 6 := fun t => c215 h h8 _x23 h12 _x37 _x29 t
  have h14 : ¬ p true 0 1 := fun t => c159 h h8 t _x29 _x37 h12 _x36
  have h15 : ¬ p true 0 3 := fun t => c231 h h8 t _x29 _x30 h12 _x36
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c18613 h t _x30 _x36 _x29 h12)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c1249 h h14 t h1 h13 h15 _x33 h9 h4)
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h20 : ¬ p false 5 6 := fun t => c18920 h t h16 h17 h6 h3
  have h21 : ¬ p true 0 4 := fun t => c259 h h8 t _x37 _x29 h18 _x36
  have h22 : ¬ p true 4 6 := fun t => c191 h h8 _x23 h18 _x29 _x37 t
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h24 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h21)
  have h25 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h22)
  exact c19093 h h5 _x29 h19 h24 h25 h23 _x23 h8 h10
theorem c20366 (_x34 : p true 2 4) (_x24 : p true 0 3) (_x11 : p false 1 6) (_x12 : p false 2 3) (_x36 : p true 2 6) (_x29 : p true 1 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p false 0 6 := fun t => c18918 h h0 t h2 h4 _x12
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h7 : ¬ p true 0 1 := fun t => c159 h h6 t _x29 _x37 _x34 _x36
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : ¬ p false 5 6 := fun t => c18897 h h4 t h8 _x12 h2
  have h10 : ¬ p false 2 5 := fun t => c302 h h2 h8 _x11 h4 _x12 t
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  exact c683 h h6 _x24 _x37 _x34 h12 h11
theorem c20367 (_x33 : ¬ p true 2 3) (_x36 : p true 2 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h7 : ¬ p true 3 5 := fun t => c5792 h h6 _x29 t _x23
  have h8 : ¬ p false 0 6 := fun t => c18918 h h1 t h3 h5 h6
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h11 : ¬ p true 1 4 := fun t => c20365 h t _x33 _x36 _x29 _x23 _x37
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c18926 h h6 t h12 h3 h9
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p true 1 6 := fun t => c219 h h14 _x23 _x36 t _x29 _x37
  have h16 : ¬ p true 1 2 := fun t => c259 h h10 h14 _x37 _x29 t _x36
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c1239 h h16 h11 h0 h15 t _x33 h7 h4)
  have h19 : ¬ p true 2 4 := fun t => c20366 h t h18 h17 h6 _x36 _x29 _x37
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h19)
  have h21 : ¬ p false 4 6 := fun t => c19014 h h1 t h5 h20 h9
  have h22 : ¬ p false 0 1 := fun t => c46 h h3 t h12 h20 h6 h9
  have h23 : ¬ p false 2 6 := fun t => c832 h h1 h12 h20 t h5 h9
  have h24 : ¬ p false 4 5 := fun t => c18955 h h5 h20 t h17 h9
  have h25 : ¬ p false 2 5 := fun t => c830 h h17 h12 h20 t h9 h5
  exact c17251 h h24 h25 h21 h23 h8 h13 h22
theorem c20368 (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x5 : p false 0 5) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 6 := fun t => c832 h h0 _x9 _x13 t _x18 _x17
  have h2 : ¬ p false 4 6 := fun t => c19014 h h0 t _x18 _x13 _x17
  have h3 : ¬ p false 0 2 := fun t => c18937 h _x17 _x18 t _x11 _x5
  have h4 : ¬ p false 0 4 := fun t => c592 h _x5 t _x9 _x11 _x18 _x17
  have h5 : ¬ p false 4 5 := fun t => c18955 h _x18 _x13 t _x11 _x17
  have h6 : ¬ p false 2 5 := fun t => c830 h _x11 _x9 _x13 t _x17 _x18
  exact c1468 h h3 _x12 h6 h1 h4 _x16 h5 h2
theorem c20369 (_x17 : p false 3 5) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x36 : p true 2 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p false 4 6 := fun t => c19014 h h0 t h4 _x13 _x17
  have h6 : ¬ p false 2 6 := fun t => c832 h h0 _x9 _x13 t h4 _x17
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h8 : ¬ p true 0 1 := fun t => c161 h _x23 t _x29 _x37 h7 _x36
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h10 : ¬ p false 3 4 := fun t => c18931 h t h9 _x17 _x13 h2
  have h11 : ¬ p false 2 3 := fun t => c46 h h2 h9 _x9 _x13 t _x17
  have h12 : ¬ p false 1 6 := fun t => c20368 h t h11 h10 _x17 _x13 _x9 h2 h4
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 0 4 := fun t => c219 h t _x23 _x36 h13 _x29 _x37
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h16 : ¬ p false 0 3 := fun t => c19003 h h0 t h15 _x17 _x13
  have h17 : ¬ p false 1 3 := fun t => c18938 h _x13 h2 t h15 _x17
  have h18 : ¬ p false 0 6 := fun t => c590 h t h15 _x9 h0 _x17 h4
  exact c19300 h h6 h5 h12 h16 h9 h18 h17 h7 _x23
theorem c20370 (_x13 : p false 2 4) (_x9 : p false 1 4) (_x36 : p true 2 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c20367 h t _x36 _x29 _x23 _x37)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c11192 h _x13 t _x29)
  have h7 : ¬ p false 3 5 := fun t => c20369 h t _x13 _x9 _x36 _x29 _x23 _x37
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h7 t _x29)
  have h10 : ¬ p false 2 3 := fun t => c5792 h t _x29 h8 _x23
  have h11 : ¬ p false 4 6 := fun t => c18928 h h0 t h9 _x13 h3
  have h12 : ¬ p false 2 6 := fun t => c492 h h9 h3 h0 _x9 _x13 t
  have h13 : ¬ p false 3 4 := fun t => c612 h h9 h3 h0 _x9 t h5
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h15 : ¬ p true 4 5 := fun t => c627 h h6 _x23 h1 h8 t h14
  have h16 : ¬ p true 0 1 := fun t => c161 h _x23 t _x29 _x37 h14 _x36
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h19 : ¬ p false 5 6 := fun t => c18949 h h9 t h18 h17 _x13
  have h20 : ¬ p false 1 6 := fun t => c18930 h h9 _x13 t h17 h3
  have h21 : ¬ p false 1 3 := fun t => c618 h h9 h3 h17 _x9 t h5
  exact c1712 h h21 h10 h13 h7 h20 h12 h11 h19
theorem c20371 (_x32 : p true 1 6) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 0 6 := fun t => c215 h t _x23 _x34 _x37 _x29 _x32
  have h1 : ¬ p true 4 5 := fun t => c815 h _x32 _x29 _x38 t _x34 _x36
  exact c11779 h h1 h0 _x29
theorem c20372 (_x27 : ¬ p true 0 6) (_x1 : p false 0 1) (_x34 : p true 2 4) (_x9 : p false 1 4) (_x36 : p true 2 6) (_x29 : p true 1 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c19634 h _x27 t _x29 h5 _x1 _x34 _x36 _x9 _x37)
  exact c590 h h3 h6 _x9 h0 h4 h2
theorem c20373 (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x30 : ¬ p true 1 4) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 4 5 := fun t => c627 h _x27 _x23 _x33 _x38 t _x41
  have h2 : ¬ p true 2 5 := fun t => c647 h _x27 _x23 t _x38 _x37 _x41
  have h3 : ¬ p true 1 2 := fun t => c191 h _x27 _x23 t _x29 _x37 _x41
  exact c1349 h _x22 h3 _x30 _x32 h0 h2 h1 _x42
theorem c20374 (_x1 : p false 0 1) (_x38 : p true 3 5) (_x30 : ¬ p true 1 4) (_x36 : p true 2 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p false 2 4 := fun t => c20370 h t h1 _x36 _x29 _x23 _x37
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : ¬ p true 1 6 := fun t => c20371 h t _x38 h3 _x36 _x29 _x23 _x37
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c20367 h t _x36 _x29 _x23 _x37)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c20372 h t _x1 h3 h1 _x36 _x29 _x37)
  have h11 : ¬ p true 0 1 := fun t => c159 h h10 t _x29 _x37 h3 _x36
  have h12 : ¬ p true 5 6 := fun t => c635 h h10 _x23 h3 _x37 _x38 t
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c516 h h7 _x1 h1 t h9 h13
  have h15 : ¬ p true 4 6 := fun t => c20373 h t h12 h11 h10 h4 _x38 _x30 h5 _x29 _x23 _x37
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : ¬ p false 0 2 := fun t => c18916 h h1 h7 h16 h13 t
  have h18 : ¬ p false 0 3 := fun t => c582 h h7 t h9 h16 h1 h0
  have h19 : ¬ p false 3 5 := fun t => c522 h h7 _x1 h1 h16 h9 t
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h19 t _x29)
  have h22 : ¬ p false 2 5 := fun t => c19097 h h0 _x29 h16 h19 t h7
  have h23 : ¬ p true 4 5 := fun t => c695 h h10 h20 _x38 t h3 _x36
  have h24 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h23)
  have h25 : ¬ p false 2 6 := fun t => c18907 h h16 t h7 h24 _x1
  have h26 : ¬ p false 1 3 := fun t => c618 h h21 h7 h24 h1 t h9
  exact c1421 h h17 h2 h22 h25 h18 h26 h14 h19
theorem c20375 (_x38 : p true 3 5) (_x30 : ¬ p true 1 4) (_x36 : p true 2 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p false 2 4 := fun t => c20370 h t h0 _x36 _x29 _x23 _x37
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  have h3 : ¬ p false 0 1 := fun t => c20374 h t _x38 _x30 _x36 _x29 _x23 _x37
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h5 : ¬ p true 4 5 := fun t => c45 h _x23 h4 _x29 _x38 t h2
  have h6 : ¬ p true 0 6 := fun t => c159 h t h4 _x29 _x37 h2 _x36
  exact c11779 h h5 h6 _x29
theorem c20376 (_x27 : ¬ p true 0 6) (_x9 : p false 1 4) (_x36 : p true 2 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 4 := fun t => c20370 h t _x9 _x36 _x29 _x23 _x37
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h8 : ¬ p false 0 1 := fun t => c20372 h _x27 t h2 _x9 _x36 _x29 _x37
  have h9 : ¬ p false 4 6 := fun t => c582 h h4 h7 h6 t _x9 h0
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  exact c161 h _x23 h10 _x29 _x37 h11 _x36
theorem c20377 (_x3 : p false 0 3) (_x28 : ¬ p true 1 2) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x22 : ¬ p true 0 1) (_x32 : ¬ p true 1 6) (_x27 : p true 0 6) (_x30 : ¬ p true 1 4) (_x33 : p true 2 3) (_x36 : p true 2 6) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 2 5 := fun t => c18888 h h6 _x3 t _x5 h3
  have h8 : ¬ p false 4 5 := fun t => c578 h _x5 _x3 h6 h3 h4 t
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h11 : ¬ p false 3 4 := fun t => c18149 h _x33 _x32 _x30 _x28 _x27 _x22 _x23 h5 h0 h9 t _x36 h10
  have h12 : ¬ p true 5 6 := fun t => c715 h _x27 h1 _x37 _x33 h9 t
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c1468 h _x2 t h7 _x15 _x4 h11 h8 _x20)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  exact c18897 h h6 h14 h2 h13 _x5
theorem c20378 (_x30 : ¬ p true 1 4) (_x36 : p true 2 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c20367 h t _x36 _x29 _x23 _x37)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p false 2 4 := fun t => c20370 h t h5 _x36 _x29 _x23 _x37
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : ¬ p true 3 5 := fun t => c20375 h t _x30 _x36 _x29 _x23 _x37
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c20376 h t h5 _x36 _x29 _x23 _x37)
  have h11 : ¬ p true 1 6 := fun t => c215 h h10 _x23 h7 _x37 _x29 t
  have h12 : ¬ p true 0 1 := fun t => c159 h h10 t _x29 _x37 h7 _x36
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h15 : ¬ p false 0 2 := fun t => c18937 h h9 h4 t h13 h2
  have h16 : ¬ p false 0 4 := fun t => c592 h h2 t h5 h13 h4 h9
  have h17 : ¬ p false 2 6 := fun t => c18908 h h4 t h9 h2 h14
  have h18 : ¬ p false 4 6 := fun t => c522 h h2 h14 h5 t h4 h9
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h20 : ¬ p true 1 2 := fun t => c259 h h10 h19 _x37 _x29 t _x36
  have h21 : ¬ p false 0 3 := fun t => c20377 h t h20 h18 h17 h16 h15 h12 h11 h10 _x30 h0 _x36 h2 _x23 _x37
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h21 t)
  have h23 : ¬ p true 5 6 := fun t => c19550 h t h11 h19 h0 h20 h10 h1 h22 h12 h7 _x36 _x30 _x37
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c1350 h h12 h20 _x30 h11 h1 t h8 h23)
  have h25 : p true 4 5 := Classical.byContradiction (fun t => c1348 h h12 h20 _x30 h11 h1 h8 t h23)
  exact c687 h h10 h22 _x37 h25 h24 _x36
theorem c20379 (_x27 : p true 0 6) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x36 : p true 2 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p true 0 4 := fun t => c253 h _x27 t _x30 _x29 _x33 _x36
  have h4 : ¬ p true 4 6 := fun t => c203 h _x27 _x23 _x33 _x29 _x30 t
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h3 t)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h8 : ¬ p false 3 5 := fun t => c528 h h5 h6 h0 t _x18 h7
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h8 t _x29)
  have h10 : ¬ p false 2 4 := fun t => c18928 h h0 h7 h9 t h2
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c13058 h t h10 _x29 h8)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c18613 h t _x30 _x36 _x29 h11)
  exact c582 h h2 h13 _x18 h7 h12 h0
theorem c20380 (_x20 : p false 4 6) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x1 : p false 0 1) (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x2 : ¬ p false 0 2) (_x9 : ¬ p false 1 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h5 : ¬ p false 2 6 := fun t => c19016 h h0 h3 h2 h4 t
  have h6 : ¬ p false 3 4 := fun t => c536 h h4 _x1 h0 _x21 _x20 t
  have h7 : ¬ p false 0 4 := fun t => c11973 h _x20 h0 t _x1 h1 _x27 _x29
  have h8 : ¬ p false 4 5 := fun t => c544 h h4 _x1 _x11 _x20 t h2
  exact c1471 h _x2 _x12 _x14 h5 h7 _x9 h6 h8
theorem c20381 (_x4 : ¬ p false 0 4) (_x20 : ¬ p false 4 6) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x1 : p false 0 1) (_x15 : ¬ p false 2 6) (_x12 : ¬ p false 2 3) (_x2 : ¬ p false 0 2) (_x9 : ¬ p false 1 4) (_x5 : p false 0 5) (_x18 : p false 3 6) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c1469 h _x2 _x12 _x14 _x15 _x4 _x9 t _x20)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c1470 h _x2 _x12 _x14 _x15 _x4 _x9 t _x20)
  exact c538 h _x5 _x1 _x11 _x18 h1 h0
theorem c20382 (_x1 : p false 0 1) (_x21 : p false 5 6) (_x9 : ¬ p false 1 4) (_x27 : ¬ p true 0 6) (_x36 : p true 2 6) (_x29 : p true 1 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h4 : ¬ p false 2 6 := fun t => c19016 h h0 h2 h1 h3 t
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p false 2 3 := fun t => c18918 h h0 h2 h6 h8 t
  have h10 : ¬ p false 0 2 := fun t => c19013 h h0 h2 h8 h1 t
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h12 : ¬ p false 2 5 := fun t => c19015 h h2 h8 t h1 _x1
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h14 : ¬ p true 1 6 := fun t => c807 h t _x29 _x37 h11 h13 _x36
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : ¬ p false 4 6 := fun t => c20380 h t h15 h12 _x1 _x21 h9 h10 _x9 _x27 _x29
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c20381 h t h16 h15 h12 _x1 h4 h9 h10 _x9 h6 h8)
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c16337 h h1 h9 t h8 h16 h2 h15 h0 h4 h12 h17)
  exact c540 h h17 _x1 h15 h8 h1 h18
theorem c20383 (_x36 : p true 2 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c20367 h t _x36 _x29 _x23 _x37)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c20378 h t _x36 _x29 _x23 _x37)
  have h5 : ¬ p true 0 6 := fun t => c20379 h t h4 h3 _x36 _x29 _x23 h2
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h5 _x29)
  have h7 : ¬ p false 1 4 := fun t => c20376 h h5 t _x36 _x29 _x23 _x37
  have h8 : ¬ p true 5 6 := fun t => c801 h h4 _x29 h3 _x36 t h6
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p false 0 1 := fun t => c20382 h t h9 h7 h5 _x36 _x29 _x37
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h10)
  have h13 : ¬ p true 3 5 := fun t => c57 h _x23 h11 h4 h6 t h3
  have h14 : ¬ p true 4 6 := fun t => c161 h _x23 h11 _x29 _x37 t _x36
  have h15 : ¬ p true 1 6 := fun t => c219 h h12 _x23 _x36 t _x29 _x37
  exact c10719 h h0 h13 h15 _x23 _x37 h1 h14 h11 h5 _x29
theorem c20384 (_x33 : p true 2 3) (_x32 : ¬ p true 1 6) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p true 2 6 := fun t => c20383 h t _x29 _x23 _x37
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : ¬ p false 0 3 := fun t => c18923 h h0 h5 t h3 h7
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c11931 h h8 t _x29)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h11 : ¬ p true 4 6 := fun t => c203 h h9 _x23 _x33 _x29 _x30 t
  have h12 : ¬ p true 2 5 := fun t => c15933 h t h10 _x32 _x23 _x30 h4 h6 _x37 h11 _x22 _x29
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c15934 h t h12 _x32 _x23 h4 h6 _x37 h11 _x33 _x22 h2)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c1902 h h2 h1 h12 t _x32 h6 h4 h11)
  exact c57 h _x23 _x22 _x30 h14 h13 _x33
theorem c20385 (_x21 : p false 5 6) (_x12 : p false 2 3) (_x11 : p false 1 6) (_x30 : p true 1 4) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 5 := fun t => c5792 h _x12 _x29 t _x23
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 0 3 := fun t => c18923 h h0 _x18 t h4 _x15
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p false 4 5 := fun t => c19079 h h0 _x18 _x1 t h5 _x21 _x12 h2 _x11
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : ¬ p true 2 5 := fun t => c105 h h6 _x23 t h8 _x30 _x29
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c19112 h h0 _x18 h10 _x21 h2 t _x11 _x12)
  have h12 : ¬ p false 4 6 := fun t => c854 h _x11 h0 h2 _x12 h11 t
  have h13 : ¬ p false 3 4 := fun t => c856 h _x11 h0 h2 t h11 _x15
  exact c17312 h _x18 h13 h0 h11 _x12 h5 _x11 h2 h7 h10 h12 _x1
theorem c20386 (_x32 : ¬ p true 1 6) (_x9 : ¬ p false 1 4) (_x1 : ¬ p false 0 1) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p true 2 6 := fun t => c20383 h t _x29 _x23 _x37
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : ¬ p false 0 3 := fun t => c18923 h h0 h6 t h4 h8
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c11931 h h9 t _x29)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h12 : ¬ p true 2 3 := fun t => c20384 h t _x32 h1 h2 _x29 _x23 _x37
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p true 3 5 := fun t => c5792 h h13 _x29 t _x23
  have h15 : ¬ p false 0 6 := fun t => c18918 h h0 t h4 h6 h13
  have h16 : ¬ p false 0 2 := fun t => c328 h h4 t h13 h6 h11 h0
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h18 : ¬ p false 5 6 := fun t => c20385 h t h13 h11 h1 _x1 h8 _x29 _x23 h6
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h20 : ¬ p true 4 5 := fun t => c503 h h10 h2 _x29 _x37 t h19
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h20)
  have h22 : ¬ p false 2 4 := fun t => c858 h h11 h0 h21 t h13 h6
  have h23 : ¬ p false 4 6 := fun t => c19023 h t h13 h21 h17 h11
  have h24 : ¬ p false 3 4 := fun t => c860 h h11 h0 h21 t h13 h8
  exact c1030 h _x1 h16 h9 h15 _x9 h22 h24 h23
theorem c20387 (_x9 : ¬ p false 1 4) (_x1 : ¬ p false 0 1) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p true 2 6 := fun t => c20383 h t _x29 _x23 _x37
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : ¬ p false 0 3 := fun t => c18923 h h0 h5 t h3 h7
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c11931 h h8 t _x29)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c20386 h t _x9 _x1 _x29 _x23 _x37)
  have h13 : ¬ p true 2 4 := fun t => c215 h h9 _x23 t _x37 _x29 h12
  have h14 : ¬ p true 2 3 := fun t => c207 h h9 _x23 t _x37 h11 h12
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h17 : ¬ p true 3 5 := fun t => c5792 h h16 _x29 t _x23
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h17)
  have h19 : ¬ p false 4 6 := fun t => c19014 h h0 t h5 h15 h18
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  have h21 : ¬ p true 1 2 := fun t => c191 h h9 _x23 t _x29 _x37 h20
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c1540 h h21 h14 h13 h6 h2 h1 h17 t)
  exact c16787 h h22 h10 h17 h13 h21 h14 _x37 h6 h11 _x29 h9
theorem c20388 (_x13 : p false 2 4) (_x9 : p false 1 4) (_x15 : p false 2 6) (_x29 : p true 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 3 5 := fun t => c832 h h0 _x9 _x13 _x15 _x18 t
  have h4 : ¬ p false 0 6 := fun t => c492 h t h2 h0 _x9 _x13 _x15
  exact c6727 h h3 h4 _x29
theorem c20389 (_x17 : ¬ p false 3 5) (_x34 : p true 2 4) (_x9 : p false 1 4) (_x22 : p true 0 1) (_x15 : p false 2 6) (_x29 : p true 1 3) (_x23 : p true 0 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : ¬ p true 4 5 := fun t => c45 h _x23 _x22 _x29 h2 t _x34
  have h5 : ¬ p false 4 5 := fun t => c18912 h _x9 h3 _x15 t h1
  exact c19 h h5 h4
theorem c20390 (_x1 : ¬ p false 0 1) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p true 2 6 := fun t => c20383 h t _x29 _x23 _x37
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : ¬ p false 0 3 := fun t => c18923 h h1 h5 t h3 h7
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c11931 h h8 t _x29)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c20387 h t _x1 _x29 _x23 _x37)
  have h12 : ¬ p false 2 4 := fun t => c20388 h t h11 h7 _x29 h5
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h14 : ¬ p true 1 6 := fun t => c215 h h9 _x23 h13 _x37 _x29 t
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c20389 h t h13 h11 h10 h7 _x29 _x23)
  have h17 : ¬ p false 4 5 := fun t => c19022 h h11 h5 h7 t h16
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h19 : ¬ p true 3 5 := fun t => c45 h _x23 h10 _x29 t h18 h13
  have h20 : ¬ p true 5 6 := fun t => c503 h h9 h10 _x29 _x37 h18 t
  have h21 : ¬ p true 2 5 := fun t => c41 h _x23 h10 _x29 _x37 h18 t
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h21)
  have h24 : p true 4 6 := Classical.byContradiction (fun t => c1907 h h2 h0 h21 h19 h14 h6 h4 t)
  have h25 : ¬ p false 2 3 := fun t => c19112 h h1 h5 h23 h22 h16 h12 h15 t
  have h26 : ¬ p true 2 3 := fun t => c155 h h9 h10 _x29 t h13 h24
  exact c12 h h25 h26
theorem c20391 (_x9 : p false 1 4) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 2 6 := fun t => c20383 h t _x29 _x23 _x37
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c20390 h t _x29 _x23 _x37)
  have h9 : ¬ p false 3 5 := fun t => c18908 h h7 h3 t h5 h8
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p false 2 3 := fun t => c5792 h t _x29 h10 _x23
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h9 t _x29)
  have h14 : ¬ p false 0 3 := fun t => c18923 h h0 h7 t h5 h3
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c11931 h h14 t _x29)
  have h16 : ¬ p false 2 4 := fun t => c20388 h t _x9 h3 _x29 h7
  have h17 : ¬ p false 4 5 := fun t => c18912 h _x9 h13 h3 t h5
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h20 : ¬ p true 0 1 := fun t => c20389 h h9 h18 _x9 t h3 _x29 _x23
  have h21 : ¬ p true 5 6 := fun t => c635 h h15 _x23 h18 _x37 h10 t
  have h22 : ¬ p true 4 6 := fun t => c627 h h15 _x23 h12 h10 h19 t
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h24 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h22)
  have h25 : ¬ p false 0 4 := fun t => c18913 h h23 h3 h5 t _x9
  have h26 : ¬ p false 2 5 := fun t => c402 h h5 h8 _x9 h24 h3 t
  have h27 : p true 0 4 := Classical.byContradiction (fun t => c4 h h25 t)
  have h28 : p true 2 5 := Classical.byContradiction (fun t => c14 h h26 t)
  have h29 : ¬ p true 1 2 := fun t => c73 h h27 _x23 t _x29 h10 h19
  have h30 : ¬ p true 1 4 := fun t => c19130 h h19 _x29 h23 h27 h8 h3 t _x23 h28
  exact c1397 h h20 h29 h30 h1 h2 h6 h22 h21
theorem c20392 (_x29 : p true 1 3) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p true 2 6 := fun t => c20383 h t _x29 _x23 _x37
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c18923 h h0 h2 t h4 h6
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c11931 h h7 t _x29)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c20390 h t _x29 _x23 _x37)
  have h10 : ¬ p false 3 5 := fun t => c18908 h h2 h6 t h4 h9
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h10 t _x29)
  have h13 : ¬ p false 2 3 := fun t => c5792 h t _x29 h11 _x23
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p false 1 4 := fun t => c20391 h t _x29 _x23 _x37
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13058 h h15 t _x29 h10)
  have h18 : ¬ p true 4 6 := fun t => c203 h h8 _x23 h14 _x29 h16 t
  have h19 : ¬ p false 4 6 := fun t => c18928 h h0 t h12 h17 h4
  exact c20 h h19 h18
theorem c20393 (_x27 : p true 0 6) (_x33 : p true 2 3) (_x36 : ¬ p true 2 6) (_x13 : p false 2 4) (_x38 : p true 3 5) (_x30 : p true 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : ¬ p false 4 5 := fun t => c818 h h0 h5 h3 h6 _x13 t
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : ¬ p true 0 1 := fun t => c57 h _x23 t _x30 h8 _x38 _x33
  have h10 : ¬ p true 4 6 := fun t => c627 h _x27 _x23 _x33 _x38 h8 t
  have h11 : ¬ p true 5 6 := fun t => c623 h _x27 _x23 _x33 _x37 h8 t
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c1402 h h9 t h4 h1 _x36 h2 h10 h11)
  have h14 : ¬ p false 0 3 := fun t => c19027 h h12 h3 _x1 t _x13
  have h15 : ¬ p true 0 3 := fun t => c77 h t _x23 h13 _x30 h8 _x38
  exact c3 h h14 h15
theorem c20394 (_x41 : ¬ p true 4 6) (_x27 : ¬ p true 0 6) (_x22 : ¬ p true 0 1) (_x36 : ¬ p true 2 6) (_x13 : p false 2 4) (_x38 : p true 3 5) (_x30 : p true 1 4) (_x1 : p false 0 1) (_x29 : ¬ p true 1 3) (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p false 4 5 := fun t => c818 h h0 h3 h2 h4 _x13 t
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c1406 h _x22 t _x29 h1 _x27 _x36 _x39 _x41)
  have h9 : ¬ p false 0 3 := fun t => c19027 h h7 h2 _x1 t _x13
  have h10 : ¬ p true 0 3 := fun t => c77 h t _x23 h8 _x30 h6 _x38
  exact c3 h h9 h10
theorem c20395 (_x33 : p true 2 3) (_x36 : ¬ p true 2 6) (_x13 : p false 2 4) (_x38 : p true 3 5) (_x30 : p true 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : ¬ p false 4 5 := fun t => c818 h h1 h5 h3 h6 _x13 t
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : ¬ p false 0 4 := fun t => c162 h t _x1 h5 h3 h6 _x13
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p true 0 1 := fun t => c57 h _x23 t _x30 h8 _x38 _x33
  have h12 : ¬ p true 0 6 := fun t => c20393 h t _x33 _x36 _x13 _x38 _x30 _x1 _x23 _x37
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20394 h t h12 h11 _x36 _x13 _x38 _x30 _x1 h4 _x23 h2)
  have h14 : ¬ p true 5 6 := fun t => c629 h h10 _x23 _x33 _x38 t h13
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c1405 h h11 t h4 h0 h12 _x36 h2 h14)
  have h16 : ¬ p true 0 3 := fun t => c77 h t _x23 h15 _x30 h8 _x38
  have h17 : ¬ p true 0 5 := fun t => c131 h t h10 _x30 h15 _x33 _x38
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  exact c18923 h h1 h3 h18 h19 h6
theorem c20396 (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x13 : p false 2 4) (_x17 : ¬ p false 3 5) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p true 2 3 := fun t => c20395 h t _x36 _x13 h3 h2 _x1 _x23 _x37
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h11 : ¬ p false 0 4 := fun t => c162 h t _x1 h9 h7 h10 _x13
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : ¬ p false 3 4 := fun t => c158 h h12 _x1 h9 t _x13 h10
  have h14 : ¬ p false 0 5 := fun t => c18918 h h0 h12 t h7 h5
  have h15 : ¬ p false 2 5 := fun t => c286 h h12 _x1 h0 t h5 h7
  have h16 : ¬ p false 4 6 := fun t => c154 h h12 _x1 h9 h5 _x13 t
  have h17 : ¬ p true 1 2 := fun t => c12612 h h10 _x37 h2 h5 _x23 h0 _x1 t h9 h12
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c1773 h h11 _x9 h13 h16 h14 h15 _x17 t)
  have h21 : ¬ p true 0 1 := fun t => c53 h _x23 t h2 _x37 h3 h18
  have h22 : ¬ p false 0 3 := fun t => c294 h t _x1 h0 h20 h10 h5
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c1405 h h21 h17 h8 h1 _x27 _x36 h6 t)
  have h24 : p true 0 3 := Classical.byContradiction (fun t => c3 h h22 t)
  exact c657 h h24 _x23 h18 h23 h19 _x37
theorem c20397 (_x35 : ¬ p true 2 5) (_x27 : p true 0 6) (_x36 : ¬ p true 2 6) (_x13 : p false 2 4) (_x38 : p true 3 5) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : ¬ p true 2 3 := fun t => c20395 h t _x36 _x13 _x38 h2 _x1 _x23 _x37
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : ¬ p false 4 5 := fun t => c818 h h0 h8 h6 h9 _x13 t
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h12 : ¬ p false 0 5 := fun t => c282 h t _x1 h8 h6 h9 h11
  have h13 : ¬ p false 0 3 := fun t => c288 h t _x1 h0 h11 h9 h6
  have h14 : ¬ p false 4 6 := fun t => c822 h h0 h8 h6 t _x13 h11
  have h15 : ¬ p false 0 6 := fun t => c286 h t _x1 h0 h11 h4 h6
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h17 : ¬ p true 1 6 := fun t => c617 h _x27 h16 _x38 _x37 h2 t
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h19 : ¬ p false 3 4 := fun t => c852 h h18 h0 h11 _x13 t h6
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c1013 h t h13 h12 h15 _x9 h19 h10 h14)
  have h21 : ¬ p false 5 6 := fun t => c296 h h20 _x1 h0 t h6 h4
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  have h23 : ¬ p true 2 4 := fun t => c635 h _x27 _x23 t _x37 _x38 h22
  have h24 : ¬ p true 0 1 := fun t => c515 h _x27 t h2 _x37 _x38 h22
  exact c1197 h h24 h7 h1 h17 h3 h23 _x35 _x36
theorem c20398 (_x36 : ¬ p true 2 6) (_x13 : p false 2 4) (_x17 : ¬ p false 3 5) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : ¬ p false 0 4 := fun t => c162 h t _x1 h4 h6 h7 _x13
  have h9 : ¬ p false 4 5 := fun t => c818 h h0 h4 h6 h7 _x13 t
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : ¬ p true 2 3 := fun t => c20395 h t _x36 _x13 h1 h2 _x1 _x23 _x37
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c20396 h t _x36 _x13 _x17 _x9 _x1 _x23 _x37)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c20397 h t h13 _x36 _x13 h1 _x9 _x1 _x23 _x37)
  have h15 : ¬ p true 1 6 := fun t => c455 h h13 _x23 h14 h10 h2 t
  have h16 : ¬ p true 4 6 := fun t => c647 h h13 _x23 h14 h1 _x37 t
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h19 : ¬ p false 0 3 := fun t => c186 h t _x1 h17 h18 _x13 h12
  have h20 : ¬ p false 0 2 := fun t => c164 h t _x1 h4 h6 h18 _x13
  have h21 : ¬ p false 2 5 := fun t => c822 h h0 h4 h6 h18 _x13 t
  have h22 : ¬ p false 0 6 := fun t => c154 h t _x1 h4 h12 _x13 h18
  have h23 : ¬ p false 5 6 := fun t => c792 h h0 h4 h12 _x13 h18 t
  exact c1062 h h20 h19 h8 h22 h21 _x17 h9 h23
theorem c20399 (_x20 : p false 4 6) (_x27 : p true 0 6) (_x36 : p true 2 6) (_x13 : p false 2 4) (_x38 : p true 3 5) (_x30 : p true 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p false 2 5 := fun t => c822 h h0 h3 h5 _x20 _x13 t
  have h7 : ¬ p false 0 3 := fun t => c19027 h _x20 h5 _x1 t _x13
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h10 : ¬ p true 1 6 := fun t => c839 h t _x30 _x37 _x38 h8 _x36
  have h11 : ¬ p true 0 4 := fun t => c719 h _x27 t _x37 _x38 h8 _x36
  have h12 : ¬ p true 4 5 := fun t => c687 h _x27 h9 _x37 t h8 _x36
  have h13 : ¬ p true 1 2 := fun t => c243 h _x27 h9 _x37 _x30 t _x36
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  exact c16279 h h1 _x23 h9 h12 h10 _x38 _x13 _x27 h14 h13 h2 _x36 h8 h11
theorem c20400 (_x3 : ¬ p false 0 3) (_x16 : ¬ p false 3 4) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x36 : p true 2 6) (_x13 : p false 2 4) (_x38 : p true 3 5) (_x30 : p true 1 4) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : ¬ p true 0 5 := fun t => c663 h t _x23 _x36 h1 _x37 _x38
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p true 2 5 := fun t => c647 h _x27 _x23 t _x38 _x37 h1
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h10 : ¬ p false 0 6 := fun t => c18915 h h5 t h9 h7 h3
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h12 : ¬ p true 1 6 := fun t => c221 h h11 _x23 _x36 t _x30 _x37
  have h13 : ¬ p true 4 5 := fun t => c16831 h _x36 _x23 t h5 h11 h7 _x38 _x27 h0 h9
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  exact c17018 h _x13 h14 _x16 _x20 h5 h10 _x3 h15 h0 _x15 h7
theorem c20401 (_x27 : p true 0 6) (_x36 : p true 2 6) (_x13 : p false 2 4) (_x38 : p true 3 5) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p false 4 6 := fun t => c20399 h t _x27 _x36 _x13 _x38 h1 _x1 _x23 _x37
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : ¬ p true 0 5 := fun t => c663 h t _x23 _x36 h7 _x37 _x38
  have h9 : ¬ p true 2 5 := fun t => c647 h _x27 _x23 t _x38 _x37 h7
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h12 : ¬ p false 2 6 := fun t => c282 h h10 _x1 h3 h5 t h11
  have h13 : ¬ p false 0 6 := fun t => c18915 h h5 t h11 h3 h10
  have h14 : ¬ p false 3 4 := fun t => c38 h h10 _x1 h3 t _x13 h11
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c20400 h t h14 h12 h6 _x27 _x36 _x13 _x38 h1 _x23 _x37)
  have h16 : ¬ p false 4 5 := fun t => c18921 h h15 _x13 h3 t h10
  have h17 : ¬ p false 0 4 := fun t => c112 h t h15 h3 h0 h11 _x13
  have h18 : ¬ p false 1 6 := fun t => c18888 h h5 h15 h11 h10 t
  have h19 : ¬ p false 5 6 := fun t => c18984 h h5 t h11 h15 _x1
  exact c1825 h h17 _x9 h14 h16 h13 h18 h12 h19
theorem c20402 (_x3 : p false 0 3) (_x6 : p false 0 6) (_x36 : p true 2 6) (_x13 : p false 2 4) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p false 0 4 := fun t => c18965 h h4 _x6 t h2 _x13
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : ¬ p true 5 6 := fun t => c667 h h6 _x23 _x36 t _x38 _x37
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p false 4 5 := fun t => c18949 h _x6 h8 _x1 t _x13
  have h10 : ¬ p false 3 4 := fun t => c18958 h t _x6 _x1 _x13 h4
  have h11 : ¬ p false 4 6 := fun t => c19027 h t h4 _x1 _x3 _x13
  have h12 : ¬ p false 2 5 := fun t => c18974 h h8 _x6 t h2 _x3
  have h13 : ¬ p false 2 3 := fun t => c18977 h h0 h8 _x6 _x3 t
  have h14 : ¬ p false 0 2 := fun t => c18982 h h0 _x3 h4 h8 t
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c1468 h h14 h13 h12 t h5 h10 h9 h11)
  have h17 : ¬ p true 0 5 := fun t => c663 h t _x23 _x36 h15 _x37 _x38
  have h18 : ¬ p false 0 5 := fun t => c18923 h h0 h4 _x3 t h16
  exact c5 h h18 h17
theorem c20403 (_x13 : p false 2 4) (_x17 : ¬ p false 3 5) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c20398 h t _x13 _x17 _x9 _x1 _x23 _x37)
  have h9 : ¬ p true 0 6 := fun t => c20401 h t h8 _x13 h2 _x9 _x1 _x23 _x37
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c18965 h h7 h10 t h5 _x13
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c667 h h12 _x23 h8 t h2 _x37
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p false 4 5 := fun t => c18949 h h10 h14 _x1 t _x13
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h17 : ¬ p false 0 3 := fun t => c20402 h t h10 h8 _x13 h2 _x1 _x23 _x37
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h19 : ¬ p true 4 6 := fun t => c665 h h18 _x23 h8 t h16 h2
  have h20 : ¬ p true 1 2 := fun t => c77 h h18 _x23 t h3 h16 h2
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h19)
  have h22 : p true 0 1 := Classical.byContradiction (fun t => c1403 h t h20 h4 h0 h9 h6 h19 h13)
  have h23 : ¬ p false 2 5 := fun t => c822 h h1 h5 h7 h21 _x13 t
  have h24 : ¬ p true 2 5 := fun t => c53 h _x23 h22 h3 _x37 h2 t
  exact c14 h h23 h24
theorem c20404 (_x40 : p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x30 : p true 1 4) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : ¬ p true 5 6 := fun t => c669 h _x24 _x23 _x36 t _x40 _x37
  have h4 : ¬ p true 4 6 := fun t => c665 h _x24 _x23 _x36 t _x40 _x38
  have h5 : ¬ p true 1 2 := fun t => c77 h _x24 _x23 t _x30 _x40 _x38
  exact c1403 h _x22 h5 h1 h0 _x27 h2 h4 h3
theorem c20405 (_x22 : ¬ p true 0 1) (_x20 : p false 4 6) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x30 : p true 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p true 4 5 := fun t => c20404 h t _x22 _x24 _x27 _x36 _x38 _x30 _x23 _x37
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p false 2 3 := fun t => c18954 h h0 _x20 h8 h6 t
  have h10 : ¬ p false 0 5 := fun t => c510 h t _x1 h4 h6 _x20 h8
  have h11 : ¬ p false 0 4 := fun t => c602 h h2 t h8 h0 h4 h6
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h15 : ¬ p true 1 2 := fun t => c75 h h13 _x23 t _x30 _x37 _x38
  have h16 : ¬ p true 5 6 := fun t => c685 h h13 _x24 _x37 _x34 _x36 t
  have h17 : ¬ p true 4 6 := fun t => c727 h h13 h14 t _x36 h12 _x38
  exact c1403 h _x22 h15 h3 h1 _x27 h5 h17 h16
theorem c20406 (_x20 : p false 4 6) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x30 : p true 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c20405 h t _x20 _x24 _x27 _x36 _x34 _x38 _x30 _x1 _x23 _x37)
  have h7 : ¬ p true 2 5 := fun t => c53 h _x23 h6 _x30 _x37 _x38 t
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p false 4 5 := fun t => c18956 h _x20 h5 h3 t h8
  have h10 : ¬ p false 2 3 := fun t => c286 h h1 _x1 h0 h8 t h5
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  exact c57 h _x23 h6 _x30 h11 _x38 h12
theorem c20407 (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x30 : p true 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p false 4 6 := fun t => c20406 h t _x24 _x27 _x36 _x34 _x38 _x30 _x1 _x23 _x37
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : ¬ p true 0 5 := fun t => c663 h t _x23 _x36 h7 _x37 _x38
  have h9 : ¬ p true 4 5 := fun t => c665 h _x24 _x23 _x36 h7 t _x38
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h12 : ¬ p false 2 5 := fun t => c18915 h h5 h1 t h3 h10
  have h13 : ¬ p false 0 4 := fun t => c602 h h1 t h11 h0 h3 h5
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  exact c693 h h15 _x24 _x38 h14 _x36 h7
theorem c20408 (_x19 : p false 4 5) (_x3 : p false 0 3) (_x6 : p false 0 6) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p false 4 6 := fun t => c554 h _x6 _x3 h2 h0 _x19 t
  have h6 : ¬ p false 3 4 := fun t => c530 h _x6 _x1 h0 _x19 t h4
  have h7 : ¬ p false 0 4 := fun t => c602 h _x6 t _x19 h0 h2 h4
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h10 : ¬ p true 0 5 := fun t => c663 h t _x23 _x36 h8 _x37 _x38
  have h11 : ¬ p true 5 6 := fun t => c667 h h9 _x23 _x36 t _x38 _x37
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h14 : ¬ p false 2 3 := fun t => c18918 h h0 _x6 h12 h4 t
  have h15 : ¬ p false 2 5 := fun t => c18915 h h4 _x6 t h2 h12
  have h16 : ¬ p false 0 2 := fun t => c18917 h h12 h4 t h2 h13
  have h17 : ¬ p false 2 6 := fun t => c18923 h h0 h4 _x3 h12 t
  exact c1470 h h16 h14 h15 h17 h7 _x9 h6 h5
theorem c20409 (_x20 : ¬ p false 4 6) (_x3 : p false 0 3) (_x6 : p false 0 6) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 4 5 := fun t => c20408 h t _x3 _x6 _x36 _x38 _x9 _x1 _x23 _x37
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : ¬ p true 0 5 := fun t => c663 h t _x23 _x36 h8 _x37 _x38
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 2 3 := fun t => c18918 h h0 _x6 h10 h7 t
  have h12 : ¬ p false 2 5 := fun t => c18915 h h7 _x6 t h5 h10
  have h13 : ¬ p false 2 6 := fun t => c18923 h h0 h7 _x3 h10 t
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h15 : ¬ p false 0 2 := fun t => c4960 h _x38 _x20 h12 h13 _x3 t _x1
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c1467 h h15 h11 h12 h13 _x9 t h1 _x20)
  have h17 : ¬ p true 1 6 := fun t => c845 h t h3 h2 _x38 h14 _x36
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c1469 h h15 h11 h12 h13 t _x9 h1 _x20)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  exact c600 h h10 h18 h16 h7 h19 h0
theorem c20410 (_x5 : p false 0 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x6 : p false 0 6) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x9 : ¬ p false 1 4) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p false 0 4 := fun t => c608 h _x5 t _x20 h4 h2 h0
  have h6 : ¬ p false 2 3 := fun t => c18918 h h0 _x6 _x5 h4 t
  have h7 : ¬ p false 2 6 := fun t => c18923 h h0 h4 _x3 _x5 t
  have h8 : ¬ p false 3 4 := fun t => c610 h _x6 _x5 h0 h2 t _x20
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c1471 h t h6 _x14 h7 h5 _x9 h8 _x19)
  have h11 : ¬ p true 5 6 := fun t => c667 h h9 _x23 _x36 t _x38 _x37
  have h12 : ¬ p false 5 6 := fun t => c18982 h h0 _x3 h4 t h10
  exact c21 h h12 h11
theorem c20411 (_x14 : ¬ p false 2 5) (_x27 : ¬ p true 0 6) (_x36 : p true 2 6) (_x17 : ¬ p false 3 5) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : ¬ p false 2 4 := fun t => c20403 h t _x17 _x9 _x1 _x23 _x37
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : ¬ p true 0 3 := fun t => c20407 h t _x27 _x36 h6 h2 h4 _x1 _x23 _x37
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20409 h t h8 h3 _x36 h2 _x9 _x1 _x23 _x37)
  have h10 : ¬ p false 4 5 := fun t => c20408 h t h8 h3 _x36 h2 _x9 _x1 _x23 _x37
  have h11 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h11)
  have h13 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h16 : ¬ p true 0 1 := fun t => c53 h _x23 t h4 _x37 h2 h15
  have h17 : ¬ p false 0 5 := fun t => c20410 h t _x14 h9 h10 h8 h3 _x36 h2 _x9 _x23 _x37
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h19 : ¬ p true 1 2 := fun t => c75 h h18 _x23 t h4 _x37 h2
  have h20 : ¬ p true 4 6 := fun t => c663 h h18 _x23 _x36 t _x37 h2
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c1403 h h16 h19 h11 h0 _x27 h13 h20 t)
  have h22 : ¬ p true 0 4 := fun t => c667 h t _x23 _x36 h21 h2 _x37
  have h23 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h22)
  have h24 : ¬ p false 0 2 := fun t => c17407 h h22 h8 t
  have h25 : ¬ p false 5 6 := fun t => c556 h h23 h8 h12 h1 t h9
  have h26 : ¬ p false 2 3 := fun t => c19002 h h9 h14 t _x1 h23
  have h27 : ¬ p false 2 6 := fun t => c19009 h h9 h8 t h23 h12
  exact c1518 h h24 h26 h5 h27 h17 _x17 h10 h25
theorem c20412 (_x27 : ¬ p true 0 6) (_x36 : p true 2 6) (_x17 : ¬ p false 3 5) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 4 := fun t => c20403 h t _x17 _x9 _x1 _x23 _x37
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p true 0 3 := fun t => c20407 h t _x27 _x36 h2 h3 h4 _x1 _x23 _x37
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : ¬ p false 4 5 := fun t => c20408 h t h11 h9 _x36 h3 _x9 _x1 _x23 _x37
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c20411 h t _x27 _x36 _x17 _x9 _x1 _x23 _x37)
  have h14 : ¬ p false 2 6 := fun t => c288 h h11 _x1 h0 h13 t h8
  have h15 : ¬ p false 0 5 := fun t => c18915 h h8 h9 h13 h6 t
  have h16 : ¬ p false 2 3 := fun t => c286 h h9 _x1 h0 h13 t h8
  have h17 : ¬ p false 0 2 := fun t => c330 h h9 t h13 h0 h6 h8
  have h18 : ¬ p false 5 6 := fun t => c18984 h h8 t h13 h11 _x1
  exact c1518 h h17 h16 h1 h14 h15 _x17 h12 h18
theorem c20413 (_x35 : p true 2 5) (_x5 : p false 0 5) (_x27 : p true 0 6) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p true 0 4 := fun t => c719 h _x27 t _x37 _x38 _x35 _x36
  have h6 : ¬ p true 4 6 := fun t => c647 h _x27 _x23 _x35 _x38 _x37 t
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  exact c608 h _x5 h7 h8 h4 h2 h0
theorem c20414 (_x36 : p true 2 6) (_x17 : ¬ p false 3 5) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 4 := fun t => c20403 h t _x17 _x9 _x1 _x23 _x37
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c20412 h t _x36 _x17 _x9 _x1 _x23 _x37)
  have h10 : ¬ p true 5 6 := fun t => c635 h h9 _x23 h2 _x37 h3 t
  have h11 : ¬ p true 0 5 := fun t => c737 h h9 t h3 _x37 h2 _x36
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h14 : ¬ p false 2 3 := fun t => c18897 h h8 h12 _x1 t h13
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h16 : ¬ p true 0 1 := fun t => c171 h h9 t h4 _x37 h15 _x36
  have h17 : ¬ p true 1 6 := fun t => c207 h h9 _x23 h15 _x37 h4 t
  have h18 : ¬ p true 2 5 := fun t => c20413 h t h13 h9 _x36 h3 _x23 _x37
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h20 : ¬ p false 0 3 := fun t => c18984 h h8 h12 h19 t _x1
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h22 : ¬ p true 1 2 := fun t => c243 h h9 h21 _x37 h4 t _x36
  have h23 : ¬ p true 4 5 := fun t => c16831 h _x36 _x23 t h8 h21 h6 h3 h9 h0 h19
  exact c1354 h h16 h22 h5 h17 h11 h18 h23 h10
theorem c20415 (_x33 : p true 2 3) (_x28 : ¬ p true 1 2) (_x26 : p true 0 5) (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) (_x36 : ¬ p true 2 6) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x30 : p true 1 4) (_x29 : ¬ p true 1 3) (_x39 : ¬ p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 0 1 := fun t => c47 h _x26 t _x30 _x34 _x33 _x38
  have h2 : ¬ p true 4 6 := fun t => c735 h _x27 _x26 _x38 _x33 _x34 t
  exact c1402 h h1 _x28 _x29 h0 _x36 _x39 h2 _x42
theorem c20416 (_x14 : p false 2 5) (_x27 : p true 0 6) (_x17 : ¬ p false 3 5) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 2 4 := fun t => c20403 h t _x17 _x9 _x1 _x23 _x37
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : ¬ p true 5 6 := fun t => c635 h _x27 _x23 h3 _x37 h1 t
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p true 2 6 := fun t => c20414 h t _x17 _x9 _x1 _x23 _x37
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c18984 h h12 h5 _x14 t _x1
  have h14 : ¬ p false 0 2 := fun t => c284 h t _x1 h10 h12 h5 _x14
  have h15 : ¬ p false 0 5 := fun t => c282 h t _x1 h10 h12 h7 _x14
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h17 : ¬ p true 1 2 := fun t => c75 h h16 _x23 t h8 _x37 h1
  have h18 : ¬ p true 1 6 := fun t => c617 h _x27 h16 h1 _x37 h8 t
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : ¬ p true 2 3 := fun t => c20415 h t h17 h16 h4 _x27 h6 h3 h1 h8 h9 h11
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h22 : ¬ p false 0 6 := fun t => c286 h t _x1 h0 _x14 h21 h12
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c19098 h h0 h21 h22 t h5 h14 h15 h2 h13 _x9)
  have h24 : ¬ p false 4 6 := fun t => c18954 h h0 t h23 h12 h21
  have h25 : ¬ p false 3 4 := fun t => c18986 h h21 h5 h19 t h23
  exact c1015 h h14 h13 h15 h22 _x9 h2 h25 h24
theorem c20417 (_x27 : p true 0 6) (_x17 : ¬ p false 3 5) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 2 6 := fun t => c20414 h t _x17 _x9 _x1 _x23 _x37
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p false 2 4 := fun t => c20403 h t _x17 _x9 _x1 _x23 _x37
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h9 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p true 5 6 := fun t => c635 h _x27 _x23 h5 _x37 h6 t
  have h12 : ¬ p false 2 5 := fun t => c20416 h t _x27 _x17 _x9 _x1 _x23 _x37
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h14 : ¬ p true 0 1 := fun t => c53 h _x23 t h7 _x37 h6 h13
  have h15 : ¬ p true 4 6 := fun t => c647 h _x27 _x23 h13 h6 _x37 t
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c1402 h h14 t h8 h0 h2 h9 h15 h11)
  have h18 : ¬ p true 0 5 := fun t => c75 h t _x23 h17 h7 _x37 h6
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h20 : ¬ p false 0 4 := fun t => c18909 h h16 h1 h3 h19 t
  have h21 : ¬ p false 0 3 := fun t => c18923 h h1 h10 t h19 h3
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  have h23 : p true 0 3 := Classical.byContradiction (fun t => c3 h h21 t)
  exact c129 h h22 h23 h6 h13 h17 h7
theorem c20418 (_x42 : ¬ p true 5 6) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x35 : p true 2 5) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x30 : p true 1 4) (_x29 : ¬ p true 1 3) (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c1405 h _x22 t _x29 h0 _x27 _x36 _x39 _x42)
  have h4 : ¬ p true 4 5 := fun t => c77 h _x24 _x23 h3 _x30 t _x38
  have h5 : ¬ p true 0 4 := fun t => c129 h t _x24 _x38 _x35 h3 _x30
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  exact c19915 h h5 h2 h6 h1
theorem c20419 (_x5 : p false 0 5) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x30 : p true 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 2 5 := fun t => c282 h _x5 _x1 h4 h6 h2 t
  have h8 : ¬ p false 0 3 := fun t => c18923 h h1 h6 t _x5 h2
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h11 : ¬ p true 0 1 := fun t => c53 h _x23 t _x30 _x37 _x38 h9
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c20418 h t h11 h10 h9 _x27 _x36 _x38 _x30 h3 _x23 h5)
  have h13 : ¬ p true 4 6 := fun t => c657 h h10 _x23 h9 h12 t _x37
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c1406 h h11 t h3 h0 _x27 _x36 h5 h13)
  have h16 : ¬ p false 0 4 := fun t => c18909 h h14 h1 h2 _x5 t
  have h17 : ¬ p true 0 4 := fun t => c129 h t h10 _x38 h9 h15 _x30
  exact c4 h h16 h17
theorem c20420 (_x14 : ¬ p false 2 5) (_x42 : p true 5 6) (_x17 : ¬ p false 3 5) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p true 2 6 := fun t => c20414 h t _x17 _x9 _x1 _x23 _x37
  have h5 : ¬ p true 0 6 := fun t => c20417 h t _x17 _x9 _x1 _x23 _x37
  have h6 : ¬ p false 0 5 := fun t => c20419 h t h5 h4 h2 h3 _x1 _x23 _x37
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p true 1 2 := fun t => c75 h h7 _x23 t h3 _x37 h2
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h11 : ¬ p false 2 4 := fun t => c20403 h t _x17 _x9 _x1 _x23 _x37
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h13)
  have h15 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h18 : ¬ p true 0 1 := fun t => c53 h _x23 t h3 _x37 h2 h17
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c1406 h h18 h8 h13 h0 h5 h4 h15 t)
  have h20 : ¬ p true 0 3 := fun t => c645 h t _x23 h12 h19 _x42 h2
  have h21 : ¬ p true 2 3 := fun t => c625 h h7 _x23 t _x37 h19 _x42
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h21)
  have h24 : ¬ p false 5 6 := fun t => c294 h h22 _x1 h1 t h10 h23
  have h25 : p false 3 4 := Classical.byContradiction (fun t => c18782 h h1 h9 h22 h16 _x14 h10 t h23 h24 _x1 h14)
  have h26 : ¬ p false 4 6 := fun t => c19036 h t h10 _x1 h25 h22
  have h27 : ¬ p false 0 4 := fun t => c18964 h h25 h10 t h9 h14
  exact c17914 h h6 _x1 h24 _x9 h11 h26 h9 h27 h25 _x14 h14 h10
theorem c20421 (_x42 : p true 5 6) (_x17 : ¬ p false 3 5) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p true 2 6 := fun t => c20414 h t _x17 _x9 _x1 _x23 _x37
  have h5 : ¬ p true 0 6 := fun t => c20417 h t _x17 _x9 _x1 _x23 _x37
  have h6 : ¬ p false 0 5 := fun t => c20419 h t h5 h4 h2 h3 _x1 _x23 _x37
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p true 1 2 := fun t => c75 h h7 _x23 t h3 _x37 h2
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h11 : ¬ p false 2 4 := fun t => c20403 h t _x17 _x9 _x1 _x23 _x37
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h13)
  have h15 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c20420 h t _x42 _x17 _x9 _x1 _x23 _x37)
  have h18 : ¬ p false 0 3 := fun t => c350 h h9 t h14 h0 h17 h10
  have h19 : ¬ p false 2 3 := fun t => c286 h h9 _x1 h0 h17 t h16
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h22 : ¬ p true 4 6 := fun t => c645 h h20 _x23 h12 t _x42 h2
  have h23 : ¬ p true 0 1 := fun t => c47 h h7 t h3 h12 h21 h2
  exact c1406 h h23 h8 h13 h1 h5 h4 h15 h22
theorem c20422 (_x17 : ¬ p false 3 5) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p false 2 4 := fun t => c20403 h t _x17 _x9 _x1 _x23 _x37
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : ¬ p true 2 6 := fun t => c20414 h t _x17 _x9 _x1 _x23 _x37
  have h10 : ¬ p true 0 6 := fun t => c20417 h t _x17 _x9 _x1 _x23 _x37
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h12 : ¬ p false 0 5 := fun t => c20419 h t h10 h9 h6 h2 _x1 _x23 _x37
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : ¬ p true 1 2 := fun t => c75 h h13 _x23 t h2 _x37 h6
  have h15 : ¬ p true 5 6 := fun t => c20421 h t _x17 _x9 _x1 _x23 _x37
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1405 h t h14 h3 h0 h10 h9 h4 h15)
  have h17 : ¬ p true 2 5 := fun t => c53 h _x23 h16 h2 _x37 h6 t
  have h18 : ¬ p true 2 3 := fun t => c47 h h13 h16 h2 h8 t h6
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  exact c286 h h11 _x1 h1 h19 h20 h5
theorem c20423 (_x27 : ¬ p true 0 6) (_x38 : p true 3 5) (_x36 : ¬ p true 2 6) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c20422 h t _x9 _x1 _x23 _x37)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 0 5 := fun t => c18908 h h4 h5 h2 t _x1
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : ¬ p true 1 2 := fun t => c75 h h7 _x23 t h8 _x37 _x38
  have h10 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p false 2 5 := fun t => c19015 h h11 h4 t h2 _x1
  have h13 : ¬ p false 0 3 := fun t => c19016 h h0 h11 h2 t h5
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h16 : ¬ p true 0 1 := fun t => c53 h _x23 t h8 _x37 _x38 h14
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c20418 h t h16 h15 h14 _x27 _x36 _x38 h8 h10 _x23 h3)
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c1406 h h16 h9 h10 h1 _x27 _x36 h3 t)
  exact c657 h h15 _x23 h14 h17 h18 _x37
theorem c20424 (_x13 : p false 2 4) (_x38 : p true 3 5) (_x36 : ¬ p true 2 6) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c20423 h t _x38 _x36 _x9 _x1 _x23 _x37)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c20422 h t _x9 _x1 _x23 _x37)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p false 4 6 := fun t => c19014 h h0 t h4 _x13 h2
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c20397 h t h1 _x36 _x13 _x38 _x9 _x1 _x23 _x37)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  exact c647 h h1 _x23 h6 _x38 _x37 h7
theorem c20425 (_x38 : p true 3 5) (_x36 : ¬ p true 2 6) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c20422 h t _x9 _x1 _x23 _x37)
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p false 0 5 := fun t => c18908 h h3 h4 h1 t _x1
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p false 0 2 := fun t => c292 h t _x1 h0 h1 h3 h4
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h10 : ¬ p true 1 2 := fun t => c75 h h6 _x23 t h8 _x37 _x38
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c20423 h t _x38 _x36 _x9 _x1 _x23 _x37)
  have h12 : ¬ p true 1 6 := fun t => c617 h h11 h6 _x38 _x37 h8 t
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p false 2 4 := fun t => c20424 h t _x38 _x36 _x9 _x1 _x23 _x37
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c635 h h11 _x23 h15 _x37 _x38 t
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p true 2 3 := fun t => c20415 h t h10 h6 h16 h11 _x36 h15 _x38 h8 h9 h2
  have h19 : ¬ p false 0 3 := fun t => c18985 h h17 t _x1 h4 h1
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h21 : ¬ p false 0 6 := fun t => c290 h t _x1 h0 h1 h20 h4
  have h22 : ¬ p false 2 5 := fun t => c19112 h h0 h3 t h17 h1 h14 h13 h20
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c19098 h h0 h20 h21 t h17 h7 h5 h14 h19 _x9)
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c14 h h22 t)
  have h25 : ¬ p false 4 6 := fun t => c19023 h t h20 h23 h1 h13
  have h26 : ¬ p true 4 6 := fun t => c647 h h11 _x23 h24 _x38 _x37 t
  exact c20 h h25 h26
theorem c20426 (_x42 : ¬ p true 5 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x36 : ¬ p true 2 6) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x29 : ¬ p true 1 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : ¬ p false 4 5 := fun t => c19024 h h4 h3 _x17 t h2
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h7 : ¬ p false 3 4 := fun t => c19018 h h0 h4 h3 _x17 t
  have h8 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 2 4 := fun t => c19014 h h0 h4 h9 t _x17
  have h11 : ¬ p false 0 5 := fun t => c18908 h h9 h3 _x17 t _x1
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : ¬ p false 0 2 := fun t => c292 h t _x1 h0 _x17 h9 h3
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h16 : ¬ p false 0 3 := fun t => c18985 h h15 t _x1 h3 _x17
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c1016 h h13 h16 h11 t _x9 h10 h7 h5)
  have h19 : ¬ p true 1 2 := fun t => c123 h h12 h17 _x37 h14 t _x35
  have h20 : ¬ p false 2 3 := fun t => c290 h h18 _x1 h0 _x17 t h3
  have h21 : p true 0 1 := Classical.byContradiction (fun t => c1402 h t h19 _x29 h1 _x36 h8 _x41 _x42)
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  exact c55 h h17 h21 h14 h6 _x35 h22
theorem c20427 (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x27 : p true 0 6) (_x36 : ¬ p true 2 6) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 3 5 := fun t => c20425 h t _x36 _x9 _x1 _x23 _x37
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c20422 h t _x9 _x1 _x23 _x37)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : ¬ p false 0 5 := fun t => c18908 h h5 h6 h3 t _x1
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h10 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h13 : ¬ p false 2 4 := fun t => c19014 h h0 h12 h5 t h3
  have h14 : ¬ p false 0 4 := fun t => c528 h t _x1 h0 h3 h5 h12
  have h15 : ¬ p false 4 5 := fun t => c19024 h h12 h6 h3 t h11
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h19 : ¬ p true 1 6 := fun t => c497 h _x27 h8 _x35 h16 h9 t
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c20426 h t _x41 _x35 _x36 h3 _x9 _x1 h10 _x37)
  have h21 : ¬ p true 1 2 := fun t => c431 h _x27 _x23 t h9 h18 h20
  have h22 : ¬ p true 0 3 := fun t => c683 h _x27 t _x37 h16 _x35 h20
  have h23 : ¬ p true 0 1 := fun t => c395 h _x27 t h9 h16 _x35 h20
  have h24 : ¬ p true 2 3 := fun t => c715 h _x27 h17 _x37 t _x35 h20
  exact c1249 h h23 h21 h1 h19 h22 h24 h2 h4
theorem c20428 (_x42 : p true 5 6) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x35 : p true 2 5) (_x27 : p true 0 6) (_x38 : ¬ p true 3 5) (_x30 : p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : ¬ p true 0 3 := fun t => c683 h _x27 t _x37 _x34 _x35 _x42
  have h3 : ¬ p true 0 1 := fun t => c395 h _x27 t _x30 _x34 _x35 _x42
  exact c1249 h h3 _x28 h0 _x32 h2 _x33 _x38 h1
theorem c20429 (_x13 : ¬ p false 2 4) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x35 : p true 2 5) (_x27 : p true 0 6) (_x38 : ¬ p true 3 5) (_x15 : p false 2 6) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : ¬ p false 0 6 := fun t => c290 h t _x1 h0 _x17 h1 _x15
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p false 0 5 := fun t => c18908 h h4 _x15 _x17 t _x1
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p false 0 2 := fun t => c292 h t _x1 h0 _x17 h4 _x15
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h10 : ¬ p true 1 6 := fun t => c497 h _x27 h6 _x35 h9 h8 t
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : ¬ p true 5 6 := fun t => c20428 h t h10 h9 _x28 _x33 _x35 _x27 _x38 h8 _x37
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c18985 h h13 t _x1 _x15 _x17
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19098 h h0 h1 h2 t h13 h7 h5 _x13 h14 _x9)
  have h16 : ¬ p false 4 6 := fun t => c19023 h t h1 h15 _x17 h11
  have h17 : ¬ p false 3 4 := fun t => c18986 h h1 h13 h11 t h15
  exact c1015 h h7 h14 h5 h2 _x9 _x13 h17 h16
theorem c20430 (_x35 : p true 2 5) (_x27 : p true 0 6) (_x36 : ¬ p true 2 6) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 3 5 := fun t => c20425 h t _x36 _x9 _x1 _x23 _x37
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c20422 h t _x9 _x1 _x23 _x37)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : ¬ p false 0 5 := fun t => c18908 h h5 h6 h3 t _x1
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p false 0 2 := fun t => c292 h t _x1 h0 h3 h5 h6
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h11 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h11)
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20427 h t _x35 _x27 _x36 _x9 _x1 _x23 _x37)
  have h14 : ¬ p true 2 3 := fun t => c731 h _x27 h8 _x35 t _x37 h13
  have h15 : ¬ p true 1 2 := fun t => c495 h _x27 h8 _x35 t h10 h13
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h17 : ¬ p false 0 6 := fun t => c290 h t _x1 h0 h3 h16 h6
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c20429 h t h15 h14 _x35 _x27 h2 h6 h3 _x9 _x1 _x37)
  have h19 : ¬ p false 4 6 := fun t => c19014 h h0 t h5 h18 h3
  have h20 : ¬ p false 4 5 := fun t => c818 h h0 h12 h5 h6 h18 t
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c19 h h20 t)
  have h22 : ¬ p true 1 6 := fun t => c455 h _x27 _x23 _x35 h21 h10 t
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h22)
  have h24 : ¬ p false 3 4 := fun t => c856 h h23 h0 h3 t h18 h6
  have h25 : p false 0 3 := Classical.byContradiction (fun t => c1013 h h9 t h7 h17 _x9 h24 h20 h19)
  have h26 : ¬ p false 5 6 := fun t => c18985 h t h25 _x1 h6 h3
  have h27 : p true 5 6 := Classical.byContradiction (fun t => c21 h h26 t)
  have h28 : ¬ p true 0 1 := fun t => c405 h _x23 t h10 h13 h27 _x35
  have h29 : ¬ p true 0 3 := fun t => c657 h t _x23 _x35 h27 h13 _x37
  exact c1249 h h28 h15 h1 h22 h29 h14 h2 h4
theorem c20431 (_x13 : p false 2 4) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x14 : p false 2 5) (_x2 : ¬ p false 0 2) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x8 : p false 1 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p false 4 6 := fun t => c19014 h h0 t h5 _x13 _x17
  have h7 : ¬ p false 4 5 := fun t => c818 h h0 _x8 h5 _x15 _x13 t
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c1013 h _x2 _x3 _x5 _x6 _x9 t h7 h6)
  have h9 : ¬ p false 1 6 := fun t => c852 h t h0 _x14 _x13 h8 h5
  have h10 : ¬ p false 5 6 := fun t => c18891 h h0 h5 t _x13 h8
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  exact c565 h h2 h1 _x37 h3 h11 h12
theorem c20432 (_x19 : ¬ p false 4 5) (_x11 : p false 1 6) (_x13 : ¬ p false 2 4) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x14 : p false 2 5) (_x2 : ¬ p false 0 2) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x8 : p false 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c1016 h _x2 _x3 _x5 _x6 _x9 _x13 t _x19)
  exact c13804 h _x14 _x2 _x17 _x3 _x19 _x13 _x1 h0 _x5 _x11 _x15 h1 _x8
theorem c20434 (_x11 : p false 1 6) (_x13 : ¬ p false 2 4) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 3 := fun t => c288 h t _x1 h0 _x14 _x15 _x18
  have h2 : ¬ p false 0 6 := fun t => c19015 h t _x18 _x14 _x17 _x1
  have h3 : ¬ p false 0 2 := fun t => c292 h t _x1 h0 _x17 _x18 _x15
  have h4 : ¬ p false 0 5 := fun t => c18908 h _x18 _x15 _x17 t _x1
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c20432 h t _x11 _x13 h1 h2 _x14 h3 h4 _x15 _x17 _x9 _x1 _x8)
  have h6 : ¬ p false 4 6 := fun t => c19024 h t _x15 _x17 h5 _x8
  have h7 : ¬ p false 3 4 := fun t => c18957 h _x18 t _x11 h5 _x14
  exact c1015 h h3 h1 h4 h2 _x9 _x13 h7 h6
theorem c20435 (_x21 : p false 5 6) (_x12 : p false 2 3) (_x13 : ¬ p false 2 4) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x2 : ¬ p false 0 2) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x9 : ¬ p false 1 4) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19098 h h0 _x12 _x6 t _x21 _x2 _x5 _x13 _x3 _x9)
  have h2 : ¬ p false 4 6 := fun t => c18954 h h0 t h1 _x18 _x12
  have h3 : ¬ p false 3 4 := fun t => c18989 h _x21 t h1 _x15 _x8
  exact c1015 h _x2 _x3 _x5 _x6 _x9 _x13 h3 h2
theorem c20436 (_x27 : p true 0 6) (_x36 : ¬ p true 2 6) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c20422 h t _x9 _x1 _x23 _x37)
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p false 0 5 := fun t => c18908 h h3 h4 h1 t _x1
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p false 0 2 := fun t => c292 h t _x1 h0 h1 h3 h4
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p true 2 5 := fun t => c20430 h t _x27 _x36 _x9 _x1 _x23 _x37
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h13 : ¬ p false 0 6 := fun t => c19015 h t h3 h12 h1 _x1
  have h14 : ¬ p false 0 3 := fun t => c288 h t _x1 h0 h12 h4 h3
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : ¬ p false 2 4 := fun t => c20431 h t h14 h13 h12 h7 h5 h4 h1 _x9 h10 _x37
  have h17 : ¬ p false 1 6 := fun t => c20434 h t h16 h12 h4 h1 _x9 _x1 h10 h3
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : ¬ p true 2 3 := fun t => c207 h _x27 _x23 t _x37 h8 h18
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h21 : ¬ p false 5 6 := fun t => c20435 h t h20 h16 h14 h13 h7 h5 h4 _x9 h10 h3
  have h22 : ¬ p true 5 6 := fun t => c565 h h6 h15 _x37 h8 h18 t
  exact c21 h h21 h22
theorem c20437 (_x36 : ¬ p true 2 6) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c20422 h t _x9 _x1 _x23 _x37)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : ¬ p false 0 5 := fun t => c18908 h h6 h7 h2 t _x1
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : ¬ p true 0 6 := fun t => c20436 h t _x36 _x9 _x1 _x23 _x37
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h12 : ¬ p false 2 5 := fun t => c19015 h h11 h6 t h2 _x1
  have h13 : ¬ p false 2 3 := fun t => c290 h h11 _x1 h0 h2 t h7
  have h14 : ¬ p false 0 3 := fun t => c19016 h h0 h11 h2 t h7
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h18 : ¬ p true 0 1 := fun t => c51 h h9 t h3 _x37 h16 h15
  have h19 : ¬ p true 1 2 := fun t => c123 h h9 h17 _x37 h3 t h15
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c1406 h h18 h19 h4 h1 h10 _x36 h5 t)
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c1405 h h18 h19 h4 h1 h10 _x36 h5 t)
  exact c657 h h17 _x23 h15 h21 h20 _x37
theorem c20438 (_x6 : p false 0 6) (_x15 : p false 2 6) (_x36 : p true 2 6) (_x17 : p false 3 5) (_x30 : p true 1 4) (_x1 : p false 0 1) (_x29 : ¬ p true 1 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p false 0 5 := fun t => c18908 h h3 _x15 _x17 t _x1
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 2 5 := fun t => c19015 h _x6 h3 t _x17 _x1
  have h8 : ¬ p false 2 3 := fun t => c290 h _x6 _x1 h0 _x17 t _x15
  have h9 : ¬ p false 0 3 := fun t => c19016 h h0 _x6 _x17 t _x15
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h13 : ¬ p true 4 6 := fun t => c689 h h5 h12 _x37 t _x36 h10
  have h14 : ¬ p true 0 1 := fun t => c51 h h5 t _x30 _x37 h11 h10
  have h15 : ¬ p true 1 2 := fun t => c123 h h5 h12 _x37 _x30 t h10
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h17 : ¬ p false 2 4 := fun t => c19014 h h0 h16 h3 t _x17
  have h18 : ¬ p false 4 5 := fun t => c19024 h h16 _x15 _x17 t h6
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h18 t)
  have h21 : ¬ p true 5 6 := fun t => c685 h h5 h12 _x37 h19 _x36 t
  have h22 : ¬ p true 0 6 := fun t => c741 h t h5 h20 _x37 h11 _x36
  exact c1403 h h14 h15 _x29 h1 h22 h2 h13 h21
theorem c20439 (_x35 : p true 2 5) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x26 : p true 0 5) (_x15 : p false 2 6) (_x36 : p true 2 6) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 4 6 := fun t => c689 h _x26 _x24 _x37 t _x36 _x35
  have h1 : ¬ p true 4 5 := fun t => c687 h _x27 _x24 _x37 t _x35 _x36
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  exact c19024 h h2 _x15 _x17 h3 _x8
theorem c20440 (_x3 : ¬ p false 0 3) (_x15 : p false 2 6) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c20422 h t _x9 _x1 _x23 _x37)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c20437 h t _x9 _x1 _x23 _x37)
  have h5 : ¬ p false 0 6 := fun t => c20438 h t _x15 h4 h3 h2 _x1 h1 _x37
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h7 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c18908 h h8 _x15 h3 t _x1
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p false 0 2 := fun t => c292 h t _x1 h0 h3 h8 _x15
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h14 : ¬ p true 1 6 := fun t => c221 h h13 _x23 h4 t h2 _x37
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : ¬ p true 2 5 := fun t => c20439 h t h13 h6 h10 _x15 h4 h3 h12 _x37
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h18 : ¬ p false 2 4 := fun t => c20431 h t _x3 h5 h17 h11 h9 _x15 h3 _x9 h12 _x37
  exact c20434 h h15 h18 h17 _x15 h3 _x9 _x1 h12 h8
theorem c20441 (_x20 : p false 4 6) (_x13 : ¬ p false 2 4) (_x3 : p false 0 3) (_x15 : p false 2 6) (_x36 : p true 2 6) (_x17 : p false 3 5) (_x30 : p true 1 4) (_x1 : p false 0 1) (_x29 : ¬ p true 1 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 6 := fun t => c20438 h t _x15 _x36 _x17 _x30 _x1 _x29 _x37
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p false 0 5 := fun t => c18908 h h4 _x15 _x17 t _x1
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h8 : ¬ p true 3 5 := fun t => c737 h h2 h6 t _x37 h7 _x36
  have h9 : ¬ p false 2 5 := fun t => c288 h _x3 _x1 h0 t _x15 h4
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h11 : ¬ p true 1 6 := fun t => c497 h h2 h6 h10 h7 _x30 t
  have h12 : ¬ p false 5 6 := fun t => c18985 h t _x3 _x1 _x15 _x17
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h15 : ¬ p false 0 4 := fun t => c528 h t _x1 h0 _x17 h4 _x20
  have h16 : ¬ p false 4 5 := fun t => c19024 h _x20 _x15 _x17 t h14
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h18 : ¬ p true 1 2 := fun t => c15101 h h12 h16 _x13 h7 _x3 h2 _x30 _x37 _x29 t
  have h19 : ¬ p true 2 3 := fun t => c717 h h6 h17 _x37 t _x36 h13
  exact c20428 h h13 h11 h7 h18 h19 h10 h2 h8 _x30 _x37
theorem c20442 (_x13 : ¬ p false 2 4) (_x3 : p false 0 3) (_x15 : p false 2 6) (_x36 : p true 2 6) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x29 : ¬ p true 1 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p false 2 5 := fun t => c288 h _x3 _x1 h0 t _x15 h2
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : ¬ p false 0 6 := fun t => c20438 h t _x15 _x36 _x17 h5 _x1 _x29 _x37
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : ¬ p false 0 5 := fun t => c18908 h h2 _x15 _x17 t _x1
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h11 : ¬ p true 3 5 := fun t => c737 h h7 h9 t _x37 h10 _x36
  have h12 : ¬ p false 4 6 := fun t => c20441 h t _x13 _x3 _x15 _x36 _x17 h5 _x1 _x29 _x37
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : ¬ p true 2 3 := fun t => c731 h h7 h9 h4 t _x37 h13
  have h15 : ¬ p true 1 2 := fun t => c495 h h7 h9 h4 t h5 h13
  exact c20429 h _x13 h15 h14 h4 h7 h11 _x15 _x17 _x9 _x1 _x37
theorem c20443 (_x15 : p false 2 6) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c20437 h t _x9 _x1 _x23 _x37)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c20422 h t _x9 _x1 _x23 _x37)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c18908 h h8 _x15 h3 t _x1
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p false 0 6 := fun t => c20438 h t _x15 h2 h3 h4 _x1 h5 _x37
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c20440 h t _x15 _x9 _x1 _x23 _x37)
  have h14 : ¬ p false 2 5 := fun t => c288 h h13 _x1 h0 t _x15 h8
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : ¬ p true 0 3 := fun t => c20439 h h15 t h12 h10 _x15 h2 h3 h6 _x37
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c20442 h t h13 _x15 h2 h3 _x9 _x1 h5 _x37)
  have h18 : ¬ p false 4 6 := fun t => c19014 h h0 t h8 h17 h3
  have h19 : ¬ p false 0 4 := fun t => c162 h t _x1 h6 h8 _x15 h17
  have h20 : ¬ p true 3 5 := fun t => c20401 h h12 h2 h17 t _x9 _x1 _x23 _x37
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h23 : ¬ p true 2 3 := fun t => c731 h h12 h10 h15 t _x37 h21
  have h24 : ¬ p true 1 2 := fun t => c495 h h12 h10 h15 t h4 h21
  have h25 : ¬ p true 0 1 := fun t => c403 h h10 t h4 h21 h2 h15
  have h26 : ¬ p true 1 6 := fun t => c473 h h10 h22 h4 t h2 h15
  exact c1249 h h25 h24 h1 h26 h16 h23 h20 h7
theorem c20444 (_x13 : p false 2 4) (_x27 : p true 0 6) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x3 : p false 0 3) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c20437 h t _x9 _x1 _x23 _x37)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c20422 h t _x9 _x1 _x23 _x37)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 4 6 := fun t => c19014 h h0 t h6 _x13 h3
  have h8 : ¬ p true 3 5 := fun t => c20401 h _x27 h2 _x13 t _x9 _x1 _x23 _x37
  have h9 : ¬ p false 0 4 := fun t => c19003 h h0 _x3 t h3 _x13
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h12 : ¬ p true 0 3 := fun t => c689 h _x26 t _x37 h10 h2 _x35
  have h13 : ¬ p true 2 3 := fun t => c731 h _x27 _x26 _x35 t _x37 h10
  have h14 : ¬ p true 1 2 := fun t => c495 h _x27 _x26 _x35 t h4 h10
  have h15 : ¬ p true 0 1 := fun t => c403 h _x26 t h4 h10 h2 _x35
  have h16 : ¬ p true 1 6 := fun t => c473 h _x26 h11 h4 t h2 _x35
  exact c1249 h h15 h14 h1 h16 h12 h13 h8 h5
theorem c20445 (_x41 : p true 4 6) (_x38 : ¬ p true 3 5) (_x32 : ¬ p true 1 6) (_x27 : p true 0 6) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x30 : p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : ¬ p true 0 3 := fun t => c689 h _x26 t _x37 _x41 _x36 _x35
  have h3 : ¬ p true 2 3 := fun t => c731 h _x27 _x26 _x35 t _x37 _x41
  have h4 : ¬ p true 1 2 := fun t => c495 h _x27 _x26 _x35 t _x30 _x41
  have h5 : ¬ p true 0 1 := fun t => c403 h _x26 t _x30 _x41 _x36 _x35
  exact c1249 h h5 h4 h0 _x32 h2 h3 _x38 h1
theorem c20446 (_x27 : p true 0 6) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x3 : p false 0 3) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c20437 h t _x9 _x1 _x23 _x37)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c20422 h t _x9 _x1 _x23 _x37)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : ¬ p false 2 4 := fun t => c20444 h t _x27 _x26 _x35 _x3 _x9 _x1 _x23 _x37
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : ¬ p true 1 6 := fun t => c497 h _x27 _x26 _x35 h6 h3 t
  have h8 : ¬ p true 3 5 := fun t => c737 h _x27 _x26 t _x37 h6 h1
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h10 : ¬ p true 4 6 := fun t => c20445 h t h8 h7 _x27 _x26 _x35 h1 h3 _x37
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 4 5 := fun t => c544 h _x3 _x1 h9 h11 t h2
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h14 : ¬ p true 2 3 := fun t => c741 h _x27 _x26 h13 _x37 t h1
  have h15 : ¬ p true 0 3 := fun t => c687 h _x27 t _x37 h13 _x35 h1
  have h16 : ¬ p true 0 1 := fun t => c399 h _x27 t h3 h13 _x35 h1
  have h17 : ¬ p true 1 2 := fun t => c499 h _x27 _x26 h13 h3 t h1
  exact c1249 h h16 h17 h0 h7 h15 h14 h8 h4
theorem c20447 (_x20 : p false 4 6) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x3 : p false 0 3) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c20422 h t _x9 _x1 _x23 _x37)
  have h5 : ¬ p true 0 6 := fun t => c20446 h t _x26 _x35 _x3 _x9 _x1 _x23 _x37
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : ¬ p false 2 5 := fun t => c19015 h h6 h3 t h4 _x1
  have h8 : ¬ p false 0 2 := fun t => c19013 h h0 h6 h3 h4 t
  have h9 : ¬ p false 2 6 := fun t => c20443 h t _x9 _x1 _x23 _x37
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c20437 h t _x9 _x1 _x23 _x37)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h12 : ¬ p false 2 4 := fun t => c19014 h h0 _x20 h3 t h4
  have h13 : ¬ p false 0 4 := fun t => c528 h t _x1 h0 h4 h3 _x20
  have h14 : ¬ p false 4 5 := fun t => c532 h _x3 _x1 h0 t _x20 h3
  have h15 : ¬ p false 3 4 := fun t => c526 h h6 _x1 h0 h4 t _x20
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c1471 h h8 t h7 h9 h13 _x9 h15 h14)
  have h19 : ¬ p true 1 6 := fun t => c473 h _x26 h17 h11 t h10 _x35
  have h20 : ¬ p false 5 6 := fun t => c18975 h h6 t h18 h4 _x1
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h22 : ¬ p true 0 3 := fun t => c685 h _x26 t _x37 h16 h10 h21
  have h23 : ¬ p true 0 1 := fun t => c397 h _x26 t h11 h16 h10 h21
  have h24 : ¬ p true 2 3 := fun t => c717 h _x26 h17 _x37 t h10 h21
  have h25 : ¬ p true 1 2 := fun t => c469 h _x26 h17 h11 t h10 h21
  have h26 : ¬ p true 3 5 := fun t => c667 h h17 _x23 h10 h21 t _x37
  exact c1249 h h23 h25 h1 h19 h22 h24 h26 h2
theorem c20448 (_x33 : ¬ p true 2 3) (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x6 : p false 0 6) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x17 : p false 3 5) (_x30 : p true 1 4) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : ¬ p false 5 6 := fun t => c18975 h _x6 t h2 _x17 _x1
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p true 1 2 := fun t => c433 h _x26 _x23 t _x30 _x41 h4
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c1249 h _x22 h5 h0 t _x24 _x33 _x38 _x39)
  have h7 : ¬ p true 0 4 := fun t => c457 h t _x23 _x35 h4 h6 _x30
  have h8 : ¬ p true 2 4 := fun t => c445 h _x26 _x23 t _x30 h6 h4
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  exact c18965 h h1 _x6 h9 _x8 h10
theorem c20449 (_x32 : p true 1 6) (_x42 : ¬ p true 5 6) (_x22 : ¬ p true 0 1) (_x27 : ¬ p true 0 6) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x30 : p true 1 4) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 4 5 := fun t => c459 h _x26 _x23 _x36 _x32 _x30 t
  have h2 : ¬ p true 0 4 := fun t => c473 h _x26 t _x30 _x32 _x36 _x35
  exact c10448 h _x32 _x22 h2 h0 _x36 _x23 h1 _x42 _x37 _x30 _x35 _x27
theorem c20450 (_x4 : p false 0 4) (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c16337 h _x17 _x12 t _x18 _x20 _x6 _x11 h0 _x15 _x14 _x4)
  exact c602 h _x6 _x4 h1 h0 _x8 _x18
theorem c20451 (_x26 : p true 0 5) (_x35 : p true 2 5) (_x3 : p false 0 3) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 6 := fun t => c20443 h t _x9 _x1 _x23 _x37
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c20437 h t _x9 _x1 _x23 _x37)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c20422 h t _x9 _x1 _x23 _x37)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p true 0 6 := fun t => c20446 h t _x26 _x35 _x3 _x9 _x1 _x23 _x37
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : ¬ p false 0 2 := fun t => c19013 h h0 h10 h8 h3 t
  have h12 : ¬ p false 2 5 := fun t => c19015 h h10 h8 t h3 _x1
  have h13 : ¬ p false 4 6 := fun t => c20447 h t _x26 _x35 _x3 _x9 _x1 _x23 _x37
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : ¬ p true 3 5 := fun t => c20409 h h13 _x3 h10 h2 t _x9 _x1 _x23 _x37
  have h16 : ¬ p true 0 3 := fun t => c689 h _x26 t _x37 h14 h2 _x35
  have h17 : ¬ p true 0 1 := fun t => c403 h _x26 t h4 h14 h2 _x35
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c20448 h t h17 h16 h15 h14 h10 _x26 _x35 h3 h4 _x1 h6 _x23 h7)
  have h19 : ¬ p true 5 6 := fun t => c625 h _x26 _x23 h18 _x37 h14 t
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h21 : ¬ p false 2 3 := fun t => c18977 h h0 h20 h10 _x3 t
  have h22 : ¬ p true 1 6 := fun t => c20449 h t h19 h17 h9 _x26 _x35 h2 h4 _x23 _x37
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h22)
  have h24 : ¬ p false 0 4 := fun t => c20450 h t h23 h21 h13 h12 h10 h1 h3 h6 h8
  have h25 : p false 4 5 := Classical.byContradiction (fun t => c1469 h h11 h21 h12 h1 h24 _x9 t h13)
  have h26 : p false 3 4 := Classical.byContradiction (fun t => c1470 h h11 h21 h12 h1 h24 _x9 t h13)
  exact c530 h h10 _x1 h0 h25 h26 h8
theorem c20452 (_x20 : ¬ p false 4 6) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x11 : p false 1 6) (_x5 : p false 0 5) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 3 := fun t => c18918 h h0 _x6 _x5 _x18 t
  have h2 : ¬ p false 0 2 := fun t => c18937 h _x17 _x18 t _x11 _x5
  have h3 : ¬ p false 0 4 := fun t => c20450 h t _x11 h1 _x20 _x14 _x6 _x15 _x17 _x8 _x18
  exact c20381 h h3 _x20 _x11 _x14 _x1 _x15 h1 h2 _x9 _x5 _x18
theorem c20453 (_x6 : p false 0 6) (_x11 : p false 1 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 2 := fun t => c18937 h _x17 _x18 t _x11 _x5
  have h2 : ¬ p false 2 5 := fun t => c18888 h _x18 _x3 t _x5 _x11
  have h3 : ¬ p false 2 3 := fun t => c18918 h h0 _x6 _x5 _x18 t
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20452 h t _x6 h2 _x11 _x5 _x15 _x17 _x9 _x1 _x8 _x18)
  have h5 : ¬ p false 0 4 := fun t => c528 h t _x1 h0 _x17 _x18 h4
  have h6 : ¬ p false 4 5 := fun t => c532 h _x3 _x1 h0 t h4 _x18
  have h7 : ¬ p false 3 4 := fun t => c526 h _x6 _x1 h0 _x17 t h4
  exact c1471 h h1 h3 h2 _x15 h5 _x9 h7 h6
theorem c20454 (_x20 : p false 4 6) (_x38 : ¬ p true 3 5) (_x32 : ¬ p true 1 6) (_x26 : ¬ p true 0 5) (_x35 : p true 2 5) (_x3 : p false 0 3) (_x15 : ¬ p false 2 6) (_x36 : p true 2 6) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x29 : ¬ p true 1 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h6 : ¬ p false 0 6 := fun t => c20453 h t h5 h4 _x3 _x15 _x17 _x9 _x1 h3 h2
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : ¬ p false 0 2 := fun t => c18937 h _x17 h2 t h5 h4
  have h9 : ¬ p false 2 5 := fun t => c18888 h h2 _x3 t h4 h5
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h11 : ¬ p false 2 4 := fun t => c19014 h h0 _x20 h2 t _x17
  have h12 : ¬ p false 0 4 := fun t => c528 h t _x1 h0 _x17 h2 _x20
  have h13 : ¬ p false 4 5 := fun t => c532 h _x3 _x1 h0 t _x20 h2
  have h14 : ¬ p false 3 4 := fun t => c542 h h4 _x1 h5 _x20 t _x17
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c1471 h h8 t h9 _x15 h12 _x9 h14 h13)
  have h19 : ¬ p true 0 1 := fun t => c399 h h7 t h10 h17 _x35 _x36
  have h20 : ¬ p false 5 6 := fun t => c18897 h h2 t _x1 h18 h4
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c19942 h _x32 h17 h18 _x26 _x36 _x38 t h19 h7 h15 h10 _x37)
  have h22 : ¬ p true 1 2 := fun t => c15101 h h20 h13 h11 h15 _x3 h7 h10 _x37 _x29 t
  have h23 : ¬ p true 2 3 := fun t => c715 h h7 h16 _x37 t _x35 h21
  exact c20428 h h21 _x32 h15 h22 h23 _x35 h7 _x38 h10 _x37
theorem c20455 (_x4 : ¬ p false 0 4) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x14 : ¬ p false 2 5) (_x32 : ¬ p true 1 6) (_x5 : p false 0 5) (_x35 : p true 2 5) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c20437 h t _x9 _x1 _x23 _x37)
  have h3 : ¬ p true 3 5 := fun t => c20413 h _x35 _x5 _x27 h2 t _x23 _x37
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c20422 h t _x9 _x1 _x23 _x37)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h8 : ¬ p false 0 2 := fun t => c18937 h h6 h5 t h7 _x5
  have h9 : ¬ p false 2 6 := fun t => c20443 h t _x9 _x1 _x23 _x37
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c20381 h _x4 _x20 h7 _x14 _x1 h9 t h8 _x9 _x5 h5)
  have h13 : ¬ p false 5 6 := fun t => c18897 h h5 t _x1 h12 _x5
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : ¬ p true 2 3 := fun t => c715 h _x27 h11 _x37 t _x35 h14
  have h16 : ¬ p true 1 2 := fun t => c467 h _x27 h11 h10 t _x35 h14
  have h17 : ¬ p true 0 3 := fun t => c657 h t _x23 _x35 h14 h1 _x37
  have h18 : ¬ p true 0 1 := fun t => c405 h _x23 t h10 h1 h14 _x35
  exact c1249 h h18 h16 h0 _x32 h17 h15 h3 h4
theorem c20456 (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x3 : p false 0 3) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 0 5 := fun t => c20451 h t _x35 _x3 _x9 _x1 _x23 _x37
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 2 6 := fun t => c20443 h t _x9 _x1 _x23 _x37
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c20437 h t _x9 _x1 _x23 _x37)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c20422 h t _x9 _x1 _x23 _x37)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h13 : ¬ p false 2 5 := fun t => c18888 h h11 _x3 t h3 h12
  have h14 : ¬ p false 0 2 := fun t => c18937 h h6 h11 t h12 h3
  have h15 : ¬ p false 0 6 := fun t => c20453 h t h12 h3 _x3 h4 h6 _x9 _x1 h9 h11
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h17 : ¬ p true 3 5 := fun t => c20413 h _x35 h3 h16 h5 t _x23 _x37
  have h18 : ¬ p false 4 6 := fun t => c20454 h t h17 _x32 h2 _x35 _x3 h4 h5 h6 _x9 _x1 h8 _x37
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c20455 h t h18 h16 h13 _x32 h3 _x35 _x9 _x1 _x23 _x37)
  have h21 : ¬ p false 2 4 := fun t => c18938 h t h3 h9 h20 h6
  have h22 : ¬ p false 4 5 := fun t => c540 h h20 _x1 h12 h11 h6 t
  have h23 : ¬ p false 3 4 := fun t => c600 h h3 h20 t h11 h12 h0
  have h24 : p true 2 4 := Classical.byContradiction (fun t => c13 h h21 t)
  have h25 : p true 4 5 := Classical.byContradiction (fun t => c19 h h22 t)
  have h26 : p false 2 3 := Classical.byContradiction (fun t => c1467 h h14 t h13 h4 _x9 h23 h22 h18)
  have h27 : ¬ p true 0 1 := fun t => c16961 h h25 h1 h19 h11 h17 h16 _x32 h12 h6 _x37 _x35 h0 h5 h20 t
  have h28 : ¬ p false 5 6 := fun t => c18897 h h11 t _x1 h26 h3
  have h29 : p true 5 6 := Classical.byContradiction (fun t => c19942 h _x32 h25 h26 h2 h5 h17 t h27 h16 h24 h7 _x37)
  have h30 : ¬ p true 1 2 := fun t => c15101 h h28 h22 h21 h24 _x3 h16 h7 _x37 h8 t
  have h31 : ¬ p true 2 3 := fun t => c623 h h16 _x23 t _x37 h25 h29
  exact c20428 h h29 _x32 h24 h30 h31 _x35 h16 h17 h7 _x37
theorem c20457 (_x27 : p true 0 6) (_x32 : p true 1 6) (_x26 : ¬ p true 0 5) (_x35 : p true 2 5) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c20437 h t _x9 _x1 _x23 _x37)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : ¬ p true 0 3 := fun t => c221 h t _x23 h1 _x32 h2 _x37
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c20422 h t _x9 _x1 _x23 _x37)
  have h5 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h6 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h7 : ¬ p true 2 3 := fun t => c207 h _x27 _x23 t _x37 h2 _x32
  have h8 : ¬ p true 4 5 := fun t => c455 h _x27 _x23 _x35 t h2 _x32
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c1704 h h3 h5 h7 h6 _x26 h0 h8 t)
  have h12 : ¬ p false 0 4 := fun t => c18899 h h9 t _x1 h4 h10
  have h13 : ¬ p true 0 4 := fun t => c457 h t _x23 _x35 h11 _x32 h2
  exact c4 h h12 h13
theorem c20458 (_x19 : p false 4 5) (_x4 : ¬ p false 0 4) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x2 : ¬ p false 0 2) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x15 : ¬ p false 2 6) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 4 6 := fun t => c554 h _x6 _x3 _x8 h0 _x19 t
  have h2 : ¬ p false 3 4 := fun t => c530 h _x6 _x1 h0 _x19 t _x18
  exact c1470 h _x2 _x12 _x14 _x15 _x4 _x9 h2 h1
theorem c20459 (_x4 : ¬ p false 0 4) (_x12 : ¬ p false 2 3) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 5 := fun t => c19015 h _x6 _x18 t _x17 _x1
  have h2 : ¬ p false 0 2 := fun t => c19013 h h0 _x6 _x18 _x17 t
  have h3 : ¬ p false 4 5 := fun t => c20458 h t _x4 _x12 h1 h2 _x6 _x3 _x15 _x9 _x1 _x8 _x18
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c1469 h h2 _x12 h1 _x15 _x4 _x9 h3 t)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c1471 h h2 _x12 h1 _x15 _x4 _x9 t h3)
  exact c526 h _x6 _x1 h0 _x17 h5 h4
theorem c20460 (_x35 : p true 2 5) (_x3 : p false 0 3) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 6 := fun t => c20443 h t _x9 _x1 _x23 _x37
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c20422 h t _x9 _x1 _x23 _x37)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p true 0 5 := fun t => c20451 h t _x35 _x3 _x9 _x1 _x23 _x37
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c20456 h t _x35 _x3 _x9 _x1 _x23 _x37)
  have h11 : ¬ p true 0 6 := fun t => c20457 h t h10 h8 _x35 _x9 _x1 _x23 _x37
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h13 : ¬ p false 0 2 := fun t => c19013 h h0 h12 h7 h2 t
  have h14 : ¬ p false 2 5 := fun t => c19015 h h12 h7 t h2 _x1
  have h15 : ¬ p false 2 3 := fun t => c18918 h h0 h12 h9 h7 t
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c20459 h t h15 h12 _x3 h1 h2 _x9 _x1 h5 h7)
  have h18 : ¬ p false 4 6 := fun t => c608 h h9 h17 t h7 h5 h0
  have h19 : ¬ p false 4 5 := fun t => c602 h h12 h17 t h0 h5 h7
  have h20 : ¬ p false 3 4 := fun t => c12592 h t h2 _x37 _x35 h3 h16 h17 h0 h5 h12
  exact c1467 h h13 h15 h14 h1 _x9 h20 h19 h18
theorem c20461 (_x4 : p false 0 4) (_x3 : p false 0 3) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 2 5 := fun t => c20460 h t _x3 _x9 _x1 _x23 _x37
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : ¬ p false 5 6 := fun t => c18984 h h3 t h5 _x3 _x1
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c20422 h t _x9 _x1 _x23 _x37)
  have h9 : ¬ p false 0 6 := fun t => c19015 h t h3 h5 h8 _x1
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h11 : ¬ p false 2 6 := fun t => c20443 h t _x9 _x1 _x23 _x37
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c20437 h t _x9 _x1 _x23 _x37)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h14 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h14)
  have h16 : ¬ p false 3 4 := fun t => c18995 h _x4 t h8 h5 _x1
  have h17 : ¬ p false 4 5 := fun t => c19010 h _x3 _x4 h15 h5 t
  have h18 : ¬ p false 2 4 := fun t => c112 h _x4 _x3 h15 h0 h5 t
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c1815 h _x9 h18 h16 h17 h9 t h11 h6)
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h22 : ¬ p false 0 5 := fun t => c18888 h h3 _x3 h5 t h19
  have h23 : ¬ p true 0 3 := fun t => c669 h t _x23 h12 h7 h20 _x37
  have h24 : ¬ p true 0 1 := fun t => c401 h _x23 t h13 h20 h7 h12
  have h25 : ¬ p true 2 3 := fun t => c623 h h10 _x23 t _x37 h20 h7
  have h26 : ¬ p true 1 2 := fun t => c431 h h10 _x23 t h13 h20 h7
  have h27 : ¬ p true 3 5 := fun t => c635 h h10 _x23 h21 _x37 t h7
  have h28 : p true 0 5 := Classical.byContradiction (fun t => c5 h h22 t)
  have h29 : p true 1 6 := Classical.byContradiction (fun t => c1249 h h24 h26 h1 t h23 h25 h27 h2)
  exact c445 h h28 _x23 h21 h13 h29 h7
theorem c20462 (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c20437 h t _x9 _x1 _x23 _x37)
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 2 5 := fun t => c20460 h t _x3 _x9 _x1 _x23 _x37
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : ¬ p false 5 6 := fun t => c18984 h h3 t h5 _x3 _x1
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : ¬ p false 0 4 := fun t => c20461 h t _x3 _x9 _x1 _x23 _x37
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p true 3 5 := fun t => c667 h h9 _x23 h1 h7 t _x37
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c20422 h t _x9 _x1 _x23 _x37)
  have h12 : ¬ p false 0 6 := fun t => c19015 h t h3 h5 h11 _x1
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h14 : ¬ p false 2 6 := fun t => c20443 h t _x9 _x1 _x23 _x37
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h16 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h16)
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h19 : ¬ p true 0 3 := fun t => c669 h t _x23 h1 h7 h18 _x37
  have h20 : ¬ p true 0 1 := fun t => c401 h _x23 t h15 h18 h7 h1
  have h21 : ¬ p true 2 3 := fun t => c623 h h13 _x23 t _x37 h18 h7
  have h22 : ¬ p true 1 2 := fun t => c431 h h13 _x23 t h15 h18 h7
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h21)
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c1249 h h20 h22 h0 t h19 h21 h10 h2)
  have h25 : ¬ p false 0 5 := fun t => c20021 h h12 h14 t _x3 h6 h23 h11 _x1 h17 h8 _x19 h5
  have h26 : ¬ p true 0 5 := fun t => c459 h t _x23 h1 h24 h15 h18
  exact c5 h h25 h26
theorem c20463 (_x3 : p false 0 3) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p false 2 6 := fun t => c20443 h t _x9 _x1 _x23 _x37
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c20437 h t _x9 _x1 _x23 _x37)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c20422 h t _x9 _x1 _x23 _x37)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p true 2 5 := fun t => c20460 h t _x3 _x9 _x1 _x23 _x37
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h10 : ¬ p false 0 6 := fun t => c19015 h t h7 h9 h4 _x1
  have h11 : ¬ p false 5 6 := fun t => c18984 h h7 t h9 _x3 _x1
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p false 0 4 := fun t => c20461 h t _x3 _x9 _x1 _x23 _x37
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p true 3 5 := fun t => c667 h h14 _x23 h3 h12 t _x37
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c20462 h t _x3 _x9 _x1 _x23 _x37)
  have h17 : ¬ p false 2 4 := fun t => c19026 h _x1 _x3 h16 t h4
  have h18 : ¬ p false 4 6 := fun t => c532 h _x3 _x1 h0 h16 t h7
  have h19 : ¬ p false 3 4 := fun t => c18898 h _x1 t _x3 h9 h16
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c1835 h h13 _x9 h17 h19 h10 t h2 h11)
  have h23 : ¬ p false 0 5 := fun t => c18888 h h7 _x3 h9 t h22
  have h24 : p true 0 5 := Classical.byContradiction (fun t => c5 h h23 t)
  have h25 : ¬ p true 2 3 := fun t => c717 h h24 h14 _x37 t h3 h12
  have h26 : ¬ p true 1 2 := fun t => c433 h h24 _x23 t h5 h21 h12
  have h27 : ¬ p true 1 6 := fun t => c445 h h24 _x23 h20 h5 t h12
  have h28 : ¬ p true 0 1 := fun t => c397 h h24 t h5 h20 h3 h12
  have h29 : ¬ p true 0 3 := fun t => c685 h h24 t _x37 h20 h3 h12
  exact c1249 h h28 h26 h1 h27 h29 h25 h15 h6
theorem c20464 (_x26 : p true 0 5) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x28 : ¬ p true 1 2) (_x41 : p true 4 6) (_x25 : p true 0 4) (_x32 : ¬ p true 1 6) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h1 : ¬ p true 5 6 := fun t => c717 h _x26 _x25 _x37 _x33 _x36 t
  have h2 : ¬ p true 3 5 := fun t => c663 h _x26 _x23 _x36 _x41 _x37 t
  have h3 : ¬ p true 2 5 := fun t => c689 h _x26 _x24 _x37 _x41 _x36 t
  exact c1352 h _x22 _x28 h0 _x32 h3 h2 _x40 h1
theorem c20465 (_x14 : p false 2 5) (_x19 : p false 4 5) (_x25 : p true 0 4) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c20437 h t _x9 _x1 _x23 _x37)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : ¬ p false 0 3 := fun t => c20463 h t _x9 _x1 _x23 _x37
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : ¬ p true 1 6 := fun t => c221 h h3 _x23 h0 t h1 _x37
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c20422 h t _x9 _x1 _x23 _x37)
  have h9 : ¬ p false 2 4 := fun t => c18955 h h7 t _x19 h5 h8
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h11)
  have h13 : ¬ p false 0 6 := fun t => c19015 h t h7 _x14 h8 _x1
  have h14 : ¬ p false 0 2 := fun t => c304 h t _x1 h5 h7 h8 _x14
  have h15 : ¬ p false 4 6 := fun t => c18956 h t h7 h12 _x19 _x14
  have h16 : ¬ p false 3 4 := fun t => c18957 h h7 t h5 _x19 _x14
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c1015 h h14 h2 t h13 _x9 h9 h16 h15)
  have h20 : ¬ p true 1 2 := fun t => c243 h h17 h3 _x37 h1 t h0
  have h21 : ¬ p false 2 3 := fun t => c302 h h19 _x1 h5 h7 t _x14
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h23 : ¬ p true 0 1 := fun t => c171 h h17 t h1 _x37 h22 h0
  have h24 : ¬ p true 4 5 := fun t => c18313 h h22 h4 h3 h11 h23 h17 h20 _x1 h12 _x14 h8 _x37 h0 t
  have h25 : ¬ p true 0 5 := fun t => c20464 h t h24 h23 h22 h20 h18 _x25 h4 h3 h0 _x23 _x37
  have h26 : p true 5 6 := Classical.byContradiction (fun t => c20292 h h24 h25 h0 h23 h4 t h20 _x25 h17 h11 _x37)
  have h27 : ¬ p true 3 5 := fun t => c645 h h3 _x23 h10 h18 h26 t
  have h28 : ¬ p true 2 5 := fun t => c683 h h17 h3 _x37 h10 t h26
  exact c1356 h h23 h20 h11 h4 h25 h28 h27 h24
theorem c20466 (_x5 : p false 0 5) (_x19 : p false 4 5) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : ¬ p false 2 5 := fun t => c20465 h t _x19 h0 _x9 _x1 _x23 _x37
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c20437 h t _x9 _x1 _x23 _x37)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : ¬ p false 0 3 := fun t => c20463 h t _x9 _x1 _x23 _x37
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p true 1 6 := fun t => c221 h h6 _x23 h3 t h4 _x37
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : ¬ p false 2 6 := fun t => c20443 h t _x9 _x1 _x23 _x37
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c20422 h t _x9 _x1 _x23 _x37)
  have h11 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h11)
  have h13 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c510 h _x5 _x1 h12 h14 t _x19
  have h16 : ¬ p false 0 6 := fun t => c20452 h h15 t h1 h8 _x5 h9 h10 _x9 _x1 h12 h14
  have h17 : ¬ p true 0 6 := fun t => c20455 h _x4 h15 t h1 h7 _x5 h2 _x9 _x1 _x23 _x37
  exact c6 h h16 h17
theorem c20467 (_x19 : p false 4 5) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c20437 h t _x9 _x1 _x23 _x37)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p false 0 3 := fun t => c20463 h t _x9 _x1 _x23 _x37
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p true 1 6 := fun t => c221 h h5 _x23 h2 t h3 _x37
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p false 2 6 := fun t => c20443 h t _x9 _x1 _x23 _x37
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c20422 h t _x9 _x1 _x23 _x37)
  have h10 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p false 2 5 := fun t => c20465 h t _x19 h1 _x9 _x1 _x23 _x37
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : ¬ p false 0 5 := fun t => c20466 h t _x19 _x4 _x9 _x1 _x23 _x37
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h18 : ¬ p true 4 6 := fun t => c689 h h17 h5 _x37 t h2 h15
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h20 : ¬ p false 0 6 := fun t => c506 h t _x1 h11 h9 _x19 h19
  exact c9134 h h13 h16 h20 _x1 h9 h14 h8 h7 h0 _x19 h19
theorem c20468 (_x14 : ¬ p false 2 5) (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x4 : ¬ p false 0 4) (_x24 : p true 0 3) (_x15 : ¬ p false 2 6) (_x36 : p true 2 6) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p true 0 6 := fun t => c687 h t _x24 _x37 h1 h4 _x36
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : ¬ p false 0 2 := fun t => c19013 h h0 h6 h3 _x17 t
  have h8 : ¬ p false 2 3 := fun t => c18975 h h6 _x21 t _x17 _x1
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c1471 h h7 h8 _x14 _x15 _x4 _x9 t _x19)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c1469 h h7 h8 _x14 _x15 _x4 _x9 _x19 t)
  exact c526 h h6 _x1 h0 _x17 h9 h10
theorem c20469 (_x33 : p true 2 3) (_x14 : p false 2 5) (_x40 : p true 4 5) (_x32 : ¬ p true 1 6) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x17 : p false 3 5) (_x30 : p true 1 4) (_x1 : p false 0 1) (_x29 : ¬ p true 1 3) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : ¬ p false 0 6 := fun t => c19015 h t h1 _x14 _x17 _x1
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h4 : ¬ p true 1 2 := fun t => c243 h h3 _x24 _x37 _x30 t _x36
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p true 0 1 := fun t => c171 h h3 t _x30 _x37 _x33 _x36
  exact c18313 h _x33 _x32 _x24 _x29 h6 h3 h4 _x1 h5 _x14 _x17 _x37 _x36 _x40
theorem c20470 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c20437 h t _x9 _x1 _x23 _x37)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : ¬ p false 0 3 := fun t => c20463 h t _x9 _x1 _x23 _x37
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p true 1 6 := fun t => c221 h h4 _x23 h1 t h2 _x37
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : ¬ p false 2 6 := fun t => c20443 h t _x9 _x1 _x23 _x37
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c20422 h t _x9 _x1 _x23 _x37)
  have h9 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h10 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 4 5 := fun t => c20467 h t _x4 _x9 _x1 _x23 _x37
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h14 : ¬ p true 5 6 := fun t => c669 h h4 _x23 h1 t h13 _x37
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c20468 h t h15 h12 _x4 h4 h7 h1 h8 _x9 _x1 _x37)
  have h17 : ¬ p false 0 6 := fun t => c19015 h t h11 h16 h8 _x1
  have h18 : ¬ p false 0 2 := fun t => c304 h t _x1 h6 h11 h8 h16
  have h19 : ¬ p true 2 3 := fun t => c20469 h t h16 h13 h5 h4 h1 h8 h2 _x1 h9 _x37
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h21 : ¬ p false 0 5 := fun t => c18897 h h11 h15 _x1 h20 t
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c19112 h h0 h11 h16 h15 h8 t h6 h20)
  have h23 : ¬ p false 4 6 := fun t => c19014 h h0 t h11 h22 h8
  have h24 : ¬ p false 3 4 := fun t => c18891 h h0 h11 h15 h22 t
  exact c1013 h h18 h3 h21 h17 _x9 h24 h12 h23
theorem c20471 (_x14 : p false 2 5) (_x21 : p false 5 6) (_x4 : p false 0 4) (_x32 : ¬ p true 1 6) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x17 : p false 3 5) (_x30 : p true 1 4) (_x1 : p false 0 1) (_x29 : ¬ p true 1 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p false 4 5 := fun t => c540 h _x4 _x1 h1 h3 _x17 t
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : ¬ p true 2 3 := fun t => c20469 h t _x14 h5 _x32 _x24 _x36 _x17 _x30 _x1 _x29 _x37
  have h7 : ¬ p false 2 4 := fun t => c426 h _x4 _x1 h1 _x21 _x14 t
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  exact c19112 h h0 h3 _x14 _x21 _x17 h7 h1 h8
theorem c20472 (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c20422 h t _x9 _x1 _x23 _x37)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c20437 h t _x9 _x1 _x23 _x37)
  have h8 : ¬ p false 2 6 := fun t => c20443 h t _x9 _x1 _x23 _x37
  have h9 : ¬ p false 0 3 := fun t => c20463 h t _x9 _x1 _x23 _x37
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p true 1 6 := fun t => c221 h h10 _x23 h7 t h5 _x37
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c20470 h t _x9 _x1 _x23 _x37)
  have h14 : ¬ p false 4 6 := fun t => c528 h h13 _x1 h0 h6 h4 t
  have h15 : ¬ p false 4 5 := fun t => c540 h h13 _x1 h12 h4 h6 t
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h17 : ¬ p true 5 6 := fun t => c669 h h10 _x23 h7 t h16 _x37
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h19 : ¬ p false 2 5 := fun t => c20471 h t h18 h13 h11 h10 h7 h6 h5 _x1 h1 _x37
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h21 : ¬ p true 0 6 := fun t => c687 h t h10 _x37 h16 h20 h7
  have h22 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h21)
  have h23 : ¬ p false 2 3 := fun t => c18975 h h22 h18 t h6 _x1
  exact c20450 h h13 h12 h23 h14 h19 h22 h8 h6 h2 h4
theorem c20473 (_x24 : p true 0 3) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p false 4 6 := fun t => c528 h _x4 _x1 h0 _x17 h2 t
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h6 : ¬ p false 0 6 := fun t => c590 h t _x4 h5 h0 _x17 h2
  have h7 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : ¬ p true 5 6 := fun t => c657 h _x24 _x23 _x35 t h4 _x37
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p false 0 3 := fun t => c584 h _x4 t h2 h10 h0 h5
  have h12 : ¬ p false 0 5 := fun t => c588 h t _x4 h5 h8 h2 h10
  have h13 : ¬ p false 4 5 := fun t => c512 h _x4 _x1 h8 h2 h10 t
  have h14 : ¬ p false 3 4 := fun t => c534 h _x4 _x1 h0 h10 h2 t
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h16 : ¬ p true 2 6 := fun t => c689 h h15 _x24 _x37 h4 t _x35
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h18 : ¬ p false 2 4 := fun t => c816 h h5 h8 _x17 h10 h17 t
  have h19 : ¬ p false 0 2 := fun t => c292 h t _x1 h0 _x17 h2 h17
  exact c1012 h h19 h11 h12 h6 h18 h14 h13 h3
theorem c20474 (_x32 : ¬ p true 1 6) (_x26 : p true 0 5) (_x33 : ¬ p true 2 3) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x24 : ¬ p true 0 3) (_x38 : ¬ p true 3 5) (_x35 : p true 2 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : ¬ p true 1 4 := fun t => c20445 h _x41 _x38 _x32 _x27 _x26 _x35 _x36 t _x37
  have h6 : ¬ p true 0 1 := fun t => c16961 h _x40 h1 _x41 h3 _x38 _x27 _x32 h4 _x17 _x37 _x35 h0 _x36 _x4 t
  exact c1244 h h6 h5 h1 _x32 _x24 _x33 _x38 h2
theorem c20475 (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x35 : p true 2 5) (_x41 : p true 4 6) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x9 : p false 1 4) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : ¬ p false 2 4 := fun t => c19003 h h0 h2 _x4 _x17 t
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 2 6 := fun t => c19035 h h6 t _x4 _x9 h2
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p false 5 6 := fun t => c584 h _x4 h2 h6 t h0 _x9
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p false 0 6 := fun t => c590 h t _x4 _x9 h0 _x17 h6
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h13 : ¬ p true 3 5 := fun t => c647 h h12 _x23 _x35 t _x37 _x41
  have h14 : ¬ p true 2 3 := fun t => c623 h h12 _x23 t _x37 _x40 h10
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p false 0 5 := fun t => c18926 h h15 _x4 _x9 t _x17
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c20474 h t h17 h14 _x40 h8 _x24 h13 _x35 _x41 h12 _x4 _x17 _x37)
  have h19 : ¬ p true 1 4 := fun t => c459 h h17 _x23 h8 h18 t _x40
  have h20 : ¬ p true 0 1 := fun t => c419 h h17 t h18 h8 h4 _x40
  have h21 : ¬ p true 1 2 := fun t => c439 h h17 _x23 t h18 _x41 _x40
  exact c1259 h h20 h21 h19 h1 _x24 h14 h13 h5
theorem c20476 (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p false 4 6 := fun t => c528 h _x4 _x1 h0 _x17 h2 t
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h6 : ¬ p false 0 6 := fun t => c590 h t _x4 h5 h0 _x17 h2
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p true 0 3 := fun t => c20473 h t h7 _x4 _x17 _x1 _x23 _x37
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c584 h _x4 h9 h2 t h0 h5
  have h11 : ¬ p false 2 4 := fun t => c19003 h h0 h9 _x4 _x17 t
  have h12 : ¬ p false 0 2 := fun t => c4881 h _x4 h9 _x1 t
  have h13 : ¬ p true 4 5 := fun t => c20475 h t h8 h7 h4 _x4 _x17 h5 _x23 _x37
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p false 2 3 := fun t => c18899 h t _x4 _x1 _x17 h14
  have h16 : ¬ p false 1 6 := fun t => c540 h _x4 _x1 t h2 _x17 h14
  exact c1569 h h12 h15 h11 _x14 h6 h16 h3 h10
theorem c20477 (_x19 : p false 4 5) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p false 0 6 := fun t => c590 h t _x4 h1 h0 _x17 h3
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c20476 h t _x4 _x17 _x1 _x23 _x37)
  have h6 : ¬ p false 3 4 := fun t => c18995 h _x4 t _x17 h5 _x1
  have h7 : ¬ p false 0 3 := fun t => c19006 h t _x4 h1 h5 _x17
  have h8 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p false 4 6 := fun t => c528 h _x4 _x1 h0 _x17 h3 t
  have h11 : ¬ p false 2 4 := fun t => c42 h _x4 _x1 h9 _x17 h5 t
  have h12 : ¬ p false 0 2 := fun t => c102 h _x4 t h5 _x17 h9 h1
  have h13 : ¬ p false 2 6 := fun t => c14769 h h3 h7 h4 h6 h10 h5 h12 h11 t _x1 h1 h9
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h16 : ¬ p true 2 5 := fun t => c20473 h h15 t _x4 _x17 _x1 _x23 _x37
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h19 : ¬ p false 5 6 := fun t => c512 h _x4 _x1 h9 h3 t _x19
  have h20 : ¬ p false 2 3 := fun t => c18899 h t _x4 _x1 _x17 _x19
  have h21 : ¬ p false 1 6 := fun t => c540 h _x4 _x1 t h3 _x17 _x19
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h25 : ¬ p true 4 5 := fun t => c669 h h15 _x23 h14 h22 t _x37
  have h26 : ¬ p true 3 5 := fun t => c645 h h15 _x23 h17 h18 h22 t
  have h27 : ¬ p true 0 5 := fun t => c685 h t h15 _x37 h17 h14 h22
  have h28 : ¬ p true 1 4 := fun t => c221 h h15 _x23 h14 h24 t _x37
  have h29 : ¬ p true 0 1 := fun t => c187 h h15 t h24 h18 h17 h23
  exact c19564 h h8 h26 h18 h16 h25 h27 _x23 h15 h29 h28 _x37
theorem c20478 (_x4 : p false 0 4) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h2 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p false 0 6 := fun t => c590 h t _x4 h1 h0 _x17 h5
  have h7 : ¬ p false 4 6 := fun t => c528 h _x4 _x1 h0 _x17 h5 t
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c20476 h t _x4 _x17 _x1 _x23 _x37)
  have h9 : ¬ p false 0 3 := fun t => c19006 h t _x4 h1 h8 _x17
  have h10 : ¬ p false 3 4 := fun t => c18995 h _x4 t _x17 h8 _x1
  have h11 : ¬ p false 2 4 := fun t => c42 h _x4 _x1 h3 _x17 h8 t
  have h12 : ¬ p false 0 2 := fun t => c102 h _x4 t h8 _x17 h3 h1
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h14 : ¬ p false 2 6 := fun t => c14769 h h5 h9 h6 h10 h7 h8 h12 h11 t _x1 h1 h3
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h16 : ¬ p false 4 5 := fun t => c20477 h t _x4 _x17 _x1 _x23 _x37
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c1012 h h12 h9 t h6 h11 h10 h16 h7)
  have h19 : ¬ p true 5 6 := fun t => c669 h h13 _x23 h15 t h17 _x37
  have h20 : ¬ p false 5 6 := fun t => c588 h h18 _x4 h1 h3 h5 t
  exact c21 h h20 h19
theorem c20479 (_x14 : p false 2 5) (_x15 : p false 2 6) (_x17 : p false 3 5) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 4 := fun t => c832 h h0 _x9 t _x15 _x18 _x17
  have h2 : ¬ p false 0 2 := fun t => c292 h t _x1 h0 _x17 _x18 _x15
  have h3 : ¬ p false 4 6 := fun t => c19814 h t _x14 _x15 _x9 _x17
  have h4 : ¬ p false 0 6 := fun t => c19015 h t _x18 _x14 _x17 _x1
  have h5 : ¬ p false 0 3 := fun t => c288 h t _x1 h0 _x14 _x15 _x18
  have h6 : ¬ p false 3 4 := fun t => c840 h h0 _x9 t _x18 _x15 _x14
  exact c14769 h _x18 h5 h4 h6 h3 _x14 h2 h1 _x15 _x1 _x9 _x8
theorem c20480 (_x32 : p true 1 6) (_x33 : p true 2 3) (_x27 : ¬ p true 0 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x26 : p true 0 5) (_x36 : ¬ p true 2 6) (_x42 : p true 5 6) (_x24 : p true 0 3) (_x29 : ¬ p true 1 3) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : ¬ p true 1 4 := fun t => c565 h _x26 _x24 _x37 t _x32 _x42
  have h3 : ¬ p true 0 1 := fun t => c307 h _x24 t _x32 _x42 _x35 _x33
  exact c1396 h h3 _x29 h2 h0 _x27 _x36 h1 _x41
theorem c20481 (_x30 : ¬ p true 1 4) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 0 6 := fun t => c683 h t _x24 _x37 _x34 _x35 _x42
  have h2 : ¬ p true 4 6 := fun t => c657 h _x24 _x23 _x35 _x42 t _x37
  have h3 : ¬ p true 2 6 := fun t => c669 h _x24 _x23 t _x42 _x40 _x37
  have h4 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1396 h t h4 _x30 h0 h1 h3 h5 h2)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c16476 h _x42 h2 _x30 h0 _x34 _x23 t _x24 _x40 _x37 h1 h4)
  exact c33 h _x24 h6 h7 _x35 _x40 _x37
theorem c20482 (_x42 : p true 5 6) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h3 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p true 2 6 := fun t => c669 h _x24 _x23 t _x42 _x40 _x37
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c18908 h h6 h8 _x17 t _x1
  have h10 : ¬ p false 2 4 := fun t => c832 h h0 h2 t h8 h6 _x17
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h13 : ¬ p false 2 5 := fun t => c20479 h t h8 _x17 h2 _x1 h4 h6
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h15 : ¬ p true 4 6 := fun t => c657 h _x24 _x23 h14 _x42 t _x37
  have h16 : ¬ p true 0 6 := fun t => c683 h t _x24 _x37 h12 h14 _x42
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h18 : ¬ p false 2 3 := fun t => c846 h h0 h2 h17 h8 t _x17
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c20481 h t h14 h12 _x42 _x40 _x24 _x23 _x37)
  have h21 : ¬ p true 1 2 := fun t => c123 h h11 _x24 _x37 h20 t h14
  have h22 : ¬ p true 0 1 := fun t => c55 h _x24 t h20 _x40 h14 h19
  exact c1406 h h22 h21 h3 h1 h16 h7 h5 h15
theorem c20483 (_x30 : p true 1 4) (_x33 : p true 2 3) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x26 : p true 0 5) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x29 : ¬ p true 1 3) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : ¬ p true 1 2 := fun t => c123 h _x26 _x24 _x37 _x30 t _x35
  have h3 : ¬ p true 0 1 := fun t => c55 h _x24 t _x30 _x40 _x35 _x33
  exact c1402 h h3 h2 _x29 h0 _x36 h1 _x41 _x42
theorem c20484 (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x26 : p true 0 5) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x17 : p false 3 5) (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : ¬ p false 2 3 := fun t => c19021 h h3 h1 t _x17 _x9
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p true 1 4 := fun t => c20483 h t h5 _x41 _x35 _x26 _x36 _x42 _x40 _x24 _x29 _x37
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c1387 h t _x29 h6 h0 _x36 h2 _x41 _x42)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1392 h t _x29 h6 h0 _x36 h2 _x41 _x42)
  exact c33 h _x24 h8 h7 _x35 _x40 _x37
theorem c20485 (_x22 : p true 0 1) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x17 : p false 3 5) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x29 : ¬ p true 1 3) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p false 0 5 := fun t => c18908 h h3 h4 _x17 t _x1
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p false 2 5 := fun t => c20479 h t h4 _x17 _x9 _x1 h7 h3
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20484 h t h9 h6 _x36 _x42 _x40 _x24 _x17 _x9 _x29 _x37)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h12 : ¬ p false 2 4 := fun t => c816 h _x9 h7 _x17 h11 h4 t
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h14 : ¬ p false 0 3 := fun t => c18985 h h11 t _x1 h4 _x17
  have h15 : ¬ p false 3 4 := fun t => c18981 h h11 t _x17 h4 _x9
  have h16 : ¬ p false 0 2 := fun t => c292 h t _x1 h1 _x17 h3 h4
  have h17 : ¬ p true 1 2 := fun t => c33 h _x24 _x22 t h9 _x40 _x37
  have h18 : ¬ p true 1 6 := fun t => c423 h h6 _x22 t h10 h13 h9
  have h19 : p true 0 6 := Classical.byContradiction (fun t => c1390 h h17 _x29 _x30 h0 t _x36 h2 _x42)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h21 : ¬ p true 2 3 := fun t => c731 h h19 h6 h9 t _x37 h10
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h21)
  have h23 : ¬ p false 0 6 := fun t => c290 h t _x1 h1 _x17 h22 h4
  have h24 : ¬ p false 4 6 := fun t => c19021 h t h11 h22 _x17 _x9
  exact c14768 h h22 h14 h23 h15 h24 h16 h12 _x17 h20 h4 _x1 _x9
theorem c20486 (_x12 : p false 2 3) (_x2 : ¬ p false 0 2) (_x13 : ¬ p false 2 4) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x9 : p false 1 4) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 3 := fun t => c18985 h _x21 t _x1 _x15 _x17
  have h2 : ¬ p false 3 4 := fun t => c18981 h _x21 t _x17 _x15 _x9
  have h3 : ¬ p false 0 6 := fun t => c290 h t _x1 h0 _x17 _x12 _x15
  have h4 : ¬ p false 4 6 := fun t => c19021 h t _x21 _x12 _x17 _x9
  exact c1012 h _x2 h1 _x5 h3 _x13 h2 _x19 h4
theorem c20487 (_x30 : ¬ p true 1 4) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x17 : p false 3 5) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x29 : ¬ p true 1 3) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p false 2 5 := fun t => c20479 h t h4 _x17 _x9 _x1 h3 h2
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h8 : ¬ p false 2 4 := fun t => c816 h _x9 h3 _x17 h7 h4 t
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h10 : ¬ p false 0 5 := fun t => c18908 h h2 h4 _x17 t _x1
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : ¬ p true 0 1 := fun t => c20485 h t _x30 _x36 _x42 _x40 _x24 _x17 _x9 _x1 _x29 _x37
  exact c14593 h _x40 h6 _x29 h12 h0 h9 _x42 h11 _x27 _x24 _x30 _x37
theorem c20488 (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x19 : ¬ p false 4 5) (_x24 : p true 0 3) (_x17 : p false 3 5) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x29 : ¬ p true 1 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : ¬ p false 0 5 := fun t => c18908 h h6 h7 _x17 t _x1
  have h9 : ¬ p false 2 4 := fun t => c816 h _x9 h4 _x17 h2 h7 t
  have h10 : ¬ p false 0 2 := fun t => c292 h t _x1 h0 _x17 h6 h7
  have h11 : ¬ p false 2 5 := fun t => c20479 h t h7 _x17 _x9 _x1 h4 h6
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20484 h t h13 h12 _x36 _x42 h3 _x24 _x17 _x9 _x29 _x37)
  have h15 : ¬ p false 2 3 := fun t => c20486 h t h10 h9 h8 h7 h2 _x19 _x17 _x9 _x1
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h17 : ¬ p true 0 6 := fun t => c731 h t h12 h13 h16 _x37 h14
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c20487 h t h17 _x36 _x42 h3 _x24 _x17 _x9 _x1 _x29 _x37)
  have h19 : ¬ p true 1 2 := fun t => c123 h h12 _x24 _x37 h18 t h13
  have h20 : ¬ p true 0 1 := fun t => c55 h _x24 t h18 h3 h13 h16
  exact c1405 h h20 h19 _x29 h1 h17 _x36 h5 _x42
theorem c20489 (_x5 : p false 0 5) (_x16 : ¬ p false 3 4) (_x12 : ¬ p false 2 3) (_x6 : p false 0 6) (_x19 : ¬ p false 4 5) (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 5 := fun t => c19015 h _x6 _x18 t _x17 _x1
  have h2 : ¬ p false 0 2 := fun t => c19013 h h0 _x6 _x18 _x17 t
  have h3 : ¬ p false 2 6 := fun t => c18908 h _x18 t _x17 _x5 _x1
  have h4 : ¬ p false 4 6 := fun t => c614 h _x6 _x5 _x17 _x8 _x9 t
  exact c1468 h h2 _x12 h1 h3 _x4 _x16 _x19 h4
theorem c20490 (_x30 : p true 1 4) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) (_x27 : ¬ p true 0 6) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x42 : ¬ p true 5 6) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x29 : ¬ p true 1 3) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : ¬ p true 1 2 := fun t => c123 h _x26 _x24 _x37 _x30 t _x35
  have h3 : ¬ p true 0 1 := fun t => c55 h _x24 t _x30 _x40 _x35 _x33
  exact c1403 h h3 h2 _x29 h0 _x27 h1 _x41 _x42
theorem c20491 (_x35 : p true 2 5) (_x33 : p true 2 3) (_x42 : ¬ p true 5 6) (_x19 : ¬ p false 4 5) (_x24 : p true 0 3) (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x29 : ¬ p true 1 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c20488 h t _x42 _x19 _x24 _x17 _x9 _x1 _x29 _x37)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p true 0 6 := fun t => c687 h t _x24 _x37 h4 _x35 h2
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : ¬ p false 2 3 := fun t => c18975 h h9 h3 t _x17 _x1
  have h11 : ¬ p false 3 4 := fun t => c514 h h9 _x1 _x9 t _x17 h3
  have h12 : ¬ p false 0 5 := fun t => c20489 h t h11 h10 h9 _x19 _x4 _x17 _x9 _x1 h5 h7
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : ¬ p true 4 6 := fun t => c689 h h13 _x24 _x37 t h2 _x35
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h16 : ¬ p false 2 4 := fun t => c19014 h h0 h15 h7 t _x17
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h18 : ¬ p true 1 4 := fun t => c20490 h t h14 h13 h8 _x35 _x33 _x42 h4 _x24 _x29 _x37
  have h19 : p true 1 2 := Classical.byContradiction (fun t => c1388 h t _x29 h18 h1 h8 h6 h14 _x42)
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c14593 h h4 _x35 _x29 t h1 h17 _x42 h13 h8 _x24 h18 _x37)
  exact c33 h _x24 h20 h19 _x35 h4 _x37
theorem c20492 (_x22 : p true 0 1) (_x30 : ¬ p true 1 4) (_x26 : ¬ p true 0 5) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x42 : ¬ p true 5 6) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h1 : ¬ p true 1 6 := fun t => c181 h _x24 _x22 t _x36 _x34 _x37
  have h2 : ¬ p true 1 2 := fun t => c153 h _x24 _x22 t _x36 _x41 _x37
  exact c16741 h _x40 _x26 _x42 _x30 h1 _x23 _x24 h2 _x37 _x36 _x41 h0 _x27
theorem c20493 (_x30 : ¬ p true 1 4) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x33 : p true 2 3) (_x36 : p true 2 6) (_x42 : ¬ p true 5 6) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 0 5 := fun t => c679 h t _x24 _x33 _x36 _x41 _x40
  have h1 : ¬ p true 3 5 := fun t => c665 h _x24 _x23 _x36 _x41 _x40 t
  have h2 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h3 : ¬ p true 0 1 := fun t => c20492 h t _x30 h0 _x34 _x27 _x41 _x36 _x42 _x40 _x24 _x23 _x37
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c14749 h _x33 _x35 h2 t _x27 _x36 h3 _x42 _x34 _x24 _x30 _x37)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c1360 h h3 t h2 _x30 h0 _x35 h1 _x42)
  exact c201 h _x24 _x23 h5 h4 _x41 _x37
theorem c20494 (_x33 : p true 2 3) (_x19 : ¬ p false 4 5) (_x24 : p true 0 3) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 5 6 := fun t => c20482 h t h2 _x24 _x17 _x1 _x23 _x37
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c20488 h t h3 _x19 _x24 _x17 h1 _x1 h0 _x37)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h6 : ¬ p false 0 4 := fun t => c20478 h t _x17 _x1 _x23 _x37
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h8 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p true 2 5 := fun t => c20491 h t _x33 h3 _x19 _x24 h6 _x17 h1 _x1 h0 _x37
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : ¬ p false 4 6 := fun t => c19020 h t h9 h1 _x17 h11
  have h13 : ¬ p false 0 6 := fun t => c19015 h t h9 h11 _x17 _x1
  have h14 : ¬ p false 2 4 := fun t => c824 h h1 h7 h9 h5 h11 t
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h18 : ¬ p true 3 5 := fun t => c665 h _x24 _x23 h4 h15 h2 t
  have h19 : ¬ p true 0 5 := fun t => c679 h t _x24 _x33 h4 h15 h2
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c20493 h t h17 h16 h15 h10 _x33 h4 h3 h2 _x24 _x23 _x37)
  have h21 : ¬ p true 0 1 := fun t => c171 h h16 t h20 _x37 _x33 h4
  exact c19938 h _x24 h2 _x33 h19 h4 h18 h3 h21 h16 h17 h20 _x37
theorem c20495 (_x19 : ¬ p false 4 5) (_x24 : p true 0 3) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h2 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : ¬ p true 5 6 := fun t => c20482 h t h5 _x24 _x17 _x1 _x23 _x37
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c20488 h t h6 _x19 _x24 _x17 h1 _x1 h2 _x37)
  have h9 : ¬ p true 2 3 := fun t => c20494 h t _x19 _x24 _x17 _x1 _x23 _x37
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : ¬ p false 2 4 := fun t => c828 h h0 h1 t h10 h4 h7
  have h12 : ¬ p false 4 6 := fun t => c19021 h t h7 h10 _x17 h1
  have h13 : ¬ p false 0 5 := fun t => c18897 h h4 h7 _x1 h10 t
  have h14 : ¬ p false 0 2 := fun t => c296 h t _x1 h0 h7 h4 h10
  have h15 : ¬ p false 0 6 := fun t => c18975 h t h7 h10 _x17 _x1
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h18 : ¬ p true 2 5 := fun t => c689 h h17 _x24 _x37 h16 h8 t
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h20 : ¬ p false 0 3 := fun t => c18984 h h4 h7 h19 t _x1
  have h21 : ¬ p false 3 4 := fun t => c18987 h h4 h7 h1 t h19
  exact c1012 h h14 h20 h13 h15 h11 h21 _x19 h12
theorem c20496 (_x30 : p true 1 4) (_x41 : p true 4 6) (_x33 : p true 2 3) (_x26 : p true 0 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 4 5 := fun t => c741 h _x27 _x26 t _x37 _x33 _x36
  have h1 : ¬ p true 1 2 := fun t => c243 h _x27 _x24 _x37 _x30 t _x36
  have h2 : ¬ p true 1 6 := fun t => c221 h _x24 _x23 _x36 t _x30 _x37
  have h3 : ¬ p true 0 1 := fun t => c171 h _x27 t _x30 _x37 _x33 _x36
  exact c20464 h _x26 h0 h3 _x33 h1 _x41 _x25 h2 _x24 _x36 _x23 _x37
theorem c20497 (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x35 : ¬ p true 2 5) (_x41 : p true 4 6) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x42 : ¬ p true 5 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c14749 h _x33 _x35 h0 t _x27 _x36 _x22 _x42 _x34 _x24 _x30 _x37)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c1357 h _x22 t h0 _x30 _x35 _x38 _x40 _x42)
  exact c201 h _x24 _x23 h2 h1 _x41 _x37
theorem c20498 (_x41 : p true 4 6) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x42 : ¬ p true 5 6) (_x26 : p true 0 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 3 5 := fun t => c737 h _x27 _x26 t _x37 _x34 _x36
  have h1 : ¬ p true 4 5 := fun t => c741 h _x27 _x26 t _x37 _x33 _x36
  have h2 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h3 : ¬ p true 2 5 := fun t => c731 h _x27 _x26 t _x33 _x37 _x41
  have h4 : ¬ p true 1 4 := fun t => c20496 h t _x41 _x33 _x26 _x36 _x27 _x24 _x25 _x23 _x37
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c20497 h t h4 h3 _x41 h0 h1 _x34 _x33 _x42 _x36 _x27 _x24 _x23 _x37)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c16735 h _x33 h0 h1 h4 h3 t _x37 _x23 _x26 _x41 h2 h5)
  exact c153 h _x24 h5 h6 _x36 _x41 _x37
theorem c20499 (_x42 : ¬ p true 5 6) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c20495 h t _x24 _x17 _x1 _x23 _x37)
  have h4 : ¬ p false 2 6 := fun t => c19022 h h2 h1 t h3 _x17
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : ¬ p false 0 6 := fun t => c518 h t _x1 h2 h3 _x17 h1
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : ¬ p false 0 4 := fun t => c20478 h t _x17 _x1 _x23 _x37
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h13 : ¬ p false 2 3 := fun t => c18895 h h1 h12 h2 h3 t
  have h14 : ¬ p false 0 3 := fun t => c520 h t _x1 h2 h3 h12 h1
  have h15 : ¬ p false 2 4 := fun t => c18988 h h1 h12 h3 t h11
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h18 : ¬ p true 4 6 := fun t => c20498 h t h17 h16 _x42 _x26 h5 h7 _x24 h9 _x23 _x37
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h20 : ¬ p false 0 5 := fun t => c522 h t _x1 h2 h19 h1 _x17
  have h21 : ¬ p false 2 5 := fun t => c19020 h h19 h1 h2 _x17 t
  exact c912 h h14 h8 h20 h6 h13 h15 h21 h4
theorem c20500 (_x26 : p true 0 5) (_x24 : p true 0 3) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c20495 h t _x24 _x17 _x1 _x23 _x37)
  have h5 : ¬ p false 2 6 := fun t => c19022 h h3 h2 t h4 _x17
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : ¬ p false 0 4 := fun t => c20478 h t _x17 _x1 _x23 _x37
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c20499 h t _x26 _x24 _x17 _x1 _x23 _x37)
  have h12 : ¬ p true 2 4 := fun t => c685 h _x26 _x24 _x37 t h6 h11
  have h13 : ¬ p true 2 3 := fun t => c717 h _x26 h8 _x37 t h6 h11
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h16 : ¬ p false 4 6 := fun t => c19014 h h0 t h2 h14 _x17
  have h17 : ¬ p false 0 3 := fun t => c19026 h _x1 t h4 h14 _x17
  have h18 : ¬ p false 1 6 := fun t => c18955 h h2 h14 h4 t _x17
  have h19 : ¬ p false 0 2 := fun t => c44 h t _x1 h10 _x17 h4 h14
  have h20 : ¬ p false 0 5 := fun t => c46 h t _x1 h3 h14 h15 _x17
  exact c19719 h h16 h19 h4 h20 h17 h7 _x17 h18 h10 h14 h3
theorem c20501 (_x12 : p false 2 3) (_x24 : p true 0 3) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c20495 h t _x24 _x17 _x1 _x23 _x37)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p true 0 5 := fun t => c20500 h t _x24 _x17 _x1 _x23 _x37
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 4 6 := fun t => c510 h h6 _x1 h4 h2 t h0
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h10 : ¬ p false 2 6 := fun t => c19022 h h9 h2 t h0 _x17
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p false 0 6 := fun t => c518 h t _x1 h9 h0 _x17 h2
  have h13 : ¬ p false 0 4 := fun t => c20478 h t _x17 _x1 _x23 _x37
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p false 5 6 := fun t => c18895 h h2 t h9 h0 _x12
  have h16 : ¬ p false 0 2 := fun t => c56 h t _x1 h9 h0 _x17 _x12
  have h17 : ¬ p false 0 3 := fun t => c18919 h h9 _x12 t h6 h0
  have h18 : ¬ p false 3 4 := fun t => c18939 h _x12 t h6 h0 _x1
  have h19 : ¬ p false 2 4 := fun t => c34 h h6 _x1 h4 _x12 t h0
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h22 : ¬ p true 4 5 := fun t => c669 h _x24 _x23 h11 h20 t _x37
  have h23 : ¬ p true 3 5 := fun t => c667 h h14 _x23 h11 h20 t _x37
  have h24 : ¬ p true 2 5 := fun t => c19563 h t h6 h20 _x17 _x23 h17 h21 h9 _x37
  have h25 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h24)
  have h26 : ¬ p false 1 6 := fun t => c14753 h h2 h18 h16 h12 h17 h19 _x12 h25 t h7 _x1 h9
  have h27 : p true 1 6 := Classical.byContradiction (fun t => c11 h h26 t)
  have h28 : ¬ p true 1 4 := fun t => c221 h _x24 _x23 h11 h27 t _x37
  have h29 : ¬ p true 0 1 := fun t => c181 h _x24 t h27 h11 h21 _x37
  exact c19564 h h3 h23 h8 h24 h22 h5 _x23 _x24 h29 h28 _x37
theorem c20502 (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x41 : p true 4 6) (_x26 : ¬ p true 0 5) (_x36 : p true 2 6) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c19564 h h0 _x38 _x41 _x35 _x40 _x26 _x23 _x24 t _x30 _x37)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c1341 h t h0 _x30 _x32 _x26 _x35 _x38 _x40)
  exact c153 h _x24 h1 h2 _x36 _x41 _x37
theorem c20503 (_x32 : ¬ p true 1 6) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : ¬ p true 0 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c20502 h t _x32 _x35 _x38 _x40 _x41 _x26 _x36 _x24 _x23 _x37)
  have h2 : ¬ p true 1 2 := fun t => c243 h _x27 _x24 _x37 h1 t _x36
  have h3 : ¬ p true 0 1 := fun t => c171 h _x27 t h1 _x37 _x33 _x36
  exact c1356 h h3 h2 h0 _x32 _x26 _x35 _x38 _x40
theorem c20504 (_x42 : p true 5 6) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : ¬ p true 0 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h1 : ¬ p true 4 5 := fun t => c669 h _x24 _x23 _x36 _x42 t _x37
  have h2 : ¬ p true 3 5 := fun t => c667 h _x25 _x23 _x36 _x42 t _x37
  have h3 : ¬ p true 2 5 := fun t => c657 h _x24 _x23 t _x42 _x41 _x37
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c20503 h t h3 h2 h1 _x33 _x41 _x26 _x36 _x27 _x24 _x23 _x37)
  have h5 : ¬ p true 0 1 := fun t => c189 h _x23 t h4 _x41 _x37 _x33
  exact c18875 h _x27 _x37 h5 h1 _x26 h0 _x33 _x25 h4 h3 h2 _x23
theorem c20506 (_x32 : ¬ p true 1 6) (_x35 : ¬ p true 2 5) (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x26 : ¬ p true 0 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x37 : p true 3 4) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c20292 h _x40 _x26 _x36 _x22 _x32 _x42 t _x25 _x27 _x29 _x37)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c14749 h _x33 _x35 _x29 _x32 _x27 _x36 _x22 _x42 _x34 _x24 t _x37)
  exact c243 h _x27 _x24 _x37 h1 h0 _x36
theorem c20507 (_x35 : ¬ p true 2 5) (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : ¬ p true 0 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 5 6 := fun t => c20504 h t _x33 _x41 _x26 _x36 _x27 _x24 _x25 _x23 _x37
  have h1 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c20506 h t _x35 _x22 _x40 _x34 h0 _x33 _x26 _x36 _x27 _x24 _x25 h1 _x37)
  have h3 : ¬ p true 1 4 := fun t => c221 h _x24 _x23 _x36 h2 t _x37
  have h4 : ¬ p true 1 2 := fun t => c201 h _x24 _x23 t h2 _x41 _x37
  exact c1359 h _x22 h4 h1 h3 _x26 _x35 _x40 h0
theorem c20508 (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : ¬ p true 0 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 5 6 := fun t => c20504 h t _x33 _x41 _x26 _x36 _x27 _x24 _x25 _x23 _x37
  have h1 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c20507 h t _x22 _x40 _x34 _x33 _x41 _x26 _x36 _x27 _x24 _x25 _x23 _x37)
  have h3 : ¬ p true 3 5 := fun t => c719 h _x27 _x25 _x37 t h2 _x36
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c19581 h _x27 h1 _x40 _x26 _x41 h2 h0 _x23 _x24 _x22 _x36 t _x37)
  have h5 : ¬ p true 1 2 := fun t => c243 h _x27 _x24 _x37 h4 t _x36
  have h6 : ¬ p true 1 6 := fun t => c221 h _x24 _x23 _x36 t h4 _x37
  exact c1353 h _x22 h5 h1 h6 _x26 h3 _x40 h0
theorem c20509 (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : ¬ p true 0 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 5 6 := fun t => c20504 h t _x33 _x41 _x26 _x36 _x27 _x24 _x25 _x23 _x37
  have h1 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c20508 h t _x40 _x34 _x33 _x41 _x26 _x36 _x27 _x24 _x25 _x23 _x37)
  have h3 : ¬ p true 1 4 := fun t => c171 h _x27 h2 t _x37 _x33 _x36
  have h4 : ¬ p true 1 6 := fun t => c181 h _x24 h2 t _x36 _x34 _x37
  have h5 : ¬ p true 1 2 := fun t => c153 h _x24 h2 t _x36 _x41 _x37
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c1338 h h5 h1 h3 h4 _x26 t _x40 h0)
  exact c19510 h _x24 _x25 h5 _x27 h6 h1 h2 _x34 _x36 h3 _x37
theorem c20510 (_x24 : p true 0 3) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 0 4 := fun t => c20478 h t _x17 _x1 _x23 _x37
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h3 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c20495 h t _x24 _x17 _x1 _x23 _x37)
  have h8 : ¬ p false 0 6 := fun t => c518 h t _x1 h2 h7 _x17 h6
  have h9 : ¬ p false 2 6 := fun t => c19022 h h2 h6 t h7 _x17
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h12 : ¬ p true 0 5 := fun t => c20500 h t _x24 _x17 _x1 _x23 _x37
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 4 6 := fun t => c510 h h13 _x1 h4 h6 t h7
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : ¬ p false 2 3 := fun t => c20501 h t _x24 _x17 _x1 _x23 _x37
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h18 : ¬ p true 5 6 := fun t => c20504 h t h17 h15 h12 h11 h10 _x24 h1 _x23 _x37
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h20 : ¬ p false 2 4 := fun t => c18988 h h6 h19 h7 t h4
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c20509 h t h21 h17 h15 h12 h11 h10 _x24 h1 _x23 _x37)
  have h23 : ¬ p true 2 5 := fun t => c687 h h10 _x24 _x37 h22 t h11
  have h24 : ¬ p true 3 5 := fun t => c725 h h10 h1 h22 t h17 h11
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c20493 h t h21 h10 h15 h23 h17 h11 h18 h22 _x24 _x23 _x37)
  have h26 : ¬ p true 0 1 := fun t => c171 h h10 t h25 _x37 h17 h11
  exact c19938 h _x24 h22 h17 h12 h11 h24 h18 h26 h10 h21 h25 _x37
theorem c20511 (_x21 : p false 5 6) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x4 : ¬ p false 0 4) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : ¬ p false 4 5 := fun t => c520 h _x3 _x1 _x9 t _x21 _x18
  have h1 : ¬ p false 0 2 := fun t => c18917 h _x5 _x18 t _x8 _x21
  have h2 : ¬ p false 3 4 := fun t => c516 h _x5 _x1 _x9 t _x18 _x21
  have h3 : ¬ p false 2 3 := fun t => c18897 h _x18 _x21 _x1 t _x5
  have h4 : ¬ p false 2 5 := fun t => c18984 h _x18 _x21 t _x3 _x1
  exact c1468 h h1 h3 h4 _x15 _x4 h2 h0 _x20
theorem c20512 (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 4 5 := fun t => c518 h _x6 _x1 _x9 t _x17 _x18
  have h2 : ¬ p false 2 3 := fun t => c18918 h h0 _x6 _x5 _x18 t
  have h3 : ¬ p false 3 4 := fun t => c612 h _x6 _x5 h0 _x9 t _x18
  exact c20489 h _x5 h3 h2 _x6 h1 _x4 _x17 _x9 _x1 _x8 _x18
end A5.SevenCert
