import A5Seven010
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c2215 (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x34 : p true 2 4) (_x28 : ¬ p true 1 2) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 1 := fun t => c503 h _x27 t _x29 _x37 _x40 _x42
  have h1 : ¬ p true 0 5 := fun t => c611 h _x27 t _x31 _x29 _x37 _x41
  have h2 : ¬ p true 0 3 := fun t => c555 h _x27 t _x29 _x31 _x40 _x41
  have h3 : ¬ p true 2 5 := fun t => c823 h _x31 _x29 _x39 _x41 _x34 t
  have h4 : ¬ p true 2 3 := fun t => c793 h _x31 _x29 t _x34 _x41 _x42
  exact c959 h h0 h2 _x25 h1 _x28 h4 h3 _x36
theorem c2216 (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x25 : ¬ p true 0 4) (_x34 : p true 2 4) (_x28 : ¬ p true 1 2) (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x42 : p true 5 6) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c908 h _x23 _x24 _x25 _x26 _x28 _x30 _x31 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c959 h _x22 _x24 _x25 _x26 _x28 _x33 t _x36)
  exact c803 h h0 _x29 _x37 _x34 h1 _x42
theorem c2217 (_x33 : ¬ p true 2 3) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x25 : ¬ p true 0 4) (_x34 : p true 2 4) (_x28 : ¬ p true 1 2) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c2216 h t _x33 _x26 _x31 _x25 _x34 _x28 _x22 _x23 _x29 _x30 _x36 _x37 _x42)
  have h9 : ¬ p true 2 5 := fun t => c691 h _x27 h8 _x38 t _x34 _x41
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : ¬ p false 0 6 := fun t => c470 h t h2 h5 h1 h10 h6
  have h12 : ¬ p false 1 6 := fun t => c472 h h0 h2 h5 t h6 h10
  exact c2057 h h7 h11 h12 h1 h4 h0 h5 h3 h2 h10
theorem c2218 (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x25 : ¬ p true 0 4) (_x34 : p true 2 4) (_x28 : ¬ p true 1 2) (_x27 : p true 0 6) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 1 := fun t => c503 h _x27 t _x29 _x37 _x40 _x42
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c2217 h t _x26 _x31 _x25 _x34 _x28 h0 _x27 _x23 _x29 _x30 _x36 _x37 _x38 _x41 _x42)
  have h2 : ¬ p true 1 6 := fun t => c791 h t _x29 h1 _x34 _x40 _x42
  have h3 : ¬ p true 0 3 := fun t => c671 h _x27 t h1 _x34 _x40 _x42
  exact c908 h _x23 h3 _x25 _x26 _x28 _x30 _x31 h2
theorem c2219 (_x25 : ¬ p true 0 4) (_x23 : ¬ p true 0 2) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c2214 h t _x23 _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h1 : ¬ p true 1 2 := fun t => c2209 h t _x23 _x30 _x37 _x38 _x39 _x40 _x41 _x42
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c2155 h t _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c2206 h t _x23 _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h4 : ¬ p true 0 1 := fun t => c503 h h3 t h2 _x37 _x40 _x42
  have h5 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h6 : ¬ p true 1 5 := fun t => c2215 h t _x25 h0 h1 h3 h2 h5 _x37 _x39 _x40 _x41 _x42
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c2218 h t h6 _x25 h0 h1 h3 _x23 h2 _x30 h5 _x37 _x38 _x40 _x41 _x42)
  have h8 : ¬ p true 2 3 := fun t => c739 h h3 h7 _x40 h0 t _x39
  have h9 : ¬ p true 2 5 := fun t => c733 h h3 h7 t h0 _x37 _x39
  have h10 : ¬ p true 1 6 := fun t => c621 h h3 h7 _x40 _x37 h2 t
  exact c1194 h h4 _x30 h6 h10 _x23 h8 h9 h5
theorem c2220 (_x23 : ¬ p true 0 2) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c2155 h t _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h1 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c2206 h t _x23 _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h3 : ¬ p true 0 1 := fun t => c503 h h2 t h0 _x37 _x40 _x42
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c2214 h t _x23 _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c2219 h t _x23 _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h6 : ¬ p true 1 6 := fun t => c605 h h2 h5 _x40 _x38 h0 t
  have h7 : ¬ p true 1 5 := fun t => c603 h h2 h5 _x40 t h0 _x39
  have h8 : ¬ p true 2 3 := fun t => c707 h h2 h5 h4 t _x38 _x42
  have h9 : ¬ p true 2 5 := fun t => c711 h h2 h5 h4 t _x38 _x39
  exact c1194 h h3 _x30 h7 h6 _x23 h8 h9 h1
theorem c2221 (_x25 : p true 0 4) (_x34 : ¬ p true 2 4) (_x33 : ¬ p true 2 3) (_x22 : ¬ p true 0 1) (_x35 : ¬ p true 2 5) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) : False := by
  have h0 : ¬ p true 1 6 := fun t => c605 h _x27 _x25 _x40 _x38 _x29 t
  have h1 : ¬ p true 1 5 := fun t => c603 h _x27 _x25 _x40 t _x29 _x39
  exact c1192 h _x22 _x30 h1 h0 _x33 _x34 _x35 _x36
theorem c2222 (_x31 : ¬ p true 1 5) (_x4 : p false 0 4) (_x7 : p false 1 2) (_x34 : ¬ p true 2 4) (_x33 : ¬ p true 2 3) (_x22 : ¬ p true 0 1) (_x35 : ¬ p true 2 5) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x40 : p true 4 5) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c1192 h _x22 _x30 _x31 t _x33 _x34 _x35 _x36)
  have h7 : ¬ p false 0 6 := fun t => c470 h t _x4 h3 h5 h2 h4
  have h8 : ¬ p true 0 5 := fun t => c621 h _x27 t _x40 _x37 _x29 h6
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 1 6 := fun t => c472 h h9 _x4 h3 t h4 h2
  exact c2057 h h0 h7 h10 h5 h1 h9 h3 _x7 _x4 h2
theorem c2223 (_x27 : p true 0 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2220 h t _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c2155 h t _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h2 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h3 : ¬ p true 2 5 := fun t => c651 h _x27 h0 t _x40 _x37 _x39
  have h4 : ¬ p true 1 2 := fun t => c311 h _x27 h0 t h1 _x38 _x42
  have h5 : ¬ p true 0 1 := fun t => c503 h _x27 t h1 _x37 _x40 _x42
  have h6 : ¬ p true 2 3 := fun t => c627 h _x27 h0 t _x38 _x40 _x41
  have h7 : ¬ p true 2 4 := fun t => c635 h _x27 h0 t _x37 _x38 _x42
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h9 : ¬ p true 0 4 := fun t => c2221 h t h7 h6 h5 h3 _x27 h1 _x30 h2 _x38 _x39 _x40
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c2222 h t h10 h8 h7 h6 h5 h3 _x27 h1 _x30 h2 _x37 _x40)
  have h12 : ¬ p true 0 5 := fun t => c611 h _x27 t h11 h1 _x37 _x41
  have h13 : ¬ p true 0 3 := fun t => c555 h _x27 t h1 h11 _x40 _x41
  exact c2044 h _x27 h5 h13 h12 h0 h4 h9 h3 _x37 _x38 _x39 _x40 _x42
theorem c2224 (_x35 : ¬ p true 2 5) (_x33 : ¬ p true 2 3) (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) (_x9 : p false 1 4) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : ¬ p false 3 4 := fun t => c170 h h1 h2 _x9 t h3 h0
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : ¬ p false 3 6 := fun t => c166 h h1 h2 _x9 h5 h3 t
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : ¬ p false 1 3 := fun t => c252 h h1 h7 _x9 t h3 h0
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c952 h _x22 t _x25 _x27 _x33 _x34 _x35 _x36)
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c942 h _x22 _x25 t _x27 _x33 _x34 _x35 _x36)
  have h12 : ¬ p false 4 5 := fun t => c398 h h1 h2 _x9 t h9 h0
  have h13 : ¬ p false 5 6 := fun t => c394 h h1 h2 _x9 h5 h9 t
  have h14 : ¬ p false 1 5 := fun t => c470 h h1 h7 _x9 t h9 h0
  have h15 : ¬ p true 1 6 := fun t => c559 h h11 h10 _x29 t _x41 _x40
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : ¬ p false 0 5 := fun t => c472 h t h7 _x9 h16 h0 h9
  have h18 : ¬ p false 0 3 := fun t => c240 h h7 t h3 h0 h16 _x9
  exact c1674 h h18 h8 h4 h6 h17 h14 h12 h13
theorem c2225 (_x33 : ¬ p true 2 3) (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x23 : p true 0 2) (_x29 : p true 1 3) (_x9 : p false 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c2224 h t _x33 _x22 _x25 _x34 _x27 _x29 _x9 _x36 _x40 _x41)
  have h1 : ¬ p true 0 3 := fun t => c653 h t _x23 h0 _x40 _x41 _x39
  have h2 : ¬ p true 1 2 := fun t => c777 h _x29 t h0 _x42 _x41 _x37
  exact c955 h _x22 h1 _x25 _x27 h2 _x33 _x34 _x36
theorem c2226 (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x23 : p true 0 2) (_x29 : p true 1 3) (_x9 : p false 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c2225 h t _x22 _x25 _x34 _x27 _x23 _x29 _x9 _x36 _x37 _x39 _x40 _x41 _x42)
  have h5 : ¬ p true 1 2 := fun t => c745 h _x31 t h4 _x37 _x41 _x42
  have h6 : ¬ p true 0 5 := fun t => c631 h t _x23 h4 _x39 _x41 _x40
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  have h8 : ¬ p true 1 6 := fun t => c2203 h t h5 _x42 _x31 _x34 _x25 _x27 _x29 _x36 _x37 _x40 _x41
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c943 h _x22 _x25 h6 _x27 h5 _x34 t _x36)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h12 : ¬ p false 5 6 := fun t => c468 h h9 h0 _x9 h7 h3 t
  have h13 : ¬ p false 1 5 := fun t => c492 h h2 h9 t _x9 h1 h3
  have h14 : ¬ p false 4 5 := fun t => c498 h h2 h9 t _x9 h7 h3
  have h15 : ¬ p true 0 3 := fun t => c653 h t _x23 h10 _x40 _x41 _x39
  have h16 : ¬ p false 2 5 := fun t => c472 h h9 h0 _x9 h11 h3 t
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  exact c2184 h h17 h14 h12 h11 h16 h7 h13 h1 h0 h2 _x9 h3
theorem c2227 (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x23 : p true 0 2) (_x29 : p true 1 3) (_x9 : p false 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c2226 h t _x31 _x25 _x34 _x27 _x23 _x29 _x9 _x36 _x37 _x39 _x40 _x41 _x42)
  have h1 : ¬ p true 2 5 := fun t => c285 h _x23 h0 _x29 _x39 _x42 t
  have h2 : ¬ p true 2 3 := fun t => c69 h _x23 h0 _x31 _x40 _x37 t
  exact c2205 h h0 h2 h1 _x31 _x34 _x25 _x27 _x29 _x36 _x39 _x40 _x41
theorem c2228 (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x23 : p true 0 2) (_x29 : p true 1 3) (_x9 : p false 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p true 1 5 := fun t => c2227 h t _x25 _x42 _x34 _x27 _x23 _x29 _x9 _x36 _x37 _x39 _x40 _x41
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : ¬ p false 2 5 := fun t => c470 h h1 h3 _x9 h5 t h2
  have h7 : ¬ p false 0 5 := fun t => c492 h h1 t h5 _x9 h0 h2
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h10 : ¬ p true 0 3 := fun t => c653 h t _x23 h8 _x40 _x41 _x39
  have h11 : ¬ p true 1 2 := fun t => c777 h _x29 t h8 _x42 _x41 _x37
  have h12 : ¬ p true 0 1 := fun t => c285 h _x23 t _x29 _x39 _x42 h8
  have h13 : ¬ p true 2 3 := fun t => c625 h h9 _x23 t _x37 _x41 _x42
  exact c955 h h12 h10 _x25 _x27 h11 h13 _x34 _x36
theorem c2229 (_x31 : ¬ p true 1 5) (_x22 : ¬ p true 0 1) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x41 : p true 4 6) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c1192 h _x22 _x30 _x31 t _x33 _x34 _x35 _x36)
  have h5 : ¬ p false 0 5 := fun t => c492 h _x6 t h3 h1 h0 h2
  have h6 : ¬ p true 0 5 := fun t => c607 h t _x25 _x41 h4 _x29 _x38
  exact c5 h h5 h6
theorem c2230 (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 6 := fun t => c2223 h t _x30 _x37 _x38 _x39 _x40 _x41 _x42
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2220 h t _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c2155 h t _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c2228 h t _x34 h0 h2 h3 h4 h5 _x37 _x39 _x40 _x41 _x42)
  have h7 : ¬ p true 2 5 := fun t => c655 h h6 h2 t _x42 _x39 _x37
  have h8 : ¬ p true 2 3 := fun t => c629 h h6 h2 t _x38 _x42 _x41
  have h9 : ¬ p true 1 2 := fun t => c193 h h6 h2 t h3 _x39 _x41
  have h10 : ¬ p true 0 1 := fun t => c509 h h6 t h3 _x38 _x42 _x41
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c2229 h t h10 h8 h7 h6 _x34 h1 h3 _x30 h5 _x38 _x41)
  have h12 : ¬ p true 0 3 := fun t => c557 h h6 t h3 h11 _x42 _x41
  have h13 : ¬ p true 0 5 := fun t => c609 h t h6 _x41 _x39 h3 h11
  exact c948 h h10 h12 h13 h0 h9 _x34 h7 h5
theorem c2231 (_x25 : p true 0 4) (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 2 5 := fun t => c655 h _x25 _x23 t _x42 _x39 _x37
  have h1 : ¬ p true 2 3 := fun t => c629 h _x25 _x23 t _x38 _x42 _x41
  exact c949 h _x22 _x24 _x26 _x27 _x28 h1 h0 _x36
theorem c2232 (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c2155 h t _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2220 h t _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h5 : ¬ p true 0 6 := fun t => c2223 h t _x30 _x37 _x38 _x39 _x40 _x41 _x42
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c2230 h t _x30 _x37 _x38 _x39 _x40 _x41 _x42)
  have h8 : ¬ p true 0 5 := fun t => c637 h t h4 h7 _x37 _x39 _x42
  have h9 : ¬ p true 0 3 := fun t => c641 h t h4 h7 _x40 _x42 _x39
  have h10 : ¬ p true 1 2 := fun t => c765 h h3 t h7 _x41 _x42 _x38
  have h11 : ¬ p true 0 1 := fun t => c165 h h4 t h3 _x39 _x41 h7
  have h12 : ¬ p true 1 5 := fun t => c2166 h h7 h8 h9 t h11 h5 h3 h0 _x38 _x39 _x41 _x42
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h14 : ¬ p true 0 4 := fun t => c2231 h t h11 h10 h9 h8 h5 h4 h0 _x37 _x38 _x39 _x41 _x42
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c888 h h9 h14 h8 h5 h10 _x30 h12 t)
  have h17 : ¬ p false 2 5 := fun t => c470 h h6 h15 h2 h13 t h1
  have h18 : ¬ p true 2 5 := fun t => c803 h h16 h3 _x37 h7 t _x42
  exact c14 h h17 h18
theorem c2233 (_x23 : p true 0 2) (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : ¬ p true 1 2 := fun t => c765 h _x29 t _x34 _x41 _x42 _x38
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c2232 h t _x37 _x38 _x39 _x40 _x41 _x42)
  have h4 : ¬ p true 2 5 := fun t => c825 h h3 _x29 _x39 _x42 t _x34
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : ¬ p true 0 5 := fun t => c91 h t _x23 _x34 h3 _x29 _x38
  have h10 : ¬ p true 0 3 := fun t => c641 h t _x23 _x34 _x40 _x42 _x39
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c939 h h10 _x25 h9 _x27 h1 t h4 h7)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h14 : ¬ p true 1 5 := fun t => c2166 h _x34 h9 h10 t _x22 _x27 _x29 h7 _x38 _x39 _x41 _x42
  have h15 : ¬ p true 1 6 := fun t => c791 h t _x29 h12 _x34 _x40 _x42
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : ¬ p false 3 6 := fun t => c368 h h11 h13 t h8 h2 h16
  have h19 : ¬ p false 3 5 := fun t => c362 h h6 h13 t h16 h2 h8
  have h20 : ¬ p false 1 4 := fun t => c470 h h6 h0 t h16 h5 h8
  have h21 : ¬ p false 4 5 := fun t => c482 h h6 h0 t h16 h2 h8
  have h22 : ¬ p false 4 6 := fun t => c488 h h11 h0 t h8 h2 h16
  have h23 : ¬ p false 1 3 := fun t => c350 h h6 h13 t h16 h5 h8
  have h24 : ¬ p false 2 4 := fun t => c480 h h11 h0 t h8 h17 h16
  have h25 : ¬ p false 2 3 := fun t => c358 h h6 h13 t h5 h16 h17
  exact c1612 h h23 h25 h19 h18 h20 h24 h21 h22
theorem c2234 (_x3 : p false 0 3) (_x13 : ¬ p false 2 4) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x9 : ¬ p false 1 4) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x7 : p false 1 2) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 3 6 := fun t => c368 h _x5 _x3 t _x15 _x7 _x10
  have h1 : ¬ p false 3 5 := fun t => c362 h _x6 _x3 t _x10 _x7 _x15
  have h2 : ¬ p false 1 3 := fun t => c350 h _x6 _x3 t _x10 _x14 _x15
  have h3 : ¬ p false 2 3 := fun t => c358 h _x6 _x3 t _x14 _x10 _x11
  exact c1612 h h2 h3 h1 h0 _x9 _x13 _x19 _x20
theorem c2235 (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x3 : ¬ p false 0 3) (_x13 : ¬ p false 2 4) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x9 : ¬ p false 1 4) (_x10 : p false 1 5) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c1627 h _x3 _x8 _x12 t _x9 _x13 _x19 _x20)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c1632 h _x3 _x8 _x12 t _x9 _x13 _x19 _x20)
  exact c314 h _x6 _x2 _x7 _x10 h1 h0
theorem c2236 (_x12 : ¬ p false 2 3) (_x3 : ¬ p false 0 3) (_x13 : ¬ p false 2 4) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x9 : ¬ p false 1 4) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c2235 h t _x12 _x3 _x13 _x20 _x19 _x9 _x10 _x2 _x7 _x6)
  have h1 : ¬ p false 3 6 := fun t => c342 h _x5 _x2 _x15 t h0 _x10
  have h2 : ¬ p false 3 5 := fun t => c378 h _x6 _x5 t h0 _x7 _x15
  exact c1617 h _x3 _x12 h2 h1 _x9 _x13 _x19 _x20
theorem c2237 (_x26 : ¬ p true 0 5) (_x2 : p false 0 2) (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c944 h _x22 _x25 _x26 _x27 _x28 t _x35 _x36)
  have h8 : ¬ p true 1 5 := fun t => c793 h t _x29 h7 _x34 _x41 _x42
  have h9 : ¬ p true 1 6 := fun t => c791 h t _x29 h7 _x34 _x40 _x42
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h12 : ¬ p false 1 4 := fun t => c470 h h4 h1 t h10 h3 h5
  have h13 : ¬ p false 4 5 := fun t => c482 h h4 h1 t h10 h2 h5
  have h14 : ¬ p false 4 6 := fun t => c488 h h6 h1 t h5 h2 h10
  have h15 : ¬ p false 2 4 := fun t => c480 h h6 h1 t h5 h11 h10
  have h16 : ¬ p false 0 3 := fun t => c2234 h t h15 h14 h13 h12 h11 h10 h6 h2 h3 h4 h5
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c2236 h t h16 h15 h14 h13 h12 h10 h6 _x2 h2 h4 h5)
  have h18 : ¬ p false 3 6 := fun t => c286 h h4 h0 h10 h3 h17 t
  have h19 : ¬ p false 3 5 := fun t => c298 h h6 h0 h11 h5 h17 t
  have h20 : ¬ p false 1 3 := fun t => c372 h h4 h6 h10 t h17 h5
  exact c1622 h h16 h20 h19 h18 h12 h15 h13 h14
theorem c2238 (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : ¬ p true 1 2 := fun t => c765 h _x29 t _x34 _x41 _x42 _x38
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c2232 h t _x37 _x38 _x39 _x40 _x41 _x42)
  have h4 : ¬ p true 2 5 := fun t => c825 h h3 _x29 _x39 _x42 t _x34
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h10 : ¬ p true 0 2 := fun t => c2233 h t _x22 _x25 _x29 _x34 _x27 _x37 _x38 _x39 _x40 _x41 _x42
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c2237 h t h11 _x22 _x25 h1 h4 _x29 _x34 _x27 h7 _x40 _x41 _x42)
  have h13 : ¬ p true 0 3 := fun t => c553 h h12 t _x29 h3 _x41 _x42
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c954 h _x22 h13 _x25 _x27 h1 t h4 h7)
  have h16 : ¬ p true 1 5 := fun t => c793 h t _x29 h15 _x34 _x41 _x42
  have h17 : ¬ p true 1 6 := fun t => c791 h t _x29 h15 _x34 _x40 _x42
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : ¬ p false 1 4 := fun t => c470 h h6 h0 t h18 h5 h8
  have h21 : ¬ p false 4 5 := fun t => c482 h h6 h0 t h18 h2 h8
  have h22 : ¬ p false 4 6 := fun t => c408 h h0 h9 h18 h5 h8 t
  have h23 : ¬ p false 3 5 := fun t => c362 h h6 h14 t h18 h2 h8
  have h24 : ¬ p false 3 6 := fun t => c288 h h14 h9 h18 h5 h8 t
  have h25 : ¬ p false 1 3 := fun t => c350 h h6 h14 t h18 h5 h8
  have h26 : ¬ p false 2 4 := fun t => c478 h h6 h0 t h5 h18 h19
  have h27 : ¬ p false 2 3 := fun t => c358 h h6 h14 t h5 h18 h19
  exact c1612 h h25 h27 h23 h24 h20 h26 h21 h22
theorem c2239 (_x25 : ¬ p true 0 4) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 2 := fun t => c765 h _x29 t _x34 _x41 _x42 _x38
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h0)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c2232 h t _x37 _x38 _x39 _x40 _x41 _x42)
  have h3 : ¬ p true 2 5 := fun t => c825 h h2 _x29 _x39 _x42 t _x34
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c2238 h t _x25 _x29 _x34 _x27 _x37 _x38 _x39 _x40 _x41 _x42)
  have h10 : ¬ p true 0 5 := fun t => c511 h t h9 _x29 _x39 _x41 _x40
  have h11 : ¬ p true 0 3 := fun t => c521 h t h9 h2 _x40 _x42 _x39
  have h12 : ¬ p true 0 2 := fun t => c165 h t h9 _x29 _x39 _x41 _x34
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c939 h h11 _x25 h10 _x27 h0 t h3 h6)
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h17 : ¬ p true 1 5 := fun t => c793 h t _x29 h15 _x34 _x41 _x42
  have h18 : ¬ p true 1 6 := fun t => c791 h t _x29 h15 _x34 _x40 _x42
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h21 : ¬ p false 1 4 := fun t => c470 h h5 h8 t h19 h4 h7
  have h22 : ¬ p false 4 5 := fun t => c482 h h5 h8 t h19 h1 h7
  have h23 : ¬ p false 3 5 := fun t => c362 h h5 h14 t h19 h1 h7
  have h24 : ¬ p false 3 6 := fun t => c332 h h14 h16 h4 h19 h20 t
  have h25 : ¬ p false 1 3 := fun t => c350 h h5 h14 t h19 h4 h7
  have h26 : ¬ p false 4 6 := fun t => c488 h h13 h8 t h7 h1 h19
  have h27 : ¬ p false 2 4 := fun t => c478 h h5 h8 t h4 h19 h20
  have h28 : ¬ p false 2 3 := fun t => c358 h h5 h14 t h4 h19 h20
  exact c1612 h h25 h28 h23 h24 h21 h27 h22 h26
theorem c2240 (_x4 : p false 0 4) (_x10 : p false 1 5) (_x9 : ¬ p false 1 4) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x14 : p false 2 5) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x15 : p false 2 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p false 4 5 := fun t => c420 h _x4 _x1 _x11 _x15 _x14 t
  have h1 : ¬ p false 2 4 := fun t => c478 h _x6 _x4 t _x14 _x10 _x11
  have h2 : ¬ p false 4 6 := fun t => c486 h _x5 _x4 t _x11 _x7 _x14
  have h3 : ¬ p false 0 3 := fun t => c2234 h t h1 h2 h0 _x9 _x11 _x10 _x5 _x7 _x14 _x6 _x15
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p true 0 2 := fun t => c645 h h4 t _x34 _x41 _x42 _x38
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c2236 h t h3 h1 h2 h0 _x9 _x10 _x5 h6 _x7 _x6 _x15)
  have h8 : ¬ p false 3 6 := fun t => c286 h _x6 _x1 _x10 _x14 h7 t
  have h9 : ¬ p false 3 5 := fun t => c298 h _x5 _x1 _x11 _x15 h7 t
  have h10 : ¬ p false 1 3 := fun t => c372 h _x6 _x5 _x10 t h7 _x15
  exact c1622 h h3 h10 h9 h8 _x9 h1 h0 h2
theorem c2241 (_x12 : p false 2 3) (_x19 : ¬ p false 4 5) (_x3 : ¬ p false 0 3) (_x13 : ¬ p false 2 4) (_x4 : ¬ p false 0 4) (_x10 : p false 1 5) (_x9 : ¬ p false 1 4) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 3 6 := fun t => c286 h _x6 _x1 _x10 _x14 _x12 t
  have h1 : ¬ p false 3 5 := fun t => c298 h _x5 _x1 _x11 _x15 _x12 t
  have h2 : ¬ p false 1 3 := fun t => c372 h _x6 _x5 _x10 t _x12 _x15
  exact c1626 h _x3 h2 h1 h0 _x4 _x9 _x13 _x19
theorem c2242 (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x13 : ¬ p false 2 4) (_x4 : ¬ p false 0 4) (_x10 : p false 1 5) (_x9 : ¬ p false 1 4) (_x7 : p false 1 2) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c1631 h _x3 _x8 _x12 t _x4 _x9 _x13 _x19)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c1636 h _x3 _x8 _x12 t _x4 _x9 _x13 _x19)
  exact c314 h _x6 _x2 _x7 _x10 h1 h0
theorem c2243 (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x13 : ¬ p false 2 4) (_x4 : ¬ p false 0 4) (_x10 : p false 1 5) (_x9 : ¬ p false 1 4) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 2 3 := fun t => c2241 h t _x19 _x3 _x13 _x4 _x10 _x9 _x5 _x11 _x1 _x14 _x6 _x15
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c2242 h t h0 _x19 _x2 _x3 _x13 _x4 _x10 _x9 _x7 _x6)
  have h2 : ¬ p false 3 6 := fun t => c342 h _x5 _x2 _x15 t h1 _x10
  have h3 : ¬ p false 3 5 := fun t => c378 h _x6 _x5 t h1 _x7 _x15
  exact c1621 h _x3 h0 h3 h2 _x4 _x9 _x13 _x19
theorem c2244 (_x8 : p false 1 3) (_x12 : ¬ p false 2 3) (_x20 : ¬ p false 4 6) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x13 : ¬ p false 2 4) (_x4 : ¬ p false 0 4) (_x10 : p false 1 5) (_x9 : ¬ p false 1 4) (_x5 : p false 0 5) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 3 6 := fun t => c342 h _x5 _x2 _x15 t _x8 _x10
  have h1 : ¬ p false 3 5 := fun t => c378 h _x6 _x5 t _x8 _x7 _x15
  exact c1620 h _x3 _x12 h1 h0 _x4 _x9 _x13 _x20
theorem c2245 (_x12 : ¬ p false 2 3) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x13 : ¬ p false 2 4) (_x4 : ¬ p false 0 4) (_x10 : p false 1 5) (_x9 : ¬ p false 1 4) (_x5 : p false 0 5) (_x7 : p false 1 2) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c2244 h t _x12 _x20 _x2 _x3 _x13 _x4 _x10 _x9 _x5 _x7 _x6 _x15
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c1630 h _x3 h0 _x12 t _x4 _x9 _x13 _x20)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c1635 h _x3 h0 _x12 t _x4 _x9 _x13 _x20)
  exact c314 h _x6 _x2 _x7 _x10 h2 h1
theorem c2246 (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x15 : p false 2 6) (_x13 : ¬ p false 2 4) (_x4 : ¬ p false 0 4) (_x10 : p false 1 5) (_x9 : ¬ p false 1 4) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x14 : p false 2 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c2243 h t _x2 _x3 _x13 _x4 _x10 _x9 _x5 _x11 _x1 _x7 _x14 _x6 _x15)
  have h1 : ¬ p false 4 6 := fun t => c424 h _x2 _x1 _x11 t h0 _x14
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c2245 h t h1 _x15 _x2 _x3 _x13 _x4 _x10 _x9 _x5 _x7 _x6)
  have h3 : ¬ p false 3 6 := fun t => c286 h _x6 _x1 _x10 _x14 h2 t
  have h4 : ¬ p false 3 5 := fun t => c298 h _x5 _x1 _x11 _x15 h2 t
  have h5 : ¬ p false 1 3 := fun t => c372 h _x6 _x5 _x10 t h2 _x15
  exact c1625 h _x3 h5 h4 h3 _x4 _x9 _x13 h1
theorem c2247 (_x3 : ¬ p false 0 3) (_x13 : ¬ p false 2 4) (_x10 : p false 1 5) (_x9 : ¬ p false 1 4) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x14 : p false 2 5) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x15 : p false 2 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p false 0 4 := fun t => c2240 h t _x10 _x9 _x5 _x11 _x1 _x7 _x14 _x34 _x6 _x15 _x38 _x41 _x42
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p true 0 2 := fun t => c645 h h1 t _x34 _x41 _x42 _x38
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  exact c2246 h h3 _x3 _x15 _x13 h0 _x10 _x9 _x5 _x11 _x1 _x7 _x14 _x6
theorem c2248 (_x13 : ¬ p false 2 4) (_x10 : p false 1 5) (_x9 : ¬ p false 1 4) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x14 : p false 2 5) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x15 : p false 2 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p false 0 4 := fun t => c2240 h t _x10 _x9 _x5 _x11 _x1 _x7 _x14 _x34 _x6 _x15 _x38 _x41 _x42
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c2247 h t _x13 _x10 _x9 _x5 _x11 _x1 _x7 _x14 _x34 _x6 _x15 _x38 _x41 _x42)
  have h2 : ¬ p false 2 3 := fun t => c358 h _x6 h1 t _x14 _x10 _x11
  have h3 : ¬ p false 3 6 := fun t => c366 h _x5 h1 t _x11 _x7 _x14
  have h4 : ¬ p false 1 3 := fun t => c352 h _x5 h1 t _x11 _x15 _x14
  have h5 : ¬ p false 3 5 := fun t => c300 h h1 _x1 _x11 _x15 _x14 t
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c1616 h h4 h2 h5 h3 h0 _x9 _x13 t)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c1615 h h4 h2 h5 h3 h0 _x9 _x13 t)
  exact c386 h _x6 _x1 _x7 _x14 h6 h7
theorem c2249 (_x3 : p false 0 3) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x4 : ¬ p false 0 4) (_x10 : p false 1 5) (_x9 : ¬ p false 1 4) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 2 3 := fun t => c358 h _x6 _x3 t _x14 _x10 _x11
  have h1 : ¬ p false 3 6 := fun t => c366 h _x5 _x3 t _x11 _x7 _x14
  have h2 : ¬ p false 1 3 := fun t => c352 h _x5 _x3 t _x11 _x15 _x14
  have h3 : ¬ p false 3 5 := fun t => c300 h _x3 _x1 _x11 _x15 _x14 t
  exact c1614 h h2 h0 h3 h1 _x4 _x9 _x19 _x20
theorem c2250 (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x4 : ¬ p false 0 4) (_x10 : p false 1 5) (_x9 : ¬ p false 1 4) (_x7 : p false 1 2) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c1629 h _x3 _x8 _x12 t _x4 _x9 _x19 _x20)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c1634 h _x3 _x8 _x12 t _x4 _x9 _x19 _x20)
  exact c314 h _x6 _x2 _x7 _x10 h1 h0
theorem c2251 (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x4 : ¬ p false 0 4) (_x10 : p false 1 5) (_x9 : ¬ p false 1 4) (_x5 : p false 0 5) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c2250 h t _x12 _x2 _x3 _x20 _x19 _x4 _x10 _x9 _x7 _x6)
  have h1 : ¬ p false 3 6 := fun t => c342 h _x5 _x2 _x15 t h0 _x10
  have h2 : ¬ p false 3 5 := fun t => c378 h _x6 _x5 t h0 _x7 _x15
  exact c1619 h _x3 _x12 h2 h1 _x4 _x9 _x19 _x20
theorem c2252 (_x10 : p false 1 5) (_x9 : ¬ p false 1 4) (_x42 : p true 5 6) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x14 : p false 2 5) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x15 : p false 2 6) (_x38 : p true 3 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p false 0 4 := fun t => c2240 h t _x10 _x9 _x5 _x11 _x1 _x7 _x14 _x34 _x6 _x15 _x38 _x41 _x42
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c2248 h t _x10 _x9 _x5 _x11 _x1 _x7 _x14 _x34 _x6 _x15 _x38 _x41 _x42)
  have h2 : ¬ p false 4 5 := fun t => c500 h _x6 _x5 t h1 _x7 _x11
  have h3 : ¬ p false 4 6 := fun t => c490 h _x6 _x5 _x10 _x7 h1 t
  have h4 : ¬ p false 0 3 := fun t => c2249 h t h3 h2 h0 _x10 _x9 _x5 _x11 _x1 _x7 _x14 _x6 _x15
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p true 0 2 := fun t => c645 h h5 t _x34 _x41 _x42 _x38
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c2251 h t h7 h4 h3 h2 h0 _x10 _x9 _x5 _x7 _x6 _x15)
  have h9 : ¬ p false 3 6 := fun t => c286 h _x6 _x1 _x10 _x14 h8 t
  have h10 : ¬ p false 3 5 := fun t => c298 h _x5 _x1 _x11 _x15 h8 t
  have h11 : ¬ p false 1 3 := fun t => c372 h _x6 _x5 _x10 t h8 _x15
  exact c1624 h h4 h11 h10 h9 h0 _x9 h2 h3
theorem c2253 (_x31 : p true 1 5) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 1 := fun t => c509 h _x25 t _x29 _x38 _x42 _x41
  have h1 : ¬ p true 0 3 := fun t => c557 h _x25 t _x29 _x31 _x42 _x41
  exact c2166 h _x34 _x26 h1 _x31 h0 _x27 _x29 _x36 _x38 _x39 _x41 _x42
theorem c2254 (_x3 : p false 0 3) (_x13 : ¬ p false 2 4) (_x20 : ¬ p false 4 6) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 2 3 := fun t => c358 h _x6 _x3 t _x14 _x10 _x11
  have h1 : ¬ p false 3 6 := fun t => c366 h _x5 _x3 t _x11 _x7 _x14
  have h2 : ¬ p false 1 3 := fun t => c352 h _x5 _x3 t _x11 _x15 _x14
  have h3 : ¬ p false 3 5 := fun t => c300 h _x3 _x1 _x11 _x15 _x14 t
  exact c1613 h h2 h0 h3 h1 _x4 _x13 _x19 _x20
theorem c2255 (_x10 : p false 1 5) (_x5 : p false 0 5) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x11 : p false 1 6) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x14 : p false 2 5) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x15 : p false 2 6) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c2252 h _x10 t _x42 _x5 _x11 _x1 _x7 _x14 _x34 _x6 _x15 _x38 _x41)
  have h1 : ¬ p false 4 5 := fun t => c398 h _x6 _x1 h0 t _x14 _x15
  have h2 : ¬ p false 0 4 := fun t => c470 h _x6 t h0 _x10 _x14 _x15
  have h3 : ¬ p false 4 6 := fun t => c494 h _x6 _x5 _x14 _x7 h0 t
  have h4 : ¬ p false 2 4 := fun t => c496 h _x6 _x5 _x14 t h0 _x11
  have h5 : ¬ p false 0 3 := fun t => c2254 h t h4 h3 h2 h1 _x10 _x5 _x11 _x1 _x7 _x14 _x6 _x15
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p true 0 2 := fun t => c645 h h6 t _x34 _x41 _x42 _x38
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p false 2 3 := fun t => c2157 h t h4 _x5 h3 h1 _x14 _x11 _x10 h5 _x1 h2 _x6 h8
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c2158 h t h9 h4 _x7 h3 h1 _x10 h5 h2 _x6 h8)
  have h11 : ¬ p false 3 6 := fun t => c342 h _x5 h8 _x15 t h10 _x10
  have h12 : ¬ p false 3 5 := fun t => c378 h _x6 _x5 t h10 _x7 _x15
  exact c1618 h h5 h9 h12 h11 h2 h4 h1 h3
theorem c2256 (_x29 : p true 1 3) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c2232 h t _x37 _x38 _x39 _x40 _x41 _x42)
  have h2 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p true 2 5 := fun t => c825 h h1 _x29 _x39 _x42 t _x34
  have h5 : ¬ p true 1 2 := fun t => c765 h _x29 t _x34 _x41 _x42 _x38
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c2239 h t _x29 _x34 _x27 _x37 _x38 _x39 _x40 _x41 _x42)
  have h9 : ¬ p true 0 1 := fun t => c509 h h8 t _x29 _x38 _x42 _x41
  have h10 : ¬ p true 1 6 := fun t => c2164 h t _x34 h8 _x27 _x29 h2 _x37 _x38 _x40 _x41 _x42
  have h11 : ¬ p true 0 5 := fun t => c589 h t h8 h1 _x29 _x39 _x42
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h15 : ¬ p true 1 5 := fun t => c2253 h t h11 h8 _x29 _x34 _x27 h2 _x38 _x39 _x41 _x42
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  exact c2255 h h16 h14 _x42 _x41 h13 h12 h7 h6 _x34 h0 h3 _x38
theorem c2257 (_x26 : p true 0 5) (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x24 : p true 0 3) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 2 5 := fun t => c703 h _x26 _x24 _x39 _x41 _x34 t
  have h1 : ¬ p true 2 3 := fun t => c673 h _x26 _x24 t _x34 _x41 _x42
  have h2 : ¬ p true 1 6 := fun t => c565 h _x26 _x24 _x37 _x30 t _x42
  have h3 : ¬ p true 1 5 := fun t => c583 h _x26 _x24 _x39 _x41 _x30 t
  exact c1199 h _x22 _x29 h3 h2 _x23 h1 h0 _x36
theorem c2258 (_x14 : p false 2 5) (_x10 : p false 1 5) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c2232 h t _x37 _x38 _x39 _x40 _x41 _x42)
  have h2 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p false 0 3 := fun t => c350 h _x6 t h0 _x10 _x14 h3
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p true 0 2 := fun t => c645 h h5 t _x34 _x41 _x42 _x38
  have h7 : ¬ p true 0 1 := fun t => c521 h h5 t h1 _x40 _x42 _x39
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : ¬ p true 0 5 := fun t => c2257 h t h7 h6 h5 _x29 _x34 h1 h2 _x37 _x39 _x41 _x42
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 2 3 := fun t => c372 h _x6 h10 _x10 h0 t h3
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : ¬ p true 1 2 := fun t => c749 h h1 t h12 _x38 _x42 _x41
  have h14 : ¬ p true 1 6 := fun t => c827 h t h1 _x34 h12 _x38 _x42
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h13)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  exact c2255 h _x10 h10 _x42 _x41 h16 h8 h15 _x14 _x34 _x6 h3 _x38
theorem c2259 (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x28 : ¬ p true 1 2) (_x35 : p true 2 5) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c1926 h t _x26 _x27 _x29 _x28 _x31 _x32 _x35 _x37 _x41 _x42)
  have h1 : ¬ p true 0 2 := fun t => c655 h h0 t _x35 _x42 _x39 _x37
  have h2 : ¬ p true 0 3 := fun t => c705 h h0 t _x39 _x42 _x35 _x34
  exact c899 h h1 h2 _x26 _x27 _x28 _x29 _x31 _x32
theorem c2260 (_x33 : p true 2 3) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 2 := fun t => c775 h _x30 t _x35 _x42 _x39 _x37
  have h1 : ¬ p true 1 5 := fun t => c829 h t _x30 _x34 _x33 _x39 _x42
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c2259 h t h1 _x32 h0 _x35 _x29 _x34 _x27 _x37 _x39 _x41 _x42)
  have h3 : ¬ p true 0 2 := fun t => c637 h h2 t _x34 _x37 _x39 _x42
  have h4 : ¬ p true 0 3 := fun t => c703 h h2 t _x39 _x41 _x34 _x35
  have h5 : ¬ p true 0 4 := fun t => c709 h h2 t _x34 _x33 _x39 _x42
  exact c1990 h h3 _x29 h0 h1 h5 h4 _x33 _x32 _x35 _x37 _x41
theorem c2261 (_x13 : ¬ p false 2 4) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x21 : ¬ p false 5 6) (_x17 : ¬ p false 3 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x5 : ¬ p false 0 5) (_x11 : p false 1 6) (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c1778 h _x4 _x9 _x13 t _x5 _x14 _x17 _x21)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c1783 h _x4 _x9 _x13 t _x5 _x14 _x17 _x21)
  exact c200 h _x3 _x2 _x7 _x11 h0 h1
theorem c2262 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x21 : ¬ p false 5 6) (_x17 : ¬ p false 3 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x11 : p false 1 6) (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x8 : p false 1 3) (_x6 : p false 0 6) (_x15 : p false 2 6) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c2261 h t _x4 _x9 _x21 _x17 _x3 _x2 _x5 _x11 _x7 _x14)
  have h1 : ¬ p false 3 4 := fun t => c158 h _x6 _x1 _x8 t h0 _x15
  have h2 : ¬ p false 4 6 := fun t => c154 h _x6 _x1 _x8 _x12 h0 t
  exact c1773 h _x4 _x9 h1 h2 _x5 _x14 _x17 _x21
theorem c2263 (_x9 : ¬ p false 1 4) (_x21 : ¬ p false 5 6) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x11 : p false 1 6) (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c2262 h t _x9 _x21 _x17 _x3 _x1 _x2 _x5 _x12 _x11 _x7 _x14 _x8 _x6 _x15)
  have h1 : ¬ p false 2 4 := fun t => c232 h h0 _x3 _x8 _x11 _x15 t
  have h2 : ¬ p false 3 4 := fun t => c258 h _x6 h0 t _x8 _x7 _x15
  have h3 : ¬ p false 4 6 := fun t => c204 h h0 _x2 _x12 _x8 _x11 t
  exact c1763 h _x9 h1 h2 h3 _x5 _x14 _x17 _x21
theorem c2264 (_x10 : p false 1 5) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 3 := fun t => c2256 h t _x34 _x27 _x37 _x38 _x39 _x40 _x41 _x42
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c2232 h t _x37 _x38 _x39 _x40 _x41 _x42)
  have h4 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p false 2 5 := fun t => c2258 h t _x10 h0 _x34 h2 _x37 _x38 _x39 _x40 _x41 _x42
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : ¬ p true 1 2 := fun t => c775 h h3 t h7 _x42 _x39 _x37
  have h9 : ¬ p true 1 6 := fun t => c831 h t h3 _x34 h7 _x38 _x39
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h8)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h12 : ¬ p true 2 3 := fun t => c2260 h t h9 h7 h0 _x34 _x27 h3 _x37 _x39 _x41 _x42
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p false 0 5 := fun t => c372 h h2 t _x10 h1 h13 h5
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h16 : ¬ p true 0 2 := fun t => c637 h h15 t _x34 _x37 _x39 _x42
  have h17 : ¬ p true 0 1 := fun t => c523 h h15 t h3 _x41 _x39 _x38
  have h18 : ¬ p true 0 3 := fun t => c703 h h15 t _x39 _x41 _x34 h7
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h20 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h17)
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h22 : ¬ p false 3 5 := fun t => c326 h h2 h19 h13 t _x10 h11
  have h23 : ¬ p false 5 6 := fun t => c322 h h2 h19 h13 h1 _x10 t
  have h24 : ¬ p false 1 4 := fun t => c2150 h _x10 h14 h21 h11 h2 h19 h13 h1 t h5
  exact c2263 h h24 h23 h5 h22 h21 h20 h19 h14 h13 h11 h10 h6 h1 h2
theorem c2265 (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x5 : ¬ p false 0 5) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x6 : p false 0 6) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 2 4 := fun t => c232 h _x4 _x3 _x8 _x11 _x15 t
  have h1 : ¬ p false 3 4 := fun t => c258 h _x6 _x4 t _x8 _x7 _x15
  have h2 : ¬ p false 4 6 := fun t => c204 h _x4 _x2 _x12 _x8 _x11 t
  exact c1766 h _x9 h0 h1 h2 _x5 _x10 _x14 _x17
theorem c2266 (_x13 : ¬ p false 2 4) (_x4 : ¬ p false 0 4) (_x17 : ¬ p false 3 5) (_x9 : ¬ p false 1 4) (_x2 : p false 0 2) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c1786 h _x4 _x9 _x13 t _x5 _x10 _x14 _x17)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c1781 h _x4 _x9 _x13 t _x5 _x10 _x14 _x17)
  exact c190 h _x6 _x2 _x7 _x8 h0 h1
theorem c2267 (_x17 : ¬ p false 3 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x5 : ¬ p false 0 5) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x6 : p false 0 6) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 1 4 := fun t => c2152 h _x5 _x3 _x11 _x7 _x1 _x6 _x2 _x12 _x8 t _x15
  have h1 : ¬ p false 0 4 := fun t => c2265 h t _x17 h0 _x3 _x2 _x5 _x11 _x14 _x7 _x12 _x10 _x8 _x6 _x15
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c2266 h t h1 _x17 h0 _x2 _x5 _x14 _x7 _x10 _x8 _x6)
  have h3 : ¬ p false 3 4 := fun t => c158 h _x6 _x1 _x8 t h2 _x15
  have h4 : ¬ p false 4 6 := fun t => c154 h _x6 _x1 _x8 _x12 h2 t
  exact c1776 h h1 h0 h3 h4 _x5 _x10 _x14 _x17
theorem c2268 (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x21 : ¬ p false 5 6) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x12 : p false 2 3) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x6 : p false 0 6) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 3 4 := fun t => c158 h _x6 _x1 _x8 t _x13 _x15
  have h1 : ¬ p false 4 6 := fun t => c154 h _x6 _x1 _x8 _x12 _x13 t
  exact c1775 h _x4 _x9 h0 h1 _x5 _x10 _x14 _x21
theorem c2269 (_x4 : ¬ p false 0 4) (_x21 : ¬ p false 5 6) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x6 : p false 0 6) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 2 4 := fun t => c2268 h t _x4 _x21 _x9 _x1 _x5 _x14 _x12 _x10 _x8 _x6 _x15
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c1785 h _x4 _x9 h0 t _x5 _x10 _x14 _x21)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c1780 h _x4 _x9 h0 t _x5 _x10 _x14 _x21)
  exact c190 h _x6 _x2 _x7 _x8 h1 h2
theorem c2270 (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x30 : p true 1 4) (_x15 : p false 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 1 6 := fun t => c831 h t _x30 _x34 h0 _x38 _x39
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p true 1 2 := fun t => c757 h h3 t _x34 _x37 _x39 _x42
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h6 : ¬ p true 2 3 := fun t => c829 h h3 _x30 _x34 t _x39 _x42
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h9 : ¬ p true 0 2 := fun t => c637 h h8 t _x34 _x37 _x39 _x42
  have h10 : ¬ p true 0 1 := fun t => c523 h h8 t _x30 _x41 _x39 _x38
  have h11 : ¬ p true 0 3 := fun t => c703 h h8 t _x39 _x41 _x34 h0
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h15 : ¬ p false 1 4 := fun t => c2152 h _x5 h14 h2 h5 h13 _x6 h12 h7 _x8 t _x15
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c2267 h t h14 h13 h12 _x5 h2 _x14 h5 h7 _x10 _x8 _x6 _x15)
  have h17 : ¬ p false 5 6 := fun t => c310 h _x6 h12 h5 _x8 h16 t
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c2269 h t h17 h15 h13 h12 _x5 _x14 h5 h7 _x10 _x8 _x6 _x15)
  have h19 : ¬ p false 2 4 := fun t => c232 h h18 h14 _x8 h2 _x15 t
  have h20 : ¬ p false 3 4 := fun t => c258 h _x6 h18 t _x8 h5 _x15
  have h21 : ¬ p false 4 6 := fun t => c204 h h18 h12 h7 _x8 h2 t
  exact c1765 h h15 h19 h20 h21 _x5 _x10 _x14 h17
theorem c2271 (_x4 : p false 0 4) (_x2 : p false 0 2) (_x9 : ¬ p false 1 4) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x6 : p false 0 6) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 2 4 := fun t => c232 h _x4 _x3 _x8 _x11 _x15 t
  have h1 : ¬ p false 3 4 := fun t => c258 h _x6 _x4 t _x8 _x7 _x15
  have h2 : ¬ p false 4 6 := fun t => c204 h _x4 _x2 _x12 _x8 _x11 t
  exact c1762 h _x9 h0 h1 h2 _x10 _x14 _x17 _x21
theorem c2272 (_x13 : ¬ p false 2 4) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x9 : ¬ p false 1 4) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c1777 h _x4 _x9 _x13 t _x10 _x14 _x17 _x21)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c1782 h _x4 _x9 _x13 t _x10 _x14 _x17 _x21)
  exact c200 h _x3 _x2 _x7 _x11 h0 h1
theorem c2273 (_x1 : p false 0 1) (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x21 : ¬ p false 5 6) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x12 : p false 2 3) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x6 : p false 0 6) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 3 4 := fun t => c158 h _x6 _x1 _x8 t _x13 _x15
  have h1 : ¬ p false 4 6 := fun t => c154 h _x6 _x1 _x8 _x12 _x13 t
  exact c1772 h _x4 _x9 h0 h1 _x10 _x14 _x17 _x21
theorem c2274 (_x2 : p false 0 2) (_x9 : ¬ p false 1 4) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x6 : p false 0 6) (_x15 : p false 2 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : ¬ p false 0 4 := fun t => c2271 h t _x2 _x9 _x21 _x3 _x17 _x11 _x14 _x7 _x12 _x10 _x8 _x6 _x15
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : ¬ p true 0 1 := fun t => c535 h h2 t h0 _x42 _x39 _x37
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c2272 h t h1 _x2 _x9 _x21 _x3 _x17 _x11 _x14 _x7 _x10)
  have h5 : ¬ p false 0 1 := fun t => c2273 h t h4 h1 _x9 _x21 _x17 _x14 _x12 _x10 _x8 _x6 _x15
  exact c1 h h5 h3
theorem c2275 (_x9 : ¬ p false 1 4) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x6 : p false 0 6) (_x30 : p true 1 4) (_x15 : p false 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p false 0 2 := fun t => c2274 h t _x9 _x21 _x3 _x17 _x11 _x14 _x7 _x12 _x10 _x8 _x6 _x15 _x37 _x39 _x42
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : ¬ p true 0 1 := fun t => c405 h h2 t _x30 _x41 _x42 h0
  have h4 : ¬ p true 0 4 := fun t => c649 h t h2 h0 _x38 _x39 _x41
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h7 : ¬ p false 2 4 := fun t => c232 h h6 _x3 _x8 _x11 _x15 t
  have h8 : ¬ p false 3 4 := fun t => c258 h _x6 h6 t _x8 _x7 _x15
  have h9 : ¬ p false 4 6 := fun t => c156 h h6 h5 _x8 _x12 _x15 t
  exact c1762 h _x9 h7 h8 h9 _x10 _x14 _x17 _x21
theorem c2276 (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x42 : p true 5 6) (_x17 : ¬ p false 3 5) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x6 : p false 0 6) (_x30 : p true 1 4) (_x15 : p false 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x41 : p true 4 6) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c2275 h t _x21 _x3 _x17 _x11 _x14 _x7 _x12 _x10 _x8 _x6 _x30 _x15 _x37 _x38 _x39 _x41 _x42)
  have h1 : ¬ p false 2 4 := fun t => c238 h _x6 _x3 _x12 t h0 _x11
  have h2 : ¬ p false 0 4 := fun t => c240 h t _x3 _x12 _x15 _x11 h0
  have h3 : ¬ p false 3 4 := fun t => c242 h _x6 _x3 t h0 _x7 _x15
  have h4 : ¬ p false 4 6 := fun t => c234 h _x6 _x3 _x12 _x7 h0 t
  exact c1767 h h2 h1 h3 h4 _x10 _x14 _x17 _x21
theorem c2277 (_x3 : p false 0 3) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x6 : p false 0 6) (_x30 : p true 1 4) (_x15 : p false 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p false 3 5 := fun t => c378 h _x6 _x5 t _x8 _x7 _x15
  have h1 : ¬ p false 5 6 := fun t => c348 h _x5 _x3 _x8 _x7 _x15 t
  exact c2276 h h1 _x3 _x42 h0 _x11 _x14 _x7 _x12 _x10 _x8 _x6 _x30 _x15 _x37 _x38 _x39 _x41
theorem c2278 (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x30 : p true 1 4) (_x15 : p false 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : ¬ p true 1 2 := fun t => c757 h h0 t _x34 _x37 _x39 _x42
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : ¬ p true 2 3 := fun t => c829 h h0 _x30 _x34 t _x39 _x42
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p true 1 6 := fun t => c831 h t _x30 _x34 h5 _x38 _x39
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c2270 h t _x14 _x10 _x8 _x34 _x6 _x30 _x15 _x37 _x38 _x39 _x41 _x42)
  have h9 : ¬ p false 3 5 := fun t => c378 h _x6 h8 t _x8 h2 _x15
  have h10 : ¬ p false 0 3 := fun t => c2277 h t h8 h7 _x14 h2 h4 _x10 _x8 _x6 _x30 _x15 _x37 _x38 _x39 _x41 _x42
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 0 2 := fun t => c645 h h11 t _x34 _x41 _x42 _x38
  have h13 : ¬ p true 0 4 := fun t => c705 h t h11 _x39 _x42 h5 _x34
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h16 : ¬ p false 5 6 := fun t => c324 h h8 h14 h4 _x8 h7 t
  have h17 : ¬ p false 1 4 := fun t => c252 h _x6 h15 t _x8 h4 _x15
  have h18 : ¬ p false 3 4 := fun t => c258 h _x6 h15 t _x8 h2 _x15
  have h19 : ¬ p false 2 4 := fun t => c256 h _x6 h15 t h4 _x8 h7
  have h20 : ¬ p false 4 6 := fun t => c204 h h15 h14 h4 _x8 h7 t
  exact c1762 h h17 h19 h18 h20 _x10 _x14 h9 h16
theorem c2279 (_x24 : p true 0 3) (_x35 : ¬ p true 2 5) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 1 := fun t => c521 h _x24 t _x30 _x40 _x42 _x39
  have h1 : ¬ p true 0 5 := fun t => c583 h t _x24 _x39 _x41 _x30 _x31
  have h2 : ¬ p true 0 4 := fun t => c585 h t _x24 _x39 _x42 _x31 _x30
  exact c944 h h0 h2 h1 _x27 _x28 _x33 _x35 _x36
theorem c2280 (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x35 : ¬ p true 2 5) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c2173 h t _x33 _x35 _x31 _x28 _x25 _x27 _x36 _x37 _x41 _x42)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c954 h t _x24 _x25 _x27 _x28 _x33 _x35 _x36)
  exact c523 h h0 h1 _x30 _x41 _x39 _x38
theorem c2281 (_x32 : p true 1 6) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c2264 h t _x34 _x27 _x37 _x38 _x39 _x40 _x41 _x42
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : ¬ p true 1 2 := fun t => c757 h h1 t _x34 _x37 _x39 _x42
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c2232 h t _x37 _x38 _x39 _x40 _x41 _x42)
  have h4 : ¬ p true 2 3 := fun t => c829 h h1 h3 _x34 t _x39 _x42
  have h5 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h6 : ¬ p true 2 5 := fun t => c831 h _x32 h3 _x34 t _x38 _x39
  have h7 : ¬ p true 0 3 := fun t => c2279 h t h6 h2 h4 h1 _x27 h3 h5 _x39 _x40 _x41 _x42
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c2280 h t h7 h6 h2 h4 h1 _x27 h3 h5 _x37 _x38 _x39 _x41 _x42)
  have h9 : ¬ p true 0 1 := fun t => c535 h h8 t h1 _x42 _x39 _x37
  exact c2149 h _x32 h2 h9 h1 _x34 h8 _x27 h4 h5 _x37 _x38 _x39 _x41
theorem c2282 (_x4 : p false 0 4) (_x9 : ¬ p false 1 4) (_x21 : ¬ p false 5 6) (_x17 : ¬ p false 3 5) (_x3 : p false 0 3) (_x5 : ¬ p false 0 5) (_x11 : p false 1 6) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x6 : p false 0 6) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 2 4 := fun t => c232 h _x4 _x3 _x8 _x11 _x15 t
  have h1 : ¬ p false 3 4 := fun t => c258 h _x6 _x4 t _x8 _x7 _x15
  have h2 : ¬ p false 4 6 := fun t => c228 h _x4 _x3 _x8 _x7 _x15 t
  exact c1764 h _x9 h0 h1 h2 _x5 _x10 _x17 _x21
theorem c2283 (_x13 : ¬ p false 2 4) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x21 : ¬ p false 5 6) (_x17 : ¬ p false 3 5) (_x2 : p false 0 2) (_x5 : ¬ p false 0 5) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c1784 h _x4 _x9 _x13 t _x5 _x10 _x17 _x21)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c1779 h _x4 _x9 _x13 t _x5 _x10 _x17 _x21)
  exact c190 h _x6 _x2 _x7 _x8 h0 h1
theorem c2284 (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c2232 h t _x37 _x38 _x39 _x40 _x41 _x42)
  have h2 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p true 1 3 := fun t => c2256 h t _x34 _x27 _x37 _x38 _x39 _x40 _x41 _x42
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p false 1 5 := fun t => c2264 h t _x34 _x27 _x37 _x38 _x39 _x40 _x41 _x42
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h8 : ¬ p true 2 3 := fun t => c829 h h7 h1 _x34 t _x39 _x42
  have h9 : ¬ p true 1 2 := fun t => c757 h h7 t _x34 _x37 _x39 _x42
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c2278 h t h6 h5 _x34 h0 h1 h3 _x37 _x38 _x39 _x41 _x42)
  have h13 : ¬ p true 1 6 := fun t => c2281 h t _x34 _x27 _x37 _x38 _x39 _x40 _x41 _x42
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p false 0 5 := fun t => c376 h h0 t h12 h10 h5 h14
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h17 : ¬ p true 0 2 := fun t => c637 h h16 t _x34 _x37 _x39 _x42
  have h18 : ¬ p true 0 1 := fun t => c523 h h16 t h1 _x41 _x39 _x38
  have h19 : ¬ p true 0 3 := fun t => c583 h h16 t _x39 _x41 h1 h7
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h18)
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h23 : ¬ p false 3 5 := fun t => c334 h h0 h20 h12 t h5 h14
  have h24 : ¬ p false 5 6 := fun t => c274 h h0 h21 h5 h10 h12 t
  have h25 : ¬ p false 1 4 := fun t => c2152 h h15 h22 h14 h11 h21 h0 h20 h10 h5 t h3
  have h26 : ¬ p false 0 4 := fun t => c2282 h t h25 h24 h23 h22 h15 h14 h11 h6 h5 h0 h3
  have h27 : p false 2 4 := Classical.byContradiction (fun t => c2283 h t h26 h25 h24 h23 h20 h15 h11 h6 h5 h0)
  have h28 : ¬ p false 3 4 := fun t => c158 h h0 h21 h5 t h27 h3
  have h29 : ¬ p false 4 6 := fun t => c154 h h0 h21 h5 h10 h27 t
  exact c1774 h h26 h25 h28 h29 h15 h6 h23 h24
theorem c2286 (_x22 : ¬ p true 0 1) (_x35 : ¬ p true 2 5) (_x24 : ¬ p true 0 3) (_x29 : p true 1 3) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x39 : p true 3 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c953 h _x22 _x24 t _x27 _x28 _x34 _x35 _x36)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c948 h _x22 _x24 t _x27 _x28 _x34 _x35 _x36)
  exact c589 h h1 h0 _x30 _x29 _x39 _x42
theorem c2287 (_x35 : ¬ p true 2 5) (_x24 : ¬ p true 0 3) (_x29 : p true 1 3) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c2286 h t _x35 _x24 _x29 _x28 _x34 _x27 _x30 _x36 _x39 _x42)
  have h1 : ¬ p true 0 4 := fun t => c513 h t h0 _x29 _x39 _x42 _x40
  have h2 : ¬ p true 0 5 := fun t => c511 h t h0 _x29 _x39 _x41 _x40
  exact c938 h _x24 h1 h2 _x27 _x28 _x34 _x35 _x36
theorem c2288 (_x22 : p true 0 1) (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x29 : p true 1 3) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 4 := fun t => c513 h t _x22 _x29 _x39 _x42 _x40
  have h1 : ¬ p true 0 5 := fun t => c511 h t _x22 _x29 _x39 _x41 _x40
  exact c940 h _x24 h0 h1 _x27 _x28 _x33 _x34 _x36
theorem c2289 (_x24 : ¬ p true 0 3) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c2287 h t _x24 _x29 _x28 _x34 _x27 _x30 _x36 _x39 _x40 _x41 _x42)
  have h1 : ¬ p true 2 3 := fun t => c797 h _x30 _x29 t h0 _x42 _x41
  have h2 : ¬ p true 0 1 := fun t => c2288 h t h1 _x24 _x29 _x28 _x34 _x27 _x36 _x39 _x40 _x41 _x42
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c2167 h h1 _x34 t _x24 h2 _x27 _x29 _x36 _x39 _x40 _x41)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c955 h h2 _x24 t _x27 _x28 h1 _x34 _x36)
  exact c589 h h3 h4 _x30 _x29 _x39 _x42
theorem c2290 (_x29 : p true 1 3) (_x31 : p true 1 5) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c2289 h t _x29 _x42 _x28 _x34 _x27 _x30 _x36 _x39 _x40 _x41)
  have h1 : ¬ p true 0 5 := fun t => c553 h t h0 _x29 _x30 _x41 _x42
  have h2 : ¬ p true 0 1 := fun t => c521 h h0 t _x30 _x40 _x42 _x39
  have h3 : ¬ p true 0 4 := fun t => c557 h t h0 _x29 _x31 _x42 _x41
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c943 h h2 h3 h1 _x27 _x28 _x34 t _x36)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c945 h h2 h3 h1 _x27 _x28 t _x34 _x36)
  exact c797 h _x30 _x29 h5 h4 _x42 _x41
theorem c2291 (_x14 : p false 2 5) (_x4 : ¬ p false 0 4) (_x20 : ¬ p false 4 6) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x10 : ¬ p false 1 5) (_x11 : p false 1 6) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 3 5 := fun t => c364 h _x6 _x3 t _x14 _x7 _x11
  have h1 : ¬ p false 0 5 := fun t => c352 h t _x3 _x8 _x11 _x15 _x14
  have h2 : ¬ p false 5 6 := fun t => c346 h _x6 _x3 _x8 _x7 _x14 t
  exact c1774 h _x4 _x9 _x16 _x20 h1 _x10 h0 h2
theorem c2292 (_x3 : p false 0 3) (_x8 : p false 1 3) (_x10 : ¬ p false 1 5) (_x11 : p false 1 6) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x30 : p true 1 4) (_x15 : p false 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : ¬ p false 3 4 := fun t => c244 h _x6 _x3 t _x13 _x7 _x11
  have h2 : ¬ p false 1 4 := fun t => c230 h _x6 _x3 _x8 t _x13 _x15
  have h3 : ¬ p false 4 6 := fun t => c226 h _x6 _x3 _x8 _x7 _x13 t
  have h4 : ¬ p false 0 4 := fun t => c232 h t _x3 _x8 _x11 _x15 _x13
  have h5 : ¬ p false 2 5 := fun t => c2291 h t h4 h3 h2 h1 _x3 _x8 _x10 _x11 _x7 _x6 _x15
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h8 : ¬ p true 0 2 := fun t => c655 h h6 t h7 _x42 _x39 _x37
  have h9 : ¬ p true 2 3 := fun t => c849 h h0 _x30 _x41 _x39 t h7
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h12 : ¬ p false 0 5 := fun t => c2277 h _x3 t _x11 h5 _x7 h11 _x10 _x8 _x6 _x30 _x15 _x37 _x38 _x39 _x41 _x42
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c1776 h h4 h2 h1 h3 h12 _x10 h5 t)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c1775 h h4 h2 h1 h3 h12 _x10 h5 t)
  exact c310 h _x6 h10 _x7 _x8 h13 h14
theorem c2293 (_x10 : ¬ p false 1 5) (_x11 : p false 1 6) (_x28 : ¬ p true 1 2) (_x27 : ¬ p true 0 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : ¬ p true 2 4 := fun t => c2284 h t _x27 _x37 _x38 _x39 _x40 _x41 _x42
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c2232 h t _x37 _x38 _x39 _x40 _x41 _x42)
  have h5 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : ¬ p true 1 3 := fun t => c2290 h t h7 _x28 h1 _x27 h4 h5 _x39 _x40 _x41 _x42
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p false 0 3 := fun t => c2292 h t h9 _x10 _x11 h0 h2 h3 h4 h6 _x37 _x38 _x39 _x41 _x42
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 0 1 := fun t => c521 h h11 t h4 _x40 _x42 _x39
  have h13 : ¬ p true 0 5 := fun t => c583 h t h11 _x39 _x41 h4 h7
  have h14 : ¬ p true 0 4 := fun t => c585 h t h11 _x39 _x42 h7 h4
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c943 h h12 h14 h13 _x27 _x28 h1 t h5)
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c945 h h12 h14 h13 _x27 _x28 t h1 h5)
  exact c849 h h7 h4 _x41 _x39 h16 h15
theorem c2294 (_x4 : p false 0 4) (_x1 : p false 0 1) (_x3 : ¬ p false 0 3) (_x8 : p false 1 3) (_x10 : p false 1 5) (_x11 : p false 1 6) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 4 5 := fun t => c410 h _x6 _x1 _x10 t _x13 _x15
  have h1 : ¬ p false 3 4 := fun t => c158 h _x6 _x1 _x8 t _x13 _x15
  have h2 : ¬ p false 2 5 := fun t => c478 h _x6 _x4 _x13 t _x10 _x11
  have h3 : ¬ p false 0 5 := fun t => c480 h t _x4 _x13 _x15 _x11 _x10
  have h4 : ¬ p false 2 3 := fun t => c256 h _x6 _x4 _x13 t _x8 _x11
  have h5 : ¬ p false 5 6 := fun t => c474 h _x6 _x4 _x13 _x7 _x10 t
  have h6 : ¬ p false 3 6 := fun t => c162 h _x4 _x1 _x8 t _x15 _x13
  exact c1668 h _x3 h4 h1 h6 h3 h2 h0 h5
theorem c2295 (_x33 : p true 2 3) (_x32 : ¬ p true 1 6) (_x31 : ¬ p true 1 5) (_x25 : p true 0 4) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x29 : ¬ p true 1 3) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 2 5 := fun t => c677 h _x25 _x24 _x33 t _x42 _x41
  have h1 : ¬ p true 0 2 := fun t => c633 h _x25 t _x33 _x39 _x42 _x40
  exact c1198 h _x22 _x29 _x31 _x32 h1 _x34 h0 _x36
theorem c2296 (_x32 : ¬ p true 1 6) (_x31 : ¬ p true 1 5) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x29 : ¬ p true 1 3) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 2 3 := fun t => c2295 h t _x32 _x31 _x25 _x22 _x24 _x29 _x34 _x36 _x39 _x40 _x41 _x42
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c1197 h _x22 _x29 _x31 _x32 h0 _x34 t _x36)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c1200 h _x22 _x29 _x31 _x32 t h0 _x34 _x36)
  exact c653 h _x24 h2 h1 _x40 _x41 _x39
theorem c2297 (_x3 : ¬ p false 0 3) (_x29 : ¬ p true 1 3) (_x8 : p false 1 3) (_x10 : p false 1 5) (_x11 : p false 1 6) (_x7 : p false 1 2) (_x27 : ¬ p true 0 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 2 4 := fun t => c2284 h t _x27 _x37 _x38 _x39 _x40 _x41 _x42
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c2232 h t _x37 _x38 _x39 _x40 _x41 _x42)
  have h4 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : ¬ p true 0 1 := fun t => c521 h h6 t h3 _x40 _x42 _x39
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : ¬ p false 0 4 := fun t => c2294 h t h8 _x3 _x8 _x10 _x11 _x7 h1 h2 h5
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p true 1 5 := fun t => c585 h h10 h6 _x39 _x42 t h3
  have h12 : ¬ p true 1 6 := fun t => c577 h h10 h6 _x38 _x42 t h3
  exact c2296 h h12 h11 _x42 h10 h7 h6 _x29 h0 h4 _x39 _x40 _x41
theorem c2298 (_x29 : ¬ p true 1 3) (_x8 : p false 1 3) (_x11 : p false 1 6) (_x28 : ¬ p true 1 2) (_x27 : ¬ p true 0 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c2293 h t _x11 _x28 _x27 _x37 _x38 _x39 _x40 _x41 _x42)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h2 : ¬ p true 2 4 := fun t => c2284 h t _x27 _x37 _x38 _x39 _x40 _x41 _x42
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c2232 h t _x37 _x38 _x39 _x40 _x41 _x42)
  have h6 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c2297 h t _x29 _x8 h0 _x11 h1 _x27 _x37 _x38 _x39 _x40 _x41 _x42)
  have h9 : ¬ p false 3 5 := fun t => c362 h h4 h8 t h0 h1 h7
  have h10 : ¬ p false 2 5 := fun t => c350 h h4 h8 _x8 h0 t h7
  have h11 : ¬ p false 3 4 := fun t => c244 h h4 h8 t h3 h1 _x11
  have h12 : ¬ p false 1 4 := fun t => c230 h h4 h8 _x8 t h3 h7
  have h13 : ¬ p false 4 6 := fun t => c226 h h4 h8 _x8 h1 h3 t
  have h14 : ¬ p false 0 4 := fun t => c232 h t h8 _x8 _x11 h7 h3
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h17 : ¬ p true 0 2 := fun t => c655 h h16 t h15 _x42 _x39 _x37
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h19 : ¬ p false 5 6 := fun t => c344 h h8 h18 h7 t h0 _x8
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c1773 h h14 h12 h11 h13 t h10 h9 h19)
  have h21 : ¬ p false 2 3 := fun t => c372 h h4 h20 h0 _x8 t h7
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h23 : ¬ p true 1 5 := fun t => c849 h t h5 _x41 _x39 h22 h15
  have h24 : ¬ p true 1 6 := fun t => c835 h t h5 _x37 h22 h15 _x42
  have h25 : ¬ p true 0 3 := fun t => c677 h h16 t h22 h15 _x42 _x41
  have h26 : ¬ p true 0 5 := fun t => c729 h t h16 _x41 _x39 h22 h15
  exact c899 h h17 h25 h26 _x27 _x28 _x29 h23 h24
theorem c2299 (_x8 : p false 1 3) (_x11 : p false 1 6) (_x28 : ¬ p true 1 2) (_x27 : ¬ p true 0 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c2293 h t _x11 _x28 _x27 _x37 _x38 _x39 _x40 _x41 _x42)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h2 : ¬ p true 2 4 := fun t => c2284 h t _x27 _x37 _x38 _x39 _x40 _x41 _x42
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c2232 h t _x37 _x38 _x39 _x40 _x41 _x42)
  have h6 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c2298 h t _x8 _x11 _x28 _x27 _x37 _x38 _x39 _x40 _x41 _x42)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c2289 h t h8 _x42 _x28 h2 _x27 h5 h6 _x39 _x40 _x41)
  have h10 : ¬ p true 0 5 := fun t => c553 h t h9 h8 h5 _x41 _x42
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 2 3 := fun t => c372 h h4 h11 h0 _x8 t h7
  have h13 : ¬ p false 4 5 := fun t => c500 h h4 h11 t h3 h1 _x11
  have h14 : ¬ p false 1 4 := fun t => c492 h h4 h11 h0 t h3 h7
  have h15 : ¬ p false 4 6 := fun t => c490 h h4 h11 h0 h1 h3 t
  have h16 : ¬ p false 0 4 := fun t => c480 h h11 t h3 h7 _x11 h0
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h19 : ¬ p true 2 5 := fun t => c797 h h5 h8 h17 t _x42 _x41
  have h20 : ¬ p true 0 2 := fun t => c633 h h18 t h17 _x39 _x42 _x40
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h22 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h20)
  have h23 : ¬ p false 0 3 := fun t => c350 h h4 t _x8 h0 h21 h7
  exact c2251 h h12 h22 h23 h15 h13 h16 h0 h14 h11 h1 h4 h7
theorem c2300 (_x33 : p true 2 3) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x20 : ¬ p false 4 6) (_x9 : ¬ p false 1 4) (_x19 : ¬ p false 4 5) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x8 : ¬ p false 1 3) (_x10 : p false 1 5) (_x11 : p false 1 6) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x30 : p true 1 4) (_x15 : p false 2 6) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h2 : ¬ p true 2 5 := fun t => c797 h _x30 h1 _x33 t _x42 _x41
  have h3 : ¬ p true 0 2 := fun t => c633 h h0 t _x33 _x39 _x42 _x40
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c2251 h t h5 _x3 _x20 _x19 _x4 _x10 _x9 _x5 _x7 _x6 _x15)
  have h7 : ¬ p false 3 6 := fun t => c302 h _x5 _x1 _x11 t h6 h4
  have h8 : ¬ p false 3 5 := fun t => c290 h _x6 _x1 _x10 t h6 _x15
  exact c1624 h _x3 _x8 h8 h7 _x4 _x9 _x19 _x20
theorem c2301 (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x42 : p true 5 6) (_x20 : ¬ p false 4 6) (_x9 : ¬ p false 1 4) (_x19 : ¬ p false 4 5) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x8 : ¬ p false 1 3) (_x10 : p false 1 5) (_x11 : p false 1 6) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x30 : p true 1 4) (_x15 : p false 2 6) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 2 3 := fun t => c2300 h t _x3 _x4 _x20 _x9 _x19 _x1 _x5 _x8 _x10 _x11 _x7 _x6 _x30 _x15 _x39 _x40 _x41 _x42
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p false 3 5 := fun t => c290 h _x6 _x1 _x10 t h1 _x15
  have h3 : ¬ p false 3 6 := fun t => c370 h _x6 _x5 _x10 _x7 h1 t
  exact c1624 h _x3 _x8 h2 h3 _x4 _x9 _x19 _x20
theorem c2302 (_x4 : ¬ p false 0 4) (_x20 : ¬ p false 4 6) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x9 : ¬ p false 1 4) (_x19 : ¬ p false 4 5) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x8 : ¬ p false 1 3) (_x10 : p false 1 5) (_x11 : p false 1 6) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x30 : p true 1 4) (_x15 : p false 2 6) (_x39 : p true 3 6) (_x40 : p true 4 5) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c2301 h t _x4 _x42 _x20 _x9 _x19 _x1 _x5 _x8 _x10 _x11 _x7 _x6 _x30 _x15 _x39 _x40 _x41)
  have h1 : ¬ p false 3 5 := fun t => c362 h _x6 h0 t _x10 _x7 _x15
  have h2 : ¬ p false 3 6 := fun t => c368 h _x5 h0 t _x15 _x7 _x10
  have h3 : ¬ p false 2 3 := fun t => c360 h _x5 h0 t _x15 _x11 _x10
  exact c1614 h _x8 h3 h1 h2 _x4 _x9 _x19 _x20
theorem c2303 (_x11 : p false 1 6) (_x28 : ¬ p true 1 2) (_x27 : ¬ p true 0 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : ¬ p true 2 4 := fun t => c2284 h t _x27 _x37 _x38 _x39 _x40 _x41 _x42
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c2232 h t _x37 _x38 _x39 _x40 _x41 _x42)
  have h5 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c2293 h t _x11 _x28 _x27 _x37 _x38 _x39 _x40 _x41 _x42)
  have h8 : ¬ p false 1 3 := fun t => c2299 h t _x11 _x28 _x27 _x37 _x38 _x39 _x40 _x41 _x42
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c8 h h8 t)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c2289 h t h9 _x42 _x28 h1 _x27 h4 h5 _x39 _x40 _x41)
  have h11 : ¬ p true 0 5 := fun t => c553 h t h10 h9 h4 _x41 _x42
  have h12 : ¬ p true 0 1 := fun t => c521 h h10 t h4 _x40 _x42 _x39
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h15 : ¬ p false 4 5 := fun t => c500 h h3 h13 t h2 h0 _x11
  have h16 : ¬ p false 1 4 := fun t => c492 h h3 h13 h7 t h2 h6
  have h17 : ¬ p false 4 6 := fun t => c490 h h3 h13 h7 h0 h2 t
  have h18 : ¬ p false 0 4 := fun t => c480 h h13 t h2 h6 _x11 h7
  exact c2302 h h18 h17 _x42 _x41 h16 h15 h14 h13 h8 h7 _x11 h0 h3 h4 h6 _x39 _x40
theorem c2304 (_x25 : p true 0 4) (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 3 := fun t => c577 h _x25 t _x38 _x42 _x32 _x30
  have h1 : ¬ p true 0 5 := fun t => c593 h t _x25 _x30 _x32 _x39 _x38
  have h2 : ¬ p true 0 1 := fun t => c547 h _x25 t _x32 _x42 _x38 _x37
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c948 h h2 h0 h1 _x27 _x28 _x34 t _x36)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c950 h h2 h0 h1 _x27 _x28 t _x34 _x36)
  exact c843 h _x32 _x30 _x40 h3 h4 _x39
theorem c2305 (_x22 : ¬ p true 0 1) (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x42 : p true 5 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c945 h _x22 _x25 _x26 _x27 _x28 t _x34 _x36)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c943 h _x22 _x25 _x26 _x27 _x28 _x34 t _x36)
  exact c835 h _x32 _x30 _x37 h0 h1 _x42
theorem c2306 (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c2305 h t _x26 _x25 _x32 _x28 _x34 _x27 _x30 _x36 _x37 _x42)
  have h1 : ¬ p true 0 3 := fun t => c521 h t h0 _x30 _x40 _x42 _x39
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c940 h h1 _x25 _x26 _x27 _x28 t _x34 _x36)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c938 h h1 _x25 _x26 _x27 _x28 _x34 t _x36)
  exact c835 h _x32 _x30 _x37 h2 h3 _x42
theorem c2307 (_x28 : ¬ p true 1 2) (_x27 : ¬ p true 0 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 2 4 := fun t => c2284 h t _x27 _x37 _x38 _x39 _x40 _x41 _x42
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c2232 h t _x37 _x38 _x39 _x40 _x41 _x42)
  have h2 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h3 : ¬ p false 1 6 := fun t => c2303 h t _x28 _x27 _x37 _x38 _x39 _x40 _x41 _x42
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : ¬ p true 0 4 := fun t => c2304 h t h4 _x28 h0 _x27 h1 h2 _x37 _x38 _x39 _x40 _x42
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c2306 h t h5 h4 _x28 h0 _x27 h1 h2 _x37 _x39 _x40 _x42)
  have h7 : ¬ p true 0 1 := fun t => c523 h h6 t h1 _x41 _x39 _x38
  have h8 : ¬ p true 0 3 := fun t => c579 h h6 t _x39 h4 h1 _x40
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c953 h h7 h8 h5 _x27 _x28 h0 t h2)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c955 h h7 h8 h5 _x27 _x28 t h0 h2)
  exact c843 h h4 h1 _x40 h9 h10 _x39
theorem c2308 (_x26 : p true 0 5) (_x32 : p true 1 6) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 0 1 := fun t => c523 h _x26 t _x30 _x41 _x39 _x38
  have h1 : ¬ p true 0 3 := fun t => c579 h _x26 t _x39 _x32 _x30 _x40
  have h2 : ¬ p true 0 4 := fun t => c593 h _x26 t _x30 _x32 _x39 _x38
  exact c952 h h0 h1 h2 _x27 _x33 _x34 _x35 _x36
theorem c2309 (_x22 : ¬ p true 0 1) (_x26 : ¬ p true 0 5) (_x32 : p true 1 6) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c947 h _x22 t _x26 _x27 _x33 _x34 _x35 _x36)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c942 h _x22 t _x26 _x27 _x33 _x34 _x35 _x36)
  exact c577 h h1 h0 _x38 _x42 _x32 _x30
theorem c2310 (_x32 : p true 1 6) (_x27 : ¬ p true 0 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c2232 h t _x37 _x38 _x39 _x40 _x41 _x42)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c2307 h t _x27 _x37 _x38 _x39 _x40 _x41 _x42)
  have h2 : ¬ p true 2 3 := fun t => c749 h h0 h1 t _x38 _x42 _x41
  have h3 : ¬ p true 2 5 := fun t => c769 h h0 h1 t _x38 _x39 _x41
  have h4 : ¬ p true 2 4 := fun t => c2284 h t _x27 _x37 _x38 _x39 _x40 _x41 _x42
  have h5 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h6 : ¬ p true 0 5 := fun t => c2308 h t _x32 h2 h3 h4 _x27 h0 h5 _x38 _x39 _x40 _x41
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c2309 h t h6 _x32 h2 h3 h4 _x27 h0 h5 _x38 _x42)
  have h8 : ¬ p true 0 3 := fun t => c521 h t h7 h0 _x40 _x42 _x39
  have h9 : ¬ p true 0 4 := fun t => c541 h t h7 _x32 _x39 _x38 _x40
  exact c937 h h8 h9 h6 _x27 h2 h4 h3 h5
theorem c2311 (_x22 : p true 0 1) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c2232 h t _x37 _x38 _x39 _x40 _x41 _x42)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c2307 h t _x27 _x37 _x38 _x39 _x40 _x41 _x42)
  have h2 : ¬ p true 2 3 := fun t => c749 h h0 h1 t _x38 _x42 _x41
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : ¬ p true 2 5 := fun t => c769 h h0 h1 t _x38 _x39 _x41
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 1 6 := fun t => c2310 h t _x27 _x37 _x38 _x39 _x40 _x41 _x42
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h10 : ¬ p false 1 3 := fun t => c376 h h6 h9 h5 h3 t h8
  have h11 : p true 1 3 := Classical.byContradiction (fun t => c8 h h10 t)
  have h12 : ¬ p true 2 4 := fun t => c2284 h t _x27 _x37 _x38 _x39 _x40 _x41 _x42
  have h13 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h14 : ¬ p true 0 3 := fun t => c521 h t _x22 h0 _x40 _x42 _x39
  have h15 : ¬ p true 0 4 := fun t => c509 h t _x22 h11 _x38 _x42 _x41
  exact c937 h h14 h15 _x26 _x27 h2 h12 h4 h13
theorem c2312 (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 6 := fun t => c2310 h t _x27 _x37 _x38 _x39 _x40 _x41 _x42
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c2232 h t _x37 _x38 _x39 _x40 _x41 _x42)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c2307 h t _x27 _x37 _x38 _x39 _x40 _x41 _x42)
  have h4 : ¬ p true 2 3 := fun t => c749 h h2 h3 t _x38 _x42 _x41
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : ¬ p true 2 5 := fun t => c769 h h2 h3 t _x38 _x39 _x41
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : ¬ p true 2 4 := fun t => c2284 h t _x27 _x37 _x38 _x39 _x40 _x41 _x42
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h14 : ¬ p false 1 4 := fun t => c496 h h10 h13 h7 h9 t h1
  have h15 : ¬ p false 1 3 := fun t => c376 h h10 h13 h7 h5 t h1
  have h16 : ¬ p true 0 1 := fun t => c2311 h t _x26 _x27 _x37 _x38 _x39 _x40 _x41 _x42
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c947 h h16 t _x26 _x27 h4 h8 h6 h11)
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c942 h h16 t _x26 _x27 h4 h8 h6 h11)
  have h20 : ¬ p false 4 6 := fun t => c422 h h13 h17 h1 t h9 h7
  have h21 : ¬ p false 3 6 := fun t => c302 h h13 h17 h1 t h5 h7
  have h22 : ¬ p false 4 5 := fun t => c418 h h13 h17 h1 h12 h9 t
  have h23 : ¬ p false 3 5 := fun t => c298 h h13 h17 h1 h12 h5 t
  have h24 : ¬ p true 1 5 := fun t => c585 h h19 h18 _x39 _x42 t h2
  have h25 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h24)
  have h26 : ¬ p false 0 4 := fun t => c478 h h10 t h9 h7 h25 h1
  have h27 : ¬ p false 0 3 := fun t => c358 h h10 t h5 h7 h25 h1
  exact c1624 h h27 h15 h23 h21 h26 h14 h22 h20
theorem c2313 (_x29 : ¬ p true 1 3) (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x39 : p true 3 6) (_x41 : p true 4 6) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c1199 h _x22 _x29 t _x32 _x23 _x33 _x35 _x36)
  have h7 : ¬ p false 0 4 := fun t => c256 h _x6 t _x13 h2 h5 h1
  have h8 : ¬ p false 3 4 := fun t => c158 h _x6 h0 h5 t _x13 h4
  have h9 : ¬ p false 3 5 := fun t => c278 h _x6 h0 h5 t h3 h4
  have h10 : ¬ p false 0 5 := fun t => c376 h _x6 t h3 h2 h5 h1
  have h11 : ¬ p false 5 6 := fun t => c274 h _x6 h0 h5 h2 h3 t
  have h12 : ¬ p false 4 6 := fun t => c154 h _x6 h0 h5 h2 _x13 t
  have h13 : ¬ p true 0 3 := fun t => c583 h _x26 t _x39 _x41 _x30 h6
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p false 1 5 := fun t => c350 h _x6 h14 h5 t h3 h4
  have h16 : ¬ p false 1 4 := fun t => c238 h _x6 h14 h2 _x13 t h1
  exact c1774 h h7 h16 h8 h12 h10 h15 h9 h11
theorem c2314 (_x27 : ¬ p true 0 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c2232 h t _x37 _x38 _x39 _x40 _x41 _x42)
  have h1 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 2 4 := fun t => c2284 h t _x27 _x37 _x38 _x39 _x40 _x41 _x42
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c2307 h t _x27 _x37 _x38 _x39 _x40 _x41 _x42)
  have h6 : ¬ p true 2 5 := fun t => c769 h h0 h5 t _x38 _x39 _x41
  have h7 : ¬ p true 2 3 := fun t => c749 h h0 h5 t _x38 _x42 _x41
  have h8 : ¬ p true 1 6 := fun t => c2310 h t _x27 _x37 _x38 _x39 _x40 _x41 _x42
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c2312 h t _x27 _x37 _x38 _x39 _x40 _x41 _x42)
  have h10 : ¬ p true 0 2 := fun t => c433 h h9 t h5 h0 _x41 _x42
  have h11 : ¬ p true 0 1 := fun t => c523 h h9 t h0 _x41 _x39 _x38
  have h12 : p true 1 3 := Classical.byContradiction (fun t => c2313 h t h11 h10 h9 h8 h7 h6 h4 h2 h0 h1 _x39 _x41)
  have h13 : ¬ p true 0 4 := fun t => c589 h h9 t h0 h12 _x39 _x42
  have h14 : ¬ p true 0 3 := fun t => c553 h h9 t h12 h0 _x41 _x42
  exact c952 h h11 h14 h13 _x27 h7 h3 h6 h1
theorem c2315 (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x29 : ¬ p true 1 3) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x40 : p true 4 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c1200 h _x22 _x29 _x31 _x32 t _x33 _x34 _x36)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c1197 h _x22 _x29 _x31 _x32 _x33 _x34 t _x36)
  exact c651 h _x27 h0 h1 _x40 _x37 _x39
theorem c2316 (_x34 : ¬ p true 2 4) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x29 : ¬ p true 1 3) (_x26 : p true 0 5) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c2315 h t _x34 _x31 _x32 _x29 _x22 _x27 _x36 _x37 _x39 _x40)
  have h1 : ¬ p true 0 2 := fun t => c623 h _x27 t h0 _x37 _x40 _x42
  have h2 : ¬ p true 2 5 := fun t => c731 h _x27 _x26 t h0 _x37 _x41
  exact c1198 h _x22 _x29 _x31 _x32 h1 _x34 h2 _x36
theorem c2317 (_x26 : p true 0 5) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c2232 h t _x37 _x38 _x39 _x40 _x41 _x42)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c2314 h t _x37 _x38 _x39 _x40 _x41 _x42)
  have h2 : ¬ p true 0 1 := fun t => c519 h h1 t h0 _x40 _x38 _x39
  have h3 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h4 : ¬ p true 1 3 := fun t => c615 h h1 _x26 _x38 t h0 _x41
  have h5 : ¬ p true 1 6 := fun t => c617 h h1 _x26 _x38 _x37 h0 t
  have h6 : ¬ p true 1 5 := fun t => c613 h h1 _x26 t h0 _x37 _x39
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c2316 h t h6 h5 h4 _x26 h2 h1 h3 _x37 _x39 _x40 _x41 _x42)
  have h8 : ¬ p true 0 2 := fun t => c639 h h1 t h7 _x40 _x38 _x39
  have h9 : ¬ p true 2 3 := fun t => c739 h h1 _x26 _x40 h7 t _x39
  have h10 : ¬ p true 2 5 := fun t => c733 h h1 _x26 t h7 _x37 _x39
  exact c1199 h h2 h4 h6 h5 h8 h9 h10 h3
theorem c2318 (_x32 : ¬ p true 1 6) (_x29 : ¬ p true 1 3) (_x35 : ¬ p true 2 5) (_x33 : ¬ p true 2 3) (_x23 : ¬ p true 0 2) (_x5 : p false 0 5) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x42 : p true 5 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c1199 h _x22 _x29 t _x32 _x23 _x33 _x35 _x36)
  have h5 : ¬ p false 0 3 := fun t => c352 h _x5 t h0 h3 h2 h1
  have h6 : ¬ p true 0 3 := fun t => c563 h _x27 t _x37 _x30 h4 _x42
  exact c3 h h5 h6
theorem c2319 (_x29 : ¬ p true 1 3) (_x35 : ¬ p true 2 5) (_x33 : ¬ p true 2 3) (_x34 : p true 2 4) (_x26 : ¬ p true 0 5) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : ¬ p true 0 2 := fun t => c639 h _x27 t _x34 _x40 _x38 _x39
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h5 : ¬ p true 0 1 := fun t => c519 h _x27 t _x30 _x40 _x38 _x39
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c2318 h t _x29 _x35 _x33 h2 h4 h5 _x27 _x30 _x36 _x37 _x42)
  have h9 : ¬ p true 0 3 := fun t => c575 h _x27 t _x38 _x40 _x30 h8
  have h10 : ¬ p true 1 2 := fun t => c755 h h8 t _x34 _x37 _x38 _x42
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c959 h h5 h9 t _x26 h10 _x33 _x35 _x36)
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h10)
  have h14 : ¬ p true 1 5 := fun t => c591 h _x27 h12 _x30 t _x38 _x39
  have h15 : ¬ p false 1 5 := fun t => c2023 h h7 h6 h0 h11 h4 h1 h13 t h3
  exact c10 h h15 h14
theorem c2320 (_x35 : ¬ p true 2 5) (_x33 : ¬ p true 2 3) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 5 := fun t => c2317 h t _x37 _x38 _x39 _x40 _x41 _x42
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c2232 h t _x37 _x38 _x39 _x40 _x41 _x42)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c2314 h t _x37 _x38 _x39 _x40 _x41 _x42)
  have h3 : ¬ p true 0 1 := fun t => c519 h h2 t h1 _x40 _x38 _x39
  have h4 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c2319 h t _x35 _x33 _x34 h0 h2 h1 h4 _x37 _x38 _x39 _x40 _x42)
  have h6 : ¬ p true 1 2 := fun t => c765 h h5 t _x34 _x41 _x42 _x38
  have h7 : ¬ p true 0 4 := fun t => c587 h h2 t h1 h5 _x38 _x42
  have h8 : ¬ p true 0 3 := fun t => c551 h h2 t h5 h1 _x40 _x42
  exact c959 h h3 h8 h7 h0 h6 _x33 _x35 h4
theorem c2321 (_x33 : ¬ p true 2 3) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 5 := fun t => c2317 h t _x37 _x38 _x39 _x40 _x41 _x42
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c2232 h t _x37 _x38 _x39 _x40 _x41 _x42)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c2314 h t _x37 _x38 _x39 _x40 _x41 _x42)
  have h4 : ¬ p true 0 1 := fun t => c519 h h3 t h2 _x40 _x38 _x39
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h6 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c2320 h t _x33 _x34 _x37 _x38 _x39 _x40 _x41 _x42)
  have h10 : ¬ p true 0 3 := fun t => c683 h h3 t _x37 _x34 h9 _x42
  have h11 : ¬ p true 0 4 := fun t => c711 h h3 t _x34 h9 _x38 _x39
  have h12 : ¬ p true 1 2 := fun t => c775 h h2 t h9 _x42 _x39 _x37
  have h13 : ¬ p true 1 3 := fun t => c825 h h2 t _x39 _x42 h9 _x34
  have h14 : ¬ p true 1 6 := fun t => c831 h t h2 _x34 h9 _x38 _x39
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h17 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h12)
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h13)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h20 : ¬ p false 5 6 := fun t => c356 h h1 h15 h8 h17 h19 t
  have h21 : ¬ p false 3 4 := fun t => c178 h h16 h5 h19 h7 h8 t
  have h22 : ¬ p false 4 6 := fun t => c156 h h16 h5 h18 h8 h7 t
  have h23 : ¬ p false 2 4 := fun t => c232 h h16 h15 h18 h19 h7 t
  have h24 : ¬ p false 1 4 := fun t => c240 h h16 h15 h8 h7 h19 t
  have h25 : ¬ p false 3 5 := fun t => c298 h h1 h5 h19 h7 h8 t
  have h26 : ¬ p false 2 5 := fun t => c352 h h1 h15 h18 h19 h7 t
  have h27 : ¬ p false 1 5 := fun t => c360 h h1 h15 h8 h7 h19 t
  exact c1762 h h24 h23 h21 h22 h27 h26 h25 h20
theorem c2322 (_x34 : p true 2 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 5 := fun t => c2317 h t _x37 _x38 _x39 _x40 _x41 _x42
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c2314 h t _x37 _x38 _x39 _x40 _x41 _x42)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c2232 h t _x37 _x38 _x39 _x40 _x41 _x42)
  have h4 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p true 0 2 := fun t => c639 h h2 t _x34 _x40 _x38 _x39
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c2321 h t _x34 _x37 _x38 _x39 _x40 _x41 _x42)
  have h9 : ¬ p true 1 2 := fun t => c753 h h3 t h8 _x39 _x42 _x40
  have h10 : ¬ p true 0 4 := fun t => c707 h h2 t _x34 h8 _x38 _x42
  have h11 : ¬ p true 0 3 := fun t => c671 h h2 t h8 _x34 _x40 _x42
  have h12 : ¬ p true 1 6 := fun t => c827 h t h3 _x34 h8 _x38 _x42
  have h13 : ¬ p true 1 5 := fun t => c829 h t h3 _x34 h8 _x39 _x42
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h19 : p true 1 3 := Classical.byContradiction (fun t => c909 h h6 h11 h10 h0 h9 t h13 h12)
  have h20 : ¬ p false 2 4 := fun t => c480 h h1 h15 t h5 h17 h18
  have h21 : ¬ p false 4 6 := fun t => c488 h h1 h15 t h5 h14 h18
  have h22 : ¬ p false 2 3 := fun t => c360 h h1 h16 t h5 h17 h18
  have h23 : ¬ p false 3 5 := fun t => c340 h h16 h7 h5 h17 h18 t
  have h24 : ¬ p false 3 6 := fun t => c368 h h1 h16 t h5 h14 h18
  have h25 : ¬ p false 4 5 := fun t => c460 h h15 h7 h5 h17 h18 t
  have h26 : ¬ p true 2 5 := fun t => c825 h h3 h19 _x39 _x42 t _x34
  have h27 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h26)
  have h28 : ¬ p false 1 3 := fun t => c352 h h1 h16 t h17 h5 h27
  have h29 : ¬ p false 1 4 := fun t => c472 h h1 h15 t h17 h5 h27
  exact c1612 h h28 h22 h23 h24 h29 h20 h25 h21
theorem c2323 (_x29 : p true 1 3) (_x35 : ¬ p true 2 5) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x26 : ¬ p true 0 5) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 4 := fun t => c587 h _x27 t _x30 _x29 _x38 _x42
  have h1 : ¬ p true 0 3 := fun t => c551 h _x27 t _x29 _x30 _x40 _x42
  exact c958 h _x22 h1 h0 _x26 _x28 _x34 _x35 _x36
theorem c2324 (_x24 : ¬ p true 0 3) (_x8 : p false 1 3) (_x35 : ¬ p true 2 5) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x26 : ¬ p true 0 5) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x39 : p true 3 6) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h4 : ¬ p false 3 6 := fun t => c282 h h2 h3 _x8 t h1 h0
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : ¬ p false 3 4 := fun t => c38 h h2 h3 _x8 t h5 h0
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c958 h _x22 _x24 t _x26 _x28 _x34 _x35 _x36)
  have h10 : ¬ p false 1 6 := fun t => c352 h h2 h8 _x8 t h1 h0
  have h11 : ¬ p false 1 4 := fun t => c110 h h2 h8 _x8 t h5 h0
  have h12 : ¬ p false 4 5 := fun t => c106 h h2 h8 _x8 h7 h5 t
  have h13 : ¬ p true 1 5 := fun t => c591 h _x27 h9 _x30 t _x38 _x39
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h15 : ¬ p false 0 4 := fun t => c112 h t h8 _x8 h14 h0 h5
  have h16 : ¬ p false 0 6 := fun t => c350 h t h8 _x8 h14 h0 h1
  exact c2013 h h4 h10 h15 h11 h12 h6 h16 _x8 h8 h2 h7
theorem c2325 (_x35 : ¬ p true 2 5) (_x33 : p true 2 3) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c2314 h t _x37 _x38 _x39 _x40 _x41 _x42)
  have h1 : ¬ p true 0 2 := fun t => c623 h h0 t _x33 _x37 _x40 _x42
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c2232 h t _x37 _x38 _x39 _x40 _x41 _x42)
  have h3 : ¬ p true 1 2 := fun t => c753 h h2 t _x33 _x39 _x42 _x40
  have h4 : ¬ p true 2 4 := fun t => c2322 h t _x37 _x38 _x39 _x40 _x41 _x42
  have h5 : ¬ p true 0 5 := fun t => c2317 h t _x37 _x38 _x39 _x40 _x41 _x42
  have h6 : ¬ p true 0 1 := fun t => c519 h h0 t h2 _x40 _x38 _x39
  have h7 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h8 : ¬ p true 1 3 := fun t => c2323 h t _x35 h3 h4 h5 h6 h0 h2 h7 _x38 _x40 _x42
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c2324 h t h9 _x35 h3 h4 h5 h6 h0 h2 h7 _x38 _x39)
  have h11 : ¬ p true 1 5 := fun t => c571 h h0 h10 _x38 t h2 _x41
  have h12 : ¬ p true 1 6 := fun t => c575 h h0 h10 _x38 _x40 h2 t
  exact c1198 h h6 h8 h11 h12 h1 h4 _x35 h7
theorem c2326 (_x33 : p true 2 3) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 5 := fun t => c2317 h t _x37 _x38 _x39 _x40 _x41 _x42
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c2314 h t _x37 _x38 _x39 _x40 _x41 _x42)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c2232 h t _x37 _x38 _x39 _x40 _x41 _x42)
  have h3 : ¬ p true 1 2 := fun t => c753 h h2 t _x33 _x39 _x42 _x40
  have h4 : ¬ p true 0 2 := fun t => c623 h h1 t _x33 _x37 _x40 _x42
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c2325 h t _x33 _x37 _x38 _x39 _x40 _x41 _x42)
  have h6 : ¬ p true 1 3 := fun t => c797 h h2 t _x33 h5 _x42 _x41
  have h7 : ¬ p true 0 3 := fun t => c675 h h1 t _x33 h5 _x40 _x41
  have h8 : ¬ p true 1 6 := fun t => c843 h t h2 _x40 h5 _x33 _x39
  have h9 : ¬ p true 0 4 := fun t => c723 h h1 t _x40 h5 _x33 _x39
  have h10 : ¬ p true 1 5 := fun t => c849 h t h2 _x41 _x39 _x33 h5
  exact c909 h h4 h7 h9 h0 h3 h6 h10 h8
theorem c2327 (_x24 : ¬ p true 0 3) (_x8 : p false 1 3) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x26 : ¬ p true 0 5) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x39 : p true 3 6) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h4 : ¬ p false 4 5 := fun t => c34 h h3 h2 _x8 h1 h0 t
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c960 h _x22 _x24 t _x26 _x28 _x33 _x34 _x36)
  have h9 : ¬ p true 1 5 := fun t => c591 h _x27 h8 _x30 t _x38 _x39
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h11 : ¬ p false 1 6 := fun t => c360 h h3 h7 h1 h6 t h10
  have h12 : ¬ p false 3 4 := fun t => c124 h h3 h7 t h0 h5 h10
  have h13 : ¬ p false 3 6 := fun t => c368 h h3 h7 t h6 h5 h10
  have h14 : ¬ p false 0 4 := fun t => c136 h h3 t h0 h1 _x8 h10
  have h15 : ¬ p false 0 6 := fun t => c372 h t h3 h10 _x8 h1 h6
  have h16 : ¬ p false 1 4 := fun t => c118 h h3 h7 h1 h0 t h10
  exact c2013 h h13 h11 h14 h16 h4 h12 h15 _x8 h7 h3 h5
theorem c2328 (_x29 : ¬ p true 1 3) (_x28 : ¬ p true 1 2) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x26 : ¬ p true 0 5) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 0 1 := fun t => c519 h _x27 t _x30 _x40 _x38 _x39
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c2327 h t h1 _x28 _x33 _x34 _x26 h0 _x27 _x30 _x36 _x38 _x39)
  have h3 : ¬ p true 1 5 := fun t => c571 h _x27 h2 _x38 t _x30 _x41
  have h4 : ¬ p true 1 6 := fun t => c575 h _x27 h2 _x38 _x40 _x30 t
  exact c1200 h h0 _x29 h3 h4 _x23 _x33 _x34 _x36
theorem c2329 (_x35 : p true 2 5) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 2 3 := fun t => c2326 h t _x37 _x38 _x39 _x40 _x41 _x42
  have h1 : ¬ p true 2 4 := fun t => c2322 h t _x37 _x38 _x39 _x40 _x41 _x42
  have h2 : ¬ p true 0 5 := fun t => c2317 h t _x37 _x38 _x39 _x40 _x41 _x42
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c2232 h t _x37 _x38 _x39 _x40 _x41 _x42)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c2314 h t _x37 _x38 _x39 _x40 _x41 _x42)
  have h5 : ¬ p true 0 1 := fun t => c519 h h4 t h3 _x40 _x38 _x39
  have h6 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h7 : ¬ p true 0 2 := fun t => c647 h h4 t _x35 _x38 _x37 _x41
  have h8 : ¬ p true 1 2 := fun t => c775 h h3 t _x35 _x42 _x39 _x37
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c2328 h t h8 h7 h0 h1 h2 h4 h3 h6 _x38 _x39 _x40 _x41)
  have h10 : ¬ p true 0 4 := fun t => c587 h h4 t h3 h9 _x38 _x42
  have h11 : ¬ p true 0 3 := fun t => c551 h h4 t h9 h3 _x40 _x42
  exact c960 h h5 h11 h10 h2 h8 h0 h1 h6
theorem c2330 (_x29 : p true 1 3) (_x35 : ¬ p true 2 5) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x26 : ¬ p true 0 5) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 4 := fun t => c587 h _x27 t _x30 _x29 _x38 _x42
  have h1 : ¬ p true 0 3 := fun t => c551 h _x27 t _x29 _x30 _x40 _x42
  exact c957 h _x22 h1 h0 _x26 _x33 _x34 _x35 _x36
theorem c2331 (_x24 : ¬ p true 0 3) (_x8 : p false 1 3) (_x35 : ¬ p true 2 5) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x26 : ¬ p true 0 5) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x39 : p true 3 6) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h4 : ¬ p false 3 6 := fun t => c282 h h2 h3 _x8 t h1 h0
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : ¬ p false 3 4 := fun t => c38 h h2 h3 _x8 t h5 h0
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h8 : ¬ p false 4 5 := fun t => c34 h h2 h3 _x8 h7 h5 t
  have h9 : ¬ p false 5 6 := fun t => c276 h h2 h3 _x8 h7 h1 t
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c957 h _x22 _x24 t _x26 _x33 _x34 _x35 _x36)
  have h12 : ¬ p false 1 6 := fun t => c352 h h2 h10 _x8 t h1 h0
  have h13 : ¬ p false 1 4 := fun t => c110 h h2 h10 _x8 t h5 h0
  have h14 : ¬ p true 1 5 := fun t => c591 h _x27 h11 _x30 t _x38 _x39
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  have h16 : ¬ p false 0 4 := fun t => c112 h t h10 _x8 h15 h0 h5
  have h17 : ¬ p false 0 6 := fun t => c350 h t h10 _x8 h15 h0 h1
  exact c1824 h h16 h13 h6 h8 h17 h12 h4 h9
theorem c2332 (_x37 : p true 3 4) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 2 6 := fun t => c2098 h t _x37 _x42 _x41 _x38 _x39 _x40
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c2232 h t _x37 _x38 _x39 _x40 _x41 _x42)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c2314 h t _x37 _x38 _x39 _x40 _x41 _x42)
  have h3 : ¬ p true 0 1 := fun t => c519 h h2 t h1 _x40 _x38 _x39
  have h4 : ¬ p true 0 5 := fun t => c2317 h t _x37 _x38 _x39 _x40 _x41 _x42
  have h5 : ¬ p true 2 4 := fun t => c2322 h t _x37 _x38 _x39 _x40 _x41 _x42
  have h6 : ¬ p true 2 3 := fun t => c2326 h t _x37 _x38 _x39 _x40 _x41 _x42
  have h7 : ¬ p true 2 5 := fun t => c2329 h t _x37 _x38 _x39 _x40 _x41 _x42
  have h8 : ¬ p true 1 3 := fun t => c2330 h t h7 h6 h5 h4 h3 h2 h1 h0 _x38 _x40 _x42
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c2331 h t h9 h7 h6 h5 h4 h3 h2 h1 h0 _x38 _x39)
  have h11 : ¬ p true 1 5 := fun t => c571 h h2 h10 _x38 t h1 _x41
  have h12 : ¬ p true 1 6 := fun t => c575 h h2 h10 _x38 _x40 h1 t
  exact c1197 h h3 h8 h11 h12 h6 h5 h7 h0
theorem c2333 (_x34 : p true 2 4) (_x25 : p true 0 4) (_x32 : ¬ p true 1 6) (_x31 : ¬ p true 1 5) (_x24 : p true 0 3) (_x29 : ¬ p true 1 3) (_x35 : ¬ p true 2 5) (_x33 : ¬ p true 2 3) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 2 6 := fun t => c697 h _x25 _x24 _x38 _x42 t _x34
  have h1 : ¬ p true 0 2 := fun t => c639 h _x27 t _x34 _x40 _x38 _x39
  exact c1199 h _x22 _x29 _x31 _x32 h1 _x33 _x35 h0
theorem c2334 (_x24 : p true 0 3) (_x29 : ¬ p true 1 3) (_x35 : ¬ p true 2 5) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : ¬ p true 0 1 := fun t => c519 h _x27 t _x30 _x40 _x38 _x39
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : ¬ p true 3 4 := fun t => c2332 h t _x38 _x42 _x41 _x40 _x39
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : ¬ p true 1 5 := fun t => c571 h _x27 _x24 _x38 t _x30 _x41
  have h7 : ¬ p true 1 6 := fun t => c575 h _x27 _x24 _x38 _x40 _x30 t
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h9 : ¬ p false 0 4 := fun t => c58 h t h3 h8 h0 h1 h5
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p true 2 4 := fun t => c2333 h t h10 h7 h6 _x24 _x29 _x35 _x33 h2 _x27 _x38 _x39 _x40 _x42
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c2296 h h7 h6 _x42 h10 h2 _x24 _x29 h11 t _x39 _x40 _x41)
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c1201 h h2 _x29 h6 h7 t _x33 h11 _x35)
  exact c665 h _x24 h13 h12 _x41 _x40 _x38
theorem c2335 (_x11 : p false 1 6) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x17 : ¬ p false 3 5) (_x4 : p false 0 4) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x12 : p false 2 3) (_x1 : p false 0 1) (_x16 : p false 3 4) : False := by
  have h0 : ¬ p false 2 6 := fun t => c232 h _x4 _x3 _x8 _x11 t _x13
  have h1 : ¬ p false 4 6 := fun t => c186 h _x3 _x1 _x11 t _x13 _x12
  have h2 : ¬ p false 3 6 := fun t => c184 h _x2 _x1 _x11 t _x16 _x13
  have h3 : ¬ p false 0 6 := fun t => c256 h t _x4 _x13 _x12 _x8 _x11
  exact c1873 h _x5 _x10 _x17 _x19 h3 h0 h2 h1
theorem c2336 (_x18 : ¬ p false 3 6) (_x15 : ¬ p false 2 6) (_x11 : ¬ p false 1 6) (_x7 : p false 1 2) (_x19 : ¬ p false 4 5) (_x17 : ¬ p false 3 5) (_x4 : p false 0 4) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x8 : p false 1 3) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c1957 h _x17 _x19 _x5 _x18 _x11 _x15 t _x4 _x3 _x8 _x13)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c1876 h _x5 _x10 _x17 _x19 t _x11 _x15 _x18)
  exact c226 h h1 _x3 _x8 _x7 _x13 h0
theorem c2337 (_x15 : ¬ p false 2 6) (_x11 : ¬ p false 1 6) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x19 : ¬ p false 4 5) (_x17 : ¬ p false 3 5) (_x4 : p false 0 4) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x8 : p false 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c2336 h t _x15 _x11 _x7 _x19 _x17 _x4 _x10 _x5 _x13 _x3 _x8)
  have h1 : ¬ p false 4 6 := fun t => c192 h _x4 _x2 _x7 _x8 h0 t
  have h2 : ¬ p false 0 6 := fun t => c254 h t _x4 _x13 _x7 _x8 h0
  exact c1875 h _x5 _x10 _x17 _x19 h2 _x11 _x15 h1
theorem c2338 (_x36 : p true 2 6) (_x19 : ¬ p false 4 5) (_x17 : ¬ p false 3 5) (_x4 : p false 0 4) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x12 : p false 2 3) (_x1 : p false 0 1) (_x30 : p true 1 4) (_x16 : p false 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p true 1 2 := fun t => c781 h _x30 t _x36 _x39 _x38 _x40
  have h3 : ¬ p true 0 2 := fun t => c463 h h1 t _x36 _x41 _x30 h0
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h6 : ¬ p false 1 6 := fun t => c2335 h t h5 _x19 _x17 _x4 _x10 _x5 _x13 _x3 _x8 _x12 _x1 _x16
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c2337 h t h6 h5 h4 _x19 _x17 _x4 _x10 _x5 _x13 _x3 _x8)
  have h8 : ¬ p false 3 6 := fun t => c150 h _x4 _x1 h4 h7 t _x16
  have h9 : ¬ p false 0 6 := fun t => c158 h t _x1 _x8 _x16 _x13 h7
  have h10 : ¬ p false 4 6 := fun t => c160 h h5 _x1 _x8 _x16 t h7
  exact c1874 h _x5 _x10 _x17 _x19 h9 h6 h8 h10
theorem c2339 (_x19 : ¬ p false 4 5) (_x17 : ¬ p false 3 5) (_x41 : p true 4 6) (_x4 : p false 0 4) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x12 : p false 2 3) (_x1 : p false 0 1) (_x30 : p true 1 4) (_x16 : p false 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) : False := by
  have h0 : ¬ p true 2 6 := fun t => c2338 h t _x19 _x17 _x4 _x10 _x5 _x13 _x3 _x8 _x12 _x1 _x30 _x16 _x38 _x39 _x40 _x41
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : ¬ p false 0 6 := fun t => c158 h t _x1 _x8 _x16 _x13 h1
  have h3 : ¬ p false 3 6 := fun t => c162 h _x4 _x1 _x8 t h1 _x13
  have h4 : ¬ p false 4 6 := fun t => c156 h _x4 _x1 _x8 _x12 h1 t
  exact c1964 h h3 h4 _x10 _x17 _x19 _x5 h2 _x4 _x3 _x8 _x13
theorem c2340 (_x13 : p false 2 4) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 0 1 := fun t => c519 h _x27 t _x30 _x40 _x38 _x39
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : ¬ p false 0 5 := fun t => c38 h t h1 _x8 _x16 _x13 _x14
  have h3 : ¬ p false 1 5 := fun t => c60 h _x3 h1 t _x14 _x13 _x16
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h5 : ¬ p true 0 4 := fun t => c591 h _x27 t _x30 h4 _x38 _x39
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : ¬ p false 3 5 := fun t => c42 h h6 h1 _x8 t _x14 _x13
  have h8 : ¬ p false 4 5 := fun t => c36 h h6 h1 _x8 _x12 _x14 t
  exact c2339 h h8 h7 _x41 h6 h3 h2 _x13 _x3 _x8 _x12 h1 _x30 _x16 _x38 _x39 _x40
theorem c2341 (_x4 : p false 0 4) (_x2 : p false 0 2) (_x34 : p true 2 4) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x1 : p false 0 1) (_x30 : p true 1 4) (_x16 : p false 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p false 4 5 := fun t => c40 h _x2 _x1 _x8 _x16 t _x14
  have h1 : ¬ p false 1 5 := fun t => c98 h _x4 _x2 _x14 t _x8 _x16
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h h1 t)
  have h3 : ¬ p true 2 6 := fun t => c833 h h2 _x30 _x34 t _x39 _x38
  have h4 : ¬ p true 1 2 := fun t => c763 h h2 t _x34 _x41 _x39 _x38
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h7 : ¬ p false 1 6 := fun t => c178 h _x4 _x1 t h5 _x12 _x16
  have h8 : ¬ p false 0 6 := fun t => c258 h t _x4 _x16 _x8 h6 h5
  have h9 : ¬ p false 4 6 := fun t => c156 h _x4 _x1 _x8 _x12 h5 t
  have h10 : ¬ p false 0 5 := fun t => c138 h t _x4 _x16 _x8 h6 _x14
  have h11 : ¬ p false 3 6 := fun t => c150 h _x4 _x1 h6 h5 t _x16
  have h12 : ¬ p false 3 5 := fun t => c30 h _x4 _x1 h6 _x14 t _x16
  exact c1874 h h10 h1 h12 h0 h8 h7 h11 h9
theorem c2342 (_x26 : p true 0 5) (_x31 : ¬ p true 1 5) (_x25 : p true 0 4) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x29 : ¬ p true 1 3) (_x35 : ¬ p true 2 5) (_x33 : ¬ p true 2 3) (_x22 : ¬ p true 0 1) (_x30 : p true 1 4) (_x38 : p true 3 5) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 1 6 := fun t => c593 h _x26 _x25 _x30 t _x39 _x38
  have h1 : ¬ p true 2 6 := fun t => c713 h _x26 _x25 _x34 t _x39 _x38
  exact c1199 h _x22 _x29 _x31 h0 _x23 _x33 _x35 h1
theorem c2343 (_x29 : ¬ p true 1 3) (_x35 : ¬ p true 2 5) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : ¬ p true 0 1 := fun t => c519 h _x27 t _x30 _x40 _x38 _x39
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : ¬ p true 3 4 := fun t => c2332 h t _x38 _x42 _x41 _x40 _x39
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p true 0 3 := fun t => c2334 h t _x29 _x35 _x33 _x30 _x27 _x38 _x39 _x40 _x41 _x42
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : ¬ p false 2 4 := fun t => c2340 h t h8 h6 h0 h1 _x30 _x27 h5 _x38 _x39 _x40 _x41
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p true 0 2 := fun t => c639 h _x27 t h10 _x40 _x38 _x39
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c2341 h t h12 h10 h6 h0 h1 h3 _x30 h5 _x38 _x39 _x41
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p true 1 5 := fun t => c591 h _x27 h14 _x30 t _x38 _x39
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h17 : ¬ p true 0 5 := fun t => c2342 h t h15 h14 h11 h10 _x29 _x35 _x33 h2 _x30 _x38 _x39
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h19 : ¬ p false 1 2 := fun t => c2023 h h6 h3 h0 h8 h18 h1 t h16 h12
  have h20 : p true 1 2 := Classical.byContradiction (fun t => c7 h h19 t)
  have h21 : ¬ p true 2 6 := fun t => c781 h _x30 h20 t _x39 _x38 _x40
  have h22 : ¬ p true 1 6 := fun t => c759 h t h20 h10 _x40 _x38 _x39
  exact c1199 h h2 _x29 h15 h22 h11 _x33 _x35 h21
theorem c2344 (_x34 : p true 2 4) (_x26 : ¬ p true 0 5) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x29 : p true 1 3) (_x35 : ¬ p true 2 5) (_x33 : ¬ p true 2 3) (_x22 : ¬ p true 0 1) (_x30 : p true 1 4) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 2 6 := fun t => c817 h _x30 _x29 _x38 _x42 t _x34
  have h1 : ¬ p true 1 2 := fun t => c765 h _x29 t _x34 _x41 _x42 _x38
  exact c959 h _x22 _x24 _x25 _x26 h1 _x33 _x35 h0
theorem c2345 (_x35 : ¬ p true 2 5) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 1 := fun t => c519 h _x27 t _x30 _x40 _x38 _x39
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c2343 h t _x35 _x33 _x30 _x27 _x38 _x39 _x40 _x41 _x42)
  have h2 : ¬ p true 0 4 := fun t => c587 h _x27 t _x30 h1 _x38 _x42
  have h3 : ¬ p true 0 3 := fun t => c551 h _x27 t h1 _x30 _x40 _x42
  have h4 : ¬ p true 0 5 := fun t => c619 h _x27 t _x40 _x30 h1 _x39
  have h5 : ¬ p true 2 4 := fun t => c2344 h t h4 h3 h2 h1 _x35 _x33 h0 _x30 _x38 _x41 _x42
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c2330 h h1 _x35 _x33 h5 h4 h0 _x27 _x30 t _x38 _x40 _x42)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c961 h h0 h3 h2 h4 t _x33 h5 _x35)
  exact c781 h _x30 h7 h6 _x39 _x38 _x40
theorem c2346 (_x29 : p true 1 3) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c2345 h t _x33 _x30 _x27 _x38 _x39 _x40 _x41 _x42)
  have h1 : ¬ p true 1 2 := fun t => c769 h _x30 t h0 _x38 _x39 _x41
  have h2 : ¬ p true 0 1 := fun t => c519 h _x27 t _x30 _x40 _x38 _x39
  have h3 : ¬ p true 2 6 := fun t => c813 h _x30 _x29 _x38 h0 t _x41
  have h4 : ¬ p true 2 4 := fun t => c825 h _x30 _x29 _x39 _x42 h0 t
  have h5 : ¬ p true 0 4 := fun t => c587 h _x27 t _x30 _x29 _x38 _x42
  have h6 : ¬ p true 0 3 := fun t => c551 h _x27 t _x29 _x30 _x40 _x42
  have h7 : ¬ p true 0 5 := fun t => c619 h _x27 t _x40 _x30 _x29 _x39
  exact c960 h h2 h6 h5 h7 h1 _x33 h4 h3
theorem c2347 (_x5 : p false 0 5) (_x14 : ¬ p false 2 5) (_x3 : p false 0 3) (_x4 : p false 0 4) (_x6 : ¬ p false 0 6) (_x13 : p false 2 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x1 : p false 0 1) (_x16 : p false 3 4) : False := by
  have h0 : ¬ p false 1 5 := fun t => c140 h _x5 _x4 _x16 _x12 _x7 t
  have h1 : ¬ p false 4 5 := fun t => c22 h _x5 _x1 _x7 _x12 _x16 t
  have h2 : ¬ p false 3 5 := fun t => c134 h _x5 _x4 _x13 _x7 _x8 t
  exact c1971 h h2 h0 _x13 _x14 h1 _x1 _x6 _x4 _x3 _x12 _x8 _x7
theorem c2348 (_x4 : p false 0 4) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 0 1 := fun t => c519 h _x27 t _x30 _x40 _x38 _x39
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : ¬ p false 0 6 := fun t => c158 h t h1 _x8 _x16 _x13 _x15
  have h3 : ¬ p false 1 6 := fun t => c178 h _x4 h1 t _x15 _x12 _x16
  have h4 : ¬ p false 3 6 := fun t => c162 h _x4 h1 _x8 t _x15 _x13
  have h5 : ¬ p false 4 6 := fun t => c156 h _x4 h1 _x8 _x12 _x15 t
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h7 : ¬ p true 0 3 := fun t => c575 h _x27 t _x38 _x40 _x30 h6
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : ¬ p false 2 5 := fun t => c2340 h _x13 h8 _x8 t _x12 _x30 _x27 _x16 _x38 _x39 _x40 _x41
  have h10 : ¬ p false 0 5 := fun t => c2347 h t h9 h8 _x4 h2 _x13 _x8 _x7 _x12 h1 _x16
  have h11 : ¬ p false 4 5 := fun t => c1962 h t h10 h1 h2 _x4 h8 _x12 _x8 _x7 _x13
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c1869 h h10 h9 t h11 h2 h3 h4 h5)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c1879 h h10 t h9 h11 h2 h3 h4 h5)
  exact c62 h _x4 h1 h13 h12 _x12 _x13
theorem c2349 (_x36 : ¬ p true 2 6) (_x34 : ¬ p true 2 4) (_x29 : ¬ p true 1 3) (_x35 : p true 2 5) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 1 2 := fun t => c769 h _x30 t _x35 _x38 _x39 _x41
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h5 : ¬ p true 0 1 := fun t => c519 h _x27 t _x30 _x40 _x38 _x39
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : ¬ p false 0 4 := fun t => c2348 h t h6 h0 h1 h3 h4 _x30 _x27 _x16 _x38 _x39 _x40 _x41
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p true 1 5 := fun t => c591 h _x27 h8 _x30 t _x38 _x39
  have h10 : ¬ p true 0 2 := fun t => c649 h h8 t _x35 _x38 _x39 _x41
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c1200 h h5 _x29 h9 t h10 _x33 _x34 _x36)
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c2328 h _x29 h2 h10 _x33 _x34 t _x27 _x30 _x36 _x38 _x39 _x40 _x41)
  exact c593 h h12 h8 _x30 h11 _x39 _x38
theorem c2350 (_x25 : p true 0 4) (_x36 : p true 2 6) (_x13 : p false 2 4) (_x8 : p false 1 3) (_x35 : p true 2 5) (_x12 : p false 2 3) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 1 2 := fun t => c769 h _x30 t _x35 _x38 _x39 _x41
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h0)
  have h2 : ¬ p true 0 1 := fun t => c519 h _x27 t _x30 _x40 _x38 _x39
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : ¬ p true 1 5 := fun t => c591 h _x27 _x25 _x30 t _x38 _x39
  have h5 : ¬ p true 0 2 := fun t => c649 h _x25 t _x35 _x38 _x39 _x41
  have h6 : ¬ p true 0 3 := fun t => c701 h _x25 t _x39 _x36 _x35 _x40
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h10 : ¬ p false 0 5 := fun t => c94 h t h8 _x13 _x16 _x8 h7
  have h11 : ¬ p false 4 5 := fun t => c68 h h8 h3 h7 t _x16 _x12
  have h12 : ¬ p false 3 5 := fun t => c64 h h8 h3 h7 t _x16 _x13
  have h13 : ¬ p false 2 5 := fun t => c2340 h _x13 h9 _x8 t _x12 _x30 _x27 _x16 _x38 _x39 _x40 _x41
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h15 : ¬ p true 1 6 := fun t => c593 h h14 _x25 _x30 t _x39 _x38
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : ¬ p false 4 6 := fun t => c186 h h9 h3 h16 t _x13 _x12
  have h18 : ¬ p false 3 6 := fun t => c184 h h8 h3 h16 t _x16 _x13
  have h19 : ¬ p false 2 6 := fun t => c180 h h9 h3 h16 t _x13 _x16
  have h20 : ¬ p false 0 6 := fun t => c244 h t h9 _x16 _x13 h1 h16
  exact c1868 h h10 h13 h12 h11 h20 h19 h18 h17
theorem c2351 (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x10 : p false 1 5) (_x6 : ¬ p false 0 6) (_x18 : ¬ p false 3 6) (_x11 : p false 1 6) (_x15 : ¬ p false 2 6) (_x12 : p false 2 3) (_x1 : p false 0 1) (_x16 : p false 3 4) : False := by
  have h0 : ¬ p false 4 6 := fun t => c188 h _x2 _x1 _x11 t _x16 _x12
  have h1 : ¬ p false 4 5 := fun t => c68 h _x2 _x1 _x10 t _x16 _x12
  exact c1868 h _x5 _x14 _x17 h1 _x6 _x15 _x18 h0
theorem c2352 (_x10 : p false 1 5) (_x11 : p false 1 6) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x36 : p true 2 6) (_x13 : p false 2 4) (_x8 : p false 1 3) (_x12 : p false 2 3) (_x1 : p false 0 1) (_x16 : p false 3 4) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c256 h t _x4 _x13 _x12 _x8 _x11
  have h1 : ¬ p false 3 6 := fun t => c182 h _x4 _x1 _x11 t _x12 _x13
  have h2 : ¬ p false 2 5 := fun t => c58 h _x4 _x1 _x10 t _x12 _x16
  have h3 : ¬ p false 0 5 := fun t => c136 h t _x4 _x13 _x12 _x8 _x10
  have h4 : ¬ p false 3 5 := fun t => c62 h _x4 _x1 _x10 t _x12 _x13
  have h5 : ¬ p false 0 2 := fun t => c2351 h t h4 h3 h2 _x10 h0 h1 _x11 _x15 _x12 _x1 _x16
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : ¬ p true 0 3 := fun t => c665 h t h6 _x36 _x41 _x40 _x38
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : ¬ p false 4 5 := fun t => c66 h h8 _x1 _x10 t _x13 _x12
  have h10 : ¬ p false 4 6 := fun t => c186 h h8 _x1 _x11 t _x13 _x12
  exact c1868 h h3 h2 h4 h9 h0 _x15 h1 h10
theorem c2353 (_x11 : p false 1 6) (_x4 : p false 0 4) (_x36 : p true 2 6) (_x13 : p false 2 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p false 2 6 := fun t => c2348 h _x4 t _x13 _x8 _x7 _x12 _x30 _x27 _x16 _x38 _x39 _x40 _x41
  have h1 : ¬ p true 0 1 := fun t => c519 h _x27 t _x30 _x40 _x38 _x39
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : ¬ p false 0 6 := fun t => c256 h t _x4 _x13 _x12 _x8 _x11
  have h4 : ¬ p false 1 5 := fun t => c2352 h t _x11 h0 _x4 _x36 _x13 _x8 _x12 h2 _x16 _x38 _x40 _x41
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h6 : ¬ p true 0 3 := fun t => c571 h _x27 t _x38 h5 _x30 _x41
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : ¬ p false 2 5 := fun t => c2340 h _x13 h7 _x8 t _x12 _x30 _x27 _x16 _x38 _x39 _x40 _x41
  have h9 : ¬ p false 4 6 := fun t => c186 h h7 h2 _x11 t _x13 _x12
  have h10 : ¬ p false 0 5 := fun t => c2347 h t h8 h7 _x4 h3 _x13 _x8 _x7 _x12 h2 _x16
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c1967 h h9 h4 h8 t h10 h2 h3 _x4 h7 _x12 _x8 _x13)
  exact c1962 h h11 h10 h2 h3 _x4 h7 _x12 _x8 _x7 _x13
theorem c2354 (_x19 : p false 4 5) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x3 : p false 0 3) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x13 : p false 2 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x1 : p false 0 1) (_x16 : p false 3 4) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c1962 h _x19 _x5 _x1 t _x4 _x3 _x12 _x8 _x7 _x13)
  have h1 : ¬ p false 3 5 := fun t => c28 h _x3 _x1 _x7 _x13 _x19 t
  have h2 : ¬ p false 4 6 := fun t => c154 h h0 _x1 _x8 _x12 _x13 t
  have h3 : ¬ p false 3 6 := fun t => c146 h h0 _x1 _x7 _x13 _x16 t
  exact c1882 h _x5 _x10 _x14 h1 _x11 _x15 h3 h2
theorem c2355 (_x6 : p false 0 6) (_x19 : ¬ p false 4 5) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x13 : p false 2 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x1 : p false 0 1) (_x16 : p false 3 4) : False := by
  have h0 : ¬ p false 4 6 := fun t => c154 h _x6 _x1 _x8 _x12 _x13 t
  have h1 : ¬ p false 3 6 := fun t => c146 h _x6 _x1 _x7 _x13 _x16 t
  exact c1958 h _x19 _x1 _x5 h1 _x11 _x15 h0 _x4 _x3 _x12 _x8 _x13
theorem c2356 (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x3 : p false 0 3) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x13 : p false 2 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 4 5 := fun t => c2354 h t _x10 _x5 _x14 _x3 _x11 _x15 _x4 _x13 _x8 _x7 _x12 _x1 _x16
  have h1 : ¬ p false 0 6 := fun t => c2355 h t h0 _x5 _x3 _x11 _x15 _x4 _x13 _x8 _x7 _x12 _x1 _x16
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c1880 h _x5 _x10 _x14 h0 h1 _x11 _x15 t)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c1881 h _x5 _x10 _x14 h0 h1 _x11 _x15 t)
  exact c144 h _x4 _x1 _x7 _x12 h3 h2
theorem c2357 (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x3 : p false 0 3) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x13 : p false 2 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x1 : p false 0 1) (_x16 : p false 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c2356 h t _x5 _x16 _x14 _x3 _x11 _x15 _x4 _x13 _x8 _x7 _x12 _x1)
  have h1 : ¬ p false 3 5 := fun t => c62 h _x4 _x1 h0 t _x12 _x13
  have h2 : ¬ p false 4 5 := fun t => c96 h _x3 _x2 _x13 t h0 _x8
  have h3 : ¬ p false 0 6 := fun t => c2355 h t h2 _x5 _x3 _x11 _x15 _x4 _x13 _x8 _x7 _x12 _x1 _x16
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c1871 h _x5 _x14 h1 h2 h3 _x11 _x15 t)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c1870 h _x5 _x14 h1 h2 h3 _x11 _x15 t)
  exact c192 h _x4 _x2 _x7 _x8 h4 h5
theorem c2358 (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x3 : p false 0 3) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x13 : p false 2 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c2357 h t _x14 _x2 _x3 _x11 _x15 _x4 _x13 _x8 _x7 _x12 _x1 _x16)
  have h1 : ¬ p false 1 5 := fun t => c140 h h0 _x4 _x16 _x12 _x7 t
  have h2 : ¬ p false 4 5 := fun t => c22 h h0 _x1 _x7 _x12 _x16 t
  have h3 : ¬ p false 3 5 := fun t => c134 h h0 _x4 _x13 _x7 _x8 t
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c2347 h h0 _x14 _x3 _x4 t _x13 _x8 _x7 _x12 _x1 _x16)
  have h5 : ¬ p false 4 6 := fun t => c154 h h4 _x1 _x8 _x12 _x13 t
  have h6 : ¬ p false 3 6 := fun t => c146 h h4 _x1 _x7 _x13 _x16 t
  exact c1862 h h1 _x14 h3 h2 _x11 _x15 h6 h5
theorem c2359 (_x34 : ¬ p true 2 4) (_x29 : ¬ p true 1 3) (_x35 : p true 2 5) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p true 1 2 := fun t => c769 h _x30 t _x35 _x38 _x39 _x41
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : ¬ p true 0 1 := fun t => c519 h _x27 t _x30 _x40 _x38 _x39
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c2349 h t _x34 _x29 _x35 _x33 _x30 _x27 _x16 _x38 _x39 _x40 _x41)
  have h8 : ¬ p true 0 4 := fun t => c2350 h t h7 h6 h0 _x35 h3 _x30 _x27 _x16 _x38 _x39 _x40 _x41
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : ¬ p false 2 6 := fun t => c2348 h h9 t h6 h0 h2 h3 _x30 _x27 _x16 _x38 _x39 _x40 _x41
  have h11 : ¬ p false 1 6 := fun t => c2353 h t h9 h7 h6 h0 h2 h3 _x30 _x27 _x16 _x38 _x39 _x40 _x41
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c575 h _x27 t _x38 _x40 _x30 h12
  have h14 : ¬ p true 0 2 := fun t => c455 h _x27 t _x35 _x40 _x30 h12
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h17 : ¬ p false 2 5 := fun t => c2340 h h6 h15 h0 t h3 _x30 _x27 _x16 _x38 _x39 _x40 _x41
  exact c2358 h h17 h16 _x16 h15 h11 h10 h9 h6 h0 h2 h3 h5
theorem c2360 (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 1 := fun t => c519 h _x27 t _x30 _x40 _x38 _x39
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : ¬ p true 3 4 := fun t => c2332 h t _x38 _x42 _x41 _x40 _x39
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c2345 h t _x33 _x30 _x27 _x38 _x39 _x40 _x41 _x42)
  have h6 : ¬ p true 1 2 := fun t => c769 h _x30 t h5 _x38 _x39 _x41
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h6)
  have h8 : ¬ p true 1 3 := fun t => c2346 h t _x33 _x30 _x27 _x38 _x39 _x40 _x41 _x42
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c2359 h t h8 h5 _x33 _x30 _x27 h3 _x38 _x39 _x40 _x41)
  have h11 : ¬ p true 0 2 := fun t => c639 h _x27 t h10 _x40 _x38 _x39
  have h12 : ¬ p true 0 3 := fun t => c691 h _x27 t _x38 h5 h10 _x41
  have h13 : ¬ p true 0 4 := fun t => c711 h _x27 t h10 h5 _x38 _x39
  have h14 : ¬ p true 1 6 := fun t => c831 h t _x30 h10 h5 _x38 _x39
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h19 : ¬ p false 2 5 := fun t => c2341 h h17 h15 h10 h9 t h4 h1 _x30 h3 _x38 _x39 _x41
  have h20 : ¬ p false 4 6 := fun t => c188 h h15 h1 h18 t h3 h4
  have h21 : ¬ p false 2 6 := fun t => c178 h h17 h1 h18 t h4 h3
  have h22 : ¬ p false 3 6 := fun t => c198 h h17 h15 h7 h18 t h3
  have h23 : ¬ p false 0 6 := fun t => c260 h t h17 h3 h4 h7 h18
  have h24 : p true 2 6 := Classical.byContradiction (fun t => c15 h h21 t)
  have h25 : ¬ p true 1 5 := fun t => c833 h t _x30 h10 h24 _x39 _x38
  have h26 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h25)
  have h27 : ¬ p false 0 5 := fun t => c140 h t h17 h3 h4 h7 h26
  have h28 : ¬ p false 3 5 := fun t => c78 h h17 h15 h7 h26 t h3
  have h29 : ¬ p false 4 5 := fun t => c116 h h17 h16 h4 h7 h26 t
  exact c1868 h h27 h19 h28 h29 h23 h21 h22 h20
theorem c2361 (_x15 : ¬ p false 2 6) (_x12 : p false 2 3) (_x7 : p false 1 2) (_x33 : p true 2 3) (_x1 : p false 0 1) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 0 2 := fun t => c627 h _x27 t _x33 _x38 _x40 _x41
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p true 0 4 := fun t => c725 h _x27 t _x40 _x38 _x33 h2
  have h4 : ¬ p true 1 5 := fun t => c847 h t _x30 _x41 h2 _x33 _x38
  have h5 : ¬ p true 1 6 := fun t => c845 h t _x30 _x40 _x38 _x33 h2
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h9 : ¬ p false 2 5 := fun t => c58 h h6 _x1 h7 t _x12 _x16
  have h10 : ¬ p false 0 5 := fun t => c140 h t h6 _x16 _x12 _x7 h7
  have h11 : ¬ p false 3 5 := fun t => c78 h h6 h1 _x7 h7 t _x16
  have h12 : ¬ p false 4 5 := fun t => c68 h h1 _x1 h7 t _x16 _x12
  have h13 : ¬ p false 3 6 := fun t => c198 h h6 h1 _x7 h8 t _x16
  have h14 : ¬ p false 0 6 := fun t => c260 h t h6 _x16 _x12 _x7 h8
  have h15 : ¬ p false 4 6 := fun t => c188 h h1 _x1 h8 t _x16 _x12
  exact c1868 h h10 h9 h11 h12 h14 _x15 h13 h15
theorem c2362 (_x35 : p true 2 5) (_x15 : p false 2 6) (_x12 : p false 2 3) (_x33 : p true 2 3) (_x1 : p false 0 1) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x39 : p true 3 6) (_x40 : p true 4 5) : False := by
  have h0 : ¬ p true 1 6 := fun t => c843 h t _x30 _x40 _x35 _x33 _x39
  have h1 : ¬ p true 0 4 := fun t => c723 h _x27 t _x40 _x35 _x33 _x39
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  exact c178 h h3 _x1 h2 _x15 _x12 _x16
theorem c2363 (_x25 : p true 0 4) (_x35 : ¬ p true 2 5) (_x23 : ¬ p true 0 2) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : ¬ p true 0 1 := fun t => c519 h _x27 t _x30 _x40 _x38 _x39
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : ¬ p true 2 6 := fun t => c725 h _x27 _x25 _x40 _x38 _x33 t
  have h4 : ¬ p true 1 5 := fun t => c591 h _x27 _x25 _x30 t _x38 _x39
  have h5 : ¬ p true 2 4 := fun t => c707 h _x27 _x25 t _x33 _x38 _x42
  have h6 : ¬ p true 1 3 := fun t => c587 h _x27 _x25 _x30 t _x38 _x42
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c1198 h h1 h6 h4 t _x23 h5 _x35 h3)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h10 : ¬ p true 0 3 := fun t => c575 h _x27 t _x38 _x40 _x30 h7
  have h11 : ¬ p false 0 3 := fun t => c60 h t h2 h8 h0 h9 _x16
  exact c3 h h11 h10
theorem c2364 (_x8 : p false 1 3) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x1 : p false 0 1) (_x16 : p false 3 4) : False := by
  have h0 : ¬ p false 3 5 := fun t => c30 h _x4 _x1 _x7 _x14 t _x16
  have h1 : ¬ p false 3 6 := fun t => c150 h _x4 _x1 _x7 _x15 t _x16
  have h2 : ¬ p false 4 6 := fun t => c160 h _x2 _x1 _x8 _x16 t _x15
  have h3 : ¬ p false 4 5 := fun t => c40 h _x2 _x1 _x8 _x16 t _x14
  have h4 : ¬ p false 0 6 := fun t => c258 h t _x4 _x16 _x8 _x7 _x15
  have h5 : ¬ p false 1 6 := fun t => c218 h _x4 _x2 _x15 t _x8 _x16
  have h6 : ¬ p false 0 5 := fun t => c138 h t _x4 _x16 _x8 _x7 _x14
  exact c1874 h h6 _x10 h0 h3 h4 h5 h1 h2
theorem c2365 (_x12 : p false 2 3) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c2360 h t _x30 _x27 _x38 _x39 _x40 _x41 _x42)
  have h1 : ¬ p true 0 2 := fun t => c627 h _x27 t h0 _x38 _x40 _x41
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 1 2 := fun t => c753 h _x30 t h0 _x39 _x42 _x40
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h3)
  have h5 : ¬ p true 0 1 := fun t => c519 h _x27 t _x30 _x40 _x38 _x39
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : ¬ p true 3 4 := fun t => c2332 h t _x38 _x42 _x41 _x40 _x39
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c2361 h t _x12 h4 h0 h6 _x30 _x27 h8 _x38 _x40 _x41)
  have h10 : ¬ p true 2 5 := fun t => c2362 h t h9 _x12 h0 h6 _x30 _x27 h8 _x39 _x40
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : ¬ p true 0 4 := fun t => c2363 h t h10 h1 h0 _x30 _x27 h8 _x38 _x39 _x40 _x42
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : ¬ p false 1 5 := fun t => c58 h h13 h6 t h11 _x12 h8
  have h15 : ¬ p false 1 3 := fun t => c2364 h t h14 h13 h11 h9 h2 h4 h6 h8
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h17 : p true 1 3 := Classical.byContradiction (fun t => c8 h h15 t)
  have h18 : ¬ p true 2 6 := fun t => c799 h h16 h17 h0 t _x41 _x40
  have h19 : ¬ p true 2 4 := fun t => c829 h h16 _x30 t h0 _x39 _x42
  have h20 : ¬ p true 0 5 := fun t => c619 h _x27 t _x40 _x30 h17 _x39
  exact c2323 h h17 h10 h3 h19 h20 h5 _x27 _x30 h18 _x38 _x40 _x42
theorem c2366 (_x10 : ¬ p false 1 5) (_x35 : ¬ p true 2 5) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c2360 h t _x30 _x27 _x38 _x39 _x40 _x41 _x42)
  have h1 : ¬ p true 0 2 := fun t => c627 h _x27 t h0 _x38 _x40 _x41
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 1 2 := fun t => c753 h _x30 t h0 _x39 _x42 _x40
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h3)
  have h5 : ¬ p true 0 1 := fun t => c519 h _x27 t _x30 _x40 _x38 _x39
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : ¬ p true 3 4 := fun t => c2332 h t _x38 _x42 _x41 _x40 _x39
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h10 : ¬ p false 1 3 := fun t => c2364 h t _x10 _x4 _x14 _x15 h2 h4 h6 h8
  have h11 : ¬ p true 2 6 := fun t => c847 h h9 _x30 _x41 t h0 _x38
  have h12 : ¬ p true 2 4 := fun t => c829 h h9 _x30 t h0 _x39 _x42
  have h13 : p true 1 3 := Classical.byContradiction (fun t => c8 h h10 t)
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c2323 h h13 _x35 h3 h12 t h5 _x27 _x30 h11 _x38 _x40 _x42)
  exact c619 h _x27 h14 _x40 _x30 h13 _x39
theorem c2367 (_x10 : p false 1 5) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x1 : p false 0 1) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p false 3 5 := fun t => c30 h _x4 _x1 _x7 _x14 t _x16
  have h1 : ¬ p false 3 6 := fun t => c150 h _x4 _x1 _x7 _x15 t _x16
  have h2 : ¬ p false 1 3 := fun t => c98 h _x4 _x2 _x14 _x10 t _x16
  have h3 : ¬ p false 4 6 := fun t => c408 h _x4 _x1 _x10 _x14 _x15 t
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h h2 t)
  have h5 : ¬ p true 0 3 := fun t => c551 h _x27 t h4 _x30 _x40 _x42
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : ¬ p false 2 4 := fun t => c60 h h6 _x1 _x10 _x14 t _x16
  have h8 : ¬ p false 4 5 := fun t => c32 h h6 _x1 _x7 _x14 t _x16
  have h9 : ¬ p false 1 4 := fun t => c100 h h6 _x2 _x14 _x10 t _x16
  exact c1612 h h2 _x12 h0 h1 h9 h7 h8 h3
theorem c2368 (_x4 : p false 0 4) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p false 2 3 := fun t => c2365 h t _x30 _x27 _x38 _x39 _x40 _x41 _x42
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c2360 h t _x30 _x27 _x38 _x39 _x40 _x41 _x42)
  have h2 : ¬ p true 0 2 := fun t => c627 h _x27 t h1 _x38 _x40 _x41
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : ¬ p true 1 2 := fun t => c753 h _x30 t h1 _x39 _x42 _x40
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h6 : ¬ p true 0 1 := fun t => c519 h _x27 t _x30 _x40 _x38 _x39
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : ¬ p true 3 4 := fun t => c2332 h t _x38 _x42 _x41 _x40 _x39
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p false 1 5 := fun t => c2367 h t _x4 _x14 _x15 h0 h3 h5 h7 _x30 _x27 h9 _x40 _x42
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c2366 h h10 t _x4 _x14 _x15 _x30 _x27 _x38 _x39 _x40 _x41 _x42)
  exact c849 h h11 _x30 _x41 _x39 h1 h12
theorem c2369 (_x25 : p true 0 4) (_x23 : ¬ p true 0 2) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 2 5 := fun t => c723 h _x27 _x25 _x40 t _x33 _x39
  exact c2363 h _x25 h0 _x23 _x33 _x30 _x27 _x16 _x38 _x39 _x40 _x42
theorem c2370 (_x15 : p false 2 6) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 3 4 := fun t => c2332 h t _x38 _x42 _x41 _x40 _x39
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c2360 h t _x30 _x27 _x38 _x39 _x40 _x41 _x42)
  have h3 : ¬ p true 0 2 := fun t => c627 h _x27 t h2 _x38 _x40 _x41
  have h4 : ¬ p true 0 4 := fun t => c2369 h t h3 h2 _x30 _x27 h1 _x38 _x39 _x40 _x42
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h7 : ¬ p false 2 5 := fun t => c2368 h h5 t _x15 _x30 _x27 _x38 _x39 _x40 _x41 _x42
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : ¬ p true 1 3 := fun t => c797 h _x30 t h2 h8 _x42 _x41
  have h10 : ¬ p true 1 6 := fun t => c843 h t _x30 _x40 h8 h2 _x39
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  exact c218 h h5 h6 _x15 h12 h11 h1
theorem c2371 (_x30 : p true 1 4) (_x27 : p true 0 6) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 3 4 := fun t => c2332 h t _x38 _x42 _x41 _x40 _x39
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c2360 h t _x30 _x27 _x38 _x39 _x40 _x41 _x42)
  have h3 : ¬ p true 1 2 := fun t => c753 h _x30 t h2 _x39 _x42 _x40
  have h4 : ¬ p true 0 2 := fun t => c627 h _x27 t h2 _x38 _x40 _x41
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h3)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h7 : ¬ p true 0 4 := fun t => c2369 h t h4 h2 _x30 _x27 h1 _x38 _x39 _x40 _x42
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : ¬ p false 2 6 := fun t => c2370 h t _x30 _x27 _x38 _x39 _x40 _x41 _x42
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : ¬ p true 1 5 := fun t => c847 h t _x30 _x41 h10 h2 _x38
  have h12 : ¬ p true 1 3 := fun t => c801 h _x30 t h2 h10 _x42 _x40
  have h13 : ¬ p true 1 6 := fun t => c845 h t _x30 _x40 _x38 h2 h10
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h17 : ¬ p false 3 5 := fun t => c78 h h8 h6 h5 h14 t h1
  have h18 : ¬ p false 2 5 := fun t => c98 h h8 h6 t h14 h15 h1
  have h19 : ¬ p false 3 6 := fun t => c198 h h8 h6 h5 h16 t h1
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  have h21 : ¬ p true 0 3 := fun t => c675 h _x27 t h2 h20 _x40 _x41
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h21)
  have h23 : p true 0 5 := Classical.byContradiction (fun t => c909 h h4 h21 h7 t h3 h12 h11 h13)
  have h24 : ¬ p false 4 6 := fun t => c200 h h22 h6 h5 h16 t h1
  have h25 : ¬ p false 4 5 := fun t => c80 h h22 h6 h5 h14 t h1
  have h26 : ¬ p true 2 4 := fun t => c739 h _x27 h23 _x40 t h2 _x39
  have h27 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h26)
  have h28 : ¬ p false 0 6 := fun t => c214 h t h6 h27 h1 h15 h16
  have h29 : ¬ p false 0 5 := fun t => c94 h t h6 h27 h1 h15 h14
  exact c1868 h h29 h18 h17 h25 h28 h9 h19 h24
theorem c2372 (_x13 : p false 2 4) (_x19 : ¬ p false 4 5) (_x17 : ¬ p false 3 5) (_x20 : ¬ p false 4 6) (_x18 : ¬ p false 3 6) (_x10 : p false 1 5) (_x11 : p false 1 6) (_x8 : p false 1 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x16 : p false 3 4) : False := by
  have h0 : ¬ p false 0 6 := fun t => c214 h t _x2 _x13 _x16 _x8 _x11
  have h1 : ¬ p false 0 5 := fun t => c94 h t _x2 _x13 _x16 _x8 _x10
  exact c1868 h h1 _x14 _x17 _x19 h0 _x15 _x18 _x20
theorem c2373 (_x34 : p true 2 4) (_x32 : ¬ p true 1 6) (_x29 : ¬ p true 1 3) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x33 : p true 2 3) (_x30 : ¬ p true 1 4) (_x27 : p true 0 6) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 0 2 := fun t => c627 h _x27 t _x33 _x38 _x40 _x41
  have h1 : ¬ p true 0 5 := fun t => c739 h _x27 t _x40 _x34 _x33 _x39
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c910 h h0 _x24 _x25 h1 t _x29 _x30 _x32)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c907 h h0 _x24 _x25 h1 _x29 _x30 t _x32)
  exact c763 h h3 h2 _x34 _x41 _x39 _x38
theorem c2374 (_x10 : p false 1 5) (_x13 : p false 2 4) (_x11 : p false 1 6) (_x8 : p false 1 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x16 : p false 3 4) : False := by
  have h0 : ¬ p false 3 6 := fun t => c212 h _x3 _x2 _x13 _x9 _x11 t
  have h1 : ¬ p false 4 6 := fun t => c216 h _x3 _x2 _x13 t _x11 _x8
  have h2 : ¬ p false 4 5 := fun t => c96 h _x3 _x2 _x13 t _x10 _x8
  have h3 : ¬ p false 3 5 := fun t => c92 h _x3 _x2 _x13 _x9 _x10 t
  exact c2372 h _x13 h2 h3 h1 h0 _x10 _x11 _x8 _x14 _x15 _x2 _x16
theorem c2375 (_x19 : ¬ p false 4 5) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x6 : ¬ p false 0 6) (_x13 : p false 2 4) (_x8 : p false 1 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c1863 h _x10 _x14 t _x19 _x6 _x15 _x18 _x20)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c1878 h t _x10 _x14 _x19 _x6 _x15 _x18 _x20)
  exact c134 h h1 _x4 _x13 _x7 _x8 h0
theorem c2376 (_x13 : p false 2 4) (_x11 : p false 1 6) (_x8 : p false 1 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x33 : p true 2 3) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p true 0 2 := fun t => c627 h _x27 t _x33 _x38 _x40 _x41
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p false 0 6 := fun t => c214 h t h2 _x13 _x16 _x8 _x11
  have h4 : ¬ p false 4 6 := fun t => c216 h _x3 h2 _x13 t _x11 _x8
  have h5 : ¬ p false 3 6 := fun t => c212 h _x3 h2 _x13 _x9 _x11 t
  have h6 : ¬ p false 1 5 := fun t => c2374 h t _x13 _x11 _x8 _x14 _x15 _x3 h2 _x9 _x16
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h8 : ¬ p true 0 1 := fun t => c291 h _x27 t h7 _x38 _x33 h0
  have h9 : ¬ p true 1 2 := fun t => c751 h h7 t _x33 _x39 _x41 _x40
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c2375 h t h11 h6 h5 h4 h3 _x13 _x8 _x14 _x15 _x4)
  have h13 : ¬ p false 0 5 := fun t => c106 h t _x3 _x8 h11 _x13 h12
  have h14 : ¬ p false 3 5 := fun t => c28 h _x3 h10 h11 _x13 h12 t
  exact c1960 h h5 h4 h6 _x14 h14 h13 h3 _x4 _x3 _x8 _x13
theorem c2377 (_x34 : p true 2 4) (_x29 : ¬ p true 1 3) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x33 : p true 2 3) (_x30 : ¬ p true 1 4) (_x27 : p true 0 6) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 0 2 := fun t => c627 h _x27 t _x33 _x38 _x40 _x41
  have h1 : ¬ p true 0 5 := fun t => c739 h _x27 t _x40 _x34 _x33 _x39
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c2373 h _x34 t _x29 _x25 _x24 _x33 _x30 _x27 _x38 _x39 _x40 _x41)
  have h3 : ¬ p true 1 5 := fun t => c859 h h2 t _x40 _x34 _x33 _x39
  have h4 : ¬ p true 1 2 := fun t => c759 h h2 t _x34 _x40 _x38 _x39
  exact c911 h h0 _x24 _x25 h1 h4 _x29 _x30 h3
theorem c2378 (_x20 : ¬ p false 4 6) (_x1 : p false 0 1) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x19 : ¬ p false 4 5) (_x7 : p false 1 2) (_x11 : ¬ p false 1 6) (_x13 : p false 2 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c1870 h _x5 _x14 _x17 _x19 t _x11 _x15 _x20)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c1867 h _x5 _x14 _x17 _x19 _x11 _x15 t _x20)
  exact c146 h h0 _x1 _x7 _x13 _x16 h1
theorem c2379 (_x31 : ¬ p true 1 5) (_x28 : ¬ p true 1 2) (_x11 : ¬ p false 1 6) (_x13 : p false 2 4) (_x29 : ¬ p true 1 3) (_x8 : p false 1 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x23 : ¬ p true 0 2) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x30 : ¬ p true 1 4) (_x16 : p false 3 4) (_x39 : p true 3 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c911 h _x23 _x24 _x25 t _x28 _x29 _x30 _x31)
  have h7 : ¬ p false 4 5 := fun t => c96 h h2 h3 _x13 t h5 _x8
  have h8 : ¬ p false 0 5 := fun t => c94 h t h3 _x13 _x16 _x8 h5
  have h9 : ¬ p false 3 5 := fun t => c92 h h2 h3 _x13 h4 h5 t
  have h10 : ¬ p true 0 1 := fun t => c303 h h6 t h1 _x39 _x33 _x35
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c2378 h t h11 h9 h8 h7 h0 _x11 _x13 _x14 _x15 _x16)
  have h13 : ¬ p false 0 6 := fun t => c226 h t h2 _x8 h0 _x13 h12
  have h14 : ¬ p false 3 6 := fun t => c148 h h2 h11 h0 _x13 h12 t
  exact c1871 h h8 _x14 h9 h7 h13 _x11 _x15 h14
theorem c2380 (_x10 : p false 1 5) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x11 : ¬ p false 1 6) (_x13 : p false 2 4) (_x8 : p false 1 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x16 : p false 3 4) : False := by
  have h0 : ¬ p false 4 5 := fun t => c96 h _x3 _x2 _x13 t _x10 _x8
  have h1 : ¬ p false 0 5 := fun t => c94 h t _x2 _x13 _x16 _x8 _x10
  have h2 : ¬ p false 3 5 := fun t => c92 h _x3 _x2 _x13 _x9 _x10 t
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c2378 h t _x1 h2 h1 h0 _x7 _x11 _x13 _x14 _x15 _x16)
  have h4 : ¬ p false 0 6 := fun t => c226 h t _x3 _x8 _x7 _x13 h3
  have h5 : ¬ p false 3 6 := fun t => c148 h _x3 _x1 _x7 _x13 h3 t
  exact c1871 h h1 _x14 h2 h0 h4 _x11 _x15 h5
theorem c2381 (_x20 : p false 4 6) (_x19 : ¬ p false 4 5) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x11 : ¬ p false 1 6) (_x13 : p false 2 4) (_x8 : p false 1 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x16 : p false 3 4) : False := by
  have h0 : ¬ p false 0 6 := fun t => c226 h t _x3 _x8 _x7 _x13 _x20
  have h1 : ¬ p false 3 6 := fun t => c148 h _x3 _x1 _x7 _x13 _x20 t
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c1881 h t _x10 _x14 _x19 h0 _x11 _x15 h1)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c1866 h _x10 _x14 t _x19 h0 _x11 _x15 h1)
  exact c26 h h2 _x1 _x7 _x13 _x16 h3
theorem c2382 (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x11 : ¬ p false 1 6) (_x13 : p false 2 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c1877 h t _x10 _x14 _x19 _x11 _x15 _x18 _x20)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c1862 h _x10 _x14 t _x19 _x11 _x15 _x18 _x20)
  exact c26 h h0 _x1 _x7 _x13 _x16 h1
theorem c2383 (_x19 : ¬ p false 4 5) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x11 : ¬ p false 1 6) (_x13 : p false 2 4) (_x8 : p false 1 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x4 : p false 0 4) (_x16 : p false 3 4) : False := by
  have h0 : ¬ p false 4 6 := fun t => c2381 h t _x19 _x10 _x1 _x7 _x11 _x13 _x8 _x14 _x15 _x3 _x16
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c2382 h t h0 _x19 _x10 _x1 _x7 _x11 _x13 _x14 _x15 _x16)
  have h2 : ¬ p false 0 6 := fun t => c254 h t _x4 _x13 _x7 _x8 h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c1880 h t _x10 _x14 _x19 h2 _x11 _x15 h0)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c1865 h _x10 _x14 t _x19 h2 _x11 _x15 h0)
  exact c26 h h3 _x1 _x7 _x13 _x16 h4
theorem c2384 (_x20 : ¬ p false 4 6) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x11 : ¬ p false 1 6) (_x13 : p false 2 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c1885 h _x5 _x10 _x14 _x17 t _x11 _x15 _x20)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c1882 h _x5 _x10 _x14 _x17 _x11 _x15 t _x20)
  exact c146 h h0 _x1 _x7 _x13 _x16 h1
theorem c2385 (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x16 : p false 3 4) (_x7 : p false 1 2) (_x11 : ¬ p false 1 6) (_x13 : p false 2 4) (_x8 : p false 1 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x4 : p false 0 4) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c2383 h t _x10 _x1 _x7 _x11 _x13 _x8 _x14 _x15 _x3 _x4 _x16)
  have h1 : ¬ p false 0 5 := fun t => c106 h t _x3 _x8 _x7 _x13 h0
  have h2 : ¬ p false 3 5 := fun t => c28 h _x3 _x1 _x7 _x13 h0 t
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c2384 h t h2 h1 _x10 _x1 _x7 _x11 _x13 _x14 _x15 _x16)
  have h4 : ¬ p false 0 6 := fun t => c226 h t _x3 _x8 _x7 _x13 h3
  have h5 : ¬ p false 3 6 := fun t => c148 h _x3 _x1 _x7 _x13 h3 t
  exact c1886 h h1 _x10 _x14 h2 h4 _x11 _x15 h5
theorem c2386 (_x29 : ¬ p true 1 3) (_x8 : p false 1 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x30 : ¬ p true 1 4) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p true 0 3 := fun t => c675 h _x27 t _x33 _x35 _x40 _x41
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c627 h _x27 t _x33 _x38 _x40 _x41
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p true 0 4 := fun t => c723 h _x27 t _x40 _x35 _x33 _x39
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : ¬ p true 2 4 := fun t => c2377 h t _x29 h5 h1 _x33 _x30 _x27 _x38 _x39 _x40 _x41
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p false 1 6 := fun t => c2376 h h8 t _x8 _x14 _x15 h2 _x33 _x4 h6 _x27 _x16 _x38 _x39 _x40 _x41
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p true 1 2 := fun t => c747 h h10 t _x33 _x38 _x40 _x41
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h11)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c2379 h t h11 h9 h8 _x29 _x8 _x14 _x15 h5 h1 h3 _x33 _x35 _x30 _x16 _x39)
  have h14 : ¬ p true 0 1 := fun t => c291 h _x27 t h13 _x38 _x33 h0
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h16 : ¬ p false 1 5 := fun t => c2380 h t h15 h12 h9 h8 _x8 _x14 _x15 h2 h4 h6 _x16
  exact c2385 h h16 h15 _x16 h12 h9 h8 _x8 _x14 _x15 h2 _x4
theorem c2387 (_x8 : p false 1 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x30 : ¬ p true 1 4) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p true 0 3 := fun t => c675 h _x27 t _x33 _x35 _x40 _x41
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : ¬ p true 0 4 := fun t => c723 h _x27 t _x40 _x35 _x33 _x39
  have h4 : ¬ p true 0 2 := fun t => c627 h _x27 t _x33 _x38 _x40 _x41
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c2386 h t _x8 _x14 _x15 _x33 _x35 _x4 _x30 _x27 _x16 _x38 _x39 _x40 _x41)
  have h7 : ¬ p true 1 2 := fun t => c773 h h6 t _x35 _x40 _x41 _x39
  have h8 : ¬ p true 1 5 := fun t => c799 h t h6 _x33 h0 _x41 _x40
  have h9 : ¬ p true 1 6 := fun t => c795 h t h6 _x33 _x35 _x40 _x41
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c908 h h4 h1 h3 t h7 _x30 h8 h9)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h12 : ¬ p true 2 4 := fun t => c739 h _x27 h10 _x40 t _x33 _x39
  have h13 : ¬ p false 2 4 := fun t => c2376 h t h11 _x8 _x14 _x15 h2 _x33 _x4 h5 _x27 _x16 _x38 _x39 _x40 _x41
  exact c13 h h13 h12
theorem c2388 (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x30 : ¬ p true 1 4) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p true 0 3 := fun t => c675 h _x27 t _x33 _x35 _x40 _x41
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c627 h _x27 t _x33 _x38 _x40 _x41
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p true 0 4 := fun t => c723 h _x27 t _x40 _x35 _x33 _x39
  have h6 : ¬ p false 1 3 := fun t => c2387 h t _x14 _x15 _x33 _x35 _x4 _x30 _x27 _x16 _x38 _x39 _x40 _x41
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c8 h h6 t)
  have h8 : ¬ p true 1 2 := fun t => c773 h h7 t _x35 _x40 _x41 _x39
  have h9 : ¬ p true 1 5 := fun t => c799 h t h7 _x33 h0 _x41 _x40
  have h10 : ¬ p true 1 6 := fun t => c795 h t h7 _x33 _x35 _x40 _x41
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h8)
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c908 h h3 h1 h5 t h8 _x30 h9 h10)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h15 : ¬ p false 3 6 := fun t => c198 h _x4 h4 h11 h14 t _x16
  have h16 : ¬ p false 4 6 := fun t => c200 h h2 h4 h11 h14 t _x16
  have h17 : ¬ p false 3 5 := fun t => c78 h _x4 h4 h11 h12 t _x16
  have h18 : ¬ p false 4 5 := fun t => c80 h h2 h4 h11 h12 t _x16
  have h19 : ¬ p true 2 4 := fun t => c739 h _x27 h13 _x40 t _x33 _x39
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h19)
  have h21 : ¬ p false 0 5 := fun t => c124 h t h2 _x16 h20 h11 h12
  have h22 : ¬ p false 0 6 := fun t => c244 h t h2 _x16 h20 h11 h14
  exact c1868 h h21 _x14 h17 h18 h22 _x15 h15 h16
theorem c2389 (_x15 : ¬ p false 2 6) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x30 : ¬ p true 1 4) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 0 3 := fun t => c675 h _x27 t _x33 _x35 _x40 _x41
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : ¬ p true 0 2 := fun t => c627 h _x27 t _x33 _x38 _x40 _x41
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : ¬ p true 0 4 := fun t => c723 h _x27 t _x40 _x35 _x33 _x39
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c2388 h t _x15 _x33 _x35 _x4 _x30 _x27 _x16 _x38 _x39 _x40 _x41)
  have h8 : ¬ p false 1 5 := fun t => c100 h h1 h3 h7 t h5 _x16
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h10 : ¬ p true 0 1 := fun t => c291 h _x27 t h9 _x38 _x33 h6
  have h11 : ¬ p true 1 2 := fun t => c751 h h9 t _x33 _x39 _x41 _x40
  have h12 : ¬ p true 1 3 := fun t => c799 h h9 t _x33 h6 _x41 _x40
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h11)
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h16 : ¬ p true 2 4 := fun t => c2377 h t h12 h4 h0 _x33 _x30 _x27 _x38 _x39 _x40 _x41
  have h17 : ¬ p false 3 5 := fun t => c30 h _x4 h13 h14 h7 t _x16
  have h18 : ¬ p false 4 5 := fun t => c32 h h1 h13 h14 h7 t _x16
  have h19 : ¬ p false 0 5 := fun t => c122 h t h1 _x16 h5 h14 h7
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c2337 h _x15 t h3 h14 h18 h17 _x4 h8 h19 h20 h1 h15)
  have h22 : ¬ p false 4 6 := fun t => c216 h h1 h3 h20 t h21 h15
  have h23 : ¬ p false 3 6 := fun t => c212 h h1 h3 h20 h5 h21 t
  have h24 : ¬ p false 0 6 := fun t => c214 h t h3 h20 _x16 h15 h21
  exact c1964 h h23 h22 h8 h17 h18 h19 h24 _x4 h1 h15 h20
theorem c2390 (_x14 : p false 2 5) (_x13 : p false 2 4) (_x20 : ¬ p false 4 6) (_x18 : ¬ p false 3 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x16 : p false 3 4) : False := by
  have h0 : ¬ p false 1 5 := fun t => c100 h _x3 _x2 _x14 t _x9 _x16
  have h1 : ¬ p false 4 5 := fun t => c108 h _x4 _x3 _x8 _x7 _x14 t
  have h2 : ¬ p false 0 5 := fun t => c122 h t _x3 _x16 _x9 _x7 _x14
  have h3 : ¬ p false 3 5 := fun t => c128 h _x4 _x3 t _x14 _x7 _x9
  exact c1964 h _x18 _x20 h0 h3 h1 h2 _x6 _x4 _x3 _x8 _x13
theorem c2391 (_x19 : ¬ p false 4 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x20 : ¬ p false 4 6) (_x18 : ¬ p false 3 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x11 : ¬ p false 1 6) (_x3 : p false 0 3) (_x4 : p false 0 4) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c1970 h _x18 _x20 t _x10 _x14 _x19 _x6 _x4 _x3 _x8 _x13)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c1879 h t _x10 _x14 _x19 _x6 _x11 _x18 _x20)
  exact c134 h h1 _x4 _x13 _x7 _x8 h0
theorem c2392 (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x20 : ¬ p false 4 6) (_x18 : ¬ p false 3 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x11 : ¬ p false 1 6) (_x3 : p false 0 3) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x27 : p true 0 6) (_x39 : p true 3 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : ¬ p true 0 1 := fun t => c287 h _x27 t h0 _x35 _x33 _x39
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c2391 h t _x10 _x14 _x13 _x20 _x18 _x6 _x8 _x7 _x11 _x3 _x4)
  have h4 : ¬ p false 0 5 := fun t => c106 h t _x3 _x8 _x7 _x13 h3
  have h5 : ¬ p false 3 5 := fun t => c28 h _x3 h2 _x7 _x13 h3 t
  exact c1884 h h4 _x10 _x14 h5 _x6 _x11 _x18 _x20
theorem c2393 (_x33 : p true 2 3) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x30 : ¬ p true 1 4) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p true 0 2 := fun t => c627 h _x27 t _x33 _x38 _x40 _x41
  have h2 : ¬ p true 0 3 := fun t => c675 h _x27 t _x33 _x35 _x40 _x41
  have h3 : ¬ p true 0 4 := fun t => c723 h _x27 t _x40 _x35 _x33 _x39
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c2389 h t _x33 _x35 _x4 _x30 _x27 _x16 _x38 _x39 _x40 _x41)
  have h7 : ¬ p false 1 6 := fun t => c220 h h5 h4 h6 t h0 _x16
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p true 1 2 := fun t => c747 h h8 t _x33 _x38 _x40 _x41
  have h10 : ¬ p true 1 3 := fun t => c795 h h8 t _x33 _x35 _x40 _x41
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h13 : ¬ p true 2 4 := fun t => c2377 h t h10 h3 h2 _x33 _x30 _x27 _x38 _x39 _x40 _x41
  have h14 : ¬ p false 0 6 := fun t => c242 h t h5 _x16 h0 h11 h6
  have h15 : ¬ p false 3 6 := fun t => c248 h _x4 h5 t h6 h11 h0
  have h16 : ¬ p false 4 6 := fun t => c224 h h5 h4 h6 t h0 h12
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h18 : ¬ p false 2 5 := fun t => c2390 h t h17 h16 h15 h14 h12 h11 h5 h4 _x4 h0 _x16
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c2392 h t h18 h17 h16 h15 h14 h12 h11 h7 h5 _x33 _x35 _x4 _x27 _x39)
  have h20 : ¬ p false 3 5 := fun t => c78 h _x4 h4 h11 h19 t _x16
  have h21 : ¬ p false 4 5 := fun t => c80 h h5 h4 h11 h19 t _x16
  have h22 : ¬ p false 0 5 := fun t => c94 h t h4 h17 _x16 h12 h19
  exact c1869 h h22 h18 h20 h21 h14 h7 h15 h16
theorem c2399 (_x10 : p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : p false 1 2) (_x1 : p false 0 1) (_x18 : ¬ p false 3 6) (_x11 : ¬ p false 1 6) (_x2 : p false 0 2) (_x6 : ¬ p false 0 6) (_x14 : ¬ p false 2 5) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x16 : p false 3 4) : False := by
  have h0 : ¬ p false 3 5 := fun t => c78 h _x4 _x2 _x7 _x10 t _x16
  have h1 : ¬ p false 0 5 := fun t => c140 h t _x4 _x16 _x12 _x7 _x10
  have h2 : ¬ p false 4 5 := fun t => c68 h _x2 _x1 _x10 t _x16 _x12
  exact c1869 h h1 _x14 h0 h2 _x6 _x11 _x18 _x20
theorem c2401 (_x19 : ¬ p false 4 5) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x18 : ¬ p false 3 6) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x7 : p false 1 2) (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x16 : p false 3 4) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c1879 h t _x10 _x14 _x19 _x6 _x11 _x18 _x20)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c1864 h _x10 _x14 t _x19 _x6 _x11 _x18 _x20)
  exact c26 h h0 _x1 _x7 _x13 _x16 h1
theorem c2408 (_x8 : p false 1 3) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p false 4 5 := fun t => c36 h _x4 _x1 _x8 _x12 _x14 t
  have h1 : ¬ p false 3 5 := fun t => c42 h _x4 _x1 _x8 t _x14 _x13
  have h2 : ¬ p false 3 6 := fun t => c162 h _x4 _x1 _x8 t _x15 _x13
  exact c1874 h _x5 _x10 h1 h0 _x6 _x11 h2 _x20
theorem c2410 (_x18 : ¬ p false 3 6) (_x19 : ¬ p false 4 5) (_x17 : ¬ p false 3 5) (_x3 : p false 0 3) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x9 : p false 1 4) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c1873 h _x5 _x10 _x17 _x19 t _x15 _x18 _x20)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c1872 h _x5 _x10 _x17 _x19 t _x15 _x18 _x20)
  exact c238 h h0 _x3 _x12 _x13 _x9 h1
theorem c2412 (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x9 : p false 1 4) : False := by
  have h0 : ¬ p false 1 6 := fun t => c182 h _x4 _x1 t _x18 _x12 _x13
  have h1 : ¬ p false 0 6 := fun t => c166 h t _x1 _x9 _x13 _x12 _x18
  exact c1875 h _x5 _x10 _x17 _x19 h1 h0 _x15 _x20
theorem c2430 (_x10 : p false 1 5) (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x2 : p false 0 2) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  have h0 : ¬ p false 0 5 := fun t => c136 h t _x4 _x13 _x12 _x8 _x10
  have h1 : ¬ p false 4 5 := fun t => c84 h _x4 _x2 _x12 _x8 _x10 t
  exact c1871 h h0 _x14 _x17 h1 _x6 _x11 _x15 _x18
theorem c2431 (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x6 : ¬ p false 0 6) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c1886 h t _x10 _x14 _x17 _x6 _x11 _x15 _x18)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c1866 h _x10 _x14 _x17 t _x6 _x11 _x15 _x18)
  exact c34 h h0 _x1 _x8 _x12 _x13 h1
theorem c2433 (_x10 : p false 1 5) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x2 : p false 0 2) (_x6 : ¬ p false 0 6) (_x1 : p false 0 1) (_x13 : p false 2 4) : False := by
  have h0 : ¬ p false 3 4 := fun t => c64 h _x2 _x1 _x10 _x17 t _x13
  have h1 : ¬ p false 1 4 := fun t => c92 h _x3 _x2 _x13 t _x10 _x17
  exact c1824 h _x4 h1 h0 _x19 _x6 _x11 _x18 _x21
theorem c2434 (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x20 : p false 4 6) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  have h0 : ¬ p false 4 5 := fun t => c44 h _x2 _x1 _x8 _x17 t _x13
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h h0 t)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h3 : ¬ p false 3 6 := fun t => c164 h _x2 _x1 _x8 t _x20 _x13
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : ¬ p false 0 6 := fun t => c154 h t _x1 _x8 _x12 _x13 _x20
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h10 : ¬ p true 0 3 := fun t => c701 h h9 t h4 h8 h7 h1
  have h11 : ¬ p true 1 2 := fun t => c485 h h6 h9 h1 h7 t h2
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h11)
  have h14 : ¬ p false 5 6 := fun t => c644 h h12 _x2 _x13 _x20 t _x17
  have h15 : ¬ p false 1 5 := fun t => c2433 h t h14 h12 _x4 h0 _x17 _x11 h3 _x2 h5 _x1 _x13
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c1881 h t h15 _x14 h0 h5 _x11 _x15 h3)
  have h17 : ¬ p false 3 4 := fun t => c2381 h _x20 h0 h15 _x1 h13 _x11 _x13 _x8 _x14 _x15 h12 t
  have h18 : ¬ p false 1 4 := fun t => c46 h h16 _x1 t _x13 _x12 _x17
  exact c2013 h h3 _x11 _x4 h18 h0 h17 h5 _x8 h12 h16 h13
theorem c2435 (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x20 : p false 4 6) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : ¬ p false 3 6 := fun t => c164 h _x2 _x1 _x8 t _x20 _x13
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : ¬ p false 0 6 := fun t => c154 h t _x1 _x8 _x12 _x13 _x20
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : ¬ p false 4 5 := fun t => c44 h _x2 _x1 _x8 _x17 t _x13
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c2434 h t _x17 _x11 _x2 _x1 _x20 _x8 _x13 _x12 _x14 _x15)
  have h10 : ¬ p false 1 5 := fun t => c62 h h9 _x1 t _x17 _x12 _x13
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c1881 h t h10 _x14 h7 h3 _x11 _x15 h1)
  have h13 : ¬ p false 1 4 := fun t => c46 h h12 _x1 t _x13 _x12 _x17
  have h14 : ¬ p false 1 2 := fun t => c134 h h12 h9 _x13 t _x8 _x17
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c7 h h14 t)
  have h17 : ¬ p true 0 1 := fun t => c399 h h4 t h15 h8 h5 h6
  have h18 : ¬ p true 1 3 := fun t => c821 h h15 t h2 h6 h5 h8
  have h19 : ¬ p true 0 2 := fun t => c455 h h4 t h5 h8 h15 h0
  have h20 : ¬ p true 2 3 := fun t => c843 h h0 h15 h8 h5 t h2
  have h21 : ¬ p true 3 4 := fun t => c841 h h11 h15 t h2 h6 h5
  have h22 : ¬ p true 0 4 := fun t => c471 h h4 t h15 h11 h5 h6
  have h23 : ¬ p true 3 5 := fun t => c781 h h15 h16 h6 h2 t h8
  have h24 : ¬ p true 0 5 := fun t => c499 h h4 t h8 h15 h16 h6
  exact c1011 h h17 h19 h22 h24 h18 h20 h21 h23
theorem c2436 (_x11 : ¬ p false 1 6) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x20 : p false 4 6) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  have h0 : ¬ p false 3 6 := fun t => c164 h _x2 _x1 _x8 t _x20 _x13
  have h1 : ¬ p false 0 6 := fun t => c154 h t _x1 _x8 _x12 _x13 _x20
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : ¬ p false 3 5 := fun t => c2435 h t _x11 _x2 _x1 _x20 _x8 _x13 _x12 _x14 _x15
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c2431 h t h5 _x11 h0 h1 _x1 _x8 _x13 _x12 _x14 _x15)
  have h8 : ¬ p false 0 4 := fun t => c2430 h h7 t h5 _x11 h0 _x2 h1 _x8 _x13 _x12 _x14 _x15
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p true 3 4 := fun t => c719 h h2 h9 t h6 h3 h4
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h12 : ¬ p false 4 5 := fun t => c68 h _x2 _x1 h7 t h11 _x12
  have h13 : ¬ p false 0 5 := fun t => c94 h t _x2 _x13 h11 _x8 h7
  exact c1871 h h13 _x14 h5 h12 h1 _x11 _x15 h0
theorem c2437 (_x2 : p false 0 2) (_x1 : p false 0 1) (_x20 : p false 4 6) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p false 3 6 := fun t => c164 h _x2 _x1 _x8 t _x20 _x13
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c2436 h t _x2 _x1 _x20 _x8 _x13 _x12 _x14 _x15)
  have h5 : ¬ p false 0 3 := fun t => c216 h t _x2 _x13 _x20 h4 _x8
  have h6 : ¬ p false 3 4 := fun t => c188 h _x2 _x1 h4 _x20 t _x12
  have h7 : ¬ p false 0 4 := fun t => c204 h t _x2 _x12 _x8 h4 _x20
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h11 : ¬ p true 4 5 := fun t => c701 h h10 h8 h3 h1 h0 t
  have h12 : ¬ p true 0 5 := fun t => c721 h t h10 h9 h3 h1 h0
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  exact c34 h h14 _x1 _x8 _x12 _x13 h13
theorem c2440 (_x32 : ¬ p true 1 6) (_x31 : ¬ p true 1 5) (_x28 : ¬ p true 1 2) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x35 : p true 2 5) (_x27 : p true 0 6) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c1287 h _x28 t _x31 _x32 _x34 _x37 _x40 _x41)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1297 h t _x28 _x31 _x32 _x34 _x37 _x40 _x41)
  exact c279 h _x27 h1 h0 _x38 _x35 _x36
theorem c2455 (_x4 : ¬ p false 0 4) (_x3 : ¬ p false 0 3) (_x2 : ¬ p false 0 2) (_x20 : ¬ p false 4 6) (_x9 : p false 1 4) (_x17 : p false 3 5) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) (_x18 : ¬ p false 3 6) (_x12 : p false 2 3) (_x13 : p false 2 4) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c1112 h _x2 _x3 _x4 t _x15 _x18 _x20 _x21)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1132 h t _x2 _x3 _x4 _x15 _x18 _x20 _x21)
  exact c46 h h0 h1 _x9 _x13 _x12 _x17
theorem c2456 (_x3 : ¬ p false 0 3) (_x2 : ¬ p false 0 2) (_x20 : ¬ p false 4 6) (_x9 : p false 1 4) (_x17 : p false 3 5) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) (_x18 : ¬ p false 3 6) (_x12 : p false 2 3) (_x7 : p false 1 2) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x13 : p false 2 4) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c2455 h t _x3 _x2 _x20 _x9 _x17 _x15 _x21 _x18 _x12 _x13)
  have h1 : ¬ p false 0 1 := fun t => c62 h h0 t _x10 _x17 _x12 _x13
  have h2 : ¬ p false 0 5 := fun t => c140 h t h0 _x16 _x12 _x7 _x10
  exact c1127 h h1 _x2 _x3 h2 _x15 _x18 _x20 _x21
theorem c2457 (_x2 : ¬ p false 0 2) (_x20 : ¬ p false 4 6) (_x9 : p false 1 4) (_x17 : p false 3 5) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x12 : p false 2 3) (_x7 : p false 1 2) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x13 : p false 2 4) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c2456 h t _x2 _x20 _x9 _x17 _x15 _x21 _x18 _x12 _x7 _x10 _x16 _x13)
  have h1 : ¬ p false 0 5 := fun t => c114 h t h0 _x12 _x7 _x9 _x19
  have h2 : ¬ p false 0 4 := fun t => c126 h t h0 _x17 _x10 _x7 _x13
  have h3 : ¬ p false 0 1 := fun t => c66 h h0 t _x10 _x19 _x13 _x12
  exact c1122 h h3 _x2 h2 h1 _x15 _x18 _x20 _x21
theorem c2459 (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) (_x14 : ¬ p false 2 5) (_x9 : p false 1 4) (_x20 : p false 4 6) (_x15 : p false 2 6) (_x12 : p false 2 3) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x11 : p false 1 6) : False := by
  have h0 : ¬ p false 0 4 := fun t => c218 h t _x2 _x15 _x11 _x8 _x16
  have h1 : ¬ p false 0 3 := fun t => c220 h t _x2 _x15 _x11 _x9 _x16
  have h2 : ¬ p false 0 1 := fun t => c160 h _x2 t _x8 _x16 _x20 _x15
  have h3 : ¬ p false 0 6 := fun t => c202 h t _x2 _x12 _x8 _x9 _x20
  exact c1067 h h2 h1 h0 h3 _x14 _x17 _x19 _x21
theorem c2460 (_x4 : ¬ p false 0 4) (_x3 : ¬ p false 0 3) (_x2 : ¬ p false 0 2) (_x19 : ¬ p false 4 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x8 : p false 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c1062 h _x2 _x3 _x4 t _x14 _x17 _x19 _x21)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1082 h t _x2 _x3 _x4 _x14 _x17 _x19 _x21)
  exact c158 h h0 h1 _x8 _x16 _x13 _x15
theorem c2466 (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x3 : ¬ p false 0 3) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x17 : ¬ p false 3 5) (_x12 : p false 2 3) (_x7 : p false 1 2) (_x16 : p false 3 4) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1086 h t _x2 _x3 _x4 _x10 _x14 _x17 _x19)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c1066 h _x2 _x3 _x4 t _x10 _x14 _x17 _x19)
  exact c142 h h1 h0 _x7 _x12 _x16 _x20
theorem c2473 (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x17 : ¬ p false 3 5) (_x12 : p false 2 3) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x11 : p false 1 6) : False := by
  have h0 : ¬ p false 0 4 := fun t => c204 h t _x2 _x12 _x8 _x11 _x20
  have h1 : ¬ p false 0 1 := fun t => c188 h _x2 t _x11 _x20 _x16 _x12
  have h2 : ¬ p false 0 6 := fun t => c202 h t _x2 _x12 _x8 _x9 _x20
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c2459 h _x2 _x19 _x17 _x21 t _x9 _x20 _x15 _x12 _x16 _x8 _x11)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c1068 h h1 _x3 h0 h2 t _x17 _x19 _x21)
  exact c850 h _x11 h4 h3 _x12 _x16 _x20
theorem c2474 (_x21 : ¬ p false 5 6) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x17 : ¬ p false 3 5) (_x12 : p false 2 3) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x11 : p false 1 6) : False := by
  have h0 : ¬ p false 0 4 := fun t => c204 h t _x2 _x12 _x8 _x11 _x20
  have h1 : ¬ p false 0 1 := fun t => c188 h _x2 t _x11 _x20 _x16 _x12
  have h2 : ¬ p false 0 6 := fun t => c202 h t _x2 _x12 _x8 _x9 _x20
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c2473 h t _x21 _x15 _x3 _x2 _x20 _x17 _x12 _x9 _x16 _x8 _x11)
  have h4 : ¬ p false 2 5 := fun t => c794 h _x11 _x8 _x12 t h3 _x20
  have h5 : ¬ p false 1 5 := fun t => c860 h _x11 t h3 _x16 _x12 _x15
  exact c1070 h h1 _x3 h0 h2 h5 h4 _x17 _x21
theorem c2529 (_x30 : p true 1 4) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x35 : p true 2 5) : False := by
  have h0 : ¬ p true 1 3 := fun t => c823 h _x31 t _x39 _x41 _x34 _x35
  have h1 : ¬ p true 2 3 := fun t => c849 h _x31 _x30 _x41 _x39 t _x35
  have h2 : ¬ p true 3 5 := fun t => c833 h _x31 _x30 _x34 _x36 _x39 t
  have h3 : ¬ p true 3 4 := fun t => c841 h _x31 _x30 t _x39 _x36 _x35
  exact c1011 h _x22 _x23 _x25 _x26 h0 h1 h3 h2
end A5.SevenCert
