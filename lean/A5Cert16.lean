import A5Cert15
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c3215 (_x6 : ¬ p 0 6) (_x14 : ¬ p 2 3) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h1 : p 0 1 := Classical.byContradiction (fun t => c3189 h t _x4 _x25 _x26 _x27)
  have h2 : ¬ p 1 6 := fun t => c1456 h _x4 h1 t _x26 _x27 _x25
  have h3 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h4 : ¬ p 2 4 := fun t => c3211 h t _x4 _x25 _x26 _x27
  have h5 : p 1 5 := Classical.byContradiction (fun t => c2153 h h2 t h3 _x14 h4 h0)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c1625 h _x6 t h3 _x14 h4 h0)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c3212 h t _x6 h5 h4 h2 h3 _x4 h0 _x25 _x27)
  have h8 : ¬ p 1 2 := fun t => c800 h _x4 h1 t h7 _x27 _x25
  have h9 : ¬ p 2 7 := fun t => c820 h _x4 h1 h5 h7 t _x25
  have h10 : p 3 6 := Classical.byContradiction (fun t => c3214 h t _x6 _x14 h4 h2 h1 h3 _x4 h0 _x25 _x27)
  have h11 : ¬ p 0 3 := fun t => c1984 h _x4 t h10 _x26 _x27 _x25
  have h12 : ¬ p 3 7 := fun t => c2010 h h6 _x4 _x25 t h10 _x26
  exact c659 h _x6 h11 h12 h9 h8 h2
theorem c3216 (_x14 : ¬ p 2 3) (_x17 : ¬ p 2 6) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c3211 h t _x4 _x25 _x26 _x27
  have h1 : p 0 1 := Classical.byContradiction (fun t => c3189 h t _x4 _x25 _x26 _x27)
  have h2 : ¬ p 1 6 := fun t => c1456 h _x4 h1 t _x26 _x27 _x25
  have h3 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : p 1 5 := Classical.byContradiction (fun t => c2153 h h2 t h3 _x14 h0 h4)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c3215 h t _x14 _x4 _x25 _x26 _x27)
  have h7 : ¬ p 1 4 := fun t => c1444 h h6 h1 t _x25 _x27 _x26
  have h8 : ¬ p 1 7 := fun t => c1480 h h6 _x4 _x25 t h5 _x26
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2143 h h2 h7 t h3 _x14 _x17)
  have h10 : p 3 7 := Classical.byContradiction (fun t => c2349 h h8 h2 h4 h0 _x14 t)
  have h11 : ¬ p 0 3 := fun t => c1986 h h6 t h10 _x25 h9 _x26
  have h12 : ¬ p 3 6 := fun t => c2000 h h6 _x4 h9 _x27 h10 t
  have h13 : p 0 2 := Classical.byContradiction (fun t => c191 h h11 t h0 h7 h2 h12)
  have h14 : p 2 7 := Classical.byContradiction (fun t => c2335 h h8 h7 h4 h12 _x14 t)
  exact c824 h h13 h1 h5 h9 _x25 h14
theorem c3217 (_x18 : p 2 7) (_x17 : ¬ p 2 6) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c3216 h t _x17 _x4 _x25 _x26 _x27)
  have h1 : ¬ p 2 4 := fun t => c3211 h t _x4 _x25 _x26 _x27
  have h2 : p 0 1 := Classical.byContradiction (fun t => c3189 h t _x4 _x25 _x26 _x27)
  have h3 : ¬ p 1 6 := fun t => c1456 h _x4 h2 t _x26 _x27 _x25
  have h4 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h5 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h6 : ¬ p 1 3 := fun t => c256 h _x4 h2 t h0 _x18 _x25
  have h7 : p 4 5 := Classical.byContradiction (fun t => c2113 h h3 h6 h4 t h1 _x17)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c2109 h h3 h6 h4 t h1 h5)
  have h9 : ¬ p 3 6 := fun t => c2582 h _x18 h0 t _x26 h7 _x25
  have h10 : ¬ p 1 2 := fun t => c804 h _x4 h2 t _x18 _x27 h7
  have h11 : ¬ p 1 5 := fun t => c820 h _x4 h2 t h8 _x18 _x25
  exact c2061 h h11 h10 h1 h5 h9 h4
theorem c3218 (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c3217 h t _x17 _x4 _x25 _x26 _x27
  have h1 : p 2 3 := Classical.byContradiction (fun t => c3216 h t _x17 _x4 _x25 _x26 _x27)
  have h2 : ¬ p 2 4 := fun t => c3211 h t _x4 _x25 _x26 _x27
  have h3 : p 0 1 := Classical.byContradiction (fun t => c3189 h t _x4 _x25 _x26 _x27)
  have h4 : ¬ p 1 6 := fun t => c1456 h _x4 h3 t _x26 _x27 _x25
  have h5 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h6 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h7 : p 3 7 := Classical.byContradiction (fun t => c2403 h h4 _x11 h5 t h0 _x17)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c2155 h h4 _x11 h5 t h2 _x17)
  have h9 : ¬ p 1 2 := fun t => c244 h _x4 h3 t h1 h7 _x25
  have h10 : ¬ p 0 6 := fun t => c1996 h t _x4 h8 h7 _x27 _x26
  have h11 : p 3 6 := Classical.byContradiction (fun t => c2061 h _x11 h9 h2 h6 t h5)
  have h12 : p 0 3 := Classical.byContradiction (fun t => c461 h h10 t h5 _x11 h9 _x17)
  exact c1984 h _x4 h12 h11 _x26 _x27 _x25
theorem c3219 (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c3218 h t _x17 _x4 _x25 _x26 _x27)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c3216 h t _x17 _x4 _x25 _x26 _x27)
  have h2 : ¬ p 2 4 := fun t => c3211 h t _x4 _x25 _x26 _x27
  have h3 : p 0 1 := Classical.byContradiction (fun t => c3189 h t _x4 _x25 _x26 _x27)
  have h4 : ¬ p 1 6 := fun t => c1456 h _x4 h3 t _x26 _x27 _x25
  have h5 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h6 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h7 : ¬ p 0 3 := fun t => c1984 h _x4 t _x21 _x26 _x27 _x25
  have h8 : ¬ p 0 2 := fun t => c396 h t h3 h0 _x26 _x21 h1
  have h9 : p 4 5 := Classical.byContradiction (fun t => c1555 h h7 h8 _x17 h6 t h5)
  have h10 : p 1 3 := Classical.byContradiction (fun t => c195 h h7 h8 h2 h6 h4 t)
  exact c1068 h _x4 h3 h10 _x21 _x26 h9
theorem c3220 (_x16 : ¬ p 2 5) (_x3 : ¬ p 0 3) (_x21 : ¬ p 3 6) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c3211 h t _x4 _x25 _x26 _x27
  have h1 : p 0 1 := Classical.byContradiction (fun t => c3189 h t _x4 _x25 _x26 _x27)
  have h2 : ¬ p 1 6 := fun t => c1456 h _x4 h1 t _x26 _x27 _x25
  have h3 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : p 0 6 := Classical.byContradiction (fun t => c1581 h t _x3 h3 _x16 h0 h4)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c2129 h h2 t h0 _x16 h3 _x21)
  exact c1444 h h5 h1 h6 _x25 _x27 _x26
theorem c3221 (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c3219 h t _x17 _x4 _x25 _x26 _x27
  have h1 : p 1 5 := Classical.byContradiction (fun t => c3218 h t _x17 _x4 _x25 _x26 _x27)
  have h2 : ¬ p 2 7 := fun t => c3217 h t _x17 _x4 _x25 _x26 _x27
  have h3 : p 2 3 := Classical.byContradiction (fun t => c3216 h t _x17 _x4 _x25 _x26 _x27)
  have h4 : ¬ p 2 4 := fun t => c3211 h t _x4 _x25 _x26 _x27
  have h5 : p 0 1 := Classical.byContradiction (fun t => c3189 h t _x4 _x25 _x26 _x27)
  have h6 : ¬ p 1 6 := fun t => c1456 h _x4 h5 t _x26 _x27 _x25
  have h7 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1789 h t _x3 h0 h7 h4 h2)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c3220 h t _x3 h0 _x4 _x25 _x26 _x27)
  have h10 : ¬ p 1 2 := fun t => c800 h _x4 h5 t h9 _x27 _x25
  have h11 : ¬ p 3 7 := fun t => c506 h h8 h5 h1 h9 h3 t
  have h12 : ¬ p 3 4 := fun t => c1726 h h8 _x4 t h3 h9 _x27
  exact c2297 h h6 h10 h2 h11 h12 h7
theorem c3222 (_x17 : ¬ p 2 6) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c3211 h t _x4 _x25 _x26 _x27
  have h1 : p 0 1 := Classical.byContradiction (fun t => c3189 h t _x4 _x25 _x26 _x27)
  have h2 : ¬ p 1 6 := fun t => c1456 h _x4 h1 t _x26 _x27 _x25
  have h3 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : ¬ p 2 7 := fun t => c3217 h t _x17 _x4 _x25 _x26 _x27
  have h6 : p 1 5 := Classical.byContradiction (fun t => c3218 h t _x17 _x4 _x25 _x26 _x27)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c3221 h t _x17 _x4 _x25 _x26 _x27)
  have h8 : ¬ p 1 3 := fun t => c1232 h _x4 h7 t h6 _x27 _x25
  have h9 : ¬ p 4 5 := fun t => c3213 h h7 t h5 h6 h0 h2 h1 _x4 h4 _x25 _x27
  exact c2113 h h2 h8 h3 h9 h0 _x17
theorem c3223 (_x11 : p 1 5) (_x3 : p 0 3) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c3222 h t _x4 _x25 _x26 _x27)
  have h1 : ¬ p 2 4 := fun t => c3211 h t _x4 _x25 _x26 _x27
  have h2 : p 0 1 := Classical.byContradiction (fun t => c3189 h t _x4 _x25 _x26 _x27)
  have h3 : ¬ p 1 6 := fun t => c1456 h _x4 h2 t _x26 _x27 _x25
  have h4 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h5 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h6 : ¬ p 2 3 := fun t => c394 h _x3 h2 _x11 _x26 h0 t
  have h7 : ¬ p 1 3 := fun t => c1232 h _x4 _x3 t _x11 _x27 _x25
  have h8 : p 0 6 := Classical.byContradiction (fun t => c3215 h t h6 _x4 _x25 _x26 _x27)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c2109 h h3 h7 h4 t h1 h5)
  exact c1940 h h8 _x4 _x25 _x27 h9 h0
theorem c3224 (_x3 : p 0 3) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c3222 h t _x4 _x25 _x26 _x27)
  have h1 : ¬ p 0 2 := fun t => c1912 h _x4 t h0 _x26 _x27 _x25
  have h2 : ¬ p 2 4 := fun t => c3211 h t _x4 _x25 _x26 _x27
  have h3 : p 0 1 := Classical.byContradiction (fun t => c3189 h t _x4 _x25 _x26 _x27)
  have h4 : ¬ p 1 6 := fun t => c1456 h _x4 h3 t _x26 _x27 _x25
  have h5 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h6 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h7 : ¬ p 3 6 := fun t => c1984 h _x4 _x3 t _x26 _x27 _x25
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1533 h t h1 h2 h6 h7 h5)
  have h9 : ¬ p 2 7 := fun t => c1938 h h8 _x4 _x25 t h0 _x26
  have h10 : ¬ p 1 5 := fun t => c3223 h t _x3 _x4 _x25 _x26 _x27
  have h11 : p 2 3 := Classical.byContradiction (fun t => c2153 h h4 h10 h5 t h2 h6)
  have h12 : p 1 2 := Classical.byContradiction (fun t => c2061 h h10 t h2 h6 h7 h5)
  have h13 : ¬ p 3 4 := fun t => c2572 h h0 h11 t _x25 _x27 _x26
  have h14 : ¬ p 1 7 := fun t => c576 h h8 _x3 h11 h12 t _x27
  exact c2347 h h14 h4 h7 h13 h2 h9
theorem c3225 (_x11 : ¬ p 1 5) (_x9 : p 1 3) (_x2 : ¬ p 0 2) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x1 : p 0 1) (_x20 : ¬ p 3 5) (_x24 : ¬ p 4 6) (_x26 : p 5 6) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2153 h _x12 _x11 _x20 t _x15 _x24)
  have h1 : p 0 5 := Classical.byContradiction (fun t => c739 h t _x2 _x15 _x24 _x12 _x11)
  exact c376 h h1 _x1 _x9 h0 _x17 _x26
theorem c3226 (_x14 : p 2 3) (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c3189 h t _x4 _x25 _x26 _x27)
  have h1 : ¬ p 1 6 := fun t => c1456 h _x4 h0 t _x26 _x27 _x25
  have h2 : p 2 6 := Classical.byContradiction (fun t => c3222 h t _x4 _x25 _x26 _x27)
  have h3 : ¬ p 0 2 := fun t => c1912 h _x4 t h2 _x26 _x27 _x25
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : ¬ p 2 4 := fun t => c3211 h t _x4 _x25 _x26 _x27
  have h6 : ¬ p 0 3 := fun t => c3224 h t _x4 _x25 _x26 _x27
  have h7 : p 1 3 := Classical.byContradiction (fun t => c195 h h6 h3 h5 h4 h1 t)
  have h8 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h9 : ¬ p 3 4 := fun t => c2572 h h2 _x14 t _x25 _x27 _x26
  have h10 : ¬ p 0 5 := fun t => c376 h t h0 h7 _x14 h2 _x26
  have h11 : ¬ p 1 7 := fun t => c2378 h t h7 _x14 h2 _x26 _x27
  have h12 : p 0 7 := Classical.byContradiction (fun t => c1325 h t h6 h9 h4 h1 h11)
  have h13 : p 3 6 := Classical.byContradiction (fun t => c1533 h h10 h3 h5 h4 t h8)
  exact c1370 h h12 h0 h7 h13 _x26 _x27
theorem c3227 (_x4 : p 0 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h1 : ¬ p 3 5 := fun t => c3137 h t _x4 _x25 _x26 _x27
  have h2 : p 0 1 := Classical.byContradiction (fun t => c3189 h t _x4 _x25 _x26 _x27)
  have h3 : ¬ p 1 6 := fun t => c1456 h _x4 h2 t _x26 _x27 _x25
  have h4 : ¬ p 2 4 := fun t => c3211 h t _x4 _x25 _x26 _x27
  have h5 : p 2 6 := Classical.byContradiction (fun t => c3222 h t _x4 _x25 _x26 _x27)
  have h6 : ¬ p 0 2 := fun t => c1912 h _x4 t h5 _x26 _x27 _x25
  have h7 : ¬ p 0 3 := fun t => c3224 h t _x4 _x25 _x26 _x27
  have h8 : p 1 3 := Classical.byContradiction (fun t => c195 h h7 h6 h4 h0 h3 t)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c3225 h t h8 h6 h5 h4 h3 h2 h1 h0 _x26)
  have h10 : ¬ p 2 3 := fun t => c3226 h t _x4 _x25 _x26 _x27
  have h11 : p 0 6 := Classical.byContradiction (fun t => c3215 h t h10 _x4 _x25 _x26 _x27)
  have h12 : ¬ p 1 4 := fun t => c1444 h h11 h2 t _x25 _x27 _x26
  have h13 : ¬ p 2 5 := fun t => c1940 h h11 _x4 _x25 _x27 t h5
  have h14 : ¬ p 2 7 := fun t => c992 h h11 h2 h9 _x27 t h5
  have h15 : ¬ p 1 7 := fun t => c1480 h h11 _x4 _x25 t h9 _x26
  have h16 : ¬ p 3 4 := fun t => c1150 h h11 _x4 t h8 h9 _x26
  exact c2257 h h15 h12 h16 h1 h13 h14
theorem c3228 (_x14 : ¬ p 2 3) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h1 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h2 : p 1 5 := Classical.byContradiction (fun t => c1127 h h1 _x3 _x20 t _x12 h0)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c215 h h1 _x3 _x14 t _x12 h0)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c165 h _x3 t _x12 h0 _x15 _x14)
  have h5 : ¬ p 0 7 := fun t => c986 h t h4 h3 _x17 _x26 _x27
  have h6 : ¬ p 1 4 := fun t => c2440 h t h3 _x17 _x26 _x27 _x25
  have h7 : p 1 7 := Classical.byContradiction (fun t => c337 h h5 _x3 _x14 _x15 h6 t)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c217 h t _x3 _x14 _x15 h6 _x12)
  have h9 : ¬ p 4 5 := fun t => c2438 h h7 h3 _x17 _x26 t _x25
  have h10 : ¬ p 2 7 := fun t => c992 h h8 h4 h2 _x27 t _x17
  exact c1705 h h5 _x3 _x20 h9 _x15 h10
theorem c3229 (_x13 : p 1 7) (_x1 : p 0 1) (_x14 : p 2 3) (_x3 : ¬ p 0 3) (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c2378 h _x13 t _x14 _x17 _x26 _x27
  have h1 : ¬ p 0 2 := fun t => c1008 h t _x1 _x13 _x27 _x26 _x17
  exact c195 h _x3 h1 _x15 _x24 _x12 h0
theorem c3230 (_x1 : p 0 1) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c3228 h t _x20 _x3 _x17 _x12 _x15 _x25 _x26 _x27)
  have h1 : ¬ p 3 4 := fun t => c2572 h _x17 h0 t _x25 _x27 _x26
  have h2 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h3 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h4 : p 1 5 := Classical.byContradiction (fun t => c1127 h h3 _x3 _x20 t _x12 h2)
  have h5 : ¬ p 1 7 := fun t => c3229 h t _x1 h0 _x3 _x17 _x12 _x15 h2 _x26 _x27
  have h6 : p 3 7 := Classical.byContradiction (fun t => c1337 h h3 _x3 t h5 _x12 h2)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1325 h t _x3 h1 h2 _x12 h5)
  have h8 : ¬ p 4 5 := fun t => c2586 h _x17 h0 h6 _x25 t _x26
  have h9 : ¬ p 1 2 := fun t => c986 h h7 _x1 t _x17 _x26 _x27
  have h10 : ¬ p 3 6 := fun t => c1374 h h7 _x1 h4 _x26 t h6
  exact c2057 h _x12 h9 _x15 h8 _x20 h10
theorem c3231 (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h1 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h2 : p 2 3 := Classical.byContradiction (fun t => c3228 h t _x20 _x3 _x17 _x12 _x15 _x25 _x26 _x27)
  have h3 : ¬ p 3 4 := fun t => c2572 h _x17 h2 t _x25 _x27 _x26
  have h4 : ¬ p 0 1 := fun t => c3230 h t _x20 _x3 _x17 _x12 _x15 _x25 _x26 _x27
  have h5 : p 4 5 := Classical.byContradiction (fun t => c1099 h _x3 h4 _x12 h1 t _x20)
  have h6 : ¬ p 3 7 := fun t => c2586 h _x17 h2 t _x25 h5 _x26
  have h7 : p 1 7 := Classical.byContradiction (fun t => c1337 h h0 _x3 h6 t _x12 h1)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1309 h t h4 _x12 h1 h3 h6)
  have h9 : ¬ p 1 3 := fun t => c2378 h h7 t h2 _x17 _x26 _x27
  have h10 : ¬ p 0 2 := fun t => c1910 h h8 t _x17 _x26 h5 _x25
  exact c195 h _x3 h10 _x15 h1 _x12 h9
theorem c3232 (_x7 : p 0 7) (_x2 : p 0 2) (_x13 : p 1 7) (_x1 : ¬ p 0 1) (_x14 : p 2 3) (_x20 : p 3 5) (_x3 : ¬ p 0 3) (_x17 : p 2 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h1 : ¬ p 4 5 := fun t => c1638 h _x7 _x2 _x14 _x20 t _x25
  have h2 : ¬ p 1 5 := fun t => c1022 h _x7 _x2 _x17 _x26 t _x13
  have h3 : ¬ p 3 6 := fun t => c1834 h _x7 _x2 _x17 t _x20 _x27
  exact c1087 h _x3 _x1 h2 h1 h0 h3
theorem c3233 (_x13 : p 1 7) (_x1 : ¬ p 0 1) (_x14 : p 2 3) (_x3 : ¬ p 0 3) (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c2572 h _x17 _x14 t _x25 _x27 _x26
  have h1 : p 3 5 := Classical.byContradiction (fun t => c3231 h t _x3 _x17 _x12 _x15 _x25 _x26 _x27)
  have h2 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h3 : ¬ p 1 3 := fun t => c2378 h _x13 t _x14 _x17 _x26 _x27
  have h4 : p 0 2 := Classical.byContradiction (fun t => c195 h _x3 t _x15 h2 _x12 h3)
  have h5 : ¬ p 0 7 := fun t => c3232 h t h4 _x13 _x1 _x14 h1 _x3 _x17 _x25 _x26 _x27
  have h6 : p 2 7 := Classical.byContradiction (fun t => c925 h h5 _x1 _x12 h2 _x15 t)
  have h7 : p 3 7 := Classical.byContradiction (fun t => c1309 h h5 _x1 _x12 h2 h0 t)
  have h8 : ¬ p 1 2 := fun t => c2366 h _x13 t _x17 _x26 h1 h7
  have h9 : ¬ p 0 6 := fun t => c1842 h t h4 h6 h7 h1 _x26
  exact c223 h h9 _x3 h0 _x15 h8 _x12
theorem c3234 (_x13 : ¬ p 1 7) (_x14 : p 2 3) (_x3 : ¬ p 0 3) (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c2572 h _x17 _x14 t _x25 _x27 _x26
  have h1 : p 3 5 := Classical.byContradiction (fun t => c3231 h t _x3 _x17 _x12 _x15 _x25 _x26 _x27)
  have h2 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : p 3 7 := Classical.byContradiction (fun t => c1337 h h2 _x3 t _x13 _x12 h3)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1325 h t _x3 h0 h3 _x12 _x13)
  have h6 : ¬ p 4 5 := fun t => c2586 h _x17 _x14 h4 _x25 t _x26
  have h7 : ¬ p 0 5 := fun t => c1878 h h5 t _x26 _x17 _x14 h4
  have h8 : ¬ p 0 6 := fun t => c1886 h h5 t _x17 _x14 h1 _x27
  have h9 : ¬ p 0 2 := fun t => c1838 h h5 t _x17 _x26 h1 h4
  have h10 : ¬ p 1 2 := fun t => c3070 h t _x15 h9 _x17 h6 _x3 h8 h4 _x25 _x26 _x27
  exact c729 h h7 h9 h10 _x12 h3 h6
theorem c3235 (_x14 : p 2 3) (_x3 : ¬ p 0 3) (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h1 : p 1 7 := Classical.byContradiction (fun t => c3234 h t _x14 _x3 _x17 _x12 _x15 _x25 _x26 _x27)
  have h2 : ¬ p 0 1 := fun t => c3229 h h1 t _x14 _x3 _x17 _x12 _x15 h0 _x26 _x27
  exact c3233 h h1 h2 _x14 _x3 _x17 _x12 _x15 _x25 _x26 _x27
theorem c3236 (_x3 : ¬ p 0 3) (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h1 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h2 : p 3 5 := Classical.byContradiction (fun t => c3231 h t _x3 _x17 _x12 _x15 _x25 _x26 _x27)
  have h3 : ¬ p 2 3 := fun t => c3235 h t _x3 _x17 _x12 _x15 _x25 _x26 _x27
  have h4 : p 1 2 := Classical.byContradiction (fun t => c215 h h0 _x3 h3 t _x12 h1)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c165 h _x3 t _x12 h1 _x15 h3)
  have h6 : ¬ p 0 7 := fun t => c986 h t h5 h4 _x17 _x26 _x27
  have h7 : ¬ p 1 4 := fun t => c2440 h t h4 _x17 _x26 _x27 _x25
  have h8 : p 1 7 := Classical.byContradiction (fun t => c337 h h6 _x3 h3 _x15 h7 t)
  have h9 : ¬ p 3 6 := fun t => c2362 h h8 h4 _x17 t h2 _x27
  have h10 : ¬ p 0 2 := fun t => c1008 h t h5 h8 _x27 _x26 _x17
  exact c191 h _x3 h10 _x15 h7 _x12 h9
theorem c3237 (_x13 : p 1 7) (_x1 : p 0 1) (_x14 : ¬ p 2 3) (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3236 h t _x17 _x12 _x15 _x25 _x26 _x27)
  have h1 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h2 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h3 : ¬ p 0 2 := fun t => c1008 h t _x1 _x13 _x27 _x26 _x17
  have h4 : ¬ p 3 6 := fun t => c1392 h h0 _x1 _x13 _x27 _x26 t
  have h5 : p 1 3 := Classical.byContradiction (fun t => c183 h h1 h3 _x14 t _x12 h2)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c187 h h1 h3 _x14 h4 _x12 t)
  have h7 : ¬ p 0 6 := fun t => c1396 h t h0 h5 _x13 _x27 _x26
  have h8 : ¬ p 3 5 := fun t => c1200 h h0 _x1 h6 _x25 _x27 t
  have h9 : ¬ p 0 5 := fun t => c1228 h t h0 h5 h6 _x25 _x27
  exact c1625 h h7 h9 h8 _x14 _x15 h2
theorem c3238 (_x1 : p 0 1) (_x14 : ¬ p 2 3) (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3236 h t _x17 _x12 _x15 _x25 _x26 _x27)
  have h1 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h2 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h3 : ¬ p 1 7 := fun t => c3237 h t _x1 _x14 _x17 _x12 _x15 _x25 _x26 _x27
  have h4 : p 3 7 := Classical.byContradiction (fun t => c2349 h h3 _x12 h2 _x15 _x14 t)
  have h5 : ¬ p 0 2 := fun t => c1840 h h0 t _x17 _x26 _x27 h4
  have h6 : p 2 7 := Classical.byContradiction (fun t => c953 h h1 h5 t h3 _x12 h2)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c183 h h1 h5 _x14 t _x12 h2)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c941 h t h5 _x15 h2 _x12 h3)
  have h9 : ¬ p 0 6 := fun t => c608 h t _x1 h7 h4 h6 _x17
  have h10 : ¬ p 0 5 := fun t => c1866 h t h0 h4 h6 _x17 _x26
  have h11 : ¬ p 3 5 := fun t => c1854 h h8 h0 t _x26 _x17 h6
  exact c1625 h h9 h10 h11 _x14 _x15 h2
theorem c3239 (_x13 : ¬ p 1 7) (_x14 : ¬ p 2 3) (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h1 : ¬ p 0 1 := fun t => c3238 h t _x14 _x17 _x12 _x15 _x25 _x26 _x27
  have h2 : p 3 6 := Classical.byContradiction (fun t => c161 h h0 h1 _x12 t _x14 _x15)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c3236 h t _x17 _x12 _x15 _x25 _x26 _x27)
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : p 3 7 := Classical.byContradiction (fun t => c2349 h _x13 _x12 h4 _x15 _x14 t)
  have h6 : ¬ p 0 2 := fun t => c1840 h h3 t _x17 _x26 _x27 h5
  have h7 : p 2 7 := Classical.byContradiction (fun t => c953 h h0 h6 t _x13 _x12 h4)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c167 h h6 h1 _x12 h4 t _x14)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c183 h h0 h6 _x14 t _x12 h4)
  have h10 : ¬ p 0 5 := fun t => c1866 h t h3 h5 h7 _x17 _x26
  have h11 : ¬ p 1 2 := fun t => c2376 h h9 t h7 _x27 _x26 h2
  have h12 : ¬ p 3 5 := fun t => c2638 h h7 _x17 _x26 t h8 _x25
  have h13 : ¬ p 1 4 := fun t => c2512 h t h9 h2 _x26 _x27 _x25
  exact c109 h h10 h0 h13 h11 _x14 h12
theorem c3240 (_x11 : p 1 5) (_x13 : p 1 7) (_x21 : p 3 6) (_x1 : ¬ p 0 1) (_x14 : ¬ p 2 3) (_x3 : p 0 3) (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h1 : ¬ p 3 4 := fun t => c2550 h _x13 _x11 _x26 _x21 t _x25
  have h2 : ¬ p 0 7 := fun t => c1406 h t _x3 _x21 _x26 _x11 _x13
  have h3 : p 0 2 := Classical.byContradiction (fun t => c167 h t _x1 _x12 h0 h1 _x14)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c1309 h h2 _x1 _x12 h0 h1 t)
  exact c1840 h _x3 h3 _x17 _x26 _x27 h4
theorem c3241 (_x2 : p 0 2) (_x8 : ¬ p 1 2) (_x20 : p 3 5) (_x21 : p 3 6) (_x3 : p 0 3) (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h1 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h2 : ¬ p 2 7 := fun t => c1848 h _x3 _x2 t _x27 _x26 _x21
  have h3 : ¬ p 0 7 := fun t => c1834 h t _x2 _x17 _x21 _x20 _x27
  exact c965 h h3 h0 h1 _x12 _x8 h2
theorem c3242 (_x14 : ¬ p 2 3) (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3236 h t _x17 _x12 _x15 _x25 _x26 _x27)
  have h1 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h2 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h3 : ¬ p 0 1 := fun t => c3238 h t _x14 _x17 _x12 _x15 _x25 _x26 _x27
  have h4 : p 3 6 := Classical.byContradiction (fun t => c161 h h1 h3 _x12 t _x14 _x15)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c3239 h t _x14 _x17 _x12 _x15 _x25 _x26 _x27)
  have h6 : ¬ p 1 5 := fun t => c3240 h t h5 h4 h3 _x14 h0 _x17 _x12 _x25 _x26 _x27
  have h7 : p 3 5 := Classical.byContradiction (fun t => c2153 h _x12 h6 t _x14 _x15 h2)
  have h8 : ¬ p 1 2 := fun t => c2362 h h5 t _x17 h4 h7 _x27
  have h9 : ¬ p 0 2 := fun t => c3241 h t h8 h7 h4 h0 _x17 _x12 _x25 _x26 _x27
  have h10 : p 3 4 := Classical.byContradiction (fun t => c167 h h9 h3 _x12 h2 t _x14)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c743 h h1 h9 t h6 _x12 h2)
  exact c2628 h _x17 h11 _x27 _x25 h10 h4
theorem c3243 (_x1 : ¬ p 0 1) (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3236 h t _x17 _x12 _x15 _x25 _x26 _x27)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c3242 h t _x17 _x12 _x15 _x25 _x26 _x27)
  have h2 : ¬ p 0 7 := fun t => c1850 h t h0 h1 _x17 _x26 _x27
  have h3 : ¬ p 3 4 := fun t => c2572 h _x17 h1 t _x25 _x27 _x26
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : p 2 7 := Classical.byContradiction (fun t => c925 h h2 _x1 _x12 h4 _x15 t)
  have h6 : p 3 7 := Classical.byContradiction (fun t => c1309 h h2 _x1 _x12 h4 h3 t)
  have h7 : ¬ p 0 6 := fun t => c1852 h t h0 h1 h5 _x27 _x26
  have h8 : ¬ p 0 5 := fun t => c1866 h t h0 h6 h5 _x17 _x26
  have h9 : ¬ p 4 5 := fun t => c2586 h _x17 h1 h6 _x25 t _x26
  have h10 : ¬ p 0 2 := fun t => c1840 h h0 t _x17 _x26 _x27 h6
  have h11 : p 1 3 := Classical.byContradiction (fun t => c193 h h7 h10 _x15 h3 t _x12)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c1093 h h8 _x1 _x12 t h3 h9)
  have h13 : p 2 5 := Classical.byContradiction (fun t => c713 h h8 _x1 _x12 h4 _x15 t)
  have h14 : p 1 7 := Classical.byContradiction (fun t => c1489 h h2 h8 h9 h4 _x12 t)
  exact c2386 h h14 h11 h12 _x17 h13 _x27
theorem c3244 (_x13 : p 1 7) (_x1 : p 0 1) (_x19 : ¬ p 3 4) (_x14 : p 2 3) (_x3 : p 0 3) (_x17 : p 2 6) (_x4 : ¬ p 0 4) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c394 h _x3 _x1 t _x26 _x17 _x14
  have h1 : ¬ p 1 3 := fun t => c2378 h _x13 t _x14 _x17 _x26 _x27
  have h2 : ¬ p 2 5 := fun t => c526 h _x3 _x1 _x13 _x27 t _x14
  have h3 : ¬ p 0 2 := fun t => c1008 h t _x1 _x13 _x27 _x26 _x17
  exact c77 h _x4 h3 h2 h0 h1 _x19
theorem c3245 (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h1 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h2 : p 0 3 := Classical.byContradiction (fun t => c3236 h t _x17 _x12 _x15 _x25 _x26 _x27)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c3242 h t _x17 _x12 _x15 _x25 _x26 _x27)
  have h4 : ¬ p 3 4 := fun t => c2572 h _x17 h3 t _x25 _x27 _x26
  have h5 : ¬ p 0 7 := fun t => c1850 h t h2 h3 _x17 _x26 _x27
  have h6 : p 0 1 := Classical.byContradiction (fun t => c3243 h t _x17 _x12 _x15 _x25 _x26 _x27)
  have h7 : ¬ p 1 5 := fun t => c394 h h2 h6 t _x26 _x17 h3
  have h8 : ¬ p 1 7 := fun t => c3244 h t h6 h4 h3 h2 _x17 h0 _x26 _x27
  have h9 : p 3 6 := Classical.byContradiction (fun t => c1345 h h5 h0 h4 t _x12 h8)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c941 h h5 t _x15 h1 _x12 h8)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c1273 h h5 h0 h4 t h7 h8)
  have h12 : p 1 2 := Classical.byContradiction (fun t => c3241 h h10 t h11 h9 h2 _x17 _x12 _x25 _x26 _x27)
  exact c372 h h2 h6 h12 _x17 _x26 h11
theorem c3246 (_x19 : ¬ p 3 4) (_x2 : p 0 2) (_x13 : ¬ p 1 7) (_x1 : p 0 1) (_x14 : p 2 3) (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h1 : ¬ p 2 6 := fun t => c3245 h t _x12 _x15 _x25 _x26 _x27
  have h2 : p 0 7 := Classical.byContradiction (fun t => c961 h t h0 _x15 h1 _x12 _x13)
  have h3 : ¬ p 3 6 := fun t => c1826 h h2 _x2 _x14 t _x26 _x27
  have h4 : p 3 7 := Classical.byContradiction (fun t => c2343 h _x13 _x12 h1 _x15 _x19 t)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c2347 h _x13 _x12 h3 _x19 _x15 t)
  have h6 : ¬ p 0 6 := fun t => c1828 h t _x2 _x14 h4 _x27 _x26
  have h7 : ¬ p 1 5 := fun t => c516 h _x2 _x1 t _x27 h4 _x14
  have h8 : p 3 5 := Classical.byContradiction (fun t => c1153 h h6 h0 _x19 t h7 _x12)
  have h9 : ¬ p 1 2 := fun t => c492 h _x3 _x1 t h5 _x27 h8
  have h10 : ¬ p 4 5 := fun t => c1638 h h2 _x2 _x14 h8 t _x25
  exact c2077 h h7 h9 h1 h3 _x19 h10
theorem c3247 (_x2 : p 0 2) (_x13 : ¬ p 1 7) (_x1 : p 0 1) (_x14 : p 2 3) (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c3245 h t _x12 _x15 _x25 _x26 _x27
  have h1 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h2 : p 3 4 := Classical.byContradiction (fun t => c3246 h t _x2 _x13 _x1 _x14 _x3 _x12 _x15 _x25 _x26 _x27)
  have h3 : ¬ p 1 5 := fun t => c1212 h _x3 _x1 t _x27 _x25 h2
  have h4 : ¬ p 0 5 := fun t => c1636 h t _x2 _x14 h2 _x25 _x27
  exact c771 h h4 h1 _x15 h0 _x12 h3
theorem c3248 (_x13 : ¬ p 1 7) (_x1 : p 0 1) (_x14 : p 2 3) (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c3245 h t _x12 _x15 _x25 _x26 _x27
  have h1 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h2 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h3 : ¬ p 0 2 := fun t => c3247 h t _x13 _x1 _x14 _x3 _x12 _x15 _x25 _x26 _x27
  have h4 : p 2 7 := Classical.byContradiction (fun t => c953 h h1 h3 t _x13 _x12 h2)
  have h5 : ¬ p 1 4 := fun t => c274 h _x3 _x1 t _x25 h4 _x14
  have h6 : ¬ p 1 5 := fun t => c514 h _x3 _x1 t _x27 h4 _x14
  have h7 : p 0 5 := Classical.byContradiction (fun t => c753 h t h3 h0 h2 h5 h6)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c751 h h1 h3 h0 _x12 h6 t)
  exact c1690 h h7 _x3 _x14 h4 _x25 h8
theorem c3249 (_x2 : ¬ p 0 2) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x1 : p 0 1) (_x14 : p 2 3) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 5 := fun t => c526 h _x3 _x1 _x13 _x27 t _x14
  have h1 : p 1 5 := Classical.byContradiction (fun t => c743 h _x4 _x2 h0 t _x12 _x24)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c1539 h _x4 _x2 h0 t _x21 _x24)
  have h3 : ¬ p 2 7 := fun t => c514 h _x3 _x1 h1 _x27 t _x14
  have h4 : ¬ p 3 4 := fun t => c1212 h _x3 _x1 h1 _x27 _x25 t
  have h5 : ¬ p 1 4 := fun t => c1200 h _x3 _x1 t _x25 _x27 h2
  have h6 : p 0 7 := Classical.byContradiction (fun t => c957 h t _x4 h5 _x12 _x17 h3)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c177 h _x4 _x2 t _x12 _x21 h4)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1611 h t _x4 h4 _x21 _x17 h0)
  exact c600 h h6 h8 h2 _x14 h7 _x13
theorem c3250 (_x1 : p 0 1) (_x14 : p 2 3) (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c3245 h t _x12 _x15 _x25 _x26 _x27
  have h1 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h2 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h3 : p 1 7 := Classical.byContradiction (fun t => c3248 h t _x1 _x14 _x3 _x12 _x15 _x25 _x26 _x27)
  have h4 : ¬ p 2 5 := fun t => c526 h _x3 _x1 h3 _x27 t _x14
  have h5 : ¬ p 3 6 := fun t => c1392 h _x3 _x1 h3 _x27 _x26 t
  have h6 : p 0 2 := Classical.byContradiction (fun t => c3249 h t h5 h3 _x1 _x14 _x3 h0 _x12 h1 h2 _x25 _x27)
  have h7 : ¬ p 3 5 := fun t => c528 h h6 _x1 h3 _x27 t _x14
  have h8 : p 1 3 := Classical.byContradiction (fun t => c2109 h _x12 t h7 h4 _x15 h2)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1603 h t h1 _x15 h0 h5 h7)
  exact c544 h h9 h6 _x14 h8 h3 _x27
theorem c3251 (_x21 : p 3 6) (_x2 : p 0 2) (_x1 : ¬ p 0 1) (_x14 : p 2 3) (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c1826 h t _x2 _x14 _x21 _x26 _x27
  have h1 : ¬ p 2 7 := fun t => c1848 h _x3 _x2 t _x27 _x26 _x21
  exact c925 h h0 _x1 _x12 _x24 _x15 h1
theorem c3252 (_x2 : p 0 2) (_x13 : p 1 7) (_x14 : p 2 3) (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c3250 h t _x14 _x3 _x12 _x15 _x25 _x26 _x27
  have h1 : ¬ p 2 6 := fun t => c3245 h t _x12 _x15 _x25 _x26 _x27
  have h2 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : ¬ p 3 6 := fun t => c3251 h t _x2 h0 _x14 _x3 _x12 _x15 h3 _x26 _x27
  have h5 : p 1 3 := Classical.byContradiction (fun t => c141 h h2 h0 t h4 h1 _x15)
  have h6 : ¬ p 2 5 := fun t => c556 h _x3 _x2 t _x27 _x13 h5
  have h7 : ¬ p 0 5 := fun t => c544 h t _x2 _x14 h5 _x13 _x27
  exact c713 h h7 h0 _x12 h3 _x15 h6
theorem c3253 (_x5 : ¬ p 0 5) (_x9 : p 1 3) (_x13 : p 1 7) (_x1 : ¬ p 0 1) (_x14 : p 2 3) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c709 h _x5 _x1 _x12 _x17 _x15 t)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c713 h _x5 _x1 _x12 _x24 _x15 t)
  exact c2214 h _x13 _x9 _x14 h1 h0 _x25
theorem c3254 (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x14 : p 2 3) (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c3252 h t _x13 _x14 _x3 _x12 _x15 _x25 _x26 _x27
  have h1 : ¬ p 0 1 := fun t => c3250 h t _x14 _x3 _x12 _x15 _x25 _x26 _x27
  have h2 : ¬ p 2 6 := fun t => c3245 h t _x12 _x15 _x25 _x26 _x27
  have h3 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : p 3 4 := Classical.byContradiction (fun t => c163 h h0 h1 _x12 _x21 t _x15)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c141 h h3 h1 t _x21 h2 _x15)
  have h7 : ¬ p 0 6 := fun t => c1972 h t _x3 h5 _x25 _x27 _x26
  have h8 : p 0 5 := Classical.byContradiction (fun t => c3253 h t h6 _x13 h1 _x14 h2 _x12 _x15 h4 _x25)
  have h9 : ¬ p 1 2 := fun t => c576 h h8 _x3 _x14 t _x13 _x27
  have h10 : ¬ p 1 5 := fun t => c1244 h h8 _x3 h5 _x25 _x13 t
  have h11 : ¬ p 4 5 := fun t => c1234 h h8 _x3 h6 _x13 _x25 t
  exact c773 h h7 h3 h11 h10 h9 h2
theorem c3255 (_x9 : p 1 3) (_x5 : p 0 5) (_x21 : p 3 6) (_x13 : p 1 7) (_x1 : ¬ p 0 1) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c3245 h t _x12 _x15 _x25 _x26 _x27
  have h1 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h2 : ¬ p 4 5 := fun t => c2510 h _x13 _x9 _x21 _x26 t _x25
  have h3 : ¬ p 0 6 := fun t => c1426 h t _x5 _x27 _x13 _x9 _x21
  have h4 : ¬ p 0 7 := fun t => c1424 h t _x5 _x26 _x21 _x9 _x13
  have h5 : ¬ p 2 7 := fun t => c3134 h h0 _x13 t h3 _x21 _x15 _x1 h2 _x25 _x26 _x27
  exact c925 h h4 _x1 _x12 h1 _x15 h5
theorem c3256 (_x5 : p 0 5) (_x13 : p 1 7) (_x14 : p 2 3) (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c3254 h t _x13 _x14 _x3 _x12 _x15 _x25 _x26 _x27)
  have h1 : ¬ p 1 2 := fun t => c2354 h _x13 t _x14 h0 _x26 _x27
  have h2 : ¬ p 0 2 := fun t => c3252 h t _x13 _x14 _x3 _x12 _x15 _x25 _x26 _x27
  have h3 : ¬ p 0 1 := fun t => c3250 h t _x14 _x3 _x12 _x15 _x25 _x26 _x27
  have h4 : ¬ p 2 6 := fun t => c3245 h t _x12 _x15 _x25 _x26 _x27
  have h5 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h6 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h7 : ¬ p 1 3 := fun t => c3255 h t _x5 h0 _x13 h3 _x12 _x15 _x25 _x26 _x27
  have h8 : p 3 4 := Classical.byContradiction (fun t => c197 h h5 h2 h4 _x12 h7 t)
  have h9 : ¬ p 0 7 := fun t => c2022 h t _x5 _x26 h0 h8 _x25
  have h10 : ¬ p 0 6 := fun t => c1972 h t _x3 h8 _x25 _x27 _x26
  have h11 : ¬ p 1 5 := fun t => c2550 h _x13 t _x26 h0 h8 _x25
  have h12 : p 2 7 := Classical.byContradiction (fun t => c925 h h9 h3 _x12 h6 _x15 t)
  have h13 : p 4 5 := Classical.byContradiction (fun t => c773 h h10 h5 t h11 h1 h4)
  exact c1690 h _x5 _x3 _x14 h12 _x25 h13
theorem c3257 (_x13 : p 1 7) (_x14 : p 2 3) (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c3250 h t _x14 _x3 _x12 _x15 _x25 _x26 _x27
  have h1 : ¬ p 2 6 := fun t => c3245 h t _x12 _x15 _x25 _x26 _x27
  have h2 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : ¬ p 0 2 := fun t => c3252 h t _x13 _x14 _x3 _x12 _x15 _x25 _x26 _x27
  have h5 : p 3 6 := Classical.byContradiction (fun t => c3254 h t _x13 _x14 _x3 _x12 _x15 _x25 _x26 _x27)
  have h6 : ¬ p 0 5 := fun t => c3256 h t _x13 _x14 _x3 _x12 _x15 _x25 _x26 _x27
  have h7 : p 1 5 := Classical.byContradiction (fun t => c771 h h6 h2 _x15 h1 _x12 t)
  have h8 : ¬ p 1 3 := fun t => c3253 h h6 t _x13 h0 _x14 h1 _x12 _x15 h3 _x25
  have h9 : ¬ p 3 4 := fun t => c2550 h _x13 h7 _x26 h5 t _x25
  exact c197 h h2 h4 h1 _x12 h8 h9
theorem c3258 (_x21 : p 3 6) (_x18 : p 2 7) (_x7 : p 0 7) (_x1 : ¬ p 0 1) (_x14 : p 2 3) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 4 5 := fun t => c1982 h _x7 _x3 _x21 _x26 t _x25
  have h1 : ¬ p 0 5 := fun t => c1880 h _x7 t _x26 _x21 _x14 _x18
  exact c709 h h1 _x1 _x12 _x17 _x15 h0
theorem c3259 (_x5 : ¬ p 0 5) (_x7 : p 0 7) (_x1 : ¬ p 0 1) (_x14 : p 2 3) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c709 h _x5 _x1 _x12 _x17 _x15 t)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c713 h _x5 _x1 _x12 _x24 _x15 t)
  exact c1686 h _x7 _x3 _x14 h1 h0 _x25
theorem c3260 (_x14 : p 2 3) (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c3245 h t _x12 _x15 _x25 _x26 _x27
  have h1 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h2 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h3 : ¬ p 0 1 := fun t => c3250 h t _x14 _x3 _x12 _x15 _x25 _x26 _x27
  have h4 : ¬ p 1 7 := fun t => c3257 h t _x14 _x3 _x12 _x15 _x25 _x26 _x27
  have h5 : p 0 7 := Classical.byContradiction (fun t => c961 h t h1 _x15 h0 _x12 h4)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c931 h h1 h3 h4 t h0 h2)
  have h7 : ¬ p 0 6 := fun t => c1852 h t _x3 _x14 h6 _x27 _x26
  have h8 : ¬ p 3 6 := fun t => c3258 h t h6 h5 h3 _x14 _x3 h0 _x12 _x15 _x25 _x26
  have h9 : p 1 3 := Classical.byContradiction (fun t => c141 h h1 h3 t h8 h0 _x15)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c3259 h t h5 h3 _x14 _x3 h0 _x12 _x15 h2 _x25)
  have h11 : ¬ p 4 5 := fun t => c1690 h h10 _x3 _x14 h6 _x25 t
  have h12 : ¬ p 1 5 := fun t => c592 h h5 h10 t h9 _x14 h6
  exact c701 h h7 h3 h12 h11 _x15 h0
theorem c3261 (_x7 : p 0 7) (_x19 : p 3 4) (_x21 : p 3 6) (_x1 : ¬ p 0 1) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 4 5 := fun t => c1982 h _x7 _x3 _x21 _x26 t _x25
  have h1 : ¬ p 0 5 := fun t => c2022 h _x7 t _x26 _x21 _x19 _x25
  exact c709 h h1 _x1 _x12 _x17 _x15 h0
theorem c3262 (_x1 : ¬ p 0 1) (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c3260 h t _x3 _x12 _x15 _x25 _x26 _x27
  have h1 : ¬ p 2 6 := fun t => c3245 h t _x12 _x15 _x25 _x26 _x27
  have h2 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : p 1 3 := Classical.byContradiction (fun t => c135 h h2 _x1 t h0 h1 h3)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c161 h h2 _x1 _x12 t h0 _x15)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c157 h h2 _x1 _x12 h1 h0 t)
  have h7 : ¬ p 0 6 := fun t => c1972 h t _x3 h6 _x25 _x27 _x26
  have h8 : ¬ p 0 7 := fun t => c3261 h t h6 h5 _x1 _x3 h1 _x12 _x15 _x25 _x26
  have h9 : p 1 7 := Classical.byContradiction (fun t => c961 h h8 h2 _x15 h1 _x12 t)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c925 h h8 _x1 _x12 h3 _x15 t)
  have h11 : ¬ p 4 5 := fun t => c2510 h h9 h4 h5 _x26 t _x25
  exact c3134 h h1 h9 h10 h7 h5 _x15 _x1 h11 _x25 _x26 _x27
theorem c3263 (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x23 : ¬ p 4 5) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x1 : p 0 1) (_x14 : ¬ p 2 3) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x26 : p 5 6) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c1805 h _x7 _x4 _x24 _x17 _x14 t)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c1807 h _x7 _x4 _x24 _x21 _x14 t)
  have h2 : ¬ p 0 6 := fun t => c1408 h t _x3 h0 _x13 _x11 _x26
  have h3 : ¬ p 2 5 := fun t => c508 h _x3 _x1 _x11 t h1 h0
  exact c1613 h h2 _x4 _x23 h3 _x14 _x21
theorem c3264 (_x6 : ¬ p 0 6) (_x18 : p 2 7) (_x7 : p 0 7) (_x23 : ¬ p 4 5) (_x21 : ¬ p 3 6) (_x14 : ¬ p 2 3) (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x4 : ¬ p 0 4) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c2157 h _x12 t _x23 _x15 _x14 _x21)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c235 h _x6 _x4 _x15 _x14 t _x12)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c1613 h _x6 _x4 _x23 t _x14 _x21)
  exact c570 h _x7 _x3 h1 h0 h2 _x18
theorem c3265 (_x18 : p 2 7) (_x23 : ¬ p 4 5) (_x13 : p 1 7) (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h1 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h2 : ¬ p 2 6 := fun t => c3245 h t _x12 _x15 _x25 _x26 _x27
  have h3 : ¬ p 2 3 := fun t => c3260 h t _x3 _x12 _x15 _x25 _x26 _x27
  have h4 : p 0 1 := Classical.byContradiction (fun t => c3262 h t _x3 _x12 _x15 _x25 _x26 _x27)
  have h5 : ¬ p 3 6 := fun t => c1392 h _x3 h4 _x13 _x27 _x26 t
  have h6 : p 1 5 := Classical.byContradiction (fun t => c2157 h _x12 t _x23 _x15 h3 h5)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c3263 h t h6 _x23 h5 _x13 h4 h3 _x3 h2 h1 h0 _x26)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c3264 h t _x18 h7 _x23 h5 h3 _x3 _x12 _x15 h1)
  have h9 : ¬ p 1 4 := fun t => c1444 h h8 h4 t _x25 _x27 _x26
  have h10 : ¬ p 0 2 := fun t => c1024 h h8 t _x18 _x13 h6 _x26
  exact c187 h h1 h10 h3 h5 _x12 h9
theorem c3266 (_x6 : p 0 6) (_x23 : ¬ p 4 5) (_x13 : p 1 7) (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c3265 h t _x23 _x13 _x3 _x12 _x15 _x25 _x26 _x27
  have h1 : p 0 1 := Classical.byContradiction (fun t => c3262 h t _x3 _x12 _x15 _x25 _x26 _x27)
  have h2 : ¬ p 3 6 := fun t => c1392 h _x3 h1 _x13 _x27 _x26 t
  have h3 : ¬ p 2 3 := fun t => c3260 h t _x3 _x12 _x15 _x25 _x26 _x27
  have h4 : p 1 5 := Classical.byContradiction (fun t => c2157 h _x12 t _x23 _x15 h3 h2)
  have h5 : ¬ p 1 4 := fun t => c1444 h _x6 h1 t _x25 _x27 _x26
  have h6 : ¬ p 3 7 := fun t => c1408 h _x6 _x3 t _x13 h4 _x26
  exact c2327 h _x12 h5 _x15 h0 h6 h2
theorem c3267 (_x23 : ¬ p 4 5) (_x13 : p 1 7) (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c3262 h t _x3 _x12 _x15 _x25 _x26 _x27)
  have h1 : ¬ p 3 6 := fun t => c1392 h _x3 h0 _x13 _x27 _x26 t
  have h2 : ¬ p 2 3 := fun t => c3260 h t _x3 _x12 _x15 _x25 _x26 _x27
  have h3 : ¬ p 2 6 := fun t => c3245 h t _x12 _x15 _x25 _x26 _x27
  have h4 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h5 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h6 : p 1 5 := Classical.byContradiction (fun t => c2157 h _x12 t _x23 _x15 h2 h1)
  have h7 : ¬ p 3 4 := fun t => c1212 h _x3 h0 h6 _x27 _x25 t
  have h8 : p 0 7 := Classical.byContradiction (fun t => c3263 h t h6 _x23 h1 _x13 h0 h2 _x3 h3 h4 h5 _x26)
  have h9 : ¬ p 0 6 := fun t => c3266 h t _x23 _x13 _x3 _x12 _x15 _x25 _x26 _x27
  have h10 : p 1 3 := Classical.byContradiction (fun t => c235 h h9 h4 _x15 h2 t _x12)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c239 h h9 h4 h7 h2 t _x12)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c1613 h h9 h4 _x23 t h2 h1)
  exact c566 h h8 _x3 h10 h11 h12 _x27
theorem c3268 (_x13 : p 1 7) (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c3262 h t _x3 _x12 _x15 _x25 _x26 _x27)
  have h1 : ¬ p 2 3 := fun t => c3260 h t _x3 _x12 _x15 _x25 _x26 _x27
  have h2 : ¬ p 2 6 := fun t => c3245 h t _x12 _x15 _x25 _x26 _x27
  have h3 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h4 : ¬ p 3 6 := fun t => c1392 h _x3 h0 _x13 _x27 _x26 t
  have h5 : p 4 5 := Classical.byContradiction (fun t => c3267 h t _x13 _x3 _x12 _x15 _x25 _x26 _x27)
  have h6 : ¬ p 3 5 := fun t => c1220 h _x3 h0 _x13 _x25 h5 t
  have h7 : ¬ p 0 6 := fun t => c1458 h t h0 _x13 _x25 h5 _x26
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1603 h t h3 _x15 h2 h4 h6)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c235 h h7 h3 _x15 h1 t _x12)
  exact c1234 h h8 _x3 h9 _x13 _x25 h5
theorem c3269 (_x23 : p 4 5) (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h1 : ¬ p 2 6 := fun t => c3245 h t _x12 _x15 _x25 _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c3268 h t _x3 _x12 _x15 _x25 _x26 _x27
  have h3 : p 0 7 := Classical.byContradiction (fun t => c961 h t h0 _x15 h1 _x12 h2)
  have h4 : ¬ p 2 3 := fun t => c3260 h t _x3 _x12 _x15 _x25 _x26 _x27
  have h5 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h6 : p 3 7 := Classical.byContradiction (fun t => c2349 h h2 _x12 h5 _x15 h4 t)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c3262 h t _x3 _x12 _x15 _x25 _x26 _x27)
  have h8 : ¬ p 3 6 := fun t => c1982 h h3 _x3 t _x26 _x23 _x25
  have h9 : ¬ p 1 5 := fun t => c1208 h _x3 h7 t _x23 _x25 h6
  have h10 : ¬ p 0 6 := fun t => c1986 h t _x3 h6 _x25 _x23 _x26
  have h11 : ¬ p 1 4 := fun t => c1196 h _x3 h7 t _x23 _x27 h6
  have h12 : p 3 5 := Classical.byContradiction (fun t => c2153 h _x12 h9 t h4 _x15 h5)
  have h13 : p 1 3 := Classical.byContradiction (fun t => c235 h h10 h0 _x15 h4 t _x12)
  have h14 : p 2 7 := Classical.byContradiction (fun t => c963 h h10 h0 _x15 t h2 _x12)
  have h15 : p 0 2 := Classical.byContradiction (fun t => c187 h h0 t h4 h8 _x12 h11)
  exact c500 h h15 h7 h13 h12 _x27 h14
theorem c3270 (_x21 : ¬ p 3 6) (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c3269 h t _x3 _x12 _x15 _x25 _x26 _x27
  have h1 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h2 : ¬ p 2 6 := fun t => c3245 h t _x12 _x15 _x25 _x26 _x27
  have h3 : ¬ p 1 7 := fun t => c3268 h t _x3 _x12 _x15 _x25 _x26 _x27
  have h4 : p 0 7 := Classical.byContradiction (fun t => c961 h t h1 _x15 h2 _x12 h3)
  have h5 : ¬ p 2 3 := fun t => c3260 h t _x3 _x12 _x15 _x25 _x26 _x27
  have h6 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h7 : p 3 7 := Classical.byContradiction (fun t => c2349 h h3 _x12 h6 _x15 h5 t)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c3262 h t _x3 _x12 _x15 _x25 _x26 _x27)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c2157 h _x12 t h0 _x15 h5 _x21)
  have h10 : ¬ p 3 4 := fun t => c1212 h _x3 h8 h9 _x27 _x25 t
  have h11 : p 2 7 := Classical.byContradiction (fun t => c2347 h h3 _x12 _x21 h10 _x15 t)
  have h12 : p 0 6 := Classical.byContradiction (fun t => c3264 h t h11 h4 h0 _x21 h5 _x3 _x12 _x15 h1)
  have h13 : ¬ p 2 5 := fun t => c508 h _x3 h8 h9 t h11 h7
  have h14 : ¬ p 1 3 := fun t => c1372 h h12 h8 t h7 _x27 _x26
  exact c2093 h _x12 h14 h5 h13 h0 h6
theorem c3271 (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c3245 h t _x12 _x15 _x25 _x26 _x27
  have h1 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h2 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h3 : ¬ p 2 3 := fun t => c3260 h t _x3 _x12 _x15 _x25 _x26 _x27
  have h4 : p 0 1 := Classical.byContradiction (fun t => c3262 h t _x3 _x12 _x15 _x25 _x26 _x27)
  have h5 : ¬ p 1 7 := fun t => c3268 h t _x3 _x12 _x15 _x25 _x26 _x27
  have h6 : p 3 7 := Classical.byContradiction (fun t => c2349 h h5 _x12 h2 _x15 h3 t)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c961 h t h1 _x15 h0 _x12 h5)
  have h8 : ¬ p 4 5 := fun t => c3269 h t _x3 _x12 _x15 _x25 _x26 _x27
  have h9 : p 3 6 := Classical.byContradiction (fun t => c3270 h t _x3 _x12 _x15 _x25 _x26 _x27)
  have h10 : ¬ p 1 3 := fun t => c1370 h h7 h4 t h9 _x26 _x27
  have h11 : ¬ p 1 5 := fun t => c1374 h h7 h4 t _x26 h9 h6
  exact c2097 h h11 h10 h3 h0 h2 h8
theorem c3272 (_x23 : ¬ p 4 5) (_x8 : p 1 2) (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x6 : ¬ p 0 6) (_x7 : p 0 7) (_x9 : p 1 3) (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c1589 h t _x3 _x21 _x17 _x15 _x23)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c1585 h _x6 _x3 t _x23 _x15 _x17)
  exact c598 h _x7 h0 h1 _x9 _x8 _x18
theorem c3273 (_x13 : ¬ p 1 7) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h1 : ¬ p 2 6 := fun t => c3245 h t _x12 _x15 _x25 _x26 _x27
  have h2 : ¬ p 0 3 := fun t => c3271 h t _x12 _x15 _x25 _x26 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c211 h h0 h2 t _x12 h1 _x15)
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : p 3 7 := Classical.byContradiction (fun t => c1337 h h0 h2 t _x13 _x12 h4)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c961 h t h0 _x15 h1 _x12 _x13)
  have h7 : ¬ p 0 6 := fun t => c1372 h t _x1 h3 h5 _x27 _x26
  have h8 : ¬ p 3 6 := fun t => c1370 h h6 _x1 h3 t _x26 _x27
  have h9 : p 2 7 := Classical.byContradiction (fun t => c963 h h7 h0 _x15 t _x13 _x12)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c225 h h0 h2 h8 _x12 t _x15)
  have h11 : p 4 5 := Classical.byContradiction (fun t => c3272 h t h10 h9 h8 h7 h6 h3 h2 h1 _x15)
  have h12 : ¬ p 3 5 := fun t => c1182 h h6 _x1 h3 t h11 _x25
  have h13 : ¬ p 0 5 := fun t => c1186 h t _x1 h3 h5 _x25 h11
  exact c1603 h h13 h0 _x15 h1 h8 h12
theorem c3274 (_x7 : p 0 7) (_x8 : p 1 2) (_x6 : ¬ p 0 6) (_x23 : p 4 5) (_x1 : p 0 1) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x4 : ¬ p 0 4) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c1178 h _x7 _x1 _x9 t _x23 _x27
  have h1 : ¬ p 3 5 := fun t => c1182 h _x7 _x1 _x9 t _x23 _x25
  have h2 : ¬ p 2 5 := fun t => c798 h _x7 _x1 _x8 t _x23 _x25
  exact c1609 h _x6 _x4 h0 h1 h2 _x17
theorem c3275 (_x23 : p 4 5) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c3273 h t _x1 _x12 _x15 _x25 _x26 _x27)
  have h1 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h2 : ¬ p 2 6 := fun t => c3245 h t _x12 _x15 _x25 _x26 _x27
  have h3 : ¬ p 0 3 := fun t => c3271 h t _x12 _x15 _x25 _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c211 h h1 h3 t _x12 h2 _x15)
  have h5 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h6 : ¬ p 0 6 := fun t => c1458 h t _x1 h0 _x25 _x23 _x26
  have h7 : ¬ p 3 6 := fun t => c2510 h h0 h4 t _x26 _x23 _x25
  have h8 : p 1 2 := Classical.byContradiction (fun t => c225 h h1 h3 h7 _x12 t _x15)
  have h9 : ¬ p 0 7 := fun t => c3274 h t h8 h6 _x23 _x1 h4 h2 h1 _x25 _x27
  have h10 : p 3 7 := Classical.byContradiction (fun t => c1797 h h9 h1 _x15 h2 h7 t)
  have h11 : p 2 7 := Classical.byContradiction (fun t => c1789 h h9 h3 h7 h5 _x15 t)
  have h12 : ¬ p 0 5 := fun t => c1186 h t _x1 h4 h10 _x25 _x23
  have h13 : ¬ p 3 5 := fun t => c2204 h h4 h8 h11 _x25 _x23 t
  exact c1603 h h12 h1 _x15 h2 h7 h13
theorem c3276 (_x7 : ¬ p 0 7) (_x16 : p 2 5) (_x5 : p 0 5) (_x21 : ¬ p 3 6) (_x1 : p 0 1) (_x9 : p 1 3) (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c1797 h _x7 _x4 _x15 _x17 _x21 t)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c1789 h _x7 _x3 _x21 _x24 _x15 t)
  exact c502 h _x5 _x1 _x9 h0 h1 _x16
theorem c3277 (_x21 : ¬ p 3 6) (_x23 : ¬ p 4 5) (_x13 : p 1 7) (_x1 : p 0 1) (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c211 h _x4 _x3 t _x12 _x17 _x15)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c225 h _x4 _x3 _x21 _x12 t _x15)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c1589 h t _x3 _x21 _x17 _x15 _x23)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c1591 h _x4 _x3 _x21 _x17 t _x23)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c3276 h t h3 h2 _x21 _x1 h0 _x3 _x17 _x15 _x4 _x24)
  have h5 : ¬ p 2 3 := fun t => c596 h h4 h2 h3 t h0 _x13
  have h6 : ¬ p 1 4 := fun t => c906 h h4 h2 h3 h1 t _x25
  exact c219 h _x4 _x3 h5 _x17 _x12 h6
theorem c3278 (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h1 : ¬ p 2 6 := fun t => c3245 h t _x12 _x15 _x25 _x26 _x27
  have h2 : ¬ p 0 3 := fun t => c3271 h t _x12 _x15 _x25 _x26 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c211 h h0 h2 t _x12 h1 _x15)
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : p 1 7 := Classical.byContradiction (fun t => c3273 h t _x1 _x12 _x15 _x25 _x26 _x27)
  have h6 : ¬ p 4 5 := fun t => c3275 h t _x1 _x12 _x15 _x25 _x26 _x27
  have h7 : p 3 6 := Classical.byContradiction (fun t => c3277 h t h6 h5 _x1 h2 h1 _x12 _x15 h0 h4 _x25)
  have h8 : ¬ p 0 7 := fun t => c1370 h t _x1 h3 h7 _x26 _x27
  have h9 : ¬ p 1 4 := fun t => c2512 h t h3 h7 _x26 _x27 _x25
  have h10 : p 2 3 := Classical.byContradiction (fun t => c219 h h0 h2 t h1 _x12 h9)
  have h11 : p 2 7 := Classical.byContradiction (fun t => c957 h h8 h0 h9 _x12 h1 t)
  have h12 : ¬ p 1 2 := fun t => c2354 h h5 t h10 h7 _x26 _x27
  have h13 : ¬ p 0 6 := fun t => c618 h t _x1 h5 h11 h10 h7
  have h14 : ¬ p 0 5 := fun t => c496 h t _x1 h3 h10 h11 _x27
  have h15 : ¬ p 2 5 := fun t => c2390 h h5 h3 h7 _x26 t h11
  exact c785 h h13 h14 h15 h12 h9 h4
theorem c3279 (_x23 : ¬ p 4 5) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c3271 h t _x12 _x15 _x25 _x26 _x27
  have h1 : ¬ p 2 6 := fun t => c3245 h t _x12 _x15 _x25 _x26 _x27
  have h2 : ¬ p 0 1 := fun t => c3278 h t _x12 _x15 _x25 _x26 _x27
  have h3 : p 3 4 := Classical.byContradiction (fun t => c159 h h0 h2 _x12 h1 _x15 t)
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : p 2 3 := Classical.byContradiction (fun t => c165 h h0 h2 _x12 h4 _x15 t)
  have h6 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h7 : p 1 3 := Classical.byContradiction (fun t => c211 h h6 h0 t _x12 h1 _x15)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c709 h t h2 _x12 h1 _x15 _x23)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c711 h h6 h2 _x12 h1 t _x23)
  have h10 : ¬ p 0 2 := fun t => c1636 h h8 t h5 h3 _x25 _x27
  have h11 : ¬ p 0 7 := fun t => c1742 h t h8 h9 h5 h3 _x25
  have h12 : ¬ p 1 2 := fun t => c2196 h h7 t h9 _x27 _x25 h3
  have h13 : ¬ p 1 4 := fun t => c2216 h t h7 h5 h9 _x27 _x25
  have h14 : p 1 7 := Classical.byContradiction (fun t => c949 h h11 h10 h1 h4 h13 t)
  have h15 : p 1 5 := Classical.byContradiction (fun t => c751 h h6 h10 h1 _x12 t _x23)
  have h16 : p 3 6 := Classical.byContradiction (fun t => c127 h h0 h2 h12 _x15 h4 t)
  exact c2550 h h14 h15 _x26 h16 h3 _x25
theorem c3280 (_x21 : p 3 6) (_x23 : p 4 5) (_x14 : p 2 3) (_x1 : ¬ p 0 1) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 2 7 := fun t => c2582 h t _x14 _x21 _x26 _x23 _x25
  have h1 : ¬ p 1 7 := fun t => c2510 h t _x9 _x21 _x26 _x23 _x25
  exact c931 h _x4 _x1 h1 h0 _x17 _x24
theorem c3281 (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h1 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h2 : ¬ p 2 6 := fun t => c3245 h t _x12 _x15 _x25 _x26 _x27
  have h3 : ¬ p 0 3 := fun t => c3271 h t _x12 _x15 _x25 _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c211 h h0 h3 t _x12 h2 _x15)
  have h5 : ¬ p 0 1 := fun t => c3278 h t _x12 _x15 _x25 _x26 _x27
  have h6 : p 2 3 := Classical.byContradiction (fun t => c165 h h3 h5 _x12 h1 _x15 t)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c159 h h3 h5 _x12 h2 _x15 t)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c3279 h t _x12 _x15 _x25 _x26 _x27)
  have h9 : ¬ p 3 6 := fun t => c3280 h t h8 h6 h5 h4 h2 h0 h1 _x25 _x26
  have h10 : p 1 2 := Classical.byContradiction (fun t => c225 h h0 h3 h9 _x12 t _x15)
  have h11 : p 1 4 := Classical.byContradiction (fun t => c147 h h3 h5 t _x15 h2 h9)
  have h12 : ¬ p 1 7 := fun t => c2162 h t h10 h6 h7 h8 _x27
  have h13 : ¬ p 3 7 := fun t => c2172 h h11 h10 h6 t _x27 h8
  exact c1337 h h0 h3 h13 h12 _x12 h1
theorem c3282 (_x21 : ¬ p 3 6) (_x23 : p 4 5) (_x1 : ¬ p 0 1) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h1 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h2 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h3 : p 1 2 := Classical.byContradiction (fun t => c127 h _x3 _x1 t _x15 h2 _x21)
  have h4 : ¬ p 2 7 := fun t => c2442 h h0 h3 t _x25 _x23 _x26
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1789 h t _x3 _x21 h2 _x15 h4)
  have h6 : ¬ p 0 2 := fun t => c1010 h h5 t h3 h0 _x26 _x27
  have h7 : p 1 3 := Classical.byContradiction (fun t => c143 h h6 _x1 t _x21 h2 _x15)
  have h8 : p 3 7 := Classical.byContradiction (fun t => c1771 h h1 h6 h4 t _x21 h2)
  exact c2514 h h0 h7 h8 _x25 _x23 _x26
theorem c3283 (_x9 : p 1 3) (_x23 : p 4 5) (_x1 : ¬ p 0 1) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c3282 h t _x23 _x1 _x3 _x15 _x25 _x26 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h2 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h3 : ¬ p 3 7 := fun t => c2514 h h1 _x9 t _x25 _x23 _x26
  have h4 : ¬ p 1 4 := fun t => c2512 h t _x9 h0 _x26 _x27 _x25
  have h5 : ¬ p 1 7 := fun t => c2510 h t _x9 h0 _x26 _x23 _x25
  have h6 : p 1 2 := Classical.byContradiction (fun t => c345 h h2 _x3 h3 h5 t _x15)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c267 h _x3 _x1 h4 _x15 t h3)
  exact c2442 h h1 h6 h7 _x25 _x23 _x26
theorem c3284 (_x8 : p 1 2) (_x23 : p 4 5) (_x1 : ¬ p 0 1) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c3283 h t _x23 _x1 _x3 _x15 _x25 _x26 _x27
  have h1 : p 3 6 := Classical.byContradiction (fun t => c3282 h t _x23 _x1 _x3 _x15 _x25 _x26 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h3 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h4 : ¬ p 2 7 := fun t => c2442 h h2 _x8 t _x25 _x23 _x26
  have h5 : p 1 7 := Classical.byContradiction (fun t => c331 h h3 _x3 h0 t h4 _x15)
  have h6 : p 3 7 := Classical.byContradiction (fun t => c261 h h3 _x1 h0 t h4 _x15)
  have h7 : ¬ p 2 3 := fun t => c2354 h h5 _x8 t h1 _x26 _x27
  have h8 : ¬ p 1 5 := fun t => c2548 h h2 t _x23 _x25 h6 h1
  have h9 : ¬ p 2 5 := fun t => c2360 h h2 _x8 t _x27 h6 h1
  have h10 : ¬ p 1 4 := fun t => c2528 h h2 t _x23 _x27 h6 h1
  exact c2690 h _x3 h9 h7 _x15 h10 h8 h1 h6 _x25 _x26
theorem c3285 (_x22 : p 3 7) (_x17 : p 2 6) (_x21 : p 3 6) (_x23 : p 4 5) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h1 : ¬ p 1 5 := fun t => c2548 h h0 t _x23 _x25 _x22 _x21
  have h2 : ¬ p 2 3 := fun t => c2586 h _x17 t _x22 _x25 _x23 _x26
  have h3 : ¬ p 1 4 := fun t => c2528 h h0 t _x23 _x27 _x22 _x21
  have h4 : ¬ p 2 5 := fun t => c2620 h _x17 t _x23 _x25 _x22 _x21
  exact c2690 h _x3 h4 h2 _x15 h3 h1 _x21 _x22 _x25 _x26
theorem c3286 (_x23 : p 4 5) (_x1 : ¬ p 0 1) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h1 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h2 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h3 : p 3 6 := Classical.byContradiction (fun t => c3282 h t _x23 _x1 _x3 _x15 _x25 _x26 _x27)
  have h4 : ¬ p 1 3 := fun t => c3283 h t _x23 _x1 _x3 _x15 _x25 _x26 _x27
  have h5 : ¬ p 1 2 := fun t => c3284 h t _x23 _x1 _x3 _x15 _x25 _x26 _x27
  have h6 : p 2 6 := Classical.byContradiction (fun t => c207 h h1 _x3 h4 h5 t h2)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c205 h t _x3 h4 h5 _x15 h2)
  have h8 : ¬ p 3 7 := fun t => c3285 h t h6 h3 _x23 _x3 _x15 _x25 _x26 _x27
  have h9 : p 0 7 := Classical.byContradiction (fun t => c353 h t h1 _x15 h5 h4 h8)
  have h10 : ¬ p 3 4 := fun t => c2030 h h9 h7 h3 t _x23 _x27
  have h11 : ¬ p 0 2 := fun t => c1910 h h9 t h6 _x26 _x23 _x25
  have h12 : ¬ p 2 5 := fun t => c1960 h h9 h7 h6 t _x23 _x25
  have h13 : ¬ p 1 5 := fun t => c1504 h h9 h7 h0 t _x23 _x25
  exact c77 h h1 h11 h12 h13 h4 h10
theorem c3287 (_x22 : ¬ p 3 7) (_x5 : p 0 5) (_x20 : p 3 5) (_x8 : ¬ p 1 2) (_x9 : ¬ p 1 3) (_x21 : p 3 6) (_x3 : ¬ p 0 3) (_x12 : p 1 6) (_x15 : ¬ p 2 4) (_x4 : ¬ p 0 4) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c353 h t _x4 _x15 _x8 _x9 _x22)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c345 h _x4 _x3 _x22 t _x8 _x15)
  exact c1418 h h0 _x5 _x20 _x21 _x12 h1
theorem c3288 (_x8 : ¬ p 1 2) (_x9 : ¬ p 1 3) (_x21 : p 3 6) (_x23 : ¬ p 4 5) (_x1 : ¬ p 0 1) (_x3 : ¬ p 0 3) (_x12 : p 1 6) (_x15 : ¬ p 2 4) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c7 h _x3 _x1 _x8 _x15 _x23 t)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c87 h _x4 _x3 _x9 _x8 t _x23)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c207 h _x4 _x3 _x9 _x8 t _x24)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c85 h t _x3 _x9 _x8 _x15 _x23)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c205 h t _x3 _x9 _x8 _x15 _x24)
  have h5 : ¬ p 1 4 := fun t => c2540 h _x12 t _x25 _x27 h0 _x21
  have h6 : ¬ p 3 4 := fun t => c2628 h h2 h1 _x27 _x25 t _x21
  have h7 : p 3 7 := Classical.byContradiction (fun t => c3287 h t h3 h0 _x8 _x9 _x21 _x3 _x12 _x15 _x4)
  have h8 : ¬ p 0 2 := fun t => c1832 h h4 t h1 _x27 h7 _x21
  have h9 : ¬ p 0 7 := fun t => c1870 h t h3 h1 h2 _x21 h7
  have h10 : ¬ p 2 3 := fun t => c1884 h h4 h3 _x27 h7 t h2
  have h11 : ¬ p 1 7 := fun t => c2416 h t _x12 h2 h1 h0 h7
  exact c305 h h9 h8 h10 h6 h5 h11
theorem c3289 (_x22 : p 3 7) (_x8 : p 1 2) (_x9 : ¬ p 1 3) (_x21 : p 3 6) (_x23 : ¬ p 4 5) (_x1 : ¬ p 0 1) (_x12 : p 1 6) (_x4 : ¬ p 0 4) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 5 := fun t => c2360 h _x12 _x8 t _x27 _x22 _x21
  have h1 : ¬ p 2 3 := fun t => c2356 h _x12 _x8 t _x22 _x27 _x26
  exact c15 h _x4 _x1 _x9 h1 h0 _x23
theorem c3290 (_x9 : ¬ p 1 3) (_x21 : p 3 6) (_x1 : ¬ p 0 1) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c3286 h t _x1 _x3 _x15 _x25 _x26 _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h2 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : p 1 2 := Classical.byContradiction (fun t => c3288 h t _x9 _x21 h0 _x1 _x3 h1 _x15 h2 h3 _x25 _x27)
  have h5 : ¬ p 3 7 := fun t => c3289 h t h4 _x9 _x21 h0 _x1 h1 h2 _x26 _x27
  have h6 : p 2 7 := Classical.byContradiction (fun t => c261 h h2 _x1 _x9 h5 t _x15)
  have h7 : ¬ p 3 5 := fun t => c2374 h h1 h4 h6 _x27 t _x21
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1061 h t _x1 _x9 h7 h0 h3)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c23 h t _x1 _x9 h7 h0 _x15)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c1215 h h2 _x1 t h5 h7 h0)
  exact c1012 h h8 h9 h4 h10 _x27 _x26
theorem c3291 (_x8 : p 1 2) (_x21 : p 3 6) (_x1 : ¬ p 0 1) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c3290 h t _x21 _x1 _x3 _x15 _x25 _x26 _x27)
  have h1 : ¬ p 1 4 := fun t => c2512 h t h0 _x21 _x26 _x27 _x25
  have h2 : ¬ p 4 5 := fun t => c3286 h t _x1 _x3 _x15 _x25 _x26 _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h4 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h5 : ¬ p 2 5 := fun t => c3154 h _x8 t h0 _x3 _x21 _x15 _x1 _x25 _x26 _x27
  have h6 : ¬ p 2 7 := fun t => c2376 h h0 _x8 t _x27 _x26 _x21
  have h7 : p 2 3 := Classical.byContradiction (fun t => c33 h _x3 _x1 h1 h2 h5 t)
  have h8 : p 3 7 := Classical.byContradiction (fun t => c1711 h h4 _x3 t h6 h5 h2)
  exact c2356 h h3 _x8 h7 h8 _x27 _x26
theorem c3292 (_x21 : p 3 6) (_x1 : ¬ p 0 1) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c3286 h t _x1 _x3 _x15 _x25 _x26 _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h2 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : p 1 3 := Classical.byContradiction (fun t => c3290 h t _x21 _x1 _x3 _x15 _x25 _x26 _x27)
  have h5 : ¬ p 3 4 := fun t => c2500 h h1 h4 t _x25 _x27 _x26
  have h6 : ¬ p 1 4 := fun t => c2512 h t h4 _x21 _x26 _x27 _x25
  have h7 : ¬ p 1 2 := fun t => c3291 h t _x21 _x1 _x3 _x15 _x25 _x26 _x27
  have h8 : p 3 5 := Classical.byContradiction (fun t => c7 h _x3 _x1 h7 _x15 h0 t)
  have h9 : p 2 6 := Classical.byContradiction (fun t => c131 h _x3 _x1 h7 t h3 h5)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c11 h _x3 _x1 h7 t h0 h5)
  have h11 : ¬ p 2 7 := fun t => c2384 h h1 h4 h8 _x27 t h9
  have h12 : ¬ p 3 7 := fun t => c2396 h h1 h4 t _x27 h10 h9
  exact c347 h h2 _x3 h12 h11 h7 h6
theorem c3293 (_x18 : ¬ p 2 7) (_x22 : ¬ p 3 7) (_x21 : ¬ p 3 6) (_x23 : ¬ p 4 5) (_x1 : ¬ p 0 1) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c1087 h _x3 _x1 t _x23 _x24 _x21)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c1711 h _x4 _x3 _x22 _x18 t _x23)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1789 h t _x3 _x21 _x24 _x15 _x18)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c267 h _x3 _x1 t _x15 _x18 _x22)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c1771 h _x4 t _x18 _x22 _x21 _x24)
  exact c862 h h2 h4 h1 h0 h3 _x25
theorem c3294 (_x10 : ¬ p 1 4) (_x14 : ¬ p 2 3) (_x22 : ¬ p 3 7) (_x11 : p 1 5) (_x21 : ¬ p 3 6) (_x1 : ¬ p 0 1) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c127 h _x3 _x1 t _x15 _x24 _x21)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c147 h _x3 _x1 _x10 _x15 t _x21)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1301 h t _x1 _x10 _x24 _x21 _x22)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c145 h t _x1 _x10 _x15 _x14 _x21)
  exact c1050 h h2 h3 h1 h0 _x11 _x27
theorem c3295 (_x22 : ¬ p 3 7) (_x9 : p 1 3) (_x1 : ¬ p 0 1) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h1 : ¬ p 4 5 := fun t => c3286 h t _x1 _x3 _x15 _x25 _x26 _x27
  have h2 : ¬ p 3 6 := fun t => c3292 h t _x1 _x3 _x15 _x25 _x26 _x27
  have h3 : p 1 5 := Classical.byContradiction (fun t => c1087 h _x3 _x1 t h1 h0 h2)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c127 h _x3 _x1 t _x15 h0 h2)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h6 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h7 : p 2 7 := Classical.byContradiction (fun t => c3293 h t _x22 h2 h1 _x1 _x3 _x15 h6 h0 _x25)
  have h8 : ¬ p 2 3 := fun t => c2380 h h5 _x9 t h7 _x27 _x26
  have h9 : p 1 4 := Classical.byContradiction (fun t => c3294 h t h8 _x22 h3 h2 _x1 _x3 _x15 h0 _x27)
  have h10 : ¬ p 2 6 := fun t => c2440 h h9 h4 t _x26 _x27 _x25
  have h11 : ¬ p 2 5 := fun t => c2464 h h5 h9 _x25 h7 t _x26
  exact c1591 h h6 _x3 h2 h10 h11 h1
theorem c3296 (_x9 : p 1 3) (_x1 : ¬ p 0 1) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h1 : ¬ p 3 6 := fun t => c3292 h t _x1 _x3 _x15 _x25 _x26 _x27
  have h2 : p 1 2 := Classical.byContradiction (fun t => c127 h _x3 _x1 t _x15 h0 h1)
  have h3 : ¬ p 4 5 := fun t => c3286 h t _x1 _x3 _x15 _x25 _x26 _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h5 : p 3 7 := Classical.byContradiction (fun t => c3295 h t _x9 _x1 _x3 _x15 _x25 _x26 _x27)
  have h6 : ¬ p 2 6 := fun t => c2368 h _x9 h2 t _x26 _x27 h5
  have h7 : ¬ p 2 3 := fun t => c2356 h h4 h2 t h5 _x27 _x26
  have h8 : p 1 4 := Classical.byContradiction (fun t => c147 h _x3 _x1 t _x15 h6 h1)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1589 h t _x3 h1 h6 _x15 h3)
  have h10 : ¬ p 3 5 := fun t => c2536 h h4 h8 _x25 h5 t _x26
  have h11 : ¬ p 0 6 := fun t => c1500 h t h9 _x27 _x25 h8 h4
  have h12 : ¬ p 0 2 := fun t => c844 h h9 t h2 h8 _x25 _x27
  exact c1517 h h11 h12 h7 h10 h3 h0
theorem c3297 (_x1 : ¬ p 0 1) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h1 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h2 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h3 : ¬ p 4 5 := fun t => c3286 h t _x1 _x3 _x15 _x25 _x26 _x27
  have h4 : ¬ p 3 6 := fun t => c3292 h t _x1 _x3 _x15 _x25 _x26 _x27
  have h5 : p 1 2 := Classical.byContradiction (fun t => c127 h _x3 _x1 t _x15 h2 h4)
  have h6 : ¬ p 1 3 := fun t => c3296 h t _x1 _x3 _x15 _x25 _x26 _x27
  have h7 : p 0 2 := Classical.byContradiction (fun t => c143 h t _x1 h6 h4 h2 _x15)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c141 h h1 _x1 h6 h4 t _x15)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1065 h t _x1 h6 h4 h2 h3)
  have h10 : ¬ p 0 7 := fun t => c1010 h t h7 h5 h0 _x26 _x27
  have h11 : ¬ p 1 7 := fun t => c1020 h h9 h7 h8 h0 t _x27
  exact c1351 h h10 h1 h2 h4 h6 h11
theorem c3298 (_x17 : p 2 6) (_x8 : p 1 2) (_x9 : ¬ p 1 3) (_x21 : ¬ p 3 6) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c3297 h t _x3 _x15 _x25 _x26 _x27)
  have h1 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h2 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h3 : ¬ p 0 7 := fun t => c986 h t h0 _x8 _x17 _x26 _x27
  have h4 : ¬ p 1 4 := fun t => c2440 h t _x8 _x17 _x26 _x27 _x25
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1351 h h3 h1 h2 _x21 _x9 t)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c1789 h h3 _x3 _x21 h2 _x15 t)
  have h7 : ¬ p 0 2 := fun t => c1008 h t h0 h5 _x27 _x26 _x17
  have h8 : ¬ p 0 6 := fun t => c988 h t h0 _x8 h6 _x27 _x26
  exact c189 h h8 h7 _x15 h4 _x9 _x21
theorem c3299 (_x2 : ¬ p 0 2) (_x17 : ¬ p 2 6) (_x8 : p 1 2) (_x9 : ¬ p 1 3) (_x21 : ¬ p 3 6) (_x23 : ¬ p 4 5) (_x3 : ¬ p 0 3) (_x12 : p 1 6) (_x15 : ¬ p 2 4) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c1591 h _x4 _x3 _x21 _x17 t _x23)
  have h1 : p 0 5 := Classical.byContradiction (fun t => c1589 h t _x3 _x21 _x17 _x15 _x23)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c1551 h _x4 _x2 _x17 _x21 t _x23)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c203 h _x3 _x2 _x17 _x24 t _x9)
  have h4 : ¬ p 3 7 := fun t => c2536 h _x12 h3 _x25 t h2 _x26
  have h5 : ¬ p 0 7 := fun t => c906 h t h1 h0 _x8 h3 _x25
  exact c1757 h h5 _x2 _x15 _x24 _x21 h4
theorem c3300 (_x8 : p 1 2) (_x9 : ¬ p 1 3) (_x21 : ¬ p 3 6) (_x23 : ¬ p 4 5) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c3297 h t _x3 _x15 _x25 _x26 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h2 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : ¬ p 2 6 := fun t => c3298 h t _x8 _x9 _x21 _x3 _x15 _x25 _x26 _x27
  have h5 : p 0 2 := Classical.byContradiction (fun t => c3299 h t h4 _x8 _x9 _x21 _x23 _x3 h1 _x15 h2 h3 _x25 _x26)
  have h6 : ¬ p 0 7 := fun t => c1010 h t h5 _x8 h1 _x26 _x27
  have h7 : ¬ p 2 7 := fun t => c1000 h h5 h0 h1 _x26 _x27 t
  exact c1789 h h6 _x3 _x21 h3 _x15 h7
theorem c3301 (_x9 : ¬ p 1 3) (_x21 : ¬ p 3 6) (_x23 : ¬ p 4 5) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c3297 h t _x3 _x15 _x25 _x26 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h2 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : ¬ p 1 2 := fun t => c3300 h t _x9 _x21 _x23 _x3 _x15 _x25 _x26 _x27
  have h5 : p 2 5 := Classical.byContradiction (fun t => c87 h h2 _x3 _x9 h4 t _x23)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c207 h h2 _x3 _x9 h4 t h3)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c171 h h2 t h4 _x9 _x21 h3)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c85 h t _x3 _x9 h4 _x15 _x23)
  have h9 : ¬ p 0 7 := fun t => c994 h t h0 h1 h6 h5 _x27
  have h10 : ¬ p 1 7 := fun t => c1020 h h8 h7 h6 h1 t _x27
  exact c1351 h h9 h2 h3 _x21 _x9 h10
theorem c3302 (_x2 : p 0 2) (_x17 : p 2 6) (_x8 : ¬ p 1 2) (_x9 : p 1 3) (_x21 : ¬ p 3 6) (_x23 : ¬ p 4 5) (_x1 : p 0 1) (_x3 : ¬ p 0 3) (_x12 : p 1 6) (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c1000 h _x2 _x1 _x12 _x26 _x27 t
  have h1 : ¬ p 3 5 := fun t => c380 h _x2 _x1 _x9 t _x26 _x17
  have h2 : ¬ p 1 7 := fun t => c1008 h _x2 _x1 t _x27 _x26 _x17
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1789 h t _x3 _x21 _x24 _x15 h0)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c2177 h h2 _x8 _x15 _x23 h1 t)
  exact c634 h h3 _x2 _x17 _x12 _x9 h4
theorem c3303 (_x17 : p 2 6) (_x8 : ¬ p 1 2) (_x21 : ¬ p 3 6) (_x23 : ¬ p 4 5) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c3301 h t _x21 _x23 _x3 _x15 _x25 _x26 _x27)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c3297 h t _x3 _x15 _x25 _x26 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : ¬ p 0 2 := fun t => c3302 h t _x17 _x8 h0 _x21 _x23 h1 _x3 h2 _x15 h3 _x26 _x27
  have h5 : p 2 5 := Classical.byContradiction (fun t => c1543 h _x3 h4 t _x23 h3 _x21)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c175 h _x3 h4 _x8 t h3 _x21)
  exact c2468 h h2 h6 _x25 _x27 h5 _x17
theorem c3304 (_x8 : ¬ p 1 2) (_x21 : ¬ p 3 6) (_x23 : ¬ p 4 5) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c3301 h t _x21 _x23 _x3 _x15 _x25 _x26 _x27)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c3297 h t _x3 _x15 _x25 _x26 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h3 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : ¬ p 2 6 := fun t => c3303 h t _x8 _x21 _x23 _x3 _x15 _x25 _x26 _x27
  have h6 : p 0 5 := Classical.byContradiction (fun t => c1589 h t _x3 _x21 h5 _x15 _x23)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c1591 h h3 _x3 _x21 h5 t _x23)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c3276 h t h7 h6 _x21 h1 h0 _x3 h5 _x15 h3 h4)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c227 h h3 _x3 _x21 h5 _x8 t)
  exact c1494 h h8 h6 _x26 h2 h9 _x25
theorem c3305 (_x17 : ¬ p 2 6) (_x21 : ¬ p 3 6) (_x23 : ¬ p 4 5) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c3304 h t _x21 _x23 _x3 _x15 _x25 _x26 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c3301 h t _x21 _x23 _x3 _x15 _x25 _x26 _x27)
  have h3 : ¬ p 3 4 := fun t => c2500 h h1 h2 t _x25 _x27 _x26
  have h4 : p 0 1 := Classical.byContradiction (fun t => c3297 h t _x3 _x15 _x25 _x26 _x27)
  have h5 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h6 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h7 : p 0 5 := Classical.byContradiction (fun t => c1589 h t _x3 _x21 _x17 _x15 _x23)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c1591 h h5 _x3 _x21 _x17 t _x23)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c3276 h t h8 h7 _x21 h4 h2 _x3 _x17 _x15 h5 h6)
  have h10 : ¬ p 0 2 := fun t => c1010 h h9 t h0 h1 _x26 _x27
  have h11 : ¬ p 3 7 := fun t => c1422 h h9 h7 _x26 h1 h2 t
  have h12 : ¬ p 0 6 := fun t => c1046 h h9 t h1 h0 h8 _x27
  have h13 : ¬ p 2 7 := fun t => c1038 h h9 h7 _x26 h1 h0 t
  exact c1769 h h12 h10 h13 h11 h3 h6
theorem c3306 (_x21 : ¬ p 3 6) (_x23 : ¬ p 4 5) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c3297 h t _x3 _x15 _x25 _x26 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h2 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h3 : p 1 3 := Classical.byContradiction (fun t => c3301 h t _x21 _x23 _x3 _x15 _x25 _x26 _x27)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c3304 h t _x21 _x23 _x3 _x15 _x25 _x26 _x27)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c3305 h t _x21 _x23 _x3 _x15 _x25 _x26 _x27)
  have h6 : ¬ p 0 7 := fun t => c986 h t h0 h4 h5 _x26 _x27
  have h7 : ¬ p 3 7 := fun t => c2368 h h3 h4 h5 _x26 _x27 t
  have h8 : p 2 7 := Classical.byContradiction (fun t => c1789 h h6 _x3 _x21 h2 _x15 t)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c1757 h h6 t _x15 h2 _x21 h7)
  exact c1000 h h9 h0 h1 _x26 _x27 h8
theorem c3307 (_x8 : p 1 2) (_x10 : ¬ p 1 4) (_x19 : ¬ p 3 4) (_x9 : p 1 3) (_x21 : p 3 6) (_x23 : ¬ p 4 5) (_x1 : p 0 1) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c1370 h t _x1 _x9 _x21 _x26 _x27
  have h1 : ¬ p 2 7 := fun t => c2376 h _x9 _x8 t _x27 _x26 _x21
  have h2 : p 3 5 := Classical.byContradiction (fun t => c1705 h h0 _x3 t _x23 _x15 h1)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c1781 h h0 _x3 _x19 _x24 t h1)
  have h4 : ¬ p 0 2 := fun t => c380 h t _x1 _x9 h2 _x26 h3
  have h5 : ¬ p 1 7 := fun t => c2362 h t _x8 h3 _x21 h2 _x27
  exact c319 h _x3 h4 h1 h5 _x10 _x19
theorem c3308 (_x9 : p 1 3) (_x23 : ¬ p 4 5) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c3306 h t _x23 _x3 _x15 _x25 _x26 _x27)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c3297 h t _x3 _x15 _x25 _x26 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : ¬ p 3 4 := fun t => c2500 h h2 _x9 t _x25 _x27 _x26
  have h5 : ¬ p 1 4 := fun t => c2512 h t _x9 h0 _x26 _x27 _x25
  have h6 : ¬ p 0 7 := fun t => c1370 h t h1 _x9 h0 _x26 _x27
  have h7 : ¬ p 1 2 := fun t => c3307 h t h5 h4 _x9 h0 _x23 h1 _x3 _x15 h3 _x26 _x27
  have h8 : p 1 7 := Classical.byContradiction (fun t => c343 h h6 _x3 h4 _x15 h7 t)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c341 h h6 _x3 h4 h5 h7 t)
  have h10 : ¬ p 0 2 := fun t => c1000 h t h1 h2 _x26 _x27 h9
  have h11 : ¬ p 2 5 := fun t => c2390 h h8 _x9 h0 _x26 t h9
  have h12 : ¬ p 2 3 := fun t => c2380 h h2 _x9 t h9 _x27 _x26
  have h13 : p 1 5 := Classical.byContradiction (fun t => c79 h _x3 h10 h11 t h5 h4)
  have h14 : p 3 7 := Classical.byContradiction (fun t => c293 h h6 h10 h7 h5 h4 t)
  have h15 : p 0 6 := Classical.byContradiction (fun t => c1565 h t _x3 h12 h11 _x23 h3)
  exact c1376 h h15 h1 h13 _x27 h14 h0
theorem c3309 (_x8 : ¬ p 1 2) (_x9 : ¬ p 1 3) (_x21 : p 3 6) (_x23 : ¬ p 4 5) (_x1 : p 0 1) (_x3 : ¬ p 0 3) (_x12 : p 1 6) (_x15 : ¬ p 2 4) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c87 h _x4 _x3 _x9 _x8 t _x23)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c207 h _x4 _x3 _x9 _x8 t _x24)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c85 h t _x3 _x9 _x8 _x15 _x23)
  have h3 : ¬ p 3 4 := fun t => c2628 h h1 h0 _x27 _x25 t _x21
  have h4 : ¬ p 0 7 := fun t => c994 h t _x1 _x12 h1 h0 _x27
  have h5 : ¬ p 2 7 := fun t => c996 h h2 _x1 _x12 h1 t _x27
  exact c357 h h4 _x4 h3 _x9 _x8 h5
theorem c3310 (_x18 : ¬ p 2 7) (_x7 : ¬ p 0 7) (_x9 : ¬ p 1 3) (_x21 : p 3 6) (_x23 : ¬ p 4 5) (_x3 : ¬ p 0 3) (_x12 : p 1 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c1705 h _x7 _x3 t _x23 _x15 _x18)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c329 h _x7 _x3 _x9 t _x15 _x18)
  exact c2540 h _x12 h1 _x25 _x27 h0 _x21
theorem c3311 (_x7 : ¬ p 0 7) (_x23 : ¬ p 4 5) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h1 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c3297 h t _x3 _x15 _x25 _x26 _x27)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c3306 h t _x23 _x3 _x15 _x25 _x26 _x27)
  have h5 : ¬ p 1 3 := fun t => c3308 h t _x23 _x3 _x15 _x25 _x26 _x27
  have h6 : p 1 2 := Classical.byContradiction (fun t => c3309 h t h5 h4 _x23 h3 _x3 h2 _x15 h1 h0 _x25 _x27)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c3310 h t _x7 h5 h4 _x23 _x3 h2 _x15 _x25 _x27)
  have h8 : ¬ p 0 2 := fun t => c1000 h t h3 h2 _x26 _x27 h7
  have h9 : ¬ p 0 6 := fun t => c988 h t h3 h6 h7 _x27 _x26
  have h10 : ¬ p 3 5 := fun t => c2374 h h2 h6 h7 _x27 t h4
  have h11 : p 1 5 := Classical.byContradiction (fun t => c75 h _x3 h8 _x15 _x23 t h5)
  have h12 : p 3 7 := Classical.byContradiction (fun t => c2035 h _x7 h9 h0 _x23 h10 t)
  exact c2372 h h11 h6 h7 h12 h4 _x26
theorem c3312 (_x23 : ¬ p 4 5) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c3297 h t _x3 _x15 _x25 _x26 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h2 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : p 3 6 := Classical.byContradiction (fun t => c3306 h t _x23 _x3 _x15 _x25 _x26 _x27)
  have h5 : ¬ p 1 3 := fun t => c3308 h t _x23 _x3 _x15 _x25 _x26 _x27
  have h6 : p 1 2 := Classical.byContradiction (fun t => c3309 h t h5 h4 _x23 h0 _x3 h1 _x15 h2 h3 _x25 _x27)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c3311 h t _x23 _x3 _x15 _x25 _x26 _x27)
  have h8 : ¬ p 0 2 := fun t => c1010 h h7 t h6 h1 _x26 _x27
  have h9 : ¬ p 2 6 := fun t => c986 h h7 h0 h6 t _x26 _x27
  have h10 : ¬ p 3 5 := fun t => c1378 h h7 h0 h1 h4 t _x27
  exact c1555 h _x3 h8 h9 h3 _x23 h10
theorem c3313 (_x8 : p 1 2) (_x9 : ¬ p 1 3) (_x21 : p 3 6) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c3297 h t _x3 _x15 _x25 _x26 _x27)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c3312 h t _x3 _x15 _x25 _x26 _x27)
  have h3 : ¬ p 0 7 := fun t => c1454 h t h1 h0 _x26 h2 _x25
  have h4 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h5 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h6 : ¬ p 2 7 := fun t => c2442 h h0 _x8 t _x25 h2 _x26
  have h7 : p 1 7 := Classical.byContradiction (fun t => c331 h h4 _x3 _x9 t h6 _x15)
  have h8 : ¬ p 3 4 := fun t => c2558 h h7 h0 _x21 t h2 _x27
  have h9 : ¬ p 2 6 := fun t => c2438 h h7 _x8 t _x26 h2 _x25
  exact c1781 h h3 _x3 h8 h5 h9 h6
theorem c3314 (_x9 : ¬ p 1 3) (_x21 : p 3 6) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c3297 h t _x3 _x15 _x25 _x26 _x27)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c3312 h t _x3 _x15 _x25 _x26 _x27)
  have h3 : ¬ p 0 7 := fun t => c1454 h t h1 h0 _x26 h2 _x25
  have h4 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h5 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h6 : ¬ p 1 2 := fun t => c3313 h t _x9 _x21 _x3 _x15 _x25 _x26 _x27
  have h7 : p 2 6 := Classical.byContradiction (fun t => c207 h h4 _x3 _x9 h6 t h5)
  have h8 : p 3 7 := Classical.byContradiction (fun t => c353 h h3 h4 _x15 h6 _x9 t)
  exact c3285 h h8 h7 _x21 h2 _x3 _x15 _x25 _x26 _x27
theorem c3315 (_x21 : p 3 6) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c3297 h t _x3 _x15 _x25 _x26 _x27)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c3312 h t _x3 _x15 _x25 _x26 _x27)
  have h3 : ¬ p 0 7 := fun t => c1454 h t h1 h0 _x26 h2 _x25
  have h4 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h5 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h6 : p 1 3 := Classical.byContradiction (fun t => c3314 h t _x21 _x3 _x15 _x25 _x26 _x27)
  have h7 : ¬ p 3 4 := fun t => c2500 h h0 h6 t _x25 _x27 _x26
  have h8 : ¬ p 3 7 := fun t => c2514 h h0 h6 t _x25 h2 _x26
  have h9 : ¬ p 1 4 := fun t => c2512 h t h6 _x21 _x26 _x27 _x25
  have h10 : ¬ p 1 7 := fun t => c2510 h t h6 _x21 _x26 h2 _x25
  have h11 : p 0 6 := Classical.byContradiction (fun t => c1335 h t _x3 h8 h10 h9 h5)
  have h12 : p 0 2 := Classical.byContradiction (fun t => c311 h _x3 t _x15 h9 h10 h8)
  have h13 : p 1 2 := Classical.byContradiction (fun t => c345 h h4 _x3 h8 h10 t _x15)
  have h14 : p 2 3 := Classical.byContradiction (fun t => c337 h h3 _x3 t _x15 h9 h10)
  have h15 : ¬ p 2 7 := fun t => c988 h h11 h1 h13 t _x27 _x26
  have h16 : ¬ p 1 5 := fun t => c422 h h11 h12 h14 h6 t _x26
  have h17 : ¬ p 3 5 := fun t => c410 h h11 h12 h13 h6 t _x26
  exact c2275 h h10 h16 h17 h7 _x15 h15
theorem c3316 (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h1 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h2 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h3 : p 0 1 := Classical.byContradiction (fun t => c3297 h t _x3 _x15 _x25 _x26 _x27)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c3312 h t _x3 _x15 _x25 _x26 _x27)
  have h5 : ¬ p 0 7 := fun t => c1454 h t h3 h0 _x26 h4 _x25
  have h6 : ¬ p 3 6 := fun t => c3315 h t _x3 _x15 _x25 _x26 _x27
  have h7 : p 2 7 := Classical.byContradiction (fun t => c1789 h h5 _x3 h6 h2 _x15 t)
  have h8 : ¬ p 0 2 := fun t => c1000 h t h3 h0 _x26 _x27 h7
  have h9 : ¬ p 1 2 := fun t => c2442 h h0 t h7 _x25 h4 _x26
  have h10 : p 3 7 := Classical.byContradiction (fun t => c1757 h h5 h8 _x15 h2 h6 t)
  have h11 : p 1 3 := Classical.byContradiction (fun t => c171 h h1 h8 h9 t h6 h2)
  exact c2514 h h0 h11 h10 _x25 h4 _x26
theorem c3317 (_x22 : ¬ p 3 7) (_x7 : ¬ p 0 7) (_x19 : ¬ p 3 4) (_x9 : p 1 3) (_x21 : ¬ p 3 6) (_x3 : p 0 3) (_x12 : p 1 6) (_x15 : ¬ p 2 4) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x26 : p 5 6) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c1757 h _x7 t _x15 _x24 _x21 _x22)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c1797 h _x7 _x4 _x15 t _x21 _x22)
  have h2 : ¬ p 2 5 := fun t => c436 h _x3 h0 t _x26 _x12 _x9
  have h3 : p 3 5 := Classical.byContradiction (fun t => c1721 h _x7 _x4 _x15 h2 t _x22)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1743 h _x7 t h2 _x15 _x19 _x22)
  exact c438 h h4 h0 h1 _x12 _x9 h3
theorem c3318 (_x2 : p 0 2) (_x22 : p 3 7) (_x19 : ¬ p 3 4) (_x9 : p 1 3) (_x21 : ¬ p 3 6) (_x3 : p 0 3) (_x12 : p 1 6) (_x4 : ¬ p 0 4) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c1384 h _x3 t _x12 _x26 _x27 _x22
  have h1 : ¬ p 0 7 := fun t => c1394 h t _x3 _x9 _x12 _x26 _x27
  have h2 : ¬ p 2 6 := fun t => c1840 h _x3 _x2 t _x26 _x27 _x22
  have h3 : ¬ p 2 5 := fun t => c436 h _x3 _x2 t _x26 _x12 _x9
  have h4 : p 1 2 := Classical.byContradiction (fun t => c129 h _x4 h0 t h2 _x21 _x19)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c1801 h h1 _x4 _x19 _x21 h2 t)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c1611 h t _x4 _x19 _x21 h2 h3)
  exact c568 h h6 _x3 _x9 h4 h5 _x27
theorem c3319 (_x17 : ¬ p 2 6) (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x23 : ¬ p 4 5) (_x7 : ¬ p 0 7) (_x19 : ¬ p 3 4) (_x9 : p 1 3) (_x21 : ¬ p 3 6) (_x3 : p 0 3) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c129 h _x4 _x1 t _x17 _x21 _x19)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c1801 h _x7 _x4 _x19 _x21 _x17 t)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c1549 h t _x2 _x17 _x21 _x19 _x23)
  exact c568 h h2 _x3 _x9 h0 h1 _x27
theorem c3320 (_x9 : p 1 3) (_x21 : ¬ p 3 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3316 h t _x15 _x25 _x26 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h2 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : ¬ p 3 4 := fun t => c2500 h h1 _x9 t _x25 _x27 _x26
  have h5 : ¬ p 0 7 := fun t => c1394 h t h0 _x9 h1 _x26 _x27
  have h6 : p 3 7 := Classical.byContradiction (fun t => c3317 h t h5 h4 _x9 _x21 h0 h1 _x15 h2 h3 _x26)
  have h7 : ¬ p 4 5 := fun t => c2514 h h1 _x9 h6 _x25 t _x26
  have h8 : ¬ p 0 1 := fun t => c1384 h h0 t h1 _x26 _x27 h6
  have h9 : ¬ p 0 2 := fun t => c3318 h t h6 h4 _x9 _x21 h0 h1 h2 _x26 _x27
  have h10 : p 2 6 := Classical.byContradiction (fun t => c3319 h t h9 h8 h7 h5 h4 _x9 _x21 h0 h2 _x27)
  have h11 : ¬ p 1 2 := fun t => c2368 h _x9 t h10 _x26 _x27 h6
  have h12 : ¬ p 2 5 := fun t => c2396 h h1 _x9 h6 _x27 t h10
  have h13 : p 2 3 := Classical.byContradiction (fun t => c123 h h2 h8 h11 t _x21 h3)
  have h14 : p 1 7 := Classical.byContradiction (fun t => c895 h h5 h2 h7 h12 h11 t)
  have h15 : p 3 5 := Classical.byContradiction (fun t => c1539 h h2 h9 h12 t _x21 h3)
  exact c2414 h h14 h1 h10 h13 h15 _x27
theorem c3321 (_x22 : p 3 7) (_x21 : ¬ p 3 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c3320 h t _x21 _x15 _x25 _x26 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c3316 h t _x15 _x25 _x26 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h3 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : ¬ p 0 1 := fun t => c1384 h h1 t h2 _x26 _x27 _x22
  have h6 : p 0 2 := Classical.byContradiction (fun t => c143 h t h5 h0 _x21 h4 _x15)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c141 h h3 h5 h0 _x21 t _x15)
  exact c1840 h h1 h6 h7 _x26 _x27 _x22
theorem c3322 (_x7 : ¬ p 0 7) (_x21 : ¬ p 3 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c3321 h t _x21 _x15 _x25 _x26 _x27
  have h1 : ¬ p 1 3 := fun t => c3320 h t _x21 _x15 _x25 _x26 _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c3316 h t _x15 _x25 _x26 _x27)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h4 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h5 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h6 : p 1 7 := Classical.byContradiction (fun t => c1351 h _x7 h4 h5 _x21 h1 t)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c353 h _x7 h4 _x15 t h1 h0)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c1757 h _x7 t _x15 h5 _x21 h0)
  have h9 : p 2 6 := Classical.byContradiction (fun t => c1797 h _x7 h4 _x15 t _x21 h0)
  have h10 : ¬ p 3 5 := fun t => c420 h h2 h8 h7 h3 _x26 t
  have h11 : ¬ p 0 1 := fun t => c1008 h h8 t h6 _x27 _x26 h9
  have h12 : ¬ p 0 6 := fun t => c1012 h t h8 h7 h6 _x27 _x26
  have h13 : ¬ p 4 5 := fun t => c2438 h h6 h7 h9 _x26 t _x25
  exact c1061 h h12 h11 h1 h10 h13 h5
theorem c3323 (_x2 : p 0 2) (_x21 : ¬ p 3 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c3322 h t _x21 _x15 _x25 _x26 _x27)
  have h1 : ¬ p 3 7 := fun t => c3321 h t _x21 _x15 _x25 _x26 _x27
  have h2 : ¬ p 1 3 := fun t => c3320 h t _x21 _x15 _x25 _x26 _x27
  have h3 : p 0 3 := Classical.byContradiction (fun t => c3316 h t _x15 _x25 _x26 _x27)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h5 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h6 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h7 : ¬ p 1 2 := fun t => c1010 h h0 _x2 t h4 _x26 _x27
  have h8 : p 0 6 := Classical.byContradiction (fun t => c233 h t h5 _x15 h7 h2 _x21)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c2285 h t h7 _x15 h6 _x21 h1)
  have h10 : ¬ p 3 5 := fun t => c1400 h h8 h3 t _x27 h9 h4
  have h11 : ¬ p 2 5 := fun t => c1014 h h0 _x2 t _x26 h4 h9
  have h12 : p 1 5 := Classical.byContradiction (fun t => c2061 h t h7 _x15 h6 _x21 h10)
  have h13 : p 4 5 := Classical.byContradiction (fun t => c2071 h h2 h7 h11 t h6 _x21)
  exact c1504 h h0 h8 h4 h12 h13 _x25
theorem c3324 (_x21 : ¬ p 3 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3316 h t _x15 _x25 _x26 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h2 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : ¬ p 1 3 := fun t => c3320 h t _x21 _x15 _x25 _x26 _x27
  have h5 : ¬ p 3 7 := fun t => c3321 h t _x21 _x15 _x25 _x26 _x27
  have h6 : p 0 7 := Classical.byContradiction (fun t => c3322 h t _x21 _x15 _x25 _x26 _x27)
  have h7 : ¬ p 0 2 := fun t => c3323 h t _x21 _x15 _x25 _x26 _x27
  have h8 : p 0 1 := Classical.byContradiction (fun t => c143 h h7 t h4 _x21 h3 _x15)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c1771 h h2 h7 t h5 _x21 h3)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c171 h h2 h7 t h4 _x21 h3)
  have h11 : ¬ p 3 5 := fun t => c492 h h0 h8 h10 h9 _x27 t
  have h12 : ¬ p 4 5 := fun t => c1454 h h6 h8 h1 _x26 t _x25
  have h13 : ¬ p 0 6 := fun t => c988 h t h8 h10 h9 _x27 _x26
  exact c1529 h h13 h7 _x15 h12 h11 _x21
theorem c3325 (_x7 : p 0 7) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c3324 h t _x15 _x25 _x26 _x27)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c3316 h t _x15 _x25 _x26 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h3 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : ¬ p 1 5 := fun t => c1402 h _x7 h1 h0 h2 t _x27
  have h6 : ¬ p 4 5 := fun t => c1982 h _x7 h1 h0 _x26 t _x25
  have h7 : p 2 3 := Classical.byContradiction (fun t => c63 h h3 _x2 t _x9 h5 h6)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c2237 h h5 _x9 _x22 t _x15 h6)
  have h9 : ¬ p 2 6 := fun t => c1850 h _x7 h1 h7 t _x26 _x27
  have h10 : ¬ p 0 5 := fun t => c1880 h _x7 t _x26 h0 h7 h8
  have h11 : ¬ p 0 1 := fun t => c614 h _x7 t h2 h0 h7 h8
  have h12 : ¬ p 1 2 := fun t => c654 h _x7 h1 h0 h2 t h8
  exact c681 h h10 h11 h12 h9 h4 h6
theorem c3326 (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c3324 h t _x15 _x25 _x26 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h2 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : ¬ p 0 7 := fun t => c3325 h t _x2 _x22 _x9 _x15 _x25 _x26 _x27
  have h5 : p 1 2 := Classical.byContradiction (fun t => c353 h h4 h2 _x15 t _x9 _x22)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c309 h h4 _x2 _x15 t _x9 _x22)
  have h7 : ¬ p 3 5 := fun t => c2540 h h1 h6 _x25 _x27 t h0
  have h8 : ¬ p 2 6 := fun t => c2440 h h6 h5 t _x26 _x27 _x25
  have h9 : p 4 5 := Classical.byContradiction (fun t => c1649 h h4 _x2 _x15 t h7 _x22)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c1805 h h4 h2 h3 h8 t _x22)
  exact c2052 h h6 h5 h10 h0 _x26 h9
theorem c3327 (_x7 : ¬ p 0 7) (_x1 : p 0 1) (_x2 : p 0 2) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x21 : p 3 6) (_x3 : p 0 3) (_x12 : p 1 6) (_x15 : ¬ p 2 4) (_x4 : ¬ p 0 4) (_x26 : p 5 6) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c353 h _x7 _x4 _x15 t _x9 _x22)
  have h1 : ¬ p 3 5 := fun t => c420 h _x3 _x2 h0 _x12 _x26 t
  have h2 : ¬ p 2 5 := fun t => c368 h _x3 _x1 h0 t _x26 _x21
  exact c1721 h _x7 _x4 _x15 h2 h1 _x22
theorem c3328 (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c3324 h t _x15 _x25 _x26 _x27)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c3316 h t _x15 _x25 _x26 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h3 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h4 : p 0 2 := Classical.byContradiction (fun t => c3326 h t _x22 _x9 _x15 _x25 _x26 _x27)
  have h5 : ¬ p 2 7 := fun t => c1848 h h1 h4 t _x27 _x26 h0
  have h6 : p 0 1 := Classical.byContradiction (fun t => c261 h h3 t _x9 _x22 h5 _x15)
  have h7 : ¬ p 1 7 := fun t => c1392 h h1 h6 t _x27 _x26 h0
  have h8 : p 0 7 := Classical.byContradiction (fun t => c3327 h t h6 h4 _x22 _x9 h0 h1 h2 _x15 h3 _x26)
  have h9 : ¬ p 1 5 := fun t => c1402 h h8 h1 h0 h2 t _x27
  have h10 : ¬ p 4 5 := fun t => c1982 h h8 h1 h0 _x26 t _x25
  have h11 : ¬ p 2 3 := fun t => c1826 h h8 h4 t h0 _x26 _x27
  have h12 : ¬ p 3 4 := fun t => c1306 h h8 h6 h2 h0 t _x25
  exact c2279 h h7 h9 h10 h12 h11 h5
theorem c3329 (_x2 : p 0 2) (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3316 h t _x15 _x25 _x26 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c3328 h t _x9 _x15 _x25 _x26 _x27)
  have h3 : ¬ p 0 1 := fun t => c1384 h h0 t h1 _x26 _x27 h2
  have h4 : p 3 6 := Classical.byContradiction (fun t => c3324 h t _x15 _x25 _x26 _x27)
  have h5 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h6 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h7 : ¬ p 2 6 := fun t => c1840 h h0 _x2 t _x26 _x27 h2
  have h8 : ¬ p 2 7 := fun t => c1848 h h0 _x2 t _x27 _x26 h4
  have h9 : p 2 3 := Classical.byContradiction (fun t => c135 h h5 h3 _x9 t h7 h6)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c931 h h5 h3 t h8 h7 h6)
  have h11 : ¬ p 1 2 := fun t => c2356 h h1 t h9 h2 _x27 _x26
  have h12 : ¬ p 2 5 := fun t => c2422 h h10 h1 _x26 t h9 h2
  have h13 : ¬ p 0 6 := fun t => c1828 h t _x2 h9 h2 _x27 _x26
  have h14 : p 3 5 := Classical.byContradiction (fun t => c21 h h5 h3 _x9 t h12 _x15)
  have h15 : p 4 5 := Classical.byContradiction (fun t => c677 h h13 h3 h11 h12 t h6)
  exact c2560 h h10 h1 h4 h14 h15 _x25
theorem c3330 (_x23 : p 4 5) (_x18 : ¬ p 2 7) (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c3329 h t _x9 _x15 _x25 _x26 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c3316 h t _x15 _x25 _x26 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c3328 h t _x9 _x15 _x25 _x26 _x27)
  have h4 : ¬ p 0 1 := fun t => c1384 h h1 t h2 _x26 _x27 h3
  have h5 : p 3 6 := Classical.byContradiction (fun t => c3324 h t _x15 _x25 _x26 _x27)
  have h6 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h7 : ¬ p 1 5 := fun t => c2548 h h2 t _x23 _x25 h3 h5
  have h8 : ¬ p 1 4 := fun t => c2528 h h2 t _x23 _x27 h3 h5
  have h9 : ¬ p 0 6 := fun t => c1986 h t h1 h3 _x25 _x23 _x26
  have h10 : ¬ p 0 7 := fun t => c1982 h t h1 h5 _x26 _x23 _x25
  have h11 : p 0 5 := Classical.byContradiction (fun t => c903 h h10 t h7 h8 _x15 _x18)
  have h12 : p 2 3 := Classical.byContradiction (fun t => c181 h h9 h0 t _x9 h8 h6)
  have h13 : p 1 7 := Classical.byContradiction (fun t => c929 h h9 h4 t _x18 _x15 h6)
  have h14 : p 1 2 := Classical.byContradiction (fun t => c981 h h10 h9 h6 h8 t _x18)
  exact c576 h h11 h1 h12 h14 h13 _x27
theorem c3331 (_x13 : p 1 7) (_x14 : p 2 3) (_x20 : p 3 5) (_x23 : ¬ p 4 5) (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x3 : p 0 3) (_x12 : p 1 6) (_x24 : ¬ p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 5 := fun t => c1404 h t _x3 _x21 _x12 _x13 _x27
  have h1 : ¬ p 0 7 := fun t => c1398 h t _x3 _x20 _x26 _x12 _x13
  have h2 : ¬ p 2 6 := fun t => c2414 h _x13 _x12 t _x14 _x20 _x27
  exact c1945 h h1 h0 _x23 _x24 h2 _x18
theorem c3332 (_x13 : ¬ p 1 7) (_x18 : ¬ p 2 7) (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c3329 h t _x9 _x15 _x25 _x26 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c3316 h t _x15 _x25 _x26 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c3328 h t _x9 _x15 _x25 _x26 _x27)
  have h4 : ¬ p 0 1 := fun t => c1384 h h1 t h2 _x26 _x27 h3
  have h5 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h6 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h7 : p 0 6 := Classical.byContradiction (fun t => c929 h t h4 _x13 _x18 _x15 h6)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c317 h h5 h0 _x18 _x13 _x9 t)
  exact c1972 h h7 h1 h8 _x25 _x27 _x26
theorem c3333 (_x18 : ¬ p 2 7) (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c3329 h t _x9 _x15 _x25 _x26 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c3316 h t _x15 _x25 _x26 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c3328 h t _x9 _x15 _x25 _x26 _x27)
  have h4 : ¬ p 0 1 := fun t => c1384 h h1 t h2 _x26 _x27 h3
  have h5 : p 3 6 := Classical.byContradiction (fun t => c3324 h t _x15 _x25 _x26 _x27)
  have h6 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h7 : ¬ p 4 5 := fun t => c3330 h t _x18 _x9 _x15 _x25 _x26 _x27
  have h8 : p 3 5 := Classical.byContradiction (fun t => c23 h h0 h4 _x9 t h7 _x15)
  have h9 : ¬ p 1 4 := fun t => c2540 h h2 t _x25 _x27 h8 h5
  have h10 : p 1 7 := Classical.byContradiction (fun t => c3332 h t _x18 _x9 _x15 _x25 _x26 _x27)
  have h11 : ¬ p 0 5 := fun t => c1404 h t h1 h5 h2 h10 _x27
  have h12 : ¬ p 2 3 := fun t => c3331 h h10 t h8 h7 _x18 h5 h1 h2 h6 _x26 _x27
  exact c61 h h11 h0 h12 _x9 h9 h7
theorem c3334 (_x14 : ¬ p 2 3) (_x23 : ¬ p 4 5) (_x1 : ¬ p 0 1) (_x22 : p 3 7) (_x9 : ¬ p 1 3) (_x3 : p 0 3) (_x15 : ¬ p 2 4) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c135 h _x4 _x1 _x9 _x14 t _x24)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c133 h t _x1 _x9 _x14 _x15 _x24)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c15 h _x4 _x1 _x9 _x14 t _x23)
  exact c1868 h h1 _x3 _x22 _x27 h2 h0
theorem c3335 (_x23 : ¬ p 4 5) (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c3333 h t _x9 _x15 _x25 _x26 _x27)
  have h1 : ¬ p 0 2 := fun t => c3329 h t _x9 _x15 _x25 _x26 _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c3316 h t _x15 _x25 _x26 _x27)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c3328 h t _x9 _x15 _x25 _x26 _x27)
  have h5 : ¬ p 0 1 := fun t => c1384 h h2 t h3 _x26 _x27 h4
  have h6 : p 3 6 := Classical.byContradiction (fun t => c3324 h t _x15 _x25 _x26 _x27)
  have h7 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h8 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h9 : ¬ p 1 2 := fun t => c3289 h h4 t _x9 h6 _x23 h5 h3 h7 _x26 _x27
  have h10 : p 2 3 := Classical.byContradiction (fun t => c3334 h t _x23 h5 h4 _x9 h2 _x15 h7 h8 _x27)
  have h11 : ¬ p 1 5 := fun t => c2410 h h3 t _x27 h0 h10 h6
  have h12 : ¬ p 0 6 := fun t => c1852 h t h2 h10 h0 _x27 _x26
  exact c725 h h12 h1 h9 h11 _x23 h8
theorem c3336 (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c3324 h t _x15 _x25 _x26 _x27)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c3316 h t _x15 _x25 _x26 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : p 3 7 := Classical.byContradiction (fun t => c3328 h t _x9 _x15 _x25 _x26 _x27)
  have h5 : ¬ p 0 1 := fun t => c1384 h h1 t h2 _x26 _x27 h4
  have h6 : p 2 7 := Classical.byContradiction (fun t => c3333 h t _x9 _x15 _x25 _x26 _x27)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c3335 h t _x9 _x15 _x25 _x26 _x27)
  have h8 : ¬ p 0 6 := fun t => c1986 h t h1 h4 _x25 h7 _x26
  have h9 : ¬ p 2 3 := fun t => c2582 h h6 t h0 _x26 h7 _x25
  exact c133 h h8 h5 _x9 h9 _x15 h3
theorem c3337 (_x23 : p 4 5) (_x1 : ¬ p 0 1) (_x7 : ¬ p 0 7) (_x10 : ¬ p 1 4) (_x19 : ¬ p 3 4) (_x9 : p 1 3) (_x21 : p 3 6) (_x3 : p 0 3) (_x12 : p 1 6) (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c2514 h _x12 _x9 t _x25 _x23 _x26
  have h1 : ¬ p 1 7 := fun t => c2510 h t _x9 _x21 _x26 _x23 _x25
  have h2 : p 1 2 := Classical.byContradiction (fun t => c245 h _x7 _x1 t _x15 _x19 h0)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c1313 h t _x1 h1 h0 _x19 _x24)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c283 h t _x1 h1 h0 _x19 _x15)
  have h5 : ¬ p 3 5 := fun t => c420 h _x3 h4 h2 _x12 _x26 t
  have h6 : ¬ p 2 5 := fun t => c446 h h3 _x3 _x9 h2 t _x26
  exact c2249 h h1 _x10 _x15 h6 h5 h0
theorem c3338 (_x22 : ¬ p 3 7) (_x13 : ¬ p 1 7) (_x23 : ¬ p 4 5) (_x1 : ¬ p 0 1) (_x7 : ¬ p 0 7) (_x10 : ¬ p 1 4) (_x19 : ¬ p 3 4) (_x3 : p 0 3) (_x12 : p 1 6) (_x15 : ¬ p 2 4) (_x26 : p 5 6) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c245 h _x7 _x1 t _x15 _x19 _x22)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c1193 h _x7 _x1 _x10 _x23 t _x22)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c283 h t _x1 _x13 _x22 _x19 _x15)
  exact c420 h _x3 h2 h0 _x12 _x26 h1
theorem c3339 (_x6 : p 0 6) (_x23 : ¬ p 4 5) (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 4) (_x19 : ¬ p 3 4) (_x9 : p 1 3) (_x3 : p 0 3) (_x12 : p 1 6) (_x15 : ¬ p 2 4) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c1394 h t _x3 _x9 _x12 _x26 _x27
  have h1 : ¬ p 1 7 := fun t => c1396 h _x6 _x3 _x9 t _x27 _x26
  have h2 : p 3 7 := Classical.byContradiction (fun t => c3338 h t h1 _x23 _x1 h0 _x10 _x19 _x3 _x12 _x15 _x26)
  have h3 : ¬ p 0 5 := fun t => c1428 h _x6 t _x27 h2 _x9 _x12
  have h4 : p 2 5 := Classical.byContradiction (fun t => c907 h h0 h3 t _x15 _x10 h1)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c911 h h0 h3 _x23 _x15 t h1)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c1291 h h0 h3 t _x19 _x10 h1)
  exact c464 h _x6 _x3 h6 h4 h5 _x12
theorem c3340 (_x8 : p 1 2) (_x22 : p 3 7) (_x1 : ¬ p 0 1) (_x7 : ¬ p 0 7) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x21 : p 3 6) (_x24 : ¬ p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c2376 h _x9 _x8 t _x27 _x26 _x21
  have h1 : ¬ p 2 6 := fun t => c2368 h _x9 _x8 t _x26 _x27 _x22
  exact c917 h _x7 _x1 _x10 _x24 h1 h0
theorem c3341 (_x8 : ¬ p 1 2) (_x6 : ¬ p 0 6) (_x23 : ¬ p 4 5) (_x1 : ¬ p 0 1) (_x7 : ¬ p 0 7) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x21 : p 3 6) (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x26 : p 5 6) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c981 h _x7 _x6 _x24 _x10 _x8 t)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c677 h _x6 _x1 _x8 t _x23 _x24)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c983 h _x7 _x6 _x24 _x15 _x8 t)
  exact c2390 h h2 _x9 _x21 _x26 h1 h0
theorem c3342 (_x1 : ¬ p 0 1) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c3316 h t _x15 _x25 _x26 _x27)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c3336 h t _x15 _x25 _x26 _x27)
  have h3 : ¬ p 0 7 := fun t => c1394 h t h1 h2 h0 _x26 _x27
  have h4 : p 3 6 := Classical.byContradiction (fun t => c3324 h t _x15 _x25 _x26 _x27)
  have h5 : ¬ p 1 4 := fun t => c2512 h t h2 h4 _x26 _x27 _x25
  have h6 : ¬ p 3 4 := fun t => c2500 h h0 h2 t _x25 _x27 _x26
  have h7 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h8 : ¬ p 4 5 := fun t => c3337 h t _x1 h3 h5 h6 h2 h4 h1 h0 _x15 h7 _x25 _x26
  have h9 : ¬ p 0 6 := fun t => c3339 h t h8 _x1 h5 h6 h2 h1 h0 _x15 _x26 _x27
  have h10 : p 1 2 := Classical.byContradiction (fun t => c3341 h t h9 h8 _x1 h3 h5 h2 h4 _x15 h7 _x26)
  have h11 : ¬ p 2 7 := fun t => c2376 h h2 h10 t _x27 _x26 h4
  have h12 : ¬ p 3 7 := fun t => c3340 h h10 t _x1 h3 h5 h2 h4 h7 _x26 _x27
  have h13 : p 2 6 := Classical.byContradiction (fun t => c917 h h3 _x1 h5 h7 t h11)
  have h14 : p 0 2 := Classical.byContradiction (fun t => c271 h t _x1 h5 h6 h12 h11)
  have h15 : p 1 5 := Classical.byContradiction (fun t => c821 h h3 _x1 t h8 _x15 h11)
  exact c444 h h1 h14 h13 _x26 h15 h2
theorem c3343 (_x8 : p 1 2) (_x22 : ¬ p 3 7) (_x1 : p 0 1) (_x7 : ¬ p 0 7) (_x19 : ¬ p 3 4) (_x21 : p 3 6) (_x3 : p 0 3) (_x15 : ¬ p 2 4) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 2 5 := fun t => c368 h _x3 _x1 _x8 t _x26 _x21
  have h1 : p 3 5 := Classical.byContradiction (fun t => c1721 h _x7 _x4 _x15 h0 t _x22)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c1743 h _x7 t h0 _x15 _x19 _x22)
  have h3 : ¬ p 2 6 := fun t => c372 h _x3 _x1 _x8 t _x26 h1
  have h4 : ¬ p 2 3 := fun t => c364 h h2 _x1 _x8 t _x21 _x26
  exact c1805 h _x7 _x4 _x24 h3 h4 _x22
theorem c3344 (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h1 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h2 : p 1 6 := Classical.byContradiction (fun t => c3281 h t _x15 _x25 _x26 _x27)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c3316 h t _x15 _x25 _x26 _x27)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c3324 h t _x15 _x25 _x26 _x27)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c3336 h t _x15 _x25 _x26 _x27)
  have h6 : ¬ p 3 4 := fun t => c2500 h h2 h5 t _x25 _x27 _x26
  have h7 : ¬ p 1 4 := fun t => c2512 h t h5 h4 _x26 _x27 _x25
  have h8 : ¬ p 0 7 := fun t => c1394 h t h3 h5 h2 _x26 _x27
  have h9 : p 0 1 := Classical.byContradiction (fun t => c3342 h t _x15 _x25 _x26 _x27)
  have h10 : ¬ p 3 7 := fun t => c1384 h h3 h9 h2 _x26 _x27 t
  have h11 : ¬ p 1 2 := fun t => c3343 h t h10 h9 h8 h6 h4 h3 _x15 h0 h1 _x26
  have h12 : p 0 2 := Classical.byContradiction (fun t => c293 h h8 t h11 h7 h6 h10)
  have h13 : p 2 3 := Classical.byContradiction (fun t => c349 h h8 h0 h7 h11 t h10)
  have h14 : ¬ p 2 5 := fun t => c384 h h12 h9 h5 h4 _x26 t
  have h15 : ¬ p 3 5 := fun t => c408 h h12 h9 h2 _x26 t h13
  exact c1721 h h8 h0 _x15 h14 h15 h10
theorem c3345 (_x21 : p 3 6) (_x22 : ¬ p 3 7) (_x7 : ¬ p 0 7) (_x8 : ¬ p 1 2) (_x9 : p 1 3) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h1 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h2 : ¬ p 2 3 := fun t => c2584 h h0 t _x21 _x26 _x27 _x25
  have h3 : ¬ p 1 4 := fun t => c2512 h t _x9 _x21 _x26 _x27 _x25
  exact c349 h _x7 h1 h3 _x8 h2 _x22
theorem c3346 (_x14 : ¬ p 2 3) (_x22 : ¬ p 3 7) (_x7 : ¬ p 0 7) (_x19 : ¬ p 3 4) (_x8 : ¬ p 1 2) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h1 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h2 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h3 : p 1 4 := Classical.byContradiction (fun t => c349 h _x7 h1 t _x8 _x14 _x22)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c1805 h _x7 h1 h2 t _x14 _x22)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c359 h _x7 h1 _x19 _x14 _x8 t)
  exact c2450 h h5 h3 h0 h4 _x26 _x27
theorem c3347 (_x22 : ¬ p 3 7) (_x3 : p 0 3) (_x12 : p 1 6) (_x9 : p 1 3) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c1394 h t _x3 _x9 _x12 _x26 _x27
  have h1 : ¬ p 3 4 := fun t => c2500 h _x12 _x9 t _x25 _x27 _x26
  have h2 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h3 : ¬ p 1 2 := fun t => c2428 h _x12 t h2 _x25 _x27 _x26
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : ¬ p 3 6 := fun t => c3345 h t _x22 h0 h3 _x9 _x25 _x26 _x27
  have h6 : p 2 3 := Classical.byContradiction (fun t => c3346 h t _x22 h0 h1 h3 _x25 _x26 _x27)
  have h7 : ¬ p 4 5 := fun t => c2090 h _x12 _x9 h6 h2 t _x26
  have h8 : ¬ p 0 5 := fun t => c1684 h t _x3 h6 h2 _x25 _x27
  exact c2017 h h0 h8 h7 h4 h5 _x22
theorem c3348 (_x3 : p 0 3) (_x12 : p 1 6) (_x9 : p 1 3) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h1 : ¬ p 1 2 := fun t => c2428 h _x12 t h0 _x25 _x27 _x26
  have h2 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : ¬ p 0 7 := fun t => c1394 h t _x3 _x9 _x12 _x26 _x27
  have h5 : p 3 7 := Classical.byContradiction (fun t => c3347 h t _x3 _x12 _x9 _x25 _x26 _x27)
  have h6 : ¬ p 4 5 := fun t => c2514 h _x12 _x9 h5 _x25 t _x26
  have h7 : ¬ p 2 6 := fun t => c2324 h _x12 _x9 h5 _x25 h0 t
  have h8 : ¬ p 0 1 := fun t => c1384 h _x3 t _x12 _x26 _x27 h5
  have h9 : p 0 5 := Classical.byContradiction (fun t => c681 h t h8 h1 h7 h3 h6)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c967 h h4 h2 h3 h7 h1 t)
  exact c1410 h h9 _x3 h5 h10 _x12 _x26
theorem c3349 (_x1 : ¬ p 0 1) (_x12 : p 1 6) (_x9 : p 1 3) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c3348 h t _x12 _x9 _x25 _x26 _x27
  have h1 : ¬ p 3 4 := fun t => c2500 h _x12 _x9 t _x25 _x27 _x26
  have h2 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h3 : ¬ p 1 2 := fun t => c2428 h _x12 t h2 _x25 _x27 _x26
  have h4 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h5 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h6 : p 2 6 := Classical.byContradiction (fun t => c131 h h0 _x1 h3 t h5 h1)
  have h7 : ¬ p 1 5 := fun t => c2484 h _x12 t _x27 _x25 h2 h6
  have h8 : ¬ p 3 7 := fun t => c2324 h _x12 _x9 t _x25 h2 h6
  have h9 : p 2 7 := Classical.byContradiction (fun t => c249 h h4 _x1 h3 t h8 h1)
  have h10 : ¬ p 2 3 := fun t => c2380 h _x12 _x9 t h9 _x27 _x26
  have h11 : ¬ p 1 4 := fun t => c2452 h _x12 t h2 h9 _x27 _x26
  have h12 : ¬ p 3 5 := fun t => c2384 h _x12 _x9 t _x27 h9 h6
  have h13 : p 0 6 := Classical.byContradiction (fun t => c121 h t _x1 h3 h10 h1 h5)
  have h14 : p 0 2 := Classical.byContradiction (fun t => c67 h h4 t h10 h12 h7 h11)
  exact c1900 h h13 h14 h2 _x25 _x27 _x26
theorem c3350 (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x12 : p 1 6) (_x9 : p 1 3) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c3349 h t _x12 _x9 _x25 _x26 _x27)
  have h1 : ¬ p 0 3 := fun t => c3348 h t _x12 _x9 _x25 _x26 _x27
  have h2 : ¬ p 3 4 := fun t => c2500 h _x12 _x9 t _x25 _x27 _x26
  have h3 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h4 : ¬ p 1 2 := fun t => c2428 h _x12 t h3 _x25 _x27 _x26
  have h5 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h6 : ¬ p 1 5 := fun t => c2484 h _x12 t _x27 _x25 h3 _x17
  have h7 : ¬ p 0 7 := fun t => c922 h t h0 _x12 _x17 h3 _x25
  have h8 : p 2 3 := Classical.byContradiction (fun t => c3346 h t _x22 h7 h2 h4 _x25 _x26 _x27)
  have h9 : ¬ p 4 5 := fun t => c2090 h _x12 _x9 h8 h3 t _x26
  have h10 : ¬ p 1 7 := fun t => c2378 h t _x9 h8 _x17 _x26 _x27
  exact c1255 h h5 h1 _x22 h10 h6 h9
theorem c3351 (_x22 : ¬ p 3 7) (_x12 : p 1 6) (_x9 : p 1 3) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c3349 h t _x12 _x9 _x25 _x26 _x27)
  have h1 : ¬ p 0 3 := fun t => c3348 h t _x12 _x9 _x25 _x26 _x27
  have h2 : ¬ p 3 4 := fun t => c2500 h _x12 _x9 t _x25 _x27 _x26
  have h3 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h4 : ¬ p 1 2 := fun t => c2428 h _x12 t h3 _x25 _x27 _x26
  have h5 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h6 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h7 : ¬ p 2 6 := fun t => c3350 h t _x22 _x12 _x9 _x25 _x26 _x27
  have h8 : p 2 7 := Classical.byContradiction (fun t => c1793 h h5 h1 _x22 t h7 h6)
  have h9 : ¬ p 0 2 := fun t => c1000 h t h0 _x12 _x26 _x27 h8
  have h10 : ¬ p 1 4 := fun t => c2452 h _x12 t h3 h8 _x27 _x26
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1765 h t h9 h7 h6 h2 _x22)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c175 h h1 h9 h4 h10 h6 t)
  exact c1370 h h11 h0 _x9 h12 _x26 _x27
theorem c3352 (_x12 : p 1 6) (_x9 : p 1 3) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h1 : ¬ p 1 2 := fun t => c2428 h _x12 t h0 _x25 _x27 _x26
  have h2 : ¬ p 3 4 := fun t => c2500 h _x12 _x9 t _x25 _x27 _x26
  have h3 : ¬ p 0 3 := fun t => c3348 h t _x12 _x9 _x25 _x26 _x27
  have h4 : p 0 1 := Classical.byContradiction (fun t => c3349 h t _x12 _x9 _x25 _x26 _x27)
  have h5 : p 3 7 := Classical.byContradiction (fun t => c3351 h t _x12 _x9 _x25 _x26 _x27)
  have h6 : ¬ p 4 5 := fun t => c2514 h _x12 _x9 h5 _x25 t _x26
  have h7 : ¬ p 2 6 := fun t => c2324 h _x12 _x9 h5 _x25 h0 t
  have h8 : ¬ p 0 6 := fun t => c1372 h t h4 _x9 h5 _x27 _x26
  have h9 : ¬ p 0 2 := fun t => c264 h t h4 _x9 h5 _x25 h0
  have h10 : p 1 5 := Classical.byContradiction (fun t => c59 h h3 h9 h1 t h6 h2)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c1577 h h8 h3 h2 h6 t h7)
  exact c2242 h h10 _x9 h5 _x25 h0 h11
theorem c3353 (_x8 : ¬ p 1 2) (_x22 : p 3 7) (_x1 : p 0 1) (_x3 : ¬ p 0 3) (_x9 : p 1 3) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h1 : ¬ p 0 2 := fun t => c264 h t _x1 _x9 _x22 _x25 h0
  have h2 : ¬ p 1 6 := fun t => c3352 h t _x9 _x25 _x26 _x27
  have h3 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : p 2 3 := Classical.byContradiction (fun t => c215 h h3 _x3 t _x8 h2 h4)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c179 h _x3 h1 _x8 h2 h4 t)
  have h7 : ¬ p 3 6 := fun t => c2584 h h0 h5 t _x26 _x27 _x25
  have h8 : ¬ p 1 5 := fun t => c2212 h t _x9 h5 h0 _x25 _x27
  have h9 : ¬ p 2 6 := fun t => c2596 h t h0 h6 _x22 _x27 _x26
  have h10 : ¬ p 0 5 := fun t => c1180 h t _x1 _x9 h6 _x25 _x27
  exact c467 h h10 _x3 h7 h9 _x8 h8
theorem c3354 (_x22 : p 3 7) (_x1 : p 0 1) (_x3 : ¬ p 0 3) (_x9 : p 1 3) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h1 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h2 : ¬ p 0 2 := fun t => c264 h t _x1 _x9 _x22 _x25 h0
  have h3 : p 1 2 := Classical.byContradiction (fun t => c3353 h t _x22 _x1 _x3 _x9 _x25 _x26 _x27)
  have h4 : ¬ p 3 5 := fun t => c2184 h _x9 h3 h0 _x25 _x27 t
  have h5 : ¬ p 4 5 := fun t => c2180 h _x9 h3 h0 t _x27 _x22
  have h6 : ¬ p 2 6 := fun t => c2368 h _x9 h3 t _x26 _x27 _x22
  exact c1555 h _x3 h2 h6 h1 h5 h4
theorem c3355 (_x8 : p 1 2) (_x1 : p 0 1) (_x3 : ¬ p 0 3) (_x9 : p 1 3) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h1 : ¬ p 1 6 := fun t => c3352 h t _x9 _x25 _x26 _x27
  have h2 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h3 : ¬ p 3 7 := fun t => c3354 h t _x1 _x3 _x9 _x25 _x26 _x27
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1337 h h2 _x3 h3 t h1 h0)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h6 : ¬ p 3 5 := fun t => c2184 h _x9 _x8 h5 _x25 _x27 t
  have h7 : ¬ p 0 5 := fun t => c796 h t _x1 _x8 h5 _x25 _x27
  have h8 : p 1 5 := Classical.byContradiction (fun t => c1127 h h2 _x3 h6 t h1 h0)
  have h9 : ¬ p 2 6 := fun t => c2478 h h4 h8 _x26 t h5 _x25
  have h10 : ¬ p 2 3 := fun t => c2212 h h8 _x9 t h5 _x25 _x27
  exact c1617 h h7 h2 h0 h9 h10 h6
theorem c3356 (_x1 : p 0 1) (_x3 : ¬ p 0 3) (_x9 : p 1 3) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 6 := fun t => c3352 h t _x9 _x25 _x26 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h2 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : ¬ p 3 7 := fun t => c3354 h t _x1 _x3 _x9 _x25 _x26 _x27
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1337 h h2 _x3 h4 t h0 h3)
  have h6 : ¬ p 1 2 := fun t => c3355 h t _x1 _x3 _x9 _x25 _x26 _x27
  have h7 : p 2 3 := Classical.byContradiction (fun t => c215 h h2 _x3 t h6 h0 h3)
  have h8 : ¬ p 3 6 := fun t => c2584 h h1 h7 t _x26 _x27 _x25
  have h9 : ¬ p 1 5 := fun t => c2212 h t _x9 h7 h1 _x25 _x27
  have h10 : ¬ p 4 5 := fun t => c2210 h h5 _x9 h7 h1 t _x27
  exact c1135 h h2 _x3 h8 h0 h9 h10
theorem c3357 (_x8 : ¬ p 1 2) (_x3 : ¬ p 0 3) (_x9 : p 1 3) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c3356 h t _x3 _x9 _x25 _x26 _x27
  have h1 : ¬ p 1 6 := fun t => c3352 h t _x9 _x25 _x26 _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h3 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : p 2 3 := Classical.byContradiction (fun t => c215 h h3 _x3 t _x8 h1 h4)
  have h6 : ¬ p 3 6 := fun t => c2584 h h2 h5 t _x26 _x27 _x25
  have h7 : ¬ p 1 5 := fun t => c2212 h t _x9 h5 h2 _x25 _x27
  have h8 : p 4 5 := Classical.byContradiction (fun t => c1087 h _x3 h0 h7 t h4 h6)
  have h9 : ¬ p 1 7 := fun t => c2210 h t _x9 h5 h2 h8 _x27
  have h10 : p 3 7 := Classical.byContradiction (fun t => c1337 h h3 _x3 t h9 h1 h4)
  have h11 : ¬ p 2 6 := fun t => c2586 h t h5 h10 _x25 h8 _x26
  have h12 : p 3 4 := Classical.byContradiction (fun t => c131 h _x3 h0 _x8 h11 h4 t)
  have h13 : p 2 5 := Classical.byContradiction (fun t => c387 h _x3 h0 h7 t h11 h6)
  have h14 : p 0 5 := Classical.byContradiction (fun t => c467 h t _x3 h6 h11 _x8 h7)
  have h15 : p 0 7 := Classical.byContradiction (fun t => c655 h t _x3 h6 h11 _x8 h9)
  exact c1742 h h15 h14 h13 h5 h12 _x25
theorem c3358 (_x3 : ¬ p 0 3) (_x9 : p 1 3) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 6 := fun t => c3352 h t _x9 _x25 _x26 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h2 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : ¬ p 0 1 := fun t => c3356 h t _x3 _x9 _x25 _x26 _x27
  have h5 : p 1 2 := Classical.byContradiction (fun t => c3357 h t _x3 _x9 _x25 _x26 _x27)
  have h6 : ¬ p 3 5 := fun t => c2184 h _x9 h5 h1 _x25 _x27 t
  have h7 : p 1 5 := Classical.byContradiction (fun t => c1127 h h2 _x3 h6 t h0 h3)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c1099 h _x3 h4 h0 h3 t h6)
  have h9 : ¬ p 2 3 := fun t => c2212 h h7 _x9 t h1 _x25 _x27
  have h10 : ¬ p 3 7 := fun t => c2180 h _x9 h5 h1 h8 _x27 t
  have h11 : p 1 7 := Classical.byContradiction (fun t => c1337 h h2 _x3 h10 t h0 h3)
  have h12 : ¬ p 2 6 := fun t => c2478 h h11 h7 _x26 t h1 _x25
  have h13 : p 2 7 := Classical.byContradiction (fun t => c611 h _x3 h4 h0 h12 t h10)
  have h14 : p 3 4 := Classical.byContradiction (fun t => c157 h h2 h4 h0 h12 h9 t)
  exact c2224 h h7 _x9 h14 h1 h13 _x27
theorem c3359 (_x13 : p 1 7) (_x11 : p 1 5) (_x8 : p 1 2) (_x1 : ¬ p 0 1) (_x9 : p 1 3) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h1 : ¬ p 2 3 := fun t => c2212 h _x11 _x9 t h0 _x25 _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c3358 h t _x9 _x25 _x26 _x27)
  have h3 : ¬ p 0 7 := fun t => c326 h t h2 _x9 _x8 h0 _x25
  have h4 : ¬ p 3 5 := fun t => c2184 h _x9 _x8 h0 _x25 _x27 t
  have h5 : ¬ p 1 6 := fun t => c3352 h t _x9 _x25 _x26 _x27
  have h6 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h7 : ¬ p 0 6 := fun t => c1396 h t h2 _x9 _x13 _x27 _x26
  have h8 : ¬ p 0 2 := fun t => c316 h h2 t h0 _x25 _x13 _x9
  have h9 : ¬ p 2 6 := fun t => c2478 h _x13 _x11 _x26 t h0 _x25
  have h10 : p 4 5 := Classical.byContradiction (fun t => c1517 h h7 h8 h1 h4 t h6)
  have h11 : p 3 7 := Classical.byContradiction (fun t => c609 h h3 _x1 h5 h9 h1 t)
  exact c2180 h _x9 _x8 h0 h10 _x27 h11
theorem c3360 (_x22 : p 3 7) (_x11 : p 1 5) (_x8 : p 1 2) (_x1 : ¬ p 0 1) (_x9 : p 1 3) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 6 := fun t => c3352 h t _x9 _x25 _x26 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h2 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h3 : ¬ p 4 5 := fun t => c2180 h _x9 _x8 h1 t _x27 _x22
  have h4 : ¬ p 2 6 := fun t => c2368 h _x9 _x8 t _x26 _x27 _x22
  have h5 : ¬ p 2 5 := fun t => c2242 h _x11 _x9 _x22 _x25 h1 t
  exact c711 h h2 _x1 h0 h4 h5 h3
theorem c3361 (_x11 : p 1 5) (_x8 : p 1 2) (_x1 : ¬ p 0 1) (_x9 : p 1 3) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h1 : ¬ p 3 5 := fun t => c2184 h _x9 _x8 h0 _x25 _x27 t
  have h2 : ¬ p 1 6 := fun t => c3352 h t _x9 _x25 _x26 _x27
  have h3 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : ¬ p 1 7 := fun t => c3359 h t _x11 _x8 _x1 _x9 _x25 _x26 _x27
  have h6 : ¬ p 3 7 := fun t => c3360 h t _x11 _x8 _x1 _x9 _x25 _x26 _x27
  have h7 : p 3 6 := Classical.byContradiction (fun t => c1315 h h3 _x1 h5 h6 t h4)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c2563 h h5 h2 h4 t h1 h6)
  exact c2060 h _x9 _x8 h0 h8 _x26 h7
theorem c3362 (_x8 : p 1 2) (_x1 : ¬ p 0 1) (_x9 : p 1 3) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3358 h t _x9 _x25 _x26 _x27)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h2 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : ¬ p 3 5 := fun t => c2184 h _x9 _x8 h1 _x25 _x27 t
  have h5 : ¬ p 0 7 := fun t => c326 h t h0 _x9 _x8 h1 _x25
  have h6 : ¬ p 1 5 := fun t => c3361 h t _x8 _x1 _x9 _x25 _x26 _x27
  have h7 : p 3 6 := Classical.byContradiction (fun t => c1083 h h2 _x1 h6 h4 t h3)
  have h8 : ¬ p 2 3 := fun t => c2584 h h1 t h7 _x26 _x27 _x25
  have h9 : ¬ p 2 7 := fun t => c2376 h _x9 _x8 t _x27 _x26 h7
  exact c509 h h5 _x1 h6 h4 h8 h9
theorem c3363 (_x20 : ¬ p 3 5) (_x11 : ¬ p 1 5) (_x1 : ¬ p 0 1) (_x9 : p 1 3) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c3362 h t _x1 _x9 _x25 _x26 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c3358 h t _x9 _x25 _x26 _x27)
  have h2 : ¬ p 1 6 := fun t => c3352 h t _x9 _x25 _x26 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h4 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h5 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h6 : p 3 6 := Classical.byContradiction (fun t => c1083 h h4 _x1 _x11 _x20 t h5)
  have h7 : ¬ p 2 3 := fun t => c2584 h h3 t h6 _x26 _x27 _x25
  have h8 : ¬ p 1 4 := fun t => c2512 h t _x9 h6 _x26 _x27 _x25
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2045 h h2 h0 h7 _x20 t h5)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c67 h h4 t h7 _x20 _x11 h8)
  exact c1532 h h1 h10 h3 h9 _x26 h6
theorem c3364 (_x11 : ¬ p 1 5) (_x1 : ¬ p 0 1) (_x9 : p 1 3) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c3362 h t _x1 _x9 _x25 _x26 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c3358 h t _x9 _x25 _x26 _x27)
  have h2 : ¬ p 1 6 := fun t => c3352 h t _x9 _x25 _x26 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h4 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h5 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h6 : p 3 5 := Classical.byContradiction (fun t => c3363 h t _x11 _x1 _x9 _x25 _x26 _x27)
  have h7 : ¬ p 0 2 := fun t => c1656 h h1 t h3 _x25 _x27 h6
  have h8 : p 2 5 := Classical.byContradiction (fun t => c743 h h4 h7 t _x11 h2 h5)
  have h9 : ¬ p 0 7 := fun t => c1702 h t h1 h6 h8 h3 _x25
  have h10 : ¬ p 1 7 := fun t => c2230 h t _x9 h6 h8 h3 _x25
  have h11 : p 2 7 := Classical.byContradiction (fun t => c965 h h9 h4 h5 h2 h0 t)
  have h12 : p 2 6 := Classical.byContradiction (fun t => c967 h h9 h4 h5 t h0 h10)
  have h13 : ¬ p 1 4 := fun t => c2232 h t _x9 h6 h8 h11 _x25
  have h14 : ¬ p 3 7 := fun t => c2608 h h12 h3 _x25 t h6 _x26
  have h15 : ¬ p 3 6 := fun t => c2612 h h12 h3 _x25 _x27 h6 t
  exact c1301 h h9 _x1 h13 h5 h15 h14
theorem c3365 (_x20 : p 3 5) (_x1 : ¬ p 0 1) (_x9 : p 1 3) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h1 : ¬ p 1 2 := fun t => c3362 h t _x1 _x9 _x25 _x26 _x27
  have h2 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c3364 h t _x1 _x9 _x25 _x26 _x27)
  have h5 : ¬ p 2 3 := fun t => c2212 h h4 _x9 t h3 _x25 _x27
  have h6 : p 3 6 := Classical.byContradiction (fun t => c123 h h2 _x1 h1 h5 t h0)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c3358 h t _x9 _x25 _x26 _x27)
  have h8 : ¬ p 1 6 := fun t => c3352 h t _x9 _x25 _x26 _x27
  have h9 : ¬ p 0 2 := fun t => c1656 h h7 t h3 _x25 _x27 _x20
  have h10 : ¬ p 2 6 := fun t => c2612 h t h3 _x25 _x27 _x20 h6
  have h11 : p 3 4 := Classical.byContradiction (fun t => c167 h h9 _x1 h8 h0 t h5)
  have h12 : ¬ p 2 7 := fun t => c2594 h t h3 h11 h6 _x26 _x27
  have h13 : ¬ p 1 7 := fun t => c2550 h t h4 _x26 h6 h11 _x25
  exact c931 h h2 _x1 h13 h12 h10 h0
theorem c3366 (_x1 : ¬ p 0 1) (_x9 : p 1 3) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3358 h t _x9 _x25 _x26 _x27)
  have h1 : ¬ p 1 6 := fun t => c3352 h t _x9 _x25 _x26 _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h3 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : ¬ p 1 2 := fun t => c3362 h t _x1 _x9 _x25 _x26 _x27
  have h6 : p 1 5 := Classical.byContradiction (fun t => c3364 h t _x1 _x9 _x25 _x26 _x27)
  have h7 : ¬ p 2 3 := fun t => c2212 h h6 _x9 t h2 _x25 _x27
  have h8 : p 3 6 := Classical.byContradiction (fun t => c123 h h3 _x1 h5 h7 t h4)
  have h9 : ¬ p 3 5 := fun t => c3365 h t _x1 _x9 _x25 _x26 _x27
  have h10 : p 4 5 := Classical.byContradiction (fun t => c2045 h h1 h5 h7 h9 t h4)
  have h11 : ¬ p 0 7 := fun t => c1230 h t h0 _x9 h6 h10 _x25
  have h12 : ¬ p 1 7 := fun t => c2510 h t _x9 h8 _x26 h10 _x25
  have h13 : ¬ p 2 6 := fun t => c2118 h h6 _x9 h8 t h2 h10
  exact c967 h h11 h3 h4 h13 h5 h12
theorem c3367 (_x21 : p 3 6) (_x11 : p 1 5) (_x9 : p 1 3) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c3366 h t _x9 _x25 _x26 _x27)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c3358 h t _x9 _x25 _x26 _x27)
  have h2 : ¬ p 3 4 := fun t => c1212 h h1 h0 _x11 _x27 _x25 t
  have h3 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h4 : ¬ p 2 3 := fun t => c2212 h _x11 _x9 t h3 _x25 _x27
  have h5 : ¬ p 0 2 := fun t => c828 h t h0 _x11 _x27 _x25 h3
  have h6 : ¬ p 1 4 := fun t => c2512 h t _x9 _x21 _x26 _x27 _x25
  have h7 : ¬ p 1 7 := fun t => c1392 h h1 h0 t _x27 _x26 _x21
  have h8 : ¬ p 0 7 := fun t => c1370 h t h0 _x9 _x21 _x26 _x27
  exact c305 h h8 h5 h4 h2 h6 h7
theorem c3368 (_x11 : p 1 5) (_x9 : p 1 3) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c3366 h t _x9 _x25 _x26 _x27)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c3358 h t _x9 _x25 _x26 _x27)
  have h2 : ¬ p 1 6 := fun t => c3352 h t _x9 _x25 _x26 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h4 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h5 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h6 : ¬ p 0 2 := fun t => c828 h t h0 _x11 _x27 _x25 h3
  have h7 : ¬ p 2 3 := fun t => c2212 h _x11 _x9 t h3 _x25 _x27
  have h8 : ¬ p 3 4 := fun t => c1212 h h1 h0 _x11 _x27 _x25 t
  have h9 : ¬ p 3 6 := fun t => c3367 h t _x11 _x9 _x25 _x26 _x27
  have h10 : p 1 4 := Classical.byContradiction (fun t => c187 h h4 h6 h7 h9 h2 t)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c177 h h4 h6 t h2 h9 h8)
  have h12 : ¬ p 2 6 := fun t => c2440 h h10 h11 t _x26 _x27 _x25
  have h13 : ¬ p 0 5 := fun t => c1228 h t h1 _x9 h10 _x25 _x27
  have h14 : p 3 5 := Classical.byContradiction (fun t => c1617 h h13 h4 h5 h12 h7 t)
  exact c1200 h h1 h0 h10 _x25 _x27 h14
theorem c3369 (_x2 : ¬ p 0 2) (_x14 : ¬ p 2 3) (_x21 : ¬ p 3 6) (_x11 : ¬ p 1 5) (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x9 : p 1 3) (_x4 : ¬ p 0 4) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c427 h t _x2 _x14 _x21 _x12 _x11)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c187 h _x4 _x2 _x14 _x21 _x12 t)
  exact c1228 h h0 _x3 _x9 h1 _x25 _x27
theorem c3370 (_x2 : p 0 2) (_x9 : p 1 3) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c3368 h t _x9 _x25 _x26 _x27
  have h1 : p 0 1 := Classical.byContradiction (fun t => c3366 h t _x9 _x25 _x26 _x27)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c3358 h t _x9 _x25 _x26 _x27)
  have h3 : ¬ p 1 6 := fun t => c3352 h t _x9 _x25 _x26 _x27
  have h4 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h5 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h6 : ¬ p 3 5 := fun t => c1656 h h2 _x2 h4 _x25 _x27 t
  have h7 : ¬ p 0 6 := fun t => c1900 h t _x2 h4 _x25 _x27 _x26
  have h8 : ¬ p 1 7 := fun t => c316 h h2 _x2 h4 _x25 t _x9
  have h9 : ¬ p 3 7 := fun t => c264 h _x2 h1 _x9 t _x25 h4
  have h10 : p 3 4 := Classical.byContradiction (fun t => c1153 h h7 h5 t h6 h0 h3)
  have h11 : p 0 5 := Classical.byContradiction (fun t => c1419 h h7 t h6 h9 h8 h3)
  exact c1180 h h11 h1 _x9 h10 _x25 _x27
theorem c3371 (_x21 : ¬ p 3 6) (_x9 : p 1 3) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h1 : ¬ p 1 5 := fun t => c3368 h t _x9 _x25 _x26 _x27
  have h2 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h3 : ¬ p 1 6 := fun t => c3352 h t _x9 _x25 _x26 _x27
  have h4 : ¬ p 0 2 := fun t => c3370 h t _x9 _x25 _x26 _x27
  have h5 : p 2 5 := Classical.byContradiction (fun t => c743 h h2 h4 t h1 h3 h0)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c3366 h t _x9 _x25 _x26 _x27)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c3358 h t _x9 _x25 _x26 _x27)
  have h8 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c3369 h h4 t _x21 h1 h7 h3 _x9 h2 _x25 _x27)
  have h10 : ¬ p 0 7 := fun t => c494 h t h6 _x9 h9 h5 _x27
  have h11 : ¬ p 0 5 := fun t => c1684 h t h7 h9 h8 _x25 _x27
  have h12 : ¬ p 1 7 := fun t => c286 h h7 h6 t _x25 h8 h9
  have h13 : ¬ p 1 4 := fun t => c2216 h t _x9 h9 h5 _x27 _x25
  have h14 : p 2 6 := Classical.byContradiction (fun t => c949 h h10 h4 t h0 h13 h12)
  have h15 : p 3 4 := Classical.byContradiction (fun t => c1155 h h11 h2 t _x21 h3 h1)
  have h16 : p 3 5 := Classical.byContradiction (fun t => c1417 h h10 h11 t _x21 h3 h12)
  have h17 : p 2 7 := Classical.byContradiction (fun t => c953 h h2 h4 t h12 h3 h0)
  exact c2638 h h17 h14 _x26 h16 h15 _x25
theorem c3372 (_x9 : p 1 3) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h1 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h2 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h3 : ¬ p 1 6 := fun t => c3352 h t _x9 _x25 _x26 _x27
  have h4 : p 0 3 := Classical.byContradiction (fun t => c3358 h t _x9 _x25 _x26 _x27)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c3366 h t _x9 _x25 _x26 _x27)
  have h6 : ¬ p 1 5 := fun t => c3368 h t _x9 _x25 _x26 _x27
  have h7 : ¬ p 0 2 := fun t => c3370 h t _x9 _x25 _x26 _x27
  have h8 : p 2 5 := Classical.byContradiction (fun t => c743 h h1 h7 t h6 h3 h2)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c3371 h t _x9 _x25 _x26 _x27)
  have h10 : ¬ p 1 2 := fun t => c368 h h4 h5 t h8 _x26 h9
  have h11 : ¬ p 3 7 := fun t => c2610 h h8 h0 _x25 t h9 _x26
  have h12 : ¬ p 0 7 := fun t => c1370 h t h5 _x9 h9 _x26 _x27
  exact c3345 h h9 h11 h12 h10 _x9 _x25 _x26 _x27
theorem c3373 (_x1 : p 0 1) (_x7 : ¬ p 0 7) (_x8 : ¬ p 1 2) (_x23 : p 4 5) (_x12 : p 1 6) (_x3 : p 0 3) (_x14 : ¬ p 2 3) (_x21 : p 3 6) (_x4 : ¬ p 0 4) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c1384 h _x3 _x1 _x12 _x26 _x27 t
  have h1 : ¬ p 1 4 := fun t => c1076 h _x3 _x1 t _x23 _x26 _x21
  exact c349 h _x7 _x4 h1 _x8 _x14 h0
theorem c3374 (_x2 : ¬ p 0 2) (_x3 : p 0 3) (_x21 : p 3 6) (_x11 : ¬ p 1 5) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h1 : ¬ p 2 3 := fun t => c2584 h h0 t _x21 _x26 _x27 _x25
  have h2 : ¬ p 1 3 := fun t => c3372 h t _x25 _x26 _x27
  have h3 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : p 1 6 := Classical.byContradiction (fun t => c183 h h3 _x2 h1 h2 t h4)
  have h6 : p 4 5 := Classical.byContradiction (fun t => c63 h h3 _x2 h1 h2 _x11 t)
  have h7 : ¬ p 1 2 := fun t => c2428 h h5 t h0 _x25 _x27 _x26
  have h8 : ¬ p 0 7 := fun t => c1982 h t _x3 _x21 _x26 h6 _x25
  have h9 : ¬ p 0 1 := fun t => c3373 h t h8 h7 h6 h5 _x3 h1 _x21 h3 _x26 _x27
  have h10 : p 2 6 := Classical.byContradiction (fun t => c135 h h3 h9 h2 h1 t h4)
  have h11 : ¬ p 1 7 := fun t => c2486 h t h5 h10 h0 h6 _x27
  have h12 : ¬ p 3 5 := fun t => c2612 h h10 h0 _x25 _x27 t _x21
  exact c545 h h8 _x2 h1 h12 _x11 h11
theorem c3375 (_x3 : p 0 3) (_x21 : p 3 6) (_x11 : ¬ p 1 5) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h1 : ¬ p 2 3 := fun t => c2584 h h0 t _x21 _x26 _x27 _x25
  have h2 : ¬ p 1 3 := fun t => c3372 h t _x25 _x26 _x27
  have h3 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : p 0 2 := Classical.byContradiction (fun t => c3374 h t _x3 _x21 _x11 _x25 _x26 _x27)
  have h6 : ¬ p 3 5 := fun t => c1656 h _x3 h5 h0 _x25 _x27 t
  have h7 : ¬ p 0 6 := fun t => c1900 h t h5 h0 _x25 _x27 _x26
  have h8 : ¬ p 4 5 := fun t => c1532 h _x3 h5 h0 t _x26 _x21
  have h9 : ¬ p 2 7 := fun t => c1848 h _x3 h5 t _x27 _x26 _x21
  have h10 : p 1 6 := Classical.byContradiction (fun t => c1159 h h7 h3 h8 h6 h2 t)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c1061 h h7 t h2 h6 h8 h4)
  have h12 : p 2 6 := Classical.byContradiction (fun t => c1615 h h7 h3 h8 h6 h1 t)
  have h13 : p 0 7 := Classical.byContradiction (fun t => c1735 h t h3 h8 h6 h1 h9)
  exact c922 h h13 h11 h10 h12 h0 _x25
theorem c3376 (_x12 : p 1 6) (_x2 : p 0 2) (_x21 : p 3 6) (_x11 : ¬ p 1 5) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h1 : ¬ p 0 3 := fun t => c3375 h t _x21 _x11 _x25 _x26 _x27
  have h2 : ¬ p 1 3 := fun t => c3372 h t _x25 _x26 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h4 : ¬ p 0 6 := fun t => c1900 h t _x2 h3 _x25 _x27 _x26
  have h5 : p 4 5 := Classical.byContradiction (fun t => c1109 h h4 h1 h2 _x11 t h0)
  have h6 : ¬ p 2 3 := fun t => c2584 h h3 t _x21 _x26 _x27 _x25
  have h7 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h8 : ¬ p 1 2 := fun t => c2428 h _x12 t h3 _x25 _x27 _x26
  have h9 : p 2 6 := Classical.byContradiction (fun t => c207 h h7 h1 h2 h8 t h0)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c213 h h4 h1 h6 h8 t h0)
  have h11 : ¬ p 1 7 := fun t => c2486 h t _x12 h9 h3 h5 _x27
  have h12 : ¬ p 0 7 := fun t => c1910 h t _x2 h9 _x26 h5 _x25
  have h13 : ¬ p 2 5 := fun t => c2468 h _x12 h10 _x25 _x27 t h9
  exact c577 h h12 h1 h6 h13 _x11 h11
theorem c3377 (_x2 : p 0 2) (_x21 : p 3 6) (_x11 : ¬ p 1 5) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c3375 h t _x21 _x11 _x25 _x26 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h2 : ¬ p 2 3 := fun t => c2584 h h1 t _x21 _x26 _x27 _x25
  have h3 : ¬ p 1 3 := fun t => c3372 h t _x25 _x26 _x27
  have h4 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h5 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h6 : ¬ p 0 6 := fun t => c1900 h t _x2 h1 _x25 _x27 _x26
  have h7 : p 4 5 := Classical.byContradiction (fun t => c1109 h h6 h0 h3 _x11 t h5)
  have h8 : ¬ p 1 6 := fun t => c3376 h t _x2 _x21 _x11 _x25 _x26 _x27
  have h9 : p 3 5 := Classical.byContradiction (fun t => c1127 h h4 h0 t _x11 h8 h5)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c215 h h4 h0 h2 t h8 h5)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c457 h h6 h0 h2 t _x11 h8)
  have h12 : ¬ p 2 6 := fun t => c2612 h t h1 _x25 _x27 h9 _x21
  have h13 : ¬ p 3 7 := fun t => c2610 h h11 h1 _x25 t _x21 _x26
  have h14 : p 0 1 := Classical.byContradiction (fun t => c135 h h4 t h3 h2 h12 h5)
  have h15 : p 0 7 := Classical.byContradiction (fun t => c1349 h t h4 h5 h8 h3 h13)
  exact c794 h h15 h14 h10 h1 h7 _x27
theorem c3378 (_x21 : p 3 6) (_x11 : ¬ p 1 5) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c3372 h t _x25 _x26 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h2 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : ¬ p 2 3 := fun t => c2584 h h1 t _x21 _x26 _x27 _x25
  have h5 : ¬ p 0 3 := fun t => c3375 h t _x21 _x11 _x25 _x26 _x27
  have h6 : ¬ p 0 2 := fun t => c3377 h t _x21 _x11 _x25 _x26 _x27
  have h7 : p 1 6 := Classical.byContradiction (fun t => c183 h h2 h6 h4 h0 t h3)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c63 h h2 h6 h4 h0 _x11 t)
  have h9 : ¬ p 1 2 := fun t => c2428 h h7 t h1 _x25 _x27 _x26
  have h10 : p 2 6 := Classical.byContradiction (fun t => c207 h h2 h5 h0 h9 t h3)
  have h11 : ¬ p 1 7 := fun t => c2486 h t h7 h10 h1 h8 _x27
  have h12 : ¬ p 3 5 := fun t => c2612 h h10 h1 _x25 _x27 t _x21
  have h13 : ¬ p 3 7 := fun t => c2600 h h10 h1 h8 _x27 t _x21
  have h14 : p 0 7 := Classical.byContradiction (fun t => c545 h t h6 h4 h12 _x11 h11)
  have h15 : p 0 5 := Classical.byContradiction (fun t => c537 h t h6 h9 h11 h13 h12)
  exact c1950 h h14 h15 _x26 h10 h1 _x25
theorem c3379 (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x11 : ¬ p 1 5) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c3372 h t _x25 _x26 _x27
  have h1 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h2 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h3 : ¬ p 3 6 := fun t => c3378 h t _x11 _x25 _x26 _x27
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1163 h t h2 h1 h3 h0 _x11)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c171 h h2 _x2 t h0 h3 h1)
  have h7 : ¬ p 1 6 := fun t => c2428 h t h6 h5 _x25 _x27 _x26
  have h8 : p 2 3 := Classical.byContradiction (fun t => c183 h h2 _x2 t h0 h7 h1)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c1127 h h2 _x3 t _x11 h7 h1)
  have h10 : p 4 5 := Classical.byContradiction (fun t => c1135 h h2 _x3 h3 h7 _x11 t)
  have h11 : ¬ p 0 7 := fun t => c1746 h t h4 h9 h8 h5 _x25
  have h12 : ¬ p 1 7 := fun t => c2166 h t h6 h8 h9 h10 _x25
  exact c1351 h h11 h2 h1 h3 h0 h12
theorem c3380 (_x12 : ¬ p 1 6) (_x3 : ¬ p 0 3) (_x11 : ¬ p 1 5) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c3378 h t _x11 _x25 _x26 _x27
  have h1 : ¬ p 1 3 := fun t => c3372 h t _x25 _x26 _x27
  have h2 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c3379 h t _x3 _x11 _x25 _x26 _x27)
  have h5 : ¬ p 0 6 := fun t => c1900 h t h4 h3 _x25 _x27 _x26
  have h6 : p 4 5 := Classical.byContradiction (fun t => c1157 h h5 h2 t _x11 h1 h0)
  have h7 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1163 h t h2 h7 h0 h1 _x11)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c1127 h h2 _x3 t _x11 _x12 h7)
  have h10 : ¬ p 3 7 := fun t => c1654 h h8 h4 h3 _x25 t h9
  have h11 : p 1 7 := Classical.byContradiction (fun t => c1337 h h2 _x3 h10 t _x12 h7)
  have h12 : p 0 7 := Classical.byContradiction (fun t => c1349 h t h2 h7 _x12 h1 h10)
  have h13 : ¬ p 0 1 := fun t => c840 h h4 t h11 _x27 h6 h3
  have h14 : ¬ p 2 3 := fun t => c1746 h h12 h8 h9 t h3 _x25
  have h15 : ¬ p 2 6 := fun t => c1950 h h12 h8 _x26 t h3 _x25
  exact c135 h h2 h13 h1 h14 h15 h7
theorem c3381 (_x3 : ¬ p 0 3) (_x11 : ¬ p 1 5) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c3372 h t _x25 _x26 _x27
  have h1 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h2 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h3 : ¬ p 3 6 := fun t => c3378 h t _x11 _x25 _x26 _x27
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1163 h t h2 h1 h3 h0 _x11)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c3379 h t _x3 _x11 _x25 _x26 _x27)
  have h7 : ¬ p 0 6 := fun t => c1900 h t h6 h5 _x25 _x27 _x26
  have h8 : p 4 5 := Classical.byContradiction (fun t => c1157 h h7 h2 t _x11 h0 h3)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c3380 h t _x3 _x11 _x25 _x26 _x27)
  have h10 : ¬ p 1 2 := fun t => c2428 h h9 t h5 _x25 _x27 _x26
  have h11 : ¬ p 0 1 := fun t => c720 h h6 t h9 _x26 h8 h5
  have h12 : ¬ p 1 4 := fun t => c736 h h4 h6 h5 t h9 _x26
  have h13 : p 2 6 := Classical.byContradiction (fun t => c207 h h2 _x3 h0 h10 t h1)
  have h14 : p 2 3 := Classical.byContradiction (fun t => c123 h h2 h11 h10 t h3 h1)
  have h15 : ¬ p 3 7 := fun t => c2586 h h13 h14 t _x25 h8 _x26
  have h16 : ¬ p 0 7 := fun t => c1910 h t h6 h13 _x26 h8 _x25
  exact c1365 h h16 h7 h1 h12 h0 h15
theorem c3382 (_x2 : p 0 2) (_x11 : ¬ p 1 5) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3381 h t _x11 _x25 _x26 _x27)
  have h1 : ¬ p 3 6 := fun t => c3378 h t _x11 _x25 _x26 _x27
  have h2 : ¬ p 1 3 := fun t => c3372 h t _x25 _x26 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h4 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h5 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h6 : ¬ p 3 5 := fun t => c1656 h h0 _x2 h3 _x25 _x27 t
  have h7 : ¬ p 0 6 := fun t => c1900 h t _x2 h3 _x25 _x27 _x26
  have h8 : p 0 1 := Classical.byContradiction (fun t => c1083 h h4 t _x11 h6 h1 h5)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c1145 h h7 h4 t _x11 h6 h1)
  have h10 : p 4 5 := Classical.byContradiction (fun t => c1157 h h7 h4 t _x11 h2 h1)
  have h11 : ¬ p 1 6 := fun t => c720 h _x2 h8 t _x26 h10 h3
  have h12 : ¬ p 1 7 := fun t => c840 h _x2 h8 t _x27 h10 h3
  have h13 : ¬ p 2 7 := fun t => c812 h _x2 h8 h9 h10 _x27 t
  have h14 : ¬ p 2 5 := fun t => c816 h _x2 h8 h9 _x25 _x27 t
  exact c2419 h h12 h11 h1 h6 h14 h13
theorem c3383 (_x11 : ¬ p 1 5) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c3372 h t _x25 _x26 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h2 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h3 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h4 : ¬ p 3 6 := fun t => c3378 h t _x11 _x25 _x26 _x27
  have h5 : p 0 5 := Classical.byContradiction (fun t => c1163 h t h2 h3 h4 h0 _x11)
  have h6 : p 0 3 := Classical.byContradiction (fun t => c3381 h t _x11 _x25 _x26 _x27)
  have h7 : ¬ p 2 3 := fun t => c1684 h h5 h6 t h1 _x25 _x27
  have h8 : ¬ p 0 2 := fun t => c3382 h t _x11 _x25 _x26 _x27
  have h9 : p 1 2 := Classical.byContradiction (fun t => c171 h h2 h8 t h0 h4 h3)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c183 h h2 h8 h7 h0 t h3)
  exact c2428 h h10 h9 h1 _x25 _x27 _x26
theorem c3384 (_x12 : p 1 6) (_x2 : ¬ p 0 2) (_x3 : p 0 3) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c3383 h t _x25 _x26 _x27)
  have h1 : ¬ p 1 3 := fun t => c3372 h t _x25 _x26 _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h3 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : ¬ p 1 2 := fun t => c2428 h _x12 t h2 _x25 _x27 _x26
  have h6 : ¬ p 2 6 := fun t => c2484 h _x12 h0 _x27 _x25 h2 t
  have h7 : p 3 6 := Classical.byContradiction (fun t => c171 h h3 _x2 h5 h1 t h4)
  have h8 : ¬ p 2 3 := fun t => c2584 h h2 t h7 _x26 _x27 _x25
  have h9 : ¬ p 3 4 := fun t => c2556 h _x12 h0 _x27 _x25 t h7
  have h10 : ¬ p 0 7 := fun t => c1402 h t _x3 h7 _x12 h0 _x27
  have h11 : p 0 1 := Classical.byContradiction (fun t => c135 h h3 t h1 h8 h6 h4)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c359 h h10 h3 h9 h8 h5 t)
  exact c1392 h _x3 h11 h12 _x27 _x26 h7
theorem c3385 (_x2 : ¬ p 0 2) (_x3 : p 0 3) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c3383 h t _x25 _x26 _x27)
  have h1 : ¬ p 1 3 := fun t => c3372 h t _x25 _x26 _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h3 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : ¬ p 1 6 := fun t => c3384 h t _x2 _x3 _x25 _x26 _x27
  have h6 : p 2 3 := Classical.byContradiction (fun t => c183 h h3 _x2 t h1 h5 h4)
  have h7 : ¬ p 3 6 := fun t => c2584 h h2 h6 t _x26 _x27 _x25
  have h8 : ¬ p 0 5 := fun t => c1684 h t _x3 h6 h2 _x25 _x27
  have h9 : p 1 2 := Classical.byContradiction (fun t => c171 h h3 _x2 t h1 h7 h4)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c1161 h h8 h3 h4 h5 h1 t)
  have h11 : ¬ p 3 7 := fun t => c2182 h h0 h9 h2 _x25 t h10
  have h12 : ¬ p 0 7 := fun t => c574 h t _x3 h6 h9 h0 _x27
  exact c1349 h h12 h3 h4 h5 h1 h11
theorem c3386 (_x3 : p 0 3) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c3383 h t _x25 _x26 _x27)
  have h1 : ¬ p 1 3 := fun t => c3372 h t _x25 _x26 _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h3 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h4 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h5 : p 0 2 := Classical.byContradiction (fun t => c3385 h t _x3 _x25 _x26 _x27)
  have h6 : ¬ p 3 5 := fun t => c1656 h _x3 h5 h2 _x25 _x27 t
  have h7 : ¬ p 0 6 := fun t => c1900 h t h5 h2 _x25 _x27 _x26
  have h8 : ¬ p 0 1 := fun t => c828 h h5 t h0 _x27 _x25 h2
  have h9 : p 4 5 := Classical.byContradiction (fun t => c1061 h h7 h8 h1 h6 t h4)
  have h10 : ¬ p 3 6 := fun t => c1532 h _x3 h5 h2 h9 _x26 t
  have h11 : ¬ p 3 7 := fun t => c1652 h _x3 h5 h2 h9 _x27 t
  have h12 : p 1 7 := Classical.byContradiction (fun t => c1315 h h3 h8 t h11 h10 h4)
  have h13 : ¬ p 2 6 := fun t => c2478 h h12 h0 _x26 t h2 _x25
  have h14 : ¬ p 0 5 := fun t => c860 h t h5 h2 _x25 h12 h0
  have h15 : ¬ p 0 7 := fun t => c858 h t h5 h2 h9 h0 h12
  have h16 : p 1 2 := Classical.byContradiction (fun t => c601 h h15 h8 t h13 h10 h11)
  have h17 : p 1 6 := Classical.byContradiction (fun t => c1161 h h14 h3 h4 t h1 h6)
  exact c2428 h h17 h16 h2 _x25 _x27 _x26
theorem c3387 (_x12 : p 1 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c3386 h t _x25 _x26 _x27
  have h1 : p 1 5 := Classical.byContradiction (fun t => c3383 h t _x25 _x26 _x27)
  have h2 : ¬ p 1 3 := fun t => c3372 h t _x25 _x26 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h4 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h5 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h6 : ¬ p 1 2 := fun t => c2428 h _x12 t h3 _x25 _x27 _x26
  have h7 : ¬ p 2 6 := fun t => c2484 h _x12 h1 _x27 _x25 h3 t
  exact c207 h h4 h0 h2 h6 h7 h5
theorem c3388 (_x8 : ¬ p 1 2) (_x1 : ¬ p 0 1) (_x12 : ¬ p 1 6) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c215 h _x4 _x3 t _x8 _x12 _x24)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c207 h _x4 _x3 _x9 _x8 t _x24)
  have h2 : ¬ p 1 7 := fun t => c2478 h t _x11 _x26 h1 _x15 _x25
  have h3 : p 3 7 := Classical.byContradiction (fun t => c1337 h _x4 _x3 t h2 _x12 _x24)
  have h4 : ¬ p 3 5 := fun t => c2608 h h1 _x15 _x25 h3 t _x26
  have h5 : ¬ p 4 5 := fun t => c2586 h h1 h0 h3 _x25 t _x26
  exact c1099 h _x3 _x1 _x12 _x24 h5 h4
theorem c3389 (_x17 : p 2 6) (_x2 : p 0 2) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h1 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h3 : ¬ p 1 3 := fun t => c3372 h t _x25 _x26 _x27
  have h4 : p 1 5 := Classical.byContradiction (fun t => c3383 h t _x25 _x26 _x27)
  have h5 : ¬ p 0 3 := fun t => c3386 h t _x25 _x26 _x27
  have h6 : ¬ p 1 6 := fun t => c3387 h t _x25 _x26 _x27
  have h7 : ¬ p 0 1 := fun t => c828 h _x2 t h4 _x27 _x25 h2
  have h8 : p 1 2 := Classical.byContradiction (fun t => c3388 h t h7 h6 h5 h4 h3 h2 h1 h0 _x25 _x26)
  have h9 : ¬ p 1 7 := fun t => c2478 h t h4 _x26 _x17 h2 _x25
  have h10 : p 3 7 := Classical.byContradiction (fun t => c1337 h h1 h5 t h9 h6 h0)
  have h11 : ¬ p 3 5 := fun t => c2608 h _x17 h2 _x25 h10 t _x26
  have h12 : ¬ p 3 6 := fun t => c2364 h h4 h8 _x17 t h10 _x27
  have h13 : p 4 5 := Classical.byContradiction (fun t => c1099 h h5 h7 h6 h0 t h11)
  have h14 : p 0 7 := Classical.byContradiction (fun t => c1351 h t h1 h0 h12 h3 h9)
  exact c1910 h h14 _x2 _x17 _x26 h13 _x25
theorem c3390 (_x20 : ¬ p 3 5) (_x14 : p 2 3) (_x8 : p 1 2) (_x1 : ¬ p 0 1) (_x2 : p 0 2) (_x12 : ¬ p 1 6) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c1099 h _x3 _x1 _x12 _x24 t _x20)
  have h1 : p 0 5 := Classical.byContradiction (fun t => c1161 h t _x4 _x24 _x12 _x9 _x20)
  have h2 : ¬ p 3 7 := fun t => c2170 h _x11 _x8 _x14 t _x25 h0
  have h3 : ¬ p 1 7 := fun t => c860 h h1 _x2 _x15 _x25 t _x11
  exact c1337 h _x4 _x3 h2 h3 _x12 _x24
theorem c3391 (_x14 : p 2 3) (_x8 : p 1 2) (_x25 : p 4 7) (_x1 : ¬ p 0 1) (_x2 : p 0 2) (_x12 : ¬ p 1 6) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c3390 h t _x14 _x8 _x1 _x2 _x12 _x3 _x11 _x9 _x15 _x4 _x24 _x25)
  have h1 : ¬ p 1 7 := fun t => c2274 h t _x11 h0 _x14 _x15 _x25
  have h2 : ¬ p 3 7 := fun t => c2182 h _x11 _x8 _x15 _x25 t h0
  exact c1337 h _x4 _x3 h2 h1 _x12 _x24
theorem c3392 (_x2 : p 0 2) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 6 := fun t => c3387 h t _x25 _x26 _x27
  have h1 : ¬ p 0 3 := fun t => c3386 h t _x25 _x26 _x27
  have h2 : p 1 5 := Classical.byContradiction (fun t => c3383 h t _x25 _x26 _x27)
  have h3 : ¬ p 1 3 := fun t => c3372 h t _x25 _x26 _x27
  have h4 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h5 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h6 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h7 : ¬ p 0 1 := fun t => c828 h _x2 t h2 _x27 _x25 h4
  have h8 : p 1 2 := Classical.byContradiction (fun t => c3388 h t h7 h0 h1 h2 h3 h4 h5 h6 _x25 _x26)
  have h9 : ¬ p 2 6 := fun t => c3389 h t _x2 _x25 _x26 _x27
  have h10 : p 2 3 := Classical.byContradiction (fun t => c135 h h5 h7 h3 t h9 h6)
  exact c3391 h h10 h8 _x25 h7 _x2 h0 h1 h2 h3 h4 h5 h6
theorem c3393 (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3041 h t _x25 _x27 _x26
  have h1 : ¬ p 0 4 := fun t => c3227 h t _x25 _x26 _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c3344 h t _x25 _x26 _x27)
  have h3 : ¬ p 1 3 := fun t => c3372 h t _x25 _x26 _x27
  have h4 : p 1 5 := Classical.byContradiction (fun t => c3383 h t _x25 _x26 _x27)
  have h5 : ¬ p 0 3 := fun t => c3386 h t _x25 _x26 _x27
  have h6 : ¬ p 1 6 := fun t => c3387 h t _x25 _x26 _x27
  have h7 : ¬ p 0 2 := fun t => c3392 h t _x25 _x26 _x27
  have h8 : p 2 3 := Classical.byContradiction (fun t => c183 h h1 h7 t h3 h6 h0)
  have h9 : ¬ p 3 6 := fun t => c2584 h h2 h8 t _x26 _x27 _x25
  have h10 : p 1 2 := Classical.byContradiction (fun t => c171 h h1 h7 t h3 h9 h0)
  have h11 : ¬ p 3 4 := fun t => c2164 h h4 h10 h8 t _x25 _x27
  have h12 : p 2 6 := Classical.byContradiction (fun t => c197 h h1 h7 t h6 h3 h11)
  have h13 : ¬ p 1 7 := fun t => c2478 h t h4 _x26 h12 h2 _x25
  have h14 : p 3 7 := Classical.byContradiction (fun t => c1337 h h1 h5 t h13 h6 h0)
  have h15 : p 2 7 := Classical.byContradiction (fun t => c953 h h1 h7 t h13 h6 h0)
  have h16 : p 0 7 := Classical.byContradiction (fun t => c1351 h t h1 h0 h9 h3 h13)
  have h17 : ¬ p 3 5 := fun t => c2608 h h12 h2 _x25 h14 t _x26
  have h18 : ¬ p 4 5 := fun t => c2170 h h4 h10 h8 h14 _x25 t
  have h19 : ¬ p 0 1 := fun t => c990 h h16 t h4 _x26 h12 h15
  exact c1099 h h5 h19 h6 h0 h18 h17
theorem c3394 (_x1 : ¬ p 0 1) (_x2 : ¬ p 0 2) (_x8 : p 1 2) (_x24 : ¬ p 4 6) (_x15 : p 2 4) (_x12 : ¬ p 1 6) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c183 h _x4 _x2 t _x9 _x12 _x24)
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 3 7 := Classical.byContradiction (fun t => c1311 h _x3 _x1 _x12 _x24 h1 t)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c927 h _x2 _x1 _x12 _x24 h1 t)
  have h4 : ¬ p 3 4 := fun t => c2176 h _x11 _x8 _x15 t h2 _x27
  have h5 : ¬ p 3 6 := fun t => c2372 h _x11 _x8 h3 h2 t _x26
  have h6 : p 2 6 := Classical.byContradiction (fun t => c197 h _x4 _x2 t _x12 _x9 h4)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c1331 h _x4 _x3 h5 _x12 t h1)
  exact c2406 h h7 _x11 _x26 h6 h0 h2
theorem c3395 (_x2 : ¬ p 0 2) (_x8 : p 1 2) (_x24 : ¬ p 4 6) (_x15 : p 2 4) (_x12 : ¬ p 1 6) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1321 h t _x3 _x9 _x12 _x24 h0)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c183 h _x4 _x2 t _x9 _x12 _x24)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c3394 h t _x2 _x8 _x24 _x15 _x12 _x4 _x3 _x11 _x9 _x26 _x27)
  have h4 : ¬ p 3 5 := fun t => c482 h h1 h3 _x8 h2 t _x27
  have h5 : ¬ p 4 5 := fun t => c794 h h1 h3 _x8 _x15 t _x27
  have h6 : ¬ p 2 6 := fun t => c986 h h1 h3 _x8 t _x26 _x27
  exact c1555 h _x3 _x2 h6 _x24 h5 h4
theorem c3396 (_x1 : p 0 1) (_x8 : p 1 2) (_x24 : ¬ p 4 6) (_x15 : p 2 4) (_x12 : ¬ p 1 6) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1321 h t _x3 _x9 _x12 _x24 h0)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c3395 h t _x8 _x24 _x15 _x12 _x4 _x3 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 1 4 := fun t => c854 h h1 h2 _x15 t _x11 _x27
  have h4 : ¬ p 4 5 := fun t => c794 h h1 _x1 _x8 _x15 t _x27
  have h5 : ¬ p 2 6 := fun t => c986 h h1 _x1 _x8 t _x26 _x27
  have h6 : p 0 5 := Classical.byContradiction (fun t => c1113 h t _x3 _x9 _x12 _x24 h4)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c219 h _x4 _x3 t h5 _x12 h3)
  have h8 : ¬ p 3 7 := fun t => c590 h h1 h6 _x11 _x8 h7 t
  have h9 : ¬ p 3 6 := fun t => c364 h h6 _x1 _x8 h7 t _x26
  have h10 : p 1 7 := Classical.byContradiction (fun t => c1337 h _x4 _x3 h8 t _x12 _x24)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c1355 h t _x4 h0 h8 _x9 _x12)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c2619 h h5 t h4 h0 h8 h9)
  exact c1056 h h1 h11 _x26 h12 _x8 h10
theorem c3397 (_x8 : p 1 2) (_x24 : ¬ p 4 6) (_x15 : p 2 4) (_x12 : ¬ p 1 6) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1321 h t _x3 _x9 _x12 _x24 h0)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c3395 h t _x8 _x24 _x15 _x12 _x4 _x3 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 0 1 := fun t => c3396 h t _x8 _x24 _x15 _x12 _x4 _x3 _x11 _x9 _x26 _x27
  have h4 : p 3 7 := Classical.byContradiction (fun t => c1311 h _x3 h3 _x12 _x24 h0 t)
  have h5 : ¬ p 3 5 := fun t => c534 h h1 h2 _x8 _x11 t h4
  have h6 : p 4 5 := Classical.byContradiction (fun t => c1099 h _x3 h3 _x12 _x24 t h5)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c1161 h t _x4 _x24 _x12 _x9 h5)
  have h8 : ¬ p 1 7 := fun t => c912 h h1 h7 h6 _x15 _x8 t
  have h9 : ¬ p 2 3 := fun t => c1750 h h1 h7 h6 _x15 t h4
  have h10 : p 3 6 := Classical.byContradiction (fun t => c1331 h _x4 _x3 t _x12 h8 h0)
  have h11 : p 2 6 := Classical.byContradiction (fun t => c135 h _x4 h3 _x9 h9 t _x24)
  exact c2364 h _x11 _x8 h11 h10 h4 _x27
theorem c3398 (_x24 : ¬ p 4 6) (_x15 : p 2 4) (_x12 : ¬ p 1 6) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1321 h t _x3 _x9 _x12 _x24 h0)
  have h2 : ¬ p 1 2 := fun t => c3397 h t _x24 _x15 _x12 _x4 _x3 _x11 _x9 _x26 _x27
  have h3 : p 2 7 := Classical.byContradiction (fun t => c327 h _x4 _x3 _x9 h2 t h0)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c215 h _x4 _x3 t h2 _x12 _x24)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c207 h _x4 _x3 _x9 h2 t _x24)
  have h6 : ¬ p 0 1 := fun t => c990 h h1 t _x11 _x26 h5 h3
  have h7 : p 3 7 := Classical.byContradiction (fun t => c1311 h _x3 h6 _x12 _x24 h0 t)
  have h8 : ¬ p 3 4 := fun t => c2596 h h5 _x15 t h7 _x27 _x26
  have h9 : ¬ p 1 7 := fun t => c2406 h t _x11 _x26 h5 h4 h7
  have h10 : p 0 2 := Classical.byContradiction (fun t => c179 h _x3 t h2 _x12 _x24 h8)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c1331 h _x4 _x3 t _x12 h9 h0)
  exact c1826 h h1 h10 h4 h11 _x26 _x27
theorem c3399 (_x8 : ¬ p 1 2) (_x15 : p 2 4) (_x12 : ¬ p 1 6) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c3398 h t _x15 _x12 _x4 _x3 _x11 _x9 _x26 _x27)
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 2 7 := Classical.byContradiction (fun t => c327 h _x4 _x3 _x9 _x8 t h1)
  have h3 : ¬ p 1 7 := fun t => c2480 h t _x11 _x26 h0 _x15 h2
  have h4 : p 2 3 := Classical.byContradiction (fun t => c335 h _x4 _x3 t _x8 h3 h1)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c1331 h _x4 _x3 t _x12 h3 h1)
  have h6 : ¬ p 3 7 := fun t => c2592 h _x15 h4 t _x27 _x26 h0
  have h7 : ¬ p 4 5 := fun t => c2578 h h2 h4 h5 h0 t _x27
  have h8 : ¬ p 3 5 := fun t => c2602 h h2 _x15 h0 h5 t _x27
  have h9 : ¬ p 1 4 := fun t => c2128 h _x11 t _x15 h4 h5 _x26
  have h10 : p 0 5 := Classical.byContradiction (fun t => c1267 h t _x4 h9 h3 h6 h8)
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1279 h t _x4 h7 h8 _x9 h3)
  exact c1952 h h11 h10 _x26 h0 _x15 h2
theorem c3400 (_x15 : p 2 4) (_x12 : ¬ p 1 6) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 4 6 := Classical.byContradiction (fun t => c3398 h t _x15 _x12 _x4 _x3 _x11 _x9 _x26 _x27)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c3399 h t _x15 _x12 _x4 _x3 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 1 7 := fun t => c2426 h t h2 _x15 h1 _x26 _x27
  have h4 : p 3 6 := Classical.byContradiction (fun t => c1331 h _x4 _x3 t _x12 h3 h0)
  have h5 : ¬ p 3 5 := fun t => c2062 h _x11 h2 _x15 h1 h4 t
  have h6 : ¬ p 3 4 := fun t => c2056 h _x11 h2 _x15 t h4 _x26
  have h7 : p 0 5 := Classical.byContradiction (fun t => c1281 h t _x4 h0 h3 _x9 h5)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1327 h t _x3 h6 h0 h3 _x12)
  exact c782 h h8 h7 _x11 h2 _x15 h1
theorem c3401 (_x13 : ¬ p 1 7) (_x8 : p 1 2) (_x24 : p 4 6) (_x12 : ¬ p 1 6) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c3400 h t _x12 _x4 _x3 _x11 _x9 _x26 _x27
  have h1 : p 2 6 := Classical.byContradiction (fun t => c211 h _x4 _x3 _x9 _x12 t h0)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 3 6 := Classical.byContradiction (fun t => c1331 h _x4 _x3 t _x12 _x13 h2)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c331 h _x4 _x3 _x9 _x13 t h0)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c315 h _x3 t h0 h2 _x13 _x9)
  have h6 : ¬ p 3 7 := fun t => c2364 h _x11 _x8 h1 h3 t _x27
  have h7 : p 0 6 := Classical.byContradiction (fun t => c1355 h t _x4 h2 h6 _x9 _x12)
  have h8 : ¬ p 0 1 := fun t => c992 h h7 t _x11 _x27 h4 h1
  have h9 : ¬ p 3 5 := fun t => c414 h h7 h5 _x8 _x11 t h3
  have h10 : ¬ p 0 7 := fun t => c1054 h t h7 _x26 _x11 _x8 h4
  have h11 : ¬ p 4 5 := fun t => c1918 h h7 h5 h4 _x27 t _x24
  exact c1181 h h10 h8 _x9 h9 h11 h2
theorem c3402 (_x21 : p 3 6) (_x23 : ¬ p 4 5) (_x13 : p 1 7) (_x8 : p 1 2) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x4 : ¬ p 0 4) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 2 3 := fun t => c2354 h _x13 _x8 t _x21 _x26 _x27
  have h2 : ¬ p 3 5 := fun t => c2362 h _x13 _x8 _x17 _x21 t _x27
  have h3 : p 0 6 := Classical.byContradiction (fun t => c235 h t _x4 _x15 h1 _x9 _x12)
  have h4 : ¬ p 0 2 := fun t => c1012 h h3 t _x8 _x13 _x27 _x26
  have h5 : ¬ p 0 7 := fun t => c1050 h t h3 _x17 _x8 _x11 _x27
  exact c1637 h h5 h4 h1 h2 _x23 h0
theorem c3403 (_x20 : ¬ p 3 5) (_x21 : ¬ p 3 6) (_x23 : ¬ p 4 5) (_x13 : p 1 7) (_x8 : p 1 2) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c211 h _x4 _x3 _x9 _x12 t _x15)
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 0 1 := Classical.byContradiction (fun t => c1095 h _x4 t _x12 _x21 _x20 _x23)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c1159 h t _x4 _x23 _x20 _x9 _x12)
  have h4 : ¬ p 0 7 := fun t => c986 h t h2 _x8 h0 _x26 _x27
  have h5 : ¬ p 2 5 := fun t => c1006 h h3 h2 _x13 _x27 t h0
  exact c1701 h h4 _x3 _x20 h5 _x15 h1
theorem c3404 (_x8 : p 1 2) (_x24 : p 4 6) (_x12 : ¬ p 1 6) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c3400 h t _x12 _x4 _x3 _x11 _x9 _x26 _x27
  have h1 : p 2 6 := Classical.byContradiction (fun t => c211 h _x4 _x3 _x9 _x12 t h0)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 1 7 := Classical.byContradiction (fun t => c3401 h t _x8 _x24 _x12 _x4 _x3 _x11 _x9 _x26 _x27)
  have h4 : ¬ p 4 5 := fun t => c2434 h h3 _x8 h1 _x24 t _x27
  have h5 : ¬ p 3 6 := fun t => c3402 h t h4 h3 _x8 h1 h0 _x12 _x4 _x11 _x9 _x26 _x27
  have h6 : p 3 5 := Classical.byContradiction (fun t => c3403 h t h5 h4 h3 _x8 h0 _x12 _x4 _x3 _x9 _x26 _x27)
  have h7 : ¬ p 3 4 := fun t => c2082 h _x11 _x8 h1 _x24 t h6
  have h8 : ¬ p 3 7 := fun t => c2366 h h3 _x8 h1 _x26 h6 t
  have h9 : p 0 6 := Classical.byContradiction (fun t => c1355 h t _x4 h2 h8 _x9 _x12)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c1307 h _x4 t _x12 h5 h8 h2)
  have h11 : ¬ p 0 2 := fun t => c1012 h h9 t _x8 h3 _x27 _x26
  have h12 : ¬ p 0 5 := fun t => c1042 h h9 t _x27 h3 _x8 h1
  have h13 : ¬ p 2 7 := fun t => c992 h h9 h10 _x11 _x27 t h1
  exact c1669 h h12 h11 h13 h8 h7 h4
theorem c3405 (_x13 : p 1 7) (_x1 : ¬ p 0 1) (_x21 : p 3 6) (_x18 : p 2 7) (_x8 : ¬ p 1 2) (_x24 : p 4 6) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) : False := by
  have h0 : ¬ p 4 5 := fun t => c2474 h _x13 _x11 t _x24 _x17 _x18
  have h1 : ¬ p 3 5 := fun t => c2402 h _x13 _x11 t _x21 _x17 _x18
  exact c7 h _x3 _x1 _x8 _x15 h0 h1
theorem c3406 (_x24 : p 4 6) (_x12 : ¬ p 1 6) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c3400 h t _x12 _x4 _x3 _x11 _x9 _x26 _x27
  have h1 : p 2 6 := Classical.byContradiction (fun t => c211 h _x4 _x3 _x9 _x12 t h0)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 1 2 := fun t => c3404 h t _x24 _x12 _x4 _x3 _x11 _x9 _x26 _x27
  have h4 : p 2 7 := Classical.byContradiction (fun t => c327 h _x4 _x3 _x9 h3 t h2)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c225 h _x4 _x3 t _x12 h3 h0)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c325 h t _x3 _x9 h3 h0 h2)
  have h7 : ¬ p 0 1 := fun t => c990 h h6 t _x11 _x26 h1 h4
  have h8 : ¬ p 1 7 := fun t => c3405 h t h7 h5 h4 h3 _x24 h1 h0 _x3 _x11
  have h9 : p 2 3 := Classical.byContradiction (fun t => c335 h _x4 _x3 t h3 h8 h2)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c315 h _x3 t h0 h2 h8 _x9)
  exact c1826 h h6 h10 h9 h5 _x26 _x27
theorem c3407 (_x12 : ¬ p 1 6) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 2 4 := fun t => c3400 h t _x12 _x4 _x3 _x11 _x9 _x26 _x27
  have h2 : p 2 6 := Classical.byContradiction (fun t => c211 h _x4 _x3 _x9 _x12 t h1)
  have h3 : ¬ p 4 6 := fun t => c3406 h t _x12 _x4 _x3 _x11 _x9 _x26 _x27
  have h4 : p 0 7 := Classical.byContradiction (fun t => c1321 h t _x3 _x9 _x12 h3 h0)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c195 h _x3 t h1 h3 _x12 _x9)
  have h6 : ¬ p 1 7 := fun t => c1022 h h4 h5 h2 _x26 _x11 t
  have h7 : p 3 6 := Classical.byContradiction (fun t => c1331 h _x4 _x3 t _x12 h6 h0)
  have h8 : p 3 7 := Classical.byContradiction (fun t => c1337 h _x4 _x3 t h6 _x12 h3)
  have h9 : ¬ p 2 3 := fun t => c1826 h h4 h5 t h7 _x26 _x27
  have h10 : ¬ p 1 2 := fun t => c2364 h _x11 t h2 h7 h8 _x27
  exact c335 h _x4 _x3 h9 h10 h6 h0
theorem c3408 (_x8 : ¬ p 1 2) (_x24 : ¬ p 4 6) (_x15 : ¬ p 2 4) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c3407 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 2 7 := Classical.byContradiction (fun t => c327 h _x4 _x3 _x9 _x8 t h1)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c207 h _x4 _x3 _x9 _x8 t _x24)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c325 h t _x3 _x9 _x8 _x15 h1)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c205 h t _x3 _x9 _x8 _x15 _x24)
  have h6 : ¬ p 0 1 := fun t => c990 h h4 t _x11 _x26 h3 h2
  have h7 : ¬ p 0 5 := fun t => c1030 h h4 t _x11 h0 h3 h2
  have h8 : ¬ p 2 5 := fun t => c1048 h h4 h5 h0 _x11 t h2
  have h9 : p 3 6 := Classical.byContradiction (fun t => c127 h _x3 h6 _x8 _x15 _x24 t)
  have h10 : p 3 7 := Classical.byContradiction (fun t => c247 h _x3 h6 _x8 _x15 h1 t)
  have h11 : p 4 5 := Classical.byContradiction (fun t => c85 h h7 _x3 _x9 _x8 _x15 t)
  have h12 : p 1 4 := Classical.byContradiction (fun t => c89 h h7 _x3 _x9 t _x15 h8)
  exact c2528 h h0 h12 h11 _x27 h10 h9
theorem c3409 (_x7 : p 0 7) (_x22 : ¬ p 3 7) (_x17 : p 2 6) (_x8 : p 1 2) (_x15 : ¬ p 2 4) (_x12 : p 1 6) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 0 2 := fun t => c1010 h _x7 t _x8 _x12 _x26 _x27
  have h2 : ¬ p 0 1 := fun t => c986 h _x7 t _x8 _x17 _x26 _x27
  exact c263 h h1 h2 _x9 _x22 h0 _x15
theorem c3410 (_x1 : ¬ p 0 1) (_x7 : ¬ p 0 7) (_x22 : ¬ p 3 7) (_x21 : p 3 6) (_x15 : ¬ p 2 4) (_x12 : p 1 6) (_x4 : ¬ p 0 4) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c253 h _x7 _x1 _x9 t _x15 _x25)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c261 h _x4 _x1 _x9 _x22 t _x15)
  exact c2410 h _x12 _x11 _x27 h1 h0 _x21
theorem c3411 (_x18 : p 2 7) (_x1 : p 0 1) (_x22 : ¬ p 3 7) (_x17 : p 2 6) (_x21 : p 3 6) (_x8 : p 1 2) (_x15 : ¬ p 2 4) (_x12 : p 1 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 3 5 := fun t => c2374 h _x12 _x8 _x18 _x27 t _x21
  have h2 : ¬ p 0 2 := fun t => c1000 h t _x1 _x12 _x26 _x27 _x18
  have h3 : ¬ p 0 5 := fun t => c996 h t _x1 _x12 _x17 _x18 _x27
  exact c1653 h h3 h2 _x15 h0 _x22 h1
theorem c3412 (_x17 : p 2 6) (_x21 : p 3 6) (_x24 : ¬ p 4 6) (_x15 : ¬ p 2 4) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c3408 h t _x24 _x15 _x4 _x3 _x11 _x9 _x26 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c3407 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 3 7 := fun t => c2364 h _x11 h0 _x17 _x21 t _x27
  have h4 : ¬ p 0 7 := fun t => c3409 h t h3 _x17 h0 _x15 h1 _x9 _x26 _x27
  have h5 : p 0 1 := Classical.byContradiction (fun t => c3410 h t h4 h3 _x21 _x15 h1 _x4 _x11 _x9 h2 _x27)
  have h6 : ¬ p 2 7 := fun t => c3411 h t h5 h3 _x17 _x21 h0 _x15 h1 _x26 _x27
  have h7 : p 1 7 := Classical.byContradiction (fun t => c331 h _x4 _x3 _x9 t h6 _x15)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1791 h t _x3 h3 h6 _x15 _x24)
  have h9 : ¬ p 2 3 := fun t => c2354 h h7 h0 t _x21 _x26 _x27
  have h10 : ¬ p 0 5 := fun t => c1042 h h8 t _x27 h7 h0 _x17
  have h11 : ¬ p 2 5 := fun t => c1006 h h8 h5 h7 _x27 t _x17
  exact c1739 h h10 _x4 h2 h3 h9 h11
theorem c3413 (_x14 : p 2 3) (_x17 : ¬ p 2 6) (_x21 : p 3 6) (_x8 : p 1 2) (_x24 : ¬ p 4 6) (_x12 : p 1 6) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c2356 h _x12 _x8 _x14 t _x27 _x26
  have h1 : ¬ p 2 7 := fun t => c2410 h _x12 _x11 _x27 t _x14 _x21
  exact c1793 h _x4 _x3 h0 h1 _x17 _x24
theorem c3414 (_x21 : p 3 6) (_x24 : ¬ p 4 6) (_x15 : ¬ p 2 4) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c3408 h t _x24 _x15 _x4 _x3 _x11 _x9 _x26 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c3407 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 2 6 := fun t => c3412 h t _x21 _x24 _x15 _x4 _x3 _x11 _x9 _x26 _x27
  have h4 : ¬ p 2 3 := fun t => c3413 h t h3 _x21 h0 _x24 h1 _x4 _x3 _x11 _x26 _x27
  have h5 : p 0 1 := Classical.byContradiction (fun t => c135 h _x4 t _x9 h4 h3 _x24)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1777 h t _x3 h4 h3 _x24 h2)
  have h7 : ¬ p 3 7 := fun t => c1374 h h6 h5 _x11 _x26 _x21 t
  have h8 : ¬ p 0 2 := fun t => c1010 h h6 t h0 h1 _x26 _x27
  exact c1767 h _x3 h8 h3 _x24 h2 h7
end A5.SixCert
