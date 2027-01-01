import A5Cert19
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c4015 (_x17 : p 2 6) (_x19 : p 3 4) (_x15 : p 2 4) (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 6 := fun t => c200 h _x3 _x2 _x17 t _x10 _x19
  have h1 : ¬ p 1 2 := fun t => c222 h _x6 _x3 _x19 _x10 t _x17
  have h2 : ¬ p 3 5 := fun t => c1628 h _x6 _x5 t _x19 _x15 _x17
  have h3 : p 0 1 := Classical.byContradiction (fun t => c1381 h _x7 t h0 _x26 h2 _x22)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c2369 h h0 h1 t _x22 h2 _x26)
  have h5 : ¬ p 1 7 := fun t => c280 h _x3 h3 t h4 _x15 _x19
  have h6 : ¬ p 3 6 := fun t => c148 h _x3 h3 _x10 _x15 _x17 t
  have h7 : ¬ p 2 3 := fun t => c150 h _x6 h3 _x10 _x19 t _x17
  have h8 : ¬ p 5 7 := fun t => c1696 h _x5 _x3 _x19 _x15 h4 t
  exact c2353 h h5 h1 h7 h6 _x26 h8
theorem c4016 (_x27 : p 5 7) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x15 : p 2 4) (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c856 h _x5 _x2 _x15 _x10 t _x27
  have h1 : ¬ p 2 7 := fun t => c1696 h _x5 _x3 _x19 _x15 t _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c4002 h t h1 _x17 h0 _x15 _x22 _x10 _x26 _x3 _x2)
  have h3 : ¬ p 1 6 := fun t => c194 h _x6 _x2 _x15 _x19 h2 t
  have h4 : ¬ p 3 5 := fun t => c70 h _x5 _x2 _x15 _x10 h2 t
  have h5 : ¬ p 1 5 := fun t => c74 h _x5 _x2 _x15 _x19 h2 t
  exact c2403 h h3 h5 h4 _x22 h1 _x17
theorem c4017 (_x9 : ¬ p 1 3) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c2367 h _x9 t _x17 _x26 _x27 _x22)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2395 h _x12 _x9 _x22 _x27 t _x17)
  exact c102 h _x5 _x3 _x19 _x10 h0 h1
theorem c4018 (_x19 : p 3 4) (_x15 : p 2 4) (_x2 : p 0 2) (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 2 6 := fun t => c4015 h t _x19 _x15 _x22 _x10 _x26 _x7 _x6 _x5 _x3 _x2
  have h1 : ¬ p 5 7 := fun t => c4016 h t h0 _x19 _x15 _x22 _x10 _x26 _x6 _x5 _x3 _x2
  have h2 : ¬ p 1 6 := fun t => c3945 h t h0 h1 _x19 _x15 _x22 _x26 _x6 _x3 _x2
  have h3 : p 1 3 := Classical.byContradiction (fun t => c4017 h t h2 h1 h0 _x19 _x22 _x10 _x26 _x5 _x3)
  have h4 : ¬ p 3 6 := fun t => c190 h _x6 _x2 _x15 _x10 h3 t
  have h5 : ¬ p 3 5 := fun t => c70 h _x5 _x2 _x15 _x10 h3 t
  have h6 : ¬ p 2 5 := fun t => c90 h _x5 _x3 h3 _x10 _x15 t
  have h7 : ¬ p 1 5 := fun t => c74 h _x5 _x2 _x15 _x19 h3 t
  have h8 : p 0 1 := Classical.byContradiction (fun t => c1377 h _x7 t h2 h4 h5 h1)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c2397 h t h7 h6 h0 h4 _x22)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c2403 h h2 h7 h5 _x22 t h0)
  exact c280 h _x3 h8 h9 h10 _x15 _x19
theorem c4019 (_x22 : ¬ p 3 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c3981 h t _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h2 : ¬ p 0 7 := fun t => c3836 h t _x6 _x2 _x3 _x4 _x5
  have h3 : p 2 4 := Classical.byContradiction (fun t => c3999 h t _x22 _x6 _x5 _x4 _x3 _x2)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c4014 h t _x22 _x6 _x5 _x4 _x3 _x2)
  exact c4018 h h4 h3 _x2 _x22 h0 h1 h2 _x6 _x5 _x3
theorem c4020 (_x27 : p 5 7) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c4019 h t _x6 _x5 _x4 _x3 _x2)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c3981 h t _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h3 : ¬ p 1 3 := fun t => c1264 h _x5 _x4 h1 t h0 _x27
  have h4 : ¬ p 1 5 := fun t => c1260 h _x4 _x3 h0 _x27 t h1
  have h5 : ¬ p 3 6 := fun t => c1836 h _x5 _x2 _x17 t h0 _x27
  have h6 : ¬ p 2 5 := fun t => c1868 h _x6 _x3 h0 _x27 t _x17
  have h7 : p 1 2 := Classical.byContradiction (fun t => c2055 h h4 t _x15 _x19 h5 h2)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c2101 h t h3 _x19 _x15 h6 h2)
  have h9 : ¬ p 2 7 := fun t => c348 h _x4 _x3 h0 t h7 h1
  exact c3983 h h8 h3 h9 _x17 _x27 _x19 h1 _x5 _x4 _x2
theorem c4021 (_x18 : p 2 7) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c4020 h t _x17 _x15 _x19 _x6 _x5 _x4 _x3 _x2
  have h1 : p 3 7 := Classical.byContradiction (fun t => c4019 h t _x6 _x5 _x4 _x3 _x2)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c3981 h t _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h4 : ¬ p 1 3 := fun t => c322 h _x4 _x2 _x18 h1 t h2
  exact c3811 h _x18 _x17 h3 h0 _x15 h1 _x19 h4 _x6 _x5 _x4 _x3
theorem c4022 (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c4019 h t _x6 _x5 _x4 _x3 _x2)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c3981 h t _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h3 : ¬ p 5 7 := fun t => c4020 h t _x17 _x15 _x19 _x6 _x5 _x4 _x3 _x2
  have h4 : ¬ p 2 7 := fun t => c4021 h t _x17 _x15 _x19 _x6 _x5 _x4 _x3 _x2
  have h5 : p 3 6 := Classical.byContradiction (fun t => c2593 h h4 _x15 _x19 t h2 h3)
  have h6 : ¬ p 1 3 := fun t => c202 h _x4 _x2 _x17 h5 t h1
  have h7 : ¬ p 1 7 := fun t => c1344 h _x6 _x4 h1 t h0 h5
  have h8 : p 1 5 := Classical.byContradiction (fun t => c3953 h h6 t _x17 h3 _x19 _x15 h0 h2 _x6 _x5 _x4 _x3)
  have h9 : p 4 6 := Classical.byContradiction (fun t => c2497 h h7 h6 _x19 t h2 h3)
  exact c754 h _x5 _x2 _x17 h9 h1 h8
theorem c4023 (_x27 : p 5 7) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x22 : p 3 7) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 1 3 := fun t => c1264 h _x5 _x4 _x10 t _x22 _x27
  have h1 : ¬ p 1 5 := fun t => c1260 h _x4 _x3 _x22 _x27 t _x10
  exact c2103 h h1 h0 _x19 _x15 _x17 _x26
theorem c4024 (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h1 : p 1 4 := Classical.byContradiction (fun t => c3981 h t _x6 _x5 _x4 _x3 _x2)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c4019 h t _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 2 6 := fun t => c4022 h t _x15 _x19 _x6 _x5 _x4 _x3 _x2
  have h4 : ¬ p 5 7 := fun t => c4023 h t h3 _x15 _x19 h2 h1 h0 _x5 _x4 _x3
  have h5 : p 1 5 := Classical.byContradiction (fun t => c2103 h t _x9 _x19 _x15 h3 h0)
  have h6 : ¬ p 4 7 := fun t => c1258 h _x5 _x3 h2 t h1 h5
  have h7 : p 2 3 := Classical.byContradiction (fun t => c2571 h h3 t _x19 h6 h4 h0)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c2499 h t _x9 _x19 h6 h4 h0)
  have h9 : ¬ p 1 7 := fun t => c308 h _x4 _x2 h7 h2 t h1
  have h10 : ¬ p 3 6 := fun t => c428 h _x5 _x2 h7 t h8 h5
  exact c2313 h h9 _x9 h10 h3 _x15 h6
theorem c4025 (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c4019 h t _x6 _x5 _x4 _x3 _x2)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c3981 h t _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h3 : ¬ p 2 6 := fun t => c4022 h t _x15 _x19 _x6 _x5 _x4 _x3 _x2
  have h4 : ¬ p 5 7 := fun t => c4023 h t h3 _x15 _x19 h0 h1 h2 _x5 _x4 _x3
  have h5 : p 1 3 := Classical.byContradiction (fun t => c4024 h t _x15 _x19 _x6 _x5 _x4 _x3 _x2)
  have h6 : ¬ p 2 7 := fun t => c322 h _x4 _x2 t h0 h5 h1
  have h7 : p 3 6 := Classical.byContradiction (fun t => c2593 h h6 _x15 _x19 t h2 h4)
  have h8 : ¬ p 1 7 := fun t => c1344 h _x6 _x4 h1 t h0 h7
  have h9 : ¬ p 4 5 := fun t => c1174 h _x6 _x5 t h1 h5 h7
  have h10 : p 1 6 := Classical.byContradiction (fun t => c2485 h h8 t h3 _x15 h9 h4)
  have h11 : ¬ p 4 7 := fun t => c1340 h _x6 _x3 h0 t h1 h10
  have h12 : ¬ p 2 3 := fun t => c188 h _x4 _x2 t h7 h10 h1
  exact c2571 h h3 h12 _x19 h11 h4 h2
theorem c4026 (_x17 : p 2 6) (_x13 : ¬ p 1 7) (_x15 : p 2 4) (_x19 : ¬ p 3 4) (_x22 : p 3 7) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 1 3 := fun t => c210 h _x6 _x3 t _x10 _x15 _x17
  have h1 : ¬ p 1 5 := fun t => c784 h _x6 _x5 t _x10 _x15 _x17
  have h2 : ¬ p 4 7 := fun t => c1796 h _x6 _x3 _x22 t _x15 _x17
  have h3 : p 3 6 := Classical.byContradiction (fun t => c2549 h _x13 h1 _x26 t _x19 h2)
  have h4 : ¬ p 1 2 := fun t => c228 h _x4 _x3 h3 _x17 t _x10
  have h5 : ¬ p 2 7 := fun t => c1800 h _x6 _x4 _x15 t _x22 h3
  have h6 : ¬ p 3 5 := fun t => c1604 h _x5 _x4 _x15 _x17 h3 t
  have h7 : ¬ p 4 5 := fun t => c1590 h _x5 _x3 h3 _x17 _x15 t
  exact c2203 h h0 h4 h5 h2 h7 h6
theorem c4027 (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h1 : p 1 4 := Classical.byContradiction (fun t => c3981 h t _x6 _x5 _x4 _x3 _x2)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c4019 h t _x6 _x5 _x4 _x3 _x2)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4025 h t _x19 _x6 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h3 h1 t h2
  have h5 : ¬ p 2 6 := fun t => c4026 h t h4 h3 _x19 h2 h1 h0 _x6 _x5 _x4 _x3
  have h6 : ¬ p 1 3 := fun t => c1264 h _x5 _x4 h1 t h2 _x27
  have h7 : ¬ p 2 5 := fun t => c1716 h _x4 _x3 h2 _x27 t h3
  have h8 : ¬ p 2 3 := fun t => c1720 h _x5 _x4 h3 t h2 _x27
  have h9 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h3 t _x27 h2
  have h10 : ¬ p 1 5 := fun t => c1260 h _x4 _x3 h2 _x27 t h1
  have h11 : p 1 6 := Classical.byContradiction (fun t => c2105 h t h6 _x19 h9 h7 h5)
  have h12 : p 4 7 := Classical.byContradiction (fun t => c2269 h h4 h10 h7 h8 _x19 t)
  exact c1500 h _x6 _x5 _x27 h12 h1 h11
theorem c4028 (_x9 : ¬ p 1 3) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x19 : ¬ p 3 4) (_x22 : p 3 7) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c312 h _x3 _x2 _x15 _x10 t _x22
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2377 h h0 _x9 t _x17 _x26 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c2497 h h0 _x9 _x19 t _x26 _x27)
  have h3 : ¬ p 1 6 := fun t => c218 h _x6 _x3 h1 _x15 _x10 t
  have h4 : ¬ p 2 7 := fun t => c1792 h _x6 _x3 _x22 t _x15 h2
  have h5 : ¬ p 4 7 := fun t => c1756 h _x6 _x2 h1 _x22 t h2
  exact c2311 h h3 _x9 _x19 h5 h4 _x17
theorem c4029 (_x19 : ¬ p 3 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c4019 h t _x6 _x5 _x4 _x3 _x2)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c3981 h t _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4025 h t _x19 _x6 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h3 h1 t h0
  have h5 : ¬ p 2 6 := fun t => c4026 h t h4 h3 _x19 h0 h1 h2 _x6 _x5 _x4 _x3
  have h6 : ¬ p 5 7 := fun t => c4027 h t _x19 _x6 _x5 _x4 _x3 _x2
  have h7 : p 1 3 := Classical.byContradiction (fun t => c4028 h t h6 h5 h3 _x19 h0 h1 h2 _x6 _x3 _x2)
  have h8 : ¬ p 3 6 := fun t => c190 h _x6 _x2 h3 h1 h7 t
  have h9 : ¬ p 3 5 := fun t => c70 h _x5 _x2 h3 h1 h7 t
  have h10 : ¬ p 2 5 := fun t => c90 h _x5 _x3 h7 h1 h3 t
  have h11 : ¬ p 2 7 := fun t => c322 h _x4 _x2 t h0 h7 h1
  have h12 : ¬ p 1 6 := fun t => c3971 h t h7 h5 h6 _x19 h3 h0 h2 _x6 _x4
  exact c2419 h h4 h12 h8 h9 h10 h11
theorem c4030 (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x19 : p 3 4) (_x22 : p 3 7) (_x10 : p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 1 3 := fun t => c1264 h _x5 _x4 _x10 t _x22 _x27
  have h1 : ¬ p 1 5 := fun t => c1260 h _x4 _x3 _x22 _x27 t _x10
  exact c3758 h _x27 _x15 h1 _x10 _x22 _x19 h0 _x6 _x5 _x4 _x3
theorem c4031 (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c3981 h t _x6 _x5 _x4 _x3 _x2)
  have h1 : p 3 7 := Classical.byContradiction (fun t => c4019 h t _x6 _x5 _x4 _x3 _x2)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c4029 h t _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 5 7 := fun t => c4030 h t _x15 h2 h1 h0 _x6 _x5 _x4 _x3
  have h4 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h5 : ¬ p 1 6 := fun t => c200 h _x3 _x2 _x17 t h0 h2
  have h6 : ¬ p 2 7 := fun t => c1804 h _x6 _x4 h2 h1 t _x17
  have h7 : ¬ p 1 2 := fun t => c222 h _x6 _x3 h2 h0 t _x17
  have h8 : p 4 7 := Classical.byContradiction (fun t => c2427 h h5 h7 _x15 t h3 h4)
  have h9 : ¬ p 1 5 := fun t => c1258 h _x5 _x3 h1 h8 h0 t
  have h10 : ¬ p 4 6 := fun t => c1768 h _x3 _x2 _x17 t h8 h1
  exact c2481 h h5 h9 h3 h6 _x15 h10
theorem c4032 (_x18 : p 2 7) (_x9 : ¬ p 1 3) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c4029 h t _x6 _x5 _x4 _x3 _x2)
  have h1 : p 3 7 := Classical.byContradiction (fun t => c4019 h t _x6 _x5 _x4 _x3 _x2)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c3981 h t _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h4 : ¬ p 2 5 := fun t => c1732 h _x5 _x4 h0 h1 _x18 t
  have h5 : ¬ p 4 6 := fun t => c1770 h _x6 _x2 _x18 h1 h0 t
  have h6 : ¬ p 1 7 := fun t => c320 h _x3 _x2 _x18 t h2 h0
  have h7 : ¬ p 1 2 := fun t => c348 h _x4 _x3 h1 _x18 t h2
  have h8 : ¬ p 4 7 := fun t => c3761 h _x18 t h7 h1 h0 _x9 _x6 _x5 _x4 _x2
  exact c2429 h h6 h7 h4 h3 h5 h8
theorem c4033 (_x13 : p 1 7) (_x18 : ¬ p 2 7) (_x9 : ¬ p 1 3) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x19 : p 3 4) (_x22 : p 3 7) (_x10 : p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) : False := by
  have h0 : ¬ p 3 6 := fun t => c1344 h _x6 _x4 _x10 _x13 _x22 t
  have h1 : ¬ p 1 5 := fun t => c1276 h _x5 _x4 _x19 _x22 _x13 t
  exact c2387 h h1 _x9 h0 _x17 _x18 _x27
theorem c4034 (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c4031 h t _x15 _x6 _x5 _x4 _x3 _x2
  have h1 : p 1 4 := Classical.byContradiction (fun t => c3981 h t _x6 _x5 _x4 _x3 _x2)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c4019 h t _x6 _x5 _x4 _x3 _x2)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c4029 h t _x6 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 5 7 := fun t => c4030 h t _x15 h3 h2 h1 _x6 _x5 _x4 _x3
  have h5 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h6 : ¬ p 0 7 := fun t => c3836 h t _x6 _x2 _x3 _x4 _x5
  have h7 : ¬ p 2 7 := fun t => c4032 h t _x9 _x6 _x5 _x4 _x3 _x2
  have h8 : ¬ p 1 7 := fun t => c4033 h t h7 _x9 h0 h4 h3 h2 h1 _x6 _x5 _x4
  have h9 : p 2 3 := Classical.byContradiction (fun t => c2377 h h8 _x9 t h0 h5 h4)
  have h10 : ¬ p 1 5 := fun t => c66 h _x5 _x2 h9 h3 h1 t
  have h11 : p 4 7 := Classical.byContradiction (fun t => c2477 h h8 h10 h5 h0 _x15 t)
  have h12 : p 0 1 := Classical.byContradiction (fun t => c989 h h6 t h10 h5 h0 h7)
  exact c276 h _x2 h12 h1 h11 h2 h9
theorem c4035 (_x13 : p 1 7) (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x10 : p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 3 6 := fun t => c1344 h _x6 _x4 _x10 _x13 _x22 t
  have h1 : ¬ p 3 5 := fun t => c1268 h _x5 _x4 _x10 _x13 _x22 t
  have h2 : ¬ p 4 6 := fun t => c1336 h _x6 _x3 _x22 _x13 _x10 t
  exact c2601 h _x18 _x15 h2 h0 h1 _x27
theorem c4036 (_x11 : ¬ p 1 5) (_x13 : ¬ p 1 7) (_x18 : ¬ p 2 7) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x26 : ¬ p 5 6) (_x7 : ¬ p 0 7) (_x6 : p 0 6) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c2477 h _x13 _x11 _x26 _x17 _x15 t)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c989 h _x7 t _x11 _x26 _x17 _x18)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c2479 h _x13 _x11 _x26 t _x15 _x18)
  exact c1300 h _x6 h1 _x9 _x22 h0 h2
theorem c4037 (_x15 : ¬ p 2 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c4029 h t _x6 _x5 _x4 _x3 _x2)
  have h1 : p 3 7 := Classical.byContradiction (fun t => c4019 h t _x6 _x5 _x4 _x3 _x2)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c3981 h t _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h4 : ¬ p 0 7 := fun t => c3836 h t _x6 _x2 _x3 _x4 _x5
  have h5 : ¬ p 5 7 := fun t => c4030 h t _x15 h0 h1 h2 _x6 _x5 _x4 _x3
  have h6 : ¬ p 2 6 := fun t => c4031 h t _x15 _x6 _x5 _x4 _x3 _x2
  have h7 : p 1 3 := Classical.byContradiction (fun t => c4034 h t _x15 _x6 _x5 _x4 _x3 _x2)
  have h8 : ¬ p 2 7 := fun t => c322 h _x4 _x2 t h1 h7 h2
  have h9 : ¬ p 1 7 := fun t => c4035 h t h8 h5 _x15 h1 h2 _x6 _x5 _x4 _x3
  have h10 : p 1 5 := Classical.byContradiction (fun t => c4036 h t h9 h8 h7 h6 _x15 h1 h3 h4 _x6)
  have h11 : ¬ p 4 7 := fun t => c1258 h _x5 _x3 h1 t h2 h10
  have h12 : ¬ p 2 3 := fun t => c66 h _x5 _x2 t h0 h2 h10
  have h13 : ¬ p 3 6 := fun t => c1168 h _x6 _x5 h10 h2 h0 t
  exact c2583 h _x15 h12 h13 h3 h5 h11
theorem c4038 (_x17 : p 2 6) (_x18 : ¬ p 2 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x19 : p 3 4) (_x22 : p 3 7) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c1648 h _x5 _x2 _x15 _x19 _x22 t
  have h1 : ¬ p 4 7 := fun t => c1796 h _x6 _x3 _x22 t _x15 _x17
  have h2 : ¬ p 1 6 := fun t => c200 h _x3 _x2 _x17 t _x10 _x19
  have h3 : ¬ p 1 2 := fun t => c222 h _x6 _x3 _x19 _x10 t _x17
  have h4 : p 4 5 := Classical.byContradiction (fun t => c2441 h h2 h3 _x18 h1 t _x26)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c2375 h _x9 h3 _x18 h0 _x26 t)
  exact c1550 h _x5 _x2 _x17 h5 _x19 h4
theorem c4039 (_x9 : ¬ p 1 3) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c4019 h t _x6 _x5 _x4 _x3 _x2)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c4029 h t _x6 _x5 _x4 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4037 h t _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 5 7 := fun t => c1648 h _x5 _x2 h2 h1 h0 t
  have h4 : p 1 4 := Classical.byContradiction (fun t => c3981 h t _x6 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h2 h4 t h0
  have h6 : ¬ p 5 6 := fun t => c3909 h t _x6 _x5 _x4 _x3 _x2
  have h7 : ¬ p 0 7 := fun t => c3836 h t _x6 _x2 _x3 _x4 _x5
  have h8 : ¬ p 2 7 := fun t => c4032 h t _x9 _x6 _x5 _x4 _x3 _x2
  have h9 : ¬ p 2 6 := fun t => c4038 h t h8 _x9 h2 h1 h0 h4 h6 _x6 _x5 _x3 _x2
  have h10 : p 2 3 := Classical.byContradiction (fun t => c2377 h h5 _x9 t h9 h6 h3)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c2381 h h5 _x9 t h6 h9 h8)
  have h12 : ¬ p 1 5 := fun t => c98 h _x5 _x3 h10 h2 h4 t
  have h13 : ¬ p 0 1 := fun t => c26 h _x5 t h4 h2 h10 h11
  exact c989 h h7 h13 h12 h6 h9 h8
theorem c4040 (_x6 : p 0 6) (_x5 : p 0 5) (_x2 : p 0 2) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c3981 h t _x6 _x5 _x4 _x3 _x2)
  have h1 : p 3 7 := Classical.byContradiction (fun t => c4019 h t _x6 _x5 _x4 _x3 _x2)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c4029 h t _x6 _x5 _x4 _x3 _x2)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4037 h t _x6 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h3 h0 t h1
  have h5 : p 1 3 := Classical.byContradiction (fun t => c4039 h t _x6 _x5 _x4 _x3 _x2)
  have h6 : ¬ p 2 6 := fun t => c210 h _x6 _x3 h5 h0 h3 t
  have h7 : ¬ p 3 6 := fun t => c190 h _x6 _x2 h3 h0 h5 t
  have h8 : ¬ p 3 5 := fun t => c70 h _x5 _x2 h3 h0 h5 t
  have h9 : ¬ p 1 5 := fun t => c74 h _x5 _x2 h3 h2 h5 t
  have h10 : ¬ p 2 7 := fun t => c322 h _x4 _x2 t h1 h5 h0
  exact c2401 h h4 h9 h8 h7 h6 h10
theorem c4041 (_x26 : p 5 6) (_x7 : p 0 7) (_x21 : ¬ p 3 6) (_x18 : p 2 7) (_x27 : p 5 7) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x22 : ¬ p 3 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h1 : ¬ p 4 7 := fun t => c1912 h _x4 _x2 _x17 _x26 _x27 t
  have h2 : ¬ p 2 3 := fun t => c1850 h _x7 _x3 t _x17 _x26 _x27
  have h3 : ¬ p 4 5 := fun t => c1926 h _x7 _x4 t _x26 _x17 _x18
  exact c3765 h h3 _x21 h2 h0 h1 _x26 _x27 _x22 _x7 _x2
theorem c4042 (_x11 : ¬ p 1 5) (_x16 : p 2 5) (_x26 : ¬ p 5 6) (_x21 : ¬ p 3 6) (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c2537 h _x11 _x10 t _x22 _x21 _x26)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2127 h _x11 _x10 _x15 t _x21 _x26)
  exact c1688 h _x4 _x3 h1 _x16 _x27 h0
theorem c4043 (_x13 : p 1 7) (_x11 : p 1 5) (_x16 : p 2 5) (_x26 : ¬ p 5 6) (_x18 : p 2 7) (_x27 : p 5 7) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 6 := fun t => c1020 h _x5 _x2 _x17 t _x13 _x27
  have h1 : ¬ p 4 7 := fun t => c864 h _x4 _x2 _x16 _x11 _x13 t
  have h2 : ¬ p 3 5 := fun t => c560 h _x3 _x2 _x18 _x13 _x11 t
  exact c2535 h h0 _x10 h1 _x22 h2 _x26
theorem c4044 (_x18 : p 2 7) (_x27 : p 5 7) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h1 : ¬ p 4 6 := fun t => c1932 h _x5 _x4 t _x17 _x18 _x27
  have h2 : ¬ p 3 6 := fun t => c1860 h _x5 _x3 t _x17 _x18 _x27
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1365 h t h0 h1 _x10 _x9 _x22)
  have h4 : ¬ p 5 6 := fun t => c4041 h t h3 h2 _x18 _x27 _x17 _x9 _x22 _x4 _x3 _x2
  have h5 : p 2 5 := Classical.byContradiction (fun t => c2123 h _x10 _x9 h2 h4 t _x15)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c4042 h t h5 h4 h2 _x27 _x15 _x22 _x10 _x4 _x3)
  have h7 : ¬ p 1 7 := fun t => c4043 h t h6 h5 h4 _x18 _x27 _x17 _x22 _x10 _x5 _x4 _x3 _x2
  have h8 : ¬ p 1 6 := fun t => c1018 h h3 _x2 _x17 t h6 _x27
  have h9 : p 1 2 := Classical.byContradiction (fun t => c2285 h h7 t _x15 h1 h2 _x22)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c2349 h h7 h8 h1 _x15 t _x22)
  exact c574 h h3 _x3 h10 h9 h6 _x27
theorem c4045 (_x26 : p 5 6) (_x18 : ¬ p 2 7) (_x27 : p 5 7) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h1 : ¬ p 3 6 := fun t => c3620 h t _x18 _x4 _x9 _x26 _x27
  have h2 : ¬ p 4 7 := fun t => c1912 h _x4 _x2 _x17 _x26 _x27 t
  have h3 : p 2 5 := Classical.byContradiction (fun t => c2259 h h0 _x10 _x19 _x22 _x18 t)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c2237 h h0 _x9 _x22 _x18 _x15 t)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c2327 h t _x10 _x15 _x18 _x22 h1)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c1303 h _x6 t _x10 h2 _x22 h1)
  exact c712 h _x4 h6 h5 _x17 h3 h4
theorem c4046 (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x18 : ¬ p 2 7) (_x27 : p 5 7) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1437 h t _x6 _x26 _x11 _x9 _x22)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2259 h _x11 _x10 _x19 _x22 _x18 t)
  have h2 : ¬ p 3 6 := fun t => c1858 h h0 _x3 t _x17 h1 _x27
  exact c4042 h _x11 h1 _x26 h2 _x27 _x15 _x22 _x10 _x4 _x3
theorem c4047 (_x21 : ¬ p 3 6) (_x11 : p 1 5) (_x18 : ¬ p 2 7) (_x27 : p 5 7) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c2327 h t _x10 _x15 _x18 _x22 _x21)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1819 h t _x6 _x21 _x19 _x15 _x18)
  exact c1018 h h1 _x2 _x17 h0 _x11 _x27
theorem c4048 (_x12 : ¬ p 1 6) (_x8 : ¬ p 1 2) (_x26 : ¬ p 5 6) (_x18 : ¬ p 2 7) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2101 h _x12 _x9 _x19 _x15 t _x26)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c2319 h _x12 _x9 _x22 _x18 _x15 t)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c2369 h _x12 _x8 _x18 _x22 t _x26)
  exact c1584 h _x4 _x3 h2 h0 _x17 h1
theorem c4049 (_x27 : p 5 7) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h1 : ¬ p 2 7 := fun t => c4044 h t _x27 _x17 _x9 _x15 _x22 _x10 _x5 _x4 _x3 _x2
  have h2 : ¬ p 5 6 := fun t => c4045 h t h1 _x27 _x17 _x9 _x15 _x19 _x22 _x10 h0 _x4 _x2
  have h3 : p 1 5 := Classical.byContradiction (fun t => c4046 h t h2 h1 _x27 _x17 _x9 _x15 _x19 _x22 _x10 h0 _x4 _x3)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c4047 h t h3 h1 _x27 _x17 _x15 _x19 _x22 _x10 h0 _x2)
  have h5 : ¬ p 1 2 := fun t => c468 h _x5 _x3 h4 _x17 t h3
  have h6 : p 1 6 := Classical.byContradiction (fun t => c4048 h t h5 h2 h1 _x17 _x9 _x15 _x19 _x22 _x4 _x3)
  have h7 : ¬ p 0 7 := fun t => c1402 h t _x3 h4 h6 h3 _x27
  have h8 : ¬ p 4 5 := fun t => c752 h _x4 _x2 _x17 h6 h3 t
  exact c2039 h h7 h0 h2 h8 _x19 _x22
theorem c4050 (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x27 : ¬ p 5 7) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2243 h _x10 _x9 _x22 _x27 t _x15)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2247 h _x11 _x10 _x15 t _x22 _x27)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c2175 h _x11 t _x15 _x19 _x22 _x27)
  have h3 : ¬ p 4 5 := fun t => c1572 h _x4 _x3 h1 _x17 _x26 t
  have h4 : ¬ p 4 6 := fun t => c1568 h _x4 _x3 h1 h0 _x26 t
  have h5 : ¬ p 1 6 := fun t => c456 h _x5 _x3 h1 h2 t _x26
  exact c2517 h h5 _x9 _x22 _x27 h3 h4
theorem c4051 (_x21 : ¬ p 3 6) (_x11 : p 1 5) (_x25 : ¬ p 4 7) (_x26 : p 5 6) (_x18 : p 2 7) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c1303 h _x6 t _x10 _x25 _x22 _x21)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1361 h t _x6 _x21 _x9 _x10 _x25)
  exact c990 h h1 h0 _x11 _x26 _x17 _x18
theorem c4052 (_x26 : p 5 6) (_x18 : p 2 7) (_x27 : ¬ p 5 7) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2243 h _x10 _x9 _x22 _x27 t _x15)
  have h1 : ¬ p 4 7 := fun t => c1938 h _x5 _x4 t _x18 _x17 _x26
  have h2 : p 1 5 := Classical.byContradiction (fun t => c4050 h t _x26 _x27 _x17 _x9 _x15 _x19 _x22 _x10 _x5 _x4 _x3)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c4051 h t h2 h1 _x26 _x18 _x17 _x9 _x22 _x10 _x6)
  have h4 : ¬ p 0 7 := fun t => c1862 h t _x3 h3 _x26 h0 _x18
  exact c3849 h h3 h0 _x17 _x19 h2 _x22 _x15 h4 _x5 _x3
theorem c4053 (_x26 : ¬ p 5 6) (_x27 : ¬ p 5 7) (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2243 h _x10 _x9 _x22 _x27 t _x15)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c2523 h t _x10 _x19 _x22 _x27 _x26)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c2519 h _x10 _x9 _x22 _x27 _x26 t)
  have h3 : ¬ p 1 2 := fun t => c778 h _x5 _x4 h2 h1 t h0
  have h4 : ¬ p 1 5 := fun t => c744 h _x4 _x2 h0 t h1 h2
  exact c2175 h h4 h3 _x15 _x19 _x22 _x27
theorem c4054 (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h1 : ¬ p 5 7 := fun t => c4049 h t _x17 _x9 _x15 _x19 _x22 _x10 _x5 _x4 _x3 _x2
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2243 h _x10 _x9 _x22 h1 t _x15)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c4053 h t h1 _x9 _x15 _x19 _x22 _x10 _x5 _x4 _x2)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c4050 h t h3 h1 _x17 _x9 _x15 _x19 _x22 _x10 _x5 _x4 _x3)
  have h5 : ¬ p 2 7 := fun t => c4052 h h3 t h1 _x17 _x9 _x15 _x19 _x22 _x10 h0 _x5 _x4 _x3
  have h6 : p 3 5 := Classical.byContradiction (fun t => c2235 h _x10 _x9 t h1 h5 _x15)
  have h7 : ¬ p 1 6 := fun t => c440 h _x3 _x2 _x17 t h4 h6
  have h8 : ¬ p 4 6 := fun t => c1584 h _x4 _x3 h6 h2 _x17 t
  exact c2319 h h7 _x9 _x22 h5 _x15 h8
theorem c4055 (_x26 : p 5 6) (_x27 : p 5 7) (_x7 : p 0 7) (_x1 : p 0 1) (_x17 : ¬ p 2 6) (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c2323 h t _x9 _x22 h1 _x15 _x17)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c2241 h h0 _x9 _x22 h1 _x15 t)
  have h4 : ¬ p 1 2 := fun t => c1010 h _x7 _x2 t h2 _x26 _x27
  have h5 : ¬ p 2 7 := fun t => c998 h _x7 _x1 h2 _x26 h3 t
  have h6 : ¬ p 1 7 := fun t => c1014 h _x7 _x2 h3 _x26 h2 t
  have h7 : p 3 6 := Classical.byContradiction (fun t => c2289 h h6 h4 _x17 t _x19 h1)
  exact c3620 h h7 h5 _x4 _x9 _x26 _x27
theorem c4056 (_x13 : ¬ p 1 7) (_x11 : p 1 5) (_x27 : p 5 7) (_x7 : p 0 7) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x3 : p 0 3) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c2343 h _x13 t _x17 _x15 _x19 _x22)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c2325 h _x13 _x10 _x15 _x17 t _x22)
  exact c1402 h _x7 _x3 h1 h0 _x11 _x27
theorem c4057 (_x27 : p 5 7) (_x7 : p 0 7) (_x1 : p 0 1) (_x17 : ¬ p 2 6) (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c4055 h t _x27 _x7 _x1 _x17 _x9 _x15 _x19 _x22 _x4 _x2
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2115 h _x10 _x9 t h0 _x17 _x15)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c2103 h t _x9 _x19 _x15 _x17 h0)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c4056 h t h2 _x27 _x7 _x17 _x15 _x19 _x22 _x10 _x3)
  have h4 : ¬ p 1 2 := fun t => c540 h _x3 _x2 t h3 _x27 h1
  have h5 : ¬ p 4 7 := fun t => c1248 h _x4 _x3 h1 h2 h3 t
  have h6 : p 4 5 := Classical.byContradiction (fun t => c2087 h _x9 h4 _x17 h0 t _x19)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c2291 h _x10 h4 _x17 t _x22 h5)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c2295 h _x9 h4 _x17 t h5 _x22)
  exact c1978 h _x7 _x3 h7 h8 h6 _x27
theorem c4058 (_x11 : ¬ p 1 5) (_x16 : p 2 5) (_x26 : p 5 6) (_x27 : ¬ p 5 7) (_x1 : p 0 1) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2247 h _x11 _x10 _x15 t _x22 _x27)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c2175 h _x11 t _x15 _x19 _x22 _x27)
  have h2 : ¬ p 4 6 := fun t => c1568 h _x4 _x3 h0 _x16 _x26 t
  have h3 : ¬ p 3 6 := fun t => c364 h _x5 _x1 h1 h0 t _x26
  exact c2531 h _x11 _x10 h2 h3 _x22 _x27
theorem c4059 (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h1 : ¬ p 2 6 := fun t => c4054 h t _x9 _x15 _x19 _x22 _x10 _x5 _x4 _x3 _x2
  have h2 : p 0 1 := Classical.byContradiction (fun t => c137 h h0 t _x9 _x19 _x15 h1)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1815 h t h0 h1 _x15 _x19 _x22)
  have h4 : ¬ p 5 7 := fun t => c4057 h t h3 h2 h1 _x9 _x15 _x19 _x22 _x10 _x4 _x3 _x2
  have h5 : p 5 6 := Classical.byContradiction (fun t => c2595 h h1 _x15 _x19 _x22 h4 t)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c2243 h _x10 _x9 _x22 h4 t _x15)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c4058 h t h6 h5 h4 h2 _x15 _x19 _x22 _x10 _x5 _x4 _x3)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c3852 h t h6 h1 _x19 h7 _x22 _x15 _x10 _x3 _x2)
  have h9 : ¬ p 1 6 := fun t => c1014 h h3 _x2 h6 h5 t h8
  have h10 : ¬ p 4 7 := fun t => c864 h _x4 _x2 h6 h7 h8 t
  have h11 : ¬ p 2 3 := fun t => c578 h h3 _x3 t h6 h7 h8
  exact c2339 h h9 _x10 h10 _x22 h11 h1
theorem c4060 (_x26 : p 5 6) (_x27 : p 5 7) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c4059 h t _x15 _x19 _x22 _x10 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h2 : ¬ p 4 7 := fun t => c1912 h _x4 _x2 _x17 _x26 _x27 t
  have h3 : ¬ p 1 2 := fun t => c448 h _x5 _x3 h0 t _x17 _x26
  have h4 : ¬ p 1 5 := fun t => c444 h _x3 _x2 _x17 _x26 t h0
  have h5 : p 3 5 := Classical.byContradiction (fun t => c2181 h h4 h3 _x15 h2 _x22 t)
  have h6 : ¬ p 1 6 := fun t => c438 h _x5 _x2 _x17 t h0 h5
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1359 h t h1 h6 _x10 _x19 _x22)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c2287 h h6 h3 _x15 h2 _x22 t)
  exact c1834 h h7 _x2 _x17 h8 h5 _x27
theorem c4061 (_x18 : p 2 7) (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x27 : p 5 7) (_x17 : p 2 6) (_x9 : p 1 3) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x5 : p 0 5) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 3 6 := fun t => c1860 h _x5 _x3 t _x17 _x18 _x27
  have h1 : ¬ p 1 2 := fun t => c568 h _x5 _x3 _x9 t _x18 _x27
  exact c2055 h _x11 h1 _x15 _x19 h0 _x26
theorem c4062 (_x11 : ¬ p 1 5) (_x27 : p 5 7) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c4060 h t _x27 _x17 _x15 _x19 _x22 _x10 _x5 _x4 _x3 _x2
  have h1 : p 1 3 := Classical.byContradiction (fun t => c4059 h t _x15 _x19 _x22 _x10 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 2 7 := fun t => c4061 h t _x11 h0 _x27 _x17 h1 _x15 _x19 _x5 _x3
  have h3 : p 2 5 := Classical.byContradiction (fun t => c2259 h _x11 _x10 _x19 _x22 h2 t)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c2251 h _x11 _x10 _x15 h2 _x22 t)
  have h5 : ¬ p 1 7 := fun t => c556 h _x3 _x2 h3 _x27 t h1
  have h6 : ¬ p 4 6 := fun t => c1584 h _x4 _x3 h4 h3 _x17 t
  exact c2551 h h5 _x11 h0 h6 _x19 _x22
theorem c4063 (_x27 : p 5 7) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c4059 h t _x15 _x19 _x22 _x10 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h2 : p 1 5 := Classical.byContradiction (fun t => c4062 h t _x27 _x17 _x15 _x19 _x22 _x10 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 3 6 := fun t => c442 h _x5 _x2 _x17 t h0 h2
  have h4 : ¬ p 2 7 := fun t => c564 h _x3 _x2 t _x27 h2 h0
  exact c4047 h h3 h2 h4 _x27 _x17 _x15 _x19 _x22 _x10 h1 _x2
theorem c4064 (_x26 : p 5 6) (_x27 : ¬ p 5 7) (_x17 : p 2 6) (_x9 : p 1 3) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 2 := fun t => c448 h _x5 _x3 _x9 t _x17 _x26
  have h1 : ¬ p 1 5 := fun t => c444 h _x3 _x2 _x17 _x26 t _x9
  exact c2175 h h1 h0 _x15 _x19 _x22 _x27
theorem c4065 (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c4059 h t _x15 _x19 _x22 _x10 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h2 : ¬ p 5 7 := fun t => c4063 h t _x17 _x15 _x19 _x22 _x10 _x5 _x4 _x3 _x2
  have h3 : ¬ p 5 6 := fun t => c4064 h t h2 _x17 h0 _x15 _x19 _x22 _x5 _x3 _x2
  have h4 : p 1 6 := Classical.byContradiction (fun t => c2523 h t _x10 _x19 _x22 h2 h3)
  have h5 : ¬ p 2 5 := fun t => c452 h _x5 _x3 h0 h4 _x17 t
  have h6 : p 1 2 := Classical.byContradiction (fun t => c2193 h _x10 t h5 h2 _x22 _x19)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c685 h h1 t _x10 _x15 h5 h3)
  have h8 : ¬ p 4 6 := fun t => c208 h _x4 _x3 h0 h6 _x17 t
  have h9 : p 2 3 := Classical.byContradiction (fun t => c2591 h _x15 t _x22 h2 h3 h8)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c2603 h h5 _x15 h8 t _x22 h2)
  have h11 : p 2 7 := Classical.byContradiction (fun t => c2623 h t h5 h3 h8 _x19 _x22)
  have h12 : p 0 7 := Classical.byContradiction (fun t => c1961 h t h1 h8 _x15 h5 h2)
  exact c614 h h12 h7 h4 h10 h9 h11
theorem c4066 (_x26 : p 5 6) (_x27 : p 5 7) (_x7 : p 0 7) (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 1 6 := fun t => c1394 h _x7 _x3 _x9 t _x26 _x27
  have h2 : p 1 7 := Classical.byContradiction (fun t => c2343 h t h1 _x17 _x15 _x19 _x22)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2339 h h1 _x10 h0 _x22 t _x17)
  exact c544 h _x5 _x2 h3 _x9 h2 _x27
theorem c4067 (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h1 : ¬ p 2 6 := fun t => c4065 h t _x15 _x19 _x22 _x10 _x5 _x4 _x3 _x2
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1815 h t h0 h1 _x15 _x19 _x22)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c4059 h t _x15 _x19 _x22 _x10 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 5 6 := fun t => c4066 h t _x27 h2 h1 h3 _x15 _x19 _x22 _x10 _x5 _x3 _x2
  have h5 : p 1 5 := Classical.byContradiction (fun t => c3914 h t h1 _x27 _x19 _x15 _x22 _x10 h4 _x5 _x4 _x2)
  have h6 : ¬ p 2 7 := fun t => c564 h _x3 _x2 t _x27 h5 h3
  have h7 : p 1 7 := Classical.byContradiction (fun t => c4056 h t h5 _x27 h2 h1 _x15 _x19 _x22 _x10 _x3)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c2639 h h6 h1 h4 t _x19 _x22)
  exact c1236 h _x4 _x3 h3 h7 _x27 h8
theorem c4068 (_x11 : ¬ p 1 5) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x2 : p 0 2) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c2595 h _x17 _x15 _x19 _x22 _x27 t)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2247 h _x11 _x10 _x15 t _x22 _x27)
  have h2 : ¬ p 1 6 := fun t => c424 h _x5 _x2 h1 _x9 t h0
  have h3 : p 2 7 := Classical.byContradiction (fun t => c2331 h h2 _x10 _x19 _x22 t _x17)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c2553 h h2 _x11 _x27 _x22 _x19 t)
  have h5 : p 4 7 := Classical.byContradiction (fun t => c2483 h h2 _x11 _x27 t _x15 _x17)
  exact c1916 h _x5 _x2 h3 h5 h4 h0
theorem c4069 (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h1 : p 1 3 := Classical.byContradiction (fun t => c4059 h t _x15 _x19 _x22 _x10 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 2 6 := fun t => c4065 h t _x15 _x19 _x22 _x10 _x5 _x4 _x3 _x2
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1815 h t h0 h2 _x15 _x19 _x22)
  have h4 : ¬ p 5 7 := fun t => c4067 h t _x15 _x19 _x22 _x10 _x5 _x4 _x3 _x2
  have h5 : p 5 6 := Classical.byContradiction (fun t => c2595 h h2 _x15 _x19 _x22 h4 t)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c4068 h t h4 h2 h1 _x15 _x19 _x22 _x10 _x5 _x2)
  have h7 : ¬ p 4 6 := fun t => c1112 h _x4 _x3 h1 h6 h5 t
  have h8 : p 2 5 := Classical.byContradiction (fun t => c2625 h h2 t h4 _x22 _x19 h7)
  have h9 : ¬ p 2 7 := fun t => c570 h h3 _x3 h1 h6 h8 t
  have h10 : ¬ p 1 6 := fun t => c436 h _x3 _x2 h8 h5 t h1
  exact c2331 h h10 _x10 _x19 _x22 h9 h2
theorem c4070 (_x26 : p 5 6) (_x27 : p 5 7) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h1 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h2 : ¬ p 4 7 := fun t => c1912 h _x4 _x2 _x17 _x26 _x27 t
  have h3 : ¬ p 3 5 := fun t => c1588 h _x4 _x3 t _x26 _x17 _x15
  have h4 : ¬ p 0 7 := fun t => c1922 h t _x4 _x15 _x17 _x26 _x27
  have h5 : p 0 1 := Classical.byContradiction (fun t => c1201 h h4 t h1 h3 _x19 h2)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c1361 h h4 h0 t _x9 _x10 h2)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c1357 h h4 h0 t _x9 _x19 h2)
  have h8 : ¬ p 2 7 := fun t => c996 h _x5 h5 h7 _x17 t _x27
  exact c3620 h h6 h8 _x4 _x9 _x26 _x27
theorem c4071 (_x11 : ¬ p 1 5) (_x27 : p 5 7) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4069 h t _x19 _x22 _x10 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 5 6 := fun t => c4070 h t _x27 _x17 _x9 h0 _x19 _x10 _x5 _x4 _x3 _x2
  have h2 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1437 h t h2 h1 _x11 _x9 _x22)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c3931 h _x11 t _x17 _x27 _x19 h0 _x22 _x10 h1 _x5 _x4 _x3)
  have h5 : ¬ p 3 5 := fun t => c1656 h _x3 _x2 h0 h4 _x27 t
  have h6 : ¬ p 2 3 := fun t => c1684 h _x5 _x3 t h0 h4 _x27
  have h7 : ¬ p 4 6 := fun t => c1908 h _x5 _x2 _x17 t h4 _x27
  have h8 : ¬ p 3 6 := fun t => c1786 h h3 _x3 t _x17 h0 h4
  have h9 : p 0 1 := Classical.byContradiction (fun t => c1069 h h2 t _x10 _x19 h5 h1)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c2043 h _x11 t h6 _x19 h7 h1)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c2147 h _x11 _x10 h7 h8 h6 t)
  exact c800 h _x4 h9 h10 h11 _x27 h4
theorem c4072 (_x18 : p 2 7) (_x11 : p 1 5) (_x26 : ¬ p 5 6) (_x27 : p 5 7) (_x15 : p 2 4) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t _x27 _x18 _x15
  have h1 : ¬ p 0 1 := fun t => c826 h _x4 t _x11 _x27 _x18 _x15
  exact c1069 h _x6 h1 _x10 _x19 h0 _x26
theorem c4073 (_x27 : p 5 7) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4069 h t _x19 _x22 _x10 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h2 : ¬ p 5 6 := fun t => c4070 h t _x27 _x17 _x9 h0 _x19 _x10 _x5 _x4 _x3 _x2
  have h3 : p 1 5 := Classical.byContradiction (fun t => c4071 h t _x27 _x17 _x9 _x19 _x22 _x10 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 1 6 := fun t => c772 h _x5 _x4 h0 _x17 t h3
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1359 h t h1 h4 _x10 _x19 _x22)
  have h6 : ¬ p 1 2 := fun t => c886 h h5 _x4 h0 t h3 _x27
  have h7 : ¬ p 2 7 := fun t => c4072 h t h3 h2 _x27 h0 _x19 _x10 h1 _x4 _x3
  have h8 : p 2 5 := Classical.byContradiction (fun t => c2391 h h4 _x9 _x22 h7 t h2)
  have h9 : p 4 6 := Classical.byContradiction (fun t => c2297 h h4 h6 h7 _x22 _x19 t)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c2369 h h4 h6 h7 _x22 t h2)
  exact c1584 h _x4 _x3 h10 h8 _x17 h9
theorem c4074 (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x27 : ¬ p 5 7) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4069 h t _x19 _x22 _x10 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 0 7 := fun t => c3785 h _x11 _x26 _x27 h0 _x10 _x22 _x19 t _x5 _x4 _x3
  exact c3872 h _x11 _x19 _x27 _x22 h0 _x10 _x26 h1 _x5 _x4 _x3 _x2
theorem c4075 (_x26 : p 5 6) (_x27 : ¬ p 5 7) (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4069 h t _x19 _x22 _x10 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 3 5 := fun t => c1588 h _x4 _x3 t _x26 _x17 h0
  have h2 : p 1 5 := Classical.byContradiction (fun t => c4074 h t _x26 _x27 _x19 _x22 _x10 _x5 _x4 _x3 _x2)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c3873 h _x17 h2 _x19 _x27 h0 _x10 _x26 t _x4 _x3)
  have h4 : ¬ p 1 6 := fun t => c772 h _x5 _x4 h0 _x17 t h2
  have h5 : ¬ p 1 7 := fun t => c1022 h h3 _x2 _x17 _x26 h2 t
  have h6 : ¬ p 4 7 := fun t => c1950 h h3 _x5 _x26 _x17 h0 t
  have h7 : p 3 6 := Classical.byContradiction (fun t => c2539 h h4 _x10 h6 _x27 h1 t)
  have h8 : ¬ p 2 3 := fun t => c1600 h _x5 _x4 h0 t h7 _x26
  have h9 : ¬ p 2 5 := fun t => c1596 h _x4 _x3 h7 _x26 t h0
  exact c2253 h h5 _x10 _x19 h8 h9 _x27
theorem c4076 (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4069 h t _x19 _x22 _x10 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h2 : ¬ p 5 7 := fun t => c4073 h t _x17 _x9 _x19 _x22 _x10 _x5 _x4 _x3 _x2
  have h3 : ¬ p 5 6 := fun t => c4075 h t h2 _x17 _x19 _x22 _x10 _x5 _x4 _x3 _x2
  have h4 : p 0 1 := Classical.byContradiction (fun t => c1371 h h1 t _x9 _x22 h2 h3)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c2523 h t _x10 _x19 _x22 h2 h3)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c2519 h _x10 _x9 _x22 h2 h3 t)
  have h7 : ¬ p 1 5 := fun t => c772 h _x5 _x4 h0 _x17 h5 t
  have h8 : ¬ p 4 5 := fun t => c710 h _x5 h4 h5 _x17 h0 t
  have h9 : p 4 7 := Classical.byContradiction (fun t => c3936 h t h6 _x17 h5 h0 _x22 _x10 h3 _x5 _x4 _x3)
  have h10 : ¬ p 2 3 := fun t => c166 h _x3 h4 h5 h6 h0 t
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1437 h t h1 h3 h7 _x9 _x22)
  have h12 : p 1 2 := Classical.byContradiction (fun t => c2171 h _x10 t h10 _x22 h2 h8)
  exact c938 h h11 _x2 h12 h5 h6 h9
theorem c4077 (_x24 : ¬ p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) (_x17 : ¬ p 2 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h2 : p 2 7 := Classical.byContradiction (fun t => c2321 h _x10 _x9 _x22 t _x17 _x24)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c1299 h _x6 t _x9 _x22 h0 _x24)
  have h4 : ¬ p 3 5 := fun t => c3125 h _x15 _x10 _x3 _x9 _x22 t _x4 _x24 _x26 _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c2543 h t h1 h4 _x22 h0 _x24)
  exact c1000 h _x2 h3 h5 _x26 _x27 h2
theorem c4078 (_x26 : p 5 6) (_x27 : p 5 7) (_x17 : ¬ p 2 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 4 6 := Classical.byContradiction (fun t => c4077 h t _x26 _x27 _x17 _x9 _x15 _x22 _x10 _x6 _x4 _x3 _x2)
  have h2 : ¬ p 2 7 := fun t => c1920 h _x4 _x2 t _x27 _x26 h1
  have h3 : ¬ p 3 6 := fun t => c3620 h t h2 _x4 _x9 _x26 _x27
  exact c2315 h _x10 _x9 h3 _x17 h2 h0
theorem c4079 (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x27 : p 5 7) (_x17 : ¬ p 2 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1437 h t _x6 _x26 _x11 _x9 _x22)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2135 h _x11 _x10 _x19 t _x17 _x26)
  have h2 : ¬ p 4 7 := fun t => c1684 h _x5 _x3 h1 _x15 t _x27
  have h3 : ¬ p 4 5 := fun t => c1682 h h0 _x3 h1 _x15 t _x27
  have h4 : ¬ p 3 5 := fun t => c1718 h h0 _x4 _x15 h1 t _x27
  have h5 : p 4 6 := Classical.byContradiction (fun t => c2515 h _x11 _x9 _x22 h2 t _x26)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c2535 h t _x10 h2 _x22 h4 _x26)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c1057 h _x6 t _x9 _x19 h3 _x26)
  exact c166 h _x3 h7 h6 h5 _x15 h1
theorem c4080 (_x27 : p 5 7) (_x9 : ¬ p 1 3) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c4076 h t _x9 _x19 _x22 _x10 _x5 _x4 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4069 h t _x19 _x22 _x10 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h3 : ¬ p 5 6 := fun t => c4078 h t _x27 h0 _x9 h1 _x22 _x10 h2 _x4 _x3 _x2
  have h4 : p 1 5 := Classical.byContradiction (fun t => c4079 h t h3 _x27 h0 _x9 h1 _x19 _x22 _x10 h2 _x5 _x4 _x3)
  have h5 : ¬ p 2 7 := fun t => c4072 h t h4 h3 _x27 h1 _x19 _x10 h2 _x4 _x3
  have h6 : p 4 6 := Classical.byContradiction (fun t => c2321 h _x10 _x9 _x22 h5 h0 t)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c2331 h t _x10 _x19 _x22 h5 h0)
  exact c740 h _x5 _x2 h1 h6 h7 h4
theorem c4081 (_x7 : p 0 7) (_x18 : p 2 7) (_x11 : p 1 5) (_x26 : p 5 6) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 1 7 := fun t => c892 h _x5 _x4 _x15 _x18 t _x11
  have h1 : ¬ p 4 6 := fun t => c1952 h _x7 _x5 _x26 t _x15 _x18
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2625 h _x17 t _x27 _x22 _x19 h1)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c2293 h h0 t _x17 h1 _x19 _x22)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c1313 h _x6 t h0 _x22 _x19 h1)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c2333 h h0 _x10 h1 _x17 t _x22)
  have h6 : ¬ p 3 6 := fun t => c1862 h _x7 _x3 t _x26 h2 _x18
  have h7 : ¬ p 1 6 := fun t => c718 h _x4 h4 t _x26 h2 _x15
  have h8 : ¬ p 4 5 := fun t => c96 h _x4 _x3 h5 h3 _x11 t
  exact c2557 h h0 h7 h6 _x19 h8 _x27
theorem c4082 (_x18 : p 2 7) (_x11 : p 1 5) (_x26 : p 5 6) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 1 7 := fun t => c892 h _x5 _x4 _x15 _x18 t _x11
  have h1 : ¬ p 0 7 := fun t => c4081 h t _x18 _x11 _x26 _x27 _x17 _x15 _x19 _x22 _x10 _x6 _x5 _x4 _x3
  have h2 : p 2 3 := Classical.byContradiction (fun t => c667 h h1 _x6 _x17 t _x9 h0)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c1363 h h1 _x6 t _x19 _x10 h0)
  exact c1600 h _x5 _x4 _x15 h2 h3 _x26
theorem c4083 (_x26 : p 5 6) (_x9 : ¬ p 1 3) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c4080 h t _x9 _x19 _x22 _x10 _x5 _x4 _x3 _x2
  have h1 : ¬ p 2 6 := fun t => c4076 h t _x9 _x19 _x22 _x10 _x5 _x4 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4069 h t _x19 _x22 _x10 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h4 : p 1 5 := Classical.byContradiction (fun t => c4074 h t _x26 h0 _x19 _x22 _x10 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 2 7 := fun t => c4082 h t h4 _x26 h0 h1 _x9 h2 _x19 _x22 _x10 h3 _x5 _x4 _x3
  have h6 : p 4 6 := Classical.byContradiction (fun t => c2321 h _x10 _x9 _x22 h5 h1 t)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c607 h h3 t _x9 _x22 h5 h1)
  exact c708 h _x2 h7 h4 _x26 h6 h2
theorem c4084 (_x9 : ¬ p 1 3) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4069 h t _x19 _x22 _x10 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h2 : ¬ p 2 6 := fun t => c4076 h t _x9 _x19 _x22 _x10 _x5 _x4 _x3 _x2
  have h3 : ¬ p 5 7 := fun t => c4080 h t _x9 _x19 _x22 _x10 _x5 _x4 _x3 _x2
  have h4 : ¬ p 5 6 := fun t => c4083 h t _x9 _x19 _x22 _x10 _x5 _x4 _x3 _x2
  have h5 : p 0 1 := Classical.byContradiction (fun t => c1371 h h1 t _x9 _x22 h3 h4)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c2523 h t _x10 _x19 _x22 h3 h4)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c2519 h _x10 _x9 _x22 h3 h4 t)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c2367 h _x9 t h2 h4 h3 _x22)
  have h9 : ¬ p 2 5 := fun t => c714 h _x5 h5 h6 h7 h0 t
  have h10 : ¬ p 1 5 := fun t => c740 h _x5 _x2 h0 h7 h6 t
  have h11 : ¬ p 3 6 := fun t => c226 h _x4 _x3 t h6 h8 h0
  exact c2139 h h10 _x10 _x19 h11 h2 h9
theorem c4085 (_x25 : p 4 7) (_x26 : ¬ p 5 6) (_x27 : p 5 7) (_x7 : p 0 7) (_x17 : p 2 6) (_x9 : p 1 3) (_x15 : p 2 4) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 5 := fun t => c1656 h _x3 _x2 _x15 _x25 _x27 t
  have h1 : ¬ p 1 2 := fun t => c326 h _x7 _x3 _x9 t _x15 _x25
  have h2 : ¬ p 2 3 := fun t => c1684 h _x5 _x3 t _x15 _x25 _x27
  have h3 : ¬ p 4 6 := fun t => c1908 h _x5 _x2 _x17 t _x25 _x27
  exact c2047 h _x10 h1 h2 h0 _x26 h3
theorem c4086 (_x27 : p 5 7) (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h1 : p 1 3 := Classical.byContradiction (fun t => c4084 h t _x19 _x22 _x10 _x5 _x4 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4069 h t _x19 _x22 _x10 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 1 6 := fun t => c212 h _x4 _x3 h1 t _x17 h2
  have h4 : p 0 7 := Classical.byContradiction (fun t => c1359 h t h0 h3 _x10 _x19 _x22)
  have h5 : ¬ p 5 6 := fun t => c1922 h h4 _x4 h2 _x17 t _x27
  have h6 : ¬ p 4 7 := fun t => c4085 h t h5 _x27 h4 _x17 h1 h2 _x10 _x5 _x3 _x2
  have h7 : p 1 5 := Classical.byContradiction (fun t => c3931 h t h6 _x17 _x27 _x19 h2 _x22 _x10 h5 _x5 _x4 _x3)
  have h8 : ¬ p 2 5 := fun t => c92 h _x4 _x3 h1 h7 t h2
  have h9 : ¬ p 2 7 := fun t => c564 h _x3 _x2 t _x27 h7 h1
  exact c2463 h h3 _x10 h6 h9 h8 h5
theorem c4087 (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c4084 h t _x19 _x22 _x10 _x5 _x4 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4069 h t _x19 _x22 _x10 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 1 6 := fun t => c212 h _x4 _x3 h0 t _x17 h1
  have h3 : ¬ p 5 7 := fun t => c4086 h t _x17 _x19 _x22 _x10 _x5 _x4 _x3 _x2
  have h4 : ¬ p 5 6 := fun t => c4075 h t h3 _x17 _x19 _x22 _x10 _x5 _x4 _x3 _x2
  exact c2523 h h2 _x10 _x19 _x22 h3 h4
theorem c4088 (_x12 : p 1 6) (_x26 : p 5 6) (_x27 : p 5 7) (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x19 : ¬ p 3 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 0 7 := fun t => c1394 h t _x3 _x9 _x12 _x26 _x27
  have h2 : ¬ p 2 3 := fun t => c424 h _x5 _x2 t _x9 _x12 _x26
  exact c1813 h h1 _x6 _x17 h2 _x19 h0
theorem c4089 (_x26 : p 5 6) (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c4087 h t _x19 _x22 _x10 _x5 _x4 _x3 _x2
  have h1 : p 1 3 := Classical.byContradiction (fun t => c4084 h t _x19 _x22 _x10 _x5 _x4 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4069 h t _x19 _x22 _x10 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h4 : ¬ p 1 6 := fun t => c4088 h t _x26 _x27 h0 h1 _x19 h3 _x5 _x3 _x2
  have h5 : p 2 7 := Classical.byContradiction (fun t => c2331 h h4 _x10 _x19 _x22 t h0)
  have h6 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t _x27 h5 h2
  have h7 : ¬ p 4 6 := fun t => c1920 h _x4 _x2 h5 _x27 _x26 t
  have h8 : ¬ p 1 2 := fun t => c568 h _x5 _x3 h1 t h5 _x27
  have h9 : p 1 5 := Classical.byContradiction (fun t => c2081 h t h8 h0 h7 _x19 h6)
  exact c564 h _x3 _x2 h5 _x27 h9 h1
theorem c4090 (_x11 : ¬ p 1 5) (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c4089 h t _x27 _x19 _x22 _x10 _x5 _x4 _x3 _x2
  have h1 : ¬ p 2 6 := fun t => c4087 h t _x19 _x22 _x10 _x5 _x4 _x3 _x2
  have h2 : p 1 3 := Classical.byContradiction (fun t => c4084 h t _x19 _x22 _x10 _x5 _x4 _x3 _x2)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4069 h t _x19 _x22 _x10 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h5 : p 2 3 := Classical.byContradiction (fun t => c2135 h _x11 _x10 _x19 t h1 h0)
  have h6 : ¬ p 4 7 := fun t => c1684 h _x5 _x3 h5 h3 t _x27
  have h7 : ¬ p 1 7 := fun t => c544 h _x5 _x2 h5 h2 t _x27
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1509 h t h4 h0 _x11 _x10 h6)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c2537 h _x11 _x10 h6 _x22 t h0)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c2465 h _x11 _x10 h6 t h1 h0)
  have h11 : p 4 6 := Classical.byContradiction (fun t => c2551 h h7 _x11 h0 t _x19 _x22)
  exact c1808 h h8 _x4 h11 h9 h5 h10
theorem c4091 (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c4087 h t _x19 _x22 _x10 _x5 _x4 _x3 _x2
  have h1 : p 1 3 := Classical.byContradiction (fun t => c4084 h t _x19 _x22 _x10 _x5 _x4 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4069 h t _x19 _x22 _x10 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 5 6 := fun t => c4089 h t _x27 _x19 _x22 _x10 _x5 _x4 _x3 _x2
  have h4 : p 1 5 := Classical.byContradiction (fun t => c4090 h t _x27 _x19 _x22 _x10 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 2 3 := fun t => c116 h _x5 _x4 h2 t h1 h4
  have h6 : ¬ p 4 5 := fun t => c76 h _x3 _x2 h2 t h4 h1
  have h7 : ¬ p 4 7 := fun t => c1232 h _x4 _x3 h1 h4 _x27 t
  exact c2585 h h0 h5 _x22 h7 h6 h3
theorem c4092 (_x26 : p 5 6) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c4091 h t _x19 _x22 _x10 _x5 _x4 _x3 _x2
  have h1 : ¬ p 2 6 := fun t => c4087 h t _x19 _x22 _x10 _x5 _x4 _x3 _x2
  have h2 : p 1 3 := Classical.byContradiction (fun t => c4084 h t _x19 _x22 _x10 _x5 _x4 _x3 _x2)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4069 h t _x19 _x22 _x10 _x5 _x4 _x3 _x2)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c4074 h t _x26 h0 _x19 _x22 _x10 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 2 5 := fun t => c92 h _x4 _x3 h2 h4 t h3
  have h6 : ¬ p 4 6 := fun t => c1112 h _x4 _x3 h2 h4 _x26 t
  exact c2625 h h1 h5 h0 _x22 _x19 h6
theorem c4093 (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4069 h t _x19 _x22 _x10 _x5 _x4 _x3 _x2)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c4084 h t _x19 _x22 _x10 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 2 6 := fun t => c4087 h t _x19 _x22 _x10 _x5 _x4 _x3 _x2
  have h4 : ¬ p 5 7 := fun t => c4091 h t _x19 _x22 _x10 _x5 _x4 _x3 _x2
  have h5 : ¬ p 5 6 := fun t => c4092 h t _x19 _x22 _x10 _x5 _x4 _x3 _x2
  have h6 : p 1 6 := Classical.byContradiction (fun t => c2523 h t _x10 _x19 _x22 h4 h5)
  have h7 : ¬ p 4 6 := fun t => c196 h _x3 _x2 h1 t h6 h2
  have h8 : p 2 5 := Classical.byContradiction (fun t => c2625 h h3 t h4 _x22 _x19 h7)
  have h9 : ¬ p 1 5 := fun t => c92 h _x4 _x3 h2 t h8 h1
  have h10 : p 2 3 := Classical.byContradiction (fun t => c2135 h h9 _x10 _x19 t h3 h5)
  have h11 : p 1 7 := Classical.byContradiction (fun t => c2551 h t h9 h5 h7 _x19 _x22)
  have h12 : p 0 7 := Classical.byContradiction (fun t => c1505 h t h0 h7 _x10 h9 h4)
  exact c356 h h12 _x4 h1 h10 h2 h11
theorem c4094 (_x26 : p 5 6) (_x27 : p 5 7) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c4093 h t _x22 _x10 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h2 : ¬ p 4 5 := fun t => c1560 h _x3 _x2 _x17 _x26 t h0
  have h3 : ¬ p 2 4 := fun t => c1576 h _x5 _x3 h0 t _x17 _x26
  have h4 : p 2 7 := Classical.byContradiction (fun t => c2237 h h1 _x9 _x22 t h3 h2)
  exact c4044 h h4 _x27 _x17 _x9 h3 _x22 _x10 _x5 _x4 _x3 _x2
theorem c4095 (_x11 : ¬ p 1 5) (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x27 : p 5 7) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c3717 h t _x17 _x15 _x11 _x26 _x10 _x22 _x19 _x9 _x5 _x4)
  have h1 : ¬ p 2 3 := fun t => c1636 h _x5 _x2 t _x19 h0 _x27
  have h2 : ¬ p 4 6 := fun t => c1908 h _x5 _x2 _x17 t h0 _x27
  exact c2091 h _x11 _x9 h1 _x15 h2 _x26
theorem c4096 (_x24 : ¬ p 4 6) (_x11 : p 1 5) (_x18 : ¬ p 2 7) (_x15 : ¬ p 2 4) (_x27 : p 5 7) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x2 : p 0 2) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1365 h t _x6 _x24 _x10 _x9 _x22)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c2319 h t _x9 _x22 _x18 _x15 _x24)
  exact c1018 h h0 _x2 _x17 h1 _x11 _x27
theorem c4097 (_x15 : ¬ p 2 4) (_x27 : p 5 7) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c4094 h t _x27 _x17 _x9 _x22 _x10 _x5 _x4 _x3 _x2
  have h1 : p 3 4 := Classical.byContradiction (fun t => c4093 h t _x22 _x10 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h3 : ¬ p 2 7 := fun t => c4044 h t _x27 _x17 _x9 _x15 _x22 _x10 _x5 _x4 _x3 _x2
  have h4 : p 1 5 := Classical.byContradiction (fun t => c4095 h t _x15 h0 _x27 _x17 _x9 h1 _x22 _x10 _x5 _x4 _x2)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c4096 h t h4 h3 _x15 _x27 _x17 _x9 _x22 _x10 h2 _x2)
  have h6 : ¬ p 2 5 := fun t => c1580 h _x5 _x3 h1 h5 _x17 t
  have h7 : ¬ p 1 6 := fun t => c1124 h _x5 _x3 h1 h5 t h4
  exact c2391 h h7 _x9 _x22 h3 h6 h0
theorem c4098 (_x7 : p 0 7) (_x15 : p 2 4) (_x26 : ¬ p 5 6) (_x27 : p 5 7) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 7 := fun t => c1696 h _x5 _x3 _x19 _x15 t _x27
  have h1 : ¬ p 2 5 := fun t => c1694 h _x7 _x3 _x19 _x15 t _x27
  have h2 : ¬ p 3 5 := fun t => c1646 h _x7 _x2 _x15 _x19 t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c2391 h t _x9 _x22 h0 h1 _x26)
  have h4 : ¬ p 0 1 := fun t => c160 h _x3 t h3 _x17 _x15 _x19
  have h5 : ¬ p 1 7 := fun t => c1020 h _x5 _x2 _x17 h3 t _x27
  exact c1385 h _x6 h4 h5 _x22 h2 _x26
theorem c4099 (_x27 : p 5 7) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c4093 h t _x22 _x10 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h2 : ¬ p 5 6 := fun t => c4094 h t _x27 _x17 _x9 _x22 _x10 _x5 _x4 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4097 h t _x27 _x17 _x9 _x22 _x10 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 2 7 := fun t => c1696 h _x5 _x3 h0 h3 t _x27
  have h5 : ¬ p 0 7 := fun t => c4098 h t h3 h2 _x27 _x17 _x9 h0 _x22 h1 _x5 _x3 _x2
  have h6 : p 4 6 := Classical.byContradiction (fun t => c1365 h h5 h1 t _x10 _x9 _x22)
  have h7 : ¬ p 2 5 := fun t => c1580 h _x5 _x3 h0 h6 _x17 t
  have h8 : ¬ p 4 7 := fun t => c1908 h _x5 _x2 _x17 h6 t _x27
  have h9 : ¬ p 1 6 := fun t => c3936 h h8 h6 _x17 t h3 _x22 _x10 h2 _x5 _x4 _x3
  exact c2391 h h9 _x9 _x22 h4 h7 h2
theorem c4100 (_x26 : p 5 6) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c4099 h t _x17 _x9 _x22 _x10 _x5 _x4 _x3 _x2
  have h1 : p 3 4 := Classical.byContradiction (fun t => c4093 h t _x22 _x10 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 4 5 := fun t => c1560 h _x3 _x2 _x17 _x26 t h1
  have h3 : ¬ p 3 5 := fun t => c1558 h _x4 _x2 _x17 _x26 t h1
  have h4 : ¬ p 2 3 := fun t => c1608 h _x5 _x4 h1 t _x17 _x26
  have h5 : ¬ p 2 4 := fun t => c1576 h _x5 _x3 h1 t _x17 _x26
  have h6 : p 1 2 := Classical.byContradiction (fun t => c2171 h _x10 t h4 _x22 h0 h2)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c2235 h _x10 _x9 h3 h0 t h5)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c2247 h t _x10 h5 h4 _x22 h0)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c2209 h t _x9 h4 h5 h2 h0)
  have h10 : ¬ p 3 6 := fun t => c416 h _x3 _x2 h6 h8 _x26 t
  have h11 : ¬ p 0 1 := fun t => c1004 h _x5 t h9 h7 _x17 _x26
  exact c3589 h h9 _x10 h10 h7 _x4 _x2 h11 _x3 h8 _x26
theorem c4101 (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c4093 h t _x22 _x10 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h2 : ¬ p 5 7 := fun t => c4099 h t _x17 _x9 _x22 _x10 _x5 _x4 _x3 _x2
  have h3 : ¬ p 5 6 := fun t => c4100 h t _x17 _x9 _x22 _x10 _x5 _x4 _x3 _x2
  have h4 : p 0 1 := Classical.byContradiction (fun t => c1371 h h1 t _x9 _x22 h2 h3)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c2519 h _x10 _x9 _x22 h2 h3 t)
  have h6 : ¬ p 2 5 := fun t => c1580 h _x5 _x3 h0 h5 _x17 t
  have h7 : ¬ p 1 2 := fun t => c132 h _x3 h4 t _x17 h5 h0
  have h8 : p 2 4 := Classical.byContradiction (fun t => c2243 h _x10 _x9 _x22 h2 h6 t)
  have h9 : ¬ p 1 6 := fun t => c160 h _x3 h4 t _x17 h8 h0
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1045 h t h1 h9 h7 h6 h2)
  have h11 : p 2 7 := Classical.byContradiction (fun t => c2391 h h9 _x9 _x22 t h6 h3)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c2359 h h9 h7 h6 h2 _x22 t)
  exact c1802 h h10 _x4 h0 h12 _x17 h11
theorem c4102 (_x26 : p 5 6) (_x27 : p 5 7) (_x17 : ¬ p 2 6) (_x9 : ¬ p 1 3) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : ¬ p 2 4 := fun t => c4078 h _x26 _x27 _x17 _x9 t _x22 _x10 _x6 _x4 _x3 _x2
  have h3 : p 2 5 := Classical.byContradiction (fun t => c2241 h h0 _x9 _x22 h1 h2 t)
  have h4 : ¬ p 4 6 := fun t => c1548 h _x3 _x2 h3 _x26 t _x19
  have h5 : ¬ p 3 6 := fun t => c1546 h _x4 _x2 h3 _x26 t _x19
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1365 h t _x6 h4 _x10 _x9 _x22)
  exact c3731 h h2 h5 h1 _x27 h0 _x26 _x22 _x19 _x9 h6 _x3 _x2
theorem c4103 (_x15 : ¬ p 2 4) (_x27 : p 5 7) (_x9 : ¬ p 1 3) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h1 : p 3 4 := Classical.byContradiction (fun t => c4093 h t _x22 _x10 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 2 6 := fun t => c4101 h t _x9 _x22 _x10 _x5 _x4 _x3 _x2
  have h3 : ¬ p 5 6 := fun t => c4102 h t _x27 h2 _x9 h1 _x22 _x10 h0 _x4 _x3 _x2
  have h4 : p 3 5 := Classical.byContradiction (fun t => c2115 h _x10 _x9 t h3 h2 _x15)
  have h5 : ¬ p 2 7 := fun t => c1678 h _x4 _x2 t _x27 h4 h1
  have h6 : p 4 6 := Classical.byContradiction (fun t => c2321 h _x10 _x9 _x22 h5 h2 t)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c607 h h0 t _x9 _x22 h5 h2)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c2393 h t _x9 _x22 h5 h2 h3)
  have h9 : ¬ p 1 6 := fun t => c1098 h _x5 h7 t h6 h1 h4
  have h10 : ¬ p 4 7 := fun t => c1212 h _x3 h7 h8 _x27 t h1
  exact c2323 h h9 _x9 _x22 h10 _x15 h2
theorem c4104 (_x27 : p 5 7) (_x9 : ¬ p 1 3) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c4101 h t _x9 _x22 _x10 _x5 _x4 _x3 _x2
  have h1 : p 3 4 := Classical.byContradiction (fun t => c4093 h t _x22 _x10 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h3 : ¬ p 5 6 := fun t => c4102 h t _x27 h0 _x9 h1 _x22 _x10 h2 _x4 _x3 _x2
  have h4 : p 2 4 := Classical.byContradiction (fun t => c4103 h t _x27 _x9 _x22 _x10 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 2 7 := fun t => c1696 h _x5 _x3 h1 h4 t _x27
  have h6 : p 4 6 := Classical.byContradiction (fun t => c2321 h _x10 _x9 _x22 h5 h0 t)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c607 h h2 t _x9 _x22 h5 h0)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c2393 h t _x9 _x22 h5 h0 h3)
  have h9 : ¬ p 2 5 := fun t => c40 h _x3 h7 h8 t h4 h1
  have h10 : ¬ p 1 6 := fun t => c1124 h _x5 _x3 h1 h6 t h8
  exact c2391 h h10 _x9 _x22 h5 h9 h3
theorem c4105 (_x15 : ¬ p 2 4) (_x26 : p 5 6) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x9 : ¬ p 1 3) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2243 h _x10 _x9 _x22 _x27 t _x15)
  have h1 : ¬ p 4 6 := fun t => c1548 h _x3 _x2 h0 _x26 t _x19
  have h2 : ¬ p 3 6 := fun t => c1546 h _x4 _x2 h0 _x26 t _x19
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1365 h t _x6 h1 _x10 _x9 _x22)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c2321 h _x10 _x9 _x22 t _x17 h1)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c2599 h _x17 _x15 t _x27 _x22 h2)
  exact c1698 h h3 _x3 _x19 h5 h0 h4
theorem c4106 (_x11 : ¬ p 1 5) (_x21 : ¬ p 3 6) (_x15 : p 2 4) (_x26 : p 5 6) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x9 : ¬ p 1 3) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c2387 h _x11 _x9 _x21 _x17 t _x27)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c2531 h _x11 _x10 t _x21 _x22 _x27)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1433 h t _x6 _x21 _x9 _x11 _x27)
  exact c1952 h h2 _x5 _x26 h1 _x15 h0
theorem c4107 (_x26 : p 5 6) (_x9 : ¬ p 1 3) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c4104 h t _x9 _x22 _x10 _x5 _x4 _x3 _x2
  have h1 : ¬ p 2 6 := fun t => c4101 h t _x9 _x22 _x10 _x5 _x4 _x3 _x2
  have h2 : p 3 4 := Classical.byContradiction (fun t => c4093 h t _x22 _x10 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h4 : p 2 4 := Classical.byContradiction (fun t => c4105 h t _x26 h0 h1 _x9 h2 _x22 _x10 h3 _x4 _x3 _x2)
  have h5 : ¬ p 3 6 := fun t => c1528 h _x5 _x2 h4 h2 t _x26
  have h6 : p 1 5 := Classical.byContradiction (fun t => c4106 h t h5 h4 _x26 h0 h1 _x9 _x22 _x10 h3 _x5)
  have h7 : ¬ p 1 2 := fun t => c104 h _x5 _x3 h2 h4 t h6
  have h8 : p 0 7 := Classical.byContradiction (fun t => c665 h t h3 h1 h7 _x9 _x22)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c2291 h _x10 h7 h1 h5 _x22 t)
  have h10 : ¬ p 1 7 := fun t => c1244 h _x5 _x3 h2 h9 t h6
  have h11 : p 2 5 := Classical.byContradiction (fun t => c2385 h h10 _x9 h5 h1 t h0)
  have h12 : p 3 5 := Classical.byContradiction (fun t => c2361 h h10 h7 h1 h5 t h0)
  exact c1658 h h8 _x2 h11 h12 h2 h9
theorem c4108 (_x9 : ¬ p 1 3) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c4093 h t _x22 _x10 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h2 : ¬ p 2 6 := fun t => c4101 h t _x9 _x22 _x10 _x5 _x4 _x3 _x2
  have h3 : ¬ p 5 7 := fun t => c4104 h t _x9 _x22 _x10 _x5 _x4 _x3 _x2
  have h4 : ¬ p 5 6 := fun t => c4107 h t _x9 _x22 _x10 _x5 _x4 _x3 _x2
  have h5 : p 0 1 := Classical.byContradiction (fun t => c1371 h h1 t _x9 _x22 h3 h4)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c2519 h _x10 _x9 _x22 h3 h4 t)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c2367 h _x9 t h2 h4 h3 _x22)
  have h8 : ¬ p 1 6 := fun t => c180 h _x3 _x2 h7 t h6 h0
  have h9 : p 2 5 := Classical.byContradiction (fun t => c2395 h h8 _x9 _x22 h3 t h2)
  have h10 : ¬ p 4 5 := fun t => c12 h _x3 h5 h7 h9 t h0
  have h11 : p 2 3 := Classical.byContradiction (fun t => c2099 h _x10 _x9 t h2 h4 h10)
  have h12 : p 4 7 := Classical.byContradiction (fun t => c2513 h h8 _x9 _x22 t h10 h4)
  have h13 : p 0 7 := Classical.byContradiction (fun t => c1501 h t h1 h8 _x10 h10 h3)
  exact c242 h h13 h5 h7 h11 h0 h12
theorem c4109 (_x26 : p 5 6) (_x27 : p 5 7) (_x17 : p 2 6) (_x9 : p 1 3) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 7 := fun t => c1912 h _x4 _x2 _x17 _x26 _x27 t
  have h1 : ¬ p 4 5 := fun t => c1560 h _x3 _x2 _x17 _x26 t _x19
  have h2 : ¬ p 2 3 := fun t => c1608 h _x5 _x4 _x19 t _x17 _x26
  have h3 : ¬ p 1 2 := fun t => c448 h _x5 _x3 _x9 t _x17 _x26
  have h4 : ¬ p 1 5 := fun t => c444 h _x3 _x2 _x17 _x26 t _x9
  exact c2169 h h4 h3 h2 _x22 h0 h1
theorem c4110 (_x24 : ¬ p 4 6) (_x11 : ¬ p 1 5) (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x13 : ¬ p 1 7) (_x27 : p 5 7) (_x12 : ¬ p 1 6) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x5 : p 0 5) (_x4 : p 0 4) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c2479 h _x13 _x11 _x26 _x24 _x15 t)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2349 h _x13 _x12 _x24 _x15 t _x22)
  exact c1728 h _x5 _x4 _x19 h1 h0 _x27
theorem c4111 (_x24 : p 4 6) (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x17 : p 2 6) (_x9 : p 1 3) (_x19 : p 3 4) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 5 := fun t => c1580 h _x5 _x3 _x19 _x24 _x17 t
  have h1 : ¬ p 0 1 := fun t => c140 h _x2 t _x9 _x19 _x24 _x17
  exact c685 h _x6 h1 _x10 _x15 h0 _x26
theorem c4112 (_x15 : ¬ p 2 4) (_x27 : p 5 7) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c4093 h t _x22 _x10 _x5 _x4 _x3 _x2)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c4108 h t _x22 _x10 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c4109 h t _x27 _x17 h1 h0 _x22 _x5 _x4 _x3 _x2
  have h3 : ¬ p 1 7 := fun t => c1272 h _x5 _x4 h0 h1 t _x27
  have h4 : ¬ p 1 6 := fun t => c198 h _x4 _x2 _x17 t h1 h0
  have h5 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h6 : ¬ p 4 6 := fun t => c4111 h t _x15 h2 _x17 h1 h0 _x10 h5 _x5 _x3 _x2
  have h7 : p 3 5 := Classical.byContradiction (fun t => c2533 h h3 _x10 h6 h2 t _x22)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c4110 h h6 t _x15 h2 h3 _x27 h4 h0 _x22 _x5 _x4)
  have h9 : ¬ p 2 7 := fun t => c1678 h _x4 _x2 t _x27 h7 h0
  have h10 : ¬ p 3 6 := fun t => c442 h _x5 _x2 _x17 t h1 h8
  have h11 : ¬ p 1 2 := fun t => c58 h _x4 _x2 t h8 h7 h0
  exact c2299 h _x10 h11 h9 _x22 h10 h6
theorem c4113 (_x20 : p 3 5) (_x11 : ¬ p 1 5) (_x15 : p 2 4) (_x26 : ¬ p 5 6) (_x27 : p 5 7) (_x19 : p 3 4) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 7 := fun t => c1656 h _x3 _x2 _x15 t _x27 _x20
  have h1 : ¬ p 0 7 := fun t => c1646 h t _x2 _x15 _x19 _x20 _x27
  exact c1509 h h1 _x6 _x26 _x11 _x10 h0
theorem c4114 (_x27 : p 5 7) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c4108 h t _x22 _x10 _x5 _x4 _x3 _x2)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c4093 h t _x22 _x10 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 1 6 := fun t => c198 h _x4 _x2 _x17 t h0 h1
  have h3 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h4 : ¬ p 1 7 := fun t => c1272 h _x5 _x4 h1 h0 t _x27
  have h5 : ¬ p 5 6 := fun t => c4109 h t _x27 _x17 h0 h1 _x22 _x5 _x4 _x3 _x2
  have h6 : p 2 4 := Classical.byContradiction (fun t => c4112 h t _x27 _x17 _x22 _x10 _x5 _x4 _x3 _x2)
  have h7 : ¬ p 1 5 := fun t => c74 h _x5 _x2 h6 h1 h0 t
  have h8 : ¬ p 3 5 := fun t => c4113 h t h7 h6 h5 _x27 h1 _x10 h3 _x3 _x2
  have h9 : p 4 6 := Classical.byContradiction (fun t => c2533 h h4 _x10 t h5 h8 _x22)
  have h10 : p 4 7 := Classical.byContradiction (fun t => c2535 h h2 _x10 t _x22 h8 h5)
  exact c1908 h _x5 _x2 _x17 h9 h10 _x27
theorem c4115 (_x26 : p 5 6) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c4114 h t _x17 _x22 _x10 _x5 _x4 _x3 _x2
  have h1 : p 1 3 := Classical.byContradiction (fun t => c4108 h t _x22 _x10 _x5 _x4 _x3 _x2)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c4093 h t _x22 _x10 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 4 5 := fun t => c1560 h _x3 _x2 _x17 _x26 t h2
  have h4 : ¬ p 2 3 := fun t => c1608 h _x5 _x4 h2 t _x17 _x26
  have h5 : ¬ p 1 2 := fun t => c448 h _x5 _x3 h1 t _x17 _x26
  exact c2171 h _x10 h5 h4 _x22 h0 h3
theorem c4116 (_x15 : ¬ p 2 4) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c4115 h t _x17 _x22 _x10 _x5 _x4 _x3 _x2
  have h1 : ¬ p 5 7 := fun t => c4114 h t _x17 _x22 _x10 _x5 _x4 _x3 _x2
  have h2 : p 1 3 := Classical.byContradiction (fun t => c4108 h t _x22 _x10 _x5 _x4 _x3 _x2)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c4093 h t _x22 _x10 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 1 6 := fun t => c198 h _x4 _x2 _x17 t h2 h3
  have h5 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h6 : p 2 7 := Classical.byContradiction (fun t => c2451 h h4 _x10 _x15 t h1 h0)
  have h7 : ¬ p 4 6 := fun t => c4111 h t _x15 h0 _x17 h2 h3 _x10 h5 _x5 _x3 _x2
  have h8 : ¬ p 1 7 := fun t => c318 h _x4 _x2 h6 t h2 h3
  have h9 : p 1 2 := Classical.byContradiction (fun t => c2425 h h8 t _x15 h7 h0 h1)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c2489 h h8 h4 h7 _x15 t h1)
  exact c118 h _x5 _x4 h3 h2 h9 h10
theorem c4117 (_x24 : ¬ p 4 6) (_x15 : p 2 4) (_x26 : ¬ p 5 6) (_x27 : ¬ p 5 7) (_x17 : p 2 6) (_x9 : p 1 3) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 5 := fun t => c74 h _x5 _x2 _x15 _x19 _x9 t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1505 h t _x6 _x24 _x10 h0 _x27)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c2531 h h0 _x10 _x24 t _x22 _x27)
  have h3 : ¬ p 1 7 := fun t => c314 h h1 _x2 _x15 _x19 _x9 t
  have h4 : ¬ p 3 5 := fun t => c1604 h _x5 _x4 _x15 _x17 h2 t
  exact c2533 h h3 _x10 _x24 _x26 h4 _x22
theorem c4118 (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c4108 h t _x22 _x10 _x5 _x4 _x3 _x2)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c4093 h t _x22 _x10 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h3 : ¬ p 1 6 := fun t => c198 h _x4 _x2 _x17 t h0 h1
  have h4 : ¬ p 5 7 := fun t => c4114 h t _x17 _x22 _x10 _x5 _x4 _x3 _x2
  have h5 : ¬ p 5 6 := fun t => c4115 h t _x17 _x22 _x10 _x5 _x4 _x3 _x2
  have h6 : p 2 4 := Classical.byContradiction (fun t => c4116 h t _x17 _x22 _x10 _x5 _x4 _x3 _x2)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c4117 h t h6 h5 h4 _x17 h0 h1 _x22 _x10 h2 _x5 _x4 _x2)
  have h8 : ¬ p 2 5 := fun t => c1580 h _x5 _x3 h1 h7 _x17 t
  have h9 : ¬ p 3 5 := fun t => c1554 h _x5 _x2 _x17 h7 h1 t
  have h10 : ¬ p 0 1 := fun t => c140 h _x2 t h0 h1 h7 _x17
  have h11 : ¬ p 1 2 := fun t => c208 h _x4 _x3 h0 t _x17 h7
  have h12 : p 0 7 := Classical.byContradiction (fun t => c1045 h t h2 h3 h11 h8 h4)
  have h13 : p 1 7 := Classical.byContradiction (fun t => c1385 h h2 h10 t _x22 h9 h5)
  exact c314 h h12 _x2 h6 h1 h0 h13
theorem c4119 (_x15 : ¬ p 2 4) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x27 : p 5 7) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x4 : p 0 4) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c979 h t _x6 _x17 _x15 _x10 _x13)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c2325 h _x13 _x10 _x15 _x17 t _x22)
  exact c1994 h h0 _x4 _x19 h1 _x26 _x27
theorem c4120 (_x26 : p 5 6) (_x27 : p 5 7) (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c1272 h _x5 _x4 _x19 _x9 t _x27
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : ¬ p 1 6 := fun t => c1152 h _x5 _x4 _x19 _x9 t _x26
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2339 h h2 _x10 h1 _x22 t _x17)
  have h4 : ¬ p 2 7 := fun t => c1728 h _x5 _x4 _x19 h3 t _x27
  have h5 : p 0 1 := Classical.byContradiction (fun t => c919 h _x6 t _x10 h1 h4 _x17)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c4119 h t _x26 h0 _x27 _x17 _x19 _x22 _x10 _x6 _x4)
  have h7 : ¬ p 3 6 := fun t => c1528 h _x5 _x2 h6 _x19 t _x26
  have h8 : ¬ p 1 5 := fun t => c74 h _x5 _x2 h6 _x19 _x9 t
  have h9 : ¬ p 2 5 := fun t => c18 h _x5 h5 _x9 _x19 h6 t
  exact c2399 h h2 h8 h9 h4 _x22 h7
theorem c4121 (_x15 : ¬ p 2 4) (_x27 : p 5 7) (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c4120 h t _x27 _x17 _x9 _x19 _x22 _x10 _x6 _x5 _x4 _x2
  have h1 : ¬ p 1 7 := fun t => c1272 h _x5 _x4 _x19 _x9 t _x27
  have h2 : p 0 7 := Classical.byContradiction (fun t => c979 h t _x6 _x17 _x15 _x10 h1)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c3712 h _x17 _x15 h1 _x27 t h0 _x22 _x19 _x5 _x2)
  exact c1270 h h2 _x4 _x19 _x9 h3 _x27
theorem c4122 (_x27 : p 5 7) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c4118 h t _x22 _x10 _x5 _x4 _x3 _x2
  have h1 : p 1 3 := Classical.byContradiction (fun t => c4108 h t _x22 _x10 _x5 _x4 _x3 _x2)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c4093 h t _x22 _x10 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h4 : ¬ p 1 7 := fun t => c1272 h _x5 _x4 h2 h1 t _x27
  have h5 : ¬ p 5 6 := fun t => c4120 h t _x27 h0 h1 h2 _x22 _x10 h3 _x5 _x4 _x2
  have h6 : p 2 4 := Classical.byContradiction (fun t => c4121 h t _x27 h0 h1 h2 _x22 _x10 h3 _x5 _x4 _x2)
  have h7 : ¬ p 2 7 := fun t => c1696 h _x5 _x3 h2 h6 t _x27
  have h8 : ¬ p 1 5 := fun t => c74 h _x5 _x2 h6 h2 h1 t
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2453 h h4 _x10 t h5 h0 h7)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c2405 h h4 h8 h5 h0 t _x22)
  have h11 : p 0 7 := Classical.byContradiction (fun t => c3941 h h8 h0 h7 _x27 h2 _x22 _x10 h5 t _x5)
  exact c1682 h h11 _x3 h10 h6 h9 _x27
theorem c4123 (_x11 : ¬ p 1 5) (_x15 : ¬ p 2 4) (_x26 : p 5 6) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 6 := fun t => c1152 h _x5 _x4 _x19 _x9 t _x26
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2247 h _x11 _x10 _x15 t _x22 _x27)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c3664 h t _x15 _x17 _x27 _x22 _x19 _x11 _x9 _x5 _x2)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c2483 h h0 _x11 _x27 t _x15 _x17)
  have h4 : ¬ p 4 6 := fun t => c1516 h _x5 _x2 h1 _x19 t _x26
  have h5 : ¬ p 1 7 := fun t => c304 h _x4 _x2 h1 _x9 t h3
  have h6 : ¬ p 2 5 := fun t => c1546 h _x4 _x2 t _x26 h2 _x19
  exact c2457 h h5 _x10 h4 _x17 h6 _x27
theorem c4124 (_x15 : ¬ p 2 4) (_x26 : p 5 6) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c4093 h t _x22 _x10 _x5 _x4 _x3 _x2)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c4108 h t _x22 _x10 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 1 6 := fun t => c1152 h _x5 _x4 h0 h1 t _x26
  have h3 : ¬ p 5 7 := fun t => c4122 h t _x22 _x10 _x5 _x4 _x3 _x2
  have h4 : ¬ p 2 6 := fun t => c4118 h t _x22 _x10 _x5 _x4 _x3 _x2
  have h5 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h6 : p 1 5 := Classical.byContradiction (fun t => c4123 h t _x15 _x26 h3 h4 h1 h0 _x22 _x10 _x5 _x4 _x2)
  have h7 : ¬ p 2 5 := fun t => c78 h _x4 _x2 t h6 h1 h0
  have h8 : ¬ p 4 6 := fun t => c1112 h _x4 _x3 h1 h6 _x26 t
  have h9 : p 4 7 := Classical.byContradiction (fun t => c2467 h h2 _x10 t h3 h7 h4)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c2603 h h7 _x15 h8 t _x22 h3)
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1961 h t h5 h8 _x15 h7 h3)
  exact c2022 h h11 _x5 _x26 h10 h0 h9
theorem c4125 (_x26 : p 5 6) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c4122 h t _x22 _x10 _x5 _x4 _x3 _x2
  have h1 : ¬ p 2 6 := fun t => c4118 h t _x22 _x10 _x5 _x4 _x3 _x2
  have h2 : p 1 3 := Classical.byContradiction (fun t => c4108 h t _x22 _x10 _x5 _x4 _x3 _x2)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c4093 h t _x22 _x10 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h5 : ¬ p 1 6 := fun t => c1152 h _x5 _x4 h3 h2 t _x26
  have h6 : p 2 4 := Classical.byContradiction (fun t => c4124 h t _x26 _x22 _x10 _x5 _x4 _x3 _x2)
  have h7 : ¬ p 3 6 := fun t => c1528 h _x5 _x2 h6 h3 t _x26
  have h8 : ¬ p 1 5 := fun t => c74 h _x5 _x2 h6 h3 h2 t
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2527 h h5 _x10 t h0 _x22 h7)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c2363 h h8 t h1 h7 _x22 h0)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c1375 h h4 t h8 h0 _x22 h7)
  have h12 : p 2 3 := Classical.byContradiction (fun t => c2411 h h5 h8 h0 _x22 t h1)
  exact c2 h _x5 h11 h10 h12 h3 h9
theorem c4126 (_x11 : ¬ p 1 5) (_x12 : p 1 6) (_x18 : ¬ p 2 7) (_x15 : ¬ p 2 4) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x2 : p 0 2) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2247 h _x11 _x10 _x15 t _x22 _x27)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c2459 h _x11 _x10 t _x17 _x18 _x27)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c991 h _x6 t _x11 _x27 _x18 _x17)
  exact c168 h _x2 h2 _x12 h1 _x19 h0
theorem c4127 (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c4125 h t _x22 _x10 _x5 _x4 _x3 _x2
  have h1 : ¬ p 5 7 := fun t => c4122 h t _x22 _x10 _x5 _x4 _x3 _x2
  have h2 : ¬ p 2 6 := fun t => c4118 h t _x22 _x10 _x5 _x4 _x3 _x2
  have h3 : p 1 3 := Classical.byContradiction (fun t => c4108 h t _x22 _x10 _x5 _x4 _x3 _x2)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c4093 h t _x22 _x10 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h6 : p 1 7 := Classical.byContradiction (fun t => c2449 h t _x10 _x15 h2 h0 h1)
  have h7 : ¬ p 2 7 := fun t => c318 h _x4 _x2 t h6 h3 h4
  have h8 : p 1 6 := Classical.byContradiction (fun t => c2451 h t _x10 _x15 h7 h1 h0)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c4126 h t h8 h7 _x15 h1 h2 h4 _x22 _x10 h5 _x2)
  have h10 : ¬ p 2 5 := fun t => c78 h _x4 _x2 t h9 h3 h4
  have h11 : ¬ p 4 7 := fun t => c1244 h _x5 _x3 h4 t h6 h9
  have h12 : ¬ p 3 6 := fun t => c1156 h _x5 _x4 h4 t h8 h9
  exact c2609 h h10 _x15 h11 _x22 h12 h0
theorem c4128 (_x24 : ¬ p 4 6) (_x15 : p 2 4) (_x26 : ¬ p 5 6) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 5 := fun t => c74 h _x5 _x2 _x15 _x19 _x9 t
  have h1 : p 2 7 := Classical.byContradiction (fun t => c2459 h h0 _x10 _x24 _x17 t _x27)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1505 h t _x6 _x24 _x10 h0 _x27)
  have h3 : ¬ p 0 1 := fun t => c258 h h2 t _x9 _x19 _x15 h1
  have h4 : ¬ p 1 7 := fun t => c318 h _x4 _x2 h1 t _x9 _x19
  have h5 : ¬ p 3 5 := fun t => c1748 h h2 _x5 t _x19 _x15 h1
  exact c1385 h _x6 h3 h4 _x22 h5 _x26
theorem c4129 (_x13 : p 1 7) (_x11 : ¬ p 1 5) (_x15 : p 2 4) (_x26 : ¬ p 5 6) (_x9 : p 1 3) (_x19 : p 3 4) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 7 := fun t => c314 h t _x2 _x15 _x19 _x9 _x13
  have h1 : ¬ p 4 7 := fun t => c316 h _x3 _x2 _x15 t _x13 _x9
  exact c1509 h h0 _x6 _x26 _x11 _x10 h1
theorem c4130 (_x18 : p 2 7) (_x7 : p 0 7) (_x13 : ¬ p 1 7) (_x15 : p 2 4) (_x26 : ¬ p 5 6) (_x9 : p 1 3) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x6 : ¬ p 0 6) (_x5 : p 0 5) : False := by
  have h0 : ¬ p 0 1 := fun t => c258 h _x7 t _x9 _x19 _x15 _x18
  have h1 : ¬ p 3 5 := fun t => c1748 h _x7 _x5 t _x19 _x15 _x18
  exact c1385 h _x6 h0 _x13 _x22 h1 _x26
theorem c4131 (_x18 : ¬ p 2 7) (_x13 : ¬ p 1 7) (_x14 : p 2 3) (_x11 : ¬ p 1 5) (_x15 : p 2 4) (_x26 : ¬ p 5 6) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c2453 h _x13 _x10 t _x26 _x17 _x18)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c991 h _x6 t _x11 _x27 _x18 _x17)
  exact c14 h _x5 h1 _x9 _x14 _x15 h0
theorem c4132 (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h1 : p 3 4 := Classical.byContradiction (fun t => c4093 h t _x22 _x10 _x5 _x4 _x3 _x2)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c4108 h t _x22 _x10 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 2 6 := fun t => c4118 h t _x22 _x10 _x5 _x4 _x3 _x2
  have h4 : ¬ p 5 7 := fun t => c4122 h t _x22 _x10 _x5 _x4 _x3 _x2
  have h5 : ¬ p 5 6 := fun t => c4125 h t _x22 _x10 _x5 _x4 _x3 _x2
  have h6 : p 2 4 := Classical.byContradiction (fun t => c4127 h t _x22 _x10 _x5 _x4 _x3 _x2)
  have h7 : ¬ p 1 5 := fun t => c74 h _x5 _x2 h6 h1 h2 t
  have h8 : p 4 6 := Classical.byContradiction (fun t => c4128 h t h6 h5 h4 h3 h2 h1 _x22 _x10 h0 _x5 _x4 _x2)
  have h9 : ¬ p 1 6 := fun t => c196 h _x3 _x2 h6 h8 t h2
  have h10 : p 2 3 := Classical.byContradiction (fun t => c2411 h h9 h7 h4 _x22 t h3)
  have h11 : ¬ p 1 7 := fun t => c4129 h t h7 h6 h5 h2 h1 _x10 h0 _x3 _x2
  have h12 : p 2 7 := Classical.byContradiction (fun t => c4131 h t h11 h10 h7 h6 h5 h4 h3 h2 _x10 h0 _x5)
  have h13 : ¬ p 0 7 := fun t => c4130 h h12 t h11 h6 h5 h2 h1 _x22 h0 _x5
  have h14 : p 3 5 := Classical.byContradiction (fun t => c1431 h h13 h0 h9 h7 t _x22)
  have h15 : p 1 2 := Classical.byContradiction (fun t => c1049 h h13 h0 h3 t h7 h4)
  exact c114 h _x5 _x4 h6 h15 h2 h14
theorem c4133 (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x26 : p 5 6) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c1840 h _x3 _x2 _x17 _x26 t _x22
  have h1 : ¬ p 2 7 := fun t => c1866 h _x5 _x3 _x22 t _x17 _x26
  have h2 : ¬ p 0 7 := fun t => c3808 h _x17 _x26 _x10 h0 _x15 _x22 _x9 t _x5 _x3 _x2
  have h3 : p 3 5 := Classical.byContradiction (fun t => c2235 h _x10 _x9 t h0 h1 _x15)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c2223 h t _x9 _x19 _x15 h1 h0)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c975 h h2 _x6 t _x10 _x15 h1)
  exact c440 h _x3 _x2 _x17 h5 h4 h3
theorem c4134 (_x27 : p 5 7) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x26 : p 5 6) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x22 : p 3 7) (_x6 : ¬ p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c137 h _x6 t _x9 _x19 _x15 _x17)
  have h1 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 4 6 := fun t => c1992 h _x4 _x3 _x22 _x27 _x26 t
  have h4 : ¬ p 1 6 := fun t => c1384 h _x3 h0 t _x26 _x27 _x22
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1357 h t _x6 h4 _x9 _x19 h2)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c2107 h h1 _x9 _x19 h3 _x17 t)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c2155 h h4 h1 t _x19 _x15 _x17)
  have h8 : ¬ p 3 6 := fun t => c1830 h h5 _x2 h6 _x26 t _x22
  have h9 : ¬ p 1 2 := fun t => c488 h _x3 h0 t h6 _x27 _x22
  have h10 : ¬ p 1 7 := fun t => c524 h _x2 h0 t _x22 h7 h6
  exact c2289 h h10 h9 _x17 h8 _x19 h2
theorem c4135 (_x11 : ¬ p 1 5) (_x15 : ¬ p 2 4) (_x26 : p 5 6) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h1 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 2 6 := fun t => c4133 h t _x15 _x26 _x19 _x9 h1 _x10 h0 _x5 _x3 _x2
  have h3 : ¬ p 5 7 := fun t => c4134 h t h2 _x15 _x26 _x19 _x9 h1 h0 _x4 _x3 _x2
  have h4 : p 2 7 := Classical.byContradiction (fun t => c2223 h _x11 _x9 _x19 _x15 t h3)
  have h5 : ¬ p 3 6 := fun t => c1844 h _x5 _x2 h4 h1 t _x26
  have h6 : p 2 5 := Classical.byContradiction (fun t => c2139 h _x11 _x10 _x19 h5 h2 t)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c2117 h _x11 _x9 h5 h2 _x15 t)
  exact c1712 h _x4 _x3 h1 h4 h6 h7
theorem c4136 (_x13 : p 1 7) (_x11 : p 1 5) (_x17 : ¬ p 2 6) (_x26 : p 5 6) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x22 : p 3 7) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 6 := fun t => c1410 h _x5 _x3 _x22 _x13 t _x26
  have h1 : ¬ p 4 5 := fun t => c1256 h _x4 _x3 _x22 _x13 _x11 t
  have h2 : ¬ p 2 5 := fun t => c552 h _x3 _x2 t _x11 _x13 _x22
  exact c2105 h h0 _x9 _x19 h1 h2 _x17
theorem c4137 (_x15 : ¬ p 2 4) (_x26 : p 5 6) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h2 : ¬ p 2 6 := fun t => c4133 h t _x15 _x26 _x19 _x9 h0 _x10 h1 _x5 _x3 _x2
  have h3 : p 0 1 := Classical.byContradiction (fun t => c137 h h1 t _x9 _x19 _x15 h2)
  have h4 : ¬ p 5 7 := fun t => c4134 h t h2 _x15 _x26 _x19 _x9 h0 h1 _x4 _x3 _x2
  have h5 : p 1 5 := Classical.byContradiction (fun t => c4135 h t _x15 _x26 _x19 _x9 _x10 _x5 _x4 _x3 _x2)
  have h6 : ¬ p 1 7 := fun t => c4136 h t h5 h2 _x26 _x19 _x9 h0 _x5 _x4 _x3 _x2
  have h7 : p 2 5 := Classical.byContradiction (fun t => c2221 h h6 _x9 _x19 _x15 t h4)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c979 h t h1 h2 _x15 _x10 h6)
  have h9 : ¬ p 3 6 := fun t => c1830 h h8 _x2 h7 _x26 t h0
  have h10 : ¬ p 2 7 := fun t => c508 h _x3 h3 h5 h7 t h0
  exact c2329 h h6 _x10 _x19 h9 h2 h10
theorem c4138 (_x17 : p 2 6) (_x26 : p 5 6) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4137 h t _x26 _x19 _x9 _x10 _x5 _x4 _x3 _x2)
  have h1 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h3 : ¬ p 5 7 := fun t => c1840 h _x3 _x2 _x17 _x26 t h1
  have h4 : ¬ p 2 7 := fun t => c1866 h _x5 _x3 h1 t _x17 _x26
  have h5 : ¬ p 3 5 := fun t => c1588 h _x4 _x3 t _x26 _x17 h0
  have h6 : p 1 2 := Classical.byContradiction (fun t => c2205 h _x10 t h4 h3 h5 _x19)
  have h7 : ¬ p 1 7 := fun t => c346 h _x4 _x3 h1 t h6 h0
  have h8 : ¬ p 1 6 := fun t => c768 h _x5 _x4 h0 h6 t _x26
  have h9 : p 4 6 := Classical.byContradiction (fun t => c2561 h h7 h8 t _x19 h5 h3)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1429 h t h2 h8 _x9 h5 h3)
  have h11 : ¬ p 1 5 := fun t => c728 h _x4 _x2 h6 t _x26 h9
  exact c3692 h _x17 _x26 h3 h11 h1 _x19 _x10 h10 _x5 _x3
theorem c4139 (_x27 : p 5 7) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x26 : p 5 6) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x22 : p 3 7) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 2 5 := fun t => c1716 h _x4 _x3 _x22 _x27 t _x15
  have h1 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h2 : ¬ p 4 6 := fun t => c1992 h _x4 _x3 _x22 _x27 _x26 t
  exact c2107 h h1 _x9 _x19 h2 _x17 h0
theorem c4140 (_x25 : p 4 7) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x26 : p 5 6) (_x19 : ¬ p 3 4) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 3 6 := fun t => c2010 h _x5 _x4 _x25 _x22 t _x26
  have h1 : ¬ p 2 5 := fun t => c1714 h _x5 _x3 _x22 _x25 _x15 t
  exact c2139 h _x11 _x10 _x19 h0 _x17 h1
theorem c4142 (_x8 : ¬ p 1 2) (_x25 : ¬ p 4 7) (_x11 : ¬ p 1 5) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x26 : p 5 6) (_x19 : ¬ p 3 4) (_x5 : p 0 5) (_x3 : p 0 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c2435 h _x11 _x8 _x17 t _x25 _x27)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2163 h _x11 _x8 t _x19 _x25 _x27)
  exact c1564 h _x5 _x3 h1 _x15 h0 _x26
theorem c4143 (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4137 h t _x26 _x19 _x9 _x10 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 2 6 := fun t => c4138 h t _x26 _x19 _x9 _x10 _x5 _x4 _x3 _x2
  have h3 : ¬ p 5 7 := fun t => c4139 h t h2 h1 _x26 _x19 _x9 h0 _x4 _x3
  have h4 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h5 : ¬ p 4 7 := fun t => c4140 h t _x11 h2 h1 _x26 _x19 h0 _x10 _x5 _x4 _x3
  have h6 : p 1 2 := Classical.byContradiction (fun t => c4142 h t h5 _x11 h3 h2 h1 _x26 _x19 _x5 _x3)
  have h7 : ¬ p 1 6 := fun t => c768 h _x5 _x4 h1 h6 t _x26
  have h8 : p 2 5 := Classical.byContradiction (fun t => c2467 h h7 _x10 h5 h3 t h2)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1357 h t h4 h7 _x9 _x19 h5)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c2555 h h7 _x11 h3 h5 _x19 t)
  exact c1830 h h9 _x2 h8 _x26 h10 h0
theorem c4144 (_x12 : p 1 6) (_x11 : p 1 5) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x26 : p 5 6) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x22 : p 3 7) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c4136 h t _x11 _x17 _x26 _x19 _x9 _x22 _x5 _x4 _x3 _x2
  have h1 : ¬ p 5 7 := fun t => c4139 h t _x17 _x15 _x26 _x19 _x9 _x22 _x4 _x3
  have h2 : ¬ p 1 2 := fun t => c768 h _x5 _x4 _x15 t _x12 _x26
  have h3 : ¬ p 4 6 := fun t => c740 h _x5 _x2 _x15 t _x12 _x11
  have h4 : p 2 7 := Classical.byContradiction (fun t => c2309 h h0 _x9 _x19 h3 _x17 t)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c2433 h h0 h2 _x17 h3 t h1)
  exact c1710 h _x5 _x3 _x22 h4 _x15 h5
theorem c4145 (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x13 : ¬ p 1 7) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x22 : p 3 7) (_x5 : p 0 5) (_x4 : p 0 4) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c2561 h _x13 _x12 _x24 _x19 t _x27)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c2309 h _x13 _x9 _x19 _x24 _x17 t)
  exact c1724 h _x5 _x4 _x15 h1 _x22 h0
theorem c4146 (_x26 : p 5 6) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4137 h t _x26 _x19 _x9 _x10 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 2 6 := fun t => c4138 h t _x26 _x19 _x9 _x10 _x5 _x4 _x3 _x2
  have h3 : ¬ p 5 7 := fun t => c4139 h t h2 h1 _x26 _x19 _x9 h0 _x4 _x3
  have h4 : p 1 5 := Classical.byContradiction (fun t => c4143 h t _x26 _x19 _x9 _x10 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 1 7 := fun t => c4136 h t h4 h2 _x26 _x19 _x9 h0 _x5 _x4 _x3 _x2
  have h6 : ¬ p 1 6 := fun t => c4144 h t h4 h2 h1 _x26 _x19 _x9 h0 _x5 _x4 _x3 _x2
  have h7 : p 4 6 := Classical.byContradiction (fun t => c4145 h t h6 h5 h3 h2 h1 _x19 _x9 h0 _x5 _x4)
  have h8 : ¬ p 4 7 := fun t => c1988 h _x5 _x3 h0 t h7 _x26
  have h9 : ¬ p 3 5 := fun t => c1536 h _x3 _x2 h1 h7 _x26 t
  have h10 : ¬ p 2 3 := fun t => c1564 h _x5 _x3 t h1 h7 _x26
  have h11 : ¬ p 1 2 := fun t => c728 h _x4 _x2 t h4 _x26 h7
  exact c2167 h _x10 h11 h10 h9 h3 h8
theorem c4147 (_x11 : ¬ p 1 5) (_x21 : ¬ p 3 6) (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2123 h _x10 _x9 _x21 _x26 t _x15)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2127 h _x11 _x10 _x15 t _x21 _x26)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c2055 h _x11 t _x15 _x19 _x21 _x26)
  have h3 : ¬ p 4 5 := fun t => c1644 h _x4 _x2 h1 _x22 _x27 t
  have h4 : ¬ p 0 1 := fun t => c488 h _x3 t h2 h0 _x27 _x22
  exact c1057 h _x6 h4 _x9 _x19 h3 _x26
theorem c4148 (_x27 : p 5 7) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c4146 h t _x19 _x9 _x10 _x5 _x4 _x3 _x2
  have h1 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h3 : ¬ p 3 6 := fun t => c1836 h _x5 _x2 _x17 t h1 _x27
  have h4 : p 2 5 := Classical.byContradiction (fun t => c2123 h _x10 _x9 h3 h0 t _x15)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c4147 h t h3 _x27 _x15 h0 _x19 _x9 h1 _x10 h2 _x4 _x3 _x2)
  have h6 : ¬ p 1 2 := fun t => c536 h _x3 _x2 t h5 _x27 h1
  have h7 : ¬ p 1 7 := fun t => c552 h _x3 _x2 h4 h5 t h1
  have h8 : p 0 1 := Classical.byContradiction (fun t => c125 h h2 t h6 _x15 _x19 h3)
  have h9 : ¬ p 4 6 := fun t => c700 h _x4 h8 h5 h4 _x17 t
  have h10 : ¬ p 2 7 := fun t => c508 h _x3 h8 h5 h4 t h1
  exact c2317 h h7 _x9 h3 h9 _x15 h10
theorem c4149 (_x11 : ¬ p 1 5) (_x27 : ¬ p 5 7) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x22 : p 3 7) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c2223 h _x11 _x9 _x19 _x15 t _x27)
  have h1 : ¬ p 4 6 := fun t => c1794 h _x4 _x3 _x22 h0 _x17 t
  have h2 : p 1 7 := Classical.byContradiction (fun t => c2497 h t _x9 _x19 h1 _x26 _x27)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2091 h _x11 _x9 t _x15 h1 _x26)
  have h4 : ¬ p 1 6 := fun t => c636 h _x3 _x2 _x17 t h2 _x22
  have h5 : p 2 5 := Classical.byContradiction (fun t => c2101 h h4 _x9 _x19 _x15 t _x26)
  have h6 : p 4 7 := Classical.byContradiction (fun t => c2499 h h4 _x9 _x19 t _x27 _x26)
  exact c1740 h _x5 _x4 h6 _x22 h3 h5
theorem c4150 (_x13 : p 1 7) (_x11 : p 1 5) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x22 : p 3 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 6 := fun t => c636 h _x3 _x2 _x17 t _x13 _x22
  have h1 : ¬ p 2 5 := fun t => c552 h _x3 _x2 t _x11 _x13 _x22
  exact c2101 h h0 _x9 _x19 _x15 h1 _x26
theorem c4151 (_x27 : ¬ p 5 7) (_x17 : p 2 6) (_x2 : p 0 2) (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x22 : p 3 7) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c4149 h t _x27 _x17 _x15 _x26 _x19 _x9 _x22 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 1 7 := fun t => c4150 h t h0 _x17 _x15 _x26 _x19 _x9 _x22 _x3 _x2
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2221 h h1 _x9 _x19 _x15 t _x27)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c2497 h h1 _x9 _x19 t _x26 _x27)
  have h4 : ¬ p 1 6 := fun t => c3847 h t h1 _x9 _x17 h0 _x27 _x15 _x5 _x4 _x3 _x2
  have h5 : ¬ p 4 7 := fun t => c1768 h _x3 _x2 _x17 h3 t _x22
  have h6 : ¬ p 3 5 := fun t => c1584 h _x4 _x3 t h2 _x17 h3
  exact c2565 h h1 h4 _x26 h6 _x19 h5
theorem c4152 (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c4146 h t _x19 _x9 _x10 _x5 _x4 _x3 _x2
  have h1 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 7 := fun t => c4148 h t _x17 _x15 _x19 _x9 _x10 _x5 _x4 _x3 _x2
  exact c4151 h h2 _x17 _x2 _x15 h0 _x19 _x9 h1 _x5 _x4 _x3
theorem c4153 (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c4146 h t _x19 _x9 _x10 _x5 _x4 _x3 _x2
  have h1 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h3 : ¬ p 2 6 := fun t => c4152 h t _x15 _x19 _x9 _x10 _x5 _x4 _x3 _x2
  have h4 : p 0 1 := Classical.byContradiction (fun t => c137 h h2 t _x9 _x19 _x15 h3)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c2115 h _x10 _x9 t h0 h3 _x15)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c2103 h t _x9 _x19 _x15 h3 h0)
  have h7 : ¬ p 2 7 := fun t => c512 h _x2 h4 h6 h5 h1 t
  have h8 : ¬ p 4 7 := fun t => c1204 h _x4 h4 h6 h5 h1 t
  have h9 : p 1 6 := Classical.byContradiction (fun t => c2311 h t _x9 _x19 h8 h7 h3)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c2315 h _x10 _x9 t h3 h7 h8)
  have h11 : ¬ p 4 6 := fun t => c1128 h _x4 _x3 h5 h6 h9 t
  have h12 : ¬ p 2 5 := fun t => c404 h _x2 h4 h9 h10 h5 t
  have h13 : ¬ p 0 7 := fun t => c1414 h t _x5 h6 h9 h10 h1
  have h14 : ¬ p 5 7 := fun t => c1380 h _x5 h4 h9 h10 h1 t
  exact c1961 h h13 h2 h11 _x15 h12 h14
theorem c4154 (_x27 : p 5 7) (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4153 h t _x19 _x9 _x10 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 5 6 := fun t => c4146 h t _x19 _x9 _x10 _x5 _x4 _x3 _x2
  have h2 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h4 : ¬ p 2 5 := fun t => c1716 h _x4 _x3 h2 _x27 t h0
  have h5 : ¬ p 2 3 := fun t => c1720 h _x5 _x4 h0 t h2 _x27
  have h6 : ¬ p 3 6 := fun t => c1836 h _x5 _x2 _x17 t h2 _x27
  have h7 : p 1 6 := Classical.byContradiction (fun t => c2133 h t _x10 _x19 h5 h4 h1)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c2095 h _x10 _x9 h5 h4 h1 t)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c373 h h3 t _x9 h5 h4 h1)
  have h10 : ¬ p 1 7 := fun t => c636 h _x3 _x2 _x17 h7 t h2
  have h11 : ¬ p 1 5 := fun t => c772 h _x5 _x4 h0 _x17 h7 t
  have h12 : ¬ p 4 7 := fun t => c1312 h _x3 h9 h7 h8 t h2
  exact c2549 h h10 h11 h1 h6 _x19 h12
theorem c4155 (_x12 : p 1 6) (_x11 : ¬ p 1 5) (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c4154 h t _x17 _x19 _x9 _x10 _x5 _x4 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4153 h t _x19 _x9 _x10 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c4146 h t _x19 _x9 _x10 _x5 _x4 _x3 _x2
  have h3 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 1 7 := fun t => c636 h _x3 _x2 _x17 _x12 t h3
  have h5 : p 4 6 := Classical.byContradiction (fun t => c2497 h h4 _x9 _x19 t h2 h0)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c2521 h h4 _x10 _x19 t h2 h0)
  have h7 : ¬ p 2 7 := fun t => c1794 h _x4 _x3 h3 t _x17 h5
  have h8 : ¬ p 4 7 := fun t => c1768 h _x3 _x2 _x17 h5 t h3
  have h9 : ¬ p 3 5 := fun t => c1604 h _x5 _x4 h1 _x17 h6 t
  have h10 : ¬ p 1 2 := fun t => c226 h _x4 _x3 h6 _x12 t h1
  exact c2201 h _x11 h10 h7 h8 _x19 h9
theorem c4156 (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x17 : p 2 6) (_x15 : p 2 4) (_x26 : ¬ p 5 6) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c2499 h _x12 _x9 _x19 t _x27 _x26)
  have h1 : ¬ p 2 5 := fun t => c1714 h _x5 _x3 _x22 h0 _x15 t
  have h2 : ¬ p 3 5 := fun t => c1654 h _x5 _x2 _x15 h0 _x22 t
  have h3 : ¬ p 4 6 := fun t => c1768 h _x3 _x2 _x17 t h0 _x22
  have h4 : p 2 3 := Classical.byContradiction (fun t => c2133 h _x12 _x10 _x19 t h1 _x26)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c1069 h _x6 t _x10 _x19 h2 _x26)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c2561 h t _x12 h3 _x19 h2 _x27)
  exact c286 h _x3 h5 h6 h0 _x15 h4
theorem c4157 (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4153 h t _x19 _x9 _x10 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 5 6 := fun t => c4146 h t _x19 _x9 _x10 _x5 _x4 _x3 _x2
  have h2 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h4 : ¬ p 5 7 := fun t => c4154 h t _x17 _x19 _x9 _x10 _x5 _x4 _x3 _x2
  have h5 : p 1 6 := Classical.byContradiction (fun t => c4156 h t h4 _x17 h0 h1 _x19 _x9 h2 _x10 h3 _x5 _x3 _x2)
  have h6 : ¬ p 1 5 := fun t => c772 h _x5 _x4 h0 _x17 h5 t
  exact c4155 h h5 h6 _x17 _x19 _x9 _x10 _x5 _x4 _x3 _x2
theorem c4158 (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c4157 h t _x19 _x9 _x10 _x5 _x4 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4153 h t _x19 _x9 _x10 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c4146 h t _x19 _x9 _x10 _x5 _x4 _x3 _x2
  have h3 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 2 3 := fun t => c1720 h _x5 _x4 h1 t h3 _x27
  have h5 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h1 t _x27 h3
  exact c2099 h _x10 _x9 h4 h0 h2 h5
theorem c4159 (_x13 : p 1 7) (_x12 : p 1 6) (_x11 : ¬ p 1 5) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x26 : ¬ p 5 6) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c346 h _x4 _x3 _x22 _x13 t _x15
  have h1 : ¬ p 4 6 := fun t => c1338 h _x4 _x3 _x22 _x13 _x12 t
  have h2 : p 4 7 := Classical.byContradiction (fun t => c2439 h _x10 h0 _x17 _x26 _x27 t)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c2107 h _x11 _x9 _x19 h1 _x17 t)
  exact c1714 h _x5 _x3 _x22 h2 _x15 h3
theorem c4160 (_x12 : p 1 6) (_x11 : ¬ p 1 5) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c4146 h t _x19 _x9 _x10 _x5 _x4 _x3 _x2
  have h1 : ¬ p 2 6 := fun t => c4157 h t _x19 _x9 _x10 _x5 _x4 _x3 _x2
  have h2 : p 2 3 := Classical.byContradiction (fun t => c2135 h _x11 _x10 _x19 t h1 h0)
  have h3 : ¬ p 5 7 := fun t => c4158 h t _x19 _x9 _x10 _x5 _x4 _x3 _x2
  have h4 : p 2 4 := Classical.byContradiction (fun t => c4153 h t _x19 _x9 _x10 _x5 _x4 _x3 _x2)
  have h5 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h6 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h7 : ¬ p 1 7 := fun t => c4159 h t _x12 _x11 h3 h1 h4 h0 _x19 _x9 h5 _x10 _x5 _x4 _x3
  have h8 : p 4 6 := Classical.byContradiction (fun t => c2497 h h7 _x9 _x19 t h0 h3)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c2521 h h7 _x10 _x19 t h0 h3)
  have h10 : ¬ p 0 1 := fun t => c166 h _x3 t _x12 h8 h4 h2
  have h11 : ¬ p 3 5 := fun t => c1534 h _x5 _x2 h4 h8 h9 t
  exact c1069 h h6 h10 _x10 _x19 h11 h0
theorem c4161 (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x26 : ¬ p 5 6) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c2499 h _x12 _x9 _x19 t _x27 _x26)
  have h1 : ¬ p 2 5 := fun t => c1714 h _x5 _x3 _x22 h0 _x15 t
  have h2 : ¬ p 3 5 := fun t => c1654 h _x5 _x2 _x15 h0 _x22 t
  exact c2137 h _x12 _x10 _x19 h2 h1 _x17
theorem c4162 (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 5 6 := fun t => c4146 h t _x19 _x9 _x10 _x5 _x4 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4153 h t _x19 _x9 _x10 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 2 6 := fun t => c4157 h t _x19 _x9 _x10 _x5 _x4 _x3 _x2
  have h4 : ¬ p 5 7 := fun t => c4158 h t _x19 _x9 _x10 _x5 _x4 _x3 _x2
  have h5 : p 1 6 := Classical.byContradiction (fun t => c4161 h t h4 h3 h2 h1 _x19 _x9 h0 _x10 _x5 _x3 _x2)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c4160 h h5 t _x19 _x9 _x10 _x5 _x4 _x3 _x2)
  have h7 : ¬ p 4 6 := fun t => c740 h _x5 _x2 h2 t h5 h6
  have h8 : p 1 7 := Classical.byContradiction (fun t => c2497 h t _x9 _x19 h7 h1 h4)
  have h9 : ¬ p 2 7 := fun t => c892 h _x5 _x4 h2 t h8 h6
  have h10 : ¬ p 2 3 := fun t => c548 h _x5 _x2 t h0 h8 h6
  exact c2569 h h9 h10 _x19 h7 h1 h4
theorem c4163 (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x26 : p 5 6) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c4162 h t _x9 _x10 _x5 _x4 _x3 _x2)
  have h1 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 7 := fun t => c1840 h _x3 _x2 _x17 _x26 t h1
  have h3 : ¬ p 2 7 := fun t => c1866 h _x5 _x3 h1 t _x17 _x26
  have h4 : ¬ p 3 5 := fun t => c1558 h _x4 _x2 _x17 _x26 t h0
  exact c2235 h _x10 _x9 h4 h2 h3 _x15
theorem c4164 (_x27 : p 5 7) (_x18 : ¬ p 2 7) (_x15 : ¬ p 2 4) (_x26 : p 5 6) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x22 : p 3 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 5 := fun t => c1666 h _x4 _x2 t _x27 _x22 _x19
  have h1 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h2 : ¬ p 4 6 := fun t => c1992 h _x4 _x3 _x22 _x27 _x26 t
  have h3 : ¬ p 3 6 := fun t => c3620 h t _x18 _x4 _x9 _x26 _x27
  exact c2121 h h1 _x9 h3 h2 _x15 h0
theorem c4165 (_x11 : ¬ p 1 5) (_x27 : ¬ p 5 7) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x26 : p 5 6) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c2459 h _x11 _x10 t _x17 _x18 _x27)
  have h1 : ¬ p 4 7 := fun t => c1988 h _x5 _x3 _x22 t h0 _x26
  have h2 : ¬ p 2 3 := fun t => c1516 h _x5 _x2 t _x19 h0 _x26
  exact c2211 h _x11 _x9 h2 _x15 h1 _x27
theorem c4166 (_x15 : ¬ p 2 4) (_x26 : p 5 6) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c4162 h t _x9 _x10 _x5 _x4 _x3 _x2)
  have h1 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h3 : ¬ p 2 6 := fun t => c4163 h t _x15 _x26 _x9 _x10 _x5 _x4 _x3 _x2
  have h4 : ¬ p 2 7 := fun t => c3862 h t h3 h0 _x9 h1 _x10 _x26 _x5 _x4 _x2
  have h5 : ¬ p 5 7 := fun t => c4164 h t h4 _x15 _x26 h0 _x9 h1 _x4 _x3 _x2
  have h6 : p 1 5 := Classical.byContradiction (fun t => c4165 h t h5 h4 h3 _x15 _x26 h0 _x9 h1 _x10 _x5 _x3 _x2)
  have h7 : ¬ p 1 7 := fun t => c1276 h _x5 _x4 h0 h1 t h6
  have h8 : p 0 7 := Classical.byContradiction (fun t => c979 h t h2 h3 _x15 _x10 h7)
  have h9 : ¬ p 4 6 := fun t => c2024 h h8 _x5 _x26 t h0 h1
  have h10 : p 2 5 := Classical.byContradiction (fun t => c2457 h h7 _x10 h9 h3 t h5)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c2317 h h7 _x9 t h9 _x15 h4)
  exact c1830 h h8 _x2 h10 _x26 h11 h1
theorem c4167 (_x26 : p 5 6) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c4162 h t _x9 _x10 _x5 _x4 _x3 _x2)
  have h1 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4166 h t _x26 _x9 _x10 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 5 7 := fun t => c1648 h _x5 _x2 h2 h0 h1 t
  have h4 : ¬ p 2 6 := fun t => c1576 h _x5 _x3 h0 h2 t _x26
  have h5 : ¬ p 3 6 := fun t => c1528 h _x5 _x2 h2 h0 t _x26
  have h6 : ¬ p 2 7 := fun t => c3862 h t h4 h0 _x9 h1 _x10 _x26 _x5 _x4 _x2
  have h7 : p 1 5 := Classical.byContradiction (fun t => c2387 h t _x9 h5 h4 h6 h3)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c2315 h _x10 _x9 h5 h4 h6 t)
  have h9 : ¬ p 1 7 := fun t => c1276 h _x5 _x4 h0 h1 t h7
  have h10 : ¬ p 2 5 := fun t => c1714 h _x5 _x3 h1 h8 h2 t
  exact c2385 h h9 _x9 h5 h4 h10 h3
theorem c4168 (_x27 : p 5 7) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 5 := fun t => c1666 h _x4 _x2 t _x27 _x22 _x19
  have h1 : ¬ p 3 6 := fun t => c1836 h _x5 _x2 _x17 t _x22 _x27
  exact c2123 h _x10 _x9 h1 _x26 h0 _x15
theorem c4169 (_x13 : p 1 7) (_x14 : p 2 3) (_x24 : ¬ p 4 6) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c4162 h t _x9 _x10 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c4167 h t _x9 _x10 _x5 _x4 _x3 _x2
  have h3 : ¬ p 5 7 := fun t => c4168 h t _x17 _x15 h2 h1 _x9 h0 _x10 _x5 _x4 _x2
  have h4 : ¬ p 1 6 := fun t => c636 h _x3 _x2 _x17 t _x13 h0
  have h5 : ¬ p 1 2 := fun t => c298 h _x4 _x2 t _x13 h0 h1
  have h6 : p 2 7 := Classical.byContradiction (fun t => c2451 h h4 _x10 _x15 t h3 h2)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c2427 h h4 h5 _x15 t h3 h2)
  have h8 : p 3 5 := Classical.byContradiction (fun t => c2063 h _x9 h5 _x15 _x24 h2 t)
  exact c1738 h _x5 _x4 h7 h6 _x14 h8
theorem c4170 (_x24 : ¬ p 4 6) (_x11 : ¬ p 1 5) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c4162 h t _x9 _x10 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c4167 h t _x9 _x10 _x5 _x4 _x3 _x2
  have h3 : ¬ p 5 7 := fun t => c4168 h t _x17 _x15 h2 h1 _x9 h0 _x10 _x5 _x4 _x2
  have h4 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h5 : p 2 3 := Classical.byContradiction (fun t => c2091 h _x11 _x9 t _x15 _x24 h2)
  have h6 : ¬ p 1 7 := fun t => c4169 h t h5 _x24 _x17 _x15 _x9 _x10 _x5 _x4 _x3 _x2
  have h7 : p 2 7 := Classical.byContradiction (fun t => c2479 h h6 _x11 h2 _x24 _x15 t)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c2425 h h6 t _x15 _x24 h2 h3)
  have h9 : ¬ p 2 5 := fun t => c1732 h _x5 _x4 h1 h0 h7 t
  have h10 : ¬ p 0 1 := fun t => c250 h _x4 t h8 h7 h0 h1
  exact c685 h h4 h10 _x10 _x15 h9 h2
theorem c4171 (_x11 : ¬ p 1 5) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c4167 h t _x9 _x10 _x5 _x4 _x3 _x2
  have h1 : p 3 4 := Classical.byContradiction (fun t => c4162 h t _x9 _x10 _x5 _x4 _x3 _x2)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h4 : p 4 6 := Classical.byContradiction (fun t => c4170 h t _x11 _x17 _x15 _x9 _x10 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 0 7 := fun t => c1766 h t _x2 _x17 h4 h1 h2
  have h6 : ¬ p 4 7 := fun t => c1768 h _x3 _x2 _x17 h4 t h2
  exact c1509 h h5 h3 h0 _x11 _x10 h6
theorem c4172 (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c4167 h t _x9 _x10 _x5 _x4 _x3 _x2
  have h1 : p 3 4 := Classical.byContradiction (fun t => c4162 h t _x9 _x10 _x5 _x4 _x3 _x2)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 5 7 := fun t => c4168 h t _x17 _x15 h0 h1 _x9 h2 _x10 _x5 _x4 _x2
  have h4 : p 1 5 := Classical.byContradiction (fun t => c4171 h t _x17 _x15 _x9 _x10 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 1 7 := fun t => c1276 h _x5 _x4 h1 h2 t h4
  have h6 : ¬ p 1 6 := fun t => c3847 h t h5 _x9 _x17 h4 h3 _x15 _x5 _x4 _x3 _x2
  have h7 : p 2 7 := Classical.byContradiction (fun t => c2451 h h6 _x10 _x15 t h3 h0)
  have h8 : ¬ p 2 5 := fun t => c1732 h _x5 _x4 h1 h2 h7 t
  have h9 : ¬ p 4 6 := fun t => c1794 h _x4 _x3 h2 h7 _x17 t
  exact c2489 h h5 h6 h9 _x15 h8 h3
theorem c4173 (_x27 : p 5 7) (_x20 : p 3 5) (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 5 := fun t => c1666 h _x4 _x2 t _x27 _x22 _x19
  have h1 : ¬ p 2 7 := fun t => c1678 h _x4 _x2 t _x27 _x20 _x19
  have h2 : p 0 1 := Classical.byContradiction (fun t => c685 h _x6 t _x10 _x15 h0 _x26)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c2123 h _x10 _x9 t _x26 h0 _x15)
  have h4 : ¬ p 1 5 := fun t => c1210 h _x4 h2 t _x27 _x22 _x19
  have h5 : ¬ p 1 7 := fun t => c1222 h _x4 h2 t _x27 _x20 _x19
  have h6 : ¬ p 4 6 := fun t => c2004 h _x5 _x4 t h3 _x22 _x27
  exact c2479 h h5 h4 _x26 h6 _x15 h1
theorem c4174 (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c4167 h t _x9 _x10 _x5 _x4 _x3 _x2
  have h1 : p 3 4 := Classical.byContradiction (fun t => c4162 h t _x9 _x10 _x5 _x4 _x3 _x2)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h4 : ¬ p 2 6 := fun t => c4172 h t _x15 _x9 _x10 _x5 _x4 _x3 _x2
  have h5 : p 3 5 := Classical.byContradiction (fun t => c2115 h _x10 _x9 t h0 h4 _x15)
  have h6 : ¬ p 5 7 := fun t => c4173 h t h5 _x15 h0 h1 _x9 h2 _x10 h3 _x5 _x4 _x2
  have h7 : p 1 7 := Classical.byContradiction (fun t => c2449 h t _x10 _x15 h4 h0 h6)
  have h8 : ¬ p 1 2 := fun t => c298 h _x4 _x2 t h7 h2 h1
  have h9 : p 4 7 := Classical.byContradiction (fun t => c2439 h _x10 h8 h4 h0 h6 t)
  have h10 : ¬ p 2 5 := fun t => c1660 h _x4 _x2 t h5 h2 h9
  have h11 : ¬ p 0 1 := fun t => c1218 h _x5 t h7 h9 h1 h5
  exact c685 h h3 h11 _x10 _x15 h10 h0
theorem c4175 (_x13 : p 1 7) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c4162 h t _x9 _x10 _x5 _x4 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4174 h t _x9 _x10 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 5 7 := fun t => c1648 h _x5 _x2 h2 h1 h0 t
  have h4 : ¬ p 5 6 := fun t => c4167 h t _x9 _x10 _x5 _x4 _x3 _x2
  have h5 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h6 : ¬ p 1 2 := fun t => c298 h _x4 _x2 t _x13 h0 h1
  have h7 : ¬ p 0 1 := fun t => c284 h _x2 t _x13 h0 h1 h2
  have h8 : p 2 7 := Classical.byContradiction (fun t => c987 h h5 h7 h6 t h3 h4)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c1443 h h5 h7 _x10 t h3 h4)
  have h10 : ¬ p 2 5 := fun t => c1732 h _x5 _x4 h1 h0 h8 t
  have h11 : ¬ p 3 5 := fun t => c1724 h _x5 _x4 h2 h8 h0 t
  have h12 : ¬ p 4 6 := fun t => c1794 h _x4 _x3 h0 h8 _x17 t
  have h13 : ¬ p 3 6 := fun t => c1764 h _x4 _x2 _x17 t h0 h9
  exact c2067 h _x10 h6 h10 h11 h13 h12
theorem c4176 (_x24 : ¬ p 4 6) (_x11 : ¬ p 1 5) (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x27 : ¬ p 5 7) (_x15 : p 2 4) (_x26 : ¬ p 5 6) (_x9 : ¬ p 1 3) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1505 h t _x6 _x24 _x10 _x11 _x27)
  have h1 : ¬ p 3 6 := fun t => c1798 h h0 _x4 _x15 _x17 t _x22
  have h2 : p 4 7 := Classical.byContradiction (fun t => c2511 h _x10 _x9 h1 _x26 _x27 t)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c2529 h _x13 _x10 _x24 h1 t _x27)
  exact c1654 h _x5 _x2 _x15 h2 _x22 h3
theorem c4177 (_x11 : ¬ p 1 5) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c4175 h t _x17 _x9 _x10 _x5 _x4 _x3 _x2
  have h1 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c4162 h t _x9 _x10 _x5 _x4 _x3 _x2)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4174 h t _x9 _x10 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 5 7 := fun t => c1648 h _x5 _x2 h3 h2 h1 t
  have h5 : ¬ p 5 6 := fun t => c4167 h t _x9 _x10 _x5 _x4 _x3 _x2
  have h6 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h7 : p 4 6 := Classical.byContradiction (fun t => c4176 h t _x11 h0 _x17 h4 h3 h5 _x9 h1 _x10 h6 _x5 _x4 _x2)
  have h8 : ¬ p 0 7 := fun t => c1766 h t _x2 _x17 h7 h2 h1
  have h9 : ¬ p 4 7 := fun t => c1768 h _x3 _x2 _x17 h7 t h1
  exact c1509 h h8 h6 h5 _x11 _x10 h9
theorem c4178 (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x15 : p 2 4) (_x26 : ¬ p 5 6) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c1648 h _x5 _x2 _x15 _x19 _x22 t
  have h1 : p 2 7 := Classical.byContradiction (fun t => c2447 h _x10 _x8 t h0 _x26 _x24)
  have h2 : ¬ p 2 5 := fun t => c1732 h _x5 _x4 _x19 _x22 h1 t
  have h3 : ¬ p 4 5 := fun t => c1670 h _x5 _x2 h1 _x22 _x19 t
  have h4 : p 0 7 := Classical.byContradiction (fun t => c1055 h t _x6 _x26 h2 _x8 _x13)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c2505 h _x13 _x9 t _x24 h3 h0)
  exact c1798 h h4 _x4 _x15 _x17 h5 _x22
theorem c4179 (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4174 h t _x9 _x10 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 5 6 := fun t => c4167 h t _x9 _x10 _x5 _x4 _x3 _x2
  have h2 : p 3 4 := Classical.byContradiction (fun t => c4162 h t _x9 _x10 _x5 _x4 _x3 _x2)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h5 : ¬ p 1 7 := fun t => c4175 h t _x17 _x9 _x10 _x5 _x4 _x3 _x2
  have h6 : p 1 5 := Classical.byContradiction (fun t => c4177 h t _x17 _x9 _x10 _x5 _x4 _x3 _x2)
  have h7 : ¬ p 1 2 := fun t => c104 h _x5 _x3 h2 h0 t h6
  have h8 : p 4 6 := Classical.byContradiction (fun t => c4178 h t h7 h5 _x17 h0 h1 h2 _x9 h3 _x10 h4 _x5 _x4 _x2)
  have h9 : ¬ p 0 7 := fun t => c1766 h t _x2 _x17 h8 h2 h3
  have h10 : ¬ p 2 5 := fun t => c1580 h _x5 _x3 h2 h8 _x17 t
  exact c1055 h h9 h4 h1 h10 h7 h5
theorem c4180 (_x13 : p 1 7) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c4179 h t _x9 _x10 _x5 _x4 _x3 _x2
  have h1 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c4162 h t _x9 _x10 _x5 _x4 _x3 _x2)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4174 h t _x9 _x10 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 5 7 := fun t => c1648 h _x5 _x2 h3 h2 h1 t
  have h5 : ¬ p 5 6 := fun t => c4167 h t _x9 _x10 _x5 _x4 _x3 _x2
  have h6 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h7 : ¬ p 1 2 := fun t => c298 h _x4 _x2 t _x13 h1 h2
  have h8 : ¬ p 0 1 := fun t => c284 h _x2 t _x13 h1 h2 h3
  have h9 : p 4 7 := Classical.byContradiction (fun t => c2439 h _x10 h7 h0 h5 h4 t)
  have h10 : ¬ p 2 5 := fun t => c1714 h _x5 _x3 h1 h9 h3 t
  have h11 : ¬ p 3 5 := fun t => c1654 h _x5 _x2 h3 h9 h1 t
  exact c377 h h6 h8 _x9 h11 h10 h0
theorem c4181 (_x24 : ¬ p 4 6) (_x11 : ¬ p 1 5) (_x13 : ¬ p 1 7) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x19 : p 3 4) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c2459 h _x11 _x10 _x24 _x17 t _x27)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2457 h _x13 _x10 _x24 _x17 t _x27)
  exact c1732 h _x5 _x4 _x19 _x22 h0 h1
theorem c4182 (_x16 : p 2 5) (_x24 : p 4 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x15 : p 2 4) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x22 : p 3 7) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 2 7 := fun t => c1732 h _x5 _x4 _x19 _x22 t _x16
  have h1 : ¬ p 3 6 := fun t => c1594 h _x5 _x3 t _x24 _x15 _x16
  exact c2387 h _x11 _x9 h1 _x17 h0 _x27
theorem c4183 (_x11 : ¬ p 1 5) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c4180 h t _x9 _x10 _x5 _x4 _x3 _x2
  have h1 : ¬ p 2 6 := fun t => c4179 h t _x9 _x10 _x5 _x4 _x3 _x2
  have h2 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c4162 h t _x9 _x10 _x5 _x4 _x3 _x2)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c4174 h t _x9 _x10 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 5 7 := fun t => c1648 h _x5 _x2 h4 h3 h2 t
  have h6 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h7 : p 4 6 := Classical.byContradiction (fun t => c4181 h t _x11 h0 h1 h5 h3 h2 _x10 _x5 _x4)
  have h8 : ¬ p 2 5 := fun t => c4182 h t h7 _x11 h1 h5 h4 h3 _x9 h2 _x5 _x4 _x3
  have h9 : p 3 6 := Classical.byContradiction (fun t => c2385 h h0 _x9 t h1 h8 h5)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1051 h t h6 h1 h8 _x11 h0)
  exact c1758 h h10 _x2 h4 h7 h9 h2
theorem c4184 (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c4162 h t _x9 _x10 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c4167 h t _x9 _x10 _x5 _x4 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4174 h t _x9 _x10 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 5 7 := fun t => c1648 h _x5 _x2 h3 h1 h0 t
  have h5 : ¬ p 2 6 := fun t => c4179 h t _x9 _x10 _x5 _x4 _x3 _x2
  have h6 : ¬ p 1 7 := fun t => c4180 h t _x9 _x10 _x5 _x4 _x3 _x2
  have h7 : p 2 3 := Classical.byContradiction (fun t => c2377 h h6 _x9 t h5 h2 h4)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c4183 h t _x9 _x10 _x5 _x4 _x3 _x2)
  have h9 : ¬ p 1 2 := fun t => c120 h _x5 _x4 h1 h7 t h8
  have h10 : p 4 7 := Classical.byContradiction (fun t => c2439 h _x10 h9 h5 h2 h4 t)
  have h11 : ¬ p 2 5 := fun t => c1714 h _x5 _x3 h0 h10 h3 t
  have h12 : ¬ p 3 5 := fun t => c1654 h _x5 _x2 h3 h10 h0 t
  have h13 : p 3 6 := Classical.byContradiction (fun t => c2385 h h6 _x9 t h5 h11 h4)
  have h14 : p 4 6 := Classical.byContradiction (fun t => c2457 h h6 _x10 t h5 h11 h4)
  have h15 : p 2 7 := Classical.byContradiction (fun t => c2381 h h6 _x9 h12 h2 h5 t)
  exact c1772 h _x4 _x2 h15 h0 h13 h14
theorem c4185 (_x27 : p 5 7) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x9 : p 1 3) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c1840 h _x3 _x2 _x17 t _x27 _x22
  have h1 : ¬ p 3 6 := fun t => c1836 h _x5 _x2 _x17 t _x22 _x27
  have h2 : ¬ p 1 2 := fun t => c532 h _x5 _x2 t _x9 _x22 _x27
  have h3 : p 2 5 := Classical.byContradiction (fun t => c2073 h _x10 h2 t h0 h1 _x19)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c125 h _x6 t h2 _x15 _x19 h1)
  exact c504 h _x2 h4 _x9 _x22 _x27 h3
theorem c4186 (_x26 : p 5 6) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h1 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c4184 h t _x10 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 5 7 := fun t => c4185 h t _x17 _x15 _x19 h2 h1 _x10 h0 _x5 _x3 _x2
  have h4 : ¬ p 1 5 := fun t => c444 h _x3 _x2 _x17 _x26 t h2
  have h5 : p 0 7 := Classical.byContradiction (fun t => c3864 h _x17 _x19 h2 h3 h1 _x15 _x10 _x26 t _x5 _x4 _x3 _x2)
  exact c3692 h _x17 _x26 h3 h4 h1 _x19 _x10 h5 _x5 _x3
theorem c4187 (_x13 : p 1 7) (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x27 : ¬ p 5 7) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c4184 h t _x10 _x5 _x4 _x3 _x2)
  have h1 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h3 : ¬ p 1 6 := fun t => c636 h _x3 _x2 _x17 t _x13 h1
  have h4 : p 2 7 := Classical.byContradiction (fun t => c2451 h h3 _x10 _x15 t _x27 _x26)
  have h5 : ¬ p 4 6 := fun t => c1794 h _x4 _x3 h1 h4 _x17 t
  have h6 : ¬ p 2 5 := fun t => c572 h _x5 _x3 h0 _x13 h4 t
  have h7 : ¬ p 3 5 := fun t => c558 h _x5 _x2 h4 _x13 h0 t
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1505 h t h2 h5 _x10 _x11 _x27)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c2129 h h3 _x10 _x15 h6 h7 t)
  exact c638 h h8 _x2 _x17 h9 h0 _x13
theorem c4188 (_x11 : ¬ p 1 5) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c4186 h t _x17 _x15 _x19 _x10 _x5 _x4 _x3 _x2
  have h1 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h2 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c4184 h t _x10 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 5 7 := fun t => c4185 h t _x17 _x15 _x19 h3 h2 _x10 h1 _x5 _x3 _x2
  have h5 : ¬ p 1 7 := fun t => c4187 h t _x11 h0 h4 _x17 _x15 _x10 _x5 _x4 _x3 _x2
  have h6 : p 3 6 := Classical.byContradiction (fun t => c2521 h h5 _x10 _x19 t h0 h4)
  have h7 : ¬ p 4 7 := fun t => c1764 h _x4 _x2 _x17 h6 h2 t
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1509 h t h1 h0 _x11 _x10 h7)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c1443 h h1 t _x10 h7 h4 h0)
  have h10 : ¬ p 1 6 := fun t => c634 h h8 _x2 _x17 t h3 h2
  have h11 : ¬ p 2 7 := fun t => c606 h h8 h9 h3 h6 _x17 t
  exact c2451 h h10 _x10 _x15 h11 h4 h0
theorem c4189 (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c4184 h t _x10 _x5 _x4 _x3 _x2)
  have h1 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h3 : ¬ p 5 7 := fun t => c4185 h t _x17 _x15 _x19 h0 h1 _x10 h2 _x5 _x3 _x2
  have h4 : ¬ p 5 6 := fun t => c4186 h t _x17 _x15 _x19 _x10 _x5 _x4 _x3 _x2
  have h5 : p 1 5 := Classical.byContradiction (fun t => c4188 h t _x17 _x15 _x19 _x10 _x5 _x4 _x3 _x2)
  have h6 : ¬ p 2 7 := fun t => c562 h _x5 _x2 t h1 h0 h5
  have h7 : ¬ p 3 6 := fun t => c442 h _x5 _x2 _x17 t h0 h5
  exact c2593 h h6 _x15 _x19 h7 h4 h3
theorem c4190 (_x13 : p 1 7) (_x7 : p 0 7) (_x12 : ¬ p 1 6) (_x26 : p 5 6) (_x8 : ¬ p 1 2) (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x9 : p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 5 := fun t => c1236 h _x4 _x3 _x9 _x13 _x27 t
  have h1 : ¬ p 2 5 := fun t => c556 h _x3 _x2 t _x27 _x13 _x9
  have h2 : ¬ p 3 6 := fun t => c1424 h _x7 _x5 _x26 t _x9 _x13
  exact c2069 h _x12 _x8 h1 h0 _x19 h2
theorem c4191 (_x26 : p 5 6) (_x8 : ¬ p 1 2) (_x27 : p 5 7) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x9 : p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h1 : ¬ p 1 6 := fun t => c4088 h t _x26 _x27 _x17 _x9 _x19 h0 _x5 _x3 _x2
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 0 7 := Classical.byContradiction (fun t => c973 h t h0 h1 _x8 _x15 h2)
  have h4 : ¬ p 1 7 := fun t => c4190 h t h3 h1 _x26 _x8 _x27 _x19 _x9 _x5 _x4 _x3 _x2
  have h5 : p 3 6 := Classical.byContradiction (fun t => c2289 h h4 _x8 _x17 t _x19 h2)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c2341 h h4 h1 _x17 t _x19 h2)
  exact c1826 h h3 _x2 h6 h5 _x26 _x27
theorem c4192 (_x14 : p 2 3) (_x20 : p 3 5) (_x26 : ¬ p 5 6) (_x27 : p 5 7) (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x22 : p 3 7) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 2 := fun t => c532 h _x5 _x2 t _x9 _x22 _x27
  have h1 : ¬ p 4 5 := fun t => c1644 h _x4 _x2 _x14 _x22 _x27 t
  have h2 : ¬ p 1 7 := fun t => c544 h _x5 _x2 _x14 _x9 t _x27
  have h3 : ¬ p 4 7 := fun t => c1640 h _x4 _x2 _x14 _x20 _x27 t
  exact c2437 h h2 h0 _x17 _x26 h1 h3
theorem c4193 (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c4189 h t _x15 _x19 _x10 _x5 _x4 _x3 _x2
  have h1 : p 1 3 := Classical.byContradiction (fun t => c4184 h t _x10 _x5 _x4 _x3 _x2)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h4 : ¬ p 1 2 := fun t => c532 h _x5 _x2 t h1 h2 _x27
  have h5 : ¬ p 5 6 := fun t => c4191 h t h4 _x27 h0 _x15 _x19 h1 _x5 _x4 _x3 _x2
  have h6 : p 3 5 := Classical.byContradiction (fun t => c2085 h _x10 h4 h0 h5 t _x19)
  have h7 : ¬ p 2 3 := fun t => c4192 h t h6 h5 _x27 h0 h1 h2 _x5 _x4 _x2
  have h8 : p 1 5 := Classical.byContradiction (fun t => c2135 h t _x10 _x19 h7 h0 h5)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c149 h h3 t _x10 _x19 h7 h0)
  have h10 : ¬ p 2 7 := fun t => c562 h _x5 _x2 t h2 h1 h8
  have h11 : ¬ p 4 7 := fun t => c1232 h _x4 _x3 h1 h8 _x27 t
  have h12 : ¬ p 2 5 := fun t => c504 h _x2 h9 h1 h2 _x27 t
  have h13 : ¬ p 4 5 := fun t => c1188 h _x4 h9 h1 h2 _x27 t
  have h14 : p 0 7 := Classical.byContradiction (fun t => c977 h t h3 h0 h4 _x10 h11)
  have h15 : p 3 6 := Classical.byContradiction (fun t => c2581 h h10 h7 t h5 h13 h11)
  have h16 : p 1 6 := Classical.byContradiction (fun t => c2133 h t _x10 _x19 h7 h12 h5)
  exact c1378 h h14 h9 h16 h15 h6 _x27
theorem c4194 (_x13 : p 1 7) (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x9 : p 1 3) (_x22 : p 3 7) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 1 6 := fun t => c1410 h _x5 _x3 _x22 _x13 t _x26
  have h1 : p 4 7 := Classical.byContradiction (fun t => c2483 h h0 _x11 _x27 t _x15 _x17)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c2155 h h0 _x11 t _x19 _x15 _x17)
  exact c1282 h _x5 _x4 h1 _x13 _x9 h2
theorem c4195 (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c4193 h t _x15 _x19 _x10 _x5 _x4 _x3 _x2
  have h1 : ¬ p 2 6 := fun t => c4189 h t _x15 _x19 _x10 _x5 _x4 _x3 _x2
  have h2 : p 1 3 := Classical.byContradiction (fun t => c4184 h t _x10 _x5 _x4 _x3 _x2)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h5 : ¬ p 1 7 := fun t => c4194 h t _x11 _x26 h0 h1 _x15 _x19 h2 h3 _x5 _x4 _x3
  have h6 : p 0 7 := Classical.byContradiction (fun t => c979 h t h4 h1 _x15 _x10 h5)
  have h7 : ¬ p 1 6 := fun t => c1422 h h6 _x5 _x26 t h2 h3
  have h8 : p 4 7 := Classical.byContradiction (fun t => c2483 h h7 _x11 h0 t _x15 h1)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c2155 h h7 _x11 t _x19 _x15 h1)
  have h10 : ¬ p 3 6 := fun t => c2010 h _x5 _x4 h8 h3 t _x26
  have h11 : ¬ p 2 5 := fun t => c1660 h _x4 _x2 t h9 h3 h8
  exact c2139 h _x11 _x10 _x19 h10 h1 h11
theorem c4196 (_x13 : p 1 7) (_x1 : p 0 1) (_x25 : ¬ p 4 7) (_x18 : ¬ p 2 7) (_x11 : p 1 5) (_x26 : p 5 6) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 6 := fun t => c1410 h _x5 _x3 _x22 _x13 t _x26
  have h1 : ¬ p 2 3 := fun t => c548 h _x5 _x2 t _x22 _x13 _x11
  have h2 : ¬ p 3 6 := fun t => c1388 h _x5 _x1 _x13 _x22 t _x26
  exact c2337 h h0 _x10 _x25 _x18 h1 h2
theorem c4197 (_x26 : p 5 6) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c4193 h t _x15 _x19 _x10 _x5 _x4 _x3 _x2
  have h1 : ¬ p 2 6 := fun t => c4189 h t _x15 _x19 _x10 _x5 _x4 _x3 _x2
  have h2 : p 1 3 := Classical.byContradiction (fun t => c4184 h t _x10 _x5 _x4 _x3 _x2)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h5 : p 1 5 := Classical.byContradiction (fun t => c4195 h t _x26 _x15 _x19 _x10 _x5 _x4 _x3 _x2)
  have h6 : ¬ p 2 7 := fun t => c562 h _x5 _x2 t h3 h2 h5
  have h7 : ¬ p 4 7 := fun t => c1284 h _x5 _x4 t h3 h2 h5
  have h8 : ¬ p 4 6 := fun t => c1112 h _x4 _x3 h2 h5 _x26 t
  have h9 : p 0 1 := Classical.byContradiction (fun t => c919 h h4 t _x10 h7 h6 h1)
  have h10 : ¬ p 1 7 := fun t => c4196 h t h9 h7 h6 h5 _x26 h3 _x10 _x5 _x3 _x2
  have h11 : p 0 7 := Classical.byContradiction (fun t => c979 h t h4 h1 _x15 _x10 h10)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c2457 h h10 _x10 h8 h1 t h0)
  exact c550 h h11 _x2 h12 h5 h2 h3
theorem c4198 (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x9 : p 1 3) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c2449 h t _x10 _x15 _x17 _x26 _x27)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2135 h _x11 _x10 _x19 t _x17 _x26)
  have h2 : ¬ p 4 7 := fun t => c304 h _x4 _x2 h1 _x9 h0 t
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1509 h t _x6 _x26 _x11 _x10 h2)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c2483 h t _x11 _x27 h2 _x15 _x17)
  have h5 : ¬ p 2 5 := fun t => c596 h h3 _x5 t h1 _x9 h0
  have h6 : ¬ p 3 6 := fun t => c630 h h3 _x2 h1 t h4 h0
  exact c2139 h _x11 _x10 _x19 h6 _x17 h5
theorem c4199 (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c4184 h t _x10 _x5 _x4 _x3 _x2)
  have h1 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h3 : ¬ p 2 6 := fun t => c4189 h t _x15 _x19 _x10 _x5 _x4 _x3 _x2
  have h4 : ¬ p 5 7 := fun t => c4193 h t _x15 _x19 _x10 _x5 _x4 _x3 _x2
  have h5 : ¬ p 5 6 := fun t => c4197 h t _x15 _x19 _x10 _x5 _x4 _x3 _x2
  have h6 : p 1 7 := Classical.byContradiction (fun t => c2449 h t _x10 _x15 h3 h5 h4)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c4198 h t h5 h4 h3 _x15 _x19 h0 _x10 h2 _x5 _x4 _x2)
  have h8 : ¬ p 4 7 := fun t => c1284 h _x5 _x4 t h1 h0 h7
  have h9 : ¬ p 2 3 := fun t => c548 h _x5 _x2 t h1 h6 h7
  exact c2571 h h3 h9 _x19 h8 h4 h5
theorem c4200 (_x26 : p 5 6) (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4199 h t _x19 _x10 _x5 _x4 _x3 _x2)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c4184 h t _x10 _x5 _x4 _x3 _x2)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 5 7 := fun t => c1840 h _x3 _x2 _x17 _x26 t h2
  have h4 : ¬ p 2 7 := fun t => c1866 h _x5 _x3 h2 t _x17 _x26
  have h5 : ¬ p 1 2 := fun t => c448 h _x5 _x3 h1 t _x17 _x26
  have h6 : ¬ p 3 5 := fun t => c1588 h _x4 _x3 t _x26 _x17 h0
  exact c2205 h _x10 h5 h4 h3 h6 _x19
theorem c4201 (_x27 : p 5 7) (_x26 : ¬ p 5 6) (_x12 : ¬ p 1 6) (_x15 : p 2 4) (_x19 : ¬ p 3 4) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 2 5 := fun t => c1716 h _x4 _x3 _x22 _x27 t _x15
  have h1 : ¬ p 2 3 := fun t => c1720 h _x5 _x4 _x15 t _x22 _x27
  exact c2133 h _x12 _x10 _x19 h1 h0 _x26
theorem c4203 (_x21 : p 3 6) (_x26 : ¬ p 5 6) (_x17 : p 2 6) (_x15 : p 2 4) (_x19 : ¬ p 3 4) (_x22 : p 3 7) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 7 := fun t => c1798 h t _x4 _x15 _x17 _x21 _x22
  have h1 : ¬ p 3 5 := fun t => c1604 h _x5 _x4 _x15 _x17 _x21 t
  have h2 : ¬ p 4 7 := fun t => c1764 h _x4 _x2 _x17 _x21 _x22 t
  exact c2037 h h0 _x6 _x26 h1 _x19 h2
theorem c4204 (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4199 h t _x19 _x10 _x5 _x4 _x3 _x2)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c4184 h t _x10 _x5 _x4 _x3 _x2)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h4 : ¬ p 1 6 := fun t => c212 h _x4 _x3 h1 t _x17 h0
  have h5 : ¬ p 5 6 := fun t => c4200 h t _x17 _x19 _x10 _x5 _x4 _x3 _x2
  have h6 : ¬ p 5 7 := fun t => c4201 h t h5 h4 h0 _x19 h2 _x10 _x5 _x4 _x3
  have h7 : ¬ p 3 6 := fun t => c4203 h t h5 _x17 h0 _x19 h2 h3 _x5 _x4 _x2
  have h8 : p 1 7 := Classical.byContradiction (fun t => c2521 h t _x10 _x19 h7 h5 h6)
  have h9 : ¬ p 2 7 := fun t => c332 h _x4 _x3 h1 h8 t h0
  have h10 : ¬ p 4 7 := fun t => c316 h _x3 _x2 h0 t h8 h1
  have h11 : ¬ p 1 2 := fun t => c346 h _x4 _x3 h2 h8 t h0
  exact c2301 h h4 h11 h9 h10 _x19 h7
theorem c4205 (_x27 : p 5 7) (_x26 : p 5 6) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c4204 h t _x19 _x10 _x5 _x4 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4199 h t _x19 _x10 _x5 _x4 _x3 _x2)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c4184 h t _x10 _x5 _x4 _x3 _x2)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h5 : ¬ p 2 5 := fun t => c1716 h _x4 _x3 h3 _x27 t h1
  have h6 : ¬ p 2 3 := fun t => c1720 h _x5 _x4 h1 t h3 _x27
  have h7 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h1 t _x27 h3
  have h8 : ¬ p 1 6 := fun t => c4088 h t _x26 _x27 h0 h2 _x19 h4 _x5 _x3 _x2
  have h9 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h10 : p 3 5 := Classical.byContradiction (fun t => c2137 h h8 _x10 _x19 t h5 h0)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c149 h h4 t _x10 _x19 h6 h0)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c2341 h t h8 h0 h6 _x19 h9)
  have h13 : p 1 5 := Classical.byContradiction (fun t => c2159 h h8 t h7 _x19 h6 h0)
  have h14 : ¬ p 2 7 := fun t => c1724 h _x5 _x4 h1 t h3 h10
  exact c4196 h h12 h11 h9 h14 h13 _x26 h3 _x10 _x5 _x3 _x2
theorem c4206 (_x13 : p 1 7) (_x26 : p 5 6) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c4205 h t _x26 _x19 _x10 _x5 _x4 _x3 _x2
  have h1 : ¬ p 2 6 := fun t => c4204 h t _x19 _x10 _x5 _x4 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4199 h t _x19 _x10 _x5 _x4 _x3 _x2)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c4184 h t _x10 _x5 _x4 _x3 _x2)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 1 6 := fun t => c1410 h _x5 _x3 h4 _x13 t _x26
  have h6 : ¬ p 2 7 := fun t => c332 h _x4 _x3 h3 _x13 t h2
  have h7 : ¬ p 4 7 := fun t => c316 h _x3 _x2 h2 t _x13 h3
  have h8 : ¬ p 1 2 := fun t => c346 h _x4 _x3 h4 _x13 t h2
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2455 h h5 _x10 t h0 h6 h1)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c2301 h h5 h8 h6 h7 _x19 t)
  exact c1532 h _x3 _x2 h2 h9 _x26 h10
theorem c4207 (_x8 : p 1 2) (_x13 : ¬ p 1 7) (_x26 : p 5 6) (_x15 : p 2 4) (_x19 : ¬ p 3 4) (_x9 : p 1 3) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 7 := fun t => c354 h t _x4 _x15 _x8 _x9 _x22
  have h1 : ¬ p 3 6 := fun t => c412 h _x5 _x2 _x8 _x9 t _x26
  exact c1363 h h0 _x6 h1 _x19 _x10 _x13
theorem c4208 (_x11 : ¬ p 1 5) (_x8 : ¬ p 1 2) (_x27 : ¬ p 5 7) (_x26 : p 5 6) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x19 : ¬ p 3 4) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 4 7 := fun t => c4140 h t _x11 _x17 _x15 _x26 _x19 _x22 _x10 _x5 _x4 _x3
  exact c4142 h _x8 h0 _x11 _x27 _x17 _x15 _x26 _x19 _x5 _x3
theorem c4209 (_x26 : p 5 6) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c4204 h t _x19 _x10 _x5 _x4 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4199 h t _x19 _x10 _x5 _x4 _x3 _x2)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c4184 h t _x10 _x5 _x4 _x3 _x2)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h5 : ¬ p 5 7 := fun t => c4205 h t _x26 _x19 _x10 _x5 _x4 _x3 _x2
  have h6 : ¬ p 1 7 := fun t => c4206 h t _x26 _x19 _x10 _x5 _x4 _x3 _x2
  have h7 : ¬ p 1 2 := fun t => c4207 h t h6 _x26 h1 _x19 h2 h3 _x10 h4 _x5 _x4 _x2
  have h8 : p 1 5 := Classical.byContradiction (fun t => c4208 h t h7 h5 _x26 h0 h1 _x19 h3 _x10 _x5 _x4 _x3)
  have h9 : ¬ p 2 5 := fun t => c92 h _x4 _x3 h2 h8 t h1
  have h10 : ¬ p 2 3 := fun t => c116 h _x5 _x4 h1 t h2 h8
  exact c2253 h h6 _x10 _x19 h10 h9 h5
theorem c4210 (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c4209 h t _x19 _x10 _x5 _x4 _x3 _x2
  have h1 : ¬ p 2 6 := fun t => c4204 h t _x19 _x10 _x5 _x4 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4199 h t _x19 _x10 _x5 _x4 _x3 _x2)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c4184 h t _x10 _x5 _x4 _x3 _x2)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h6 : ¬ p 2 5 := fun t => c1716 h _x4 _x3 h4 _x27 t h2
  have h7 : ¬ p 2 3 := fun t => c1720 h _x5 _x4 h2 t h4 _x27
  have h8 : ¬ p 1 2 := fun t => c532 h _x5 _x2 t h3 h4 _x27
  have h9 : p 1 6 := Classical.byContradiction (fun t => c4201 h _x27 h0 t h2 _x19 h4 _x10 _x5 _x4 _x3)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c2073 h _x10 h8 h6 h0 t _x19)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c149 h h5 t _x10 _x19 h7 h1)
  exact c1380 h _x5 h11 h9 h10 h4 _x27
theorem c4211 (_x13 : p 1 7) (_x27 : ¬ p 5 7) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x9 : p 1 3) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 7 := fun t => c316 h _x3 _x2 _x15 t _x13 _x9
  have h1 : ¬ p 1 2 := fun t => c346 h _x4 _x3 _x22 _x13 t _x15
  exact c2439 h _x10 h1 _x17 _x26 _x27 h0
theorem c4212 (_x18 : p 2 7) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c4210 h t _x19 _x10 _x5 _x4 _x3 _x2
  have h1 : ¬ p 5 6 := fun t => c4209 h t _x19 _x10 _x5 _x4 _x3 _x2
  have h2 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c4184 h t _x10 _x5 _x4 _x3 _x2)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c4199 h t _x19 _x10 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 2 6 := fun t => c4204 h t _x19 _x10 _x5 _x4 _x3 _x2
  have h6 : ¬ p 1 7 := fun t => c4211 h t h0 h1 h5 h4 h3 h2 _x10 _x4 _x3 _x2
  have h7 : p 3 6 := Classical.byContradiction (fun t => c2521 h h6 _x10 _x19 t h1 h0)
  have h8 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h9 : ¬ p 4 5 := fun t => c1710 h _x5 _x3 h2 _x18 h4 t
  have h10 : ¬ p 0 1 := fun t => c262 h _x4 t h3 h2 _x18 h4
  have h11 : ¬ p 4 6 := fun t => c1772 h _x4 _x2 _x18 h2 h7 t
  exact c1461 h h8 h10 h6 h0 h9 h11
theorem c4213 (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c4184 h t _x10 _x5 _x4 _x3 _x2)
  have h1 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4199 h t _x19 _x10 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 2 6 := fun t => c4204 h t _x19 _x10 _x5 _x4 _x3 _x2
  have h5 : ¬ p 5 6 := fun t => c4209 h t _x19 _x10 _x5 _x4 _x3 _x2
  have h6 : ¬ p 5 7 := fun t => c4210 h t _x19 _x10 _x5 _x4 _x3 _x2
  have h7 : ¬ p 1 7 := fun t => c4211 h t h6 h5 h4 h3 h0 h1 _x10 _x4 _x3 _x2
  have h8 : ¬ p 2 7 := fun t => c4212 h t _x19 _x10 _x5 _x4 _x3 _x2
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2453 h h7 _x10 t h5 h4 h8)
  have h10 : ¬ p 1 5 := fun t => c76 h _x3 _x2 h3 h9 t h0
  have h11 : p 2 3 := Classical.byContradiction (fun t => c2135 h h10 _x10 _x19 t h4 h5)
  exact c4131 h h8 h7 h11 h10 h3 h5 h6 h4 h0 _x10 h2 _x5
theorem c4214 (_x26 : p 5 6) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c4184 h t _x10 _x5 _x4 _x3 _x2)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c4213 h t _x10 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 1 6 := fun t => c198 h _x4 _x2 _x17 t h0 h1
  have h3 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 5 7 := fun t => c1840 h _x3 _x2 _x17 _x26 t h3
  have h5 : ¬ p 2 7 := fun t => c1866 h _x5 _x3 h3 t _x17 _x26
  have h6 : ¬ p 3 5 := fun t => c1558 h _x4 _x2 _x17 _x26 t h1
  have h7 : ¬ p 2 3 := fun t => c1608 h _x5 _x4 h1 t _x17 _x26
  have h8 : ¬ p 1 5 := fun t => c444 h _x3 _x2 _x17 _x26 t h0
  have h9 : p 4 6 := Classical.byContradiction (fun t => c2481 h h2 h8 h4 h5 _x15 t)
  have h10 : p 4 7 := Classical.byContradiction (fun t => c2265 h h8 _x10 t h5 h7 h6)
  exact c1988 h _x5 _x3 h3 h10 h9 _x26
theorem c4215 (_x27 : p 5 7) (_x26 : ¬ p 5 6) (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x19 : p 3 4) (_x9 : p 1 3) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 5 := fun t => c1666 h _x4 _x2 t _x27 _x22 _x19
  have h1 : ¬ p 1 7 := fun t => c1272 h _x5 _x4 _x19 _x9 t _x27
  have h2 : p 0 1 := Classical.byContradiction (fun t => c685 h _x6 t _x10 _x15 h0 _x26)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c2493 h h1 _x12 _x26 h0 _x15 t)
  exact c1180 h _x5 h2 _x9 _x19 h3 _x27
theorem c4216 (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c4213 h t _x10 _x5 _x4 _x3 _x2)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c4184 h t _x10 _x5 _x4 _x3 _x2)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c4132 h t _x10 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 0 6 := fun t => c4040 h t _x5 _x2 _x4 _x3
  have h4 : ¬ p 1 6 := fun t => c198 h _x4 _x2 _x17 t h1 h0
  have h5 : ¬ p 5 6 := fun t => c4214 h t _x17 _x15 _x10 _x5 _x4 _x3 _x2
  have h6 : ¬ p 4 6 := fun t => c4111 h t _x15 h5 _x17 h1 h0 _x10 h3 _x5 _x3 _x2
  have h7 : ¬ p 5 7 := fun t => c4215 h t h5 h4 _x15 h0 h1 h2 _x10 h3 _x5 _x4 _x2
  have h8 : p 2 7 := Classical.byContradiction (fun t => c2451 h h4 _x10 _x15 t h7 h5)
  have h9 : ¬ p 2 5 := fun t => c1732 h _x5 _x4 h0 h2 h8 t
  have h10 : ¬ p 1 7 := fun t => c318 h _x4 _x2 h8 t h1 h0
  exact c2489 h h10 h4 h6 _x15 h9 h7
end A5.SixCert
