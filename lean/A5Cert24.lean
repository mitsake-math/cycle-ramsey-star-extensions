import A5Cert23
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c4824 (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4822 h t _x10 _x15 _x5 _x18 _x12 _x27 _x3 _x2
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : p 3 5 := Classical.byContradiction (fun t => c2383 h _x12 h0 t _x27 _x18 _x17)
  have h3 : ¬ p 3 7 := fun t => c4823 h t _x17 _x10 _x15 _x5 _x18 _x12 _x27 _x3 _x2
  have h4 : p 0 1 := Classical.byContradiction (fun t => c261 h h1 t h0 h3 _x18 _x15)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c2319 h _x12 h0 h3 _x18 _x15 t)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c2395 h _x12 h0 h3 _x27 t _x17)
  have h7 : ¬ p 5 6 := fun t => c1080 h _x3 h4 _x10 h5 t h2
  have h8 : ¬ p 3 4 := fun t => c32 h _x2 h4 _x10 t h2 h6
  exact c2595 h _x17 _x15 h8 h3 _x27 h7
theorem c4825 (_x24 : ¬ p 4 6) (_x22 : p 3 7) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4824 h t _x10 _x15 _x5 _x18 _x12 _x27 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c4822 h t _x10 _x15 _x5 _x18 _x12 _x27 _x3 _x2
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 1 5 := Classical.byContradiction (fun t => c2481 h _x12 t _x27 _x18 _x15 _x24)
  have h4 : ¬ p 4 7 := fun t => c1258 h _x5 _x3 _x22 t _x10 h3
  have h5 : p 2 3 := Classical.byContradiction (fun t => c2307 h _x12 h1 t _x18 h4 _x24)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c2503 h _x12 h1 t _x27 h4 _x24)
  have h7 : ¬ p 1 7 := fun t => c548 h _x5 _x2 h5 _x22 t h3
  have h8 : p 0 6 := Classical.byContradiction (fun t => c963 h t h2 _x15 _x18 h7 _x12)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c2317 h h7 h1 t _x24 _x15 _x18)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c2489 h h7 _x12 _x24 _x15 t _x27)
  have h11 : ¬ p 1 2 := fun t => c414 h h8 _x2 t h3 h6 h9
  have h12 : ¬ p 0 7 := fun t => c1870 h t _x5 h10 h0 h9 _x22
  exact c965 h h12 h2 _x24 _x12 h11 _x18
theorem c4826 (_x22 : p 3 7) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4824 h t _x10 _x15 _x5 _x18 _x12 _x27 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c4822 h t _x10 _x15 _x5 _x18 _x12 _x27 _x3 _x2
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 4 6 := Classical.byContradiction (fun t => c4825 h t _x22 _x10 _x15 _x5 _x18 _x12 _x27 _x3 _x2)
  have h4 : ¬ p 1 5 := fun t => c754 h _x5 _x2 h0 h3 _x10 t
  have h5 : ¬ p 4 7 := fun t => c1768 h _x3 _x2 h0 h3 t _x22
  have h6 : p 3 4 := Classical.byContradiction (fun t => c2223 h h4 h1 t _x15 _x18 _x27)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c2211 h h4 h1 t _x15 h5 _x27)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c825 h h2 t h4 _x27 _x18 _x15)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c1483 h t h2 h5 _x27 h4 _x12)
  exact c150 h h9 h8 _x10 h6 h7 h0
theorem c4827 (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : ¬ p 1 3 := fun t => c4822 h t _x10 _x15 _x5 _x18 _x12 _x27 _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c4824 h t _x10 _x15 _x5 _x18 _x12 _x27 _x3 _x2)
  have h3 : ¬ p 3 7 := fun t => c4826 h t _x10 _x15 _x5 _x18 _x12 _x27 _x3 _x2
  have h4 : p 0 1 := Classical.byContradiction (fun t => c261 h h0 t h1 h3 _x18 _x15)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c2319 h _x12 h1 h3 _x18 _x15 t)
  have h6 : ¬ p 2 5 := fun t => c694 h _x5 h4 _x10 h5 h2 t
  have h7 : ¬ p 1 5 := fun t => c754 h _x5 _x2 h2 h5 _x10 t
  have h8 : p 3 6 := Classical.byContradiction (fun t => c2399 h _x12 h7 h6 _x18 h3 t)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c2223 h h7 h1 t _x15 _x18 _x27)
  exact c152 h _x2 h4 _x10 h9 h8 h2
theorem c4828 (_x11 : p 1 5) (_x9 : p 1 3) (_x22 : p 3 7) (_x7 : p 0 7) (_x23 : p 4 5) (_x17 : ¬ p 2 6) (_x26 : p 5 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : ¬ p 0 6 := fun t => c1438 h _x7 t _x26 _x11 _x9 _x22
  have h2 : ¬ p 2 5 := fun t => c550 h _x7 _x2 t _x11 _x9 _x22
  have h3 : ¬ p 4 7 := fun t => c1230 h _x7 _x3 _x9 _x11 _x23 t
  exact c1939 h h1 h0 h3 _x27 h2 _x17
theorem c4829 (_x11 : ¬ p 1 5) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c2451 h _x12 _x10 _x15 _x18 _x27 t)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c2459 h _x11 _x10 t _x17 _x18 _x27)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c2483 h _x12 _x11 _x27 t _x15 _x17)
  exact c1988 h _x5 _x3 _x22 h2 h1 h0
theorem c4830 (_x21 : p 3 6) (_x24 : ¬ p 4 6) (_x11 : p 1 5) (_x22 : p 3 7) (_x7 : p 0 7) (_x26 : p 5 6) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c1406 h _x7 _x3 _x21 _x26 _x11 t
  have h1 : ¬ p 2 5 := fun t => c1830 h _x7 _x2 t _x26 _x21 _x22
  exact c2489 h h0 _x12 _x24 _x15 h1 _x27
theorem c4831 (_x24 : ¬ p 4 6) (_x11 : p 1 5) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : p 0 7 := Classical.byContradiction (fun t => c957 h t h0 _x10 _x12 _x17 _x18)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c2451 h _x12 _x10 _x15 _x18 _x27 t)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c2455 h _x12 _x10 t _x27 _x18 _x17)
  have h4 : ¬ p 1 3 := fun t => c4828 h _x11 t _x22 h1 h3 _x17 h2 _x27 _x3 _x2
  have h5 : p 3 5 := Classical.byContradiction (fun t => c2235 h _x10 h4 t _x27 _x18 _x15)
  have h6 : ¬ p 1 2 := fun t => c534 h h1 _x2 t _x11 h5 _x22
  have h7 : ¬ p 3 6 := fun t => c4830 h t _x24 _x11 _x22 h1 h2 _x15 _x12 _x27 _x3 _x2
  have h8 : p 0 1 := Classical.byContradiction (fun t => c141 h h0 t h4 h7 _x17 _x15)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c2315 h _x10 h4 h7 _x17 _x18 t)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c2317 h t h4 h7 _x24 _x15 _x18)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c233 h t h0 _x15 h6 h4 h7)
  exact c1458 h h11 h8 h10 h9 h3 h2
theorem c4832 (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : ¬ p 1 4 := fun t => c4827 h t _x15 _x5 _x18 _x12 _x27 _x3 _x2
  have h2 : p 0 7 := Classical.byContradiction (fun t => c957 h t h0 h1 _x12 _x17 _x18)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c2455 h _x12 h1 t _x27 _x18 _x17)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c2451 h _x12 h1 _x15 _x18 _x27 t)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c4829 h t _x22 _x17 h1 _x15 _x5 _x18 _x12 _x27 _x3)
  have h6 : ¬ p 1 3 := fun t => c4828 h h5 t _x22 h2 h3 _x17 h4 _x27 _x3 _x2
  have h7 : p 4 6 := Classical.byContradiction (fun t => c4831 h t h5 _x22 _x17 h1 _x15 _x18 _x12 _x27 _x3 _x2)
  have h8 : ¬ p 3 4 := fun t => c2024 h h2 _x5 h4 h7 t _x22
  have h9 : ¬ p 4 7 := fun t => c1988 h _x5 _x3 _x22 t h7 h4
  exact c2311 h _x12 h6 h8 h9 _x18 _x17
theorem c4833 (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4827 h t _x15 _x5 _x18 _x12 _x27 _x3 _x2
  have h1 : p 5 6 := Classical.byContradiction (fun t => c2451 h _x12 h0 _x15 _x18 _x27 t)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 4 5 := Classical.byContradiction (fun t => c2455 h _x12 h0 t _x27 _x18 _x17)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c957 h t h2 h0 _x12 _x17 _x18)
  have h5 : ¬ p 3 7 := fun t => c4832 h t _x17 _x15 _x5 _x18 _x12 _x27 _x3 _x2
  have h6 : p 3 4 := Classical.byContradiction (fun t => c2331 h _x12 h0 t h5 _x18 _x17)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c2327 h _x12 h0 _x15 _x18 h5 t)
  have h8 : ¬ p 4 7 := fun t => c2022 h h4 _x5 h1 h7 h6 t
  have h9 : p 1 3 := Classical.byContradiction (fun t => c2323 h _x12 t h5 h8 _x15 _x17)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c2467 h _x12 h0 h8 _x27 t _x17)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c923 h h2 t _x12 _x17 _x18 h8)
  exact c20 h _x2 h11 h9 h6 h3 h10
theorem c4834 (_x9 : p 1 3) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4833 h t _x15 _x5 _x18 _x12 _x27 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c4827 h t _x15 _x5 _x18 _x12 _x27 _x3 _x2
  have h2 : p 5 6 := Classical.byContradiction (fun t => c2451 h _x12 h1 _x15 _x18 _x27 t)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 1 5 := fun t => c444 h _x3 _x2 h0 h2 t _x9
  have h5 : ¬ p 1 2 := fun t => c448 h _x5 _x3 _x9 t h0 h2
  have h6 : p 4 6 := Classical.byContradiction (fun t => c2481 h _x12 h4 _x27 _x18 _x15 t)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c825 h h3 t h4 _x27 _x18 _x15)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c885 h t h3 _x15 h5 h4 _x27)
  have h9 : ¬ p 3 4 := fun t => c140 h _x2 h7 _x9 t h6 h0
  exact c3692 h h0 h2 _x27 h4 _x22 h9 h1 h8 _x5 _x3
theorem c4835 (_x24 : ¬ p 4 6) (_x6 : p 0 6) (_x7 : ¬ p 0 7) (_x20 : p 3 5) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c2481 h _x12 t _x27 _x18 _x15 _x24)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c965 h _x7 _x4 _x24 _x12 t _x18)
  exact c462 h _x6 _x3 _x20 h0 h1 _x17
theorem c4836 (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4833 h t _x15 _x5 _x18 _x12 _x27 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c4827 h t _x15 _x5 _x18 _x12 _x27 _x3 _x2
  have h2 : p 5 6 := Classical.byContradiction (fun t => c2451 h _x12 h1 _x15 _x18 _x27 t)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 1 3 := fun t => c4834 h t _x22 _x15 _x5 _x18 _x12 _x27 _x3 _x2
  have h5 : p 3 5 := Classical.byContradiction (fun t => c2235 h h1 h4 t _x27 _x18 _x15)
  have h6 : ¬ p 0 7 := fun t => c3808 h h0 h2 h1 _x27 _x15 _x22 h4 t _x5 _x3 _x2
  have h7 : p 0 6 := Classical.byContradiction (fun t => c975 h h6 t _x12 h1 _x15 _x18)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c4835 h t h7 h6 h5 h0 _x15 _x18 _x12 _x27 h3 _x3)
  have h9 : ¬ p 3 4 := fun t => c1554 h _x5 _x2 h0 h8 t h5
  have h10 : p 1 5 := Classical.byContradiction (fun t => c2223 h t h4 h9 _x15 _x18 _x27)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c357 h h6 h3 h9 h4 t _x18)
  exact c462 h h7 _x3 h5 h10 h11 h0
theorem c4837 (_x9 : p 1 3) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4836 h t _x15 _x5 _x18 _x12 _x27 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c4833 h t _x15 _x5 _x18 _x12 _x27 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c4827 h t _x15 _x5 _x18 _x12 _x27 _x3 _x2
  have h3 : p 5 6 := Classical.byContradiction (fun t => c2451 h _x12 h2 _x15 _x18 _x27 t)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 1 5 := fun t => c444 h _x3 _x2 h1 h3 t _x9
  have h6 : p 3 4 := Classical.byContradiction (fun t => c4064 h h3 _x27 h1 _x9 _x15 t h0 _x5 _x3 _x2)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c2481 h _x12 h5 _x27 _x18 _x15 t)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c825 h h4 t h5 _x27 _x18 _x15)
  exact c140 h _x2 h8 _x9 h6 h7 h1
theorem c4838 (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : ¬ p 1 4 := fun t => c4827 h t _x15 _x5 _x18 _x12 _x27 _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c4833 h t _x15 _x5 _x18 _x12 _x27 _x3 _x2)
  have h3 : ¬ p 3 7 := fun t => c4836 h t _x15 _x5 _x18 _x12 _x27 _x3 _x2
  have h4 : p 3 6 := Classical.byContradiction (fun t => c2327 h _x12 h1 _x15 _x18 h3 t)
  have h5 : ¬ p 1 3 := fun t => c4837 h t _x15 _x5 _x18 _x12 _x27 _x3 _x2
  have h6 : p 3 5 := Classical.byContradiction (fun t => c2235 h h1 h5 t _x27 _x18 _x15)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c261 h h0 t h5 h3 _x18 _x15)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c2319 h _x12 h5 h3 _x18 _x15 t)
  have h9 : ¬ p 1 5 := fun t => c392 h _x2 h7 t h6 h4 h2
  have h10 : ¬ p 4 5 := fun t => c1556 h _x3 _x2 h2 h8 t h6
  exact c2237 h h9 h5 h3 _x18 _x15 h10
theorem c4839 (_x9 : p 1 3) (_x10 : p 1 4) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4838 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h1 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h0 _x10 t _x22
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : ¬ p 3 5 := fun t => c70 h _x5 _x2 h0 _x10 _x9 t
  have h4 : ¬ p 2 5 := fun t => c90 h _x5 _x3 _x9 _x10 h0 t
  have h5 : ¬ p 0 7 := fun t => c310 h t _x2 h0 _x10 _x9 _x22
  have h6 : p 2 3 := Classical.byContradiction (fun t => c2413 h h1 _x12 _x17 t h3 _x27)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c1929 h h5 h2 t _x17 h4 _x27)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c2419 h h1 _x12 t h3 h4 _x18)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c993 h h5 t _x12 _x17 h4 _x27)
  exact c156 h _x2 h9 _x10 h7 h8 h6
theorem c4840 (_x10 : p 1 4) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4838 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 1 3 := fun t => c4839 h t _x10 _x22 _x17 _x5 _x18 _x12 _x27 _x3 _x2
  have h3 : p 3 5 := Classical.byContradiction (fun t => c2383 h _x12 h2 t _x27 _x18 _x17)
  have h4 : ¬ p 1 5 := fun t => c72 h _x3 _x2 h0 _x10 t h3
  have h5 : ¬ p 4 7 := fun t => c1654 h _x5 _x2 h0 t _x22 h3
  have h6 : p 3 6 := Classical.byContradiction (fun t => c2387 h h4 h2 t _x17 _x18 _x27)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c2475 h _x12 h4 t h5 _x18 _x17)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1483 h t h1 h5 _x27 h4 _x12)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c923 h h1 t _x12 _x17 _x18 h5)
  exact c1074 h h8 h9 _x10 h7 h3 h6
theorem c4841 (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4838 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 1 4 := fun t => c4840 h t _x22 _x17 _x5 _x18 _x12 _x27 _x3 _x2
  have h3 : p 4 5 := Classical.byContradiction (fun t => c2455 h _x12 h2 t _x27 _x18 _x17)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c957 h t h1 h2 _x12 _x17 _x18)
  have h5 : ¬ p 2 3 := fun t => c1750 h h4 _x5 h3 h0 t _x22
  have h6 : ¬ p 3 5 := fun t => c1650 h h4 _x2 h0 h3 t _x22
  have h7 : p 1 3 := Classical.byContradiction (fun t => c2383 h _x12 t h6 _x27 _x18 _x17)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c2413 h t _x12 _x17 h5 h6 _x27)
  have h9 : ¬ p 1 2 := fun t => c86 h _x5 _x3 h7 t h0 h3
  have h10 : ¬ p 1 5 := fun t => c76 h _x3 _x2 h0 h3 t h7
  have h11 : ¬ p 4 7 := fun t => c316 h _x3 _x2 h0 t h8 h7
  have h12 : ¬ p 3 4 := fun t => c1296 h h4 _x5 h3 t h7 h8
  have h13 : p 5 6 := Classical.byContradiction (fun t => c2439 h h2 h9 _x17 t _x27 h11)
  exact c4142 h h9 h11 h10 _x27 _x17 h0 h13 h12 _x5 _x3
theorem c4842 (_x9 : p 1 3) (_x10 : p 1 4) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4841 h t _x17 _x5 _x18 _x12 _x27 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4838 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h2 : ¬ p 3 5 := fun t => c70 h _x5 _x2 h1 _x10 _x9 t
  have h3 : ¬ p 3 6 := fun t => c4330 h t _x27 _x18 _x17 h0 h1 _x9 _x10 _x5 _x3 _x2
  have h4 : p 1 5 := Classical.byContradiction (fun t => c2403 h _x12 t h2 h0 _x18 _x17)
  exact c4332 h h4 h3 _x27 _x18 _x17 h1 _x9 _x5 _x3 _x2
theorem c4843 (_x10 : p 1 4) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4841 h t _x17 _x5 _x18 _x12 _x27 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4838 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : ¬ p 1 3 := fun t => c4842 h t _x10 _x17 _x5 _x18 _x12 _x27 _x3 _x2
  have h4 : p 3 5 := Classical.byContradiction (fun t => c2383 h _x12 h3 t _x27 _x18 _x17)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c2395 h _x12 h3 h0 _x27 t _x17)
  have h6 : ¬ p 1 5 := fun t => c72 h _x3 _x2 h1 _x10 t h4
  have h7 : ¬ p 0 1 := fun t => c28 h _x3 t _x10 h1 h5 h4
  have h8 : p 5 6 := Classical.byContradiction (fun t => c2393 h h6 h3 h0 _x18 _x17 t)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c2387 h h6 h3 t _x17 _x18 _x27)
  have h10 : p 3 4 := Classical.byContradiction (fun t => c1209 h h2 h7 h6 _x27 h0 t)
  exact c1528 h _x5 _x2 h1 h10 h9 h8
theorem c4844 (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4841 h t _x17 _x5 _x18 _x12 _x27 _x3 _x2
  have h1 : ¬ p 1 4 := fun t => c4843 h t _x17 _x5 _x18 _x12 _x27 _x3 _x2
  have h2 : p 3 4 := Classical.byContradiction (fun t => c2331 h _x12 h1 t h0 _x18 _x17)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : p 0 7 := Classical.byContradiction (fun t => c957 h t h3 h1 _x12 _x17 _x18)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c2455 h _x12 h1 t _x27 _x18 _x17)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c4838 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h7 : ¬ p 1 5 := fun t => c76 h _x3 _x2 h6 h5 t _x9
  have h8 : ¬ p 1 7 := fun t => c314 h h4 _x2 h6 h2 _x9 t
  have h9 : ¬ p 0 6 := fun t => c3707 h _x17 _x12 h6 _x27 h7 h0 h2 h1 _x9 h4 t _x5 _x3
  exact c959 h h9 h3 h1 h8 _x18 _x17
theorem c4845 (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4838 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 3 7 := fun t => c4841 h t _x17 _x5 _x18 _x12 _x27 _x3 _x2
  have h3 : ¬ p 1 4 := fun t => c4843 h t _x17 _x5 _x18 _x12 _x27 _x3 _x2
  have h4 : p 0 7 := Classical.byContradiction (fun t => c957 h t h1 h3 _x12 _x17 _x18)
  have h5 : ¬ p 1 3 := fun t => c4844 h t _x17 _x5 _x18 _x12 _x27 _x3 _x2
  have h6 : p 3 5 := Classical.byContradiction (fun t => c2383 h _x12 h5 t _x27 _x18 _x17)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c2395 h _x12 h5 h2 _x27 t _x17)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c2321 h h3 h5 h2 _x18 _x17 t)
  have h9 : ¬ p 4 7 := fun t => c1702 h h4 _x3 h6 h7 h0 t
  have h10 : ¬ p 3 6 := fun t => c1594 h _x5 _x3 t h8 h0 h7
  exact c2315 h h3 h5 h10 _x17 _x18 h9
theorem c4846 (_x9 : p 1 3) (_x10 : p 1 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4838 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h1 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h0 _x10 t _x22
  have h2 : p 2 6 := Classical.byContradiction (fun t => c4845 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 3 5 := fun t => c70 h _x5 _x2 h0 _x10 _x9 t
  have h5 : ¬ p 2 5 := fun t => c90 h _x5 _x3 _x9 _x10 h0 t
  have h6 : ¬ p 4 6 := fun t => c204 h _x3 _x2 h2 t _x10 _x9
  have h7 : ¬ p 0 7 := fun t => c310 h t _x2 h0 _x10 _x9 _x22
  have h8 : p 3 4 := Classical.byContradiction (fun t => c2561 h h1 _x12 h6 t h4 _x27)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c1933 h h7 h3 h6 t h5 _x18)
  exact c1576 h _x5 _x3 h8 h0 h2 h9
theorem c4847 (_x21 : p 3 6) (_x7 : p 0 7) (_x13 : ¬ p 1 7) (_x10 : p 1 4) (_x22 : p 3 7) (_x17 : p 2 6) (_x15 : p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 4 5 := fun t => c1590 h _x5 _x3 _x21 _x17 _x15 t
  have h1 : ¬ p 0 1 := fun t => c148 h _x3 t _x10 _x15 _x17 _x21
  have h2 : ¬ p 2 5 := fun t => c1870 h _x7 _x5 t _x17 _x21 _x22
  exact c831 h _x4 h1 _x13 _x18 h2 h0
theorem c4848 (_x11 : ¬ p 1 5) (_x24 : ¬ p 4 6) (_x9 : ¬ p 1 3) (_x13 : ¬ p 1 7) (_x10 : p 1 4) (_x22 : p 3 7) (_x17 : p 2 6) (_x15 : p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1473 h t _x4 _x24 _x12 _x11 _x27)
  have h1 : ¬ p 3 6 := fun t => c4847 h t h0 _x13 _x10 _x22 _x17 _x15 _x5 _x18 _x4 _x3
  have h2 : p 4 5 := Classical.byContradiction (fun t => c2505 h _x13 _x9 h1 _x24 t _x27)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2409 h _x12 _x11 _x27 _x18 t h1)
  exact c1750 h h0 _x5 h2 _x15 h3 _x22
theorem c4849 (_x24 : ¬ p 4 6) (_x9 : ¬ p 1 3) (_x3 : p 0 3) (_x13 : ¬ p 1 7) (_x10 : p 1 4) (_x22 : p 3 7) (_x17 : p 2 6) (_x15 : p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c4848 h t _x24 _x9 _x13 _x10 _x22 _x17 _x15 _x5 _x18 _x12 _x27 _x4 _x3)
  have h1 : ¬ p 4 7 := fun t => c1258 h _x5 _x3 _x22 t _x10 h0
  have h2 : ¬ p 2 3 := fun t => c98 h _x5 _x3 t _x15 _x10 h0
  exact c2307 h _x12 _x9 h2 _x18 h1 _x24
theorem c4850 (_x7 : p 0 7) (_x10 : p 1 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4845 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4838 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h3 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h2 _x10 t _x22
  have h4 : ¬ p 1 3 := fun t => c4846 h t _x10 _x22 _x5 _x18 _x12 _x27 _x3 _x2
  have h5 : p 4 6 := Classical.byContradiction (fun t => c4849 h t h4 _x3 h3 _x10 _x22 h0 h2 _x5 _x18 _x12 _x27 h1)
  have h6 : ¬ p 4 7 := fun t => c1768 h _x3 _x2 h0 h5 t _x22
  have h7 : ¬ p 1 5 := fun t => c754 h _x5 _x2 h0 h5 _x10 t
  have h8 : ¬ p 3 4 := fun t => c1766 h _x7 _x2 h0 h5 t _x22
  have h9 : ¬ p 3 6 := fun t => c4847 h t _x7 h3 _x10 _x22 h0 h2 _x5 _x18 h1 _x3
  exact c2555 h _x12 h7 _x27 h6 h8 h9
theorem c4851 (_x10 : p 1 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4845 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4838 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h1 _x10 t _x22
  have h4 : ¬ p 1 3 := fun t => c4846 h t _x10 _x22 _x5 _x18 _x12 _x27 _x3 _x2
  have h5 : p 4 6 := Classical.byContradiction (fun t => c4849 h t h4 _x3 h3 _x10 _x22 h0 h1 _x5 _x18 _x12 _x27 h2)
  have h6 : ¬ p 1 5 := fun t => c754 h _x5 _x2 h0 h5 _x10 t
  have h7 : ¬ p 4 7 := fun t => c1768 h _x3 _x2 h0 h5 t _x22
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1483 h t h2 h7 _x27 h6 _x12)
  have h9 : ¬ p 0 7 := fun t => c4850 h t _x10 _x22 _x5 _x18 _x12 _x27 _x3 _x2
  have h10 : p 3 4 := Classical.byContradiction (fun t => c1269 h h9 h2 t h4 h6 _x27)
  have h11 : ¬ p 5 6 := fun t => c1576 h _x5 _x3 h10 h1 h0 t
  exact c4038 h h0 _x18 h4 h1 h10 _x22 _x10 h11 h8 _x5 _x3 _x2
theorem c4852 (_x13 : p 1 7) (_x7 : p 0 7) (_x11 : ¬ p 1 5) (_x9 : p 1 3) (_x17 : p 2 6) (_x15 : p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 7 := fun t => c316 h _x3 _x2 _x15 t _x13 _x9
  have h1 : ¬ p 3 4 := fun t => c314 h _x7 _x2 _x15 t _x9 _x13
  have h2 : ¬ p 3 6 := fun t => c638 h _x7 _x2 _x17 t _x9 _x13
  exact c2555 h _x12 _x11 _x27 h0 h1 h2
theorem c4853 (_x21 : p 3 6) (_x13 : ¬ p 1 7) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x22 : p 3 7) (_x17 : p 2 6) (_x15 : p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 4 5 := fun t => c1590 h _x5 _x3 _x21 _x17 _x15 t
  have h1 : ¬ p 2 5 := fun t => c1870 h _x7 _x5 t _x17 _x21 _x22
  exact c2491 h _x13 _x12 _x24 h0 h1 _x18
theorem c4854 (_x11 : ¬ p 1 5) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x22 : p 3 7) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4851 h t _x22 _x5 _x18 _x12 _x27 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c4845 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4838 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : p 0 7 := Classical.byContradiction (fun t => c1473 h t h3 _x24 _x12 _x11 _x27)
  have h5 : ¬ p 1 7 := fun t => c4852 h t h4 _x11 _x9 h1 h2 _x12 _x27 _x3 _x2
  have h6 : ¬ p 3 6 := fun t => c4853 h t h5 h4 _x24 _x22 h1 h2 _x5 _x18 _x12 _x3
  have h7 : p 3 5 := Classical.byContradiction (fun t => c2529 h h5 h0 _x24 h6 t _x27)
  have h8 : ¬ p 4 7 := fun t => c1654 h _x5 _x2 h2 t _x22 h7
  have h9 : ¬ p 5 6 := fun t => c1838 h h4 _x2 h1 t h7 _x22
  have h10 : p 0 6 := Classical.byContradiction (fun t => c1483 h t h3 h8 _x27 _x11 _x12)
  have h11 : p 3 4 := Classical.byContradiction (fun t => c2555 h _x12 _x11 _x27 h8 t h6)
  exact c3699 h h2 _x27 h9 _x22 h11 h0 _x9 h4 h10 _x5 _x2
theorem c4855 (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x22 : p 3 7) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4851 h t _x22 _x5 _x18 _x12 _x27 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c4845 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4838 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c4854 h t _x24 _x9 _x22 _x5 _x18 _x12 _x27 _x3 _x2)
  have h4 : ¬ p 3 4 := fun t => c74 h _x5 _x2 h2 t _x9 h3
  have h5 : ¬ p 5 6 := fun t => c444 h _x3 _x2 h1 t h3 _x9
  have h6 : ¬ p 3 6 := fun t => c442 h _x5 _x2 h1 t _x9 h3
  have h7 : p 1 7 := Classical.byContradiction (fun t => c2521 h t h0 h4 h6 h5 _x27)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c2569 h _x18 t h4 _x24 h5 _x27)
  exact c548 h _x5 _x2 h8 _x22 h7 h3
theorem c4856 (_x7 : ¬ p 0 7) (_x8 : ¬ p 1 2) (_x11 : ¬ p 1 5) (_x25 : ¬ p 4 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4845 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4838 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 5 6 := Classical.byContradiction (fun t => c1465 h _x7 h2 _x10 _x12 t _x27)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c893 h _x7 h2 t _x11 _x8 _x18)
  have h5 : ¬ p 3 4 := fun t => c1576 h _x5 _x3 t h1 h0 h3
  have h6 : ¬ p 3 6 := fun t => c1532 h _x3 _x2 h1 h4 h3 t
  exact c2555 h _x12 _x11 _x27 _x25 h5 h6
theorem c4857 (_x11 : ¬ p 1 5) (_x9 : p 1 3) (_x22 : p 3 7) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4845 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c4855 h t _x9 _x22 _x5 _x18 _x12 _x27 _x3 _x2)
  have h2 : ¬ p 4 7 := fun t => c1768 h _x3 _x2 h0 h1 t _x22
  have h3 : ¬ p 1 4 := fun t => c4851 h t _x22 _x5 _x18 _x12 _x27 _x3 _x2
  have h4 : p 2 4 := Classical.byContradiction (fun t => c4838 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : p 0 6 := Classical.byContradiction (fun t => c1483 h t h5 h2 _x27 _x11 _x12)
  have h7 : ¬ p 1 2 := fun t => c206 h h6 _x3 _x9 t h4 h1
  have h8 : p 0 7 := Classical.byContradiction (fun t => c4856 h t h7 _x11 h2 h3 _x5 _x18 _x12 _x27 _x3 _x2)
  have h9 : ¬ p 3 4 := fun t => c1766 h h8 _x2 h0 h1 t _x22
  have h10 : ¬ p 3 6 := fun t => c1758 h h8 _x2 h4 h1 t _x22
  exact c2555 h _x12 _x11 _x27 h2 h9 h10
theorem c4858 (_x9 : p 1 3) (_x22 : p 3 7) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4851 h t _x22 _x5 _x18 _x12 _x27 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c4845 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4838 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c4855 h t _x9 _x22 _x5 _x18 _x12 _x27 _x3 _x2)
  have h4 : ¬ p 4 7 := fun t => c1768 h _x3 _x2 h1 h3 t _x22
  have h5 : p 1 5 := Classical.byContradiction (fun t => c4857 h t _x9 _x22 _x5 _x18 _x12 _x27 _x3 _x2)
  have h6 : ¬ p 3 4 := fun t => c74 h _x5 _x2 h2 t _x9 h5
  have h7 : ¬ p 5 6 := fun t => c444 h _x3 _x2 h1 t h5 _x9
  have h8 : ¬ p 3 6 := fun t => c442 h _x5 _x2 h1 t _x9 h5
  have h9 : p 1 7 := Classical.byContradiction (fun t => c2521 h t h0 h6 h8 h7 _x27)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c2463 h _x12 h0 h4 _x18 t h7)
  exact c552 h _x3 _x2 h10 h5 h9 _x22
theorem c4859 (_x21 : p 3 6) (_x7 : p 0 7) (_x11 : ¬ p 1 5) (_x24 : ¬ p 4 6) (_x22 : p 3 7) (_x17 : p 2 6) (_x15 : p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 4 7 := fun t => c1786 h _x7 _x3 _x21 _x17 _x15 t
  have h1 : ¬ p 2 5 := fun t => c1870 h _x7 _x5 t _x17 _x21 _x22
  exact c2471 h _x12 _x11 h1 _x18 h0 _x24
theorem c4860 (_x11 : ¬ p 1 5) (_x24 : ¬ p 4 6) (_x9 : ¬ p 1 3) (_x22 : p 3 7) (_x17 : p 2 6) (_x15 : p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1473 h t _x4 _x24 _x12 _x11 _x27)
  have h1 : ¬ p 3 6 := fun t => c4859 h t h0 _x11 _x24 _x22 _x17 _x15 _x5 _x18 _x12 _x3
  have h2 : p 4 7 := Classical.byContradiction (fun t => c2507 h _x11 _x9 h1 _x24 t _x27)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2409 h _x12 _x11 _x27 _x18 t h1)
  have h4 : ¬ p 0 6 := fun t => c1796 h t _x3 _x22 h2 _x15 _x17
  have h5 : ¬ p 4 5 := fun t => c1750 h h0 _x5 t _x15 h3 _x22
  exact c1157 h h4 _x4 h5 _x11 _x9 h1
theorem c4861 (_x21 : p 3 6) (_x11 : p 1 5) (_x24 : ¬ p 4 6) (_x17 : p 2 6) (_x15 : p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 4 5 := fun t => c1590 h _x5 _x3 _x21 _x17 _x15 t
  have h1 : ¬ p 1 2 := fun t => c468 h _x5 _x3 _x21 _x17 t _x11
  exact c2445 h _x12 h1 _x18 _x27 h0 _x24
theorem c4862 (_x13 : p 1 7) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x15 : p 2 4) (_x5 : p 0 5) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 5 := fun t => c552 h _x3 _x2 t _x11 _x13 _x22
  have h1 : ¬ p 2 3 := fun t => c548 h _x5 _x2 t _x22 _x13 _x11
  have h2 : ¬ p 4 7 := fun t => c860 h _x5 _x2 _x15 t _x13 _x11
  exact c2215 h _x10 _x9 h1 h0 _x27 h2
theorem c4863 (_x24 : ¬ p 4 6) (_x22 : p 3 7) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4858 h t _x22 _x5 _x18 _x12 _x27 _x3 _x2
  have h1 : ¬ p 1 4 := fun t => c4851 h t _x22 _x5 _x18 _x12 _x27 _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c4845 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4838 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 1 5 := Classical.byContradiction (fun t => c4860 h t _x24 h0 _x22 h2 h3 _x5 _x18 _x12 _x27 h4 _x3)
  have h6 : ¬ p 3 6 := fun t => c4861 h t h5 _x24 h2 h3 _x5 _x18 _x12 _x27 _x3
  have h7 : ¬ p 1 7 := fun t => c4862 h t h5 h0 h1 _x22 h3 _x5 _x27 _x3 _x2
  have h8 : p 3 5 := Classical.byContradiction (fun t => c2529 h h7 h1 _x24 h6 t _x27)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2505 h h7 h0 h6 _x24 t _x27)
  have h10 : ¬ p 0 7 := fun t => c1650 h t _x2 h3 h9 h8 _x22
  exact c1351 h h10 h4 _x24 h6 h0 h7
theorem c4864 (_x21 : p 3 6) (_x24 : p 4 6) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x15 : p 2 4) (_x5 : p 0 5) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 5 := fun t => c1534 h _x5 _x2 _x15 _x24 _x21 t
  have h1 : ¬ p 0 7 := fun t => c1758 h t _x2 _x15 _x24 _x21 _x22
  exact c1261 h h1 _x4 _x10 _x9 h0 _x27
theorem c4865 (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x21 : ¬ p 3 6) (_x25 : ¬ p 4 7) (_x24 : p 4 6) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x2 : p 0 2) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2409 h _x12 _x11 _x27 _x18 t _x21)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2555 h _x12 _x11 _x27 _x25 t _x21)
  exact c1516 h _x5 _x2 h0 h1 _x24 _x26
theorem c4866 (_x22 : p 3 7) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4845 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4838 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : ¬ p 1 4 := fun t => c4851 h t _x22 _x5 _x18 _x12 _x27 _x3 _x2
  have h4 : ¬ p 1 3 := fun t => c4858 h t _x22 _x5 _x18 _x12 _x27 _x3 _x2
  have h5 : p 4 6 := Classical.byContradiction (fun t => c4863 h t _x22 _x5 _x18 _x12 _x27 _x3 _x2)
  have h6 : ¬ p 4 7 := fun t => c1768 h _x3 _x2 h0 h5 t _x22
  have h7 : ¬ p 3 6 := fun t => c4864 h t h5 h4 h3 _x22 h1 _x5 _x27 h2 _x2
  have h8 : p 5 6 := Classical.byContradiction (fun t => c2511 h h3 h4 h7 t _x27 h6)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c2337 h _x12 h3 h6 _x18 t h7)
  exact c1564 h _x5 _x3 h9 h1 h5 h8
theorem c4867 (_x11 : ¬ p 1 5) (_x6 : ¬ p 0 6) (_x16 : ¬ p 2 5) (_x24 : ¬ p 4 6) (_x22 : ¬ p 3 7) (_x17 : p 2 6) (_x15 : p 2 4) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1473 h t _x4 _x24 _x12 _x11 _x27)
  have h1 : p 4 7 := Classical.byContradiction (fun t => c1483 h _x6 _x4 t _x27 _x11 _x12)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c2399 h _x12 _x11 _x16 _x18 _x22 t)
  exact c1786 h h0 _x3 h2 _x17 _x15 h1
theorem c4868 (_x10 : p 1 4) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4866 h t _x5 _x18 _x12 _x27 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c4845 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4838 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 2 5 := fun t => c90 h _x5 _x3 _x9 _x10 h2 t
  have h5 : ¬ p 0 6 := fun t => c210 h t _x3 _x9 _x10 h2 h1
  have h6 : p 1 5 := Classical.byContradiction (fun t => c4867 h t h5 h4 _x24 h0 h1 h2 _x18 _x12 _x27 h3 _x3)
  have h7 : ¬ p 3 4 := fun t => c74 h _x5 _x2 h2 t _x9 h6
  have h8 : ¬ p 5 6 := fun t => c444 h _x3 _x2 h1 t h6 _x9
  exact c2623 h _x18 h4 h8 _x24 h7 h0
theorem c4869 (_x11 : ¬ p 1 5) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4868 h t _x24 _x9 _x5 _x18 _x12 _x27 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c4866 h t _x5 _x18 _x12 _x27 _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c4845 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4838 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 3 6 := Classical.byContradiction (fun t => c2531 h _x11 h0 _x24 t h1 _x27)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1473 h t h4 _x24 _x12 _x11 _x27)
  have h7 : ¬ p 4 5 := fun t => c1590 h _x5 _x3 h5 h2 h3 t
  have h8 : ¬ p 1 7 := fun t => c638 h h6 _x2 h2 h5 _x9 t
  have h9 : p 1 2 := Classical.byContradiction (fun t => c2445 h _x12 t _x18 _x27 h7 _x24)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c1471 h t h4 h7 _x27 h8 _x12)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c2563 h h8 _x12 _x24 h7 t h1)
  exact c478 h h10 _x5 h11 _x9 h9 h2
theorem c4870 (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4866 h t _x5 _x18 _x12 _x27 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c4845 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4838 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h3 : ¬ p 1 4 := fun t => c4868 h t _x24 _x9 _x5 _x18 _x12 _x27 _x3 _x2
  have h4 : p 1 5 := Classical.byContradiction (fun t => c4869 h t _x24 _x9 _x5 _x18 _x12 _x27 _x3 _x2)
  have h5 : ¬ p 3 4 := fun t => c74 h _x5 _x2 h2 t _x9 h4
  have h6 : ¬ p 5 6 := fun t => c444 h _x3 _x2 h1 t h4 _x9
  exact c2523 h _x12 h3 h5 h0 _x27 h6
theorem c4871 (_x21 : p 3 6) (_x11 : ¬ p 1 5) (_x24 : p 4 6) (_x9 : p 1 3) (_x22 : ¬ p 3 7) (_x17 : p 2 6) (_x15 : p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c204 h _x3 _x2 _x17 _x24 t _x9
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 4 5 := fun t => c1590 h _x5 _x3 _x21 _x17 _x15 t
  have h3 : ¬ p 3 5 := fun t => c1534 h _x5 _x2 _x15 _x24 _x21 t
  have h4 : ¬ p 2 5 := fun t => c1594 h _x5 _x3 _x21 _x24 _x15 t
  have h5 : ¬ p 0 1 := fun t => c144 h _x2 t _x9 _x21 _x24 _x15
  have h6 : p 1 2 := Classical.byContradiction (fun t => c2199 h h0 t _x18 _x22 h3 h2)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1265 h t h1 h0 _x11 h3 _x22)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c819 h h1 h5 _x11 h4 _x18 t)
  exact c326 h h7 _x3 _x9 h6 _x15 h8
theorem c4872 (_x11 : ¬ p 1 5) (_x9 : p 1 3) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4845 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c4870 h t _x9 _x5 _x18 _x12 _x27 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c204 h _x3 _x2 h0 h1 t _x9
  have h3 : ¬ p 3 7 := fun t => c4866 h t _x5 _x18 _x12 _x27 _x3 _x2
  have h4 : p 2 4 := Classical.byContradiction (fun t => c4838 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h5 : ¬ p 3 6 := fun t => c4871 h t _x11 h1 _x9 h3 h0 h4 _x5 _x18 _x3 _x2
  have h6 : p 4 5 := Classical.byContradiction (fun t => c2527 h _x12 h2 t _x27 h3 h5)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c2409 h _x12 _x11 _x27 _x18 t h5)
  exact c1570 h _x5 _x3 h7 h0 h1 h6
theorem c4873 (_x9 : p 1 3) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4866 h t _x5 _x18 _x12 _x27 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c4845 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4838 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c4870 h t _x9 _x5 _x18 _x12 _x27 _x3 _x2)
  have h4 : ¬ p 1 4 := fun t => c204 h _x3 _x2 h1 h3 t _x9
  have h5 : p 1 5 := Classical.byContradiction (fun t => c4872 h t _x9 _x5 _x18 _x12 _x27 _x3 _x2)
  have h6 : ¬ p 3 4 := fun t => c74 h _x5 _x2 h2 t _x9 h5
  have h7 : ¬ p 5 6 := fun t => c444 h _x3 _x2 h1 t h5 _x9
  exact c2523 h _x12 h4 h6 h0 _x27 h7
theorem c4874 (_x11 : ¬ p 1 5) (_x21 : ¬ p 3 6) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x9 : ¬ p 1 3) (_x22 : ¬ p 3 7) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c2553 h _x12 _x11 _x27 _x22 t _x24)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2399 h _x12 _x11 t _x18 _x22 _x21)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c2507 h _x11 _x9 _x21 _x24 t _x27)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2409 h _x12 _x11 _x27 _x18 t _x21)
  exact c1742 h _x7 _x5 h1 h3 h0 h2
theorem c4875 (_x20 : ¬ p 3 5) (_x11 : p 1 5) (_x21 : ¬ p 3 6) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c2503 h _x12 _x9 _x20 _x27 t _x24)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c2373 h _x12 t _x18 _x27 _x20 _x21)
  exact c902 h _x7 _x5 _x11 h1 _x15 h0
theorem c4876 (_x24 : ¬ p 4 6) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4873 h t _x5 _x18 _x12 _x27 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c4866 h t _x5 _x18 _x12 _x27 _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c4845 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4838 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 4 5 := Classical.byContradiction (fun t => c2517 h _x12 h0 h1 _x27 t _x24)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1349 h t h4 _x24 _x12 h0 h1)
  have h7 : ¬ p 3 6 := fun t => c1590 h _x5 _x3 t h2 h3 h5
  have h8 : p 1 5 := Classical.byContradiction (fun t => c4874 h t h7 h6 _x24 h0 h1 _x5 _x18 _x12 _x27)
  have h9 : ¬ p 1 7 := fun t => c858 h h6 _x2 h3 h5 h8 t
  have h10 : p 3 5 := Classical.byContradiction (fun t => c4875 h t h8 h7 h6 _x24 h0 h3 _x5 _x18 _x12 _x27)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c1315 h h4 t h9 h1 h7 _x24)
  have h12 : ¬ p 1 4 := fun t => c72 h _x3 _x2 h3 t h8 h10
  have h13 : ¬ p 1 2 := fun t => c8 h _x3 h11 t h3 h5 h10
  exact c2299 h h12 h13 _x18 h1 h7 _x24
theorem c4877 (_x21 : p 3 6) (_x10 : p 1 4) (_x9 : ¬ p 1 3) (_x22 : ¬ p 3 7) (_x17 : p 2 6) (_x15 : p 2 4) (_x5 : p 0 5) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 4 5 := fun t => c1590 h _x5 _x3 _x21 _x17 _x15 t
  have h1 : ¬ p 0 1 := fun t => c148 h _x3 t _x10 _x15 _x17 _x21
  exact c1187 h _x4 h1 _x9 _x22 _x27 h0
theorem c4878 (_x10 : p 1 4) (_x11 : ¬ p 1 5) (_x24 : p 4 6) (_x9 : ¬ p 1 3) (_x22 : ¬ p 3 7) (_x17 : p 2 6) (_x15 : p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 3 6 := fun t => c4877 h t _x10 _x9 _x22 _x17 _x15 _x5 _x27 _x4 _x3
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2399 h _x12 _x11 t _x18 _x22 h0)
  have h2 : ¬ p 3 4 := fun t => c1580 h _x5 _x3 t _x24 _x17 h1
  have h3 : ¬ p 0 1 := fun t => c694 h _x5 t _x10 _x24 _x17 h1
  exact c1209 h _x4 h3 _x11 _x27 _x22 h2
theorem c4879 (_x21 : p 3 6) (_x10 : ¬ p 1 4) (_x24 : p 4 6) (_x9 : ¬ p 1 3) (_x22 : ¬ p 3 7) (_x17 : p 2 6) (_x15 : p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 4 5 := fun t => c1590 h _x5 _x3 _x21 _x17 _x15 t
  have h1 : ¬ p 2 5 := fun t => c1594 h _x5 _x3 _x21 _x24 _x15 t
  exact c2239 h _x10 _x9 _x22 _x18 h1 h0
theorem c4880 (_x11 : ¬ p 1 5) (_x24 : p 4 6) (_x3 : p 0 3) (_x9 : ¬ p 1 3) (_x22 : ¬ p 3 7) (_x17 : p 2 6) (_x15 : p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) : False := by
  have h0 : ¬ p 1 4 := fun t => c4878 h t _x11 _x24 _x9 _x22 _x17 _x15 _x5 _x18 _x12 _x27 _x4 _x3
  have h1 : ¬ p 3 6 := fun t => c4879 h t h0 _x24 _x9 _x22 _x17 _x15 _x5 _x18 _x3
  have h2 : p 4 5 := Classical.byContradiction (fun t => c2527 h _x12 h0 t _x27 _x22 h1)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2409 h _x12 _x11 _x27 _x18 t h1)
  exact c1570 h _x5 _x3 h3 _x17 _x24 h2
theorem c4881 (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4838 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c4845 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h3 : ¬ p 3 7 := fun t => c4866 h t _x5 _x18 _x12 _x27 _x3 _x2
  have h4 : ¬ p 1 3 := fun t => c4873 h t _x5 _x18 _x12 _x27 _x3 _x2
  have h5 : p 4 6 := Classical.byContradiction (fun t => c4876 h t _x5 _x18 _x12 _x27 _x3 _x2)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c4880 h t h5 _x3 h4 h3 h2 h1 _x5 _x18 _x12 _x27 h0)
  have h7 : ¬ p 1 4 := fun t => c754 h _x5 _x2 h2 h5 t h6
  have h8 : ¬ p 3 6 := fun t => c4879 h t h7 h5 h4 h3 h2 h1 _x5 _x18 _x3
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2527 h _x12 h7 t _x27 h3 h8)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1341 h t h0 h7 _x12 h8 h3)
  have h11 : ¬ p 3 5 := fun t => c1556 h _x3 _x2 h2 h5 h9 t
  have h12 : ¬ p 2 3 := fun t => c1570 h _x5 _x3 t h2 h5 h9
  have h13 : ¬ p 1 7 := fun t => c858 h h10 _x2 h1 h9 h6 t
  have h14 : p 4 7 := Classical.byContradiction (fun t => c2539 h _x12 h7 t _x27 h11 h8)
  have h15 : p 2 5 := Classical.byContradiction (fun t => c2417 h h13 _x12 h8 h12 t _x27)
  exact c1942 h h10 _x5 h15 h2 h5 h14
theorem c4882 (_x21 : p 3 6) (_x10 : p 1 4) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c4881 h t _x18 _x12 _x27 _x3 _x2
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : p 1 5 := Classical.byContradiction (fun t => c771 h h0 h1 _x15 _x17 _x12 t)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c1931 h h0 h1 t _x17 _x18 _x27)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c995 h h0 t _x12 _x17 _x18 _x27)
  have h5 : ¬ p 0 7 := fun t => c1302 h t h4 _x10 h3 _x21 _x22
  have h6 : ¬ p 1 2 := fun t => c176 h _x3 _x2 t _x10 h3 _x21
  have h7 : p 0 6 := Classical.byContradiction (fun t => c4343 h t h2 _x21 _x18 _x27 _x17 _x10 _x22 _x15 h0 _x3 _x2)
  have h8 : p 5 6 := Classical.byContradiction (fun t => c1037 h h5 h0 t _x12 h6 _x18)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c961 h h5 h1 _x15 _x17 _x12 t)
  exact c1408 h h7 _x3 _x22 h9 h2 h8
theorem c4883 (_x10 : p 1 4) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c4881 h t _x18 _x12 _x27 _x3 _x2
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : p 1 5 := Classical.byContradiction (fun t => c771 h h0 h1 _x15 _x17 _x12 t)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c1931 h h0 h1 t _x17 _x18 _x27)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c995 h h0 t _x12 _x17 _x18 _x27)
  have h5 : ¬ p 3 6 := fun t => c4882 h t _x10 _x17 _x22 _x15 _x18 _x12 _x27 _x3 _x2
  have h6 : p 3 5 := Classical.byContradiction (fun t => c1603 h h0 h1 _x15 _x17 h5 t)
  have h7 : ¬ p 0 6 := fun t => c1126 h t _x3 h6 h2 _x10 h3
  have h8 : ¬ p 5 6 := fun t => c1080 h _x3 h4 _x10 h3 t h6
  exact c1923 h h7 h1 _x15 _x18 _x27 h8
theorem c4884 (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c4881 h t _x18 _x12 _x27 _x3 _x2
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : p 0 1 := Classical.byContradiction (fun t => c995 h h0 t _x12 _x17 _x18 _x27)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c771 h h0 h1 _x15 _x17 _x12 t)
  have h4 : ¬ p 1 4 := fun t => c4883 h t _x17 _x22 _x15 _x18 _x12 _x27 _x3 _x2
  have h5 : p 1 2 := Classical.byContradiction (fun t => c879 h h0 h1 h4 t _x18 _x27)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c2451 h _x12 h4 _x15 _x18 _x27 t)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c2455 h _x12 h4 t _x27 _x18 _x17)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c957 h t h1 h4 _x12 _x17 _x18)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c763 h h0 h1 h4 _x12 _x17 t)
  have h10 : ¬ p 3 6 := fun t => c368 h _x3 h2 h5 h9 h6 t
  have h11 : ¬ p 1 3 := fun t => c4828 h h3 t _x22 h8 h7 _x17 h6 _x27 _x3 _x2
  have h12 : ¬ p 4 7 := fun t => c846 h h8 _x2 h5 h3 h7 t
  exact c2315 h h4 h11 h10 _x17 _x18 h12
theorem c4885 (_x11 : ¬ p 1 5) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4884 h t _x22 _x15 _x18 _x12 _x27 _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : p 4 6 := Classical.byContradiction (fun t => c2481 h _x12 _x11 _x27 _x18 _x15 t)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c825 h h1 t _x11 _x27 _x18 _x15)
  have h4 : ¬ p 4 7 := fun t => c1768 h _x3 _x2 h0 h2 t _x22
  have h5 : ¬ p 1 3 := fun t => c204 h _x3 _x2 h0 h2 _x10 t
  have h6 : ¬ p 2 3 := fun t => c154 h _x3 h3 _x10 h2 h0 t
  exact c2211 h _x11 h5 h6 _x15 h4 _x27
theorem c4886 (_x24 : ¬ p 4 6) (_x11 : p 1 5) (_x17 : p 2 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c1953 h t _x5 _x27 _x18 _x15 _x24)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c1475 h _x5 _x4 _x24 _x12 t _x27)
  have h2 : ¬ p 5 6 := fun t => c1408 h h0 _x3 _x22 h1 _x11 t
  have h3 : ¬ p 1 2 := fun t => c658 h h0 _x3 _x22 h1 t _x17
  exact c767 h _x5 _x4 _x15 h3 _x12 h2
theorem c4887 (_x21 : p 3 6) (_x25 : ¬ p 4 7) (_x24 : p 4 6) (_x11 : p 1 5) (_x10 : p 1 4) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c204 h _x3 _x2 _x17 _x24 _x10 t
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 1 2 := fun t => c176 h _x3 _x2 t _x10 _x24 _x21
  have h3 : p 3 5 := Classical.byContradiction (fun t => c113 h _x5 h1 _x15 h2 h0 t)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c795 h _x5 t h2 _x15 _x25 _x27)
  exact c392 h _x2 h4 _x11 h3 _x21 _x17
theorem c4889 (_x13 : p 1 7) (_x9 : ¬ p 1 3) (_x24 : p 4 6) (_x10 : p 1 4) (_x17 : p 2 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 0 6 := fun t => c1336 h t _x3 _x22 _x13 _x10 _x24
  have h1 : ¬ p 2 3 := fun t => c2334 h _x13 _x10 _x24 _x17 t _x22
  exact c235 h h0 _x4 _x15 h1 _x9 _x12
theorem c4890 (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4884 h t _x22 _x15 _x18 _x12 _x27 _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c4881 h t _x18 _x12 _x27 _x3 _x2
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 1 5 := Classical.byContradiction (fun t => c4885 h t _x10 _x22 _x15 _x18 _x12 _x27 _x3 _x2)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c4886 h t h3 h0 _x22 _x15 h1 _x18 _x12 _x27 h2 _x3)
  have h5 : ¬ p 4 7 := fun t => c1768 h _x3 _x2 h0 h4 t _x22
  have h6 : ¬ p 1 3 := fun t => c204 h _x3 _x2 h0 h4 _x10 t
  have h7 : ¬ p 3 6 := fun t => c4887 h t h5 h4 h3 _x10 h0 _x15 h1 _x27 _x3 _x2
  have h8 : ¬ p 1 7 := fun t => c4889 h t h6 h4 _x10 h0 _x22 _x15 _x12 h2 _x3
  have h9 : p 3 4 := Classical.byContradiction (fun t => c1271 h h1 h2 t h6 h8 _x27)
  have h10 : p 5 6 := Classical.byContradiction (fun t => c1481 h h1 h2 h5 h8 _x12 t)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c2345 h h8 _x12 h7 t _x15 h5)
  exact c2136 h h3 _x10 h9 h11 h0 h10
theorem c4891 (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c4881 h t _x18 _x12 _x27 _x3 _x2
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c4884 h t _x22 _x15 _x18 _x12 _x27 _x3 _x2)
  have h3 : ¬ p 1 4 := fun t => c4890 h t _x22 _x15 _x18 _x12 _x27 _x3 _x2
  have h4 : p 1 2 := Classical.byContradiction (fun t => c879 h h0 h1 h3 t _x18 _x27)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c2451 h _x12 h3 _x15 _x18 _x27 t)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c807 h h0 t h3 _x15 _x18 _x27)
  have h7 : ¬ p 3 5 := fun t => c372 h _x3 h6 h4 h2 h5 t
  have h8 : p 1 3 := Classical.byContradiction (fun t => c2235 h h3 t h7 _x27 _x18 _x15)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c1147 h h0 h1 h3 _x12 t h7)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c4423 h t h8 h9 _x18 _x27 h2 h3 _x22 _x15 h0 _x2)
  exact c444 h _x3 _x2 h2 h5 h10 h8
theorem c4892 (_x10 : p 1 4) (_x11 : p 1 5) (_x24 : p 4 6) (_x1 : p 0 1) (_x20 : p 3 5) (_x15 : ¬ p 2 4) (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c1080 h _x3 _x1 _x10 _x24 t _x20
  have h1 : ¬ p 0 6 := fun t => c1126 h t _x3 _x20 _x11 _x10 _x24
  exact c1923 h h1 _x4 _x15 _x18 _x27 h0
theorem c4893 (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c1719 h _x5 _x4 _x15 t _x22 _x27)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c1723 h _x5 _x4 _x15 _x18 _x22 t)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c995 h _x5 t _x12 _x17 _x18 _x27)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c1931 h _x5 _x4 t _x17 _x18 _x27)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c771 h _x5 _x4 _x15 _x17 _x12 t)
  have h5 : ¬ p 1 4 := fun t => c4892 h t h4 h3 h2 h1 _x15 _x18 _x27 _x4 _x3
  have h6 : p 1 2 := Classical.byContradiction (fun t => c879 h _x5 _x4 h5 t _x18 _x27)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c2451 h _x12 h5 _x15 _x18 _x27 t)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c2331 h _x12 h5 t _x22 _x18 _x17)
  exact c2044 h h4 h6 h0 h8 h3 h7
theorem c4894 (_x11 : ¬ p 1 5) (_x10 : p 1 4) (_x17 : p 2 6) (_x14 : p 2 3) (_x15 : ¬ p 2 4) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c2481 h _x12 _x11 _x27 _x18 _x15 t)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c825 h _x4 t _x11 _x27 _x18 _x15)
  exact c154 h _x3 h1 _x10 h0 _x17 _x14
theorem c4895 (_x24 : ¬ p 4 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4893 h t _x22 _x15 _x5 _x18 _x12 _x27 _x4 _x3)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c1719 h _x5 _x4 _x15 t _x22 _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c1723 h _x5 _x4 _x15 _x18 _x22 t)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c1953 h t _x5 _x27 _x18 _x15 _x24)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c2319 h _x12 t _x22 _x18 _x15 _x24)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1475 h _x5 _x4 _x24 _x12 t _x27)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c4835 h _x24 h3 t h2 h0 _x15 _x18 _x12 _x27 _x4 _x3)
  exact c668 h h6 h3 h0 h1 h4 h5
theorem c4896 (_x10 : p 1 4) (_x24 : p 4 6) (_x17 : p 2 6) (_x14 : p 2 3) (_x20 : p 3 5) (_x15 : ¬ p 2 4) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c4894 h t _x10 _x17 _x14 _x15 _x18 _x12 _x27 _x4 _x3)
  exact c2146 h h0 _x10 _x24 _x17 _x14 _x20
theorem c4897 (_x15 : ¬ p 2 4) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c4881 h t _x18 _x12 _x27 _x3 _x2
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 3 7 := fun t => c4891 h t _x15 _x18 _x12 _x27 _x3 _x2
  have h3 : p 3 5 := Classical.byContradiction (fun t => c1723 h h0 h1 _x15 _x18 h2 t)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c1719 h h0 h1 _x15 t h2 _x27)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c4893 h t h2 _x15 h0 _x18 _x12 _x27 h1 _x3)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c4895 h t h2 _x15 h0 _x18 _x12 _x27 h1 _x3)
  have h7 : ¬ p 1 4 := fun t => c4896 h t h6 h5 h4 h3 _x15 _x18 _x12 _x27 h1 _x3
  have h8 : p 1 3 := Classical.byContradiction (fun t => c1263 h h0 h1 h7 t h2 _x27)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c2451 h _x12 h7 _x15 _x18 _x27 t)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c807 h h0 t h7 _x15 _x18 _x27)
  exact c380 h _x2 h10 h8 h3 h9 h5
theorem c4898 (_x11 : ¬ p 1 5) (_x10 : p 1 4) (_x24 : p 4 6) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x2 : p 0 2) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1029 h t _x5 _x11 _x12 _x17 _x18)
  have h1 : ¬ p 1 3 := fun t => c310 h h0 _x2 _x15 _x10 t _x22
  have h2 : ¬ p 3 6 := fun t => c1758 h h0 _x2 _x15 _x24 t _x22
  exact c2387 h _x11 h1 h2 _x17 _x18 _x27
theorem c4899 (_x10 : p 1 4) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c4881 h t _x18 _x12 _x27 _x3 _x2
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : p 4 6 := Classical.byContradiction (fun t => c1931 h h0 h1 t _x17 _x18 _x27)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c995 h h0 t _x12 _x17 _x18 _x27)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c4897 h t _x18 _x12 _x27 _x3 _x2)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c4898 h t _x10 h2 _x17 _x22 h4 h0 _x18 _x12 _x27 _x2)
  have h6 : ¬ p 5 6 := fun t => c708 h _x2 h3 h5 t h2 h4
  have h7 : ¬ p 3 5 := fun t => c72 h _x3 _x2 h4 _x10 h5 t
  have h8 : p 4 7 := Classical.byContradiction (fun t => c1937 h h0 h1 t _x18 _x17 h6)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c2383 h _x12 t h7 _x27 _x18 _x17)
  exact c264 h _x2 h3 h9 _x22 h8 h4
theorem c4900 (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4897 h t _x18 _x12 _x27 _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c4881 h t _x18 _x12 _x27 _x3 _x2
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 0 1 := Classical.byContradiction (fun t => c995 h h1 t _x12 _x17 _x18 _x27)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c1931 h h1 h2 t _x17 _x18 _x27)
  have h5 : ¬ p 1 4 := fun t => c4899 h t _x17 _x22 _x18 _x12 _x27 _x3 _x2
  have h6 : p 1 2 := Classical.byContradiction (fun t => c879 h h1 h2 h5 t _x18 _x27)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c2455 h _x12 h5 t _x27 _x18 _x17)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c763 h h1 h2 h5 _x12 _x17 t)
  have h9 : ¬ p 4 7 := fun t => c248 h _x3 h3 h6 h0 t _x22
  have h10 : ¬ p 0 6 := fun t => c678 h t h3 h6 h8 h7 h4
  exact c1499 h h10 h1 _x27 h9 h5 _x12
theorem c4901 (_x10 : p 1 4) (_x22 : p 3 7) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4900 h t _x22 _x18 _x12 _x27 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4897 h t _x18 _x12 _x27 _x3 _x2)
  have h2 : ¬ p 0 5 := fun t => c4881 h t _x18 _x12 _x27 _x3 _x2
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h1 _x10 t _x22
  have h5 : p 4 6 := Classical.byContradiction (fun t => c1475 h h2 h3 t _x12 h4 _x27)
  have h6 : ¬ p 4 7 := fun t => c1768 h _x3 _x2 h0 h5 t _x22
  have h7 : ¬ p 1 3 := fun t => c204 h _x3 _x2 h0 h5 _x10 t
  have h8 : p 3 5 := Classical.byContradiction (fun t => c1281 h h2 h3 h6 h4 h7 t)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c1481 h h2 h3 h6 h4 _x12 t)
  exact c1536 h _x3 _x2 h1 h5 h9 h8
theorem c4902 (_x24 : ¬ p 4 6) (_x22 : p 3 7) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c4881 h t _x18 _x12 _x27 _x3 _x2
  have h2 : ¬ p 1 4 := fun t => c4901 h t _x22 _x18 _x12 _x27 _x3 _x2
  have h3 : p 1 2 := Classical.byContradiction (fun t => c879 h h1 h0 h2 t _x18 _x27)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c4900 h t _x22 _x18 _x12 _x27 _x3 _x2)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c4897 h t _x18 _x12 _x27 _x3 _x2)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c1475 h h1 h0 _x24 _x12 t _x27)
  have h7 : ¬ p 0 6 := fun t => c658 h t _x3 _x22 h6 h3 h4
  have h8 : p 4 7 := Classical.byContradiction (fun t => c1499 h h7 h1 _x27 t h2 _x12)
  have h9 : ¬ p 1 3 := fun t => c316 h _x3 _x2 h5 h8 h6 t
  have h10 : ¬ p 3 4 := fun t => c300 h _x3 _x2 h3 h6 h8 t
  have h11 : p 3 5 := Classical.byContradiction (fun t => c1161 h h1 h0 _x24 _x12 h9 t)
  have h12 : p 4 5 := Classical.byContradiction (fun t => c1175 h h7 h1 t h10 h9 _x12)
  exact c2178 h h6 h3 h5 h12 h11 _x22
theorem c4903 (_x22 : p 3 7) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4897 h t _x18 _x12 _x27 _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c4881 h t _x18 _x12 _x27 _x3 _x2
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 2 6 := Classical.byContradiction (fun t => c4900 h t _x22 _x18 _x12 _x27 _x3 _x2)
  have h4 : ¬ p 1 4 := fun t => c4901 h t _x22 _x18 _x12 _x27 _x3 _x2
  have h5 : p 1 2 := Classical.byContradiction (fun t => c879 h h1 h2 h4 t _x18 _x27)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c4902 h t _x22 _x18 _x12 _x27 _x3 _x2)
  have h7 : ¬ p 4 7 := fun t => c1768 h _x3 _x2 h3 h6 t _x22
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1499 h t h1 _x27 h7 h4 _x12)
  have h9 : ¬ p 1 3 := fun t => c206 h h8 _x3 t h5 h0 h6
  have h10 : ¬ p 1 7 := fun t => c658 h h8 _x3 _x22 t h5 h3
  have h11 : p 3 4 := Classical.byContradiction (fun t => c1271 h h1 h2 t h9 h10 _x27)
  have h12 : p 3 5 := Classical.byContradiction (fun t => c1281 h h1 h2 h7 h10 h9 t)
  have h13 : p 5 6 := Classical.byContradiction (fun t => c1481 h h1 h2 h7 h10 _x12 t)
  exact c1526 h h8 _x2 h0 h11 h12 h13
theorem c4904 (_x11 : ¬ p 1 5) (_x21 : ¬ p 3 6) (_x10 : p 1 4) (_x1 : p 0 1) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x15 : p 2 4) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x3 : p 0 3) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c2403 h _x12 _x11 t _x22 _x18 _x17)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2399 h _x12 _x11 t _x18 _x22 _x21)
  exact c28 h _x3 _x1 _x10 _x15 h1 h0
theorem c4905 (_x9 : p 1 3) (_x10 : p 1 4) (_x24 : p 4 6) (_x1 : p 0 1) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : ¬ p 3 6 := fun t => c144 h _x2 _x1 _x9 t _x24 _x15
  have h2 : p 1 5 := Classical.byContradiction (fun t => c4904 h t h1 _x10 _x1 _x17 _x22 _x15 _x18 _x12 _x3)
  have h3 : ¬ p 5 6 := fun t => c708 h _x2 _x1 h2 t _x24 _x15
  have h4 : ¬ p 3 5 := fun t => c72 h _x3 _x2 _x15 _x10 h2 t
  have h5 : p 4 7 := Classical.byContradiction (fun t => c1937 h _x5 h0 t _x18 _x17 h3)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c2369 h _x12 t _x18 _x22 h4 h3)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1873 h t _x5 h4 h1 _x17 _x18)
  exact c326 h h7 _x3 _x9 h6 _x15 h5
theorem c4906 (_x9 : ¬ p 1 3) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c4881 h t _x18 _x12 _x27 _x3 _x2
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : p 4 6 := Classical.byContradiction (fun t => c1931 h h0 h1 t _x17 _x18 _x27)
  have h3 : ¬ p 3 7 := fun t => c4903 h t _x18 _x12 _x27 _x3 _x2
  have h4 : p 2 4 := Classical.byContradiction (fun t => c4897 h t _x18 _x12 _x27 _x3 _x2)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c2383 h _x12 _x9 t _x27 _x18 _x17)
  have h6 : ¬ p 1 5 := fun t => c4694 h _x12 h2 h3 t _x9 _x27 _x17 _x18 h4 h0
  have h7 : p 5 6 := Classical.byContradiction (fun t => c2393 h h6 _x9 h3 _x18 _x17 t)
  exact c1536 h _x3 _x2 h4 h2 h7 h5
theorem c4907 (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4903 h t _x18 _x12 _x27 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4897 h t _x18 _x12 _x27 _x3 _x2)
  have h2 : ¬ p 0 5 := fun t => c4881 h t _x18 _x12 _x27 _x3 _x2
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : p 0 1 := Classical.byContradiction (fun t => c995 h h2 t _x12 _x17 _x18 _x27)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c1931 h h2 h3 t _x17 _x18 _x27)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c4906 h t _x17 _x18 _x12 _x27 _x3 _x2)
  have h7 : ¬ p 3 6 := fun t => c144 h _x2 h4 h6 t h5 h1
  have h8 : ¬ p 1 4 := fun t => c4905 h h6 t h5 h4 _x17 h0 h1 h2 _x18 _x12 _x3 _x2
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2527 h _x12 h8 t _x27 h0 h7)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c1147 h h2 h3 h8 _x12 h7 t)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c879 h h2 h3 h8 t _x18 _x27)
  exact c8 h _x3 h4 h11 h1 h9 h10
theorem c4908 (_x24 : ¬ p 4 6) (_x10 : p 1 4) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4907 h t _x18 _x12 _x27 _x3 _x2)
  have h1 : ¬ p 3 7 := fun t => c4903 h t _x18 _x12 _x27 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4897 h t _x18 _x12 _x27 _x3 _x2)
  have h3 : ¬ p 0 5 := fun t => c4881 h t _x18 _x12 _x27 _x3 _x2
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 3 6 := Classical.byContradiction (fun t => c2003 h h3 h4 _x24 t h1 _x27)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c1475 h h3 h4 _x24 _x12 t _x27)
  have h7 : ¬ p 0 1 := fun t => c148 h _x3 t _x10 h2 h0 h5
  have h8 : p 4 7 := Classical.byContradiction (fun t => c1451 h h3 h7 _x12 _x24 t _x27)
  have h9 : ¬ p 1 3 := fun t => c316 h _x3 _x2 h2 h8 h6 t
  have h10 : ¬ p 0 7 := fun t => c1786 h t _x3 h5 h0 h2 h8
  exact c1349 h h10 h4 _x24 _x12 h9 h1
theorem c4909 (_x1 : p 0 1) (_x11 : ¬ p 1 5) (_x24 : p 4 6) (_x10 : p 1 4) (_x17 : p 2 6) (_x15 : p 2 4) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 2 3 := fun t => c154 h _x3 _x1 _x10 _x24 _x17 t
  have h1 : ¬ p 3 6 := fun t => c148 h _x3 _x1 _x10 _x15 _x17 t
  exact c2409 h _x12 _x11 _x27 _x18 h0 h1
theorem c4910 (_x1 : ¬ p 0 1) (_x10 : p 1 4) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4907 h t _x18 _x12 _x27 _x3 _x2)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c4908 h t _x10 _x18 _x12 _x27 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c204 h _x3 _x2 h0 h1 _x10 t
  have h3 : ¬ p 3 7 := fun t => c4903 h t _x18 _x12 _x27 _x3 _x2
  have h4 : ¬ p 0 5 := fun t => c4881 h t _x18 _x12 _x27 _x3 _x2
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : p 3 6 := Classical.byContradiction (fun t => c1379 h h4 _x1 _x12 t h3 _x27)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c1187 h h5 _x1 h2 h3 _x27 t)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c501 h h4 _x1 h2 h3 _x18 t)
  exact c1544 h _x3 _x2 h8 h7 h1 h6
theorem c4911 (_x10 : p 1 4) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4907 h t _x18 _x12 _x27 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4897 h t _x18 _x12 _x27 _x3 _x2)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c4908 h t _x10 _x18 _x12 _x27 _x3 _x2)
  have h3 : ¬ p 1 3 := fun t => c204 h _x3 _x2 h0 h2 _x10 t
  have h4 : p 0 1 := Classical.byContradiction (fun t => c4910 h t _x10 _x18 _x12 _x27 _x3 _x2)
  have h5 : ¬ p 2 3 := fun t => c154 h _x3 h4 _x10 h2 h0 t
  have h6 : p 1 5 := Classical.byContradiction (fun t => c4909 h h4 t h2 _x10 h0 h1 _x18 _x12 _x27 _x3)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c2379 h _x12 h3 h5 _x18 _x27 t)
  exact c708 h _x2 h4 h6 h7 h2 h1
theorem c4912 (_x24 : ¬ p 4 6) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c4881 h t _x18 _x12 _x27 _x3 _x2
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 3 7 := fun t => c4903 h t _x18 _x12 _x27 _x3 _x2
  have h3 : ¬ p 1 4 := fun t => c4911 h t _x18 _x12 _x27 _x3 _x2
  have h4 : p 1 3 := Classical.byContradiction (fun t => c1263 h h0 h1 h3 t h2 _x27)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c4907 h t _x18 _x12 _x27 _x3 _x2)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c4897 h t _x18 _x12 _x27 _x3 _x2)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c2003 h h0 h1 _x24 t h2 _x27)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c1475 h h0 h1 _x24 _x12 t _x27)
  have h9 : ¬ p 4 7 := fun t => c2314 h h8 h4 h7 h5 h6 t
  have h10 : ¬ p 0 7 := fun t => c638 h t _x2 h5 h7 h4 h8
  have h11 : p 1 5 := Classical.byContradiction (fun t => c1485 h h10 h0 t _x12 _x24 h9)
  have h12 : p 5 6 := Classical.byContradiction (fun t => c1465 h h10 h1 h3 _x12 t _x27)
  exact c444 h _x3 _x2 h5 h12 h11 h4
theorem c4913 (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c4881 h t _x18 _x12 _x27 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4897 h t _x18 _x12 _x27 _x3 _x2)
  have h3 : ¬ p 3 7 := fun t => c4903 h t _x18 _x12 _x27 _x3 _x2
  have h4 : ¬ p 1 4 := fun t => c4911 h t _x18 _x12 _x27 _x3 _x2
  have h5 : p 1 3 := Classical.byContradiction (fun t => c1263 h h1 h0 h4 t h3 _x27)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c879 h h1 h0 h4 t _x18 _x27)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c4912 h t _x18 _x12 _x27 _x3 _x2)
  have h8 : ¬ p 0 6 := fun t => c206 h t _x3 h5 h6 h2 h7
  have h9 : p 4 7 := Classical.byContradiction (fun t => c1499 h h8 h1 _x27 t h4 _x12)
  have h10 : ¬ p 1 7 := fun t => c316 h _x3 _x2 h2 h9 t h5
  have h11 : p 2 5 := Classical.byContradiction (fun t => c883 h h1 h0 h4 h10 _x18 t)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c1343 h h8 h0 h4 h10 h3 t)
  have h13 : p 4 5 := Classical.byContradiction (fun t => c1471 h h8 h0 t _x27 h10 _x12)
  exact c1544 h _x3 _x2 h11 h13 h7 h12
theorem c4914 (_x9 : p 1 3) (_x5 : p 0 5) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h1 : ¬ p 4 7 := fun t => c324 h _x3 _x2 h0 t _x10 _x9
  have h2 : ¬ p 1 5 := fun t => c562 h _x5 _x2 h0 _x22 _x9 t
  exact c2483 h _x12 h2 _x27 h1 _x15 _x17
theorem c4915 (_x26 : ¬ p 5 6) (_x25 : p 4 7) (_x11 : ¬ p 1 5) (_x9 : ¬ p 1 3) (_x17 : ¬ p 2 6) (_x24 : ¬ p 4 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x18 : p 2 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2091 h _x11 _x9 t _x15 _x24 _x26)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c705 h _x4 t _x11 _x26 _x17 _x15)
  exact c274 h _x3 h1 _x10 _x25 _x18 h0
theorem c4916 (_x11 : ¬ p 1 5) (_x5 : p 0 5) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x24 : ¬ p 4 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4914 h t _x5 _x22 _x17 _x10 _x15 _x12 _x27 _x3 _x2
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 4 7 := Classical.byContradiction (fun t => c2483 h _x12 _x11 _x27 t _x15 _x17)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c4915 h t h3 _x11 h0 _x17 _x24 _x10 _x15 h1 h2 _x3)
  have h5 : ¬ p 3 6 := fun t => c1844 h _x5 _x2 h1 _x22 t h4
  have h6 : p 0 1 := Classical.byContradiction (fun t => c141 h h2 t h0 h5 _x17 _x15)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c2121 h _x11 h0 h5 _x24 _x15 t)
  exact c814 h _x5 h6 _x10 h3 h1 h7
theorem c4917 (_x5 : p 0 5) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x24 : ¬ p 4 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 1 3 := fun t => c4914 h t _x5 _x22 _x17 _x10 _x15 _x12 _x27 _x3 _x2
  have h3 : p 1 5 := Classical.byContradiction (fun t => c4916 h t _x5 _x22 _x17 _x24 _x10 _x15 _x12 _x27 _x3 _x2)
  have h4 : ¬ p 4 7 := fun t => c1258 h _x5 _x3 _x22 t _x10 h3
  have h5 : ¬ p 1 2 := fun t => c588 h _x5 _x3 _x22 h0 t h3
  have h6 : p 3 5 := Classical.byContradiction (fun t => c2503 h _x12 h2 t _x27 h4 _x24)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c2427 h _x12 h5 _x15 h4 _x27 t)
  have h8 : ¬ p 1 7 := fun t => c560 h _x3 _x2 h0 t h3 h6
  have h9 : ¬ p 0 6 := fun t => c1842 h t _x2 h0 _x22 h6 h7
  exact c3569 h h9 h1 _x2 h8 _x17 _x3 h3 h2 h4 h7
theorem c4918 (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x24 : ¬ p 4 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 0 5 := fun t => c4917 h t _x22 _x17 _x24 _x10 _x15 _x12 _x27 _x3 _x2
  have h3 : p 1 7 := Classical.byContradiction (fun t => c1475 h h2 h1 _x24 _x12 t _x27)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c771 h h2 h1 _x15 _x17 _x12 t)
  have h5 : ¬ p 3 4 := fun t => c320 h _x3 _x2 h0 h3 _x10 t
  have h6 : ¬ p 3 5 := fun t => c560 h _x3 _x2 h0 h3 h4 t
  have h7 : ¬ p 2 5 := fun t => c552 h _x3 _x2 t h4 h3 _x22
  have h8 : p 0 1 := Classical.byContradiction (fun t => c1097 h h2 t _x12 _x24 h5 h6)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c1609 h t h1 h5 h6 h7 _x17)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c1603 h h2 h1 _x15 _x17 t h6)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c2065 h _x12 t h7 h6 h5 _x24)
  exact c604 h h9 h8 h11 h0 _x22 h10
theorem c4919 (_x9 : p 1 3) (_x5 : p 0 5) (_x17 : ¬ p 2 6) (_x24 : ¬ p 4 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4918 h t _x17 _x24 _x10 _x15 _x12 _x27 _x3 _x2
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h2 : ¬ p 4 7 := fun t => c324 h _x3 _x2 h1 t _x10 _x9
  have h3 : p 3 6 := Classical.byContradiction (fun t => c4308 h _x27 _x17 h0 _x24 t _x15 _x9 _x10 _x3 _x2)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c2483 h _x12 t _x27 h2 _x15 _x17)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c4817 h t h4 h3 _x17 h0 _x10 _x15 _x5 _x27 _x3 _x2)
  have h6 : ¬ p 1 2 := fun t => c412 h _x5 _x2 t _x9 h3 h5
  have h7 : p 2 5 := Classical.byContradiction (fun t => c2431 h _x12 h6 t _x27 h2 _x24)
  have h8 : ¬ p 4 5 := fun t => c84 h _x3 _x2 h7 t _x10 _x9
  have h9 : ¬ p 1 7 := fun t => c572 h _x5 _x3 _x9 t h1 h7
  exact c2485 h h9 _x12 _x17 _x15 h8 _x27
theorem c4920 (_x5 : p 0 5) (_x17 : ¬ p 2 6) (_x24 : ¬ p 4 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4918 h t _x17 _x24 _x10 _x15 _x12 _x27 _x3 _x2
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c4919 h t _x5 _x17 _x24 _x10 _x15 _x12 _x27 _x3 _x2
  have h3 : p 4 7 := Classical.byContradiction (fun t => c2323 h _x12 h2 h0 t _x15 _x17)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c2517 h _x12 h2 h0 _x27 t _x24)
  have h5 : ¬ p 1 5 := fun t => c874 h _x5 _x2 h1 h3 _x10 t
  have h6 : ¬ p 2 3 := fun t => c1690 h _x5 _x3 t h1 h3 h4
  exact c2411 h _x12 h5 _x27 h0 h6 _x17
theorem c4921 (_x17 : ¬ p 2 6) (_x24 : ¬ p 4 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 3 7 := fun t => c4918 h t _x17 _x24 _x10 _x15 _x12 _x27 _x3 _x2
  have h3 : ¬ p 0 5 := fun t => c4920 h t _x17 _x24 _x10 _x15 _x12 _x27 _x3 _x2
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1475 h h3 h1 _x24 _x12 t _x27)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c771 h h3 h1 _x15 _x17 _x12 t)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c1719 h h3 h1 _x15 t h2 _x27)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c2003 h h3 h1 _x24 t h2 _x27)
  have h8 : ¬ p 3 4 := fun t => c320 h _x3 _x2 h0 h4 _x10 t
  have h9 : ¬ p 5 6 := fun t => c2408 h h4 h5 t h7 h6 h0
  exact c2595 h _x17 _x15 h8 h2 _x27 h9
theorem c4922 (_x9 : p 1 3) (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x22 : p 3 7) (_x17 : p 2 6) (_x10 : p 1 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 4 7 := fun t => c324 h _x3 _x2 h0 t _x10 _x9
  have h3 : p 0 6 := Classical.byContradiction (fun t => c1483 h t h1 h2 _x27 _x11 _x12)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c1455 h h1 t _x12 _x26 _x27 h2)
  exact c608 h h3 h4 _x9 _x22 h0 _x17
theorem c4923 (_x21 : p 3 6) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x5 : p 0 5) (_x22 : p 3 7) (_x17 : p 2 6) (_x24 : ¬ p 4 6) (_x15 : ¬ p 2 4) (_x18 : p 2 7) (_x12 : ¬ p 1 6) : False := by
  have h0 : ¬ p 2 5 := fun t => c1870 h _x7 _x5 t _x17 _x21 _x22
  have h1 : ¬ p 3 5 := fun t => c1874 h _x7 _x5 t _x21 _x17 _x18
  exact c2109 h _x12 _x9 h1 h0 _x15 _x24
theorem c4924 (_x11 : ¬ p 1 5) (_x5 : p 0 5) (_x22 : p 3 7) (_x24 : ¬ p 4 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4921 h t _x24 _x10 _x15 _x12 _x27 _x3 _x2)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c1866 h _x5 _x3 _x22 h1 h0 t
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : p 0 7 := Classical.byContradiction (fun t => c1473 h t h3 _x24 _x12 _x11 _x27)
  have h5 : ¬ p 1 3 := fun t => c4922 h t _x11 h2 _x22 h0 _x10 _x12 _x27 _x3 _x2
  have h6 : ¬ p 3 6 := fun t => c4923 h t h5 h4 _x5 _x22 h0 _x24 _x15 h1 _x12
  have h7 : p 2 5 := Classical.byContradiction (fun t => c2121 h _x11 h5 h6 _x24 _x15 t)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c2507 h _x11 h5 h6 _x24 t _x27)
  have h9 : ¬ p 3 4 := fun t => c1700 h _x5 _x3 t h8 h1 h7
  have h10 : ¬ p 1 2 := fun t => c296 h _x3 _x2 t _x10 h8 _x22
  exact c2055 h _x11 h10 _x15 h9 h6 h2
theorem c4925 (_x5 : p 0 5) (_x22 : p 3 7) (_x24 : ¬ p 4 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4921 h t _x24 _x10 _x15 _x12 _x27 _x3 _x2)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c1866 h _x5 _x3 _x22 h1 h0 t
  have h3 : p 1 5 := Classical.byContradiction (fun t => c4924 h t _x5 _x22 _x24 _x10 _x15 _x12 _x27 _x3 _x2)
  have h4 : ¬ p 4 7 := fun t => c1258 h _x5 _x3 _x22 t _x10 h3
  have h5 : ¬ p 1 2 := fun t => c588 h _x5 _x3 _x22 h1 t h3
  exact c2427 h _x12 h5 _x15 h4 _x27 h2
theorem c4926 (_x11 : ¬ p 1 5) (_x19 : ¬ p 3 4) (_x5 : ¬ p 0 5) (_x22 : p 3 7) (_x17 : p 2 6) (_x24 : ¬ p 4 6) (_x18 : p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c1475 h _x5 _x4 _x24 _x12 t _x27)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1473 h t _x4 _x24 _x12 _x11 _x27)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c1155 h _x5 _x4 _x19 t _x12 _x11)
  have h3 : ¬ p 1 3 := fun t => c638 h h1 _x2 _x17 h2 t h0
  have h4 : p 3 5 := Classical.byContradiction (fun t => c1161 h _x5 _x4 _x24 _x12 h3 t)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c1151 h _x5 _x4 _x19 h3 _x12 t)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c1165 h t _x5 _x11 h3 _x19 _x24)
  exact c1842 h h6 _x2 _x18 _x22 h4 h5
theorem c4927 (_x22 : p 3 7) (_x24 : ¬ p 4 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4921 h t _x24 _x10 _x15 _x12 _x27 _x3 _x2)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : ¬ p 0 5 := fun t => c4925 h t _x22 _x24 _x10 _x15 _x12 _x27 _x3 _x2
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1475 h h3 h2 _x24 _x12 t _x27)
  have h5 : ¬ p 3 4 := fun t => c320 h _x3 _x2 h1 h4 _x10 t
  have h6 : p 1 5 := Classical.byContradiction (fun t => c4926 h t h5 h3 _x22 h0 _x24 h1 _x12 _x27 h2 _x2)
  have h7 : ¬ p 3 5 := fun t => c560 h _x3 _x2 h1 h4 h6 t
  have h8 : p 1 3 := Classical.byContradiction (fun t => c1161 h h3 h2 _x24 _x12 t h7)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c1097 h h3 t _x12 _x24 h5 h7)
  have h10 : ¬ p 4 7 := fun t => c324 h _x3 _x2 h1 t _x10 h8
  have h11 : ¬ p 0 6 := fun t => c648 h t _x3 h8 h4 h1 h0
  have h12 : ¬ p 3 6 := fun t => c620 h _x3 h9 h4 h1 h0 t
  exact c2027 h h11 h3 _x27 h10 h5 h12
theorem c4928 (_x11 : ¬ p 1 5) (_x5 : p 0 5) (_x24 : ¬ p 4 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4927 h t _x24 _x10 _x15 _x12 _x27 _x3 _x2
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1473 h t h2 _x24 _x12 _x11 _x27)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c2553 h _x12 _x11 _x27 h0 t _x24)
  have h5 : ¬ p 1 7 := fun t => c320 h _x3 _x2 h1 t _x10 h4
  have h6 : ¬ p 1 2 := fun t => c342 h h3 _x3 h4 _x10 t h1
  have h7 : p 2 3 := Classical.byContradiction (fun t => c2349 h h5 _x12 _x24 _x15 t h0)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c2285 h h5 h6 _x15 _x24 t h0)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c2425 h h5 h6 _x15 _x24 t _x27)
  exact c1880 h h3 _x5 h9 h8 h7 h1
theorem c4929 (_x9 : p 1 3) (_x5 : p 0 5) (_x24 : ¬ p 4 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c4928 h t _x5 _x24 _x10 _x15 _x12 _x27 _x3 _x2)
  have h1 : ¬ p 3 7 := fun t => c4927 h t _x24 _x10 _x15 _x12 _x27 _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c4921 h t _x24 _x10 _x15 _x12 _x27 _x3 _x2)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 5 6 := fun t => c444 h _x3 _x2 h2 t h0 _x9
  have h6 : p 2 3 := Classical.byContradiction (fun t => c2591 h _x15 t h1 _x27 h5 _x24)
  have h7 : ¬ p 1 7 := fun t => c580 h _x5 _x3 h6 h3 t h0
  have h8 : ¬ p 3 4 := fun t => c66 h _x5 _x2 h6 t _x10 h0
  have h9 : ¬ p 0 6 := fun t => c472 h t _x5 h0 _x9 h6 h2
  exact c1347 h h9 h4 h8 h1 h7 _x12
theorem c4930 (_x5 : p 0 5) (_x24 : ¬ p 4 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4927 h t _x24 _x10 _x15 _x12 _x27 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c4921 h t _x24 _x10 _x15 _x12 _x27 _x3 _x2)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : p 1 5 := Classical.byContradiction (fun t => c4928 h t _x5 _x24 _x10 _x15 _x12 _x27 _x3 _x2)
  have h5 : ¬ p 4 7 := fun t => c874 h _x5 _x2 h2 t _x10 h4
  have h6 : ¬ p 1 3 := fun t => c4929 h t _x5 _x24 _x10 _x15 _x12 _x27 _x3 _x2
  have h7 : p 4 5 := Classical.byContradiction (fun t => c2517 h _x12 h6 h0 _x27 t _x24)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1349 h t h3 _x24 _x12 h6 h0)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c2503 h _x12 h6 t _x27 h5 _x24)
  have h10 : ¬ p 1 7 := fun t => c870 h _x5 _x2 h2 t _x10 h7
  have h11 : ¬ p 1 2 := fun t => c910 h h8 _x5 h7 _x10 t h2
  have h12 : ¬ p 5 6 := fun t => c1854 h h8 _x3 h9 t h1 h2
  exact c2425 h h10 h11 _x15 _x24 h12 _x27
theorem c4931 (_x24 : ¬ p 4 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c4921 h t _x24 _x10 _x15 _x12 _x27 _x3 _x2)
  have h3 : ¬ p 3 7 := fun t => c4927 h t _x24 _x10 _x15 _x12 _x27 _x3 _x2
  have h4 : ¬ p 0 5 := fun t => c4930 h t _x24 _x10 _x15 _x12 _x27 _x3 _x2
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1475 h h4 h1 _x24 _x12 t _x27)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c2003 h h4 h1 _x24 t h3 _x27)
  have h7 : ¬ p 3 4 := fun t => c320 h _x3 _x2 h0 h5 _x10 t
  have h8 : ¬ p 0 1 := fun t => c620 h _x3 t h5 h0 h2 h6
  have h9 : p 1 5 := Classical.byContradiction (fun t => c2553 h _x12 t _x27 h3 h7 _x24)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c1097 h h4 h8 _x12 _x24 h7 t)
  exact c560 h _x3 _x2 h0 h5 h9 h10
theorem c4932 (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x22 : p 3 7) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c4931 h t _x10 _x15 _x12 _x27 _x3 _x2)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 4 7 := Classical.byContradiction (fun t => c2483 h _x12 _x11 _x27 t _x15 _x17)
  have h4 : ¬ p 1 2 := fun t => c296 h _x3 _x2 t _x10 h3 _x22
  have h5 : ¬ p 5 6 := fun t => c1916 h _x5 _x2 h1 h3 h0 t
  have h6 : ¬ p 3 6 := fun t => c1776 h _x3 _x2 h1 h3 h0 t
  have h7 : p 0 6 := Classical.byContradiction (fun t => c765 h t h2 _x15 h4 _x11 h5)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c2055 h _x11 h4 _x15 t h6 h5)
  exact c1770 h h7 _x2 h1 _x22 h8 h0
theorem c4933 (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x22 : p 3 7) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c4931 h t _x10 _x15 _x12 _x27 _x3 _x2)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : ¬ p 1 3 := fun t => c4914 h t _x5 _x22 _x17 _x10 _x15 _x12 _x27 _x3 _x2
  have h4 : p 1 5 := Classical.byContradiction (fun t => c4932 h t _x17 _x5 _x22 _x10 _x15 _x12 _x27 _x3 _x2)
  have h5 : ¬ p 4 7 := fun t => c1258 h _x5 _x3 _x22 t _x10 h4
  have h6 : ¬ p 1 2 := fun t => c588 h _x5 _x3 _x22 h1 t h4
  have h7 : ¬ p 3 6 := fun t => c1138 h _x5 _x3 t h0 _x10 h4
  have h8 : p 0 6 := Classical.byContradiction (fun t => c233 h t h2 _x15 h6 h3 h7)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c2427 h _x12 h6 _x15 h5 _x27 t)
  exact c3890 h h1 h7 h4 h3 _x17 _x15 _x10 h9 h8 _x5 _x2
theorem c4934 (_x5 : p 0 5) (_x22 : p 3 7) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c4931 h t _x10 _x15 _x12 _x27 _x3 _x2)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 2 6 := Classical.byContradiction (fun t => c4933 h t _x5 _x22 _x10 _x15 _x12 _x27 _x3 _x2)
  have h4 : ¬ p 1 3 := fun t => c204 h _x3 _x2 h3 h0 _x10 t
  have h5 : ¬ p 4 7 := fun t => c1768 h _x3 _x2 h3 h0 t _x22
  have h6 : ¬ p 5 6 := fun t => c1866 h _x5 _x3 _x22 h1 h3 t
  have h7 : ¬ p 1 5 := fun t => c754 h _x5 _x2 h3 h0 _x10 t
  have h8 : ¬ p 1 7 := fun t => c4889 h t h4 h0 _x10 h3 _x22 _x15 _x12 h2 _x3
  have h9 : p 0 6 := Classical.byContradiction (fun t => c1483 h t h2 h5 _x27 h7 _x12)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c2427 h _x12 t _x15 h5 _x27 h6)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c2493 h h8 _x12 h6 t _x15 h5)
  exact c786 h h9 _x5 h11 h10 _x10 h0
theorem c4935 (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c4934 h t _x22 _x10 _x15 _x12 _x27 _x3 _x2
  have h1 : p 4 6 := Classical.byContradiction (fun t => c4931 h t _x10 _x15 _x12 _x27 _x3 _x2)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 4 7 := fun t => c324 h _x3 _x2 h2 t _x10 _x9
  have h5 : p 0 6 := Classical.byContradiction (fun t => c1955 h t h0 _x27 h4 _x15 _x17)
  have h6 : ¬ p 1 7 := fun t => c952 h h5 _x2 h2 t _x10 h1
  have h7 : ¬ p 0 7 := fun t => c1366 h t h5 h1 _x10 _x9 _x22
  exact c961 h h7 h3 _x15 _x17 _x12 h6
theorem c4937 (_x25 : p 4 7) (_x9 : ¬ p 1 3) (_x5 : ¬ p 0 5) (_x22 : p 3 7) (_x24 : p 4 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x18 : p 2 7) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : ¬ p 1 2 := fun t => c296 h _x3 _x2 t _x10 _x25 _x22
  have h2 : ¬ p 3 6 := fun t => c1776 h _x3 _x2 _x18 _x25 _x24 t
  have h3 : p 1 7 := Classical.byContradiction (fun t => c887 h _x5 h0 _x15 h1 t _x27)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c233 h t h0 _x15 h1 _x9 h2)
  exact c1336 h h4 _x3 _x22 h3 _x10 _x24
theorem c4938 (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c4934 h t _x22 _x10 _x15 _x12 _x27 _x3 _x2
  have h1 : p 4 6 := Classical.byContradiction (fun t => c4931 h t _x10 _x15 _x12 _x27 _x3 _x2)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 1 3 := fun t => c4935 h t _x17 _x22 _x10 _x15 _x12 _x27 _x3 _x2
  have h5 : ¬ p 4 7 := fun t => c4937 h t h4 h0 _x22 h1 _x10 _x15 h2 _x27 _x3 _x2
  have h6 : p 0 6 := Classical.byContradiction (fun t => c1955 h t h0 _x27 h5 _x15 _x17)
  have h7 : ¬ p 1 7 := fun t => c952 h h6 _x2 h2 t _x10 h1
  have h8 : ¬ p 3 4 := fun t => c1770 h h6 _x2 h2 _x22 t h1
  exact c1271 h h0 h3 h8 h4 h7 _x27
theorem c4939 (_x22 : p 3 7) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c4931 h t _x10 _x15 _x12 _x27 _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 0 5 := fun t => c4934 h t _x22 _x10 _x15 _x12 _x27 _x3 _x2
  have h3 : p 2 6 := Classical.byContradiction (fun t => c4938 h t _x22 _x10 _x15 _x12 _x27 _x3 _x2)
  have h4 : ¬ p 1 3 := fun t => c204 h _x3 _x2 h3 h0 _x10 t
  have h5 : ¬ p 4 7 := fun t => c1768 h _x3 _x2 h3 h0 t _x22
  have h6 : ¬ p 1 7 := fun t => c4889 h t h4 h0 _x10 h3 _x22 _x15 _x12 h1 _x3
  have h7 : p 1 2 := Classical.byContradiction (fun t => c887 h h2 h1 _x15 t h6 _x27)
  have h8 : p 5 6 := Classical.byContradiction (fun t => c1481 h h2 h1 h5 h6 _x12 t)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c1271 h h2 h1 t h4 h6 _x27)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c1281 h h2 h1 h5 h6 h4 t)
  exact c2086 h _x10 h7 h3 h8 h10 h9
theorem c4940 (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4939 h t _x10 _x15 _x12 _x27 _x3 _x2
  have h1 : p 4 6 := Classical.byContradiction (fun t => c4931 h t _x10 _x15 _x12 _x27 _x3 _x2)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 4 7 := fun t => c324 h _x3 _x2 h2 t _x10 _x9
  have h5 : ¬ p 5 6 := fun t => c1108 h _x5 _x3 _x9 _x10 h1 t
  have h6 : p 3 4 := Classical.byContradiction (fun t => c2595 h _x17 _x15 t h0 _x27 h5)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1921 h t h3 _x15 _x17 h5 _x27)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c2427 h _x12 t _x15 h4 _x27 h5)
  exact c342 h h7 _x3 h6 _x10 h8 h2
theorem c4941 (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4939 h t _x10 _x15 _x12 _x27 _x3 _x2
  have h1 : p 4 6 := Classical.byContradiction (fun t => c4931 h t _x10 _x15 _x12 _x27 _x3 _x2)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h3 : ¬ p 1 3 := fun t => c4940 h t _x17 _x5 _x10 _x15 _x12 _x27 _x3 _x2
  have h4 : p 4 7 := Classical.byContradiction (fun t => c2323 h _x12 h3 h0 t _x15 _x17)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c2395 h _x12 h3 h0 _x27 t _x17)
  have h6 : ¬ p 5 6 := fun t => c1916 h _x5 _x2 h2 h4 h1 t
  have h7 : ¬ p 3 4 := fun t => c1700 h _x5 _x3 t h4 h2 h5
  exact c2595 h _x17 _x15 h7 h0 _x27 h6
theorem c4942 (_x13 : p 1 7) (_x21 : ¬ p 3 6) (_x26 : ¬ p 5 6) (_x17 : p 2 6) (_x5 : p 0 5) (_x22 : ¬ p 3 7) (_x24 : p 4 6) (_x10 : p 1 4) (_x18 : p 2 7) (_x4 : ¬ p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 5 := fun t => c870 h _x5 _x2 _x18 _x13 _x10 t
  have h1 : ¬ p 0 7 := fun t => c950 h t _x2 _x17 _x24 _x10 _x13
  exact c1997 h h1 _x4 h0 _x26 _x21 _x22
theorem c4943 (_x8 : ¬ p 1 2) (_x11 : ¬ p 1 5) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x24 : p 4 6) (_x15 : ¬ p 2 4) (_x18 : p 2 7) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c2175 h _x11 _x8 _x15 t _x22 _x27)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c885 h t _x4 _x15 _x8 _x11 _x27)
  exact c1782 h h1 _x3 h0 _x24 _x17 _x18
theorem c4944 (_x19 : p 3 4) (_x26 : ¬ p 5 6) (_x8 : p 1 2) (_x9 : ¬ p 1 3) (_x17 : p 2 6) (_x5 : p 0 5) (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 6 := fun t => c222 h t _x3 _x19 _x10 _x8 _x17
  exact c4275 h _x22 _x26 _x27 _x17 _x15 _x19 _x9 _x10 h0 _x5 _x3 _x2
theorem c4945 (_x25 : p 4 7) (_x17 : p 2 6) (_x5 : p 0 5) (_x22 : ¬ p 3 7) (_x24 : p 4 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x18 : p 2 7) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : ¬ p 1 5 := fun t => c754 h _x5 _x2 _x17 _x24 _x10 t
  have h2 : p 1 2 := Classical.byContradiction (fun t => c4943 h t h1 _x17 _x22 _x24 _x15 _x18 _x27 h0 _x3)
  have h3 : ¬ p 1 3 := fun t => c204 h _x3 _x2 _x17 _x24 _x10 t
  have h4 : ¬ p 5 6 := fun t => c1916 h _x5 _x2 _x18 _x25 _x24 t
  have h5 : ¬ p 3 6 := fun t => c1776 h _x3 _x2 _x18 _x25 _x24 t
  have h6 : ¬ p 1 7 := fun t => c4942 h t h5 h4 _x17 _x5 _x22 _x24 _x10 _x18 h0 _x2
  have h7 : ¬ p 3 4 := fun t => c4944 h t h4 h2 h3 _x17 _x5 _x22 _x10 _x15 _x27 _x3 _x2
  have h8 : p 0 1 := Classical.byContradiction (fun t => c1209 h h0 t h1 _x27 _x22 h7)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c2271 h h6 h1 t _x15 h7 _x22)
  exact c814 h _x5 h8 _x10 _x25 _x18 h9
theorem c4946 (_x5 : p 0 5) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4939 h t _x10 _x15 _x12 _x27 _x3 _x2
  have h1 : p 4 6 := Classical.byContradiction (fun t => c4931 h t _x10 _x15 _x12 _x27 _x3 _x2)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : p 2 6 := Classical.byContradiction (fun t => c4941 h t _x5 _x10 _x15 _x12 _x27 _x3 _x2)
  have h5 : ¬ p 1 3 := fun t => c204 h _x3 _x2 h4 h1 _x10 t
  have h6 : ¬ p 1 5 := fun t => c754 h _x5 _x2 h4 h1 _x10 t
  have h7 : p 1 2 := Classical.byContradiction (fun t => c4943 h t h6 h4 h0 h1 _x15 h2 _x27 h3 _x3)
  have h8 : ¬ p 4 7 := fun t => c4945 h t h4 _x5 h0 h1 _x10 _x15 h2 _x27 _x3 _x2
  have h9 : ¬ p 5 6 := fun t => c724 h _x5 _x2 h7 _x10 h1 t
  have h10 : p 3 4 := Classical.byContradiction (fun t => c2499 h _x12 h5 t h8 _x27 h9)
  exact c4944 h h10 h9 h7 h5 h4 _x5 h0 _x10 _x15 _x27 _x3 _x2
theorem c4947 (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x5 : ¬ p 0 5) (_x24 : p 4 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x18 : p 2 7) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 7 := fun t => c324 h _x3 _x2 _x18 t _x10 _x9
  have h1 : ¬ p 0 6 := fun t => c182 h t _x2 _x14 _x9 _x10 _x24
  exact c1955 h h1 _x5 _x27 h0 _x15 _x17
theorem c4948 (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4939 h t _x10 _x15 _x12 _x27 _x3 _x2
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 0 5 := fun t => c4946 h t _x10 _x15 _x12 _x27 _x3 _x2
  have h3 : p 2 3 := Classical.byContradiction (fun t => c1719 h h2 h1 _x15 t h0 _x27)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c4931 h t _x10 _x15 _x12 _x27 _x3 _x2)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h6 : ¬ p 1 3 := fun t => c4947 h t _x17 h3 h2 h4 _x10 _x15 h5 _x27 _x3 _x2
  have h7 : p 4 7 := Classical.byContradiction (fun t => c2323 h _x12 h6 h0 t _x15 _x17)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1427 h t h2 _x27 h0 h6 _x12)
  exact c1780 h h8 _x3 h3 h5 h7 h4
theorem c4949 (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : p 4 6 := Classical.byContradiction (fun t => c4931 h t _x10 _x15 _x12 _x27 _x3 _x2)
  have h3 : ¬ p 3 7 := fun t => c4939 h t _x10 _x15 _x12 _x27 _x3 _x2
  have h4 : ¬ p 0 5 := fun t => c4946 h t _x10 _x15 _x12 _x27 _x3 _x2
  have h5 : p 2 3 := Classical.byContradiction (fun t => c1719 h h4 h1 _x15 t h3 _x27)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c4948 h t _x10 _x15 _x12 _x27 _x3 _x2)
  have h7 : ¬ p 1 3 := fun t => c204 h _x3 _x2 h6 h2 _x10 t
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1427 h t h4 _x27 h3 h7 _x12)
  have h9 : ¬ p 1 7 := fun t => c952 h h8 _x2 h0 t _x10 h2
  have h10 : ¬ p 1 2 := fun t => c214 h h8 _x3 h5 t _x10 h2
  exact c887 h h4 h1 _x15 h10 h9 _x27
theorem c4950 (_x26 : ¬ p 5 6) (_x11 : ¬ p 1 5) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x18 : p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c2483 h _x12 _x11 _x27 t _x15 _x17)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c2449 h t _x10 _x15 _x17 _x26 _x27)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c705 h _x4 t _x11 _x26 _x17 _x15)
  have h3 : ¬ p 3 5 := fun t => c558 h _x5 _x2 _x18 h1 _x9 t
  have h4 : ¬ p 3 4 := fun t => c260 h _x2 h2 _x9 t h0 _x18
  exact c2155 h _x12 _x11 h3 h4 _x15 _x17
theorem c4951 (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4949 h t _x15 _x12 _x27 _x3 _x2
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : ¬ p 1 5 := fun t => c562 h _x5 _x2 h1 _x22 _x9 t
  have h4 : p 4 7 := Classical.byContradiction (fun t => c2483 h _x12 h3 _x27 t _x15 _x17)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c4950 h t h3 _x9 _x17 _x5 h0 _x15 h1 _x12 _x27 h2 _x2)
  have h6 : ¬ p 3 6 := fun t => c1844 h _x5 _x2 h1 _x22 t h5
  have h7 : p 3 5 := Classical.byContradiction (fun t => c2131 h h3 h0 _x15 _x17 h6 t)
  have h8 : ¬ p 1 7 := fun t => c558 h _x5 _x2 h1 t _x9 h7
  have h9 : ¬ p 4 5 := fun t => c1676 h _x3 _x2 h1 h4 t h7
  exact c2485 h h8 _x12 _x17 _x15 h9 _x27
theorem c4952 (_x26 : ¬ p 5 6) (_x25 : p 4 7) (_x9 : ¬ p 1 3) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x18 : p 2 7) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c2449 h t _x10 _x15 _x17 _x26 _x27)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2115 h _x10 _x9 t _x26 _x17 _x15)
  have h2 : ¬ p 1 5 := fun t => c560 h _x3 _x2 _x18 h0 t h1
  have h3 : ¬ p 3 4 := fun t => c1674 h _x5 _x2 _x18 _x25 t h1
  exact c2103 h h2 _x9 h3 _x15 _x17 _x26
theorem c4953 (_x11 : ¬ p 1 5) (_x25 : p 4 7) (_x24 : ¬ p 4 6) (_x9 : ¬ p 1 3) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x18 : p 2 7) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c4952 h t _x25 _x9 _x17 _x5 _x10 _x15 _x18 _x27 _x3 _x2)
  have h1 : ¬ p 3 6 := fun t => c1844 h _x5 _x2 _x18 _x22 t h0
  have h2 : p 4 5 := Classical.byContradiction (fun t => c3749 h _x11 _x17 _x15 _x24 _x27 t h0 _x10 _x22 _x9 _x5 _x2)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c2131 h _x11 _x10 _x15 _x17 h1 t)
  exact c1676 h _x3 _x2 _x18 _x25 h2 h3
theorem c4954 (_x25 : p 4 7) (_x24 : ¬ p 4 6) (_x9 : ¬ p 1 3) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x18 : p 2 7) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : p 5 6 := Classical.byContradiction (fun t => c4952 h t _x25 _x9 _x17 _x5 _x10 _x15 _x18 _x27 _x3 _x2)
  have h2 : ¬ p 3 6 := fun t => c1844 h _x5 _x2 _x18 _x22 t h1
  have h3 : p 0 1 := Classical.byContradiction (fun t => c141 h h0 t _x9 h2 _x17 _x15)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c4953 h t _x25 _x24 _x9 _x17 _x5 _x22 _x10 _x15 _x18 _x27 _x3 _x2)
  have h5 : ¬ p 1 2 := fun t => c588 h _x5 _x3 _x22 _x18 t h4
  have h6 : ¬ p 2 5 := fun t => c508 h _x3 h3 h4 t _x18 _x22
  have h7 : ¬ p 3 5 := fun t => c512 h _x2 h3 h4 t _x22 _x18
  exact c2067 h _x10 h5 h6 h7 h2 _x24
theorem c4955 (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4951 h t _x17 _x5 _x22 _x15 _x12 _x27 _x3 _x2
  have h1 : ¬ p 1 4 := fun t => c4949 h t _x15 _x12 _x27 _x3 _x2
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 4 7 := fun t => c4954 h t _x24 h0 _x17 _x5 _x22 h1 _x15 h2 _x27 _x3 _x2
  have h5 : p 1 5 := Classical.byContradiction (fun t => c2483 h _x12 t _x27 h4 _x15 _x17)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c2467 h _x12 h1 h4 _x27 t _x17)
  have h7 : ¬ p 1 2 := fun t => c588 h _x5 _x3 _x22 h2 t h5
  have h8 : ¬ p 1 7 := fun t => c552 h _x3 _x2 h6 h5 t _x22
  have h9 : p 5 6 := Classical.byContradiction (fun t => c2439 h h1 h7 _x17 t _x27 h4)
  have h10 : ¬ p 0 6 := fun t => c4404 h h8 _x24 h2 t _x27 _x17 h1 _x22 _x15 _x3
  exact c3569 h h10 h3 _x2 h8 _x17 _x3 h5 h0 h4 h9
theorem c4956 (_x25 : p 4 7) (_x24 : p 4 6) (_x9 : ¬ p 1 3) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x18 : p 2 7) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c1916 h _x5 _x2 _x18 _x25 _x24 t
  exact c4952 h h0 _x25 _x9 _x17 _x5 _x10 _x15 _x18 _x27 _x3 _x2
theorem c4957 (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4949 h t _x15 _x12 _x27 _x3 _x2
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c4951 h t _x17 _x5 _x22 _x15 _x12 _x27 _x3 _x2
  have h3 : p 4 6 := Classical.byContradiction (fun t => c4955 h t _x17 _x5 _x22 _x15 _x12 _x27 _x3 _x2)
  have h4 : ¬ p 4 7 := fun t => c4956 h t h3 h2 _x17 _x5 h0 _x15 h1 _x27 _x3 _x2
  have h5 : p 1 5 := Classical.byContradiction (fun t => c2483 h _x12 t _x27 h4 _x15 _x17)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c2467 h _x12 h0 h4 _x27 t _x17)
  have h7 : ¬ p 1 2 := fun t => c588 h _x5 _x3 _x22 h1 t h5
  have h8 : ¬ p 1 7 := fun t => c552 h _x3 _x2 h6 h5 t _x22
  have h9 : p 5 6 := Classical.byContradiction (fun t => c2439 h h0 h7 _x17 t _x27 h4)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c2313 h h8 h2 t _x17 _x15 h4)
  exact c1844 h _x5 _x2 h1 _x22 h10 h9
theorem c4958 (_x13 : p 1 7) (_x11 : ¬ p 1 5) (_x9 : p 1 3) (_x7 : p 0 7) (_x17 : p 2 6) (_x5 : p 0 5) (_x10 : ¬ p 1 4) (_x18 : p 2 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : ¬ p 3 5 := fun t => c558 h _x5 _x2 _x18 _x13 _x9 t
  have h2 : ¬ p 0 6 := fun t => c648 h t _x3 _x9 _x13 _x18 _x17
  have h3 : ¬ p 3 6 := fun t => c638 h _x7 _x2 _x17 t _x9 _x13
  exact c1145 h h2 h0 _x10 _x11 h1 h3
theorem c4959 (_x24 : ¬ p 4 6) (_x13 : ¬ p 1 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x18 : p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2489 h _x13 _x12 _x24 _x15 t _x27)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c1463 h _x4 t _x13 _x27 _x26 _x24)
  exact c502 h _x5 h1 _x9 _x22 _x18 h0
theorem c4960 (_x9 : p 1 3) (_x5 : p 0 5) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4949 h t _x15 _x12 _x27 _x3 _x2
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c4957 h t _x5 _x22 _x15 _x12 _x27 _x3 _x2)
  have h4 : ¬ p 5 6 := fun t => c1866 h _x5 _x3 _x22 h2 h3 t
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1465 h t h1 h0 _x12 h4 _x27)
  have h6 : ¬ p 1 5 := fun t => c562 h _x5 _x2 h2 _x22 _x9 t
  have h7 : ¬ p 1 7 := fun t => c4958 h t h6 _x9 h5 h3 _x5 h0 h2 _x3 _x2
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1467 h t h1 h0 h7 _x27 h4)
  have h9 : p 4 6 := Classical.byContradiction (fun t => c4959 h t h7 _x9 h4 _x5 _x22 _x15 h2 _x12 _x27 h1)
  have h10 : ¬ p 0 1 := fun t => c608 h h8 t _x9 _x22 h2 h3
  have h11 : ¬ p 4 7 := fun t => c1768 h _x3 _x2 h3 h9 t _x22
  exact c1455 h h1 h10 _x12 h4 _x27 h11
theorem c4961 (_x24 : ¬ p 4 6) (_x5 : p 0 5) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4960 h t _x5 _x22 _x15 _x12 _x27 _x3 _x2
  have h1 : ¬ p 1 4 := fun t => c4949 h t _x15 _x12 _x27 _x3 _x2
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c4957 h t _x5 _x22 _x15 _x12 _x27 _x3 _x2)
  have h5 : ¬ p 5 6 := fun t => c1866 h _x5 _x3 _x22 h3 h4 t
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1465 h t h2 h1 _x12 h5 _x27)
  have h7 : ¬ p 3 6 := fun t => c4923 h t h0 h6 _x5 _x22 h4 _x24 _x15 h3 _x12
  have h8 : p 4 7 := Classical.byContradiction (fun t => c2511 h h1 h0 h7 h5 _x27 t)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c2123 h h1 h0 h7 h5 t _x15)
  have h10 : ¬ p 3 4 := fun t => c1700 h _x5 _x3 t h8 h3 h9
  have h11 : ¬ p 4 5 := fun t => c1664 h _x3 _x2 h9 t h8 _x22
  have h12 : p 1 7 := Classical.byContradiction (fun t => c2497 h t h0 h10 _x24 h5 _x27)
  have h13 : p 2 3 := Classical.byContradiction (fun t => c2089 h _x12 h0 t _x15 h11 h5)
  have h14 : p 0 1 := Classical.byContradiction (fun t => c1067 h h2 t h0 h7 h5 h11)
  exact c522 h _x5 h14 h12 _x22 h13 h9
theorem c4962 (_x5 : p 0 5) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4949 h t _x15 _x12 _x27 _x3 _x2
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 2 6 := Classical.byContradiction (fun t => c4957 h t _x5 _x22 _x15 _x12 _x27 _x3 _x2)
  have h4 : ¬ p 5 6 := fun t => c1866 h _x5 _x3 _x22 h1 h3 t
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1465 h t h2 h0 _x12 h4 _x27)
  have h6 : ¬ p 1 3 := fun t => c4960 h t _x5 _x22 _x15 _x12 _x27 _x3 _x2
  have h7 : p 4 6 := Classical.byContradiction (fun t => c4961 h t _x5 _x22 _x15 _x12 _x27 _x3 _x2)
  have h8 : ¬ p 4 7 := fun t => c1768 h _x3 _x2 h3 h7 t _x22
  have h9 : ¬ p 3 4 := fun t => c1766 h h5 _x2 h3 h7 t _x22
  exact c2499 h _x12 h6 h9 h8 _x27 h4
theorem c4963 (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c4962 h t _x22 _x15 _x12 _x27 _x3 _x2
  have h1 : ¬ p 1 4 := fun t => c4949 h t _x15 _x12 _x27 _x3 _x2
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : p 1 5 := Classical.byContradiction (fun t => c771 h h0 h3 _x15 _x17 _x12 t)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c763 h h0 h3 h1 _x12 _x17 t)
  have h6 : ¬ p 1 7 := fun t => c552 h _x3 _x2 h5 h4 t _x22
  have h7 : p 0 7 := Classical.byContradiction (fun t => c961 h t h3 _x15 _x17 _x12 h6)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c2485 h h6 _x12 _x17 _x15 t _x27)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c887 h h0 h3 _x15 t h6 _x27)
  have h10 : ¬ p 1 3 := fun t => c570 h h7 _x3 t h4 h5 h2
  have h11 : ¬ p 3 4 := fun t => c2198 h h4 h9 h2 _x22 t h8
  exact c1271 h h0 h3 h11 h10 h6 _x27
theorem c4964 (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4963 h t _x22 _x15 _x12 _x27 _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c4962 h t _x22 _x15 _x12 _x27 _x3 _x2
  have h2 : ¬ p 1 4 := fun t => c4949 h t _x15 _x12 _x27 _x3 _x2
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1475 h h1 h4 _x24 _x12 t _x27)
  have h6 : ¬ p 0 6 := fun t => c648 h t _x3 _x9 h5 h3 h0
  have h7 : p 2 5 := Classical.byContradiction (fun t => c787 h h6 h1 t _x15 h2 _x12)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c1499 h h6 h1 _x27 t h2 _x12)
  have h9 : ¬ p 1 5 := fun t => c552 h _x3 _x2 h7 t h5 _x22
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1473 h t h4 _x24 _x12 h9 _x27)
  have h11 : p 3 4 := Classical.byContradiction (fun t => c4926 h h9 t h1 _x22 h0 _x24 h3 _x12 _x27 h4 _x2)
  have h12 : p 1 2 := Classical.byContradiction (fun t => c781 h h6 h1 h9 t _x15 _x24)
  exact c290 h h10 _x2 h12 _x9 h11 h8
theorem c4965 (_x9 : p 1 3) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4963 h t _x22 _x15 _x12 _x27 _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c4962 h t _x22 _x15 _x12 _x27 _x3 _x2
  have h2 : ¬ p 1 4 := fun t => c4949 h t _x15 _x12 _x27 _x3 _x2
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 4 6 := Classical.byContradiction (fun t => c4964 h t _x9 _x22 _x15 _x12 _x27 _x3 _x2)
  have h6 : ¬ p 4 7 := fun t => c1768 h _x3 _x2 h0 h5 t _x22
  have h7 : p 0 6 := Classical.byContradiction (fun t => c1499 h t h1 _x27 h6 h2 _x12)
  have h8 : ¬ p 1 7 := fun t => c648 h h7 _x3 _x9 t h3 h0
  have h9 : ¬ p 0 1 := fun t => c608 h h7 t _x9 _x22 h3 h0
  have h10 : ¬ p 3 4 := fun t => c1770 h h7 _x2 h3 _x22 t h5
  have h11 : p 1 2 := Classical.byContradiction (fun t => c887 h h1 h4 _x15 t h8 _x27)
  have h12 : p 5 6 := Classical.byContradiction (fun t => c1481 h h1 h4 h6 h8 _x12 t)
  have h13 : p 3 5 := Classical.byContradiction (fun t => c1221 h h4 h9 h8 _x27 t h10)
  exact c410 h h7 _x2 h11 _x9 h13 h12
theorem c4966 (_x24 : ¬ p 4 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4965 h t _x22 _x15 _x12 _x27 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c4963 h t _x22 _x15 _x12 _x27 _x3 _x2)
  have h2 : ¬ p 0 5 := fun t => c4962 h t _x22 _x15 _x12 _x27 _x3 _x2
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1475 h h2 h4 _x24 _x12 t _x27)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c1161 h h2 h4 _x24 _x12 h0 t)
  have h7 : ¬ p 1 5 := fun t => c560 h _x3 _x2 h3 h5 t h6
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1473 h t h4 _x24 _x12 h7 _x27)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c1163 h h2 h4 _x24 t h0 h7)
  have h10 : ¬ p 5 6 := fun t => c1854 h h8 _x3 h6 t h1 h3
  have h11 : ¬ p 1 2 := fun t => c656 h h8 _x3 h9 h1 t h5
  exact c767 h h2 h4 _x15 h11 _x12 h10
theorem c4967 (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4949 h t _x15 _x12 _x27 _x3 _x2
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : ¬ p 0 5 := fun t => c4962 h t _x22 _x15 _x12 _x27 _x3 _x2
  have h4 : p 2 6 := Classical.byContradiction (fun t => c4963 h t _x22 _x15 _x12 _x27 _x3 _x2)
  have h5 : ¬ p 1 3 := fun t => c4965 h t _x22 _x15 _x12 _x27 _x3 _x2
  have h6 : p 4 6 := Classical.byContradiction (fun t => c4966 h t _x22 _x15 _x12 _x27 _x3 _x2)
  have h7 : ¬ p 4 7 := fun t => c1768 h _x3 _x2 h4 h6 t _x22
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1499 h t h3 _x27 h7 h0 _x12)
  have h9 : ¬ p 3 4 := fun t => c1770 h h8 _x2 h1 _x22 t h6
  have h10 : p 1 7 := Classical.byContradiction (fun t => c1271 h h3 h2 h9 h5 t _x27)
  have h11 : p 5 6 := Classical.byContradiction (fun t => c2499 h _x12 h5 h9 h7 _x27 t)
  have h12 : p 0 1 := Classical.byContradiction (fun t => c1179 h h3 t h5 h9 h7 _x27)
  have h13 : ¬ p 1 2 := fun t => c658 h h8 _x3 _x22 h10 t h4
  have h14 : ¬ p 3 5 := fun t => c1842 h h8 _x2 h1 _x22 t h11
  have h15 : ¬ p 2 3 := fun t => c622 h h8 h12 h10 _x22 t h4
  exact c109 h h3 h2 h0 h13 h15 h14
theorem c4968 (_x26 : ¬ p 5 6) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x18 : p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2591 h _x15 t _x22 _x27 _x26 _x24)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1465 h t _x4 _x10 _x12 _x26 _x27)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c4950 h _x26 t _x9 _x17 _x5 _x10 _x15 _x18 _x12 _x27 _x4 _x2)
  exact c592 h h1 _x5 h2 _x9 h0 _x18
theorem c4969 (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x24 : ¬ p 4 6) (_x5 : p 0 5) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x18 : p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2247 h _x11 _x10 _x15 t _x22 _x27)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1473 h t _x4 _x24 _x12 _x11 _x27)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c2531 h _x11 _x10 _x24 t _x22 _x27)
  exact c1880 h h1 _x5 _x26 h2 h0 _x18
theorem c4970 (_x13 : p 1 7) (_x25 : p 4 7) (_x11 : p 1 5) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x10 : ¬ p 1 4) (_x18 : p 2 7) (_x12 : ¬ p 1 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 5 := fun t => c558 h _x5 _x2 _x18 _x13 _x9 t
  have h1 : ¬ p 4 5 := fun t => c1234 h _x5 _x3 _x9 _x13 _x25 t
  have h2 : ¬ p 2 3 := fun t => c580 h _x5 _x3 t _x18 _x13 _x11
  exact c2143 h _x12 _x10 h1 h0 h2 _x17
theorem c4971 (_x13 : ¬ p 1 7) (_x11 : p 1 5) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x18 : p 2 7) (_x12 : ¬ p 1 6) (_x4 : ¬ p 0 4) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c961 h t _x4 _x15 _x17 _x12 _x13)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2349 h _x13 _x12 _x24 _x15 t _x22)
  exact c592 h h0 _x5 _x11 _x9 h1 _x18
theorem c4972 (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4967 h t _x15 _x12 _x27 _x3 _x2
  have h1 : ¬ p 1 4 := fun t => c4949 h t _x15 _x12 _x27 _x3 _x2
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : p 5 6 := Classical.byContradiction (fun t => c4968 h t _x24 _x9 _x17 _x5 h0 h1 _x15 h2 _x12 _x27 h3 _x2)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c4969 h t h4 _x24 _x5 h0 h1 _x15 h2 _x12 _x27 h3)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c4971 h t h5 _x24 _x9 _x17 _x5 h0 _x15 h2 _x12 h3)
  have h7 : ¬ p 3 5 := fun t => c558 h _x5 _x2 h2 h6 _x9 t
  have h8 : ¬ p 2 3 := fun t => c580 h _x5 _x3 t h2 h6 h5
  have h9 : ¬ p 4 7 := fun t => c4970 h h6 t h5 _x9 _x17 _x5 h1 h2 _x12 _x3 _x2
  exact c2575 h _x17 h8 h7 _x27 h9 _x24
theorem c4973 (_x26 : ¬ p 5 6) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4949 h t _x15 _x12 _x27 _x3 _x2
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 1 7 := Classical.byContradiction (fun t => c2449 h t h0 _x15 _x17 _x26 _x27)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c4950 h _x26 t _x9 _x17 _x5 h0 _x15 h1 _x12 _x27 h2 _x2)
  have h5 : ¬ p 3 5 := fun t => c558 h _x5 _x2 h1 h3 _x9 t
  have h6 : ¬ p 2 3 := fun t => c580 h _x5 _x3 t h1 h3 h4
  exact c2125 h _x12 h0 _x15 h6 h5 _x26
theorem c4974 (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4967 h t _x15 _x12 _x27 _x3 _x2
  have h1 : ¬ p 1 4 := fun t => c4949 h t _x15 _x12 _x27 _x3 _x2
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c4972 h t _x9 _x17 _x5 _x15 _x12 _x27 _x3 _x2)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c4973 h t _x9 _x17 _x5 _x15 _x12 _x27 _x3 _x2)
  have h5 : ¬ p 4 7 := fun t => c1916 h _x5 _x2 h2 t h3 h4
  have h6 : p 1 5 := Classical.byContradiction (fun t => c2483 h _x12 t _x27 h5 _x15 _x17)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c2339 h _x12 h1 h5 h0 t _x17)
  have h8 : ¬ p 0 7 := fun t => c592 h t _x5 h6 _x9 h7 h2
  have h9 : ¬ p 0 6 := fun t => c422 h t _x2 h7 _x9 h6 h4
  have h10 : ¬ p 1 7 := fun t => c580 h _x5 _x3 h7 h2 t h6
  exact c979 h h8 h9 _x17 _x15 h1 h10
theorem c4975 (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4967 h t _x15 _x12 _x27 _x3 _x2
  have h1 : ¬ p 1 4 := fun t => c4949 h t _x15 _x12 _x27 _x3 _x2
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h3 : ¬ p 1 3 := fun t => c4974 h t _x17 _x5 _x15 _x12 _x27 _x3 _x2
  have h4 : p 2 5 := Classical.byContradiction (fun t => c2243 h h1 h3 h0 _x27 t _x15)
  have h5 : p 4 7 := Classical.byContradiction (fun t => c2323 h _x12 h3 h0 t _x15 _x17)
  have h6 : ¬ p 3 4 := fun t => c1700 h _x5 _x3 t h5 h2 h4
  have h7 : p 5 6 := Classical.byContradiction (fun t => c4952 h t h5 h3 _x17 _x5 h1 _x15 h2 _x27 _x3 _x2)
  have h8 : ¬ p 4 6 := fun t => c4956 h h5 t h3 _x17 _x5 h1 _x15 h2 _x27 _x3 _x2
  have h9 : p 1 7 := Classical.byContradiction (fun t => c2343 h t _x12 _x17 _x15 h6 h0)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c2553 h _x12 t _x27 h0 h6 h8)
  have h11 : p 4 5 := Classical.byContradiction (fun t => c2517 h _x12 h3 h0 _x27 t h8)
  have h12 : ¬ p 0 6 := fun t => c1024 h t _x2 h2 h9 h10 h7
  have h13 : ¬ p 2 3 := fun t => c580 h _x5 _x3 t h2 h9 h10
  have h14 : ¬ p 0 1 := fun t => c824 h _x2 t h10 h11 h5 h2
  exact c133 h h12 h14 h3 h13 _x15 h8
theorem c4976 (_x26 : ¬ p 5 6) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x5 : p 0 5) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4975 h t _x5 _x15 _x12 _x27 _x3 _x2)
  have h1 : ¬ p 3 7 := fun t => c4967 h t _x15 _x12 _x27 _x3 _x2
  have h2 : ¬ p 1 4 := fun t => c4949 h t _x15 _x12 _x27 _x3 _x2
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 2 3 := Classical.byContradiction (fun t => c2591 h _x15 t h1 _x27 _x26 _x24)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c2523 h _x12 h2 t h1 _x27 _x26)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1465 h t h4 h2 _x12 _x26 _x27)
  have h8 : ¬ p 4 5 := fun t => c1752 h h7 _x5 t h6 h5 h3
  have h9 : ¬ p 1 5 := fun t => c592 h h7 _x5 t _x9 h5 h3
  have h10 : ¬ p 1 7 := fun t => c4958 h t h9 _x9 h7 h0 _x5 h2 h3 _x3 _x2
  have h11 : p 0 6 := Classical.byContradiction (fun t => c1471 h t h4 h8 _x27 h10 _x12)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c2527 h _x12 h2 h8 _x27 h1 t)
  have h13 : p 3 5 := Classical.byContradiction (fun t => c2563 h h10 _x12 _x24 h8 t h1)
  have h14 : p 2 5 := Classical.byContradiction (fun t => c2489 h h10 _x12 _x24 _x15 t _x27)
  exact c1892 h h7 h11 h12 h13 h14 h3
theorem c4977 (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x5 : p 0 5) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4975 h t _x5 _x15 _x12 _x27 _x3 _x2)
  have h1 : ¬ p 3 7 := fun t => c4967 h t _x15 _x12 _x27 _x3 _x2
  have h2 : ¬ p 1 4 := fun t => c4949 h t _x15 _x12 _x27 _x3 _x2
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 5 6 := Classical.byContradiction (fun t => c4976 h t _x24 _x9 _x5 _x15 _x12 _x27 _x3 _x2)
  have h6 : ¬ p 1 5 := fun t => c444 h _x3 _x2 h0 h5 t _x9
  exact c4969 h h6 h5 _x24 _x5 h1 h2 _x15 h3 _x12 _x27 h4
theorem c4978 (_x26 : ¬ p 5 6) (_x24 : p 4 6) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x18 : p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c2523 h _x12 _x10 t _x22 _x27 _x26)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1465 h t _x4 _x10 _x12 _x26 _x27)
  exact c1782 h h1 _x3 h0 _x24 _x17 _x18
theorem c4979 (_x9 : p 1 3) (_x5 : p 0 5) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4975 h t _x5 _x15 _x12 _x27 _x3 _x2)
  have h1 : ¬ p 3 7 := fun t => c4967 h t _x15 _x12 _x27 _x3 _x2
  have h2 : ¬ p 1 4 := fun t => c4949 h t _x15 _x12 _x27 _x3 _x2
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 4 6 := Classical.byContradiction (fun t => c4977 h t _x9 _x5 _x15 _x12 _x27 _x3 _x2)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c4978 h t h5 h0 h1 h2 h3 _x12 _x27 h4 _x3)
  have h7 : ¬ p 1 2 := fun t => c448 h _x5 _x3 _x9 t h0 h6
  have h8 : ¬ p 1 5 := fun t => c444 h _x3 _x2 h0 h6 t _x9
  exact c4943 h h7 h8 h0 h1 h5 _x15 h3 _x27 h4 _x3
theorem c4980 (_x24 : ¬ p 4 6) (_x5 : p 0 5) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4979 h t _x5 _x15 _x12 _x27 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c4975 h t _x5 _x15 _x12 _x27 _x3 _x2)
  have h2 : ¬ p 3 7 := fun t => c4967 h t _x15 _x12 _x27 _x3 _x2
  have h3 : ¬ p 1 4 := fun t => c4949 h t _x15 _x12 _x27 _x3 _x2
  have h4 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : p 4 5 := Classical.byContradiction (fun t => c2517 h _x12 h0 h2 _x27 t _x24)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1349 h t h5 _x24 _x12 h0 h2)
  have h8 : p 5 6 := Classical.byContradiction (fun t => c2519 h h3 h0 h2 _x27 t _x24)
  have h9 : ¬ p 4 7 := fun t => c1910 h h7 _x2 h1 h8 h6 t
  have h10 : ¬ p 3 5 := fun t => c1854 h h7 _x3 t h8 h1 h4
  exact c2503 h _x12 h0 h10 _x27 h9 _x24
theorem c4981 (_x11 : ¬ p 1 5) (_x25 : ¬ p 4 7) (_x19 : ¬ p 3 4) (_x26 : p 5 6) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x18 : p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2247 h _x11 _x10 _x15 t _x22 _x27)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c2555 h _x12 _x11 _x27 _x25 _x19 t)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1269 h t _x4 _x19 _x9 _x11 _x27)
  exact c1880 h h2 _x5 _x26 h1 h0 _x18
theorem c4982 (_x7 : p 0 7) (_x11 : p 1 5) (_x6 : p 0 6) (_x25 : ¬ p 4 7) (_x26 : p 5 6) (_x9 : ¬ p 1 3) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x18 : p 2 7) (_x27 : ¬ p 5 7) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 3 5 := fun t => c1854 h _x7 _x3 t _x26 _x17 _x18
  have h1 : ¬ p 1 2 := fun t => c1054 h _x7 _x6 _x26 _x11 t _x18
  exact c2183 h _x9 h1 _x15 _x25 _x27 h0
theorem c4983 (_x5 : p 0 5) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4967 h t _x15 _x12 _x27 _x3 _x2
  have h1 : ¬ p 1 4 := fun t => c4949 h t _x15 _x12 _x27 _x3 _x2
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : p 2 6 := Classical.byContradiction (fun t => c4975 h t _x5 _x15 _x12 _x27 _x3 _x2)
  have h5 : ¬ p 1 3 := fun t => c4979 h t _x5 _x15 _x12 _x27 _x3 _x2
  have h6 : p 2 5 := Classical.byContradiction (fun t => c2243 h h1 h5 h0 _x27 t _x15)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c4980 h t _x5 _x15 _x12 _x27 _x3 _x2)
  have h8 : p 5 6 := Classical.byContradiction (fun t => c4978 h t h7 h4 h0 h1 h2 _x12 _x27 h3 _x3)
  have h9 : ¬ p 3 4 := fun t => c1580 h _x5 _x3 t h7 h4 h6
  have h10 : ¬ p 4 7 := fun t => c1916 h _x5 _x2 h2 t h7 h8
  have h11 : p 0 6 := Classical.byContradiction (fun t => c1355 h t h3 h10 h0 h5 _x12)
  have h12 : p 1 5 := Classical.byContradiction (fun t => c4981 h t h10 h9 h8 h5 _x5 h0 h1 _x15 h2 _x12 _x27 h3)
  have h13 : ¬ p 0 7 := fun t => c4982 h t h12 h11 h10 h8 h5 h4 _x15 h2 _x27 _x3
  have h14 : p 3 6 := Classical.byContradiction (fun t => c1341 h h13 h3 h1 _x12 t h0)
  exact c3849 h h14 h6 h4 h9 h12 h0 _x15 h13 _x5 _x3
theorem c4984 (_x17 : ¬ p 2 6) (_x5 : ¬ p 0 5) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x18 : p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c1263 h _x5 _x4 _x10 t _x22 _x27)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c771 h _x5 _x4 _x15 _x17 _x12 t)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c763 h _x5 _x4 _x10 _x12 _x17 t)
  have h3 : ¬ p 0 7 := fun t => c570 h t _x3 h0 h1 h2 _x18
  have h4 : p 3 6 := Classical.byContradiction (fun t => c1797 h h3 _x4 _x15 _x17 t _x22)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c1465 h h3 _x4 _x10 _x12 t _x27)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c961 h h3 _x4 _x15 _x17 _x12 t)
  exact c2390 h h6 h0 h4 h5 h2 _x18
theorem c4985 (_x26 : ¬ p 5 6) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c4949 h t _x15 _x12 _x27 _x3 _x2
  have h3 : ¬ p 3 7 := fun t => c4967 h t _x15 _x12 _x27 _x3 _x2
  have h4 : ¬ p 0 5 := fun t => c4983 h t _x15 _x12 _x27 _x3 _x2
  have h5 : p 2 6 := Classical.byContradiction (fun t => c4984 h t h4 h3 h2 _x15 h1 _x12 _x27 h0 _x3)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c1263 h h4 h0 h2 t h3 _x27)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c2523 h _x12 h2 t h3 _x27 _x26)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1465 h t h0 h2 _x12 _x26 _x27)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c767 h h4 h0 _x15 t _x12 _x26)
  have h10 : ¬ p 4 6 := fun t => c4978 h _x26 t h5 h3 h2 h1 _x12 _x27 h0 _x3
  have h11 : ¬ p 4 7 := fun t => c290 h h8 _x2 h9 h6 h7 t
  have h12 : p 1 7 := Classical.byContradiction (fun t => c1475 h h4 h0 h10 _x12 t _x27)
  have h13 : p 0 6 := Classical.byContradiction (fun t => c1499 h t h4 _x27 h11 h2 _x12)
  exact c648 h h13 _x3 h6 h12 h1 h5
theorem c4986 (_x24 : ¬ p 4 6) (_x11 : ¬ p 1 5) (_x17 : p 2 6) (_x9 : p 1 3) (_x5 : ¬ p 0 5) (_x22 : ¬ p 3 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c1475 h _x5 _x4 _x24 _x12 t _x27)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c2003 h _x5 _x4 _x24 t _x22 _x27)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1473 h t _x4 _x24 _x12 _x11 _x27)
  exact c638 h h2 _x2 _x17 h1 _x9 h0
theorem c4987 (_x7 : p 0 7) (_x24 : p 4 6) (_x11 : ¬ p 1 5) (_x17 : p 2 6) (_x14 : p 2 3) (_x5 : ¬ p 0 5) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x18 : p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 3 4 := fun t => c1782 h _x7 _x3 t _x24 _x17 _x18
  have h1 : ¬ p 4 7 := fun t => c1778 h _x7 _x3 _x14 _x17 _x24 t
  have h2 : p 0 1 := Classical.byContradiction (fun t => c1191 h _x5 t _x10 h0 _x22 _x27)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c2555 h _x12 _x11 _x27 h1 h0 t)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1275 h _x5 _x4 h0 _x22 t _x11)
  exact c620 h _x3 h2 h4 _x18 _x17 h3
theorem c4988 (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 1 4 := fun t => c4949 h t _x15 _x12 _x27 _x3 _x2
  have h3 : ¬ p 3 7 := fun t => c4967 h t _x15 _x12 _x27 _x3 _x2
  have h4 : ¬ p 0 5 := fun t => c4983 h t _x15 _x12 _x27 _x3 _x2
  have h5 : p 2 3 := Classical.byContradiction (fun t => c1719 h h4 h1 _x15 t h3 _x27)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c1263 h h4 h1 h2 t h3 _x27)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c4984 h t h4 h3 h2 _x15 h0 _x12 _x27 h1 _x3)
  have h8 : p 5 6 := Classical.byContradiction (fun t => c4985 h t _x15 _x12 _x27 _x3 _x2)
  have h9 : ¬ p 1 5 := fun t => c444 h _x3 _x2 h7 h8 t h6
  have h10 : p 4 6 := Classical.byContradiction (fun t => c4986 h t h9 h7 h6 h4 h3 _x12 _x27 h1 _x2)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c4943 h t h9 h7 h3 h10 _x15 h0 _x27 h1 _x3)
  have h12 : ¬ p 0 7 := fun t => c4987 h t h10 h9 h7 h5 h4 h3 h2 h0 _x12 _x27 h1 _x3
  have h13 : p 3 6 := Classical.byContradiction (fun t => c1341 h h12 h1 h2 _x12 t h3)
  have h14 : p 3 4 := Classical.byContradiction (fun t => c1287 h h12 h4 h9 h2 t h3)
  have h15 : ¬ p 4 7 := fun t => c2304 h h6 h11 h0 t h10 h13
  have h16 : ¬ p 0 6 := fun t => c170 h t _x2 h11 h6 h14 h10
  exact c1499 h h16 h4 _x27 h15 h2 _x12
theorem c4989 (_x22 : p 3 7) (_x10 : p 1 4) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : ¬ p 0 1 := fun t => c268 h _x3 t _x10 h0 h1 _x22
  have h4 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h0 _x10 t _x22
  have h5 : ¬ p 4 5 := fun t => c1710 h _x5 _x3 _x22 h1 h0 t
  have h6 : p 2 5 := Classical.byContradiction (fun t => c711 h h2 h3 _x12 _x17 t h5)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c1471 h t h2 h5 _x27 h4 _x12)
  have h8 : ¬ p 1 3 := fun t => c90 h _x5 _x3 t _x10 h0 h6
  have h9 : ¬ p 4 6 := fun t => c1792 h h7 _x3 _x22 h1 h0 t
  have h10 : ¬ p 3 6 := fun t => c1872 h h7 _x5 h6 h1 _x22 t
  exact c2505 h h4 h8 h10 h9 h5 _x27
theorem c4990 (_x9 : p 1 3) (_x10 : p 1 4) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4989 h t _x10 _x17 _x5 _x12 _x27 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 0 7 := fun t => c330 h t _x3 _x9 _x10 h1 h2
  have h5 : ¬ p 4 7 := fun t => c324 h _x3 _x2 h2 t _x10 _x9
  have h6 : ¬ p 3 5 := fun t => c70 h _x5 _x2 h1 _x10 _x9 t
  have h7 : ¬ p 2 5 := fun t => c90 h _x5 _x3 _x9 _x10 h1 t
  have h8 : p 1 7 := Classical.byContradiction (fun t => c2415 h t _x12 _x17 h7 h6 h0)
  have h9 : p 4 6 := Classical.byContradiction (fun t => c1929 h h4 h3 t _x17 h7 _x27)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c1939 h t h3 h5 _x27 h7 _x17)
  exact c952 h h10 _x2 h2 h8 _x10 h9
theorem c4991 (_x24 : ¬ p 4 6) (_x16 : p 2 5) (_x9 : ¬ p 1 3) (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 4 5 := Classical.byContradiction (fun t => c2517 h _x12 _x9 _x22 _x27 t _x24)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c1349 h t h2 _x24 _x12 _x9 _x22)
  have h5 : ¬ p 1 7 := fun t => c870 h _x5 _x2 h1 t _x10 h3
  have h6 : ¬ p 3 5 := fun t => c1706 h h4 _x3 t h3 h0 h1
  have h7 : ¬ p 3 4 := fun t => c1698 h h4 _x3 t h3 _x16 h1
  exact c2561 h h5 _x12 _x24 h7 h6 _x27
theorem c4992 (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h1 : ¬ p 3 7 := fun t => c4989 h t _x10 _x17 _x5 _x12 _x27 _x3 _x2
  have h2 : ¬ p 1 3 := fun t => c4990 h t _x10 _x17 _x5 _x12 _x27 _x3 _x2
  have h3 : p 2 5 := Classical.byContradiction (fun t => c2395 h _x12 h2 h1 _x27 t _x17)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c4991 h t h3 h2 h1 _x10 _x5 _x12 _x27 _x3 _x2)
  have h5 : ¬ p 3 6 := fun t => c1594 h _x5 _x3 t h4 h0 h3
  have h6 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h7 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h8 : ¬ p 3 4 := fun t => c4299 h _x17 h1 _x2 _x26 h0 t h2 _x10 _x5 _x3
  have h9 : p 1 2 := Classical.byContradiction (fun t => c2367 h h2 t _x17 _x26 _x27 h1)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c1995 h t h7 h8 h1 _x27 _x26)
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1993 h t h7 h8 h5 _x26 _x27)
  exact c982 h h11 h10 h4 _x10 h9 h6
theorem c4993 (_x10 : p 1 4) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h2 : ¬ p 3 7 := fun t => c4989 h t _x10 _x17 _x5 _x12 _x27 _x3 _x2
  have h3 : ¬ p 1 3 := fun t => c4990 h t _x10 _x17 _x5 _x12 _x27 _x3 _x2
  have h4 : p 2 5 := Classical.byContradiction (fun t => c2395 h _x12 h3 h2 _x27 t _x17)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c4991 h t h4 h3 h2 _x10 _x5 _x12 _x27 _x3 _x2)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c4992 h t _x10 _x17 _x5 _x12 _x27 _x3 _x2)
  have h7 : ¬ p 2 3 := fun t => c1564 h _x5 _x3 t h0 h5 h6
  have h8 : ¬ p 0 7 := fun t => c1952 h t _x5 h6 h5 h0 h1
  have h9 : ¬ p 0 1 := fun t => c696 h _x2 t _x10 h5 h6 h4
  exact c609 h h8 h9 _x12 _x17 h7 h2
theorem c4994 (_x13 : p 1 7) (_x7 : p 0 7) (_x9 : p 1 3) (_x10 : ¬ p 1 4) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x15 : p 2 4) (_x18 : p 2 7) (_x12 : ¬ p 1 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 5 := fun t => c558 h _x5 _x2 _x18 _x13 _x9 t
  have h1 : ¬ p 3 4 := fun t => c314 h _x7 _x2 _x15 t _x9 _x13
  have h2 : ¬ p 2 5 := fun t => c572 h _x5 _x3 _x9 _x13 _x18 t
  exact c2137 h _x12 _x10 h1 h0 h2 _x17
theorem c4995 (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h1 : ¬ p 1 5 := fun t => c562 h _x5 _x2 h0 _x22 _x9 t
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h3 : ¬ p 4 5 := fun t => c1710 h _x5 _x3 _x22 h0 h2 t
  have h4 : ¬ p 1 4 := fun t => c4993 h t _x17 _x5 _x12 _x27 _x3 _x2
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1473 h t h5 _x24 _x12 h1 _x27)
  have h7 : ¬ p 1 7 := fun t => c4994 h t h6 _x9 h4 _x17 _x5 h2 h0 _x12 _x3 _x2
  have h8 : p 2 5 := Classical.byContradiction (fun t => c2457 h h7 h4 _x24 _x17 t _x27)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c2433 h h7 t _x17 _x24 h3 _x27)
  exact c594 h h6 _x5 h8 h9 _x9 _x22
theorem c4996 (_x9 : p 1 3) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4993 h t _x17 _x5 _x12 _x27 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 1 5 := fun t => c562 h _x5 _x2 h2 _x22 _x9 t
  have h5 : p 4 6 := Classical.byContradiction (fun t => c4995 h t _x9 _x22 _x17 _x5 _x12 _x27 _x3 _x2)
  have h6 : ¬ p 0 6 := fun t => c1792 h t _x3 _x22 h2 h1 h5
  have h7 : p 2 5 := Classical.byContradiction (fun t => c761 h h6 h3 h0 h4 t _x17)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c1483 h h6 h3 t _x27 h4 _x12)
  exact c1714 h _x5 _x3 _x22 h8 h1 h7
theorem c4997 (_x26 : ¬ p 5 6) (_x24 : ¬ p 4 6) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4996 h t _x22 _x17 _x5 _x12 _x27 _x3 _x2
  have h1 : ¬ p 1 4 := fun t => c4993 h t _x17 _x5 _x12 _x27 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1465 h t h4 h1 _x12 _x26 _x27)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c4161 h _x12 _x27 _x17 h2 _x26 t h0 _x22 h1 _x5 _x3 _x2)
  have h7 : ¬ p 3 5 := fun t => c1748 h h5 _x5 t h6 h2 h3
  have h8 : ¬ p 2 5 := fun t => c1744 h h5 _x5 t h2 h6 _x22
  exact c2111 h h1 h0 h7 h8 _x17 _x24
theorem c4998 (_x24 : ¬ p 4 6) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4996 h t _x22 _x17 _x5 _x12 _x27 _x3 _x2
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h3 : ¬ p 4 5 := fun t => c1710 h _x5 _x3 _x22 h1 h2 t
  have h4 : ¬ p 1 4 := fun t => c4993 h t _x17 _x5 _x12 _x27 _x3 _x2
  have h5 : p 5 6 := Classical.byContradiction (fun t => c4997 h t _x24 _x22 _x17 _x5 _x12 _x27 _x3 _x2)
  have h6 : ¬ p 3 6 := fun t => c1844 h _x5 _x2 h1 _x22 t h5
  have h7 : p 1 7 := Classical.byContradiction (fun t => c2505 h t h0 h6 _x24 h3 _x27)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c2119 h h4 h0 h6 _x17 t h3)
  have h9 : ¬ p 1 5 := fun t => c4862 h h7 t h0 h4 _x22 h2 _x5 _x27 _x3 _x2
  have h10 : ¬ p 4 7 := fun t => c1714 h _x5 _x3 _x22 t h2 h8
  exact c2507 h h9 h0 h6 _x24 h10 _x27
theorem c4999 (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4993 h t _x17 _x5 _x12 _x27 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 4 5 := fun t => c1710 h _x5 _x3 _x22 h2 h1 t
  have h5 : ¬ p 1 3 := fun t => c4996 h t _x22 _x17 _x5 _x12 _x27 _x3 _x2
  have h6 : p 4 6 := Classical.byContradiction (fun t => c4998 h t _x22 _x17 _x5 _x12 _x27 _x3 _x2)
  have h7 : ¬ p 0 6 := fun t => c1792 h t _x3 _x22 h2 h1 h6
  have h8 : ¬ p 3 6 := fun t => c4864 h t h6 h5 h0 _x22 h1 _x5 _x27 h3 _x2
  have h9 : p 1 7 := Classical.byContradiction (fun t => c1471 h h7 h3 h4 _x27 t _x12)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c1157 h h7 h3 h4 t h5 h8)
  exact c4862 h h9 h10 h5 h0 _x22 h1 _x5 _x27 _x3 _x2
theorem c5000 (_x26 : ¬ p 5 6) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x15 : p 2 4) (_x18 : p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c2523 h _x12 _x10 t _x22 _x27 _x26)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1465 h t _x4 _x10 _x12 _x26 _x27)
  have h2 : ¬ p 3 5 := fun t => c1748 h h1 _x5 t h0 _x15 _x18
  have h3 : ¬ p 1 7 := fun t => c314 h h1 _x2 _x15 h0 _x9 t
  exact c2533 h h3 _x10 _x24 _x26 h2 _x22
theorem c5001 (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h3 : ¬ p 1 4 := fun t => c4993 h t _x17 _x5 _x12 _x27 _x3 _x2
  have h4 : ¬ p 3 7 := fun t => c4999 h t _x17 _x5 _x12 _x27 _x3 _x2
  have h5 : p 5 6 := Classical.byContradiction (fun t => c5000 h t _x24 _x9 h4 h3 _x5 h2 h1 _x12 _x27 h0 _x2)
  have h6 : ¬ p 1 7 := fun t => c4994 h t _x7 _x9 h3 _x17 _x5 h2 h1 _x12 _x3 _x2
  have h7 : p 2 5 := Classical.byContradiction (fun t => c2457 h h6 h3 _x24 _x17 t _x27)
  have h8 : ¬ p 1 5 := fun t => c570 h _x7 _x3 _x9 t h7 h1
  have h9 : ¬ p 3 6 := fun t => c1862 h _x7 _x3 t h5 h7 h1
  exact c2531 h h8 h3 _x24 h9 h4 _x27
theorem c5002 (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4999 h t _x17 _x5 _x12 _x27 _x3 _x2
  have h1 : ¬ p 1 4 := fun t => c4993 h t _x17 _x5 _x12 _x27 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 5 6 := Classical.byContradiction (fun t => c5000 h t _x24 _x9 h0 h1 _x5 h2 h3 _x12 _x27 h4 _x2)
  have h6 : ¬ p 0 7 := fun t => c5001 h t _x24 _x9 _x17 _x5 _x12 _x27 _x3 _x2
  have h7 : p 3 6 := Classical.byContradiction (fun t => c1341 h h6 h4 h1 _x12 t h0)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c1473 h h6 h4 _x24 _x12 t _x27)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c1805 h h6 h4 _x24 _x17 t h0)
  have h10 : ¬ p 1 2 := fun t => c412 h _x5 _x2 t _x9 h7 h5
  have h11 : ¬ p 1 7 := fun t => c2408 h t h8 h5 h7 h9 h3
  exact c967 h h6 h4 _x24 _x17 h10 h11
theorem c5003 (_x26 : ¬ p 5 6) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4999 h t _x17 _x5 _x12 _x27 _x3 _x2
  have h1 : ¬ p 1 4 := fun t => c4993 h t _x17 _x5 _x12 _x27 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 3 4 := Classical.byContradiction (fun t => c2523 h _x12 h1 t h0 _x27 _x26)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1465 h t h4 h1 _x12 _x26 _x27)
  have h7 : ¬ p 1 5 := fun t => c74 h _x5 _x2 h2 h5 _x9 t
  have h8 : ¬ p 1 7 := fun t => c314 h h6 _x2 h2 h5 _x9 t
  have h9 : ¬ p 0 6 := fun t => c3707 h _x17 _x12 h2 _x27 h7 h0 h5 h1 _x9 h6 t _x5 _x3
  exact c4130 h h3 h6 h8 h2 _x26 _x9 h5 h0 h9 _x5
theorem c5004 (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4999 h t _x17 _x5 _x12 _x27 _x3 _x2
  have h1 : ¬ p 1 4 := fun t => c4993 h t _x17 _x5 _x12 _x27 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c5002 h t _x9 _x17 _x5 _x12 _x27 _x3 _x2)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c5003 h t _x9 _x17 _x5 _x12 _x27 _x3 _x2)
  have h6 : ¬ p 2 3 := fun t => c1564 h _x5 _x3 t h2 h4 h5
  have h7 : ¬ p 4 7 := fun t => c1916 h _x5 _x2 h3 t h4 h5
  exact c2339 h _x12 h1 h7 h0 h6 _x17
theorem c5005 (_x24 : ¬ p 4 6) (_x9 : ¬ p 1 3) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x15 : p 2 4) (_x18 : p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2395 h _x12 _x9 _x22 _x27 t _x17)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c2517 h _x12 _x9 _x22 _x27 t _x24)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1349 h t _x4 _x24 _x12 _x9 _x22)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c2519 h _x10 _x9 _x22 _x27 t _x24)
  have h4 : ¬ p 3 5 := fun t => c1706 h h2 _x3 t h1 _x15 _x18
  have h5 : ¬ p 3 4 := fun t => c1698 h h2 _x3 t h1 h0 _x18
  have h6 : ¬ p 0 6 := fun t => c1968 h h2 t h3 h1 _x15 _x18
  have h7 : p 4 7 := Classical.byContradiction (fun t => c2503 h _x12 _x9 h4 _x27 t _x24)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c2553 h _x12 t _x27 _x22 h5 _x24)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c237 h h6 _x4 h5 _x9 t _x17)
  exact c902 h h2 _x5 h8 h9 _x15 h7
theorem c5006 (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : ¬ p 1 4 := fun t => c4993 h t _x17 _x5 _x12 _x27 _x3 _x2
  have h4 : ¬ p 3 7 := fun t => c4999 h t _x17 _x5 _x12 _x27 _x3 _x2
  have h5 : ¬ p 1 3 := fun t => c5004 h t _x17 _x5 _x12 _x27 _x3 _x2
  have h6 : p 2 5 := Classical.byContradiction (fun t => c2395 h _x12 h5 h4 _x27 t _x17)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c5005 h t h5 h4 h3 _x17 _x5 h0 h1 _x12 _x27 h2 _x3)
  have h8 : ¬ p 3 6 := fun t => c1594 h _x5 _x3 t h7 h0 h6
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2527 h _x12 h3 t _x27 h4 h8)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1341 h t h2 h3 _x12 h8 h4)
  have h11 : ¬ p 3 5 := fun t => c1706 h h10 _x3 t h9 h0 h1
  have h12 : ¬ p 0 6 := fun t => c1964 h h10 t h7 h9 h6 h1
  have h13 : ¬ p 5 6 := fun t => c1952 h h10 _x5 t h7 h0 h1
  exact c1141 h h12 h2 h3 h5 h11 h13
theorem c5007 (_x22 : p 3 7) (_x10 : p 1 4) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5006 h t _x5 _x12 _x27 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 0 1 := fun t => c268 h _x3 t _x10 h1 h2 _x22
  have h5 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h1 _x10 t _x22
  have h6 : ¬ p 4 5 := fun t => c1710 h _x5 _x3 _x22 h2 h1 t
  have h7 : ¬ p 5 6 := fun t => c1866 h _x5 _x3 _x22 h2 h0 t
  have h8 : p 4 7 := Classical.byContradiction (fun t => c1455 h h3 h4 _x12 h7 _x27 t)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c1471 h t h3 h6 _x27 h5 _x12)
  exact c1796 h h9 _x3 _x22 h8 h1 h0
theorem c5008 (_x9 : p 1 3) (_x10 : p 1 4) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5006 h t _x5 _x12 _x27 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 0 7 := fun t => c330 h t _x3 _x9 _x10 h1 h2
  have h5 : ¬ p 4 6 := fun t => c204 h _x3 _x2 h0 t _x10 _x9
  have h6 : ¬ p 0 6 := fun t => c210 h t _x3 _x9 _x10 h1 h0
  have h7 : ¬ p 3 5 := fun t => c70 h _x5 _x2 h1 _x10 _x9 t
  have h8 : p 1 5 := Classical.byContradiction (fun t => c1473 h h4 h3 h5 _x12 t _x27)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c2033 h h4 h6 h5 t h7 _x27)
  exact c74 h _x5 _x2 h1 h9 _x9 h8
theorem c5009 (_x24 : ¬ p 4 6) (_x10 : p 1 4) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c5006 h t _x5 _x12 _x27 _x3 _x2)
  have h3 : ¬ p 3 7 := fun t => c5007 h t _x10 _x5 _x12 _x27 _x3 _x2
  have h4 : ¬ p 1 3 := fun t => c5008 h t _x10 _x5 _x12 _x27 _x3 _x2
  have h5 : ¬ p 3 6 := fun t => c4877 h t _x10 h4 h3 h2 h1 _x5 _x27 h0 _x3
  have h6 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c2517 h _x12 h4 h3 _x27 t _x24)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1349 h t h0 _x24 _x12 h4 h3)
  have h9 : ¬ p 2 5 := fun t => c4991 h _x24 t h4 h3 _x10 _x5 _x12 _x27 _x3 _x2
  have h10 : ¬ p 1 2 := fun t => c910 h h8 _x5 h7 _x10 t h6
  exact c2359 h _x12 h10 h9 _x27 h3 h5
theorem c5010 (_x7 : p 0 7) (_x24 : p 4 6) (_x9 : ¬ p 1 3) (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x17 : p 2 6) (_x5 : p 0 5) (_x18 : p 2 7) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) : False := by
  have h0 : ¬ p 0 1 := fun t => c918 h _x7 t _x10 _x24 _x17 _x18
  have h1 : ¬ p 4 5 := fun t => c1946 h _x7 _x5 t _x24 _x17 _x18
  exact c1187 h _x4 h0 _x9 _x22 _x27 h1
theorem c5011 (_x10 : p 1 4) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5006 h t _x5 _x12 _x27 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 3 7 := fun t => c5007 h t _x10 _x5 _x12 _x27 _x3 _x2
  have h5 : ¬ p 1 3 := fun t => c5008 h t _x10 _x5 _x12 _x27 _x3 _x2
  have h6 : ¬ p 3 6 := fun t => c4877 h t _x10 h5 h4 h0 h1 _x5 _x27 h3 _x3
  have h7 : p 4 6 := Classical.byContradiction (fun t => c5009 h t _x10 _x5 _x12 _x27 _x3 _x2)
  have h8 : ¬ p 1 5 := fun t => c754 h _x5 _x2 h0 h7 _x10 t
  have h9 : ¬ p 0 7 := fun t => c5010 h t h7 h5 h4 _x10 h0 _x5 h2 _x27 h3
  have h10 : p 3 4 := Classical.byContradiction (fun t => c1269 h h9 h3 t h5 h8 _x27)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c1433 h h9 t h6 h5 h8 _x27)
  have h12 : p 5 6 := Classical.byContradiction (fun t => c4018 h h10 h1 _x2 h4 _x10 t h9 h11 _x5 _x3)
  exact c3898 h h7 _x27 h8 h1 h4 _x10 h12 h9 _x5 _x3 _x2
theorem c5012 (_x22 : p 3 7) (_x9 : p 1 3) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5011 h t _x5 _x12 _x27 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5006 h t _x5 _x12 _x27 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 5 6 := fun t => c1866 h _x5 _x3 _x22 h3 h1 t
  have h6 : ¬ p 1 5 := fun t => c562 h _x5 _x2 h3 _x22 _x9 t
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1465 h t h4 h0 _x12 h5 _x27)
  have h8 : ¬ p 1 7 := fun t => c4958 h t h6 _x9 h7 h1 _x5 h0 h3 _x3 _x2
  have h9 : p 0 6 := Classical.byContradiction (fun t => c1467 h t h4 h0 h8 _x27 h5)
  have h10 : ¬ p 4 7 := fun t => c1796 h h9 _x3 _x22 t h2 h1
  have h11 : ¬ p 0 1 := fun t => c608 h h9 t _x9 _x22 h3 h1
  exact c1455 h h4 h11 _x12 h5 _x27 h10
theorem c5013 (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5012 h t _x9 _x5 _x12 _x27 _x3 _x2
  have h1 : ¬ p 1 4 := fun t => c5011 h t _x5 _x12 _x27 _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c5006 h t _x5 _x12 _x27 _x3 _x2)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : p 5 6 := Classical.byContradiction (fun t => c5000 h t _x24 _x9 h0 h1 _x5 h3 h4 _x12 _x27 h5 _x2)
  have h7 : ¬ p 3 4 := fun t => c1576 h _x5 _x3 t h3 h2 h6
  have h8 : ¬ p 1 5 := fun t => c444 h _x3 _x2 h2 h6 t _x9
  exact c2553 h _x12 h8 _x27 h0 h7 _x24
theorem c5014 (_x9 : p 1 3) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5011 h t _x5 _x12 _x27 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5006 h t _x5 _x12 _x27 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 3 7 := fun t => c5012 h t _x9 _x5 _x12 _x27 _x3 _x2
  have h6 : p 4 6 := Classical.byContradiction (fun t => c5013 h t _x9 _x5 _x12 _x27 _x3 _x2)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c4978 h t h6 h1 h5 h0 h3 _x12 _x27 h4 _x3)
  have h8 : ¬ p 2 3 := fun t => c1564 h _x5 _x3 t h2 h6 h7
  have h9 : ¬ p 0 7 := fun t => c1952 h t _x5 h7 h6 h2 h3
  have h10 : ¬ p 1 2 := fun t => c448 h _x5 _x3 _x9 t h1 h7
  exact c349 h h9 h4 h0 h10 h8 h5
theorem c5015 (_x6 : ¬ p 0 6) (_x11 : ¬ p 1 5) (_x7 : p 0 7) (_x23 : ¬ p 4 5) (_x9 : ¬ p 1 3) (_x17 : p 2 6) (_x15 : p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c1157 h _x6 _x4 _x23 _x11 _x9 t)
  have h1 : p 4 7 := Classical.byContradiction (fun t => c1483 h _x6 _x4 t _x27 _x11 _x12)
  exact c1786 h _x7 _x3 h0 _x17 _x15 h1
theorem c5016 (_x6 : p 0 6) (_x24 : ¬ p 4 6) (_x22 : p 3 7) (_x9 : ¬ p 1 3) (_x17 : p 2 6) (_x5 : p 0 5) (_x15 : p 2 4) (_x18 : p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 4 7 := fun t => c1796 h _x6 _x3 _x22 t _x15 _x17
  have h1 : ¬ p 3 5 := fun t => c1876 h _x6 _x5 t _x22 _x18 _x17
  exact c2503 h _x12 _x9 h1 _x27 h0 _x24
theorem c5017 (_x6 : ¬ p 0 6) (_x22 : p 3 7) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5011 h t _x5 _x12 _x27 _x3 _x2
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c5006 h t _x5 _x12 _x27 _x3 _x2)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h4 : ¬ p 5 6 := fun t => c1866 h _x5 _x3 _x22 h3 h2 t
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1465 h t h1 h0 _x12 h4 _x27)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h7 : ¬ p 4 5 := fun t => c1710 h _x5 _x3 _x22 h3 h6 t
  have h8 : ¬ p 1 3 := fun t => c5014 h t _x5 _x12 _x27 _x3 _x2
  have h9 : p 1 7 := Classical.byContradiction (fun t => c1467 h _x6 h1 h0 t _x27 h4)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c5015 h _x6 t h5 h7 h8 h2 h6 _x12 _x27 h1 _x3)
  exact c4862 h h9 h10 h8 h0 _x22 h6 _x5 _x27 _x3 _x2
theorem c5018 (_x22 : p 3 7) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5014 h t _x5 _x12 _x27 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5006 h t _x5 _x12 _x27 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c5017 h t _x22 _x5 _x12 _x27 _x3 _x2)
  have h5 : ¬ p 4 6 := fun t => c1792 h h4 _x3 _x22 h3 h2 t
  exact c5016 h h4 h5 _x22 h0 h1 _x5 h2 h3 _x12 _x27 _x3
theorem c5019 (_x24 : ¬ p 4 6) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5018 h t _x5 _x12 _x27 _x3 _x2
  have h1 : ¬ p 1 3 := fun t => c5014 h t _x5 _x12 _x27 _x3 _x2
  have h2 : ¬ p 1 4 := fun t => c5011 h t _x5 _x12 _x27 _x3 _x2
  have h3 : p 2 6 := Classical.byContradiction (fun t => c5006 h t _x5 _x12 _x27 _x3 _x2)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h6 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h7 : p 4 5 := Classical.byContradiction (fun t => c2517 h _x12 h1 h0 _x27 t _x24)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1349 h t h6 _x24 _x12 h1 h0)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c2519 h h2 h1 h0 _x27 t _x24)
  have h10 : ¬ p 3 6 := fun t => c1590 h _x5 _x3 t h3 h4 h7
  have h11 : ¬ p 3 5 := fun t => c1706 h h8 _x3 t h7 h4 h5
  have h12 : ¬ p 4 7 := fun t => c1910 h h8 _x2 h3 h9 h7 t
  exact c2539 h _x12 h2 h12 _x27 h11 h10
theorem c5020 (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 2 6 := Classical.byContradiction (fun t => c5006 h t _x5 _x12 _x27 _x3 _x2)
  have h4 : ¬ p 1 4 := fun t => c5011 h t _x5 _x12 _x27 _x3 _x2
  have h5 : ¬ p 1 3 := fun t => c5014 h t _x5 _x12 _x27 _x3 _x2
  have h6 : ¬ p 3 7 := fun t => c5018 h t _x5 _x12 _x27 _x3 _x2
  have h7 : p 4 6 := Classical.byContradiction (fun t => c5019 h t _x5 _x12 _x27 _x3 _x2)
  have h8 : p 5 6 := Classical.byContradiction (fun t => c4978 h t h7 h3 h6 h4 h1 _x12 _x27 h2 _x3)
  have h9 : ¬ p 3 5 := fun t => c1536 h _x3 _x2 h0 h7 h8 t
  have h10 : ¬ p 0 7 := fun t => c1952 h t _x5 h8 h7 h0 h1
  exact c1261 h h10 h2 h4 h5 h9 _x27
theorem c5021 (_x10 : p 1 4) (_x22 : p 3 7) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5020 h t _x12 _x27 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 0 7 := fun t => c330 h t _x3 _x9 _x10 h1 h2
  have h5 : ¬ p 4 7 := fun t => c324 h _x3 _x2 h2 t _x10 _x9
  have h6 : ¬ p 0 1 := fun t => c268 h _x3 t _x10 h1 h2 _x22
  have h7 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h1 _x10 t _x22
  have h8 : p 2 5 := Classical.byContradiction (fun t => c1033 h h4 h0 t _x17 _x12 h7)
  have h9 : p 4 6 := Classical.byContradiction (fun t => c1451 h h0 h6 _x12 t h5 _x27)
  have h10 : p 5 6 := Classical.byContradiction (fun t => c1455 h h3 h6 _x12 t _x27 h5)
  have h11 : ¬ p 4 5 := fun t => c84 h _x3 _x2 h8 t _x10 _x9
  have h12 : ¬ p 3 6 := fun t => c2124 h _x10 _x9 t h10 h8 h1
  have h13 : ¬ p 3 4 := fun t => c2624 h h2 h8 h10 h9 t _x22
  exact c1093 h h0 h6 _x12 h12 h13 h11
theorem c5022 (_x13 : p 1 7) (_x16 : p 2 5) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x9 : p 1 3) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5020 h t _x12 _x27 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 4 7 := fun t => c316 h _x3 _x2 h1 t _x13 _x9
  have h5 : p 0 6 := Classical.byContradiction (fun t => c1499 h t h0 _x27 h4 _x10 _x12)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c4747 h h4 t _x22 _x27 _x12 h2 _x10 h1 h0 _x3)
  have h7 : ¬ p 3 6 := fun t => c640 h h5 _x2 h2 _x13 _x9 t
  have h8 : ¬ p 3 5 := fun t => c524 h _x2 h6 _x13 _x22 t _x16
  exact c1147 h h0 h3 _x10 _x12 h7 h8
theorem c5023 (_x22 : p 3 7) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5020 h t _x12 _x27 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 1 4 := fun t => c5021 h t _x22 _x9 _x17 _x12 _x27 _x3 _x2
  have h5 : p 2 5 := Classical.byContradiction (fun t => c763 h h0 h3 h4 _x12 _x17 t)
  have h6 : ¬ p 1 7 := fun t => c5022 h t h5 h4 _x22 _x9 _x12 _x27 _x3 _x2
  have h7 : p 4 6 := Classical.byContradiction (fun t => c1475 h h0 h3 t _x12 h6 _x27)
  have h8 : ¬ p 0 6 := fun t => c1792 h t _x3 _x22 h2 h1 h7
  have h9 : p 4 7 := Classical.byContradiction (fun t => c1499 h h8 h0 _x27 t h4 _x12)
  have h10 : p 4 5 := Classical.byContradiction (fun t => c1471 h h8 h3 t _x27 h6 _x12)
  exact c1664 h _x3 _x2 h5 h10 h9 _x22
theorem c5024 (_x24 : ¬ p 4 6) (_x10 : p 1 4) (_x22 : ¬ p 3 7) (_x9 : p 1 3) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5020 h t _x12 _x27 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1475 h h0 h3 _x24 _x12 t _x27)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c2003 h h0 h3 _x24 t _x22 _x27)
  have h6 : ¬ p 3 4 := fun t => c320 h _x3 _x2 h2 h4 _x10 t
  have h7 : ¬ p 0 6 := fun t => c190 h t _x2 h1 _x10 _x9 h5
  exact c2025 h h7 h0 _x27 _x22 h6 _x24
theorem c5025 (_x26 : ¬ p 5 6) (_x24 : p 4 6) (_x25 : ¬ p 4 7) (_x7 : ¬ p 0 7) (_x10 : p 1 4) (_x22 : ¬ p 3 7) (_x17 : ¬ p 2 6) (_x5 : ¬ p 0 5) (_x18 : p 2 7) (_x12 : ¬ p 1 6) (_x4 : ¬ p 0 4) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c1877 h _x7 _x5 _x26 _x17 t _x22)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c2009 h _x5 _x4 _x25 _x22 t _x26)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c1481 h _x5 _x4 _x25 t _x12 _x26)
  exact c2336 h h2 _x10 _x24 h1 h0 _x18
end A5.SixCert
