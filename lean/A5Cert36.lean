import A5Cert35
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c7259 (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c7258 h t _x20 _x7 _x4 _x27
  have h1 : ¬ p 2 5 := fun t => c7252 h t _x20 _x7 _x4 _x27
  have h2 : p 3 6 := Classical.byContradiction (fun t => c7249 h t _x7 _x4 _x27)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c7241 h t _x7 _x4 _x27)
  have h4 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h5 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : p 0 3 := Classical.byContradiction (fun t => c1583 h _x4 t _x20 h1 _x17 h4)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c2111 h t h0 _x20 h1 _x17 h4)
  have h10 : ¬ p 0 2 := fun t => c5541 h h8 t
  have h11 : ¬ p 1 5 := fun t => c1402 h _x7 h8 h2 h6 t _x27
  have h12 : ¬ p 2 7 := fun t => c654 h _x7 h8 h2 h6 h3 t
  have h13 : ¬ p 4 7 := fun t => c1330 h _x7 h8 h2 h6 h9 t
  have h14 : p 3 4 := Classical.byContradiction (fun t => c1557 h _x4 h10 _x17 h7 _x20 t)
  have h15 : p 1 7 := Classical.byContradiction (fun t => c871 h _x4 h10 h12 t h11 h5)
  have h16 : p 0 6 := Classical.byContradiction (fun t => c1913 h t h10 h12 h13 h5 h7)
  exact c1364 h _x7 h16 h2 h14 h9 h15
theorem c7260 (_x3 : p 0 3) (_x20 : ¬ p 3 5) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c7249 h t _x7 _x4 _x27)
  have h1 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 1 3 := fun t => c7258 h t _x20 _x7 _x4 _x27
  have h4 : p 0 1 := Classical.byContradiction (fun t => c1063 h _x4 t h3 _x20 h2 h1)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c7241 h t _x7 _x4 _x27)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c7259 h t _x20 _x7 _x4 _x27)
  have h7 : ¬ p 3 7 := fun t => c602 h _x7 h4 h5 h6 h0 t
  have h8 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h9 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h10 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h11 : ¬ p 2 7 := fun t => c654 h _x7 _x3 h0 h9 h5 t
  exact c1671 h _x4 h10 h11 h7 _x20 h8
theorem c7261 (_x20 : ¬ p 3 5) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c7249 h t _x7 _x4 _x27)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c7241 h t _x7 _x4 _x27)
  have h2 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 2 5 := fun t => c7252 h t _x20 _x7 _x4 _x27
  have h7 : ¬ p 1 3 := fun t => c7258 h t _x20 _x7 _x4 _x27
  have h8 : p 0 1 := Classical.byContradiction (fun t => c1063 h _x4 t h7 _x20 h5 h2)
  have h9 : p 2 6 := Classical.byContradiction (fun t => c7259 h t _x20 _x7 _x4 _x27)
  have h10 : ¬ p 3 7 := fun t => c602 h _x7 h8 h1 h9 h0 t
  have h11 : ¬ p 0 3 := fun t => c7260 h t _x20 _x7 _x4 _x27
  have h12 : p 2 3 := Classical.byContradiction (fun t => c1567 h _x4 h11 t h6 h5 h2)
  have h13 : p 2 7 := Classical.byContradiction (fun t => c1711 h _x4 h11 h10 t h6 h3)
  exact c614 h _x7 h8 h4 h0 h12 h13
theorem c7262 (_x22 : ¬ p 3 7) (_x3 : ¬ p 0 3) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c7249 h t _x7 _x4 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c7261 h t _x7 _x4 _x27)
  have h3 : ¬ p 0 1 := fun t => c1378 h _x7 t h1 h0 h2 _x27
  have h4 : p 1 2 := Classical.byContradiction (fun t => c7241 h t _x7 _x4 _x27)
  have h5 : ¬ p 2 7 := fun t => c2374 h h1 h4 t _x27 h2 h0
  have h6 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h7 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h8 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h9 : p 2 6 := Classical.byContradiction (fun t => c1793 h _x4 _x3 _x22 h5 t h6)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c1711 h _x4 _x3 _x22 h5 t h7)
  have h11 : ¬ p 0 2 := fun t => c1834 h _x7 t h9 h0 h2 _x27
  have h12 : ¬ p 1 7 := fun t => c2362 h t h4 h9 h0 h2 _x27
  have h13 : ¬ p 0 6 := fun t => c1046 h _x7 t h1 h4 h10 _x27
  have h14 : p 3 4 := Classical.byContradiction (fun t => c1769 h h13 h11 h5 _x22 t h6)
  have h15 : p 4 7 := Classical.byContradiction (fun t => c1457 h h13 h3 h12 t h7 h8)
  exact c2628 h h9 h10 _x27 h15 h14 h0
theorem c7263 (_x3 : ¬ p 0 3) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c7249 h t _x7 _x4 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c7261 h t _x7 _x4 _x27)
  have h3 : ¬ p 0 1 := fun t => c1378 h _x7 t h1 h0 h2 _x27
  have h4 : p 1 2 := Classical.byContradiction (fun t => c7241 h t _x7 _x4 _x27)
  have h5 : ¬ p 2 7 := fun t => c2374 h h1 h4 t _x27 h2 h0
  have h6 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h7 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h8 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h9 : p 3 7 := Classical.byContradiction (fun t => c7262 h t _x3 _x7 _x4 _x27)
  have h10 : ¬ p 0 2 := fun t => c626 h _x7 t h4 h1 h0 h9
  have h11 : ¬ p 2 5 := fun t => c2360 h h1 h4 t _x27 h9 h0
  have h12 : p 1 4 := Classical.byContradiction (fun t => c695 h h10 h3 t h6 h8 h11)
  have h13 : p 3 4 := Classical.byContradiction (fun t => c1547 h _x3 h10 h11 h8 h6 t)
  have h14 : ¬ p 4 7 := fun t => c2540 h h1 h12 t _x27 h2 h0
  have h15 : ¬ p 0 6 := fun t => c1360 h _x7 t h1 h12 h13 h9
  exact c1913 h h15 h10 h5 h14 h7 h8
theorem c7264 (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 1 2 := Classical.byContradiction (fun t => c7241 h t _x7 _x4 _x27)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c7249 h t _x7 _x4 _x27)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c7261 h t _x7 _x4 _x27)
  have h7 : ¬ p 2 7 := fun t => c2374 h h2 h4 t _x27 h6 h5
  have h8 : ¬ p 0 1 := fun t => c1378 h _x7 t h2 h5 h6 _x27
  have h9 : p 0 3 := Classical.byContradiction (fun t => c7263 h t _x7 _x4 _x27)
  have h10 : ¬ p 0 2 := fun t => c5541 h h9 t
  have h11 : ¬ p 1 5 := fun t => c1402 h _x7 h9 h5 h2 t _x27
  have h12 : p 2 4 := Classical.byContradiction (fun t => c707 h h10 h8 h11 h3 h0 t)
  have h13 : p 2 6 := Classical.byContradiction (fun t => c703 h h10 h8 h11 h1 h0 t)
  have h14 : p 4 7 := Classical.byContradiction (fun t => c823 h h10 h8 h11 h1 t h7)
  exact c2612 h h13 h12 h14 _x27 h6 h5
theorem c7265 (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x3 : p 0 3) (_x20 : p 3 5) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 0 7 := fun t => c7264 h t _x4 _x27
  have h4 : p 2 5 := Classical.byContradiction (fun t => c1933 h h3 _x4 h1 h2 t _x18)
  have h5 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h6 : p 2 6 := Classical.byContradiction (fun t => c1925 h h3 _x4 h5 h2 t _x18)
  have h7 : ¬ p 0 1 := fun t => c400 h _x3 t h0 h6 h4 _x20
  have h8 : p 2 4 := Classical.byContradiction (fun t => c7134 h t _x18 _x20 h3 h4 _x3 _x4 h6 _x27)
  have h9 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h10 : ¬ p 4 7 := fun t => c2612 h h6 h8 t _x27 _x20 _x21
  have h11 : p 1 5 := Classical.byContradiction (fun t => c1445 h h3 h7 t h2 h1 h10)
  have h12 : p 0 6 := Classical.byContradiction (fun t => c1913 h t h9 _x18 h10 h5 h2)
  have h13 : ¬ p 1 2 := fun t => c462 h h12 _x3 _x20 h11 t h6
  have h14 : ¬ p 3 4 := fun t => c2152 h h0 h11 h4 h8 t _x21
  have h15 : ¬ p 3 7 := fun t => c1412 h h12 _x3 t _x27 h11 h0
  exact c249 h _x4 h7 h13 _x18 h15 h14
theorem c7266 (_x18 : ¬ p 2 7) (_x3 : p 0 3) (_x20 : p 3 5) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c7264 h t _x4 _x27
  have h1 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 2 5 := Classical.byContradiction (fun t => c1933 h h0 _x4 h1 h4 t _x18)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c1925 h h0 _x4 h2 h4 t _x18)
  have h7 : ¬ p 0 1 := fun t => c400 h _x3 t h3 h6 h5 _x20
  have h8 : ¬ p 3 6 := fun t => c7265 h t _x18 _x3 _x20 _x4 _x27
  have h9 : p 3 7 := Classical.byContradiction (fun t => c1997 h h0 _x4 h2 h4 h8 t)
  have h10 : p 1 3 := Classical.byContradiction (fun t => c1067 h _x4 h7 t h8 h4 h2)
  exact c2396 h h3 h10 h9 _x27 h5 h6
theorem c7267 (_x21 : ¬ p 3 6) (_x3 : p 0 3) (_x20 : p 3 5) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c7266 h t _x3 _x20 _x4 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 0 7 := fun t => c7264 h t _x4 _x27
  have h3 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 3 7 := Classical.byContradiction (fun t => c1997 h h2 _x4 h4 h5 _x21 t)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c1523 h _x4 h1 t _x21 h5 h4)
  have h8 : ¬ p 0 1 := fun t => c6078 h t h7 h0 _x20 _x3 h1 _x4 h3 _x27
  have h9 : p 1 3 := Classical.byContradiction (fun t => c1067 h _x4 h8 t _x21 h5 h4)
  have h10 : ¬ p 2 6 := fun t => c6986 h t h9 _x4 h6 h2 h3 _x20 _x27
  have h11 : p 1 5 := Classical.byContradiction (fun t => c703 h h1 h8 t h4 h3 h10)
  have h12 : p 1 4 := Classical.byContradiction (fun t => c691 h h1 h8 t h4 h5 h10)
  have h13 : p 4 7 := Classical.byContradiction (fun t => c1909 h h2 h1 h10 h5 h4 t)
  exact c2266 h h11 h12 h13 h0 h7 _x20
theorem c7268 (_x1 : ¬ p 0 1) (_x3 : p 0 3) (_x20 : p 3 5) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c7266 h t _x3 _x20 _x4 _x27)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c7267 h t _x3 _x20 _x4 _x27)
  have h3 : ¬ p 1 2 := fun t => c2374 h h0 t h1 _x27 _x20 h2
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : ¬ p 0 7 := fun t => c7264 h t _x4 _x27
  have h6 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h7 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h8 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h9 : ¬ p 2 4 := fun t => c6948 h _x4 h4 h5 h3 h2 h6 t h1 _x1 _x20 _x27
  have h10 : p 2 6 := Classical.byContradiction (fun t => c683 h _x4 _x1 h3 t h8 h7)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c673 h t _x1 h3 h9 h7 h8)
  exact c1856 h h11 _x3 _x20 _x27 h1 h10
theorem c7269 (_x17 : p 2 6) (_x1 : p 0 1) (_x21 : p 3 6) (_x18 : p 2 7) (_x3 : p 0 3) (_x20 : p 3 5) (_x7 : ¬ p 0 7) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 1 2 := fun t => c2374 h h0 t _x18 _x27 _x20 _x21
  have h2 : ¬ p 1 3 := fun t => c2384 h h0 t _x20 _x27 _x18 _x17
  have h3 : ¬ p 2 5 := fun t => c400 h _x3 _x1 h0 _x17 t _x20
  have h4 : ¬ p 3 7 := fun t => c612 h _x3 _x1 h0 _x17 _x18 t
  have h5 : ¬ p 0 5 := fun t => c1860 h t _x3 _x21 _x17 _x18 _x27
  exact c593 h _x7 h5 h3 h1 h2 h4
theorem c7270 (_x3 : p 0 3) (_x20 : p 3 5) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c7264 h t _x4 _x27
  have h1 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h6 : p 2 7 := Classical.byContradiction (fun t => c7266 h t _x3 _x20 _x4 _x27)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c7267 h t _x3 _x20 _x4 _x27)
  have h8 : ¬ p 1 2 := fun t => c2374 h h3 t h6 _x27 _x20 h7
  have h9 : p 1 5 := Classical.byContradiction (fun t => c727 h _x4 h5 h8 t h4 h1)
  have h10 : ¬ p 2 3 := fun t => c2410 h h3 h9 _x27 h6 t h7
  have h11 : p 0 1 := Classical.byContradiction (fun t => c7268 h t _x3 _x20 _x4 _x27)
  have h12 : ¬ p 2 6 := fun t => c7269 h t h11 h7 h6 _x3 _x20 h0 _x27
  have h13 : p 3 7 := Classical.byContradiction (fun t => c1805 h h0 _x4 h1 h12 h10 t)
  have h14 : p 4 7 := Classical.byContradiction (fun t => c1909 h h0 h5 h12 h4 h2 t)
  have h15 : ¬ p 2 5 := fun t => c2400 h h3 h9 t h6 h13 h7
  have h16 : ¬ p 0 6 := fun t => c1412 h t _x3 h13 _x27 h9 h3
  have h17 : ¬ p 3 4 := fun t => c1212 h _x3 h11 h9 _x27 h14 t
  exact c1605 h h16 _x4 h17 h10 h15 h4
theorem c7271 (_x17 : ¬ p 2 6) (_x1 : p 0 1) (_x8 : ¬ p 1 2) (_x21 : p 3 6) (_x18 : p 2 7) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c7264 h t _x4 _x27
  have h1 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 2 3 := Classical.byContradiction (fun t => c1571 h _x4 _x3 t _x17 h4 h2)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c967 h h0 _x4 h1 _x17 _x8 t)
  have h7 : ¬ p 0 6 := fun t => c618 h t _x1 h6 _x18 h5 _x21
  have h8 : ¬ p 1 5 := fun t => c2410 h h3 t _x27 _x18 h5 _x21
  exact c773 h h7 _x4 h2 h8 _x8 _x17
theorem c7272 (_x1 : p 0 1) (_x21 : p 3 6) (_x18 : p 2 7) (_x20 : p 3 5) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 1 2 := fun t => c2374 h h0 t _x18 _x27 _x20 _x21
  have h2 : ¬ p 0 3 := fun t => c7270 h t _x20 _x4 _x27
  have h3 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 2 6 := Classical.byContradiction (fun t => c7271 h t _x1 h1 _x21 _x18 h2 _x4 _x27)
  have h7 : ¬ p 1 3 := fun t => c2384 h h0 t _x20 _x27 _x18 h6
  have h8 : ¬ p 0 5 := fun t => c996 h t _x1 h0 h6 _x18 _x27
  have h9 : p 2 5 := Classical.byContradiction (fun t => c7115 h _x18 _x20 t h2 _x4 h6 _x21 _x27)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c1107 h h8 h2 h7 t h3 h5)
  have h11 : p 2 4 := Classical.byContradiction (fun t => c85 h h8 h2 h7 h1 t h4)
  exact c2130 h h0 h10 h11 h9 _x20 _x21
theorem c7273 (_x21 : p 3 6) (_x18 : p 2 7) (_x20 : p 3 5) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c7270 h t _x20 _x4 _x27
  have h1 : ¬ p 0 7 := fun t => c7264 h t _x4 _x27
  have h2 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 1 2 := fun t => c2374 h h4 t _x18 _x27 _x20 _x21
  have h7 : ¬ p 0 1 := fun t => c7272 h t _x21 _x18 _x20 _x4 _x27
  have h8 : p 2 5 := Classical.byContradiction (fun t => c679 h _x4 h7 h6 t h5 h2)
  have h9 : p 2 6 := Classical.byContradiction (fun t => c683 h _x4 h7 h6 t h5 h3)
  have h10 : ¬ p 1 7 := fun t => c2420 h t h4 _x21 _x20 h8 _x18
  have h11 : p 1 5 := Classical.byContradiction (fun t => c1477 h h1 _x4 h2 h5 t h10)
  have h12 : ¬ p 2 3 := fun t => c2410 h h4 h11 _x27 _x18 t _x21
  have h13 : ¬ p 3 7 := fun t => c2404 h h4 h11 _x20 t _x18 h9
  have h14 : p 4 7 := Classical.byContradiction (fun t => c335 h _x4 h0 h12 h6 h10 t)
  have h15 : p 1 4 := Classical.byContradiction (fun t => c349 h h1 _x4 t h6 h12 h13)
  exact c2540 h h4 h15 h14 _x27 _x20 _x21
theorem c7274 (_x1 : ¬ p 0 1) (_x18 : p 2 7) (_x20 : p 3 5) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c7264 h t _x4 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 0 3 := fun t => c7270 h t _x20 _x4 _x27
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : ¬ p 3 6 := fun t => c7273 h t _x18 _x20 _x4 _x27
  have h5 : p 4 7 := Classical.byContradiction (fun t => c1981 h h0 h2 h4 h1 h3 t)
  have h6 : p 3 7 := Classical.byContradiction (fun t => c1997 h h0 _x4 h3 h1 h4 t)
  have h7 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h8 : p 1 3 := Classical.byContradiction (fun t => c1067 h _x4 _x1 t h4 h1 h3)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c1087 h h2 _x1 t h3 h7 h4)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c1075 h h2 _x1 t h3 h1 h4)
  have h11 : ¬ p 2 6 := fun t => c6986 h t h8 _x4 h6 h0 h7 _x20 _x27
  have h12 : ¬ p 2 3 := fun t => c2266 h h9 h10 h5 _x18 t _x20
  exact c7067 h h12 h11 _x4 h4 _x27
theorem c7275 (_x10 : p 1 4) (_x17 : ¬ p 2 6) (_x18 : p 2 7) (_x20 : p 3 5) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c7273 h t _x18 _x20 _x4 _x27
  have h1 : ¬ p 0 3 := fun t => c7270 h t _x20 _x4 _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 2 5 := Classical.byContradiction (fun t => c1591 h _x4 h1 h0 _x17 t h2)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c7067 h t _x17 _x4 h0 _x27)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c7274 h t _x18 _x20 _x4 _x27)
  have h6 : ¬ p 0 7 := fun t => c7264 h t _x4 _x27
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : p 4 7 := Classical.byContradiction (fun t => c1981 h h6 h1 h0 h7 h2 t)
  have h9 : p 3 7 := Classical.byContradiction (fun t => c1997 h h6 _x4 h2 h7 h0 t)
  have h10 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h11 : ¬ p 0 2 := fun t => c816 h t h5 _x10 h8 _x27 h3
  have h12 : ¬ p 1 2 := fun t => c2168 h _x10 t h4 _x20 _x27 h8
  have h13 : ¬ p 1 5 := fun t => c2268 h t _x10 h8 h9 h4 h3
  exact c727 h _x4 h11 h12 h13 h7 h10
theorem c7276 (_x17 : ¬ p 2 6) (_x18 : p 2 7) (_x20 : p 3 5) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c7274 h t _x18 _x20 _x4 _x27)
  have h1 : ¬ p 0 7 := fun t => c7264 h t _x4 _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 0 3 := fun t => c7270 h t _x20 _x4 _x27
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : ¬ p 3 6 := fun t => c7273 h t _x18 _x20 _x4 _x27
  have h6 : p 4 7 := Classical.byContradiction (fun t => c1981 h h1 h3 h5 h2 h4 t)
  have h7 : p 3 7 := Classical.byContradiction (fun t => c1997 h h1 _x4 h4 h2 h5 t)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c7067 h t _x17 _x4 h5 _x27)
  have h9 : ¬ p 1 4 := fun t => c7275 h t _x17 _x18 _x20 _x4 _x27
  have h10 : p 1 5 := Classical.byContradiction (fun t => c1139 h _x4 h3 h5 h2 t h9)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c227 h _x4 h3 h5 _x17 t h9)
  have h12 : ¬ p 0 2 := fun t => c512 h t h0 h10 _x20 h7 _x18
  have h13 : ¬ p 3 4 := fun t => c2164 h h10 h11 h8 t h6 _x27
  exact c1559 h h3 h12 _x17 h2 h4 h13
theorem c7277 (_x18 : p 2 7) (_x20 : p 3 5) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c7270 h t _x20 _x4 _x27
  have h1 : ¬ p 0 7 := fun t => c7264 h t _x4 _x27
  have h2 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 3 6 := fun t => c7273 h t _x18 _x20 _x4 _x27
  have h7 : p 3 7 := Classical.byContradiction (fun t => c1997 h h1 _x4 h3 h5 h6 t)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c7276 h t _x18 _x20 _x4 _x27)
  have h9 : ¬ p 1 3 := fun t => c2384 h h4 t _x20 _x27 _x18 h8
  have h10 : ¬ p 1 5 := fun t => c2404 h h4 t _x20 h7 _x18 h8
  exact c1111 h _x4 h0 h9 h10 h5 h2
theorem c7278 (_x11 : ¬ p 1 5) (_x20 : p 3 5) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 0 7 := fun t => c7264 h t _x4 _x27
  have h3 : ¬ p 2 7 := fun t => c7277 h t _x20 _x4 _x27
  have h4 : p 2 6 := Classical.byContradiction (fun t => c1925 h h2 _x4 h0 h1 t h3)
  have h5 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h6 : p 2 5 := Classical.byContradiction (fun t => c1933 h h2 _x4 h5 h1 t h3)
  have h7 : ¬ p 0 3 := fun t => c7270 h t _x20 _x4 _x27
  have h8 : p 1 3 := Classical.byContradiction (fun t => c1111 h _x4 h7 t _x11 h1 h5)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c1477 h h2 _x4 h5 h1 _x11 t)
  have h10 : ¬ p 3 7 := fun t => c6986 h h4 h8 _x4 t h2 h5 _x20 _x27
  have h11 : ¬ p 3 6 := fun t => c2386 h h9 h8 t h4 h6 _x27
  exact c1997 h h2 _x4 h0 h1 h11 h10
theorem c7279 (_x1 : p 0 1) (_x9 : p 1 3) (_x21 : p 3 6) (_x11 : p 1 5) (_x17 : p 2 6) (_x16 : p 2 5) (_x18 : ¬ p 2 7) (_x20 : p 3 5) (_x7 : ¬ p 0 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 0 6 := fun t => c378 h t _x1 _x9 _x20 _x16 _x17
  have h4 : ¬ p 0 2 := fun t => c404 h t _x1 h1 _x21 _x20 _x16
  have h5 : p 2 4 := Classical.byContradiction (fun t => c1967 h _x7 h3 h2 h0 t _x18)
  have h6 : p 4 7 := Classical.byContradiction (fun t => c1913 h h3 h4 _x18 t h0 h2)
  exact c2484 h h1 _x11 _x27 h6 h5 _x17
theorem c7280 (_x25 : p 4 7) (_x1 : ¬ p 0 1) (_x21 : p 3 6) (_x22 : ¬ p 3 7) (_x11 : p 1 5) (_x17 : p 2 6) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x20 : p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 1 4 := fun t => c2540 h h0 t _x25 _x27 _x20 _x21
  have h2 : ¬ p 2 4 := fun t => c2484 h h0 _x11 _x27 _x25 t _x17
  exact c267 h _x3 _x1 h1 h2 _x18 _x22
theorem c7281 (_x9 : p 1 3) (_x22 : ¬ p 3 7) (_x20 : p 3 5) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c7264 h t _x4 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 3 6 := Classical.byContradiction (fun t => c1997 h h0 _x4 h2 h1 t _x22)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c7278 h t _x20 _x4 _x27)
  have h5 : ¬ p 2 7 := fun t => c7277 h t _x20 _x4 _x27
  have h6 : p 2 6 := Classical.byContradiction (fun t => c1925 h h0 _x4 h2 h1 t h5)
  have h7 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h8 : p 2 5 := Classical.byContradiction (fun t => c1933 h h0 _x4 h7 h1 t h5)
  have h9 : ¬ p 0 3 := fun t => c7270 h t _x20 _x4 _x27
  have h10 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h11 : ¬ p 0 1 := fun t => c7279 h t _x9 h3 h4 h6 h8 h5 _x20 h0 _x27
  have h12 : ¬ p 4 7 := fun t => c7280 h t h11 h3 _x22 h4 h6 h5 h9 _x20 _x27
  have h13 : p 0 6 := Classical.byContradiction (fun t => c1985 h t h9 _x22 h12 h2 h1)
  have h14 : p 0 5 := Classical.byContradiction (fun t => c1987 h t h9 _x22 h12 h7 h1)
  have h15 : ¬ p 1 2 := fun t => c474 h h13 h14 h8 t _x9 h3
  have h16 : ¬ p 2 3 := fun t => c476 h h13 h14 h8 t _x9 h10
  exact c243 h _x4 h11 h15 h16 _x22 h12
theorem c7282 (_x1 : ¬ p 0 1) (_x22 : ¬ p 3 7) (_x20 : p 3 5) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c7281 h t _x22 _x20 _x4 _x27
  have h1 : ¬ p 0 7 := fun t => c7264 h t _x4 _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 3 6 := Classical.byContradiction (fun t => c1997 h h1 _x4 h3 h2 t _x22)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c7278 h t _x20 _x4 _x27)
  have h6 : ¬ p 2 7 := fun t => c7277 h t _x20 _x4 _x27
  have h7 : p 2 6 := Classical.byContradiction (fun t => c1925 h h1 _x4 h3 h2 t h6)
  have h8 : ¬ p 0 3 := fun t => c7270 h t _x20 _x4 _x27
  have h9 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h10 : ¬ p 4 7 := fun t => c7280 h t _x1 h4 _x22 h5 h7 h6 h8 _x20 _x27
  have h11 : p 0 6 := Classical.byContradiction (fun t => c1985 h t h8 _x22 h10 h3 h2)
  have h12 : p 1 2 := Classical.byContradiction (fun t => c327 h _x4 h8 h0 t h6 h10)
  have h13 : p 0 5 := Classical.byContradiction (fun t => c1987 h t h8 _x22 h10 h9 h2)
  have h14 : p 2 3 := Classical.byContradiction (fun t => c255 h _x4 _x1 h0 t h6 h10)
  exact c470 h h11 h13 h5 h12 h14 h4
theorem c7283 (_x22 : ¬ p 3 7) (_x20 : p 3 5) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 0 7 := fun t => c7264 h t _x4 _x27
  have h3 : ¬ p 2 7 := fun t => c7277 h t _x20 _x4 _x27
  have h4 : p 2 6 := Classical.byContradiction (fun t => c1925 h h2 _x4 h0 h1 t h3)
  have h5 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h6 : p 2 5 := Classical.byContradiction (fun t => c1933 h h2 _x4 h5 h1 t h3)
  have h7 : ¬ p 0 3 := fun t => c7270 h t _x20 _x4 _x27
  have h8 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c1997 h h2 _x4 h0 h1 t _x22)
  have h10 : ¬ p 1 3 := fun t => c7281 h t _x22 _x20 _x4 _x27
  have h11 : p 0 1 := Classical.byContradiction (fun t => c7282 h t _x22 _x20 _x4 _x27)
  have h12 : ¬ p 0 2 := fun t => c404 h t h11 h8 h9 _x20 h6
  have h13 : p 1 4 := Classical.byContradiction (fun t => c321 h _x4 h12 h3 _x22 h10 t)
  have h14 : ¬ p 4 7 := fun t => c2540 h h8 h13 t _x27 _x20 h9
  have h15 : ¬ p 2 4 := fun t => c2130 h h8 h13 t h6 _x20 h9
  have h16 : p 0 6 := Classical.byContradiction (fun t => c1985 h t h7 _x22 h14 h0 h1)
  have h17 : p 1 7 := Classical.byContradiction (fun t => c331 h _x4 h7 h10 t h3 h15)
  exact c1006 h h16 h11 h17 _x27 h6 h4
theorem c7284 (_x20 : p 3 5) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c7264 h t _x4 _x27
  have h1 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 0 3 := fun t => c7270 h t _x20 _x4 _x27
  have h6 : ¬ p 2 7 := fun t => c7277 h t _x20 _x4 _x27
  have h7 : p 2 5 := Classical.byContradiction (fun t => c1933 h h0 _x4 h1 h4 t h6)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c1925 h h0 _x4 h2 h4 t h6)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c7278 h t _x20 _x4 _x27)
  have h10 : p 3 7 := Classical.byContradiction (fun t => c7283 h t _x20 _x4 _x27)
  have h11 : ¬ p 1 7 := fun t => c2416 h t h3 h8 h7 _x20 h10
  have h12 : ¬ p 1 3 := fun t => c2396 h h3 t h10 _x27 h7 h8
  have h13 : ¬ p 2 3 := fun t => c2412 h h3 h9 _x27 h10 t h8
  have h14 : p 2 4 := Classical.byContradiction (fun t => c331 h _x4 h5 h12 h11 h6 t)
  have h15 : p 3 6 := Classical.byContradiction (fun t => c1351 h h0 _x4 h1 t h12 h11)
  have h16 : p 1 4 := Classical.byContradiction (fun t => c339 h _x4 h5 h13 h6 h11 t)
  exact c2130 h h3 h16 h14 h7 _x20 h15
theorem c7285 (_x9 : ¬ p 1 3) (_x21 : p 3 6) (_x17 : p 2 6) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h1 : ¬ p 0 7 := fun t => c7264 h t _x4 _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 3 5 := fun t => c7284 h t _x4 _x27
  have h4 : p 3 7 := Classical.byContradiction (fun t => c2005 h h1 _x4 h0 h2 h3 t)
  have h5 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c1279 h h1 _x4 h5 h3 _x9 t)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c1063 h _x4 t _x9 h3 h2 h0)
  have h9 : ¬ p 0 2 := fun t => c624 h t h8 h7 h4 _x21 _x17
  have h10 : p 2 3 := Classical.byContradiction (fun t => c1519 h _x4 h9 t h3 h2 h0)
  have h11 : ¬ p 1 5 := fun t => c2412 h h6 t _x27 h4 h10 _x17
  have h12 : ¬ p 2 5 := fun t => c2418 h h7 h6 _x21 h10 t _x27
  have h13 : p 0 3 := Classical.byContradiction (fun t => c1111 h _x4 t _x9 h11 h2 h0)
  have h14 : p 2 7 := Classical.byContradiction (fun t => c1933 h h1 _x4 h0 h2 h12 t)
  exact c612 h h13 h8 h6 _x17 h14 h4
theorem c7286 (_x21 : p 3 6) (_x17 : p 2 6) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h1 : ¬ p 0 7 := fun t => c7264 h t _x4 _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 3 5 := fun t => c7284 h t _x4 _x27
  have h4 : p 3 7 := Classical.byContradiction (fun t => c2005 h h1 _x4 h0 h2 h3 t)
  have h5 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c7285 h t _x21 _x17 _x4 _x27)
  have h8 : ¬ p 2 5 := fun t => c2396 h h6 h7 h4 _x27 t _x17
  have h9 : ¬ p 0 2 := fun t => c6809 h t h4 h0 h7 h1 h3 h2
  have h10 : p 4 7 := Classical.byContradiction (fun t => c1901 h h1 h9 h8 h2 h0 t)
  have h11 : p 2 7 := Classical.byContradiction (fun t => c1933 h h1 _x4 h0 h2 h8 t)
  have h12 : p 2 3 := Classical.byContradiction (fun t => c1519 h _x4 h9 t h3 h2 h0)
  have h13 : ¬ p 1 4 := fun t => c2340 h h6 t h10 h4 h12 _x17
  have h14 : ¬ p 2 4 := fun t => c2324 h h6 h7 h4 h10 t _x17
  have h15 : ¬ p 1 5 := fun t => c2410 h h6 t _x27 h11 h12 _x21
  have h16 : p 0 6 := Classical.byContradiction (fun t => c741 h t h9 h8 h15 h13 h0)
  have h17 : p 1 7 := Classical.byContradiction (fun t => c865 h h1 h9 h8 h5 h13 t)
  have h18 : p 0 3 := Classical.byContradiction (fun t => c1535 h t h9 h14 h0 h2 h3)
  exact c648 h h16 h18 h7 h17 h11 _x17
theorem c7287 (_x9 : p 1 3) (_x17 : p 2 6) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c7286 h t _x17 _x4 _x27
  have h1 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h2 : ¬ p 0 7 := fun t => c7264 h t _x4 _x27
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 3 5 := fun t => c7284 h t _x4 _x27
  have h5 : p 3 7 := Classical.byContradiction (fun t => c2005 h h2 _x4 h1 h3 h4 t)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h7 : ¬ p 2 5 := fun t => c2396 h h6 _x9 h5 _x27 t _x17
  have h8 : ¬ p 0 2 := fun t => c6809 h t h5 h1 _x9 h2 h4 h3
  exact c1539 h _x4 h8 h7 h4 h0 h1
theorem c7288 (_x16 : ¬ p 2 5) (_x17 : p 2 6) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 3 5 := fun t => c7284 h t _x4 _x27
  have h3 : ¬ p 1 3 := fun t => c7287 h t _x17 _x4 _x27
  have h4 : p 0 1 := Classical.byContradiction (fun t => c1063 h _x4 t h3 h2 h1 h0)
  have h5 : ¬ p 3 6 := fun t => c7286 h t _x17 _x4 _x27
  have h6 : ¬ p 0 7 := fun t => c7264 h t _x4 _x27
  have h7 : p 3 7 := Classical.byContradiction (fun t => c2005 h h6 _x4 h0 h1 h2 t)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c1933 h h6 _x4 h0 h1 _x16 t)
  have h10 : ¬ p 0 5 := fun t => c996 h t h4 h8 _x17 h9 _x27
  have h11 : p 4 7 := Classical.byContradiction (fun t => c2013 h h6 h10 h2 h5 h0 t)
  have h12 : p 1 4 := Classical.byContradiction (fun t => c1143 h h10 _x4 t h3 h5 h1)
  have h13 : p 2 3 := Classical.byContradiction (fun t => c1619 h h10 _x4 h0 h5 t _x16)
  exact c2340 h h8 h12 h11 h7 h13 _x17
theorem c7289 (_x17 : p 2 6) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c7284 h t _x4 _x27
  have h1 : ¬ p 0 7 := fun t => c7264 h t _x4 _x27
  have h2 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 3 6 := fun t => c7286 h t _x17 _x4 _x27
  have h7 : ¬ p 1 3 := fun t => c7287 h t _x17 _x4 _x27
  have h8 : p 1 7 := Classical.byContradiction (fun t => c1351 h h1 _x4 h2 h6 h7 t)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c1063 h _x4 t h7 h0 h5 h2)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c7288 h t _x17 _x4 _x27)
  have h11 : ¬ p 0 6 := fun t => c1006 h t h9 h8 _x27 h10 _x17
  have h12 : p 4 7 := Classical.byContradiction (fun t => c2031 h h1 h11 h6 h0 h3 t)
  have h13 : p 1 4 := Classical.byContradiction (fun t => c1141 h h11 _x4 t h7 h0 h5)
  exact c2468 h h4 h13 h12 _x27 h10 _x17
theorem c7290 (_x2 : p 0 2) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c7289 h t _x4 _x27
  have h1 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h2 : ¬ p 0 7 := fun t => c7264 h t _x4 _x27
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 3 5 := fun t => c7284 h t _x4 _x27
  have h5 : p 3 7 := Classical.byContradiction (fun t => c2005 h h2 _x4 h1 h3 h4 t)
  have h6 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h7 : ¬ p 1 3 := fun t => c6809 h _x2 h5 h1 t h2 h4 h3
  have h8 : p 4 7 := Classical.byContradiction (fun t => c1973 h h2 h6 h4 h3 h1 t)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c1111 h _x4 h6 h7 t h3 h1)
  have h10 : p 2 4 := Classical.byContradiction (fun t => c1587 h _x4 h6 h4 h3 h0 t)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c1063 h _x4 t h7 h4 h3 h1)
  exact c828 h _x2 h11 h9 _x27 h8 h10
theorem c7291 (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 0 7 := fun t => c7264 h t _x4 _x27
  have h5 : ¬ p 3 5 := fun t => c7284 h t _x4 _x27
  have h6 : ¬ p 2 6 := fun t => c7289 h t _x4 _x27
  have h7 : p 2 7 := Classical.byContradiction (fun t => c1925 h h4 _x4 h1 h3 h6 t)
  have h8 : ¬ p 0 2 := fun t => c7290 h t _x4 _x27
  have h9 : p 2 3 := Classical.byContradiction (fun t => c1519 h _x4 h8 t h5 h3 h0)
  have h10 : p 4 7 := Classical.byContradiction (fun t => c1909 h h4 h8 h6 h3 h1 t)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c1551 h _x4 h8 h6 t h5 h1)
  have h12 : ¬ p 1 5 := fun t => c2410 h h2 t _x27 h7 h9 h11
  have h13 : ¬ p 1 4 := fun t => c2338 h h2 t h10 h7 h9 h11
  exact c755 h _x4 h8 h6 h3 h12 h13
theorem c7292 (_x2 : ¬ p 0 2) (_x25 : p 4 7) (_x7 : ¬ p 0 7) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h1 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 3 7 := Classical.byContradiction (fun t => c1837 h _x7 _x2 _x17 h4 _x20 t)
  have h6 : p 0 3 := Classical.byContradiction (fun t => c1555 h t _x2 _x17 h1 h2 _x20)
  have h7 : ¬ p 0 1 := fun t => c1308 h h0 t h3 _x21 h5 _x25
  have h8 : p 1 4 := Classical.byContradiction (fun t => c691 h _x2 h7 t h2 h4 _x17)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c703 h _x2 h7 t h2 h1 _x17)
  exact c1260 h h0 h6 h5 _x27 h9 h8
theorem c7293 (_x11 : p 1 5) (_x18 : p 2 7) (_x2 : p 0 2) (_x25 : p 4 7) (_x21 : p 3 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h2 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 0 6 := fun t => c1484 h t h1 _x25 _x27 _x11 h3
  have h5 : ¬ p 1 2 := fun t => c848 h h1 _x2 t _x11 _x27 _x25
  have h6 : ¬ p 1 4 := fun t => c876 h h1 _x2 _x18 _x27 _x11 t
  have h7 : ¬ p 2 3 := fun t => c2410 h h3 _x11 _x27 _x18 t _x21
  exact c213 h h4 h0 h7 h5 h6 h2
theorem c7294 (_x10 : ¬ p 1 4) (_x11 : ¬ p 1 5) (_x18 : p 2 7) (_x3 : ¬ p 0 3) (_x25 : p 4 7) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h1 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h2 : p 0 6 := Classical.byContradiction (fun t => c1125 h t _x3 _x20 _x11 _x10 h1)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2145 h _x11 _x10 h1 _x17 t _x20)
  exact c1810 h h2 h0 _x25 _x18 h3 _x21
theorem c7295 (_x25 : p 4 7) (_x7 : ¬ p 0 7) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h1 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 0 2 := Classical.byContradiction (fun t => c7292 h t _x25 _x7 _x21 _x17 _x20 _x27)
  have h6 : ¬ p 0 3 := fun t => c5541 h t h5
  have h7 : p 2 7 := Classical.byContradiction (fun t => c1853 h _x7 h6 _x20 h4 _x17 t)
  have h8 : ¬ p 1 5 := fun t => c7293 h t h7 h5 _x25 _x21 _x27
  have h9 : p 1 4 := Classical.byContradiction (fun t => c7294 h t h8 h7 h6 _x25 _x21 _x17 _x20 _x27)
  have h10 : ¬ p 2 3 := fun t => c188 h h0 h5 t _x21 h3 h9
  have h11 : ¬ p 0 6 := fun t => c956 h t h5 h7 _x25 h9 h3
  have h12 : p 1 3 := Classical.byContradiction (fun t => c2097 h h8 t h10 _x17 h1 h2)
  have h13 : p 3 7 := Classical.byContradiction (fun t => c2035 h _x7 h11 h1 h2 _x20 t)
  exact c322 h h0 h5 h7 h13 h12 h9
theorem c7296 (_x7 : ¬ p 0 7) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 4 7 := fun t => c7295 h t _x7 _x21 _x17 _x20 _x27
  have h4 : p 0 2 := Classical.byContradiction (fun t => c1909 h _x7 t _x17 h2 h1 h3)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c1973 h _x7 t _x20 h2 h0 h3)
  exact c5541 h h5 h4
theorem c7297 (_x10 : p 1 4) (_x2 : p 0 2) (_x25 : ¬ p 4 7) (_x7 : p 0 7) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 3 7 := fun t => c1342 h _x7 h0 _x10 h2 _x21 t
  have h5 : ¬ p 2 3 := fun t => c188 h h0 _x2 t _x21 h2 _x10
  exact c2585 h _x17 h5 h4 _x25 h1 h3
theorem c7298 (_x11 : ¬ p 1 5) (_x2 : p 0 2) (_x25 : ¬ p 4 7) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : p 0 7 := Classical.byContradiction (fun t => c7296 h t _x21 _x17 _x20 _x27)
  have h4 : ¬ p 1 4 := fun t => c7297 h t _x2 _x25 h3 _x21 _x17 _x27
  have h5 : p 0 1 := Classical.byContradiction (fun t => c1079 h h2 t h4 h1 h0 _x20)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c2465 h _x11 h4 _x25 t _x17 h0)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c2145 h _x11 h4 h1 _x17 t _x20)
  exact c614 h h3 h5 h6 _x21 h8 h7
theorem c7299 (_x14 : p 2 3) (_x11 : p 1 5) (_x1 : p 0 1) (_x2 : p 0 2) (_x7 : p 0 7) (_x21 : p 3 6) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 2 4 := fun t => c162 h h0 _x1 h2 _x21 _x14 t
  have h4 : ¬ p 2 7 := fun t => c614 h _x7 _x1 h2 _x21 _x14 t
  have h5 : ¬ p 1 7 := fun t => c630 h _x7 _x2 _x14 _x21 h2 t
  have h6 : ¬ p 1 3 := fun t => c542 h _x7 _x2 _x14 t _x11 _x27
  exact c2233 h h5 h6 _x20 h1 h3 h4
theorem c7300 (_x2 : p 0 2) (_x25 : ¬ p 4 7) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c7296 h t _x21 _x17 _x20 _x27)
  have h1 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h6 : ¬ p 1 4 := fun t => c7297 h t _x2 _x25 h0 _x21 _x17 _x27
  have h7 : p 0 1 := Classical.byContradiction (fun t => c1079 h h5 t h6 h1 h4 _x20)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c7298 h t _x2 _x25 _x21 _x17 _x20 _x27)
  have h9 : ¬ p 2 3 := fun t => c7299 h t h8 h7 _x2 h0 _x21 _x20 _x27
  have h10 : p 1 2 := Classical.byContradiction (fun t => c2047 h h6 t h9 _x20 h4 h1)
  have h11 : p 3 7 := Classical.byContradiction (fun t => c2585 h _x17 h9 t _x25 h2 h4)
  exact c626 h h0 _x2 h10 h3 _x21 h11
theorem c7301 (_x10 : ¬ p 1 4) (_x25 : ¬ p 4 7) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c7300 h t _x25 _x21 _x17 _x20 _x27
  have h1 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 0 7 := Classical.byContradiction (fun t => c7296 h t _x21 _x17 _x20 _x27)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c1555 h t h0 _x17 h1 h2 _x20)
  have h6 : ¬ p 1 5 := fun t => c1402 h h3 h5 _x21 h4 t _x27
  have h7 : p 0 1 := Classical.byContradiction (fun t => c703 h h0 t h6 h2 h1 _x17)
  have h8 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h9 : p 2 7 := Classical.byContradiction (fun t => c2465 h h6 _x10 _x25 t _x17 h8)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c2145 h h6 _x10 h1 _x17 t _x20)
  exact c614 h h3 h7 h4 _x21 h10 h9
theorem c7302 (_x25 : ¬ p 4 7) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c7296 h t _x21 _x17 _x20 _x27)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h2 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 0 2 := fun t => c7300 h t _x25 _x21 _x17 _x20 _x27
  have h7 : p 0 3 := Classical.byContradiction (fun t => c1555 h t h6 _x17 h2 h3 _x20)
  have h8 : ¬ p 1 5 := fun t => c1402 h h0 h7 _x21 h4 t _x27
  have h9 : p 0 1 := Classical.byContradiction (fun t => c703 h h6 t h8 h3 h2 _x17)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c7301 h t _x25 _x21 _x17 _x20 _x27)
  have h11 : ¬ p 3 7 := fun t => c1342 h h0 h1 h10 h4 _x21 t
  have h12 : p 2 7 := Classical.byContradiction (fun t => c2635 h t _x17 h2 h3 _x20 h11)
  have h13 : p 2 3 := Classical.byContradiction (fun t => c2585 h _x17 t h11 _x25 h3 h5)
  exact c614 h h0 h9 h4 _x21 h13 h12
theorem c7303 (_x10 : p 1 4) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c7302 h t _x21 _x17 _x20 _x27)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c7296 h t _x21 _x17 _x20 _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h3 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 3 7 := fun t => c1342 h h1 h2 _x10 h5 _x21 t
  have h8 : ¬ p 0 3 := fun t => c1330 h h1 t _x21 h5 _x10 h0
  have h9 : p 2 7 := Classical.byContradiction (fun t => c2635 h t _x17 h3 h4 _x20 h7)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c1555 h h8 t _x17 h3 h4 _x20)
  have h11 : ¬ p 1 5 := fun t => c7293 h t h9 h10 h0 _x21 _x27
  have h12 : ¬ p 0 6 := fun t => c956 h t h10 h9 h0 _x10 h5
  have h13 : ¬ p 2 3 := fun t => c2338 h h5 _x10 h0 h9 t _x21
  have h14 : p 2 4 := Classical.byContradiction (fun t => c1585 h h12 h8 _x20 h4 t _x17)
  have h15 : p 2 5 := Classical.byContradiction (fun t => c1565 h h12 h8 h13 t h4 h3)
  have h16 : p 0 1 := Classical.byContradiction (fun t => c393 h h8 t h11 h6 _x17 h13)
  exact c806 h h1 h16 _x10 h14 h15 _x27
theorem c7304 (_x14 : ¬ p 2 3) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 4 := fun t => c7303 h t _x21 _x17 _x20 _x27
  have h1 : p 4 7 := Classical.byContradiction (fun t => c7302 h t _x21 _x17 _x20 _x27)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c7296 h t _x21 _x17 _x20 _x27)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h4 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h5 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : p 1 2 := Classical.byContradiction (fun t => c2047 h h0 t _x14 _x20 h7 h4)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c2145 h t h0 h4 _x17 _x14 _x20)
  have h10 : ¬ p 2 4 := fun t => c886 h h2 h3 t h8 h9 _x27
  have h11 : ¬ p 0 3 := fun t => c1402 h h2 t _x21 h6 h9 _x27
  have h12 : ¬ p 0 6 := fun t => c1484 h t h3 h1 _x27 h9 h6
  exact c1561 h h12 h11 _x14 h10 h5 h7
theorem c7305 (_x11 : p 1 5) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c7304 h t _x21 _x17 _x20 _x27)
  have h1 : ¬ p 1 4 := fun t => c7303 h t _x21 _x17 _x20 _x27
  have h2 : p 4 7 := Classical.byContradiction (fun t => c7302 h t _x21 _x17 _x20 _x27)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c7296 h t _x21 _x17 _x20 _x27)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h5 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h6 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h7 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h8 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h9 : ¬ p 0 3 := fun t => c1402 h h3 t _x21 h7 _x11 _x27
  have h10 : ¬ p 0 6 := fun t => c1484 h t h4 h2 _x27 _x11 h7
  have h11 : ¬ p 3 4 := fun t => c2556 h h7 _x11 _x27 h2 t _x21
  have h12 : ¬ p 2 7 := fun t => c2410 h h7 _x11 _x27 t h0 _x21
  have h13 : p 0 2 := Classical.byContradiction (fun t => c1555 h h9 t _x17 h5 h6 _x20)
  have h14 : p 1 2 := Classical.byContradiction (fun t => c221 h h10 h9 h11 h1 t _x17)
  have h15 : p 3 7 := Classical.byContradiction (fun t => c2639 h h12 _x17 h8 h6 h11 t)
  exact c626 h h3 h13 h14 h7 _x21 h15
theorem c7306 (_x3 : ¬ p 0 3) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c7305 h t _x21 _x17 _x20 _x27
  have h1 : p 2 3 := Classical.byContradiction (fun t => c7304 h t _x21 _x17 _x20 _x27)
  have h2 : ¬ p 1 4 := fun t => c7303 h t _x21 _x17 _x20 _x27
  have h3 : p 4 7 := Classical.byContradiction (fun t => c7302 h t _x21 _x17 _x20 _x27)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c7296 h t _x21 _x17 _x20 _x27)
  have h5 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h6 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h7 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h8 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h9 : p 0 2 := Classical.byContradiction (fun t => c1555 h _x3 t _x17 h5 h6 _x20)
  have h10 : ¬ p 2 7 := fun t => c7294 h h2 h0 t _x3 h3 _x21 _x17 _x20 _x27
  have h11 : ¬ p 1 7 := fun t => c630 h h4 h9 h1 _x21 h7 t
  exact c2453 h h11 h2 h6 h8 _x17 h10
theorem c7307 (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h1 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 4 7 := Classical.byContradiction (fun t => c7302 h t _x21 _x17 _x20 _x27)
  have h6 : ¬ p 1 4 := fun t => c7303 h t _x21 _x17 _x20 _x27
  have h7 : p 0 3 := Classical.byContradiction (fun t => c7306 h t _x21 _x17 _x20 _x27)
  have h8 : ¬ p 0 2 := fun t => c5541 h h7 t
  have h9 : ¬ p 1 7 := fun t => c1332 h h0 h7 _x21 h3 t h5
  have h10 : p 0 1 := Classical.byContradiction (fun t => c691 h h8 t h6 h2 h4 _x17)
  have h11 : p 3 7 := Classical.byContradiction (fun t => c2533 h h9 h6 h1 h4 _x20 t)
  exact c1308 h h0 h10 h3 _x21 h11 h5
theorem c7308 (_x3 : p 0 3) (_x10 : ¬ p 1 4) (_x25 : p 4 7) (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : ¬ p 3 6 := fun t => c7307 h t _x17 _x20 _x27
  have h2 : p 1 2 := Classical.byContradiction (fun t => c2079 h _x10 t _x17 h1 _x20 h0)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h4 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h7 : p 0 1 := Classical.byContradiction (fun t => c691 h h6 t _x10 h0 h5 _x17)
  have h8 : ¬ p 2 5 := fun t => c800 h h3 h7 h2 t _x27 _x25
  have h9 : p 1 3 := Classical.byContradiction (fun t => c2111 h _x10 t _x20 h8 _x17 h4)
  have h10 : ¬ p 1 5 := fun t => c1232 h h3 _x3 h9 t _x27 _x25
  have h11 : ¬ p 2 7 := fun t => c328 h h3 _x3 h9 h2 t _x25
  have h12 : p 1 7 := Classical.byContradiction (fun t => c2401 h t h10 _x20 h1 _x17 h11)
  have h13 : p 2 4 := Classical.byContradiction (fun t => c2131 h h10 _x10 t _x17 h1 _x20)
  have h14 : p 0 5 := Classical.byContradiction (fun t => c753 h t h6 _x17 h4 _x10 h10)
  exact c888 h h14 h3 h13 h2 h12 _x27
theorem c7309 (_x10 : ¬ p 1 4) (_x25 : p 4 7) (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c7307 h t _x17 _x20 _x27
  have h1 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h2 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 1 2 := Classical.byContradiction (fun t => c2079 h _x10 t _x17 h0 _x20 h3)
  have h6 : ¬ p 0 3 := fun t => c7308 h t _x10 _x25 _x17 _x20 _x27
  have h7 : p 0 2 := Classical.byContradiction (fun t => c1555 h h6 t _x17 h2 h3 _x20)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c1079 h h6 t _x10 h2 h4 _x20)
  have h9 : ¬ p 1 5 := fun t => c848 h h1 h7 h5 t _x27 _x25
  have h10 : p 0 5 := Classical.byContradiction (fun t => c1137 h t h6 h0 h2 _x10 h9)
  have h11 : p 2 4 := Classical.byContradiction (fun t => c2131 h h9 _x10 t _x17 h0 _x20)
  exact c796 h h10 h8 h5 h11 _x25 _x27
theorem c7310 (_x8 : p 1 2) (_x11 : ¬ p 1 5) (_x1 : p 0 1) (_x2 : p 0 2) (_x3 : ¬ p 0 3) (_x10 : p 1 4) (_x25 : p 4 7) (_x21 : ¬ p 3 6) (_x17 : ¬ p 2 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 5 := fun t => c816 h _x2 _x1 _x10 _x25 _x27 t
  have h1 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h2 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 0 5 := fun t => c844 h t _x2 _x8 _x10 _x25 _x27
  have h6 : p 2 3 := Classical.byContradiction (fun t => c1569 h h5 _x3 t _x17 h2 h3)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c1579 h h5 _x3 t h2 _x17 h0)
  have h8 : ¬ p 3 7 := fun t => c276 h _x2 _x1 _x10 _x25 t h6
  have h9 : ¬ p 0 6 := fun t => c240 h t h1 h7 h6 _x8 h4
  have h10 : ¬ p 1 7 := fun t => c288 h _x2 _x1 t _x25 h7 h6
  exact c1415 h h9 h5 _x11 h10 h8 _x21
theorem c7311 (_x11 : ¬ p 1 5) (_x1 : p 0 1) (_x3 : ¬ p 0 3) (_x25 : p 4 7) (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c7309 h t _x25 _x17 _x20 _x27)
  have h1 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 0 2 := Classical.byContradiction (fun t => c1555 h _x3 t _x17 h1 h2 _x20)
  have h4 : ¬ p 2 5 := fun t => c816 h h3 _x1 h0 _x25 _x27 t
  have h5 : ¬ p 3 6 := fun t => c7307 h t _x17 _x20 _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h7 : ¬ p 1 2 := fun t => c7310 h t _x11 _x1 h3 _x3 h0 _x25 h5 _x17 _x27
  have h8 : p 1 3 := Classical.byContradiction (fun t => c2071 h t h7 h4 h2 h1 h5)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c461 h t _x3 _x20 _x11 h7 _x17)
  have h10 : p 3 4 := Classical.byContradiction (fun t => c2077 h _x11 h7 _x17 h5 t h2)
  have h11 : p 2 4 := Classical.byContradiction (fun t => c2061 h _x11 h7 t h1 h5 _x20)
  exact c194 h h9 h3 h11 h10 h8 h6
theorem c7312 (_x1 : p 0 1) (_x3 : ¬ p 0 3) (_x25 : p 4 7) (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : p 0 2 := Classical.byContradiction (fun t => c1555 h _x3 t _x17 h0 h1 _x20)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c7311 h t _x1 _x3 _x25 _x17 _x20 _x27)
  have h6 : ¬ p 0 6 := fun t => c1484 h t h3 _x25 _x27 h5 h4
  have h7 : ¬ p 2 4 := fun t => c828 h h2 _x1 h5 _x27 _x25 t
  exact c1585 h h6 _x3 _x20 h1 h7 _x17
theorem c7313 (_x3 : ¬ p 0 3) (_x25 : p 4 7) (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c7307 h t _x17 _x20 _x27
  have h1 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h2 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 0 2 := Classical.byContradiction (fun t => c1555 h _x3 t _x17 h2 h3 _x20)
  have h6 : ¬ p 0 1 := fun t => c7312 h t _x3 _x25 _x17 _x20 _x27
  have h7 : p 1 2 := Classical.byContradiction (fun t => c371 h _x3 h6 t _x17 h4 _x20)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c1087 h _x3 h6 t h3 h2 h0)
  exact c848 h h1 h5 h7 h8 _x27 _x25
theorem c7314 (_x1 : ¬ p 0 1) (_x25 : p 4 7) (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c7313 h t _x25 _x17 _x20 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : ¬ p 3 6 := fun t => c7307 h t _x17 _x20 _x27
  have h3 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 1 5 := Classical.byContradiction (fun t => c391 h h1 _x1 t _x20 h2 _x17)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c379 h h1 _x1 t _x20 h4 _x17)
  exact c1232 h h3 h0 h6 h5 _x27 _x25
theorem c7315 (_x11 : p 1 5) (_x25 : p 4 7) (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c7314 h t _x25 _x17 _x20 _x27)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c7313 h t _x25 _x17 _x20 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : p 1 4 := Classical.byContradiction (fun t => c7309 h t _x25 _x17 _x20 _x27)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h5 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h6 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h7 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h8 : ¬ p 3 7 := fun t => c1260 h h4 h1 t _x27 _x11 h3
  have h9 : ¬ p 0 6 := fun t => c1484 h t h4 _x25 _x27 _x11 h7
  have h10 : p 2 7 := Classical.byContradiction (fun t => c2635 h t _x17 h5 h6 _x20 h8)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c1517 h h9 h2 t _x20 h6 h5)
  exact c274 h h1 h0 h3 _x25 h10 h11
theorem c7316 (_x6 : ¬ p 0 6) (_x11 : ¬ p 1 5) (_x1 : p 0 1) (_x3 : p 0 3) (_x25 : p 4 7) (_x21 : ¬ p 3 6) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c1529 h _x6 h0 t h2 _x20 _x21)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c725 h _x6 h0 t _x11 h2 h1)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c1517 h _x6 h0 t _x20 h2 h1)
  have h6 : ¬ p 1 7 := fun t => c286 h _x3 _x1 t _x25 h3 h5
  have h7 : ¬ p 3 7 := fun t => c248 h _x3 _x1 h4 h3 _x25 t
  exact c2545 h h6 _x11 h2 h1 _x21 h7
theorem c7317 (_x25 : p 4 7) (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c7307 h t _x17 _x20 _x27
  have h1 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c7309 h t _x25 _x17 _x20 _x27)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c7313 h t _x25 _x17 _x20 _x27)
  have h6 : ¬ p 0 2 := fun t => c5541 h h5 t
  have h7 : p 0 1 := Classical.byContradiction (fun t => c7314 h t _x25 _x17 _x20 _x27)
  have h8 : ¬ p 1 5 := fun t => c7315 h t _x25 _x17 _x20 _x27
  have h9 : p 0 6 := Classical.byContradiction (fun t => c7316 h t h8 h7 h5 _x25 h0 _x20 _x27)
  have h10 : ¬ p 3 7 := fun t => c1340 h h9 h5 t _x25 h4 h3
  have h11 : ¬ p 0 5 := fun t => c1500 h h9 t _x27 _x25 h4 h3
  have h12 : p 2 7 := Classical.byContradiction (fun t => c2635 h t _x17 h1 h2 _x20 h10)
  have h13 : p 2 3 := Classical.byContradiction (fun t => c1521 h h11 h6 t h0 h1 h2)
  exact c274 h h5 h7 h4 _x25 h12 h13
theorem c7318 (_x14 : ¬ p 2 3) (_x11 : ¬ p 1 5) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c7307 h t _x17 _x20 _x27
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : ¬ p 4 7 := fun t => c7317 h t _x17 _x20 _x27
  have h3 : p 2 7 := Classical.byContradiction (fun t => c2631 h t _x17 h0 _x20 h1 h2)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h5 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 1 2 := Classical.byContradiction (fun t => c2049 h _x11 t _x14 h0 h5 h1)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c2145 h _x11 t h5 _x17 _x14 _x20)
  have h9 : p 3 7 := Classical.byContradiction (fun t => c2585 h _x17 _x14 t h2 h1 h6)
  exact c348 h h4 _x3 h9 h3 h7 h8
theorem c7319 (_x11 : ¬ p 1 5) (_x1 : p 0 1) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c7307 h t _x17 _x20 _x27
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : ¬ p 4 7 := fun t => c7317 h t _x17 _x20 _x27
  have h3 : p 2 7 := Classical.byContradiction (fun t => c2631 h t _x17 h0 _x20 h1 h2)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h5 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h6 : p 1 7 := Classical.byContradiction (fun t => c2541 h t _x11 _x20 h0 h5 h2)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c7318 h t _x11 _x3 _x17 _x20 _x27)
  have h8 : ¬ p 1 4 := fun t => c340 h h4 _x3 h7 h3 h6 t
  have h9 : ¬ p 3 4 := fun t => c278 h h4 _x1 h6 h3 h7 t
  have h10 : ¬ p 2 5 := fun t => c526 h _x3 _x1 h6 _x27 t h7
  exact c2139 h _x11 h8 h9 h0 _x17 h10
theorem c7320 (_x1 : p 0 1) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 3 6 := fun t => c7307 h t _x17 _x20 _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : ¬ p 4 7 := fun t => c7317 h t _x17 _x20 _x27
  have h4 : p 2 7 := Classical.byContradiction (fun t => c2631 h t _x17 h1 _x20 h2 h3)
  have h5 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : p 1 5 := Classical.byContradiction (fun t => c7319 h t _x1 _x3 _x17 _x20 _x27)
  have h9 : ¬ p 2 3 := fun t => c514 h _x3 _x1 h8 _x27 h4 t
  have h10 : p 3 7 := Classical.byContradiction (fun t => c2585 h _x17 h9 t h3 h2 h7)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c1517 h t h0 h9 _x20 h2 h5)
  exact c1412 h h11 _x3 h10 _x27 h8 h6
theorem c7321 (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c7307 h t _x17 _x20 _x27
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : ¬ p 4 7 := fun t => c7317 h t _x17 _x20 _x27
  have h3 : p 2 7 := Classical.byContradiction (fun t => c2631 h t _x17 h0 _x20 h1 h2)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h5 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h8 : ¬ p 0 1 := fun t => c7320 h t _x3 _x17 _x20 _x27
  have h9 : p 1 4 := Classical.byContradiction (fun t => c691 h h7 h8 t h1 h6 _x17)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c391 h h7 h8 t _x20 h0 _x17)
  have h11 : p 1 7 := Classical.byContradiction (fun t => c935 h h7 h8 t h2 h5 _x17)
  have h12 : ¬ p 2 3 := fun t => c340 h h4 _x3 t h3 h11 h9
  have h13 : ¬ p 3 7 := fun t => c1260 h h4 _x3 t _x27 h10 h9
  exact c2585 h _x17 h12 h13 h2 h1 h6
theorem c7322 (_x11 : p 1 5) (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : ¬ p 0 3 := fun t => c7321 h t _x17 _x20 _x27
  have h3 : p 0 2 := Classical.byContradiction (fun t => c1555 h h2 t _x17 h0 h1 _x20)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 4 7 := fun t => c7317 h t _x17 _x20 _x27
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1973 h t h2 _x20 h4 h0 h5)
  have h7 : ¬ p 3 6 := fun t => c7307 h t _x17 _x20 _x27
  have h8 : p 2 7 := Classical.byContradiction (fun t => c2631 h t _x17 h7 _x20 h1 h5)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h11 : ¬ p 1 4 := fun t => c876 h h9 h3 h8 _x27 _x11 t
  have h12 : ¬ p 0 6 := fun t => c1028 h t h3 h8 _x27 _x11 h10
  have h13 : p 1 2 := Classical.byContradiction (fun t => c2079 h h11 t _x17 h7 _x20 h1)
  have h14 : p 2 4 := Classical.byContradiction (fun t => c1585 h h12 h2 _x20 h1 t _x17)
  exact c886 h h6 h9 h14 h13 _x11 _x27
theorem c7323 (_x10 : ¬ p 1 4) (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c7322 h t _x17 _x20 _x27
  have h1 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 4 7 := fun t => c7317 h t _x17 _x20 _x27
  have h4 : ¬ p 0 3 := fun t => c7321 h t _x17 _x20 _x27
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1973 h t h4 _x20 h2 h1 h3)
  have h6 : ¬ p 3 6 := fun t => c7307 h t _x17 _x20 _x27
  have h7 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h8 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c2079 h _x10 t _x17 h6 _x20 h7)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c2145 h h0 _x10 h1 _x17 t _x20)
  have h11 : p 3 7 := Classical.byContradiction (fun t => c2537 h h0 _x10 h3 t h6 h2)
  have h12 : p 0 6 := Classical.byContradiction (fun t => c1125 h t h4 _x20 h0 _x10 h1)
  exact c662 h h5 h12 h8 h9 h10 h11
theorem c7324 (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h1 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : ¬ p 3 6 := fun t => c7307 h t _x17 _x20 _x27
  have h4 : ¬ p 4 7 := fun t => c7317 h t _x17 _x20 _x27
  have h5 : p 2 7 := Classical.byContradiction (fun t => c2631 h t _x17 h3 _x20 h2 h4)
  have h6 : ¬ p 0 3 := fun t => c7321 h t _x17 _x20 _x27
  have h7 : p 0 2 := Classical.byContradiction (fun t => c1555 h h6 t _x17 h1 h2 _x20)
  have h8 : ¬ p 1 5 := fun t => c7322 h t _x17 _x20 _x27
  have h9 : p 0 1 := Classical.byContradiction (fun t => c1087 h h6 t h8 h2 h1 h3)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c2541 h t h8 _x20 h3 h1 h4)
  have h11 : p 1 4 := Classical.byContradiction (fun t => c7323 h t _x17 _x20 _x27)
  have h12 : ¬ p 2 5 := fun t => c868 h h0 h7 t _x27 h10 h11
  have h13 : p 3 7 := Classical.byContradiction (fun t => c2615 h _x17 h12 _x20 t h4 h1)
  have h14 : ¬ p 3 4 := fun t => c272 h h7 h9 h11 t h13 h5
  have h15 : ¬ p 1 3 := fun t => c322 h h0 h7 h5 h13 t h11
  exact c2107 h h8 h15 h14 h1 _x17 h12
theorem c7325 (_x25 : ¬ p 4 7) (_x10 : p 1 4) (_x1 : p 0 1) (_x21 : ¬ p 3 6) (_x3 : ¬ p 0 3) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c7324 h t _x20 _x27)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h2 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1973 h t _x3 _x20 h4 h2 _x25)
  have h6 : ¬ p 2 5 := fun t => c994 h h5 _x1 h3 h0 t _x27
  have h7 : ¬ p 2 7 := fun t => c958 h h5 h1 _x10 h3 h0 t
  exact c2613 h h7 h6 _x20 _x21 h2 _x25
theorem c7326 (_x10 : p 1 4) (_x1 : p 0 1) (_x21 : ¬ p 3 6) (_x3 : ¬ p 0 3) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c7324 h t _x20 _x27)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h2 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 4 7 := Classical.byContradiction (fun t => c7325 h t _x10 _x1 _x21 _x3 _x20 _x27)
  have h7 : ¬ p 2 5 := fun t => c2468 h h4 _x10 h6 _x27 t h0
  have h8 : ¬ p 2 7 := fun t => c924 h h1 _x1 h4 h0 t h6
  have h9 : p 0 2 := Classical.byContradiction (fun t => c1543 h _x3 t h7 h3 h2 _x21)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1861 h t _x3 _x21 h5 h7 h8)
  exact c946 h h10 h9 h0 h4 _x10 h6
theorem c7327 (_x25 : p 4 7) (_x21 : ¬ p 3 6) (_x11 : ¬ p 1 5) (_x3 : ¬ p 0 3) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7324 h t _x20 _x27)
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h4 : p 0 1 := Classical.byContradiction (fun t => c1087 h _x3 t _x11 h2 h3 _x21)
  have h5 : ¬ p 1 4 := fun t => c7326 h t h4 _x21 _x3 _x20 _x27
  have h6 : p 0 5 := Classical.byContradiction (fun t => c1137 h t _x3 _x21 h3 h5 _x11)
  have h7 : ¬ p 2 7 := fun t => c996 h h6 h4 h0 h1 t _x27
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1125 h t _x3 _x20 _x11 h5 h3)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h10 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h11 : ¬ p 2 4 := fun t => c1956 h h8 h6 _x27 _x25 t h1
  have h12 : ¬ p 2 5 := fun t => c1940 h h8 h9 _x25 _x27 t h1
  have h13 : p 1 3 := Classical.byContradiction (fun t => c2121 h _x11 t _x21 h3 h11 h12)
  have h14 : p 3 7 := Classical.byContradiction (fun t => c2605 h h7 h11 h3 h10 _x20 t)
  exact c6165 h h13 h11 _x25 h4 h14 _x3 h9 h3 _x27
theorem c7328 (_x21 : ¬ p 3 6) (_x11 : ¬ p 1 5) (_x3 : ¬ p 0 3) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c7324 h t _x20 _x27)
  have h1 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 0 1 := Classical.byContradiction (fun t => c1087 h _x3 t _x11 h2 h1 _x21)
  have h6 : ¬ p 1 4 := fun t => c7326 h t h5 _x21 _x3 _x20 _x27
  have h7 : p 0 5 := Classical.byContradiction (fun t => c1137 h t _x3 _x21 h1 h6 _x11)
  have h8 : ¬ p 2 7 := fun t => c996 h h7 h5 h3 h0 t _x27
  have h9 : ¬ p 4 7 := fun t => c7327 h t _x21 _x11 _x3 _x20 _x27
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1973 h t _x3 _x20 h4 h1 h9)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c2613 h h8 t _x20 _x21 h1 h9)
  exact c994 h h10 h5 h3 h0 h11 _x27
theorem c7329 (_x18 : ¬ p 2 7) (_x25 : ¬ p 4 7) (_x11 : ¬ p 1 5) (_x3 : ¬ p 0 3) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1973 h t _x3 _x20 h1 h0 _x25)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c7328 h t _x11 _x3 _x20 _x27)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h5 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c1675 h _x3 t _x18 _x25 h5 _x20)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c2573 h _x18 t _x20 h1 h0 _x25)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c2443 h _x11 t _x18 _x25 h0 h1)
  have h10 : ¬ p 3 7 := fun t => c626 h h2 h7 h9 h6 h3 t
  have h11 : ¬ p 1 4 := fun t => c188 h h4 h7 h8 h3 h6 t
  have h12 : ¬ p 1 7 := fun t => c630 h h2 h7 h8 h3 h6 t
  exact c2533 h h12 h11 h0 h1 _x20 h10
theorem c7330 (_x25 : ¬ p 4 7) (_x11 : ¬ p 1 5) (_x3 : ¬ p 0 3) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c7328 h t _x11 _x3 _x20 _x27)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7324 h t _x20 _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h3 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1973 h t _x3 _x20 h5 h3 _x25)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c7329 h t _x25 _x11 _x3 _x20 _x27)
  have h8 : ¬ p 3 4 := fun t => c1802 h h6 h2 t h0 h1 h7
  have h9 : ¬ p 1 4 := fun t => c958 h h6 h2 t h4 h1 h7
  have h10 : p 0 1 := Classical.byContradiction (fun t => c1091 h _x3 t _x11 h5 h3 h8)
  have h11 : ¬ p 2 3 := fun t => c614 h h6 h10 h4 h0 t h7
  have h12 : ¬ p 2 5 := fun t => c994 h h6 h10 h4 h1 t _x27
  have h13 : ¬ p 1 3 := fun t => c606 h h6 h10 t h0 h1 h7
  exact c2095 h h9 h13 h11 h12 h5 h3
theorem c7331 (_x18 : p 2 7) (_x11 : ¬ p 1 5) (_x3 : ¬ p 0 3) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c7330 h t _x11 _x3 _x20 _x27)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c7328 h t _x11 _x3 _x20 _x27)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c7324 h t _x20 _x27)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h4 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 0 1 := fun t => c924 h h3 t h5 h2 _x18 h0
  have h8 : p 1 4 := Classical.byContradiction (fun t => c1079 h _x3 h7 t h4 h6 _x20)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c1091 h _x3 h7 _x11 h6 h4 t)
  have h10 : ¬ p 0 7 := fun t => c958 h t h3 h8 h5 h2 _x18
  have h11 : ¬ p 2 5 := fun t => c2468 h h5 h8 h0 _x27 t h2
  have h12 : ¬ p 1 2 := fun t => c2302 h h5 t _x18 h0 h9 h1
  have h13 : ¬ p 3 7 := fun t => c2332 h h5 h8 h9 t _x18 h2
  exact c485 h h10 h7 h12 h11 _x20 h13
theorem c7332 (_x7 : ¬ p 0 7) (_x16 : ¬ p 2 5) (_x11 : ¬ p 1 5) (_x3 : ¬ p 0 3) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c7331 h t _x11 _x3 _x20 _x27
  have h1 : p 3 6 := Classical.byContradiction (fun t => c7328 h t _x11 _x3 _x20 _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h3 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : p 1 2 := Classical.byContradiction (fun t => c581 h _x7 _x3 _x20 _x11 t h0)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c1705 h _x7 _x3 _x20 h4 t h0)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c569 h _x7 _x3 t _x11 _x16 h0)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1963 h _x7 t h3 h4 _x16 h0)
  exact c234 h h8 h2 h6 h5 h7 h1
theorem c7333 (_x10 : p 1 4) (_x11 : ¬ p 1 5) (_x3 : ¬ p 0 3) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c7331 h t _x11 _x3 _x20 _x27
  have h1 : p 4 7 := Classical.byContradiction (fun t => c7330 h t _x11 _x3 _x20 _x27)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c7324 h t _x20 _x27)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h4 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 2 5 := fun t => c2468 h h5 _x10 h1 _x27 t h2
  have h8 : p 0 7 := Classical.byContradiction (fun t => c7332 h t h7 _x11 _x3 _x20 _x27)
  have h9 : ¬ p 0 2 := fun t => c946 h h8 t h2 h5 _x10 h1
  have h10 : p 2 4 := Classical.byContradiction (fun t => c1535 h _x3 h9 t h4 h6 _x20)
  have h11 : p 1 7 := Classical.byContradiction (fun t => c559 h _x3 h9 h0 t _x11 _x20)
  exact c962 h h8 h3 h10 h2 h5 h11
theorem c7334 (_x11 : ¬ p 1 5) (_x3 : ¬ p 0 3) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c7324 h t _x20 _x27)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h2 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 3 6 := Classical.byContradiction (fun t => c7328 h t _x11 _x3 _x20 _x27)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c7330 h t _x11 _x3 _x20 _x27)
  have h8 : ¬ p 2 7 := fun t => c7331 h t _x11 _x3 _x20 _x27
  have h9 : ¬ p 1 4 := fun t => c7333 h t _x11 _x3 _x20 _x27
  have h10 : p 0 6 := Classical.byContradiction (fun t => c1125 h t _x3 _x20 _x11 h9 h2)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c1079 h _x3 t h9 h2 h5 _x20)
  have h12 : ¬ p 2 5 := fun t => c1940 h h10 h1 h7 _x27 t h0
  have h13 : ¬ p 3 7 := fun t => c1308 h h1 h11 h4 h6 t h7
  have h14 : p 1 7 := Classical.byContradiction (fun t => c2461 h t h9 h2 h5 h12 h8)
  have h15 : p 3 4 := Classical.byContradiction (fun t => c2623 h h8 h12 h5 h2 t h13)
  have h16 : p 1 2 := Classical.byContradiction (fun t => c2199 h h9 t h8 h13 _x20 h3)
  exact c2290 h h14 h16 h0 h6 h15 h7
theorem c7335 (_x25 : p 4 7) (_x3 : ¬ p 0 3) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c7334 h t _x3 _x20 _x27)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7324 h t _x20 _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h3 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 0 6 := fun t => c1484 h t h2 _x25 _x27 h0 h5
  have h8 : ¬ p 2 4 := fun t => c2484 h h5 h0 _x27 _x25 t h1
  have h9 : p 2 3 := Classical.byContradiction (fun t => c1561 h h7 _x3 t h8 h4 h6)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c1535 h _x3 t h8 h3 h6 _x20)
  have h11 : ¬ p 3 7 := fun t => c2412 h h5 h0 _x27 t h9 h1
  have h12 : ¬ p 0 7 := fun t => c1018 h t h10 h1 h5 h0 _x27
  exact c2035 h h12 h7 h3 h4 _x20 h11
theorem c7336 (_x3 : ¬ p 0 3) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c7324 h t _x20 _x27)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h2 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 1 5 := Classical.byContradiction (fun t => c7334 h t _x3 _x20 _x27)
  have h7 : ¬ p 4 7 := fun t => c7335 h t _x3 _x20 _x27
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1973 h t _x3 _x20 h5 h2 h7)
  have h9 : ¬ p 0 2 := fun t => c1018 h h8 t h0 h4 h6 _x27
  have h10 : p 2 7 := Classical.byContradiction (fun t => c1675 h _x3 h9 t h7 h3 _x20)
  have h11 : p 2 4 := Classical.byContradiction (fun t => c1535 h _x3 h9 t h2 h5 _x20)
  have h12 : ¬ p 0 5 := fun t => c1030 h h8 t h6 h4 h0 h10
  have h13 : ¬ p 1 7 := fun t => c962 h h8 h1 h11 h0 h4 t
  have h14 : ¬ p 0 1 := fun t => c826 h h1 t h6 _x27 h10 h11
  exact c1459 h h12 h14 h13 h7 h2 h5
theorem c7337 (_x15 : p 2 4) (_x7 : p 0 7) (_x25 : ¬ p 4 7) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c7336 h t _x20 _x27)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7324 h t _x20 _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h3 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 1 7 := fun t => c962 h _x7 h2 _x15 h1 h4 t
  have h7 : ¬ p 1 3 := fun t => c212 h h2 h0 t h4 h1 _x15
  exact c2501 h h6 h7 _x20 h5 h3 _x25
theorem c7338 (_x7 : p 0 7) (_x25 : ¬ p 4 7) (_x11 : p 1 5) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c7336 h t _x20 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : p 2 6 := Classical.byContradiction (fun t => c7324 h t _x20 _x27)
  have h3 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 3 6 := fun t => c1402 h _x7 h0 t h5 _x11 _x27
  have h8 : ¬ p 2 4 := fun t => c7337 h t _x7 _x25 _x20 _x27
  have h9 : p 0 6 := Classical.byContradiction (fun t => c1529 h t h1 h8 h4 _x20 h7)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c1533 h t h1 h8 h3 h7 _x20)
  have h11 : ¬ p 3 7 := fun t => c1412 h h9 h0 t _x27 _x11 h5
  have h12 : ¬ p 2 7 := fun t => c1030 h _x7 h10 _x11 h5 h2 t
  exact c2605 h h12 h8 h3 h6 _x20 h11
theorem c7339 (_x25 : ¬ p 4 7) (_x11 : p 1 5) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c7336 h t _x20 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : p 2 6 := Classical.byContradiction (fun t => c7324 h t _x20 _x27)
  have h3 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 0 7 := fun t => c7338 h t _x25 _x11 _x20 _x27
  have h8 : p 2 5 := Classical.byContradiction (fun t => c1901 h h7 h1 t h6 h3 _x25)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c1637 h h7 h1 t _x20 h4 _x25)
  have h10 : ¬ p 3 7 := fun t => c2412 h h5 _x11 _x27 t h9 h2
  have h11 : ¬ p 0 6 := fun t => c458 h t h0 h9 h8 _x11 h5
  exact c2035 h h7 h11 h3 h4 _x20 h10
theorem c7340 (_x11 : p 1 5) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c7336 h t _x20 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : p 2 6 := Classical.byContradiction (fun t => c7324 h t _x20 _x27)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h4 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h5 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : p 4 7 := Classical.byContradiction (fun t => c7339 h t _x11 _x20 _x27)
  have h9 : ¬ p 0 6 := fun t => c1484 h t h3 h8 _x27 _x11 h6
  have h10 : ¬ p 1 3 := fun t => c1232 h h3 h0 t _x11 _x27 h8
  have h11 : ¬ p 2 4 := fun t => c2484 h h6 _x11 _x27 h8 t h2
  have h12 : p 3 4 := Classical.byContradiction (fun t => c1525 h h9 h1 h11 t _x20 h7)
  have h13 : p 0 1 := Classical.byContradiction (fun t => c1061 h h9 t h10 _x20 h5 h4)
  have h14 : p 1 2 := Classical.byContradiction (fun t => c409 h h9 h1 t h10 _x20 h7)
  have h15 : p 3 6 := Classical.byContradiction (fun t => c1529 h h9 h1 h11 h5 _x20 t)
  exact c130 h h3 h13 h14 h2 h15 h12
theorem c7341 (_x6 : ¬ p 0 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c7340 h t _x20 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c7336 h t _x20 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7324 h t _x20 _x27)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h5 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h6 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h7 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c1517 h _x6 h2 t _x20 h6 h5)
  have h9 : ¬ p 1 4 := fun t => c220 h h4 h1 h8 h3 h7 t
  have h10 : ¬ p 2 5 := fun t => c1688 h h4 h1 h8 t _x27 _x25
  exact c741 h _x6 h2 h10 h0 h9 h5
theorem c7342 (_x14 : p 2 3) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c7324 h t _x20 _x27)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c7341 h t _x25 _x20 _x27)
  have h3 : ¬ p 2 5 := fun t => c1940 h h2 h1 _x25 _x27 t h0
  have h4 : p 0 3 := Classical.byContradiction (fun t => c7336 h t _x20 _x27)
  have h5 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h6 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h7 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h8 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h9 : ¬ p 1 4 := fun t => c220 h h1 h4 _x14 h0 h7 t
  have h10 : ¬ p 3 7 := fun t => c1812 h h2 h1 _x25 t _x14 h0
  have h11 : p 0 1 := Classical.byContradiction (fun t => c695 h h5 t h9 h6 h8 h3)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c2533 h t h9 h6 h8 _x20 h10)
  have h13 : ¬ p 2 7 := fun t => c924 h h1 h11 h7 h0 t _x25
  have h14 : ¬ p 2 4 := fun t => c934 h h2 h11 h12 _x25 t h0
  exact c2605 h h13 h14 h6 h8 _x20 h10
theorem c7343 (_x10 : ¬ p 1 4) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c7342 h t _x25 _x20 _x27
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7324 h t _x20 _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c7341 h t _x25 _x20 _x27)
  have h4 : ¬ p 2 5 := fun t => c1940 h h3 h2 _x25 _x27 t h1
  have h5 : ¬ p 1 5 := fun t => c7340 h t _x20 _x27
  have h6 : p 0 3 := Classical.byContradiction (fun t => c7336 h t _x20 _x27)
  have h7 : ¬ p 0 2 := fun t => c5541 h h6 t
  have h8 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h9 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h10 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h11 : p 1 2 := Classical.byContradiction (fun t => c2047 h _x10 t h0 _x20 h10 h8)
  have h12 : p 0 1 := Classical.byContradiction (fun t => c695 h h7 t _x10 h8 h10 h4)
  have h13 : p 3 6 := Classical.byContradiction (fun t => c2147 h h5 _x10 h8 t h0 h4)
  have h14 : ¬ p 2 7 := fun t => c972 h h3 h2 _x25 t h11 h9
  have h15 : ¬ p 3 7 := fun t => c1308 h h2 h12 h9 h13 t _x25
  have h16 : ¬ p 2 4 := fun t => c226 h h2 h6 h13 h9 h11 t
  exact c2605 h h14 h16 h8 h10 _x20 h15
theorem c7344 (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c7340 h t _x20 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c7336 h t _x20 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h4 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h5 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c7341 h t _x25 _x20 _x27)
  have h8 : ¬ p 2 3 := fun t => c7342 h t _x25 _x20 _x27
  have h9 : p 1 4 := Classical.byContradiction (fun t => c7343 h t _x25 _x20 _x27)
  have h10 : ¬ p 0 5 := fun t => c1500 h h7 t _x27 _x25 h9 h6
  have h11 : ¬ p 3 7 := fun t => c1340 h h7 h1 t _x25 h9 h6
  have h12 : p 1 7 := Classical.byContradiction (fun t => c547 h h10 h2 h8 h11 t h0)
  have h13 : p 3 6 := Classical.byContradiction (fun t => c1521 h h10 h2 h8 t h4 h5)
  exact c1332 h h3 h1 h13 h6 h12 _x25
theorem c7345 (_x14 : ¬ p 2 3) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c7344 h t _x20 _x27
  have h1 : ¬ p 1 5 := fun t => c7340 h t _x20 _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c7336 h t _x20 _x27)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 2 6 := Classical.byContradiction (fun t => c7324 h t _x20 _x27)
  have h5 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h6 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h7 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h8 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1637 h t h3 _x14 _x20 h6 h0)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c2573 h t _x14 _x20 h8 h5 h0)
  have h11 : ¬ p 2 4 := fun t => c7337 h t h9 h0 _x20 _x27
  have h12 : ¬ p 1 3 := fun t => c646 h h9 h2 t h7 h4 h10
  exact c2091 h h1 h12 _x14 h11 h5 h8
theorem c7346 (_x18 : p 2 7) (_x1 : p 0 1) (_x6 : p 0 6) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c7324 h t _x20 _x27)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c7336 h t _x20 _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c7345 h t _x20 _x27)
  have h5 : ¬ p 1 4 := fun t => c220 h h2 h1 h4 h0 h3 t
  have h6 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : ¬ p 1 7 := fun t => c652 h _x6 h1 h4 _x18 t h3
  have h9 : ¬ p 3 7 := fun t => c612 h h1 _x1 h3 h0 _x18 t
  exact c2533 h h8 h5 h6 h7 _x20 h9
theorem c7347 (_x15 : ¬ p 2 4) (_x6 : p 0 6) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c7345 h t _x20 _x27)
  have h1 : ¬ p 4 7 := fun t => c7344 h t _x20 _x27
  have h2 : ¬ p 1 5 := fun t => c7340 h t _x20 _x27
  have h3 : p 0 3 := Classical.byContradiction (fun t => c7336 h t _x20 _x27)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : p 2 6 := Classical.byContradiction (fun t => c7324 h t _x20 _x27)
  have h6 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : p 0 1 := Classical.byContradiction (fun t => c707 h h4 t h2 h7 h6 _x15)
  have h9 : ¬ p 2 7 := fun t => c7346 h t h8 _x6 _x20 _x27
  have h10 : p 3 7 := Classical.byContradiction (fun t => c2605 h h9 _x15 h6 h7 _x20 t)
  have h11 : p 0 5 := Classical.byContradiction (fun t => c1915 h t h4 h9 h1 h6 h7)
  exact c1884 h _x6 h11 _x27 h10 h0 h5
theorem c7348 (_x6 : p 0 6) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c7324 h t _x20 _x27)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c7336 h t _x20 _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c7345 h t _x20 _x27)
  have h5 : ¬ p 1 4 := fun t => c220 h h2 h1 h4 h0 h3 t
  have h6 : ¬ p 4 7 := fun t => c7344 h t _x20 _x27
  have h7 : ¬ p 1 5 := fun t => c7340 h t _x20 _x27
  have h8 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h9 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h10 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h11 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h12 : p 2 4 := Classical.byContradiction (fun t => c7347 h t _x6 _x20 _x27)
  have h13 : ¬ p 1 3 := fun t => c212 h h2 h1 t h3 h0 h12
  have h14 : ¬ p 0 7 := fun t => c7337 h h12 t h6 _x20 _x27
  have h15 : p 1 7 := Classical.byContradiction (fun t => c2501 h t h13 _x20 h11 h9 h6)
  have h16 : p 1 2 := Classical.byContradiction (fun t => c845 h h14 h8 t h7 h10 h6)
  have h17 : p 0 5 := Classical.byContradiction (fun t => c1289 h h14 t _x20 h13 h5 h6)
  exact c1042 h _x6 h17 _x27 h15 h16 h0
theorem c7349 (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7324 h t _x20 _x27)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c7336 h t _x20 _x27)
  have h5 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h6 : ¬ p 1 5 := fun t => c7340 h t _x20 _x27
  have h7 : ¬ p 4 7 := fun t => c7344 h t _x20 _x27
  have h8 : p 2 3 := Classical.byContradiction (fun t => c7345 h t _x20 _x27)
  have h9 : ¬ p 1 4 := fun t => c220 h h0 h4 h8 h3 h1 t
  have h10 : ¬ p 0 6 := fun t => c7348 h t _x20 _x27
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1509 h t h10 h2 h6 h9 h7)
  have h12 : p 2 4 := Classical.byContradiction (fun t => c733 h h10 h5 t h9 h6 h2)
  exact c7337 h h12 h11 h7 _x20 _x27
theorem c7350 (_x18 : p 2 7) (_x6 : ¬ p 0 6) (_x17 : p 2 6) (_x15 : p 2 4) (_x11 : ¬ p 1 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h2 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 0 3 := fun t => c1708 h h1 t h0 _x27 _x18 _x15
  have h6 : ¬ p 1 3 := fun t => c2384 h h4 t h0 _x27 _x18 _x17
  exact c1109 h _x6 h5 h6 _x11 h3 h2
theorem c7351 (_x6 : ¬ p 0 6) (_x17 : p 2 6) (_x15 : p 2 4) (_x11 : ¬ p 1 5) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h1 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 1 2 := Classical.byContradiction (fun t => c725 h _x6 _x2 t _x11 h2 h1)
  have h6 : ¬ p 2 7 := fun t => c7350 h t _x6 _x17 _x15 _x11 _x27
  have h7 : p 1 7 := Classical.byContradiction (fun t => c1023 h _x6 _x2 h6 t _x11 h4)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c1913 h _x6 _x2 h6 t h2 h4)
  have h9 : ¬ p 2 3 := fun t => c2414 h h7 h3 _x17 t h0 _x27
  have h10 : ¬ p 1 3 := fun t => c2184 h t h5 _x15 h8 _x27 h0
  exact c421 h _x6 _x2 h9 h10 _x11 h4
theorem c7352 (_x25 : p 4 7) (_x17 : p 2 6) (_x15 : p 2 4) (_x11 : ¬ p 1 5) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c7351 h t _x17 _x15 _x11 _x2 _x27)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h3 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 3 6 := fun t => c2012 h h0 h2 _x25 _x27 h1 t
  have h7 : ¬ p 0 5 := fun t => c1956 h h0 t _x27 _x25 _x15 _x17
  have h8 : ¬ p 2 5 := fun t => c1940 h h0 h2 _x25 _x27 t _x17
  have h9 : p 2 3 := Classical.byContradiction (fun t => c1521 h h7 _x2 t h6 h3 h4)
  have h10 : ¬ p 0 7 := fun t => c1886 h t h0 _x17 h9 h1 _x27
  have h11 : ¬ p 3 7 := fun t => c1812 h h0 h2 _x25 t h9 _x17
  have h12 : ¬ p 1 3 := fun t => c236 h h0 h2 _x15 h9 t h5
  exact c549 h h10 _x2 h8 _x11 h12 h11
theorem c7353 (_x14 : p 2 3) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x6 : p 0 6) (_x17 : p 2 6) (_x11 : ¬ p 1 5) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h2 : p 3 7 := Classical.byContradiction (fun t => c2515 h _x11 _x9 t _x25 h1 h0)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h5 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h7 : ¬ p 0 7 := fun t => c1886 h t _x6 _x17 _x14 h3 _x27
  have h8 : ¬ p 1 7 := fun t => c2414 h t h6 _x17 _x14 h3 _x27
  have h9 : ¬ p 0 5 := fun t => c1884 h _x6 t _x27 h2 _x14 _x17
  have h10 : p 0 3 := Classical.byContradiction (fun t => c1229 h h7 t _x9 _x11 h5 _x25)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c1901 h h7 _x2 t h0 h1 _x25)
  have h12 : p 1 2 := Classical.byContradiction (fun t => c845 h h7 _x2 t _x11 h5 _x25)
  have h13 : p 1 4 := Classical.byContradiction (fun t => c1495 h h7 h9 h0 h1 t h8)
  exact c108 h h4 h10 h3 h11 h12 h13
theorem c7354 (_x9 : ¬ p 1 3) (_x17 : p 2 6) (_x15 : p 2 4) (_x11 : ¬ p 1 5) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c7352 h t _x17 _x15 _x11 _x2 _x27
  have h1 : p 0 6 := Classical.byContradiction (fun t => c7351 h t _x17 _x15 _x11 _x2 _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h3 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 3 7 := Classical.byContradiction (fun t => c2515 h _x11 _x9 t h0 h3 h6)
  have h8 : ¬ p 2 3 := fun t => c7353 h t _x9 h0 h1 _x17 _x11 _x2 _x27
  have h9 : p 2 7 := Classical.byContradiction (fun t => c2217 h _x11 _x9 h8 t h0 h4)
  have h10 : ¬ p 1 7 := fun t => c964 h h1 h2 _x15 h9 t h5
  have h11 : ¬ p 3 6 := fun t => c1800 h h1 h2 _x15 h9 h7 t
  exact c2509 h h10 _x9 h11 h6 h4 h0
theorem c7355 (_x17 : p 2 6) (_x15 : p 2 4) (_x11 : ¬ p 1 5) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h2 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 0 6 := Classical.byContradiction (fun t => c7351 h t _x17 _x15 _x11 _x2 _x27)
  have h7 : ¬ p 4 7 := fun t => c7352 h t _x17 _x15 _x11 _x2 _x27
  have h8 : p 1 3 := Classical.byContradiction (fun t => c7354 h t _x17 _x15 _x11 _x2 _x27)
  have h9 : ¬ p 0 3 := fun t => c212 h h1 t h8 h4 _x17 _x15
  have h10 : ¬ p 0 7 := fun t => c1430 h t h6 h4 h8 h0 _x27
  have h11 : ¬ p 2 7 := fun t => c2384 h h4 h8 h0 _x27 t _x17
  have h12 : ¬ p 2 3 := fun t => c236 h h6 h1 _x15 t h8 h4
  have h13 : p 2 5 := Classical.byContradiction (fun t => c1685 h h10 h9 h12 t h3 h7)
  have h14 : p 3 6 := Classical.byContradiction (fun t => c1981 h h10 h9 t h5 h3 h7)
  have h15 : p 1 2 := Classical.byContradiction (fun t => c845 h h10 _x2 t _x11 h3 h7)
  have h16 : p 0 5 := Classical.byContradiction (fun t => c1915 h t _x2 h11 h7 h2 h5)
  exact c474 h h6 h16 h13 h15 h8 h14
theorem c7356 (_x7 : p 0 7) (_x6 : p 0 6) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x11 : ¬ p 1 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h2 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 2 3 := fun t => c1718 h _x7 h1 _x15 t h0 _x27
  have h6 : ¬ p 1 3 := fun t => c1430 h _x7 _x6 h4 t h0 _x27
  exact c2097 h _x11 h6 h5 _x17 h2 h3
theorem c7357 (_x6 : p 0 6) (_x15 : p 2 4) (_x11 : ¬ p 1 5) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : ¬ p 2 6 := fun t => c7355 h t _x15 _x11 _x2 _x27
  have h3 : p 0 1 := Classical.byContradiction (fun t => c703 h _x2 t _x11 h1 h0 h2)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : ¬ p 0 7 := fun t => c7356 h t _x6 h2 _x15 _x11 _x27
  have h9 : p 1 7 := Classical.byContradiction (fun t => c1021 h h8 _x2 h2 h7 _x11 t)
  have h10 : ¬ p 3 6 := fun t => c1390 h _x6 h3 h9 _x27 h4 t
  have h11 : ¬ p 0 3 := fun t => c1400 h _x6 t h4 _x27 h9 h6
  have h12 : ¬ p 2 7 := fun t => c964 h _x6 h5 _x15 t h9 h6
  have h13 : ¬ p 2 5 := fun t => c838 h h5 h3 h9 _x27 t _x15
  exact c1861 h h8 h11 h10 h7 h13 h12
theorem c7358 (_x7 : ¬ p 0 7) (_x15 : p 2 4) (_x11 : ¬ p 1 5) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h2 : ¬ p 0 6 := fun t => c7357 h t _x15 _x11 _x2 _x27
  have h3 : p 1 2 := Classical.byContradiction (fun t => c725 h h2 _x2 t _x11 h0 h1)
  have h4 : ¬ p 2 6 := fun t => c7355 h t _x15 _x11 _x2 _x27
  have h5 : p 0 1 := Classical.byContradiction (fun t => c703 h _x2 t _x11 h0 h1 h4)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h8 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h9 : p 1 7 := Classical.byContradiction (fun t => c1021 h _x7 _x2 h4 h8 _x11 t)
  have h10 : p 4 7 := Classical.byContradiction (fun t => c1909 h _x7 _x2 h4 h8 h0 t)
  have h11 : ¬ p 3 4 := fun t => c1222 h h7 h5 h9 _x27 h6 t
  have h12 : ¬ p 0 5 := fun t => c888 h t h7 _x15 h3 h9 _x27
  have h13 : ¬ p 1 3 := fun t => c1184 h h7 h5 t h6 _x27 h10
  exact c1165 h h2 h12 _x11 h13 h11 h1
theorem c7359 (_x15 : p 2 4) (_x11 : ¬ p 1 5) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h2 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 2 6 := fun t => c7355 h t _x15 _x11 _x2 _x27
  have h7 : p 0 1 := Classical.byContradiction (fun t => c703 h _x2 t _x11 h3 h2 h6)
  have h8 : ¬ p 0 6 := fun t => c7357 h t _x15 _x11 _x2 _x27
  have h9 : p 1 2 := Classical.byContradiction (fun t => c725 h h8 _x2 t _x11 h3 h2)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c7358 h t _x15 _x11 _x2 _x27)
  have h11 : ¬ p 3 6 := fun t => c1378 h h10 h7 h4 t h0 _x27
  have h12 : ¬ p 2 3 := fun t => c1718 h h10 h1 _x15 t h0 _x27
  have h13 : p 1 3 := Classical.byContradiction (fun t => c421 h h8 _x2 h12 t _x11 h5)
  have h14 : p 0 5 := Classical.byContradiction (fun t => c1521 h t _x2 h12 h11 h2 h3)
  exact c114 h h14 h1 _x15 h9 h13 h0
theorem c7360 (_x7 : p 0 7) (_x10 : p 1 4) (_x8 : p 1 2) (_x1 : p 0 1) (_x15 : ¬ p 2 4) (_x11 : ¬ p 1 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h2 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 3 6 := fun t => c1378 h _x7 _x1 h3 t h0 _x27
  have h5 : ¬ p 1 3 := fun t => c1262 h _x7 h1 _x10 t h0 _x27
  have h6 : ¬ p 2 5 := fun t => c878 h _x7 h1 _x10 _x8 t _x27
  exact c2121 h _x11 h5 h4 h2 _x15 h6
theorem c7361 (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x11 : ¬ p 1 5) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h2 : ¬ p 2 4 := fun t => c7359 h t _x11 _x2 _x27
  have h3 : p 0 1 := Classical.byContradiction (fun t => c707 h _x2 t _x11 h0 h1 h2)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h6 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h7 : p 1 2 := Classical.byContradiction (fun t => c725 h _x6 _x2 t _x11 h6 h1)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c733 h _x6 _x2 h2 t _x11 h0)
  have h9 : ¬ p 0 7 := fun t => c7360 h t h8 h7 h3 h2 _x11 _x27
  have h10 : p 1 7 := Classical.byContradiction (fun t => c1021 h h9 _x2 _x17 h0 _x11 t)
  have h11 : ¬ p 3 4 := fun t => c1222 h h5 h3 h10 _x27 h4 t
  have h12 : ¬ p 0 3 := fun t => c1252 h h5 t h4 _x27 h10 h8
  exact c1559 h h12 _x2 _x17 h0 h6 h11
theorem c7362 (_x13 : p 1 7) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h2 : ¬ p 2 4 := fun t => c7359 h t _x11 _x2 _x27
  have h3 : p 0 1 := Classical.byContradiction (fun t => c707 h _x2 t _x11 h0 h1 h2)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h5 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h7 : ¬ p 3 6 := fun t => c1390 h _x6 h3 _x13 _x27 h4 t
  have h8 : ¬ p 0 3 := fun t => c1400 h _x6 t h4 _x27 _x13 h6
  exact c1531 h h8 _x2 h2 h5 h0 h7
theorem c7363 (_x17 : ¬ p 2 6) (_x11 : ¬ p 1 5) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h2 : ¬ p 2 4 := fun t => c7359 h t _x11 _x2 _x27
  have h3 : p 0 1 := Classical.byContradiction (fun t => c707 h _x2 t _x11 h0 h1 h2)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h6 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h7 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c7361 h t _x17 _x11 _x2 _x27)
  have h9 : ¬ p 1 7 := fun t => c7362 h t h8 _x11 _x2 _x27
  have h10 : p 2 7 := Classical.byContradiction (fun t => c2479 h h9 _x11 h0 h1 h2 t)
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1021 h t _x2 _x17 h0 _x11 h9)
  have h12 : p 4 7 := Classical.byContradiction (fun t => c2477 h h9 _x11 h0 _x17 h2 t)
  have h13 : ¬ p 1 2 := fun t => c972 h h8 h5 h12 h10 t h7
  have h14 : ¬ p 3 6 := fun t => c1378 h h11 h3 h7 t h4 _x27
  have h15 : ¬ p 1 3 := fun t => c1430 h h11 h8 h7 t h4 _x27
  exact c2059 h h15 h13 h2 h6 h0 h14
theorem c7364 (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c7363 h t _x11 _x2 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h3 : ¬ p 2 4 := fun t => c7359 h t _x11 _x2 _x27
  have h4 : p 0 1 := Classical.byContradiction (fun t => c707 h _x2 t _x11 h1 h2 h3)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h8 : ¬ p 1 7 := fun t => c7362 h t _x6 _x11 _x2 _x27
  have h9 : p 2 7 := Classical.byContradiction (fun t => c2479 h h8 _x11 h1 h2 h3 t)
  have h10 : ¬ p 4 7 := fun t => c924 h h6 h4 h7 h0 h9 t
  have h11 : ¬ p 1 3 := fun t => c2384 h h7 t h5 _x27 h9 h0
  have h12 : ¬ p 0 3 := fun t => c1856 h _x6 t h5 _x27 h9 h0
  exact c315 h h12 _x2 h3 h10 h8 h11
theorem c7365 (_x11 : ¬ p 1 5) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h1 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 2 4 := fun t => c7359 h t _x11 _x2 _x27
  have h6 : p 0 1 := Classical.byContradiction (fun t => c707 h _x2 t _x11 h4 h1 h5)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c7363 h t _x11 _x2 _x27)
  have h8 : ¬ p 0 6 := fun t => c7364 h t _x11 _x2 _x27
  have h9 : p 1 2 := Classical.byContradiction (fun t => c725 h h8 _x2 t _x11 h2 h1)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c733 h h8 _x2 h5 t _x11 h4)
  have h11 : ¬ p 0 7 := fun t => c7360 h t h10 h9 h6 h5 _x11 _x27
  have h12 : p 1 7 := Classical.byContradiction (fun t => c1507 h h11 h8 h1 h2 _x11 t)
  have h13 : p 2 7 := Classical.byContradiction (fun t => c1967 h h11 h8 h4 h2 h5 t)
  have h14 : ¬ p 2 3 := fun t => c2414 h h12 h3 h7 t h0 _x27
  have h15 : ¬ p 1 3 := fun t => c2384 h h3 t h0 _x27 h13 h7
  exact c421 h h8 _x2 h14 h15 _x11 h4
theorem c7367 (_x14 : ¬ p 2 3) (_x17 : p 2 6) (_x1 : p 0 1) (_x6 : ¬ p 0 6) (_x15 : ¬ p 2 4) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c7365 h t _x2 _x27)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h3 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 3 4 := Classical.byContradiction (fun t => c1513 h _x6 _x2 _x14 t h4 h6)
  have h8 : p 0 3 := Classical.byContradiction (fun t => c1561 h _x6 t _x14 _x15 h4 h6)
  have h9 : ¬ p 3 7 := fun t => c1210 h h2 _x1 h0 _x27 t h7
  have h10 : ¬ p 2 5 := fun t => c400 h h8 _x1 h5 _x17 t h1
  have h11 : ¬ p 4 7 := fun t => c1212 h h8 _x1 h0 _x27 t h7
  exact c2587 h h10 _x14 h9 h11 h3 h6
theorem c7368 (_x17 : p 2 6) (_x1 : p 0 1) (_x6 : ¬ p 0 6) (_x15 : ¬ p 2 4) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c7365 h t _x2 _x27)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 2 3 := Classical.byContradiction (fun t => c7367 h t _x17 _x1 _x6 _x15 _x2 _x27)
  have h7 : ¬ p 3 7 := fun t => c2412 h h4 h0 _x27 t h6 _x17
  have h8 : ¬ p 3 4 := fun t => c158 h h2 _x1 h4 _x17 h6 t
  have h9 : ¬ p 0 5 := fun t => c398 h t _x1 h4 _x17 h6 h1
  have h10 : p 0 7 := Classical.byContradiction (fun t => c2039 h t _x6 h5 h3 h8 h7)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c1527 h h9 _x2 _x15 h8 t h5)
  exact c1378 h h10 _x1 h4 h11 h1 _x27
theorem c7369 (_x19 : ¬ p 3 4) (_x14 : p 2 3) (_x17 : ¬ p 2 6) (_x1 : p 0 1) (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c7365 h t _x2 _x27)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h3 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 0 3 := Classical.byContradiction (fun t => c1559 h t _x2 _x17 h5 h4 _x19)
  have h7 : ¬ p 2 7 := fun t => c514 h h6 _x1 h0 _x27 t _x14
  have h8 : p 4 7 := Classical.byContradiction (fun t => c1913 h _x6 _x2 h7 t h4 h5)
  have h9 : p 3 7 := Classical.byContradiction (fun t => c1769 h _x6 _x2 h7 t _x19 h3)
  exact c1204 h h2 _x1 h0 h1 h9 h8
theorem c7370 (_x25 : p 4 7) (_x14 : p 2 3) (_x1 : p 0 1) (_x6 : ¬ p 0 6) (_x15 : ¬ p 2 4) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h2 : ¬ p 2 6 := fun t => c7368 h t _x1 _x6 _x15 _x2 _x27
  have h3 : p 3 4 := Classical.byContradiction (fun t => c7369 h t _x14 h2 _x1 _x6 _x2 _x27)
  have h4 : ¬ p 1 7 := fun t => c1222 h h0 _x1 t _x27 h1 h3
  have h5 : p 1 5 := Classical.byContradiction (fun t => c7365 h t _x2 _x27)
  have h6 : ¬ p 3 7 := fun t => c1210 h h0 _x1 h5 _x27 t h3
  have h7 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h8 : ¬ p 0 7 := fun t => c1202 h t _x1 h5 h1 h3 _x25
  have h9 : ¬ p 1 3 := fun t => c1184 h h0 _x1 t h1 _x27 _x25
  have h10 : ¬ p 0 3 := fun t => c1212 h t _x1 h5 _x27 _x25 h3
  have h11 : ¬ p 1 2 := fun t => c6199 h _x2 _x14 h4 _x15 _x25 h6 t h10 h7 _x27
  exact c665 h h8 _x6 h2 h11 h9 h6
theorem c7371 (_x14 : p 2 3) (_x1 : p 0 1) (_x6 : ¬ p 0 6) (_x15 : ¬ p 2 4) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c7368 h t _x1 _x6 _x15 _x2 _x27
  have h1 : p 1 5 := Classical.byContradiction (fun t => c7365 h t _x2 _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 3 4 := Classical.byContradiction (fun t => c7369 h t _x14 h0 _x1 _x6 _x2 _x27)
  have h8 : ¬ p 3 7 := fun t => c1210 h h3 _x1 h1 _x27 t h7
  have h9 : ¬ p 4 7 := fun t => c7370 h t _x14 _x1 _x6 _x15 _x2 _x27
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1909 h t _x2 h0 h6 h4 h9)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c1759 h _x6 _x2 _x15 h9 h8 t)
  exact c1378 h h10 _x1 h5 h11 h2 _x27
theorem c7372 (_x1 : p 0 1) (_x6 : ¬ p 0 6) (_x15 : ¬ p 2 4) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c7365 h t _x2 _x27)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 2 6 := fun t => c7368 h t _x1 _x6 _x15 _x2 _x27
  have h5 : ¬ p 2 3 := fun t => c7371 h t _x1 _x6 _x15 _x2 _x27
  have h6 : p 3 4 := Classical.byContradiction (fun t => c1513 h _x6 _x2 h5 t h2 h3)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c1561 h _x6 t h5 _x15 h2 h3)
  have h8 : ¬ p 3 7 := fun t => c1210 h h1 _x1 h0 _x27 t h6
  have h9 : ¬ p 4 7 := fun t => c1212 h h7 _x1 h0 _x27 t h6
  exact c2585 h h4 h5 h8 h9 h2 h3
theorem c7373 (_x14 : ¬ p 2 3) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : ¬ p 2 4) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : ¬ p 0 1 := fun t => c7372 h t _x6 _x15 _x2 _x27
  have h3 : p 1 4 := Classical.byContradiction (fun t => c691 h _x2 h2 t h1 h0 _x17)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c7365 h t _x2 _x27)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h6 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h7 : p 3 4 := Classical.byContradiction (fun t => c1513 h _x6 _x2 _x14 t h1 h0)
  have h8 : p 0 3 := Classical.byContradiction (fun t => c1561 h _x6 t _x14 _x15 h1 h0)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c133 h _x6 h2 t _x14 _x15 h6)
  have h10 : ¬ p 0 7 := fun t => c1238 h t h8 h7 h3 h4 _x27
  have h11 : ¬ p 4 7 := fun t => c1232 h h5 h8 h9 h4 _x27 t
  exact c1909 h h10 _x2 _x17 h0 h1 h11
theorem c7374 (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : ¬ p 2 4) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : ¬ p 0 1 := fun t => c7372 h t _x6 _x15 _x2 _x27
  have h3 : p 1 2 := Classical.byContradiction (fun t => c673 h _x6 h2 t _x15 h1 h0)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c7365 h t _x2 _x27)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h6 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h7 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c691 h _x2 h2 t h1 h0 _x17)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c7373 h t _x17 _x6 _x15 _x2 _x27)
  have h10 : ¬ p 4 7 := fun t => c2168 h h8 h3 h9 h5 _x27 t
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1909 h t _x2 _x17 h0 h1 h10)
  have h12 : p 2 7 := Classical.byContradiction (fun t => c1913 h _x6 _x2 t h10 h1 h0)
  have h13 : p 1 7 := Classical.byContradiction (fun t => c935 h _x2 h2 t h10 h6 _x17)
  have h14 : ¬ p 0 3 := fun t => c574 h h11 t h9 h3 h4 _x27
  have h15 : ¬ p 3 6 := fun t => c2410 h h7 h4 _x27 h12 h9 t
  exact c6068 h h9 h5 h14 h13 h8 h12 h15 _x2 _x27
theorem c7375 (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x15 : ¬ p 2 4) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c7374 h t _x6 _x15 _x2 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : ¬ p 0 1 := fun t => c7372 h t _x6 _x15 _x2 _x27
  have h4 : p 1 2 := Classical.byContradiction (fun t => c673 h _x6 h3 t _x15 h2 h1)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c7365 h t _x2 _x27)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h8 : ¬ p 1 7 := fun t => c2414 h t h7 h0 _x14 h6 _x27
  have h9 : ¬ p 3 7 := fun t => c2412 h h7 h5 _x27 t _x14 h0
  have h10 : p 4 7 := Classical.byContradiction (fun t => c1457 h _x6 h3 h8 t h2 h1)
  have h11 : p 3 4 := Classical.byContradiction (fun t => c283 h _x2 h3 h8 h9 t _x15)
  exact c2164 h h5 h4 _x14 h11 h10 _x27
theorem c7376 (_x6 : ¬ p 0 6) (_x15 : ¬ p 2 4) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c7365 h t _x2 _x27)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h3 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 0 1 := fun t => c7372 h t _x6 _x15 _x2 _x27
  have h8 : p 2 6 := Classical.byContradiction (fun t => c7374 h t _x6 _x15 _x2 _x27)
  have h9 : ¬ p 2 3 := fun t => c7375 h t _x6 _x15 _x2 _x27
  have h10 : p 0 3 := Classical.byContradiction (fun t => c1561 h _x6 t h9 _x15 h4 h6)
  have h11 : p 1 3 := Classical.byContradiction (fun t => c133 h _x6 h7 t h9 _x15 h3)
  have h12 : ¬ p 4 7 := fun t => c1232 h h2 h10 h11 h0 _x27 t
  have h13 : ¬ p 2 7 := fun t => c2384 h h5 h11 h1 _x27 t h8
  exact c1913 h _x6 _x2 h13 h12 h4 h6
theorem c7377 (_x14 : ¬ p 2 3) (_x17 : p 2 6) (_x1 : ¬ p 0 1) (_x15 : ¬ p 2 4) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c7365 h t _x2 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c7376 h t _x15 _x2 _x27)
  have h5 : ¬ p 3 4 := fun t => c1154 h h4 h0 t h3 h1 h2
  have h6 : ¬ p 4 7 := fun t => c1484 h h4 h0 t _x27 h1 h2
  have h7 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h8 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h9 : p 1 7 := Classical.byContradiction (fun t => c287 h _x2 _x1 t h6 h5 _x14)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c1515 h t _x2 _x14 h5 h7 h8)
  have h11 : ¬ p 0 3 := fun t => c1400 h h4 t h3 _x27 h9 h2
  have h12 : ¬ p 1 2 := fun t => c1042 h h4 h10 _x27 h9 t _x17
  have h13 : ¬ p 3 7 := fun t => c1420 h h4 h10 h3 t h9 h2
  exact c247 h h11 _x1 h12 _x15 h6 h13
theorem c7378 (_x17 : p 2 6) (_x1 : ¬ p 0 1) (_x15 : ¬ p 2 4) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c7365 h t _x2 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c7376 h t _x15 _x2 _x27)
  have h5 : ¬ p 3 4 := fun t => c1154 h h4 h0 t h3 h1 h2
  have h6 : p 2 3 := Classical.byContradiction (fun t => c7377 h t _x17 _x1 _x15 _x2 _x27)
  have h7 : ¬ p 1 7 := fun t => c2414 h t h2 _x17 h6 h3 _x27
  have h8 : ¬ p 3 7 := fun t => c2412 h h2 h1 _x27 t h6 _x17
  exact c283 h _x2 _x1 h7 h8 h5 _x15
theorem c7379 (_x1 : ¬ p 0 1) (_x15 : ¬ p 2 4) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c7365 h t _x2 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c7376 h t _x15 _x2 _x27)
  have h5 : ¬ p 3 4 := fun t => c1154 h h4 h0 t h3 h1 h2
  have h6 : ¬ p 4 7 := fun t => c1484 h h4 h0 t _x27 h1 h2
  have h7 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h8 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h9 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h10 : ¬ p 2 6 := fun t => c7378 h t _x1 _x15 _x2 _x27
  have h11 : p 1 4 := Classical.byContradiction (fun t => c691 h _x2 _x1 t h8 h9 h10)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c935 h _x2 _x1 t h6 h7 h10)
  have h13 : p 0 3 := Classical.byContradiction (fun t => c1559 h t _x2 h10 h9 h8 h5)
  exact c1252 h h0 h13 h3 _x27 h12 h11
theorem c7380 (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c7379 h t _x15 _x2 _x27)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c7365 h t _x2 _x27)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c7376 h t _x15 _x2 _x27)
  have h6 : ¬ p 3 4 := fun t => c1154 h h5 h1 t h4 h2 h3
  have h7 : ¬ p 4 7 := fun t => c1484 h h5 h1 t _x27 h2 h3
  have h8 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h9 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1909 h t _x2 _x17 h9 h8 h7)
  have h11 : p 0 3 := Classical.byContradiction (fun t => c1559 h t _x2 _x17 h9 h8 h6)
  have h12 : ¬ p 3 6 := fun t => c1378 h h10 h0 h3 t h4 _x27
  have h13 : ¬ p 1 3 := fun t => c1430 h h10 h5 h3 t h4 _x27
  have h14 : ¬ p 1 7 := fun t => c1400 h h5 h11 h4 _x27 t h3
  exact c2509 h h14 h13 h12 h9 h8 h7
theorem c7381 (_x15 : ¬ p 2 4) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c7365 h t _x2 _x27)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h3 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 0 6 := Classical.byContradiction (fun t => c7376 h t _x15 _x2 _x27)
  have h8 : ¬ p 4 7 := fun t => c1484 h h7 h2 t _x27 h0 h5
  have h9 : ¬ p 3 4 := fun t => c1154 h h7 h2 t h1 h0 h5
  have h10 : p 0 1 := Classical.byContradiction (fun t => c7379 h t _x15 _x2 _x27)
  have h11 : p 2 6 := Classical.byContradiction (fun t => c7380 h t _x15 _x2 _x27)
  have h12 : ¬ p 2 7 := fun t => c992 h h7 h10 h0 _x27 t h11
  have h13 : ¬ p 2 3 := fun t => c390 h h7 h10 h0 h1 t h11
  have h14 : p 3 6 := Classical.byContradiction (fun t => c2581 h h12 h13 t h6 h4 h8)
  have h15 : p 0 5 := Classical.byContradiction (fun t => c1915 h t _x2 h12 h8 h3 h6)
  have h16 : ¬ p 0 7 := fun t => c1378 h t h10 h5 h14 h1 _x27
  have h17 : ¬ p 1 7 := fun t => c1390 h h7 h10 t _x27 h1 h14
  have h18 : ¬ p 1 4 := fun t => c1148 h h15 h2 t h5 h14 h1
  exact c305 h h16 _x2 h13 h9 h18 h17
theorem c7382 (_x17 : p 2 6) (_x18 : ¬ p 2 7) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c7381 h t _x2 _x27)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c7365 h t _x2 _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h3 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 4 7 := fun t => c2484 h h4 h1 _x27 t h0 _x17
  have h7 : ¬ p 0 5 := fun t => c772 h t h2 h0 _x17 h4 h1
  exact c1915 h h7 _x2 _x18 h6 h3 h5
theorem c7383 (_x25 : ¬ p 4 7) (_x1 : p 0 1) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c7365 h t _x2 _x27)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c7381 h t _x2 _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h3 : ¬ p 2 7 := fun t => c826 h h2 _x1 h0 _x27 t h1
  have h4 : ¬ p 2 6 := fun t => c7382 h t h3 _x2 _x27
  have h5 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h6 : ¬ p 2 3 := fun t => c42 h h2 _x1 h0 h5 t h1
  have h7 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h8 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h9 : p 0 6 := Classical.byContradiction (fun t => c1913 h t _x2 h3 _x25 h7 h8)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c2581 h h3 h6 t h8 h7 _x25)
  have h11 : p 3 7 := Classical.byContradiction (fun t => c2585 h h4 h6 t _x25 h7 h8)
  exact c1376 h h9 _x1 h0 _x27 h11 h10
theorem c7384 (_x1 : p 0 1) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c7381 h t _x2 _x27)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c7365 h t _x2 _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 2 7 := fun t => c826 h h3 _x1 h1 _x27 t h0
  have h8 : ¬ p 2 3 := fun t => c42 h h3 _x1 h1 h2 t h0
  have h9 : ¬ p 2 6 := fun t => c7382 h t h7 _x2 _x27
  have h10 : p 4 7 := Classical.byContradiction (fun t => c7383 h t _x1 _x2 _x27)
  have h11 : ¬ p 0 6 := fun t => c1484 h t h3 h10 _x27 h1 h5
  have h12 : ¬ p 1 3 := fun t => c1184 h h3 _x1 t h2 _x27 h10
  have h13 : p 3 4 := Classical.byContradiction (fun t => c1513 h h11 _x2 h8 t h4 h6)
  have h14 : ¬ p 1 7 := fun t => c1222 h h3 _x1 t _x27 h2 h13
  have h15 : ¬ p 0 3 := fun t => c1212 h t _x1 h1 _x27 h10 h13
  exact c647 h h11 h15 h12 h14 h7 h9
theorem c7385 (_x14 : ¬ p 2 3) (_x18 : ¬ p 2 7) (_x25 : p 4 7) (_x17 : ¬ p 2 6) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : ¬ p 0 1 := fun t => c7384 h t _x2 _x27
  have h3 : p 1 4 := Classical.byContradiction (fun t => c691 h _x2 h2 t h1 h0 _x17)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h6 : ¬ p 3 6 := fun t => c2540 h h4 h3 _x25 _x27 h5 t
  have h7 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c7365 h t _x2 _x27)
  have h9 : ¬ p 0 6 := fun t => c1484 h t h7 _x25 _x27 h8 h4
  have h10 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h11 : p 3 4 := Classical.byContradiction (fun t => c1513 h h9 _x2 _x14 t h1 h0)
  have h12 : p 0 5 := Classical.byContradiction (fun t => c1521 h t _x2 _x14 h6 h10 h1)
  have h13 : p 1 7 := Classical.byContradiction (fun t => c617 h h9 h2 t _x18 _x14 h6)
  have h14 : ¬ p 1 3 := fun t => c1282 h h12 h7 _x25 h13 t h5
  have h15 : ¬ p 0 7 := fun t => c1274 h t h7 h11 h5 h8 h13
  exact c605 h h15 h2 h14 h6 _x17 _x18
theorem c7386 (_x14 : p 2 3) (_x25 : p 4 7) (_x17 : ¬ p 2 6) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c7365 h t _x2 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 0 6 := fun t => c1484 h t h0 _x25 _x27 h1 h2
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h6 : ¬ p 0 1 := fun t => c7384 h t _x2 _x27
  have h7 : p 1 4 := Classical.byContradiction (fun t => c691 h _x2 h6 t h5 h4 _x17)
  have h8 : p 2 4 := Classical.byContradiction (fun t => c7381 h t _x2 _x27)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h10 : ¬ p 0 7 := fun t => c1718 h t h0 h8 _x14 h9 _x27
  have h11 : ¬ p 1 3 := fun t => c2212 h h1 t _x14 h8 _x25 _x27
  have h12 : ¬ p 3 7 := fun t => c2248 h h1 h7 h8 _x14 t _x27
  have h13 : ¬ p 1 2 := fun t => c2168 h h7 t _x14 h9 _x27 _x25
  exact c665 h h10 h3 _x17 h13 h11 h12
theorem c7387 (_x25 : p 4 7) (_x17 : ¬ p 2 6) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : ¬ p 0 1 := fun t => c7384 h t _x2 _x27
  have h3 : p 1 4 := Classical.byContradiction (fun t => c691 h _x2 h2 t h1 h0 _x17)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c7381 h t _x2 _x27)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c7365 h t _x2 _x27)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h8 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h9 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h10 : ¬ p 0 6 := fun t => c1484 h t h7 _x25 _x27 h5 h9
  have h11 : ¬ p 3 6 := fun t => c2540 h h9 h3 _x25 _x27 h6 t
  have h12 : ¬ p 2 3 := fun t => c7386 h t _x25 _x17 _x2 _x27
  have h13 : p 3 4 := Classical.byContradiction (fun t => c1513 h h10 _x2 h12 t h1 h0)
  have h14 : p 0 5 := Classical.byContradiction (fun t => c1521 h t _x2 h12 h11 h8 h1)
  have h15 : p 2 7 := Classical.byContradiction (fun t => c7385 h h12 t _x25 _x17 _x2 _x27)
  have h16 : ¬ p 0 3 := fun t => c1696 h h14 t h13 h4 h15 _x27
  have h17 : p 0 7 := Classical.byContradiction (fun t => c6937 h h13 h5 t h16 h11 h8 h4 h15 h2 h6 h9)
  exact c904 h h17 h14 h5 h3 h4 h15
theorem c7388 (_x17 : ¬ p 2 6) (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c7384 h t _x2 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c7381 h t _x2 _x27)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c7365 h t _x2 _x27)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h5 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 1 4 := Classical.byContradiction (fun t => c691 h _x2 h0 t h5 h6 _x17)
  have h8 : ¬ p 4 7 := fun t => c7387 h t _x17 _x2 _x27
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1909 h t _x2 _x17 h6 h5 h8)
  have h10 : ¬ p 2 3 := fun t => c1718 h h9 h4 h1 t h3 _x27
  have h11 : ¬ p 3 7 := fun t => c1266 h h9 h4 h7 h2 h3 t
  exact c2585 h _x17 h10 h11 h8 h5 h6
theorem c7389 (_x2 : ¬ p 0 2) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h2 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 1 5 := Classical.byContradiction (fun t => c7365 h t _x2 _x27)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c7381 h t _x2 _x27)
  have h7 : ¬ p 0 1 := fun t => c7384 h t _x2 _x27
  have h8 : p 2 6 := Classical.byContradiction (fun t => c7388 h t _x2 _x27)
  have h9 : ¬ p 3 4 := fun t => c2156 h h3 h5 h0 t h6 h8
  have h10 : ¬ p 0 5 := fun t => c772 h t h1 h6 h8 h3 h5
  have h11 : p 2 7 := Classical.byContradiction (fun t => c7382 h h8 t _x2 _x27)
  have h12 : p 1 3 := Classical.byContradiction (fun t => c1059 h h10 h7 t h9 h2 h4)
  exact c2384 h h3 h12 h0 _x27 h11 h8
theorem c7390 (_x15 : p 2 4) (_x11 : p 1 5) (_x17 : p 2 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c7389 h t _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 0 7 := fun t => c1018 h t h0 _x17 h1 _x11 _x27
  have h3 : ¬ p 0 3 := fun t => c5541 h t h0
  have h4 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h6 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : ¬ p 4 7 := fun t => c2484 h h1 _x11 _x27 t _x15 _x17
  have h9 : ¬ p 3 4 := fun t => c2156 h h1 _x11 h4 t _x15 _x17
  have h10 : ¬ p 0 5 := fun t => c772 h t h5 _x15 _x17 h1 _x11
  have h11 : p 3 6 := Classical.byContradiction (fun t => c2021 h h2 h10 h7 t h9 h8)
  have h12 : p 3 7 := Classical.byContradiction (fun t => c1987 h h10 h3 t h8 h6 h7)
  have h13 : ¬ p 0 1 := fun t => c392 h h0 t _x11 h4 h11 _x17
  have h14 : ¬ p 1 2 := fun t => c2364 h _x11 t _x17 h11 h12 _x27
  have h15 : ¬ p 2 7 := fun t => c2404 h h1 _x11 h4 h12 t _x17
  exact c251 h h3 h13 h14 h15 h8 h9
theorem c7391 (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x11 : p 1 5) (_x17 : p 2 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c7390 h t _x11 _x17 _x27
  have h1 : p 0 2 := Classical.byContradiction (fun t => c7389 h t _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 0 7 := fun t => c1018 h t h1 _x17 h2 _x11 _x27
  have h4 : ¬ p 0 3 := fun t => c5541 h t h1
  have h5 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h7 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h8 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h9 : p 3 6 := Classical.byContradiction (fun t => c1789 h h3 h4 t h7 h0 _x18)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c1951 h h3 t h8 h7 h0 _x18)
  have h11 : ¬ p 3 4 := fun t => c1156 h h10 h6 t h9 h2 _x11
  have h12 : ¬ p 1 3 := fun t => c438 h h10 h1 _x17 h2 t h5
  exact c257 h h3 _x1 h12 h11 h0 _x18
theorem c7392 (_x18 : p 2 7) (_x11 : p 1 5) (_x17 : p 2 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c7389 h t _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 0 7 := fun t => c1018 h t h0 _x17 h1 _x11 _x27
  have h3 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h5 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 3 7 := fun t => c2404 h h1 _x11 h3 t _x18 _x17
  have h8 : ¬ p 3 4 := fun t => c1678 h h4 h0 _x18 _x27 h3 t
  have h9 : ¬ p 0 6 := fun t => c1028 h t h0 _x18 _x27 _x11 h1
  exact c2039 h h2 h9 h6 h5 h8 h7
theorem c7393 (_x11 : p 1 5) (_x17 : p 2 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c7389 h t _x27)
  have h1 : ¬ p 0 3 := fun t => c5541 h t h0
  have h2 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h3 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 0 7 := fun t => c1018 h t h0 _x17 h4 _x11 _x27
  have h6 : ¬ p 2 4 := fun t => c7390 h t _x11 _x17 _x27
  have h7 : ¬ p 2 7 := fun t => c7392 h t _x11 _x17 _x27
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1789 h h5 h1 t h3 h6 h7)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c7391 h h7 t _x11 _x17 _x27)
  exact c392 h h0 h9 _x11 h2 h8 _x17
theorem c7394 (_x15 : ¬ p 2 4) (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x11 : ¬ p 1 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c7389 h t _x27)
  have h1 : ¬ p 0 3 := fun t => c5541 h t h0
  have h2 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h3 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 1 7 := Classical.byContradiction (fun t => c2479 h t _x11 h5 h3 _x15 _x18)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c1789 h _x7 h1 t h3 _x15 _x18)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1967 h _x7 t h5 h4 _x15 _x18)
  exact c1390 h h8 _x1 h6 _x27 h2 h7
theorem c7395 (_x21 : p 3 6) (_x15 : p 2 4) (_x7 : ¬ p 0 7) (_x1 : p 0 1) (_x17 : p 2 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c7393 h t _x17 _x27
  have h1 : p 0 2 := Classical.byContradiction (fun t => c7389 h t _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 0 5 := fun t => c1604 h t h3 _x15 _x17 _x21 h2
  have h6 : ¬ p 4 7 := fun t => c2612 h _x17 _x15 t _x27 h2 _x21
  have h7 : ¬ p 1 3 := fun t => c142 h h3 _x1 t _x21 _x17 _x15
  have h8 : ¬ p 3 4 := fun t => c164 h h1 _x1 h4 _x21 t _x15
  exact c1285 h _x7 h5 h0 h7 h8 h6
theorem c7396 (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x17 : p 2 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c7393 h t _x17 _x27
  have h1 : p 0 2 := Classical.byContradiction (fun t => c7389 h t _x27)
  have h2 : ¬ p 0 3 := fun t => c5541 h t h1
  have h3 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 2 4 := Classical.byContradiction (fun t => c7394 h t _x7 _x18 _x1 h0 _x27)
  have h8 : ¬ p 3 6 := fun t => c7395 h t h7 _x7 _x1 _x17 _x27
  have h9 : p 1 7 := Classical.byContradiction (fun t => c1405 h _x7 h2 h8 h6 h0 t)
  have h10 : p 4 7 := Classical.byContradiction (fun t => c1981 h _x7 h2 h8 h6 h4 t)
  exact c948 h h3 h1 _x17 h5 h9 h10
theorem c7397 (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x17 : p 2 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c7393 h t _x17 _x27
  have h1 : p 0 2 := Classical.byContradiction (fun t => c7389 h t _x27)
  have h2 : ¬ p 0 3 := fun t => c5541 h t h1
  have h3 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h5 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h6 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h7 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h8 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h9 : p 0 7 := Classical.byContradiction (fun t => c7396 h t _x18 _x1 _x17 _x27)
  have h10 : ¬ p 3 6 := fun t => c1378 h h9 _x1 h7 t h3 _x27
  have h11 : ¬ p 2 5 := fun t => c994 h h9 _x1 h7 _x17 t _x27
  have h12 : p 3 7 := Classical.byContradiction (fun t => c2617 h _x18 h11 h6 h5 h10 t)
  have h13 : ¬ p 1 3 := fun t => c634 h h9 h1 _x17 h7 t h12
  have h14 : ¬ p 2 3 := fun t => c610 h h9 _x1 h7 _x17 t h12
  have h15 : p 0 6 := Classical.byContradiction (fun t => c1109 h t h2 h13 h0 h6 h5)
  have h16 : p 1 7 := Classical.byContradiction (fun t => c2389 h t h13 h10 h8 h11 _x18)
  have h17 : p 1 2 := Classical.byContradiction (fun t => c2071 h h13 t h11 h6 h5 h10)
  have h18 : p 4 7 := Classical.byContradiction (fun t => c2217 h h0 h13 h14 _x18 t h6)
  exact c970 h h15 h4 h18 h16 h17 _x17
theorem c7398 (_x1 : p 0 1) (_x17 : p 2 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c7393 h t _x17 _x27
  have h1 : p 0 2 := Classical.byContradiction (fun t => c7389 h t _x27)
  have h2 : ¬ p 0 3 := fun t => c5541 h t h1
  have h3 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h5 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h6 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h7 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h8 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h9 : p 2 7 := Classical.byContradiction (fun t => c7397 h t _x1 _x17 _x27)
  have h10 : ¬ p 4 7 := fun t => c924 h h4 _x1 h7 _x17 h9 t
  have h11 : ¬ p 1 3 := fun t => c2384 h h7 t h3 _x27 h9 _x17
  have h12 : ¬ p 0 5 := fun t => c996 h t _x1 h7 _x17 h9 _x27
  have h13 : ¬ p 3 4 := fun t => c1678 h h4 h1 h9 _x27 h3 t
  have h14 : p 1 7 := Classical.byContradiction (fun t => c1243 h h12 h2 h13 h10 t h0)
  have h15 : p 0 6 := Classical.byContradiction (fun t => c1109 h t h2 h11 h0 h6 h5)
  have h16 : p 1 4 := Classical.byContradiction (fun t => c1107 h h12 h2 h11 t h5 h8)
  exact c960 h h15 h4 h16 h14 h9 _x17
theorem c7399 (_x17 : p 2 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c7389 h t _x27)
  have h1 : ¬ p 0 3 := fun t => c5541 h t h0
  have h2 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h4 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h5 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : ¬ p 1 5 := fun t => c7393 h t _x17 _x27
  have h9 : ¬ p 0 1 := fun t => c7398 h t _x17 _x27
  have h10 : p 3 4 := Classical.byContradiction (fun t => c1091 h h1 h9 h8 h7 h4 t)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c1087 h h1 h9 h8 h5 h4 t)
  have h12 : ¬ p 2 7 := fun t => c1678 h h3 h0 t _x27 h2 h10
  have h13 : ¬ p 1 3 := fun t => c198 h h3 h0 _x17 h6 t h10
  have h14 : ¬ p 1 2 := fun t => c178 h h3 h0 t h6 h11 h10
  have h15 : p 0 6 := Classical.byContradiction (fun t => c1109 h t h1 h13 h8 h5 h4)
  have h16 : p 4 7 := Classical.byContradiction (fun t => c2443 h h8 h14 h12 t h4 h7)
  exact c2012 h h15 h3 h16 _x27 h2 h11
theorem c7400 (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c7399 h t _x27
  have h1 : p 0 2 := Classical.byContradiction (fun t => c7389 h t _x27)
  have h2 : ¬ p 0 3 := fun t => c5541 h t h1
  have h3 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h5 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h6 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h7 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h8 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h9 : p 3 4 := Classical.byContradiction (fun t => c1091 h h2 _x1 _x11 h8 h5 t)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c1087 h h2 _x1 _x11 h6 h5 t)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c393 h h2 _x1 _x11 h8 h0 t)
  have h12 : ¬ p 2 7 := fun t => c1678 h h4 h1 t _x27 h3 h9
  have h13 : ¬ p 1 2 := fun t => c178 h h4 h1 t h7 h10 h9
  have h14 : ¬ p 4 7 := fun t => c1640 h h4 h1 h11 h3 _x27 t
  exact c2443 h _x11 h13 h12 h14 h5 h8
theorem c7401 (_x18 : ¬ p 2 7) (_x11 : ¬ p 1 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c7400 h t _x11 _x27)
  have h1 : ¬ p 2 6 := fun t => c7399 h t _x27
  have h2 : p 0 2 := Classical.byContradiction (fun t => c7389 h t _x27)
  have h3 : ¬ p 0 3 := fun t => c5541 h t h2
  have h4 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h6 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h7 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h8 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h9 : p 1 7 := Classical.byContradiction (fun t => c2473 h t _x11 h7 h6 h1 _x18)
  have h10 : ¬ p 2 3 := fun t => c528 h h2 h0 h9 _x27 h4 t
  have h11 : ¬ p 3 4 := fun t => c1222 h h5 h0 h9 _x27 h4 t
  have h12 : p 1 3 := Classical.byContradiction (fun t => c2097 h _x11 t h10 h1 h6 h7)
  have h13 : p 0 7 := Classical.byContradiction (fun t => c1781 h t h3 h11 h6 h1 _x18)
  have h14 : p 1 4 := Classical.byContradiction (fun t => c2135 h _x11 t h11 h10 h1 h8)
  exact c1262 h h13 h5 h14 h12 h4 _x27
theorem c7402 (_x11 : ¬ p 1 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c7399 h t _x27
  have h1 : p 0 2 := Classical.byContradiction (fun t => c7389 h t _x27)
  have h2 : ¬ p 0 3 := fun t => c5541 h t h1
  have h3 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h5 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h6 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h7 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h8 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h9 : p 0 1 := Classical.byContradiction (fun t => c7400 h t _x11 _x27)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c7401 h t _x11 _x27)
  have h11 : ¬ p 3 4 := fun t => c1678 h h4 h1 h10 _x27 h3 t
  have h12 : ¬ p 1 3 := fun t => c500 h h1 h9 t h3 _x27 h10
  have h13 : p 2 4 := Classical.byContradiction (fun t => c2103 h _x11 h12 h11 t h0 h8)
  have h14 : p 1 2 := Classical.byContradiction (fun t => c2087 h h12 t h0 h8 h6 h11)
  have h15 : p 0 6 := Classical.byContradiction (fun t => c1109 h t h2 h12 _x11 h6 h5)
  have h16 : p 2 3 := Classical.byContradiction (fun t => c2097 h _x11 h12 t h0 h5 h6)
  have h17 : ¬ p 0 7 := fun t => c1718 h t h4 h13 h16 h3 _x27
  have h18 : ¬ p 4 7 := fun t => c972 h h15 h4 t h10 h14 h7
  have h19 : ¬ p 3 6 := fun t => c2374 h h7 h14 h10 _x27 h3 t
  exact c1981 h h17 h2 h19 h8 h6 h18
theorem c7403 (_x18 : p 2 7) (_x1 : p 0 1) (_x27 : p 5 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c7402 h t _x27)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c7389 h t _x27)
  have h2 : ¬ p 0 3 := fun t => c5541 h t h1
  have h3 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h5 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : ¬ p 1 4 := fun t => c876 h h4 h1 _x18 _x27 h0 t
  have h9 : ¬ p 1 3 := fun t => c500 h h1 _x1 t h3 _x27 _x18
  have h10 : ¬ p 0 6 := fun t => c1028 h t h1 _x18 _x27 h0 h6
  exact c1105 h h10 h2 h9 h8 h5 h7
theorem c7404 (_x6 : ¬ p 0 6) (_x9 : ¬ p 1 3) (_x1 : p 0 1) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c7403 h t _x1 _x27
  have h1 : ¬ p 2 6 := fun t => c7399 h t _x27
  have h2 : p 0 2 := Classical.byContradiction (fun t => c7389 h t _x27)
  have h3 : ¬ p 0 3 := fun t => c5541 h t h2
  have h4 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h6 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h7 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h8 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h9 : p 1 7 := Classical.byContradiction (fun t => c647 h _x6 h3 _x9 t h0 h1)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c1105 h _x6 h3 _x9 t h7 h8)
  have h11 : ¬ p 2 3 := fun t => c528 h h2 _x1 h9 _x27 h4 t
  have h12 : ¬ p 2 5 := fun t => c868 h h5 h2 t _x27 h9 h10
  exact c1565 h _x6 h3 h11 h12 h7 h6
theorem c7405 (_x6 : p 0 6) (_x1 : p 0 1) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c7403 h t _x1 _x27
  have h1 : p 1 5 := Classical.byContradiction (fun t => c7402 h t _x27)
  have h2 : ¬ p 2 6 := fun t => c7399 h t _x27
  have h3 : p 0 2 := Classical.byContradiction (fun t => c7389 h t _x27)
  have h4 : ¬ p 0 3 := fun t => c5541 h t h3
  have h5 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h7 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h8 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h9 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h10 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h11 : ¬ p 4 7 := fun t => c1484 h _x6 h6 t _x27 h1 h9
  have h12 : ¬ p 2 3 := fun t => c426 h _x6 h3 t h5 h1 h9
  have h13 : p 3 6 := Classical.byContradiction (fun t => c2581 h h0 h12 t h10 h8 h11)
  have h14 : p 0 7 := Classical.byContradiction (fun t => c1777 h t h4 h12 h2 h7 h11)
  exact c1378 h h14 _x1 h9 h13 h5 _x27
theorem c7406 (_x1 : p 0 1) (_x27 : p 5 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c7402 h t _x27)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c7389 h t _x27)
  have h2 : ¬ p 0 3 := fun t => c5541 h t h1
  have h3 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h5 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h6 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : ¬ p 2 7 := fun t => c7403 h t _x1 _x27
  have h9 : ¬ p 0 6 := fun t => c7405 h t _x1 _x27
  have h10 : p 1 3 := Classical.byContradiction (fun t => c7404 h h9 t _x1 _x27)
  have h11 : ¬ p 4 7 := fun t => c1184 h h4 _x1 h10 h3 _x27 t
  have h12 : p 2 3 := Classical.byContradiction (fun t => c1779 h h9 h2 t h8 h11 h5)
  have h13 : p 3 7 := Classical.byContradiction (fun t => c1985 h h9 h2 t h11 h6 h7)
  exact c516 h h1 _x1 h0 _x27 h13 h12
theorem c7407 (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x18 : ¬ p 2 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c7406 h t _x27
  have h1 : p 1 5 := Classical.byContradiction (fun t => c7402 h t _x27)
  have h2 : ¬ p 2 6 := fun t => c7399 h t _x27
  have h3 : p 0 2 := Classical.byContradiction (fun t => c7389 h t _x27)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h6 : ¬ p 4 7 := fun t => c1640 h h5 h3 _x14 h4 _x27 t
  have h7 : ¬ p 1 4 := fun t => c68 h h5 h3 _x14 h4 h1 t
  exact c919 h _x6 h0 h7 h6 _x18 h2
theorem c7408 (_x6 : ¬ p 0 6) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c7406 h t _x27
  have h1 : ¬ p 2 6 := fun t => c7399 h t _x27
  have h2 : p 0 2 := Classical.byContradiction (fun t => c7389 h t _x27)
  have h3 : ¬ p 0 3 := fun t => c5541 h t h2
  have h4 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h5 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h6 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : ¬ p 2 3 := fun t => c7407 h t _x6 _x18 _x27
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1569 h t h3 h8 h1 h5 h6)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c153 h h3 h0 t h5 h1 h8)
  have h11 : p 2 4 := Classical.byContradiction (fun t => c1561 h _x6 h3 h8 t h6 h7)
  exact c70 h h9 h2 h11 h10 _x9 h4
theorem c7409 (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x27 : p 5 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c7402 h t _x27)
  have h1 : ¬ p 2 6 := fun t => c7399 h t _x27
  have h2 : p 0 2 := Classical.byContradiction (fun t => c7389 h t _x27)
  have h3 : ¬ p 0 3 := fun t => c5541 h t h2
  have h4 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h6 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h7 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c7408 h t _x9 _x18 _x27)
  have h9 : ¬ p 4 7 := fun t => c1484 h h8 h5 t _x27 h0 h7
  have h10 : ¬ p 2 3 := fun t => c426 h h8 h2 t h4 h0 h7
  have h11 : ¬ p 0 7 := fun t => c1430 h t h8 h7 _x9 h4 _x27
  exact c1777 h h11 h3 h10 h1 h6 h9
theorem c7410 (_x6 : p 0 6) (_x18 : ¬ p 2 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c7409 h t _x18 _x27
  have h1 : ¬ p 0 1 := fun t => c7406 h t _x27
  have h2 : p 1 5 := Classical.byContradiction (fun t => c7402 h t _x27)
  have h3 : ¬ p 2 6 := fun t => c7399 h t _x27
  have h4 : p 0 2 := Classical.byContradiction (fun t => c7389 h t _x27)
  have h5 : ¬ p 0 3 := fun t => c5541 h t h4
  have h6 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h8 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h9 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h10 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h11 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h12 : ¬ p 4 7 := fun t => c1484 h _x6 h7 t _x27 h2 h10
  have h13 : ¬ p 2 3 := fun t => c426 h _x6 h4 t h6 h2 h10
  have h14 : p 1 7 := Classical.byContradiction (fun t => c2305 h t h0 h13 h3 h8 h12)
  have h15 : p 1 4 := Classical.byContradiction (fun t => c273 h h5 h1 t h12 _x18 h13)
  have h16 : p 3 6 := Classical.byContradiction (fun t => c2581 h _x18 h13 t h11 h9 h12)
  have h17 : p 3 7 := Classical.byContradiction (fun t => c2585 h h3 h13 t h12 h9 h11)
  exact c1344 h _x6 h7 h15 h14 h17 h16
theorem c7411 (_x18 : ¬ p 2 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c7406 h t _x27
  have h1 : ¬ p 2 6 := fun t => c7399 h t _x27
  have h2 : p 0 2 := Classical.byContradiction (fun t => c7389 h t _x27)
  have h3 : ¬ p 0 3 := fun t => c5541 h t h2
  have h4 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h6 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h7 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h8 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h9 : ¬ p 1 3 := fun t => c7409 h t _x18 _x27
  have h10 : ¬ p 0 6 := fun t => c7410 h t _x18 _x27
  have h11 : p 3 7 := Classical.byContradiction (fun t => c607 h h10 h0 h9 t _x18 h1)
  have h12 : ¬ p 2 3 := fun t => c7407 h t h10 _x18 _x27
  have h13 : p 1 7 := Classical.byContradiction (fun t => c647 h h10 h3 h9 t _x18 h1)
  have h14 : p 1 4 := Classical.byContradiction (fun t => c1105 h h10 h3 h9 t h7 h8)
  have h15 : ¬ p 0 5 := fun t => c1268 h t h5 h14 h13 h11 h4
  exact c1569 h h15 h3 h12 h1 h6 h7
theorem c7412 (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 0 4 := Classical.byContradiction (fun t => c7291 h t _x27)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c7349 h t _x27)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c7389 h t _x27)
  have h6 : ¬ p 0 3 := fun t => c5541 h t h5
  have h7 : ¬ p 2 6 := fun t => c7399 h t _x27
  have h8 : p 1 5 := Classical.byContradiction (fun t => c7402 h t _x27)
  have h9 : ¬ p 0 1 := fun t => c7406 h t _x27
  have h10 : p 2 7 := Classical.byContradiction (fun t => c7411 h t _x27)
  have h11 : ¬ p 1 4 := fun t => c876 h h3 h5 h10 _x27 h8 t
  have h12 : ¬ p 3 4 := fun t => c1678 h h3 h5 h10 _x27 h4 t
  have h13 : ¬ p 0 6 := fun t => c1028 h t h5 h10 _x27 h8 h1
  have h14 : p 1 2 := Classical.byContradiction (fun t => c221 h h13 h6 h12 h11 t h7)
  have h15 : p 3 6 := Classical.byContradiction (fun t => c1075 h h6 h9 h11 h2 h0 t)
  exact c2374 h h1 h14 h10 _x27 h4 h15
theorem c7413 (_x26 : ¬ p 5 6) (_x10 : ¬ p 1 4) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c1443 h _x6 _x1 _x10 t h0 _x26)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1441 h t _x1 _x10 _x24 _x26 h0)
  have h3 : ¬ p 0 5 := fun t => c1738 h t _x4 h1 _x18 _x14 _x20
  have h4 : p 2 4 := Classical.byContradiction (fun t => c687 h h3 _x1 _x10 t _x17 _x26)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1497 h _x6 h3 h0 t _x10 _x24)
  exact c356 h h2 _x4 h4 _x14 _x9 h5
theorem c7414 (_x5 : ¬ p 0 5) (_x12 : ¬ p 1 6) (_x13 : p 1 7) (_x10 : ¬ p 1 4) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x14 : p 2 3) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c1451 h _x5 _x1 _x12 _x24 t h0)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c693 h _x5 _x1 _x10 _x24 _x17 t)
  have h3 : ¬ p 0 2 := fun t => c304 h _x4 t _x14 _x9 _x13 h1
  have h4 : ¬ p 4 5 := fun t => c2214 h _x13 _x9 _x14 h2 t h1
  exact c749 h _x5 h3 _x17 _x12 _x10 h4
theorem c7415 (_x13 : p 1 7) (_x10 : ¬ p 1 4) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c7413 h t _x10 _x1 _x4 _x24 _x9 _x17 _x14 _x6 _x20 _x18)
  have h2 : ¬ p 1 6 := fun t => c2424 h _x13 t h1 _x20 _x14 _x18
  have h3 : p 0 5 := Classical.byContradiction (fun t => c7414 h t h2 _x13 _x10 _x1 _x4 _x24 _x9 _x17 _x14)
  have h4 : ¬ p 4 7 := fun t => c1738 h h3 _x4 t _x18 _x14 _x20
  have h5 : ¬ p 0 2 := fun t => c558 h h3 t _x18 _x13 _x9 _x20
  have h6 : p 3 7 := Classical.byContradiction (fun t => c1339 h _x6 _x3 t h4 _x10 h2)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c1903 h _x6 h5 t h0 h4 _x24)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c199 h _x3 h5 _x17 h2 _x10 t)
  exact c1732 h h3 _x4 h8 h6 _x18 h7
theorem c7416 (_x10 : ¬ p 1 4) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c7413 h t _x10 _x1 _x4 _x24 _x9 _x17 _x14 _x6 _x20 _x18)
  have h2 : ¬ p 1 7 := fun t => c7415 h t _x10 _x1 _x4 _x24 _x9 _x3 _x17 _x14 _x6 _x20 _x18
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1497 h _x6 t h0 h2 _x10 _x24)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c2457 h h2 _x10 _x24 _x17 t h0)
  have h5 : p 3 7 := Classical.byContradiction (fun t => c1335 h _x6 _x3 t h2 _x10 _x24)
  have h6 : p 4 5 := Classical.byContradiction (fun t => c1461 h _x6 _x1 h2 h0 t _x24)
  have h7 : ¬ p 4 7 := fun t => c1738 h h3 _x4 t _x18 _x14 _x20
  have h8 : ¬ p 1 6 := fun t => c2392 h t _x9 h5 _x18 h4 h1
  have h9 : ¬ p 2 4 := fun t => c1724 h h3 _x4 t _x18 h5 _x20
  have h10 : ¬ p 0 2 := fun t => c1672 h _x4 t _x18 h5 _x20 h6
  exact c943 h _x6 h10 h9 h7 h2 h8
theorem c7417 (_x16 : p 2 5) (_x10 : p 1 4) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c82 h _x4 t _x16 _x20 _x9 _x10
  have h2 : ¬ p 0 5 := fun t => c112 h t _x4 _x10 _x9 _x14 _x16
  have h3 : ¬ p 4 7 := fun t => c2232 h _x10 _x9 _x20 _x16 _x18 t
  exact c1907 h h2 h1 _x17 _x24 h3 h0
theorem c7418 (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x18 : p 2 7) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c7416 h t _x1 _x4 _x24 _x9 _x3 _x17 _x14 _x6 _x20 _x18)
  have h2 : ¬ p 0 7 := fun t => c352 h t _x4 h1 _x9 _x14 _x18
  have h3 : ¬ p 2 5 := fun t => c7417 h t h1 _x4 _x24 _x9 _x17 _x14 _x20 _x18
  have h4 : p 3 6 := Classical.byContradiction (fun t => c1857 h h2 _x3 t _x17 h3 h0)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c993 h h2 _x1 t _x17 h3 h0)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c1961 h h2 _x6 _x24 t h3 h0)
  have h7 : p 3 7 := Classical.byContradiction (fun t => c1867 h _x6 _x3 t h0 h3 _x17)
  exact c2328 h h5 h1 h6 _x18 h7 h4
theorem c7419 (_x10 : p 1 4) (_x1 : p 0 1) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c256 h _x4 _x1 _x9 _x14 _x18 t
  have h2 : ¬ p 0 7 := fun t => c352 h t _x4 _x10 _x9 _x14 _x18
  have h3 : ¬ p 2 5 := fun t => c7417 h t _x10 _x4 _x24 _x9 _x17 _x14 _x20 _x18
  have h4 : p 2 4 := Classical.byContradiction (fun t => c1961 h h2 _x6 _x24 t h3 h0)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c1903 h _x6 t h3 h0 h1 _x24)
  have h6 : p 4 5 := Classical.byContradiction (fun t => c1959 h h2 _x6 _x17 h3 t h1)
  exact c24 h h5 _x1 _x9 _x20 h6 h4
theorem c7420 (_x16 : ¬ p 2 5) (_x10 : ¬ p 1 4) (_x1 : p 0 1) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 7 := Classical.byContradiction (fun t => c2457 h t _x10 _x24 _x17 _x16 h0)
  have h2 : ¬ p 0 5 := fun t => c518 h t _x1 h1 _x18 _x14 _x20
  have h3 : ¬ p 3 4 := fun t => c278 h _x4 _x1 h1 _x18 _x14 t
  exact c1579 h h2 _x3 h3 _x24 _x17 _x16
theorem c7421 (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x18 : p 2 7) (_x20 : p 3 5) (_x9 : p 1 3) (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 1 := Classical.byContradiction (fun t => c7418 h t _x4 _x18 _x24 _x9 _x3 _x17 _x14 _x6 _x20)
  have h2 : ¬ p 1 4 := fun t => c7419 h t h1 _x4 _x24 _x9 _x17 _x14 _x6 _x20 _x18
  have h3 : p 2 5 := Classical.byContradiction (fun t => c7420 h t h2 h1 _x4 _x24 _x3 _x17 _x14 _x20 _x18)
  have h4 : ¬ p 4 5 := fun t => c16 h _x4 h1 _x9 _x14 h3 t
  have h5 : ¬ p 0 7 := fun t => c498 h t h1 _x9 _x20 h3 _x18
  have h6 : ¬ p 2 4 := fun t => c22 h _x4 h1 _x9 _x20 h3 t
  exact c1957 h h5 _x6 _x17 h6 h4 h0
theorem c7422 (_x15 : ¬ p 2 4) (_x11 : p 1 5) (_x7 : ¬ p 0 7) (_x10 : ¬ p 1 4) (_x4 : ¬ p 0 4) (_x9 : p 1 3) (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c1921 h _x7 _x4 _x15 _x17 t h0)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c979 h _x7 _x6 _x17 _x15 _x10 t)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c1957 h _x7 _x6 _x17 _x15 t h0)
  have h4 : ¬ p 3 6 := fun t => c2408 h h2 _x11 h1 t _x14 _x18
  have h5 : ¬ p 4 7 := fun t => c2218 h _x11 _x9 _x14 _x18 t h3
  exact c1785 h _x7 _x3 h4 _x17 _x15 h5
theorem c7423 (_x23 : p 4 5) (_x15 : p 2 4) (_x10 : ¬ p 1 4) (_x1 : p 0 1) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 7 := fun t => c2234 h t _x9 _x20 _x23 _x15 _x18
  have h2 : ¬ p 0 5 := fun t => c14 h t _x1 _x9 _x14 _x15 _x23
  exact c1497 h _x6 h2 h0 h1 _x10 _x24
theorem c7424 (_x16 : p 2 5) (_x10 : ¬ p 1 4) (_x1 : p 0 1) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 4 := fun t => c7421 h t _x24 _x18 _x20 _x9 _x3 _x17 _x14 _x6
  have h2 : ¬ p 0 7 := fun t => c498 h t _x1 _x9 _x20 _x16 _x18
  have h3 : p 1 5 := Classical.byContradiction (fun t => c1505 h h2 _x6 _x24 _x10 t h0)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c7422 h t h3 h2 _x10 h1 _x9 _x3 _x17 _x14 _x6 _x18)
  have h5 : ¬ p 4 5 := fun t => c7423 h t h4 _x10 _x1 _x24 _x9 _x14 _x6 _x20 _x18
  have h6 : p 3 6 := Classical.byContradiction (fun t => c1977 h h2 _x3 t _x24 h5 h0)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c1501 h h2 _x6 t _x10 h5 h0)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c1905 h h2 t _x17 _x24 h5 h0)
  exact c404 h h8 _x1 h7 h6 _x20 _x16
theorem c7425 (_x10 : ¬ p 1 4) (_x1 : p 0 1) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 4 := fun t => c7421 h t _x24 _x18 _x20 _x9 _x3 _x17 _x14 _x6
  have h2 : ¬ p 2 5 := fun t => c7424 h t _x10 _x1 _x24 _x9 _x3 _x17 _x14 _x6 _x20 _x18
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1929 h t h1 _x24 _x17 h2 h0)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c761 h _x6 h1 _x10 t h2 _x17)
  exact c510 h h3 _x1 h4 _x20 _x14 _x18
theorem c7426 (_x7 : p 0 7) (_x1 : p 0 1) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c7425 h t _x1 _x24 _x9 _x3 _x17 _x14 _x6 _x20 _x18)
  have h2 : ¬ p 3 4 := fun t => c270 h _x7 _x1 h1 t _x14 _x18
  have h3 : ¬ p 2 5 := fun t => c498 h _x7 _x1 _x9 _x20 t _x18
  have h4 : p 4 5 := Classical.byContradiction (fun t => c1577 h _x6 _x3 h2 t h3 _x17)
  have h5 : p 3 7 := Classical.byContradiction (fun t => c2625 h _x17 h3 h0 t h2 _x24)
  exact c1194 h _x7 _x1 h1 h4 _x20 h5
theorem c7427 (_x23 : p 4 5) (_x16 : p 2 5) (_x10 : p 1 4) (_x1 : p 0 1) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c2232 h _x10 _x9 _x20 _x16 _x18 t
  have h1 : ¬ p 3 7 := fun t => c2240 h _x10 _x9 t _x18 _x16 _x23
  have h2 : ¬ p 0 2 := fun t => c36 h t _x1 _x10 _x23 _x20 _x14
  exact c1767 h _x3 h2 _x17 _x24 h0 h1
theorem c7428 (_x1 : p 0 1) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 4 := fun t => c7421 h t _x24 _x18 _x20 _x9 _x3 _x17 _x14 _x6
  have h2 : p 1 4 := Classical.byContradiction (fun t => c7425 h t _x1 _x24 _x9 _x3 _x17 _x14 _x6 _x20 _x18)
  have h3 : ¬ p 0 7 := fun t => c7426 h t _x1 _x24 _x9 _x3 _x17 _x14 _x6 _x20 _x18
  have h4 : p 2 5 := Classical.byContradiction (fun t => c1929 h h3 h1 _x24 _x17 t h0)
  have h5 : ¬ p 4 5 := fun t => c7427 h t h4 h2 _x1 _x24 _x9 _x3 _x17 _x14 _x20 _x18
  have h6 : p 2 4 := Classical.byContradiction (fun t => c1957 h h3 _x6 _x17 t h5 h0)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c1977 h h3 _x3 t _x24 h5 h0)
  have h8 : p 3 7 := Classical.byContradiction (fun t => c1989 h _x6 _x3 t h0 h5 _x24)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c1905 h h3 t _x17 _x24 h5 h0)
  have h10 : ¬ p 0 5 := fun t => c70 h t h9 h6 h2 _x9 _x20
  have h11 : ¬ p 1 6 := fun t => c2130 h t h2 h6 h4 _x20 h7
  have h12 : ¬ p 1 7 := fun t => c2250 h t h2 h6 h4 _x20 h8
  exact c1475 h h10 h1 _x24 h11 h12 h0
theorem c7429 (_x23 : ¬ p 4 5) (_x11 : p 1 5) (_x7 : ¬ p 0 7) (_x10 : p 1 4) (_x24 : ¬ p 4 6) (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 4 := Classical.byContradiction (fun t => c1957 h _x7 _x6 _x17 t _x23 h0)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c1989 h _x6 _x3 t h0 _x23 _x24)
  exact c2252 h _x11 _x10 h1 _x18 h2 _x20
theorem c7430 (_x7 : ¬ p 0 7) (_x10 : p 1 4) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 1 := fun t => c7428 h t _x24 _x9 _x3 _x17 _x14 _x6 _x20 _x18
  have h2 : ¬ p 0 4 := fun t => c7421 h t _x24 _x18 _x20 _x9 _x3 _x17 _x14 _x6
  have h3 : p 2 5 := Classical.byContradiction (fun t => c1929 h _x7 h2 _x24 _x17 t h0)
  have h4 : ¬ p 4 7 := fun t => c2232 h _x10 _x9 _x20 h3 _x18 t
  have h5 : p 1 5 := Classical.byContradiction (fun t => c1447 h _x6 h1 t h0 h4 _x24)
  have h6 : p 4 5 := Classical.byContradiction (fun t => c7429 h t h5 _x7 _x10 _x24 _x3 _x17 _x6 _x20 _x18)
  have h7 : ¬ p 1 7 := fun t => c2264 h t _x10 h6 _x20 _x14 _x18
  have h8 : p 5 6 := Classical.byContradiction (fun t => c1463 h h2 h1 h7 h0 t _x24)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c1319 h _x3 h1 h7 h4 _x24 t)
  have h10 : p 2 4 := Classical.byContradiction (fun t => c933 h _x6 h1 h7 h4 t _x17)
  exact c2128 h h5 _x10 h10 _x14 h9 h8
theorem c7431 (_x13 : ¬ p 1 7) (_x10 : p 1 4) (_x1 : ¬ p 0 1) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c1463 h _x4 _x1 _x13 h0 t _x24)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c1005 h _x6 _x1 _x13 h0 t _x17)
  have h3 : ¬ p 4 7 := fun t => c2232 h _x10 _x9 _x20 h2 _x18 t
  have h4 : p 3 6 := Classical.byContradiction (fun t => c1319 h _x3 _x1 _x13 h3 _x24 t)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c933 h _x6 _x1 _x13 h3 t _x17)
  exact c2124 h _x10 _x9 h4 h1 h2 h5
theorem c7432 (_x15 : p 2 4) (_x22 : p 3 7) (_x23 : ¬ p 4 5) (_x7 : p 0 7) (_x10 : p 1 4) (_x1 : ¬ p 0 1) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c310 h _x7 t _x15 _x10 _x9 _x22
  have h1 : ¬ p 1 5 := fun t => c2252 h t _x10 _x15 _x18 _x22 _x20
  exact c703 h h0 _x1 h1 _x23 _x24 _x17
theorem c7433 (_x10 : p 1 4) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 1 := fun t => c7428 h t _x24 _x9 _x3 _x17 _x14 _x6 _x20 _x18
  have h2 : ¬ p 0 4 := fun t => c7421 h t _x24 _x18 _x20 _x9 _x3 _x17 _x14 _x6
  have h3 : p 0 7 := Classical.byContradiction (fun t => c7430 h t _x10 _x24 _x9 _x3 _x17 _x14 _x6 _x20 _x18)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c7431 h t _x10 h1 h2 _x24 _x9 _x3 _x17 _x6 _x20 _x18)
  have h5 : ¬ p 4 5 := fun t => c2264 h h4 _x10 t _x20 _x14 _x18
  have h6 : p 3 7 := Classical.byContradiction (fun t => c1989 h _x6 _x3 t h0 h5 _x24)
  have h7 : ¬ p 2 4 := fun t => c7432 h t h6 h5 h3 _x10 h1 _x24 _x9 _x17 _x20 _x18
  have h8 : p 1 5 := Classical.byContradiction (fun t => c701 h _x6 h1 t h5 h7 _x17)
  have h9 : ¬ p 4 7 := fun t => c2266 h h8 _x10 t _x18 _x14 _x20
  have h10 : ¬ p 0 2 := fun t => c546 h h3 t _x14 _x20 h8 h4
  have h11 : ¬ p 0 5 := fun t => c592 h h3 t h8 _x9 _x14 _x18
  exact c1907 h h11 h10 _x17 _x24 h9 h0
theorem c7434 (_x15 : ¬ p 2 4) (_x23 : ¬ p 4 5) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 1 := fun t => c7428 h t _x24 _x9 _x3 _x17 _x14 _x6 _x20 _x18
  have h2 : ¬ p 1 4 := fun t => c7433 h t _x24 _x9 _x3 _x17 _x14 _x6 _x20 _x18
  have h3 : p 2 5 := Classical.byContradiction (fun t => c689 h _x6 h1 h2 _x23 t _x17)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c1989 h _x6 _x3 t h0 _x23 _x24)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1461 h _x6 h1 t h0 _x23 _x24)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c701 h _x6 h1 t _x23 _x15 _x17)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c147 h _x3 h1 h2 _x15 _x17 t)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1957 h t _x6 _x17 _x15 _x23 h0)
  have h9 : ¬ p 0 2 := fun t => c546 h h8 t _x14 _x20 h6 h5
  have h10 : ¬ p 5 6 := fun t => c2390 h h5 _x9 h7 t h3 _x18
  have h11 : ¬ p 1 6 := fun t => c2400 h t h6 h3 _x18 h4 h7
  exact c719 h h9 h1 h11 h10 _x23 _x15
theorem c7435 (_x23 : ¬ p 4 5) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 4 := fun t => c7433 h t _x24 _x9 _x3 _x17 _x14 _x6 _x20 _x18
  have h2 : ¬ p 0 1 := fun t => c7428 h t _x24 _x9 _x3 _x17 _x14 _x6 _x20 _x18
  have h3 : p 1 7 := Classical.byContradiction (fun t => c1461 h _x6 h2 t h0 _x23 _x24)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c1989 h _x6 _x3 t h0 _x23 _x24)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c689 h _x6 h2 h1 _x23 t _x17)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c7434 h t _x23 _x24 _x9 _x3 _x17 _x14 _x6 _x20 _x18)
  have h7 : ¬ p 4 7 := fun t => c2230 h h3 _x9 _x20 h5 h6 t
  have h8 : p 1 5 := Classical.byContradiction (fun t => c1447 h _x6 h2 t h0 h7 _x24)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c1443 h _x6 h2 h1 h7 h0 t)
  have h10 : ¬ p 3 4 := fun t => c2272 h h3 h8 h5 h6 t h4
  have h11 : ¬ p 3 6 := fun t => c2408 h h3 h8 h9 t _x14 _x18
  have h12 : ¬ p 1 6 := fun t => c2424 h h3 t h9 _x20 _x14 _x18
  have h13 : p 1 2 := Classical.byContradiction (fun t => c131 h _x3 h2 t _x17 _x24 h10)
  have h14 : p 0 7 := Classical.byContradiction (fun t => c1305 h t h2 h12 h11 h10 h7)
  have h15 : p 0 5 := Classical.byContradiction (fun t => c2027 h _x6 t h0 h7 h10 h11)
  exact c590 h h14 h15 h8 h13 _x14 h4
theorem c7436 (_x15 : p 2 4) (_x23 : p 4 5) (_x10 : ¬ p 1 4) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x3 : ¬ p 0 3) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 7 := fun t => c2234 h t _x9 _x20 _x23 _x15 _x18
  have h2 : p 5 6 := Classical.byContradiction (fun t => c1467 h _x6 _x4 _x10 h1 h0 t)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1497 h _x6 t h0 h1 _x10 _x24)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c1335 h _x6 _x3 t h1 _x10 _x24)
  have h5 : ¬ p 3 6 := fun t => c2598 h _x18 _x15 _x23 h2 t h4
  have h6 : ¬ p 1 6 := fun t => c2090 h t _x9 _x14 _x15 _x23 h2
  have h7 : ¬ p 0 7 := fun t => c1750 h t h3 _x23 _x15 _x14 h4
  have h8 : ¬ p 1 5 := fun t => c2238 h t _x9 h4 _x18 _x15 _x23
  exact c1401 h h7 _x3 h5 h6 h8 h0
theorem c7437 (_x13 : ¬ p 1 7) (_x21 : p 3 6) (_x15 : ¬ p 2 4) (_x23 : p 4 5) (_x10 : ¬ p 1 4) (_x1 : ¬ p 0 1) (_x4 : ¬ p 0 4) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c1467 h _x6 _x4 _x10 _x13 h0 t)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c933 h _x6 _x1 _x13 t _x15 _x17)
  exact c2582 h _x18 _x14 _x21 h1 _x23 h2
theorem c7438 (_x26 : p 5 6) (_x13 : p 1 7) (_x21 : p 3 6) (_x23 : p 4 5) (_x1 : ¬ p 0 1) (_x24 : ¬ p 4 6) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c2408 h _x13 t _x26 _x21 _x14 _x18
  have h2 : ¬ p 4 7 := fun t => c2582 h _x18 _x14 _x21 _x26 _x23 t
  exact c1447 h _x6 _x1 h1 h0 h2 _x24
theorem c7439 (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x18 : p 2 7) (_x20 : p 3 5) (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) (_x14 : p 2 3) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 4 := fun t => c7421 h t _x24 _x18 _x20 _x9 _x3 _x17 _x14 _x6
  have h2 : ¬ p 0 1 := fun t => c7428 h t _x24 _x9 _x3 _x17 _x14 _x6 _x20 _x18
  have h3 : ¬ p 1 4 := fun t => c7433 h t _x24 _x9 _x3 _x17 _x14 _x6 _x20 _x18
  have h4 : p 4 5 := Classical.byContradiction (fun t => c7435 h t _x24 _x9 _x3 _x17 _x14 _x6 _x20 _x18)
  have h5 : ¬ p 2 4 := fun t => c7436 h t h4 h3 h1 _x24 _x9 _x3 _x14 _x6 _x20 _x18
  have h6 : p 3 6 := Classical.byContradiction (fun t => c147 h _x3 h2 h3 h5 _x17 t)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c7437 h t h6 h5 h4 h3 h2 h1 _x17 _x14 _x6 _x18)
  have h8 : ¬ p 5 6 := fun t => c7438 h t h7 h6 h4 h2 _x24 _x14 _x6 _x18
  have h9 : p 4 7 := Classical.byContradiction (fun t => c1443 h _x6 h2 h3 t h0 h8)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c685 h _x6 h2 h3 h5 t h8)
  exact c2214 h h7 _x9 _x14 h10 h4 h9
theorem c7440 (_x1 : ¬ p 0 1) (_x26 : ¬ p 5 6) (_x21 : p 3 6) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x24 : p 4 6) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c1443 h _x6 _x1 _x10 t h0 _x26)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c685 h _x6 _x1 _x10 _x15 t _x26)
  exact c2614 h _x18 h2 _x20 _x21 _x24 h1
theorem c7448 (_x24 : p 4 6) (_x26 : p 5 6) (_x5 : p 0 5) (_x9 : p 1 3) (_x15 : p 2 4) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 2 := fun t => c2064 h _x9 t _x15 _x24 _x26 _x20
  have h2 : ¬ p 1 5 := fun t => c2092 h t _x9 _x14 _x15 _x24 _x26
  have h3 : ¬ p 0 7 := fun t => c1952 h t _x5 _x26 _x24 _x15 _x18
  exact c1049 h h3 _x6 _x17 h1 h2 h0
theorem c7449 (_x5 : p 0 5) (_x25 : ¬ p 4 7) (_x23 : p 4 5) (_x9 : p 1 3) (_x15 : p 2 4) (_x10 : ¬ p 1 4) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 7 := fun t => c2234 h t _x9 _x20 _x23 _x15 _x18
  have h2 : ¬ p 0 1 := fun t => c14 h _x5 t _x9 _x14 _x15 _x23
  have h3 : p 5 6 := Classical.byContradiction (fun t => c1443 h _x6 h2 _x10 _x25 h0 t)
  have h4 : ¬ p 4 6 := fun t => c7448 h t h3 _x5 _x9 _x15 _x17 _x14 _x6 _x20 _x18
  have h5 : p 0 3 := Classical.byContradiction (fun t => c7439 h h4 _x9 _x18 _x20 _x6 t _x17 _x14)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c935 h t h2 h1 _x25 h4 _x17)
  exact c5541 h h5 h6
theorem c7450 (_x25 : ¬ p 4 7) (_x23 : p 4 5) (_x9 : p 1 3) (_x15 : p 2 4) (_x10 : ¬ p 1 4) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 7 := fun t => c2234 h t _x9 _x20 _x23 _x15 _x18
  have h2 : ¬ p 0 5 := fun t => c7449 h t _x25 _x23 _x9 _x15 _x10 _x17 _x14 _x6 _x20 _x18
  have h3 : p 1 2 := Classical.byContradiction (fun t => c1041 h _x6 h2 h0 h1 t _x17)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c1497 h _x6 h2 h0 h1 _x10 t)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c1499 h _x6 h2 h0 _x25 _x10 t)
  exact c2046 h h5 h3 _x14 _x20 _x23 h4
theorem c7451 (_x23 : p 4 5) (_x9 : p 1 3) (_x15 : p 2 4) (_x10 : ¬ p 1 4) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 7 := fun t => c2234 h t _x9 _x20 _x23 _x15 _x18
  have h2 : p 4 7 := Classical.byContradiction (fun t => c7450 h t _x23 _x9 _x15 _x10 _x17 _x14 _x6 _x20 _x18)
  have h3 : ¬ p 1 5 := fun t => c2218 h t _x9 _x14 _x18 h2 _x23
  have h4 : ¬ p 1 2 := fun t => c2204 h _x9 t _x18 h2 _x23 _x20
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1049 h t _x6 _x17 h4 h3 h0)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c1041 h _x6 t h0 h1 h4 _x17)
  exact c1746 h h5 h6 _x20 _x14 _x15 h2
theorem c7452 (_x7 : ¬ p 0 7) (_x25 : p 4 7) (_x23 : ¬ p 4 5) (_x9 : p 1 3) (_x10 : ¬ p 1 4) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 6 := Classical.byContradiction (fun t => c1501 h _x7 _x6 t _x10 _x23 h0)
  have h2 : ¬ p 4 6 := fun t => c2308 h h1 _x9 _x14 _x18 _x25 t
  have h3 : p 0 3 := Classical.byContradiction (fun t => c7439 h h2 _x9 _x18 _x20 _x6 t _x17 _x14)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c1905 h _x7 t _x17 h2 _x23 h0)
  exact c5541 h h3 h4
theorem c7453 (_x25 : p 4 7) (_x9 : p 1 3) (_x15 : p 2 4) (_x10 : ¬ p 1 4) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 5 := fun t => c7451 h t _x9 _x15 _x10 _x17 _x14 _x6 _x20 _x18
  have h2 : p 0 7 := Classical.byContradiction (fun t => c7452 h t _x25 h1 _x9 _x10 _x17 _x14 _x6 _x20 _x18)
  have h3 : ¬ p 0 5 := fun t => c1746 h h2 t _x20 _x14 _x15 _x25
  have h4 : ¬ p 0 1 := fun t => c254 h h2 t _x9 _x14 _x15 _x25
  have h5 : p 1 2 := Classical.byContradiction (fun t => c789 h _x6 h3 h1 _x10 t _x17)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c689 h _x6 h4 _x10 h1 t _x17)
  have h7 : ¬ p 0 3 := fun t => c326 h h2 t _x9 h5 _x15 _x25
  have h8 : ¬ p 1 7 := fun t => c2230 h t _x9 _x20 h6 _x15 _x25
  have h9 : p 4 6 := Classical.byContradiction (fun t => c7439 h t _x9 _x18 _x20 _x6 h7 _x17 _x14)
  have h10 : p 3 4 := Classical.byContradiction (fun t => c1239 h h3 h7 t _x10 h8 h0)
  have h11 : ¬ p 5 6 := fun t => c2064 h _x9 h5 _x15 h9 t _x20
  have h12 : ¬ p 0 4 := fun t => c1730 h h2 t h10 _x20 h6 _x18
  exact c1467 h _x6 h12 _x10 h8 h0 h11
theorem c7454 (_x24 : p 4 6) (_x7 : p 0 7) (_x12 : p 1 6) (_x8 : p 1 2) (_x25 : ¬ p 4 7) (_x9 : p 1 3) (_x15 : p 2 4) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c2064 h _x9 _x8 _x15 _x24 t _x20
  have h2 : ¬ p 0 1 := fun t => c926 h _x7 t _x12 _x24 _x15 _x18
  exact c1443 h _x6 h2 _x10 _x25 h0 h1
theorem c7455 (_x24 : ¬ p 4 6) (_x5 : ¬ p 0 5) (_x25 : ¬ p 4 7) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c7439 h _x24 _x9 _x18 _x20 _x6 t _x17 _x14)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c1907 h _x5 t _x17 _x24 _x25 h0)
  exact c5541 h h1 h2
theorem c7456 (_x5 : ¬ p 0 5) (_x9 : p 1 3) (_x15 : p 2 4) (_x10 : ¬ p 1 4) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c7453 h t _x9 _x15 _x10 _x17 _x14 _x6 _x20 _x18
  have h2 : ¬ p 4 5 := fun t => c7451 h t _x9 _x15 _x10 _x17 _x14 _x6 _x20 _x18
  have h3 : p 1 2 := Classical.byContradiction (fun t => c789 h _x6 _x5 h2 _x10 t _x17)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c1499 h _x6 _x5 h0 h1 _x10 t)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c7455 h t _x5 h1 _x9 _x17 _x14 _x6 _x20 _x18)
  have h6 : ¬ p 5 6 := fun t => c2064 h _x9 h3 _x15 h5 t _x20
  have h7 : ¬ p 1 5 := fun t => c2154 h h4 t _x20 _x14 _x15 h5
  have h8 : ¬ p 0 7 := fun t => c7454 h h5 t h4 h3 h1 _x9 _x15 _x10 _x6 _x20 _x18
  exact c1509 h h8 _x6 h6 h7 _x10 h1
theorem c7457 (_x7 : ¬ p 0 7) (_x9 : p 1 3) (_x15 : p 2 4) (_x10 : ¬ p 1 4) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c7453 h t _x9 _x15 _x10 _x17 _x14 _x6 _x20 _x18
  have h2 : ¬ p 4 5 := fun t => c7451 h t _x9 _x15 _x10 _x17 _x14 _x6 _x20 _x18
  have h3 : p 2 5 := Classical.byContradiction (fun t => c1959 h _x7 _x6 _x17 t h2 h1)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c1501 h _x7 _x6 t _x10 h2 h0)
  have h5 : ¬ p 4 6 := fun t => c2110 h h4 _x9 _x20 h3 _x15 t
  have h6 : p 0 3 := Classical.byContradiction (fun t => c7439 h h5 _x9 _x18 _x20 _x6 t _x17 _x14)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c1905 h _x7 t _x17 h5 h2 h0)
  exact c5541 h h6 h7
theorem c7458 (_x9 : p 1 3) (_x15 : p 2 4) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c7453 h t _x9 _x15 _x10 _x17 _x14 _x6 _x20 _x18
  have h2 : p 0 5 := Classical.byContradiction (fun t => c7456 h t _x9 _x15 _x10 _x17 _x14 _x6 _x20 _x18)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c7457 h t _x9 _x15 _x10 _x17 _x14 _x6 _x20 _x18)
  have h4 : ¬ p 3 4 := fun t => c1748 h h3 h2 _x20 t _x15 _x18
  have h5 : ¬ p 1 2 := fun t => c598 h h3 h2 _x20 _x9 t _x18
  have h6 : ¬ p 1 5 := fun t => c592 h h3 h2 t _x9 _x14 _x18
  have h7 : p 0 3 := Classical.byContradiction (fun t => c221 h _x6 t h4 _x10 h5 _x17)
  have h8 : p 5 6 := Classical.byContradiction (fun t => c2439 h _x10 h5 _x17 t h0 h1)
  exact c4142 h h5 h1 h6 h0 _x17 _x15 h8 h4 h2 h7
theorem c7459 (_x8 : ¬ p 1 2) (_x19 : ¬ p 3 4) (_x23 : ¬ p 4 5) (_x2 : ¬ p 0 2) (_x7 : p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c2087 h _x9 _x8 _x17 t _x23 _x19)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c237 h _x6 t _x19 _x9 _x8 _x17)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c2195 h _x9 _x8 t h0 _x25 _x19)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c169 h _x6 _x2 _x8 _x9 _x19 t)
  exact c1934 h _x7 h2 h4 h1 h3 _x18
theorem c7460 (_x26 : p 5 6) (_x11 : ¬ p 1 5) (_x8 : p 1 2) (_x19 : ¬ p 3 4) (_x5 : p 0 5) (_x7 : p 0 7) (_x25 : ¬ p 4 7) (_x14 : p 2 3) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 6 := fun t => c1880 h _x7 _x5 _x26 t _x14 _x18
  have h2 : ¬ p 1 6 := fun t => c1038 h _x7 _x5 _x26 t _x8 _x18
  exact c2555 h h2 _x11 h0 _x25 _x19 h1
theorem c7461 (_x5 : p 0 5) (_x3 : p 0 3) (_x7 : p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 5 := fun t => c1706 h _x7 _x3 _x20 t _x15 _x18
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : ¬ p 3 4 := fun t => c1748 h _x7 _x5 _x20 t _x15 _x18
  have h4 : p 1 2 := Classical.byContradiction (fun t => c7459 h t h3 h1 h2 _x7 _x25 _x9 _x17 _x6 _x18)
  have h5 : ¬ p 1 7 := fun t => c600 h _x7 _x5 _x20 _x14 h4 t
  have h6 : ¬ p 1 5 := fun t => c582 h _x7 _x3 _x20 t h4 _x18
  have h7 : ¬ p 5 6 := fun t => c7460 h t h6 h4 h3 _x5 _x7 _x25 _x14 _x18
  have h8 : p 0 1 := Classical.byContradiction (fun t => c1457 h _x6 t h5 _x25 h1 h7)
  have h9 : p 4 6 := Classical.byContradiction (fun t => c2497 h h5 _x9 h3 t h7 h0)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c2499 h t _x9 h3 _x25 h0 h7)
  exact c926 h _x7 h8 h10 h9 _x15 _x18
theorem c7462 (_x3 : p 0 3) (_x7 : p 0 7) (_x25 : ¬ p 4 7) (_x15 : p 2 4) (_x10 : ¬ p 1 4) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 3 := fun t => c7458 h t _x15 _x18 _x10 _x17 _x14 _x6 _x20
  have h2 : ¬ p 4 5 := fun t => c1706 h _x7 _x3 _x20 t _x15 _x18
  have h3 : ¬ p 0 5 := fun t => c7461 h t _x3 _x7 _x25 h1 _x15 _x17 _x14 _x6 _x20 _x18
  have h4 : p 3 6 := Classical.byContradiction (fun t => c1173 h _x6 h3 h2 _x10 h1 t)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c789 h _x6 h3 h2 _x10 t _x17)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c1499 h _x6 h3 h0 _x25 _x10 t)
  exact c654 h _x7 _x3 h4 h6 h5 _x18
theorem c7463 (_x7 : p 0 7) (_x25 : ¬ p 4 7) (_x15 : p 2 4) (_x10 : ¬ p 1 4) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 3 := fun t => c7458 h t _x15 _x18 _x10 _x17 _x14 _x6 _x20
  have h2 : ¬ p 0 3 := fun t => c7462 h t _x7 _x25 _x15 _x10 _x17 _x14 _x6 _x20 _x18
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1227 h t h2 h1 _x10 _x25 h0)
  have h4 : ¬ p 3 4 := fun t => c1748 h _x7 h3 _x20 t _x15 _x18
  have h5 : p 1 2 := Classical.byContradiction (fun t => c221 h _x6 h2 h4 _x10 t _x17)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c1971 h _x6 h2 h4 _x25 h0 t)
  have h7 : ¬ p 1 7 := fun t => c600 h _x7 h3 _x20 _x14 h5 t
  have h8 : ¬ p 4 6 := fun t => c1952 h _x7 h3 h6 t _x15 _x18
  exact c1323 h _x6 h2 h1 h7 _x25 h8
theorem c7464 (_x10 : ¬ p 1 4) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 6 := Classical.byContradiction (fun t => c1361 h _x7 _x6 t _x9 _x10 _x25)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c1225 h _x7 _x3 _x9 _x10 t h0)
  have h3 : ¬ p 1 6 := fun t => c2058 h t _x8 _x15 h2 _x20 h1
  have h4 : p 4 6 := Classical.byContradiction (fun t => c1321 h _x7 _x3 _x9 h3 t _x25)
  have h5 : p 3 7 := Classical.byContradiction (fun t => c1339 h _x6 _x3 t _x25 _x10 h3)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c1393 h _x7 _x3 _x9 h3 t h0)
  exact c2606 h _x18 _x15 h4 h6 _x20 h5
theorem c7465 (_x8 : p 1 2) (_x5 : p 0 5) (_x3 : ¬ p 0 3) (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c7464 h t _x8 _x3 _x7 _x25 _x9 _x15 _x6 _x20 _x18)
  have h2 : ¬ p 0 1 := fun t => c26 h _x5 t h1 _x15 _x14 _x20
  have h3 : ¬ p 0 4 := fun t => c110 h _x5 t h1 _x8 _x14 _x20
  have h4 : p 1 5 := Classical.byContradiction (fun t => c1231 h h3 _x3 _x9 t h0 _x25)
  have h5 : ¬ p 3 7 := fun t => c2252 h h4 h1 _x15 _x18 t _x20
  have h6 : p 5 6 := Classical.byContradiction (fun t => c1371 h _x6 h2 _x9 h5 h0 t)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c1299 h _x6 h2 _x9 h5 _x25 t)
  exact c2048 h h1 _x8 _x14 _x20 h6 h7
theorem c7466 (_x8 : ¬ p 1 2) (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c1049 h _x7 _x6 _x17 _x8 t h0)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c665 h _x7 _x6 _x17 _x8 _x9 t)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c977 h _x7 _x6 _x17 _x8 t _x25)
  exact c2252 h h1 h3 _x15 _x18 h2 _x20
end A5.SixCert
