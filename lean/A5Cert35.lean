import A5Cert34
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c7056 (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 2 7 := Classical.byContradiction (fun t => c7035 h t _x4 _x21 _x24 _x27)
  have h4 : ¬ p 0 7 := fun t => c7040 h t _x4 _x21 _x24 _x27
  have h5 : ¬ p 1 7 := fun t => c7044 h t _x4 _x21 _x24 _x27
  have h6 : ¬ p 2 6 := fun t => c7046 h t _x4 _x21 _x24 _x27
  have h7 : p 3 4 := Classical.byContradiction (fun t => c7051 h t _x4 _x21 _x24 _x27)
  have h8 : ¬ p 0 5 := fun t => c7055 h t _x4 _x21 _x24 _x27
  have h9 : p 1 2 := Classical.byContradiction (fun t => c1039 h h4 h8 h2 h6 t h5)
  have h10 : ¬ p 3 7 := fun t => c2298 h h1 h9 h3 t h7 _x24
  have h11 : p 1 4 := Classical.byContradiction (fun t => c2525 h h5 t h0 h2 _x21 h10)
  have h12 : p 0 1 := Classical.byContradiction (fun t => c1387 h h8 t h5 h10 _x21 h2)
  have h13 : p 2 5 := Classical.byContradiction (fun t => c1869 h h4 h8 t h6 _x21 h10)
  have h14 : p 2 3 := Classical.byContradiction (fun t => c1877 h h4 h8 h2 h6 t h10)
  have h15 : ¬ p 3 5 := fun t => c2206 h h11 h9 h3 _x27 t h7
  have h16 : ¬ p 4 7 := fun t => c800 h _x4 h12 h9 h13 _x27 t
  have h17 : ¬ p 0 6 := fun t => c122 h t h12 h9 h14 h7 _x24
  exact c2031 h h4 h17 _x21 h15 h0 h16
theorem c7057 (_x5 : ¬ p 0 5) (_x17 : ¬ p 2 6) (_x13 : ¬ p 1 7) (_x7 : ¬ p 0 7) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 0 4 := fun t => c7056 h t _x21 _x24 _x27
  have h3 : p 2 7 := Classical.byContradiction (fun t => c1925 h _x7 h2 h0 h1 _x17 t)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c1997 h _x7 h2 h0 h1 _x21 t)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c1423 h _x7 _x5 h1 _x21 t _x13)
  have h7 : ¬ p 2 4 := fun t => c2320 h h5 h6 h4 h3 t _x24
  have h8 : p 2 3 := Classical.byContradiction (fun t => c1599 h _x5 h2 h7 t _x21 h1)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c1949 h _x7 _x5 h1 _x17 h7 t)
  exact c2308 h h5 h6 h8 h3 h9 _x24
theorem c7058 (_x17 : ¬ p 2 6) (_x13 : ¬ p 1 7) (_x7 : ¬ p 0 7) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : ¬ p 0 4 := fun t => c7056 h t _x21 _x24 _x27
  have h3 : p 3 7 := Classical.byContradiction (fun t => c1997 h _x7 h2 h1 h0 _x21 t)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c1925 h _x7 h2 h1 h0 _x17 t)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c7057 h t _x17 _x13 _x7 _x21 _x24 _x27)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c7052 h t h6 _x17 _x13 _x7 h5 _x21 _x27)
  have h8 : ¬ p 0 1 := fun t => c1452 h h6 t h4 _x24 h7 _x27
  have h9 : p 1 3 := Classical.byContradiction (fun t => c1067 h h2 h8 t _x21 h0 h1)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c683 h h2 h8 t _x17 h0 h1)
  have h11 : ¬ p 0 6 := fun t => c1428 h t h6 _x27 h3 h9 h4
  have h12 : ¬ p 2 4 := fun t => c2320 h h4 h9 h3 h5 t _x24
  have h13 : ¬ p 2 3 := fun t => c2308 h h4 h9 t h5 h7 _x24
  have h14 : ¬ p 3 4 := fun t => c2298 h h4 h10 h5 h3 t _x24
  exact c6444 h h11 h13 h1 h14 h12 h0
theorem c7059 (_x5 : p 0 5) (_x18 : p 2 7) (_x17 : p 2 6) (_x22 : p 3 7) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c7056 h t _x21 _x24 _x27
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 0 1 := fun t => c996 h _x5 t h2 _x17 _x18 _x27
  have h5 : p 1 3 := Classical.byContradiction (fun t => c1067 h h0 h4 t _x21 h3 h1)
  have h6 : ¬ p 3 5 := fun t => c2384 h h2 h5 t _x27 _x18 _x17
  have h7 : ¬ p 0 6 := fun t => c1428 h t _x5 _x27 _x22 h5 h2
  have h8 : ¬ p 2 4 := fun t => c2320 h h2 h5 _x22 _x18 t _x24
  have h9 : ¬ p 2 5 := fun t => c2396 h h2 h5 _x22 _x27 t _x17
  exact c1601 h h7 h0 h8 h9 h6 _x21
theorem c7060 (_x18 : p 2 7) (_x13 : ¬ p 1 7) (_x7 : ¬ p 0 7) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c7058 h t _x13 _x7 _x21 _x24 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : ¬ p 0 4 := fun t => c7056 h t _x21 _x24 _x27
  have h4 : p 3 7 := Classical.byContradiction (fun t => c1997 h _x7 h3 h2 h1 _x21 t)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 0 5 := fun t => c7059 h t _x18 h0 h4 _x21 _x24 _x27
  have h7 : p 1 3 := Classical.byContradiction (fun t => c1423 h _x7 h6 h1 _x21 t _x13)
  have h8 : ¬ p 1 4 := fun t => c2322 h t h7 h4 _x18 h0 _x24
  have h9 : ¬ p 2 4 := fun t => c2320 h h5 h7 h4 _x18 t _x24
  have h10 : ¬ p 2 5 := fun t => c2396 h h5 h7 h4 _x27 t h0
  exact c907 h _x7 h6 h10 h9 h8 _x13
theorem c7061 (_x11 : ¬ p 1 5) (_x18 : ¬ p 2 7) (_x13 : ¬ p 1 7) (_x7 : ¬ p 0 7) (_x4 : ¬ p 0 4) (_x21 : ¬ p 3 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 0 2 := Classical.byContradiction (fun t => c871 h _x4 t _x18 _x13 _x11 h0)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c1405 h _x7 t _x21 h1 _x11 _x13)
  exact c5541 h h3 h2
theorem c7062 (_x13 : ¬ p 1 7) (_x7 : ¬ p 0 7) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : ¬ p 0 4 := fun t => c7056 h t _x21 _x24 _x27
  have h3 : p 3 7 := Classical.byContradiction (fun t => c1997 h _x7 h2 h1 h0 _x21 t)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c7058 h t _x13 _x7 _x21 _x24 _x27)
  have h6 : ¬ p 2 7 := fun t => c7060 h t _x13 _x7 _x21 _x24 _x27
  have h7 : p 1 5 := Classical.byContradiction (fun t => c7061 h t h6 _x13 _x7 h2 _x21 _x27)
  have h8 : ¬ p 3 4 := fun t => c2554 h h4 h7 _x27 h3 t _x24
  have h9 : ¬ p 2 3 := fun t => c2412 h h4 h7 _x27 h3 t h5
  have h10 : p 0 1 := Classical.byContradiction (fun t => c277 h h2 t _x13 h6 h9 h8)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c2581 h h6 h9 _x21 h0 h1 t)
  have h12 : p 0 5 := Classical.byContradiction (fun t => c1751 h _x7 t h1 h8 h9 h6)
  exact c1452 h h12 h10 h4 _x24 h11 _x27
theorem c7063 (_x14 : ¬ p 2 3) (_x18 : ¬ p 2 7) (_x17 : p 2 6) (_x7 : ¬ p 0 7) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c7056 h t _x21 _x24 _x27
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 4 7 := Classical.byContradiction (fun t => c2581 h _x18 _x14 _x21 h2 h1 t)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c1523 h h0 t _x14 _x21 h2 h1)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c1879 h _x7 t h2 _x21 _x14 _x18)
  exact c1908 h h5 h4 _x17 _x24 h3 _x27
theorem c7064 (_x18 : ¬ p 2 7) (_x17 : p 2 6) (_x7 : ¬ p 0 7) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c7062 h t _x7 _x21 _x24 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : ¬ p 0 4 := fun t => c7056 h t _x21 _x24 _x27
  have h4 : p 3 7 := Classical.byContradiction (fun t => c1997 h _x7 h3 h2 h1 _x21 t)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c7063 h t _x18 _x17 _x7 _x21 _x24 _x27)
  have h7 : ¬ p 3 5 := fun t => c2414 h h0 h5 _x17 h6 t _x27
  have h8 : ¬ p 1 4 := fun t => c2334 h h0 t _x24 _x17 h6 h4
  have h9 : ¬ p 1 5 := fun t => c2412 h h5 t _x27 h4 h6 _x17
  have h10 : p 0 6 := Classical.byContradiction (fun t => c1145 h t h3 h8 h9 h7 _x21)
  have h11 : p 0 3 := Classical.byContradiction (fun t => c1139 h h3 t _x21 h1 h9 h8)
  have h12 : p 1 2 := Classical.byContradiction (fun t => c893 h _x7 h3 h2 h9 t _x18)
  exact c658 h h10 h11 h4 h0 h12 _x17
theorem c7065 (_x14 : p 2 3) (_x17 : p 2 6) (_x7 : ¬ p 0 7) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : ¬ p 0 4 := fun t => c7056 h t _x21 _x24 _x27
  have h3 : p 3 7 := Classical.byContradiction (fun t => c1997 h _x7 h2 h1 h0 _x21 t)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c7064 h t _x17 _x7 _x21 _x24 _x27)
  have h5 : ¬ p 0 5 := fun t => c7059 h t h4 _x17 h3 _x21 _x24 _x27
  have h6 : p 1 7 := Classical.byContradiction (fun t => c7062 h t _x7 _x21 _x24 _x27)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h8 : ¬ p 3 4 := fun t => c2352 h h6 h7 _x24 t _x14 h4
  have h9 : ¬ p 1 4 := fun t => c2334 h h6 t _x24 _x17 _x14 h3
  have h10 : ¬ p 1 5 := fun t => c2412 h h7 t _x27 h3 _x14 _x17
  have h11 : p 0 1 := Classical.byContradiction (fun t => c1089 h h2 t h10 h0 _x21 h8)
  have h12 : p 4 7 := Classical.byContradiction (fun t => c2021 h _x7 h5 h0 _x21 h8 t)
  have h13 : p 0 3 := Classical.byContradiction (fun t => c1139 h h2 t _x21 h0 h10 h9)
  exact c1312 h h13 h11 h7 _x24 h12 h3
theorem c7066 (_x17 : p 2 6) (_x7 : ¬ p 0 7) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c7062 h t _x7 _x21 _x24 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : ¬ p 0 4 := fun t => c7056 h t _x21 _x24 _x27
  have h4 : p 3 7 := Classical.byContradiction (fun t => c1997 h _x7 h3 h2 h1 _x21 t)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c7064 h t _x17 _x7 _x21 _x24 _x27)
  have h7 : ¬ p 0 5 := fun t => c7059 h t h6 _x17 h4 _x21 _x24 _x27
  have h8 : ¬ p 2 3 := fun t => c7065 h t _x17 _x7 _x21 _x24 _x27
  have h9 : p 0 2 := Classical.byContradiction (fun t => c1523 h h3 t h8 _x21 h1 h2)
  have h10 : p 2 4 := Classical.byContradiction (fun t => c1599 h h7 h3 t h8 _x21 h1)
  have h11 : ¬ p 0 3 := fun t => c5541 h t h9
  have h12 : ¬ p 1 5 := fun t => c2482 h h5 t _x27 h6 h10 _x24
  have h13 : ¬ p 2 5 := fun t => c2490 h h0 h5 _x24 h10 t _x27
  have h14 : ¬ p 3 4 := fun t => c2344 h h0 h5 _x17 h10 t h4
  have h15 : p 4 7 := Classical.byContradiction (fun t => c1981 h _x7 h11 _x21 h1 h2 t)
  have h16 : p 0 1 := Classical.byContradiction (fun t => c37 h h3 t h12 h13 h8 h14)
  exact c936 h h9 h16 h0 h15 _x24 _x17
theorem c7067 (_x14 : ¬ p 2 3) (_x17 : ¬ p 2 6) (_x4 : ¬ p 0 4) (_x21 : ¬ p 3 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c1571 h _x4 t _x14 _x17 h1 h0)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c1523 h _x4 t _x14 _x21 h1 h0)
  exact c5541 h h2 h3
theorem c7068 (_x3 : p 0 3) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x14 : p 2 3) (_x18 : p 2 7) (_x13 : p 1 7) (_x4 : ¬ p 0 4) (_x21 : ¬ p 3 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 2 5 := Classical.byContradiction (fun t => c6419 h t _x21 _x19 _x4 _x15 h0)
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : ¬ p 0 1 := fun t => c526 h _x3 t _x13 _x27 h1 _x14
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1527 h t h2 _x15 _x19 _x21 h0)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c1089 h _x4 h3 t h0 _x21 _x19)
  exact c580 h h4 _x3 _x14 _x18 _x13 h5
theorem c7069 (_x7 : ¬ p 0 7) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c7056 h t _x21 _x24 _x27
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 3 7 := Classical.byContradiction (fun t => c1997 h _x7 h0 h1 h3 _x21 t)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c7062 h t _x7 _x21 _x24 _x27)
  have h6 : ¬ p 2 6 := fun t => c7066 h t _x7 _x21 _x24 _x27
  have h7 : p 2 7 := Classical.byContradiction (fun t => c1925 h _x7 h0 h1 h3 h6 t)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c7067 h t h6 h0 _x21 _x27)
  have h9 : ¬ p 3 4 := fun t => c2352 h h5 h2 _x24 t h8 h7
  have h10 : ¬ p 2 4 := fun t => c2350 h h5 h2 _x24 t h8 h4
  have h11 : ¬ p 0 3 := fun t => c7068 h t h10 h9 h8 h7 h5 h0 _x21 _x27
  have h12 : p 0 2 := Classical.byContradiction (fun t => c1531 h h11 t h10 h1 h3 _x21)
  have h13 : p 4 7 := Classical.byContradiction (fun t => c1981 h _x7 h11 _x21 h3 h1 t)
  have h14 : p 0 5 := Classical.byContradiction (fun t => c1589 h t h11 _x21 h6 h10 h1)
  have h15 : ¬ p 0 6 := fun t => c632 h t h12 h8 h4 h5 h2
  have h16 : ¬ p 0 1 := fun t => c1452 h h14 t h2 _x24 h13 _x27
  have h17 : ¬ p 1 2 := fun t => c2284 h h2 t h8 h4 h13 _x24
  exact c673 h h15 h16 h17 h10 h1 h3
theorem c7070 (_x13 : p 1 7) (_x18 : p 2 7) (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c7056 h t _x21 _x24 _x27
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : p 2 5 := Classical.byContradiction (fun t => c1591 h h0 _x3 _x21 _x17 t h1)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c7067 h t _x17 h0 _x21 _x27)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c7069 h t _x21 _x24 _x27)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 2 4 := fun t => c2490 h _x13 h5 _x24 t h2 _x27
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1589 h t _x3 _x21 _x17 h7 h1)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c1587 h h0 _x3 t h6 _x17 h7)
  have h10 : ¬ p 0 1 := fun t => c518 h h8 t _x13 _x18 h3 h9
  have h11 : ¬ p 1 3 := fun t => c596 h h4 h8 h2 h3 t _x13
  exact c1067 h h0 h10 h11 _x21 h6 h1
theorem c7071 (_x1 : ¬ p 0 1) (_x5 : p 0 5) (_x13 : ¬ p 1 7) (_x18 : p 2 7) (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x21 : ¬ p 3 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : p 2 5 := Classical.byContradiction (fun t => c1591 h _x4 _x3 _x21 _x17 t h0)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c7067 h t _x17 _x4 _x21 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c1067 h _x4 _x1 t _x21 h3 h0)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c683 h _x4 _x1 t _x17 h3 h0)
  have h6 : ¬ p 1 5 := fun t => c592 h _x7 _x5 t h4 h2 _x18
  have h7 : ¬ p 3 7 := fun t => c594 h _x7 _x5 h1 h5 h4 t
  exact c1255 h _x4 _x3 h7 _x13 h6 h0
theorem c7072 (_x5 : p 0 5) (_x18 : p 2 7) (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c7070 h t _x18 _x3 _x17 _x21 _x24 _x27
  have h1 : ¬ p 0 4 := fun t => c7056 h t _x21 _x24 _x27
  have h2 : p 2 3 := Classical.byContradiction (fun t => c7067 h t _x17 h1 _x21 _x27)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c7069 h t _x21 _x24 _x27)
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 0 1 := Classical.byContradiction (fun t => c7071 h t _x5 h0 _x18 _x3 _x17 h3 h1 _x21 _x27)
  have h8 : ¬ p 4 7 := fun t => c1452 h _x5 h7 h5 _x24 t _x27
  have h9 : ¬ p 1 3 := fun t => c496 h _x5 h7 t h2 _x18 _x27
  exact c2509 h h0 h9 _x21 h6 h4 h8
theorem c7073 (_x18 : p 2 7) (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c7056 h t _x21 _x24 _x27
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : p 2 5 := Classical.byContradiction (fun t => c1591 h h0 _x3 _x21 _x17 t h1)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c7069 h t _x21 _x24 _x27)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 1 7 := fun t => c7070 h t _x18 _x3 _x17 _x21 _x24 _x27
  have h7 : ¬ p 0 5 := fun t => c7072 h t _x18 _x3 _x17 _x21 _x24 _x27
  have h8 : p 2 4 := Classical.byContradiction (fun t => c1589 h h7 _x3 _x21 _x17 t h1)
  have h9 : ¬ p 1 5 := fun t => c2482 h h4 t _x27 _x18 h8 _x24
  have h10 : ¬ p 0 6 := fun t => c1962 h h3 t _x24 h8 h2 _x27
  have h11 : p 3 7 := Classical.byContradiction (fun t => c1255 h h0 _x3 t h6 h9 h1)
  have h12 : p 1 4 := Classical.byContradiction (fun t => c1139 h h0 _x3 _x21 h5 h9 t)
  have h13 : p 1 3 := Classical.byContradiction (fun t => c1157 h h10 h0 h1 h9 t _x21)
  exact c2244 h h12 h13 h11 _x27 h2 h8
theorem c7074 (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c7069 h t _x21 _x24 _x27)
  have h1 : ¬ p 0 4 := fun t => c7056 h t _x21 _x24 _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 2 5 := Classical.byContradiction (fun t => c1591 h h1 _x3 _x21 _x17 t h2)
  have h6 : ¬ p 2 7 := fun t => c7073 h t _x3 _x17 _x21 _x24 _x27
  have h7 : p 4 7 := Classical.byContradiction (fun t => c1787 h h1 _x3 _x21 _x17 h6 t)
  have h8 : ¬ p 1 2 := fun t => c2432 h h3 t h5 _x27 h7 _x24
  have h9 : p 0 1 := Classical.byContradiction (fun t => c683 h h1 t h8 _x17 h4 h2)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c227 h h1 _x3 _x21 _x17 h8 t)
  have h11 : ¬ p 2 4 := fun t => c806 h h0 h9 h10 t h5 _x27
  have h12 : ¬ p 0 2 := fun t => c816 h t h9 h10 h7 _x27 h5
  exact c1531 h _x3 h12 h11 h2 h4 _x21
theorem c7076 (_x1 : ¬ p 0 1) (_x16 : p 2 5) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x21 : ¬ p 3 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c1067 h _x4 _x1 t _x21 h1 h0)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c683 h _x4 _x1 t _x17 h1 h0)
  exact c566 h _x7 _x3 h2 h3 _x16 _x27
theorem c7077 (_x16 : p 2 5) (_x17 : ¬ p 2 6) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : ¬ p 0 4 := fun t => c7056 h t _x21 _x24 _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c7074 h t _x17 _x21 _x24 _x27)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 3 5 := Classical.byContradiction (fun t => c1551 h h1 h3 _x17 _x21 t h0)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c7067 h t _x17 h1 _x21 _x27)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c7069 h t _x21 _x24 _x27)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h8 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h9 : p 0 1 := Classical.byContradiction (fun t => c7076 h t _x16 h2 _x17 h6 h1 _x21 _x27)
  have h10 : ¬ p 1 3 := fun t => c494 h h6 h9 t h5 _x16 _x27
  have h11 : ¬ p 2 4 := fun t => c166 h h2 h9 h7 _x24 t h5
  have h12 : ¬ p 1 2 := fun t => c482 h h6 h9 t h5 h4 _x27
  exact c2059 h h10 h12 h11 h0 h8 _x21
theorem c7078 (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x13 : ¬ p 1 7) (_x16 : ¬ p 2 5) (_x20 : p 3 5) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 1 4 := Classical.byContradiction (fun t => c2453 h _x13 t h1 h2 _x17 _x18)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c831 h _x4 t _x13 _x18 _x16 h1)
  have h5 : p 4 7 := Classical.byContradiction (fun t => c1913 h _x6 h0 _x18 t h1 h2)
  exact c1200 h _x3 h4 h3 h5 _x27 _x20
theorem c7079 (_x1 : p 0 1) (_x18 : p 2 7) (_x19 : p 3 4) (_x20 : p 3 5) (_x3 : p 0 3) (_x14 : p 2 3) (_x17 : ¬ p 2 6) (_x7 : p 0 7) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c2034 h _x7 t _x24 _x19 _x20 _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 2 4 := fun t => c926 h _x7 _x1 h1 _x24 t _x18
  have h3 : ¬ p 1 5 := fun t => c514 h _x3 _x1 t _x27 _x18 _x14
  have h4 : ¬ p 0 5 := fun t => c1098 h t _x1 h1 _x24 _x19 _x20
  have h5 : ¬ p 1 4 := fun t => c1190 h _x7 _x1 t _x19 _x20 _x27
  exact c783 h h0 h4 h3 h5 h2 _x17
theorem c7080 (_x17 : ¬ p 2 6) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c7069 h t _x21 _x24 _x27)
  have h1 : ¬ p 0 4 := fun t => c7056 h t _x21 _x24 _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 2 3 := Classical.byContradiction (fun t => c7067 h t _x17 h1 _x21 _x27)
  have h6 : p 0 3 := Classical.byContradiction (fun t => c7074 h t _x17 _x21 _x24 _x27)
  have h7 : ¬ p 0 2 := fun t => c5541 h h6 t
  have h8 : p 3 5 := Classical.byContradiction (fun t => c1551 h h1 h7 _x17 _x21 t h2)
  have h9 : ¬ p 2 5 := fun t => c7077 h t _x17 _x21 _x24 _x27
  have h10 : p 3 4 := Classical.byContradiction (fun t => c1545 h h1 h7 h9 h4 _x21 t)
  have h11 : ¬ p 1 7 := fun t => c2562 h t h3 _x24 h10 h8 _x27
  have h12 : ¬ p 0 6 := fun t => c2034 h h0 t _x24 h10 h8 _x27
  have h13 : p 2 7 := Classical.byContradiction (fun t => c7078 h t h12 h11 h9 h8 h6 _x17 h1 _x27)
  have h14 : ¬ p 0 1 := fun t => c7079 h t h13 h10 h8 h6 h5 _x17 h0 _x24 _x27
  have h15 : p 1 3 := Classical.byContradiction (fun t => c1067 h h1 h14 t _x21 h4 h2)
  have h16 : p 4 7 := Classical.byContradiction (fun t => c835 h h7 h14 h11 t h2 h9)
  exact c1322 h h0 h6 h15 h3 _x24 h16
theorem c7081 (_x3 : p 0 3) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c7080 h t _x21 _x24 _x27)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c7069 h t _x21 _x24 _x27)
  have h2 : ¬ p 0 4 := fun t => c7056 h t _x21 _x24 _x27
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h7 : p 2 3 := Classical.byContradiction (fun t => c1523 h h2 h6 t _x21 h5 h3)
  have h8 : ¬ p 4 7 := fun t => c1778 h h1 _x3 h7 h0 _x24 t
  have h9 : ¬ p 1 7 := fun t => c650 h h1 _x3 h7 h0 h4 t
  have h10 : p 1 3 := Classical.byContradiction (fun t => c2509 h h9 t _x21 h5 h3 h8)
  have h11 : ¬ p 2 7 := fun t => c646 h h1 _x3 h10 h4 h0 t
  have h12 : p 0 6 := Classical.byContradiction (fun t => c1913 h t h6 h11 h8 h3 h5)
  have h13 : p 1 5 := Classical.byContradiction (fun t => c871 h h2 h6 h11 h9 t h3)
  have h14 : ¬ p 3 5 := fun t => c1886 h h1 h12 h0 h7 t _x27
  have h15 : ¬ p 3 7 := fun t => c2412 h h4 h13 _x27 t h7 h0
  have h16 : ¬ p 2 5 := fun t => c458 h h12 _x3 h7 t h13 h4
  exact c1659 h h2 h6 h16 h14 h15 h8
theorem c7082 (_x18 : ¬ p 2 7) (_x20 : ¬ p 3 5) (_x16 : ¬ p 2 5) (_x3 : ¬ p 0 3) (_x17 : p 2 6) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x21 : ¬ p 3 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c1595 h _x4 _x3 _x21 h0 _x16 t)
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c1703 h _x4 _x3 _x20 _x16 _x18 t)
  have h5 : p 3 7 := Classical.byContradiction (fun t => c1711 h _x4 _x3 t _x18 _x16 h2)
  have h6 : ¬ p 0 1 := fun t => c922 h _x7 t h3 _x17 h1 h4
  have h7 : ¬ p 1 3 := fun t => c2324 h h3 t h5 h4 h1 _x17
  exact c1067 h _x4 h6 h7 _x21 h0 h2
theorem c7083 (_x18 : p 2 7) (_x15 : p 2 4) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c7081 h t _x21 _x24 _x27
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7080 h t _x21 _x24 _x27)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c7069 h t _x21 _x24 _x27)
  have h3 : ¬ p 0 4 := fun t => c7056 h t _x21 _x24 _x27
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 1 5 := fun t => c2482 h h5 t _x27 _x18 _x15 _x24
  have h8 : ¬ p 0 1 := fun t => c926 h h2 t h5 _x24 _x15 _x18
  have h9 : p 3 4 := Classical.byContradiction (fun t => c1089 h h3 h8 h7 h6 _x21 t)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c1139 h h3 h0 _x21 h6 h7 t)
  have h11 : p 1 3 := Classical.byContradiction (fun t => c1067 h h3 h8 t _x21 h6 h4)
  have h12 : ¬ p 1 7 := fun t => c2310 h t h11 h9 _x24 h1 _x18
  have h13 : ¬ p 3 7 := fun t => c2332 h h5 h10 h9 t _x18 h1
  exact c1255 h h3 h0 h13 h12 h7 h4
theorem c7084 (_x9 : p 1 3) (_x20 : p 3 5) (_x22 : p 3 7) (_x18 : ¬ p 2 7) (_x15 : p 2 4) (_x17 : p 2 6) (_x7 : p 0 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 0 2 := fun t => c634 h _x7 t _x17 h1 _x9 _x22
  have h4 : ¬ p 4 7 := fun t => c2324 h h1 _x9 _x22 t _x15 _x17
  have h5 : ¬ p 0 6 := fun t => c1430 h _x7 t h1 _x9 _x20 _x27
  exact c1913 h h5 h3 _x18 h4 h0 h2
theorem c7085 (_x16 : ¬ p 2 5) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c7081 h t _x21 _x24 _x27
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7080 h t _x21 _x24 _x27)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c7069 h t _x21 _x24 _x27)
  have h3 : ¬ p 0 4 := fun t => c7056 h t _x21 _x24 _x27
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 2 4 := Classical.byContradiction (fun t => c1595 h h3 h0 _x21 h6 _x16 t)
  have h8 : ¬ p 2 7 := fun t => c7083 h t h7 _x21 _x24 _x27
  have h9 : p 3 7 := Classical.byContradiction (fun t => c1711 h h3 h0 t h8 _x16 h4)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c7082 h h8 t _x16 h0 h1 h2 h3 _x21 _x27)
  have h11 : ¬ p 1 3 := fun t => c7084 h t h10 h9 h8 h7 h1 h2 _x27
  have h12 : p 0 1 := Classical.byContradiction (fun t => c1067 h h3 t h11 _x21 h6 h4)
  have h13 : ¬ p 2 3 := fun t => c610 h h2 h12 h5 h1 t h9
  have h14 : ¬ p 4 7 := fun t => c922 h h2 h12 h5 h1 h7 t
  exact c2581 h h8 h13 _x21 h6 h4 h14
theorem c7086 (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 0 4 := fun t => c7056 h t _x21 _x24 _x27
  have h4 : p 0 7 := Classical.byContradiction (fun t => c7069 h t _x21 _x24 _x27)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c7080 h t _x21 _x24 _x27)
  have h6 : ¬ p 0 3 := fun t => c7081 h t _x21 _x24 _x27
  have h7 : p 2 5 := Classical.byContradiction (fun t => c7085 h t _x21 _x24 _x27)
  have h8 : ¬ p 0 1 := fun t => c994 h h4 t h1 h5 h7 _x27
  have h9 : p 1 3 := Classical.byContradiction (fun t => c1067 h h3 h8 t _x21 h2 h0)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c1075 h h6 h8 t h0 h2 _x21)
  have h11 : ¬ p 3 7 := fun t => c2396 h h1 h9 t _x27 h7 h5
  have h12 : ¬ p 1 7 := fun t => c2458 h t h10 _x24 h5 h7 _x27
  have h13 : ¬ p 3 5 := fun t => c2112 h h10 h9 t h7 h5 _x24
  exact c1215 h h3 h8 h12 h11 h13 h0
theorem c7087 (_x9 : p 1 3) (_x20 : ¬ p 3 5) (_x1 : ¬ p 0 1) (_x16 : p 2 5) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x21 : p 3 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 1 7 := fun t => c2386 h t _x9 _x21 _x17 _x16 _x27
  have h3 : ¬ p 3 7 := fun t => c2396 h h1 _x9 t _x27 _x16 _x17
  exact c1215 h _x4 _x1 h2 h3 _x20 h0
theorem c7088 (_x13 : p 1 7) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x16 : p 2 5) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 0 1 := fun t => c994 h _x7 t h0 _x17 _x16 _x27
  have h2 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : ¬ p 2 4 := fun t => c2490 h _x13 h0 _x24 t _x16 _x27
  have h5 : ¬ p 0 5 := fun t => c1034 h _x7 t _x16 _x17 h0 _x13
  have h6 : ¬ p 2 3 := fun t => c2418 h _x13 h0 h2 t _x16 _x27
  exact c13 h h5 h1 _x9 h6 h4 h3
theorem c7089 (_x20 : ¬ p 3 5) (_x7 : p 0 7) (_x16 : p 2 5) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 0 1 := fun t => c994 h _x7 t h0 _x17 _x16 _x27
  have h2 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : ¬ p 1 3 := fun t => c7087 h t _x20 h1 _x16 _x4 _x17 h2 _x27
  have h5 : ¬ p 1 7 := fun t => c7088 h t h4 _x7 _x16 _x17 _x24 _x27
  have h6 : p 4 7 := Classical.byContradiction (fun t => c1219 h _x3 h1 h5 t h3 _x20)
  have h7 : ¬ p 1 2 := fun t => c2432 h h0 t _x16 _x27 h6 _x24
  exact c2957 h _x4 _x20 h5 h4 h2 h1 h7 h3 _x24 h6
theorem c7090 (_x25 : p 4 7) (_x13 : ¬ p 1 7) (_x2 : ¬ p 0 2) (_x20 : p 3 5) (_x7 : p 0 7) (_x16 : p 2 5) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 0 5 := fun t => c2014 h _x7 t _x20 h0 _x24 _x25
  have h4 : ¬ p 1 4 := fun t => c2540 h h2 t _x25 _x27 _x20 h0
  have h5 : ¬ p 2 7 := fun t => c2614 h t _x16 _x20 h0 _x24 _x25
  exact c869 h h3 _x2 h5 _x13 h4 h1
theorem c7091 (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x16 : p 2 5) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c7089 h t _x7 _x16 _x3 _x4 _x17 _x24 _x27)
  have h2 : ¬ p 0 2 := fun t => c1834 h _x7 t _x17 h0 h1 _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 0 1 := fun t => c994 h _x7 t h3 _x17 _x16 _x27
  have h5 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 1 7 := fun t => c7088 h t _x9 _x7 _x16 _x17 _x24 _x27
  have h8 : ¬ p 4 7 := fun t => c7090 h t h7 h2 h1 _x7 _x16 _x24 _x27
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1233 h t _x3 _x9 h7 h8 h5)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c303 h _x4 h2 t _x9 h7 h8)
  have h11 : p 2 4 := Classical.byContradiction (fun t => c315 h _x3 h2 t h8 h7 _x9)
  have h12 : p 0 6 := Classical.byContradiction (fun t => c1457 h t h4 h7 h8 h5 h6)
  exact c1626 h h12 h9 h1 h10 h11 _x24
theorem c7092 (_x7 : p 0 7) (_x16 : p 2 5) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 3 5 := Classical.byContradiction (fun t => c7089 h t _x7 _x16 _x3 _x4 _x17 _x24 _x27)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c7091 h t _x7 _x16 _x3 _x4 _x17 _x24 _x27)
  have h5 : ¬ p 3 7 := fun t => c2396 h h1 h4 t _x27 _x16 _x17
  have h6 : ¬ p 4 7 := fun t => c2504 h h1 h4 h3 _x27 t _x24
  have h7 : ¬ p 0 6 := fun t => c1430 h _x7 t h1 h4 h3 _x27
  exact c1985 h h7 _x3 h5 h6 h0 h2
theorem c7093 (_x9 : p 1 3) (_x20 : p 3 5) (_x16 : p 2 5) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 1 7 := fun t => c2386 h t _x9 h0 _x17 _x16 _x27
  have h5 : ¬ p 3 7 := fun t => c2396 h h2 _x9 t _x27 _x16 _x17
  have h6 : ¬ p 2 4 := fun t => c2110 h h2 _x9 _x20 _x16 t _x24
  have h7 : ¬ p 4 7 := fun t => c2504 h h2 _x9 _x20 _x27 t _x24
  have h8 : ¬ p 1 4 := fun t => c2112 h t _x9 _x20 _x16 _x17 _x24
  have h9 : p 1 5 := Classical.byContradiction (fun t => c1255 h _x4 _x3 h5 h4 t h1)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c345 h _x4 _x3 h5 h4 t h6)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c1985 h t _x3 h5 h7 h1 h3)
  have h12 : p 0 2 := Classical.byContradiction (fun t => c311 h _x3 t h6 h8 h4 h5)
  exact c414 h h11 h12 h10 h9 _x20 h0
theorem c7094 (_x2 : p 0 2) (_x5 : p 0 5) (_x13 : ¬ p 1 7) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x20 : p 3 5) (_x7 : ¬ p 0 7) (_x4 : ¬ p 0 4) (_x21 : p 3 6) (_x24 : p 4 6) (_x12 : p 1 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c1534 h _x5 _x2 t _x24 _x21 _x20
  have h1 : ¬ p 2 3 := fun t => c428 h _x5 _x2 t _x21 _x12 _x11
  exact c355 h _x7 _x4 h0 h1 _x9 _x13
theorem c7095 (_x13 : ¬ p 1 7) (_x22 : ¬ p 3 7) (_x6 : p 0 6) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x20 : p 3 5) (_x7 : ¬ p 0 7) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : p 1 5 := Classical.byContradiction (fun t => c1229 h _x7 _x3 _x9 t h0 _x25)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1233 h t _x3 _x9 _x13 _x25 h0)
  have h5 : ¬ p 0 2 := fun t => c7094 h t h4 _x13 h1 _x9 _x20 _x7 _x4 h2 _x24 h3
  have h6 : p 2 3 := Classical.byContradiction (fun t => c303 h _x4 h5 t _x9 _x13 _x25)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c291 h _x4 h5 t _x9 _x22 _x25)
  exact c470 h _x6 h4 h1 h7 h6 h2
theorem c7096 (_x22 : ¬ p 3 7) (_x6 : p 0 6) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x20 : p 3 5) (_x7 : ¬ p 0 7) (_x16 : p 2 5) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c7095 h t _x22 _x6 _x25 _x9 _x20 _x7 _x3 _x4 _x24 _x27)
  have h3 : ¬ p 0 1 := fun t => c1390 h _x6 t h2 _x27 _x20 h0
  have h4 : ¬ p 1 4 := fun t => c2530 h h2 t _x24 h0 _x20 _x27
  have h5 : ¬ p 2 4 := fun t => c2490 h h2 h1 _x24 t _x16 _x27
  have h6 : ¬ p 2 7 := fun t => c2420 h h2 h1 h0 _x20 _x16 t
  exact c267 h _x3 h3 h4 h5 h6 _x22
theorem c7097 (_x22 : p 3 7) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x20 : p 3 5) (_x7 : ¬ p 0 7) (_x16 : p 2 5) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 2 4 := fun t => c2604 h _x16 t _x24 h0 _x22 _x27
  have h3 : ¬ p 1 7 := fun t => c2416 h t h1 _x17 _x16 _x20 _x22
  have h4 : ¬ p 2 3 := fun t => c2412 h h1 _x11 _x27 _x22 t _x17
  exact c355 h _x7 _x4 h2 h4 _x9 h3
theorem c7098 (_x25 : ¬ p 4 7) (_x20 : p 3 5) (_x16 : p 2 5) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c7093 h t _x20 _x16 _x3 _x4 _x17 _x24 _x27
  have h1 : ¬ p 0 7 := fun t => c7092 h t _x16 _x3 _x4 _x17 _x24 _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 1 5 := Classical.byContradiction (fun t => c1229 h h1 _x3 h0 t h2 _x25)
  have h5 : ¬ p 3 7 := fun t => c7097 h t h4 h0 _x20 h1 _x16 _x4 _x17 _x24 _x27
  have h6 : p 0 6 := Classical.byContradiction (fun t => c1985 h t _x3 h5 _x25 h2 h3)
  exact c7096 h h5 h6 _x25 h0 _x20 h1 _x16 _x3 _x4 _x24 _x27
theorem c7099 (_x20 : p 3 5) (_x16 : p 2 5) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c7098 h t _x20 _x16 _x3 _x4 _x17 _x24 _x27)
  have h3 : ¬ p 1 4 := fun t => c2540 h h1 t h2 _x27 _x20 h0
  have h4 : ¬ p 2 7 := fun t => c2614 h t _x16 _x20 h0 _x24 h2
  have h5 : ¬ p 1 2 := fun t => c2432 h h1 t _x16 _x27 h2 _x24
  have h6 : ¬ p 3 7 := fun t => c2616 h _x17 _x16 _x20 t h2 _x24
  exact c347 h _x4 _x3 h6 h4 h5 h3
theorem c7100 (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x7 : ¬ p 0 7) (_x16 : p 2 5) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 2 3 := fun t => c2580 h _x16 t h0 _x24 _x25 _x27
  have h4 : ¬ p 1 2 := fun t => c2432 h h2 t _x16 _x27 _x25 _x24
  have h5 : p 2 7 := Classical.byContradiction (fun t => c1735 h _x7 _x4 h1 _x20 h3 t)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c95 h _x4 _x3 h3 h4 t h1)
  exact c2472 h h2 h6 _x16 h5 _x25 _x24
theorem c7101 (_x11 : p 1 5) (_x8 : ¬ p 1 2) (_x18 : p 2 7) (_x25 : ¬ p 4 7) (_x7 : ¬ p 0 7) (_x3 : ¬ p 0 3) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 1 3 := fun t => c2388 h _x11 t h0 _x17 _x18 _x27
  have h3 : ¬ p 2 4 := fun t => c2482 h h1 _x11 _x27 _x18 t _x24
  exact c325 h _x7 _x3 h2 _x8 h3 _x25
theorem c7102 (_x8 : ¬ p 1 2) (_x18 : p 2 7) (_x16 : p 2 5) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c7092 h t _x16 _x3 _x4 _x17 _x24 _x27
  have h1 : ¬ p 3 5 := fun t => c7099 h t _x16 _x3 _x4 _x17 _x24 _x27
  have h2 : ¬ p 4 7 := fun t => c7100 h t h1 h0 _x16 _x3 _x4 _x24 _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 1 5 := fun t => c7101 h t _x8 _x18 h2 h0 _x3 _x17 _x24 _x27
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1247 h _x4 _x3 h1 h4 t h2)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c105 h _x4 _x3 h1 h4 _x8 t)
  exact c2490 h h5 h3 _x24 h6 _x16 _x27
theorem c7103 (_x11 : ¬ p 1 5) (_x16 : p 2 5) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c7092 h t _x16 _x3 _x4 _x17 _x24 _x27
  have h1 : ¬ p 3 5 := fun t => c7099 h t _x16 _x3 _x4 _x17 _x24 _x27
  have h2 : ¬ p 4 7 := fun t => c7100 h t h1 h0 _x16 _x3 _x4 _x24 _x27
  have h3 : p 1 7 := Classical.byContradiction (fun t => c1247 h _x4 _x3 h1 _x11 t h2)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c1245 h h0 _x3 h1 _x11 t h2)
  exact c2458 h h3 h4 _x24 _x17 _x16 _x27
theorem c7104 (_x18 : p 2 7) (_x16 : p 2 5) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c7103 h t _x16 _x3 _x4 _x17 _x24 _x27)
  have h1 : ¬ p 0 7 := fun t => c7092 h t _x16 _x3 _x4 _x17 _x24 _x27
  have h2 : ¬ p 3 5 := fun t => c7099 h t _x16 _x3 _x4 _x17 _x24 _x27
  have h3 : ¬ p 4 7 := fun t => c7100 h t h2 h1 _x16 _x3 _x4 _x24 _x27
  have h4 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h5 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : p 1 2 := Classical.byContradiction (fun t => c7102 h t _x18 _x16 _x3 _x4 _x17 _x24 _x27)
  have h9 : ¬ p 3 7 := fun t => c2360 h h6 h8 _x16 _x27 t h4
  have h10 : p 0 6 := Classical.byContradiction (fun t => c1985 h t _x3 h9 h3 h5 h7)
  have h11 : ¬ p 0 5 := fun t => c1044 h h10 t _x27 _x18 h8 h6
  have h12 : ¬ p 1 3 := fun t => c2388 h h0 t h4 _x17 _x18 _x27
  have h13 : ¬ p 2 4 := fun t => c2482 h h6 h0 _x27 _x18 t _x24
  have h14 : ¬ p 1 4 := fun t => c2460 h h0 t _x24 _x17 _x18 _x27
  have h15 : ¬ p 0 2 := fun t => c1028 h h10 t _x18 _x27 h0 h6
  exact c69 h h11 h15 h13 h14 h12 h2
theorem c7105 (_x16 : p 2 5) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 0 7 := fun t => c7092 h t _x16 _x3 _x4 _x17 _x24 _x27
  have h4 : ¬ p 3 5 := fun t => c7099 h t _x16 _x3 _x4 _x17 _x24 _x27
  have h5 : p 1 5 := Classical.byContradiction (fun t => c7103 h t _x16 _x3 _x4 _x17 _x24 _x27)
  have h6 : ¬ p 2 7 := fun t => c7104 h t _x16 _x3 _x4 _x17 _x24 _x27
  have h7 : p 2 3 := Classical.byContradiction (fun t => c1735 h h3 _x4 h1 h4 t h6)
  have h8 : ¬ p 1 7 := fun t => c2418 h t h2 h0 h7 _x16 _x27
  have h9 : ¬ p 1 4 := fun t => c2148 h h5 t _x24 h0 h7 _x16
  exact c1249 h h3 _x3 h4 h1 h9 h8
theorem c7106 (_x8 : p 1 2) (_x11 : p 1 5) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 5 := fun t => c7105 h t _x3 _x4 _x17 _x24 _x27
  have h1 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 3 7 := fun t => c2364 h _x11 _x8 _x17 h1 t _x27
  have h6 : ¬ p 4 7 := fun t => c2436 h _x11 _x8 _x17 _x24 t _x27
  have h7 : p 2 7 := Classical.byContradiction (fun t => c1711 h _x4 _x3 h5 t h0 h2)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c1659 h _x4 t h0 _x20 h5 h6)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c1985 h t _x3 h5 h6 h2 h4)
  exact c1028 h h9 h8 h7 _x27 _x11 h3
theorem c7107 (_x11 : p 1 5) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 5 := fun t => c7105 h t _x3 _x4 _x17 _x24 _x27
  have h1 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : ¬ p 1 2 := fun t => c7106 h t _x11 _x20 _x3 _x4 _x17 _x24 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c87 h _x4 _x3 t h3 h0 h2)
  have h5 : ¬ p 4 7 := fun t => c2508 h _x11 h4 h1 _x24 t _x27
  have h6 : ¬ p 2 7 := fun t => c2388 h _x11 h4 h1 _x17 t _x27
  exact c1703 h _x4 _x3 _x20 h0 h6 h5
theorem c7108 (_x8 : ¬ p 1 2) (_x18 : ¬ p 2 7) (_x11 : ¬ p 1 5) (_x20 : ¬ p 3 5) (_x16 : ¬ p 2 5) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c1703 h _x4 _x3 _x20 _x16 _x18 t)
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : p 3 7 := Classical.byContradiction (fun t => c1711 h _x4 _x3 t _x18 _x16 h1)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c87 h _x4 _x3 t _x8 _x16 h1)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c105 h _x4 _x3 _x20 _x11 _x8 t)
  exact c2324 h h3 h4 h2 h0 h5 _x17
theorem c7109 (_x18 : ¬ p 2 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c7107 h t _x20 _x3 _x4 _x17 _x24 _x27
  have h1 : ¬ p 2 5 := fun t => c7105 h t _x3 _x4 _x17 _x24 _x27
  have h2 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : p 3 7 := Classical.byContradiction (fun t => c1711 h _x4 _x3 t _x18 h1 h3)
  have h6 : p 4 7 := Classical.byContradiction (fun t => c1703 h _x4 _x3 _x20 h1 _x18 t)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c7108 h t _x18 h0 _x20 h1 _x3 _x4 _x17 _x27)
  have h8 : ¬ p 2 4 := fun t => c2288 h h4 h7 t h6 h5 h2
  have h9 : ¬ p 1 3 := fun t => c2296 h t h7 _x17 _x24 h6 h5
  exact c91 h _x4 _x3 h9 h0 h1 h8
theorem c7110 (_x8 : p 1 2) (_x25 : p 4 7) (_x18 : p 2 7) (_x11 : ¬ p 1 5) (_x16 : ¬ p 2 5) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 3 4 := fun t => c2302 h h2 _x8 _x18 _x25 t h0
  have h5 : ¬ p 1 3 := fun t => c2304 h t _x8 _x18 _x25 _x24 h0
  have h6 : p 2 4 := Classical.byContradiction (fun t => c91 h _x4 _x3 h5 _x11 _x16 t)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c1149 h t _x4 h4 h5 _x11 h3)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c77 h _x4 t _x16 _x11 h5 h4)
  have h9 : ¬ p 3 7 := fun t => c2288 h h2 _x8 h6 _x25 t h0
  have h10 : ¬ p 1 7 := fun t => c944 h h7 h8 h6 _x25 t h2
  exact c1255 h _x4 _x3 h9 h10 _x11 h1
theorem c7111 (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c7109 h t _x20 _x3 _x4 _x17 _x24 _x27)
  have h1 : ¬ p 1 5 := fun t => c7107 h t _x20 _x3 _x4 _x17 _x24 _x27
  have h2 : ¬ p 2 5 := fun t => c7105 h t _x3 _x4 _x17 _x24 _x27
  have h3 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : ¬ p 1 2 := fun t => c7110 h t _x25 h0 h1 h2 _x3 _x4 _x24 _x27
  have h6 : p 1 3 := Classical.byContradiction (fun t => c87 h _x4 _x3 t h5 h2 h4)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c107 h _x4 _x3 _x20 h2 h5 t)
  exact c2316 h h7 h6 h3 _x17 h0 _x25
theorem c7112 (_x8 : ¬ p 1 2) (_x13 : p 1 7) (_x18 : p 2 7) (_x11 : ¬ p 1 5) (_x20 : ¬ p 3 5) (_x16 : ¬ p 2 5) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x21 : p 3 6) (_x24 : p 4 6) (_x23 : ¬ p 4 5) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c87 h _x4 _x3 t _x8 _x16 _x23)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c105 h _x4 _x3 _x20 _x11 _x8 t)
  exact c2318 h _x13 h0 _x21 _x24 h1 _x18
theorem c7113 (_x9 : p 1 3) (_x8 : p 1 2) (_x13 : p 1 7) (_x25 : ¬ p 4 7) (_x18 : p 2 7) (_x20 : ¬ p 3 5) (_x16 : ¬ p 2 5) (_x3 : ¬ p 0 3) (_x17 : p 2 6) (_x21 : p 3 6) (_x24 : p 4 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c2318 h _x13 _x9 _x21 _x24 t _x18
  have h1 : ¬ p 3 4 := fun t => c2310 h _x13 _x9 t _x24 _x17 _x18
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1701 h t _x3 _x20 _x16 h0 _x25)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c1573 h t _x3 h1 h0 _x16 _x26)
  exact c670 h h2 h3 _x21 _x9 _x8 _x18
theorem c7114 (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 5 := fun t => c7105 h t _x3 _x4 _x17 _x24 _x27
  have h1 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 1 5 := fun t => c7107 h t _x20 _x3 _x4 _x17 _x24 _x27
  have h6 : p 2 7 := Classical.byContradiction (fun t => c7109 h t _x20 _x3 _x4 _x17 _x24 _x27)
  have h7 : ¬ p 4 7 := fun t => c7111 h t _x20 _x3 _x4 _x17 _x24 _x27
  have h8 : p 1 7 := Classical.byContradiction (fun t => c1247 h _x4 _x3 _x20 h5 t h7)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c7112 h t h8 h6 h5 _x20 h0 _x3 _x4 h1 _x24 h2)
  have h10 : ¬ p 1 3 := fun t => c7113 h t h9 h8 h7 h6 _x20 h0 _x3 _x17 h1 _x24 h4
  have h11 : p 2 4 := Classical.byContradiction (fun t => c91 h _x4 _x3 h10 h5 h0 t)
  have h12 : p 0 7 := Classical.byContradiction (fun t => c1229 h t _x3 h10 h5 h2 h7)
  have h13 : ¬ p 3 7 := fun t => c2286 h h8 h9 h11 _x24 h1 t
  have h14 : ¬ p 0 2 := fun t => c942 h h12 t h11 _x24 h3 h8
  exact c1659 h _x4 h14 h0 _x20 h13 h7
theorem c7115 (_x18 : p 2 7) (_x20 : p 3 5) (_x16 : ¬ p 2 5) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x21 : p 3 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 1 2 := fun t => c2374 h h1 t _x18 _x27 _x20 _x21
  have h3 : ¬ p 1 3 := fun t => c2384 h h1 t _x20 _x27 _x18 _x17
  exact c87 h _x4 _x3 h3 h2 _x16 h0
theorem c7116 (_x8 : ¬ p 1 2) (_x11 : ¬ p 1 5) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h1 : ¬ p 2 5 := fun t => c7105 h t _x3 _x4 _x17 _x24 _x27
  have h2 : p 3 5 := Classical.byContradiction (fun t => c7114 h t _x3 _x4 _x17 _x24 _x27)
  have h3 : ¬ p 2 7 := fun t => c7115 h t h2 h1 _x3 _x4 _x17 h0 _x27
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 0 7 := Classical.byContradiction (fun t => c893 h t _x4 h4 _x11 _x8 h3)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c87 h _x4 _x3 t _x8 h1 h4)
  have h9 : ¬ p 0 6 := fun t => c1430 h h7 t h5 h8 h2 _x27
  have h10 : ¬ p 0 2 := fun t => c1834 h h7 t _x17 h0 h2 _x27
  have h11 : ¬ p 4 7 := fun t => c2504 h h5 h8 h2 _x27 t _x24
  exact c1913 h h9 h10 h3 h11 h4 h6
theorem c7117 (_x11 : ¬ p 1 5) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h1 : ¬ p 2 5 := fun t => c7105 h t _x3 _x4 _x17 _x24 _x27
  have h2 : p 3 5 := Classical.byContradiction (fun t => c7114 h t _x3 _x4 _x17 _x24 _x27)
  have h3 : ¬ p 2 7 := fun t => c7115 h t h2 h1 _x3 _x4 _x17 h0 _x27
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c7116 h t _x11 _x3 _x4 _x17 _x24 _x27)
  have h7 : ¬ p 1 7 := fun t => c2362 h t h6 _x17 h0 h2 _x27
  have h8 : p 0 1 := Classical.byContradiction (fun t => c831 h _x4 t h7 h3 h1 h4)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c871 h _x4 t h3 h7 _x11 h4)
  have h10 : ¬ p 0 7 := fun t => c1378 h t h8 h5 h0 h2 _x27
  have h11 : p 1 3 := Classical.byContradiction (fun t => c569 h h10 _x3 t _x11 h1 h3)
  have h12 : p 3 4 := Classical.byContradiction (fun t => c1697 h h10 _x3 t h4 h1 h3)
  exact c140 h h9 h8 h11 h12 _x24 _x17
theorem c7118 (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 2 5 := fun t => c7105 h t _x3 _x4 _x17 _x24 _x27
  have h5 : p 3 5 := Classical.byContradiction (fun t => c7114 h t _x3 _x4 _x17 _x24 _x27)
  have h6 : ¬ p 2 7 := fun t => c7115 h t h5 h4 _x3 _x4 _x17 h0 _x27
  have h7 : p 3 7 := Classical.byContradiction (fun t => c1711 h _x4 _x3 t h6 h4 h1)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c7117 h t _x3 _x4 _x17 _x24 _x27)
  have h9 : ¬ p 1 4 := fun t => c2532 h h8 t _x24 h0 h7 _x27
  have h10 : ¬ p 1 2 := fun t => c2364 h h8 t _x17 h0 h7 _x27
  have h11 : ¬ p 2 3 := fun t => c2412 h h2 h8 _x27 h7 t _x17
  have h12 : ¬ p 4 7 := fun t => c2544 h h2 h8 h5 h7 t _x24
  have h13 : p 0 6 := Classical.byContradiction (fun t => c757 h t _x4 h9 h10 h4 h3)
  have h14 : p 1 3 := Classical.byContradiction (fun t => c87 h _x4 _x3 t h10 h4 h1)
  have h15 : p 0 7 := Classical.byContradiction (fun t => c1685 h t _x3 h11 h4 h1 h12)
  exact c1434 h h15 h13 h0 h14 h8 _x27
theorem c7119 (_x9 : p 1 3) (_x8 : ¬ p 1 2) (_x18 : ¬ p 2 7) (_x20 : p 3 5) (_x16 : ¬ p 2 5) (_x3 : p 0 3) (_x4 : ¬ p 0 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 4 7 := fun t => c2504 h h1 _x9 _x20 _x27 t _x24
  have h4 : p 0 6 := Classical.byContradiction (fun t => c1935 h t _x4 h3 _x18 _x16 h2)
  have h5 : ¬ p 1 7 := fun t => c1400 h h4 _x3 _x20 _x27 t h1
  have h6 : ¬ p 0 7 := fun t => c1430 h t h4 h1 _x9 _x20 _x27
  exact c895 h h6 _x4 h0 _x16 _x8 h5
theorem c7120 (_x7 : ¬ p 0 7) (_x9 : ¬ p 1 3) (_x8 : ¬ p 1 2) (_x18 : ¬ p 2 7) (_x20 : p 3 5) (_x16 : ¬ p 2 5) (_x4 : ¬ p 0 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c895 h _x7 _x4 h0 _x16 _x8 t)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c357 h _x7 _x4 t _x9 _x8 _x18)
  exact c2562 h h2 h1 _x24 h3 _x20 _x27
theorem c7121 (_x8 : ¬ p 1 2) (_x18 : ¬ p 2 7) (_x20 : p 3 5) (_x16 : ¬ p 2 5) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c7118 h t _x4 _x17 _x24 _x27)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 1 3 := fun t => c7119 h t _x8 _x18 _x20 _x16 h0 _x4 _x24 _x27
  have h5 : p 0 7 := Classical.byContradiction (fun t => c7120 h t h4 _x8 _x18 _x20 _x16 _x4 _x24 _x27)
  have h6 : ¬ p 0 1 := fun t => c1378 h h5 t h3 h1 _x20 _x27
  have h7 : ¬ p 1 5 := fun t => c1402 h h5 h0 h1 h3 t _x27
  have h8 : p 2 3 := Classical.byContradiction (fun t => c15 h _x4 h6 h4 t _x16 h2)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c819 h _x4 h6 h7 _x16 _x18 t)
  exact c1778 h h5 h0 h8 _x17 _x24 h9
theorem c7122 (_x18 : ¬ p 2 7) (_x20 : p 3 5) (_x16 : ¬ p 2 5) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c7118 h t _x4 _x17 _x24 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 2 := Classical.byContradiction (fun t => c7121 h t _x18 _x20 _x16 _x4 _x17 _x24 _x27)
  have h5 : ¬ p 1 7 := fun t => c2362 h t h4 _x17 h2 _x20 _x27
  have h6 : p 0 1 := Classical.byContradiction (fun t => c831 h _x4 t h5 _x18 _x16 h3)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c871 h _x4 h1 _x18 h5 t h3)
  have h8 : ¬ p 3 4 := fun t => c132 h h0 h6 h4 _x17 _x24 t
  have h9 : ¬ p 0 5 := fun t => c370 h t h6 h4 _x17 h2 _x20
  have h10 : ¬ p 3 7 := fun t => c2364 h h7 h4 _x17 h2 t _x27
  exact c1731 h h9 _x4 h8 h10 _x18 _x16
theorem c7123 (_x20 : p 3 5) (_x16 : ¬ p 2 5) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c7118 h t _x4 _x17 _x24 _x27)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c7122 h t _x20 _x16 _x4 _x17 _x24 _x27)
  have h4 : ¬ p 1 2 := fun t => c2374 h h2 t h3 _x27 _x20 h1
  have h5 : ¬ p 1 3 := fun t => c2384 h h2 t _x20 _x27 h3 _x17
  have h6 : ¬ p 0 5 := fun t => c1860 h t h0 h1 _x17 h3 _x27
  have h7 : ¬ p 3 4 := fun t => c2634 h h3 _x17 _x24 t _x20 _x27
  exact c117 h h6 _x4 h7 h5 h4 _x16
theorem c7124 (_x8 : ¬ p 1 2) (_x18 : p 2 7) (_x16 : ¬ p 2 5) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c7123 h t _x16 _x4 _x17 _x24 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c7118 h t _x4 _x17 _x24 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c51 h _x4 h2 _x8 t h0 h4)
  have h7 : ¬ p 0 7 := fun t => c646 h t h1 h6 h5 _x17 _x18
  have h8 : ¬ p 1 5 := fun t => c2388 h t h6 h3 _x17 _x18 _x27
  have h9 : p 1 7 := Classical.byContradiction (fun t => c895 h h7 _x4 h4 _x16 _x8 t)
  have h10 : p 3 4 := Classical.byContradiction (fun t => c57 h _x4 h2 _x8 h8 h0 t)
  exact c2310 h h9 h6 h10 _x24 _x17 _x18
theorem c7125 (_x19 : p 3 4) (_x8 : p 1 2) (_x18 : p 2 7) (_x20 : ¬ p 3 5) (_x16 : ¬ p 2 5) (_x2 : ¬ p 0 2) (_x4 : ¬ p 0 4) (_x21 : p 3 6) (_x24 : p 4 6) (_x12 : p 1 6) : False := by
  have h0 : ¬ p 4 7 := fun t => c2302 h _x12 _x8 _x18 t _x19 _x21
  have h1 : ¬ p 3 7 := fun t => c2298 h _x12 _x8 _x18 t _x19 _x24
  exact c1659 h _x4 _x2 _x16 _x20 h1 h0
theorem c7126 (_x18 : p 2 7) (_x16 : ¬ p 2 5) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c7123 h t _x16 _x4 _x17 _x24 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c7118 h t _x4 _x17 _x24 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c7124 h t _x18 _x16 _x4 _x17 _x24 _x27)
  have h6 : ¬ p 0 7 := fun t => c654 h t h1 h3 h4 h5 _x18
  have h7 : ¬ p 3 4 := fun t => c7125 h t h5 _x18 h0 _x16 h2 _x4 h3 _x24 h4
  have h8 : p 4 7 := Classical.byContradiction (fun t => c1657 h h6 h2 _x16 h0 h7 t)
  have h9 : ¬ p 1 5 := fun t => c2436 h t h5 _x17 _x24 h8 _x27
  have h10 : ¬ p 1 3 := fun t => c2304 h t h5 _x18 h8 _x24 h3
  exact c77 h _x4 h2 _x16 h9 h10 h7
theorem c7127 (_x8 : p 1 2) (_x16 : ¬ p 2 5) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c7123 h t _x16 _x4 _x17 _x24 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c7118 h t _x4 _x17 _x24 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : ¬ p 2 7 := fun t => c7126 h t _x16 _x4 _x17 _x24 _x27
  have h5 : p 3 7 := Classical.byContradiction (fun t => c1671 h _x4 h2 h4 t h0 h3)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h7 : ¬ p 1 5 := fun t => c2364 h t _x8 _x17 h6 h5 _x27
  have h8 : p 1 7 := Classical.byContradiction (fun t => c871 h _x4 h2 h4 t h7 h3)
  have h9 : ¬ p 0 7 := fun t => c656 h t h1 h6 _x17 _x8 h8
  have h10 : ¬ p 3 4 := fun t => c2294 h h8 _x8 _x17 _x24 t h5
  exact c1729 h h9 _x4 h10 h0 _x16 h4
theorem c7128 (_x19 : ¬ p 3 4) (_x8 : ¬ p 1 2) (_x18 : ¬ p 2 7) (_x20 : ¬ p 3 5) (_x16 : ¬ p 2 5) (_x3 : p 0 3) (_x4 : ¬ p 0 4) (_x21 : p 3 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1729 h t _x4 _x19 _x20 _x16 _x18)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c57 h _x4 h0 _x8 t _x20 _x19)
  exact c1402 h h2 _x3 _x21 h1 h3 _x27
theorem c7129 (_x16 : ¬ p 2 5) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c7118 h t _x4 _x17 _x24 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 3 5 := fun t => c7123 h t _x16 _x4 _x17 _x24 _x27
  have h6 : ¬ p 2 7 := fun t => c7126 h t _x16 _x4 _x17 _x24 _x27
  have h7 : p 3 7 := Classical.byContradiction (fun t => c1671 h _x4 h1 h6 t h5 h3)
  have h8 : ¬ p 1 2 := fun t => c7127 h t _x16 _x4 _x17 _x24 _x27
  have h9 : p 3 4 := Classical.byContradiction (fun t => c7128 h t h8 h6 h5 _x16 h0 _x4 h2 _x27)
  have h10 : ¬ p 1 5 := fun t => c2554 h h4 t _x27 h7 h9 _x24
  have h11 : p 1 7 := Classical.byContradiction (fun t => c871 h _x4 h1 h6 t h10 h3)
  have h12 : p 0 7 := Classical.byContradiction (fun t => c893 h t _x4 h3 h10 h8 h6)
  exact c1326 h h12 h0 h9 _x24 h4 h11
theorem c7130 (_x18 : ¬ p 2 7) (_x20 : ¬ p 3 5) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c7118 h t _x4 _x17 _x24 _x27)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c7129 h t _x4 _x17 _x24 _x27)
  have h3 : ¬ p 0 7 := fun t => c1858 h t h1 h0 _x17 h2 _x27
  have h4 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h5 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 3 7 := Classical.byContradiction (fun t => c1671 h _x4 h4 _x18 t _x20 h5)
  have h8 : ¬ p 2 4 := fun t => c2604 h h2 t _x24 h0 h7 _x27
  have h9 : ¬ p 0 6 := fun t => c1868 h t h1 h7 _x27 h2 _x17
  exact c1967 h h3 h9 h6 h5 h8 _x18
theorem c7131 (_x22 : p 3 7) (_x20 : ¬ p 3 5) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c7130 h t _x20 _x4 _x17 _x24 _x27)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c7129 h t _x4 _x17 _x24 _x27)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c7118 h t _x4 _x17 _x24 _x27)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 2 4 := fun t => c2604 h h1 t _x24 h4 _x22 _x27
  have h7 : ¬ p 1 5 := fun t => c2400 h h5 t h1 h0 _x22 h4
  have h8 : ¬ p 0 1 := fun t => c612 h h2 t h5 _x17 h0 _x22
  have h9 : ¬ p 3 4 := fun t => c2626 h _x17 h1 _x27 _x22 t _x24
  exact c43 h h3 h8 h7 _x20 h9 h6
theorem c7132 (_x20 : ¬ p 3 5) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c7118 h t _x4 _x17 _x24 _x27)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c7129 h t _x4 _x17 _x24 _x27)
  have h3 : ¬ p 0 7 := fun t => c1858 h t h1 h0 _x17 h2 _x27
  have h4 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h5 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c7130 h t _x20 _x4 _x17 _x24 _x27)
  have h8 : ¬ p 0 5 := fun t => c1860 h t h1 h0 _x17 h7 _x27
  have h9 : ¬ p 3 7 := fun t => c7131 h t _x20 _x4 _x17 _x24 _x27
  have h10 : p 2 4 := Classical.byContradiction (fun t => c1649 h h3 h4 t h5 _x20 h9)
  have h11 : ¬ p 1 7 := fun t => c2490 h t h6 _x24 h10 h2 _x27
  have h12 : ¬ p 1 5 := fun t => c2482 h h6 t _x27 h7 h10 _x24
  have h13 : p 0 1 := Classical.byContradiction (fun t => c1215 h _x4 t h11 h9 _x20 h5)
  have h14 : p 1 2 := Classical.byContradiction (fun t => c537 h h8 h4 t h11 h9 _x20)
  have h15 : p 3 4 := Classical.byContradiction (fun t => c1275 h h8 _x4 t h9 h11 h12)
  exact c132 h h1 h13 h14 _x17 _x24 h15
theorem c7133 (_x18 : p 2 7) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c7132 h t _x4 _x17 _x24 _x27)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c7118 h t _x4 _x17 _x24 _x27)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c7129 h t _x4 _x17 _x24 _x27)
  have h4 : ¬ p 0 7 := fun t => c1858 h t h2 h1 _x17 h3 _x27
  have h5 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h7 : ¬ p 1 2 := fun t => c2374 h h6 t _x18 _x27 h0 h1
  have h8 : ¬ p 2 4 := fun t => c2602 h _x18 t _x24 h1 h0 _x27
  have h9 : ¬ p 0 5 := fun t => c1860 h t h2 h1 _x17 _x18 _x27
  have h10 : ¬ p 1 7 := fun t => c2420 h t h6 h1 h0 h3 _x18
  exact c911 h h4 h9 h5 h8 h7 h10
theorem c7134 (_x15 : ¬ p 2 4) (_x18 : ¬ p 2 7) (_x20 : p 3 5) (_x7 : ¬ p 0 7) (_x16 : p 2 5) (_x3 : p 0 3) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 0 1 := fun t => c400 h _x3 t h0 _x17 _x16 _x20
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 1 5 := Classical.byContradiction (fun t => c821 h _x7 h1 t h2 _x15 _x18)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c1967 h _x7 t h3 h2 _x15 _x18)
  have h6 : ¬ p 1 7 := fun t => c1400 h h5 _x3 _x20 _x27 t h0
  have h7 : ¬ p 3 7 := fun t => c1868 h h5 _x3 t _x27 _x16 _x17
  have h8 : ¬ p 2 3 := fun t => c458 h h5 _x3 t _x16 h4 h0
  exact c281 h _x4 h1 h6 h7 h8 _x15
theorem c7135 (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 0 3 := Classical.byContradiction (fun t => c7118 h t _x4 _x17 _x24 _x27)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c7129 h t _x4 _x17 _x24 _x27)
  have h6 : ¬ p 0 7 := fun t => c1858 h t h4 h0 _x17 h5 _x27
  have h7 : p 3 5 := Classical.byContradiction (fun t => c7132 h t _x4 _x17 _x24 _x27)
  have h8 : ¬ p 2 7 := fun t => c7133 h t _x4 _x17 _x24 _x27
  have h9 : p 2 4 := Classical.byContradiction (fun t => c7134 h t h8 h7 h6 h5 h4 _x4 _x17 _x27)
  have h10 : ¬ p 1 4 := fun t => c2130 h h2 t h9 h5 h7 h0
  have h11 : ¬ p 1 7 := fun t => c2490 h t h2 _x24 h9 h5 _x27
  have h12 : ¬ p 0 6 := fun t => c1582 h t h4 h7 h5 h9 _x24
  exact c1511 h h6 h12 h3 h1 h10 h11
theorem c7136 (_x15 : p 2 4) (_x20 : p 3 5) (_x16 : p 2 5) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c7135 h t _x17 _x24 _x27)
  have h1 : ¬ p 0 3 := fun t => c1584 h h0 t _x20 _x16 _x17 _x24
  have h2 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 1 4 := fun t => c2130 h h4 t _x15 _x16 _x20 h2
  have h6 : ¬ p 1 7 := fun t => c2490 h t h4 _x24 _x15 _x16 _x27
  have h7 : ¬ p 3 7 := fun t => c2604 h _x16 _x15 _x24 h2 t _x27
  have h8 : ¬ p 0 5 := fun t => c1604 h t h0 _x15 _x17 h2 _x20
  exact c1253 h h8 h1 h7 h6 h5 h3
theorem c7137 (_x13 : ¬ p 1 7) (_x19 : ¬ p 3 4) (_x18 : ¬ p 2 7) (_x15 : ¬ p 2 4) (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x20 : p 3 5) (_x7 : ¬ p 0 7) (_x16 : p 2 5) (_x21 : p 3 6) (_x24 : p 4 6) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c343 h _x7 _x3 _x19 _x15 t _x13)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c319 h _x3 _x2 _x18 _x13 t _x19)
  exact c2068 h h1 h0 _x16 _x20 _x21 _x24
theorem c7138 (_x18 : ¬ p 2 7) (_x20 : p 3 5) (_x16 : p 2 5) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c7136 h t _x20 _x16 _x17 _x24 _x27
  have h1 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c7135 h t _x17 _x24 _x27)
  have h3 : ¬ p 0 2 := fun t => c1540 h h2 t _x16 _x20 h1 _x24
  have h4 : ¬ p 0 3 := fun t => c1584 h h2 t _x20 _x16 _x17 _x24
  have h5 : ¬ p 0 7 := fun t => c1930 h t h2 _x24 _x17 _x16 _x27
  have h6 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h7 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h8 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h9 : p 0 6 := Classical.byContradiction (fun t => c1967 h h5 t h8 h6 h0 _x18)
  have h10 : ¬ p 3 4 := fun t => c1610 h h9 h2 t _x20 _x16 _x17
  have h11 : p 1 7 := Classical.byContradiction (fun t => c7137 h t h10 _x18 h0 h3 h4 _x20 h5 _x16 h1 _x24)
  have h12 : ¬ p 0 5 := fun t => c1476 h t h2 _x24 h7 h11 _x27
  have h13 : ¬ p 3 7 := fun t => c2416 h h11 h7 _x17 _x16 _x20 t
  exact c1669 h h12 h3 _x18 h13 h10 h6
theorem c7139 (_x20 : p 3 5) (_x16 : p 2 5) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c7135 h t _x17 _x24 _x27)
  have h1 : ¬ p 0 7 := fun t => c1930 h t h0 _x24 _x17 _x16 _x27
  have h2 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 2 4 := fun t => c7136 h t _x20 _x16 _x17 _x24 _x27
  have h6 : p 2 7 := Classical.byContradiction (fun t => c7138 h t _x20 _x16 _x17 _x24 _x27)
  have h7 : ¬ p 1 2 := fun t => c2374 h h4 t h6 _x27 _x20 h2
  have h8 : ¬ p 0 5 := fun t => c1932 h t h0 _x24 _x17 h6 _x27
  have h9 : ¬ p 1 7 := fun t => c2420 h t h4 h2 _x20 _x16 h6
  exact c911 h h1 h8 h3 h5 h7 h9
theorem c7140 (_x5 : ¬ p 0 5) (_x13 : ¬ p 1 7) (_x15 : ¬ p 2 4) (_x20 : ¬ p 3 5) (_x7 : ¬ p 0 7) (_x16 : p 2 5) (_x4 : p 0 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c911 h _x7 _x5 h1 _x15 t _x13)
  have h4 : ¬ p 3 7 := fun t => c2360 h h2 h3 _x16 _x27 t h0
  have h5 : ¬ p 4 7 := fun t => c2432 h h2 h3 _x16 _x27 t _x24
  have h6 : p 0 2 := Classical.byContradiction (fun t => c1649 h _x7 t _x15 h1 _x20 h4)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c1749 h _x7 _x5 h1 _x15 t h4)
  have h8 : ¬ p 0 3 := fun t => c5541 h t h6
  have h9 : ¬ p 1 4 := fun t => c188 h _x4 h6 h7 h0 h2 t
  have h10 : ¬ p 1 5 := fun t => c744 h _x4 h6 _x16 t h2 _x24
  exact c1245 h _x7 h8 _x20 h10 h9 h5
theorem c7141 (_x5 : p 0 5) (_x16 : p 2 5) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c7139 h t _x16 _x17 _x24 _x27
  have h1 : p 0 4 := Classical.byContradiction (fun t => c7135 h t _x17 _x24 _x27)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 2 7 := fun t => c1932 h _x5 h1 _x24 _x17 t _x27
  have h6 : ¬ p 3 7 := fun t => c2004 h _x5 h1 _x24 h2 t _x27
  have h7 : ¬ p 1 2 := fun t => c778 h _x5 h1 _x24 h4 t _x16
  have h8 : ¬ p 1 4 := fun t => c764 h _x5 h1 t h4 _x17 _x16
  exact c2199 h h8 h7 h5 h6 h0 h3
theorem c7142 (_x15 : ¬ p 2 4) (_x16 : p 2 5) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 5 := fun t => c7141 h t _x16 _x17 _x24 _x27
  have h1 : ¬ p 3 5 := fun t => c7139 h t _x16 _x17 _x24 _x27
  have h2 : p 0 4 := Classical.byContradiction (fun t => c7135 h t _x17 _x24 _x27)
  have h3 : ¬ p 0 7 := fun t => c1930 h t h2 _x24 _x17 _x16 _x27
  have h4 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h5 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c7140 h h0 t _x15 h1 h3 _x16 h2 _x24 _x27)
  have h8 : ¬ p 1 4 := fun t => c2458 h h7 t _x24 _x17 _x16 _x27
  have h9 : ¬ p 2 3 := fun t => c2418 h h7 h6 h4 t _x16 _x27
  have h10 : p 4 7 := Classical.byContradiction (fun t => c1745 h h3 h0 h1 h9 _x15 t)
  have h11 : p 3 7 := Classical.byContradiction (fun t => c1749 h h3 h0 h5 _x15 h9 t)
  have h12 : p 0 1 := Classical.byContradiction (fun t => c25 h h0 t h8 _x15 h9 h1)
  exact c1308 h h2 h12 h6 h4 h11 h10
theorem c7143 (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x13 : ¬ p 1 7) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x20 : ¬ p 3 5) (_x7 : ¬ p 0 7) (_x17 : p 2 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 0 6 := Classical.byContradiction (fun t => c1511 h _x7 t h1 h0 _x10 _x13)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c1291 h _x7 _x5 _x20 t _x10 _x13)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c1293 h _x7 _x5 h0 _x10 t _x22)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c1193 h _x7 t _x10 h0 _x20 _x22)
  exact c138 h h2 h5 h4 h3 _x15 _x17
theorem c7144 (_x1 : p 0 1) (_x25 : ¬ p 4 7) (_x10 : p 1 4) (_x15 : p 2 4) (_x7 : ¬ p 0 7) (_x16 : p 2 5) (_x4 : p 0 4) (_x17 : p 2 6) (_x21 : p 3 6) (_x24 : p 4 6) (_x23 : ¬ p 4 5) : False := by
  have h0 : ¬ p 1 5 := fun t => c700 h _x4 _x1 t _x16 _x17 _x24
  have h1 : ¬ p 0 3 := fun t => c148 h t _x1 _x10 _x15 _x17 _x21
  have h2 : ¬ p 1 3 := fun t => c142 h _x4 _x1 t _x21 _x17 _x15
  exact c1229 h _x7 h1 h2 h0 _x23 _x25
theorem c7145 (_x16 : p 2 5) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c7135 h t _x17 _x24 _x27)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 0 7 := fun t => c1930 h t h0 _x24 _x17 _x16 _x27
  have h5 : ¬ p 3 5 := fun t => c7139 h t _x16 _x17 _x24 _x27
  have h6 : ¬ p 0 5 := fun t => c7141 h t _x16 _x17 _x24 _x27
  have h7 : p 2 4 := Classical.byContradiction (fun t => c7142 h t _x16 _x17 _x24 _x27)
  have h8 : ¬ p 1 7 := fun t => c2490 h t h3 _x24 h7 _x16 _x27
  have h9 : ¬ p 3 7 := fun t => c2604 h _x16 h7 _x24 h1 t _x27
  have h10 : p 1 4 := Classical.byContradiction (fun t => c7143 h t h9 h8 h7 h6 h5 h4 _x17 _x27)
  have h11 : ¬ p 4 7 := fun t => c2468 h h3 h10 t _x27 _x16 _x17
  have h12 : ¬ p 0 1 := fun t => c7144 h t h11 h10 h7 h4 _x16 h0 _x17 h1 _x24 h2
  have h13 : p 1 3 := Classical.byContradiction (fun t => c1185 h h6 h12 t h9 h11 h2)
  have h14 : p 0 3 := Classical.byContradiction (fun t => c1219 h t h12 h8 h11 h2 h5)
  exact c212 h h0 h14 h13 h3 _x17 h7
theorem c7146 (_x1 : ¬ p 0 1) (_x22 : ¬ p 3 7) (_x5 : ¬ p 0 5) (_x7 : ¬ p 0 7) (_x13 : ¬ p 1 7) (_x20 : ¬ p 3 5) (_x16 : ¬ p 2 5) (_x4 : p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 1 2 := Classical.byContradiction (fun t => c485 h _x7 _x1 t _x16 _x20 _x22)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c1213 h _x5 _x1 _x13 _x22 t h0)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c521 h _x5 _x1 _x13 _x22 t _x16)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c1385 h t _x1 _x13 _x22 _x20 h2)
  exact c240 h h6 _x4 h4 h5 h3 h1
theorem c7147 (_x1 : p 0 1) (_x5 : ¬ p 0 5) (_x7 : ¬ p 0 7) (_x13 : ¬ p 1 7) (_x15 : p 2 4) (_x16 : ¬ p 2 5) (_x4 : p 0 4) (_x17 : p 2 6) (_x21 : p 3 6) (_x12 : p 1 6) : False := by
  have h0 : ¬ p 1 3 := fun t => c142 h _x4 _x1 t _x21 _x17 _x15
  have h1 : ¬ p 2 3 := fun t => c162 h _x4 _x1 _x12 _x21 t _x15
  exact c595 h _x7 _x5 _x16 h1 h0 _x13
theorem c7149 (_x9 : p 1 3) (_x22 : p 3 7) (_x1 : ¬ p 0 1) (_x13 : ¬ p 1 7) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x17 : p 2 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 0 3 := fun t => c212 h _x4 t _x9 h1 _x17 _x15
  have h3 : ¬ p 4 7 := fun t => c2324 h h1 _x9 _x22 t _x15 _x17
  exact c1219 h h2 _x1 _x13 h3 h0 _x20
theorem c7150 (_x5 : ¬ p 0 5) (_x7 : ¬ p 0 7) (_x13 : ¬ p 1 7) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x16 : ¬ p 2 5) (_x4 : p 0 4) (_x17 : p 2 6) (_x21 : p 3 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 0 1 := fun t => c7147 h t _x5 _x7 _x13 _x15 _x16 _x4 _x17 _x21 h1
  have h4 : p 3 7 := Classical.byContradiction (fun t => c7146 h h3 t _x5 _x7 _x13 _x20 _x16 _x4 _x27)
  have h5 : ¬ p 1 3 := fun t => c7149 h t h4 h3 _x13 _x15 _x20 _x4 _x17 _x27
  have h6 : p 3 4 := Classical.byContradiction (fun t => c1295 h _x7 _x5 h0 t h5 _x13)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c497 h _x7 h3 h5 _x20 _x16 t)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1439 h _x7 t h2 _x20 h5 _x13)
  exact c1804 h h8 _x4 h6 h4 h7 _x17
theorem c7151 (_x1 : ¬ p 0 1) (_x22 : ¬ p 3 7) (_x11 : ¬ p 1 5) (_x18 : ¬ p 2 7) (_x13 : ¬ p 1 7) (_x20 : ¬ p 3 5) (_x16 : ¬ p 2 5) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c519 h t _x1 _x13 _x18 _x16 _x20)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c511 h t _x1 _x11 _x20 _x22 _x18)
  exact c5541 h h0 h1
theorem c7152 (_x5 : p 0 5) (_x13 : ¬ p 1 7) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 5 := fun t => c7145 h t _x17 _x24 _x27
  have h1 : p 0 4 := Classical.byContradiction (fun t => c7135 h t _x17 _x24 _x27)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 2 7 := fun t => c1932 h _x5 h1 _x24 _x17 t _x27
  have h6 : ¬ p 1 5 := fun t => c772 h _x5 h1 _x15 _x17 h4 t
  have h7 : ¬ p 3 7 := fun t => c2004 h _x5 h1 _x24 h2 t _x27
  have h8 : p 0 1 := Classical.byContradiction (fun t => c7151 h t h7 h6 h5 _x13 _x20 h0)
  have h9 : ¬ p 1 3 := fun t => c142 h h1 h8 t h2 _x17 _x15
  have h10 : ¬ p 2 3 := fun t => c162 h h1 h8 h4 h2 t _x15
  have h11 : ¬ p 4 7 := fun t => c1452 h _x5 h8 h4 _x24 t _x27
  exact c2217 h h6 h9 h10 h5 h11 h3
theorem c7153 (_x1 : p 0 1) (_x7 : p 0 7) (_x15 : p 2 4) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c7135 h t _x17 _x24 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 1 5 := fun t => c1474 h _x7 h0 _x24 h1 t _x27
  have h3 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : ¬ p 1 3 := fun t => c142 h h0 _x1 t h3 _x17 _x15
  have h6 : ¬ p 2 3 := fun t => c162 h h0 _x1 h1 h3 t _x15
  have h7 : ¬ p 2 7 := fun t => c926 h _x7 _x1 h1 _x24 _x15 t
  have h8 : ¬ p 4 7 := fun t => c922 h _x7 _x1 h1 _x17 _x15 t
  exact c2217 h h2 h5 h6 h7 h8 h4
theorem c7154 (_x13 : ¬ p 1 7) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 5 := fun t => c7145 h t _x17 _x24 _x27
  have h1 : p 0 4 := Classical.byContradiction (fun t => c7135 h t _x17 _x24 _x27)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 0 5 := fun t => c7152 h t _x13 _x15 _x20 _x17 _x24 _x27
  have h6 : p 0 7 := Classical.byContradiction (fun t => c7150 h h5 t _x13 _x15 _x20 h0 h1 _x17 h2 _x27)
  have h7 : ¬ p 1 5 := fun t => c1474 h h6 h1 _x24 h4 t _x27
  have h8 : ¬ p 3 7 := fun t => c1798 h h6 h1 _x15 _x17 h2 t
  have h9 : ¬ p 0 1 := fun t => c7153 h t h6 _x15 _x17 _x24 _x27
  have h10 : p 3 4 := Classical.byContradiction (fun t => c1213 h h5 h9 _x13 h8 t h3)
  have h11 : p 2 7 := Classical.byContradiction (fun t => c7151 h h9 h8 h7 t _x13 _x20 h0)
  exact c1802 h h6 h1 h10 h2 _x17 h11
theorem c7155 (_x18 : p 2 7) (_x1 : ¬ p 0 1) (_x13 : p 1 7) (_x15 : p 2 4) (_x4 : p 0 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 0 6 := fun t => c964 h t _x4 _x15 _x18 _x13 h2
  have h5 : ¬ p 1 3 := fun t => c2318 h _x13 t h0 _x24 _x15 _x18
  have h6 : ¬ p 3 4 := fun t => c2348 h _x13 h2 h0 t _x15 _x18
  exact c1057 h h4 _x1 h5 h6 h1 h3
theorem c7156 (_x1 : ¬ p 0 1) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c7135 h t _x17 _x24 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c7154 h t _x15 _x20 _x17 _x24 _x27)
  have h3 : ¬ p 0 7 := fun t => c962 h t h0 _x15 _x17 h1 h2
  have h4 : ¬ p 2 5 := fun t => c7145 h t _x17 _x24 _x27
  have h5 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h6 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h7 : ¬ p 2 7 := fun t => c7155 h t _x1 h2 _x15 h0 _x24 _x27
  have h8 : p 1 3 := Classical.byContradiction (fun t => c497 h h3 _x1 t _x20 h4 h7)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c809 h h3 _x1 t h6 h4 h7)
  have h10 : ¬ p 0 3 := fun t => c212 h h0 t h8 h1 _x17 _x15
  have h11 : ¬ p 4 7 := fun t => c2314 h h2 h8 h5 _x17 _x15 t
  have h12 : ¬ p 0 2 := fun t => c202 h h0 t _x17 h5 h8 h9
  exact c1675 h h10 h12 h7 h11 h6 _x20
theorem c7157 (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 5 := fun t => c7145 h t _x17 _x24 _x27
  have h1 : p 0 4 := Classical.byContradiction (fun t => c7135 h t _x17 _x24 _x27)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 1 7 := Classical.byContradiction (fun t => c7154 h t _x15 _x20 _x17 _x24 _x27)
  have h7 : ¬ p 0 5 := fun t => c1476 h t h1 _x24 h4 h6 _x27
  have h8 : ¬ p 0 7 := fun t => c962 h t h1 _x15 _x17 h4 h6
  have h9 : p 0 1 := Classical.byContradiction (fun t => c7156 h t _x15 _x20 _x17 _x24 _x27)
  have h10 : ¬ p 2 7 := fun t => c932 h h1 h9 h6 t _x17 _x24
  have h11 : ¬ p 1 3 := fun t => c142 h h1 h9 t h2 _x17 _x15
  have h12 : ¬ p 2 3 := fun t => c162 h h1 h9 h4 h2 t _x15
  have h13 : ¬ p 3 7 := fun t => c1316 h h1 h9 h6 t h2 _x24
  have h14 : p 1 2 := Classical.byContradiction (fun t => c593 h h8 h7 h0 t h11 h13)
  have h15 : p 3 4 := Classical.byContradiction (fun t => c1751 h h8 h7 h3 t h12 h10)
  have h16 : p 0 6 := Classical.byContradiction (fun t => c1895 h h8 t h5 _x20 h12 h10)
  exact c126 h h16 h9 h14 _x15 h15 h2
theorem c7158 (_x1 : p 0 1) (_x13 : p 1 7) (_x20 : ¬ p 3 5) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c7135 h t _x17 _x24 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 0 5 := fun t => c1476 h t h0 _x24 h1 _x13 _x27
  have h3 : ¬ p 2 4 := fun t => c7157 h t _x20 _x17 _x24 _x27
  have h4 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h5 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h6 : ¬ p 2 7 := fun t => c932 h h0 _x1 _x13 t _x17 _x24
  have h7 : ¬ p 3 7 := fun t => c1316 h h0 _x1 _x13 t h4 _x24
  have h8 : p 0 3 := Classical.byContradiction (fun t => c1709 h h2 t h7 h6 h3 h5)
  have h9 : ¬ p 0 2 := fun t => c5541 h h8 t
  have h10 : ¬ p 4 7 := fun t => c1332 h h0 h8 h4 h1 _x13 t
  exact c1653 h h2 h9 h3 h10 h7 _x20
theorem c7159 (_x22 : ¬ p 3 7) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x5 : ¬ p 0 5) (_x15 : ¬ p 2 4) (_x20 : ¬ p 3 5) (_x16 : ¬ p 2 5) (_x4 : p 0 4) (_x17 : p 2 6) (_x24 : p 4 6) (_x23 : ¬ p 4 5) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c501 h _x5 _x1 t _x22 _x18 _x16)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c489 h _x5 _x1 t _x18 _x22 _x20)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c1709 h _x5 t _x22 _x18 _x15 _x23)
  exact c208 h _x4 h2 h0 h1 _x17 _x24
theorem c7160 (_x18 : ¬ p 2 7) (_x13 : p 1 7) (_x20 : ¬ p 3 5) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c7158 h t _x13 _x20 _x17 _x24 _x27
  have h1 : p 0 4 := Classical.byContradiction (fun t => c7135 h t _x17 _x24 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 0 5 := fun t => c1476 h t h1 _x24 h2 _x13 _x27
  have h4 : ¬ p 2 4 := fun t => c7157 h t _x20 _x17 _x24 _x27
  have h5 : ¬ p 2 5 := fun t => c7145 h t _x17 _x24 _x27
  have h6 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h7 : p 3 7 := Classical.byContradiction (fun t => c7159 h t _x18 h0 h3 h4 _x20 h5 h1 _x17 _x24 h6)
  have h8 : ¬ p 0 3 := fun t => c1338 h h1 t h7 _x13 h2 _x24
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1705 h t h8 _x20 h6 h4 _x18)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c7 h h8 h0 t h4 h6 _x20)
  exact c968 h h9 h1 _x24 _x17 h10 _x13
theorem c7161 (_x13 : p 1 7) (_x20 : ¬ p 3 5) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c7157 h t _x20 _x17 _x24 _x27
  have h1 : p 0 4 := Classical.byContradiction (fun t => c7135 h t _x17 _x24 _x27)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 0 1 := fun t => c7158 h t _x13 _x20 _x17 _x24 _x27
  have h6 : p 2 7 := Classical.byContradiction (fun t => c7160 h t _x13 _x20 _x17 _x24 _x27)
  have h7 : ¬ p 0 2 := fun t => c954 h h1 t h6 _x13 h4 _x24
  have h8 : p 1 3 := Classical.byContradiction (fun t => c23 h h7 h5 t _x20 h3 h0)
  have h9 : ¬ p 1 5 := fun t => c2388 h t h8 h2 _x17 h6 _x27
  have h10 : ¬ p 3 4 := fun t => c2310 h _x13 h8 t _x24 _x17 h6
  exact c43 h h7 h5 h9 _x20 h10 h0
theorem c7162 (_x18 : p 2 7) (_x1 : ¬ p 0 1) (_x20 : ¬ p 3 5) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c7161 h t _x20 _x17 _x24 _x27
  have h1 : ¬ p 2 4 := fun t => c7157 h t _x20 _x17 _x24 _x27
  have h2 : ¬ p 2 5 := fun t => c7145 h t _x17 _x24 _x27
  have h3 : p 0 4 := Classical.byContradiction (fun t => c7135 h t _x17 _x24 _x27)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h5 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h7 : ¬ p 0 5 := fun t => c1932 h t h3 _x24 _x17 _x18 _x27
  have h8 : p 4 7 := Classical.byContradiction (fun t => c833 h h7 _x1 h0 t h1 h2)
  have h9 : ¬ p 0 3 := fun t => c1788 h h3 t h4 _x17 _x18 h8
  have h10 : p 1 2 := Classical.byContradiction (fun t => c7 h h9 _x1 t h1 h5 _x20)
  have h11 : p 1 4 := Classical.byContradiction (fun t => c27 h h9 _x1 t h1 h2 _x20)
  have h12 : ¬ p 0 7 := fun t => c966 h t h3 _x24 h6 h10 _x18
  have h13 : ¬ p 3 7 := fun t => c2292 h h11 h10 _x17 h4 t h8
  have h14 : ¬ p 2 3 := fun t => c2338 h h6 h11 h8 _x18 t h4
  exact c1749 h h12 h7 h5 h1 h14 h13
theorem c7163 (_x1 : ¬ p 0 1) (_x20 : ¬ p 3 5) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c7161 h t _x20 _x17 _x24 _x27
  have h1 : ¬ p 2 4 := fun t => c7157 h t _x20 _x17 _x24 _x27
  have h2 : ¬ p 2 5 := fun t => c7145 h t _x17 _x24 _x27
  have h3 : p 0 4 := Classical.byContradiction (fun t => c7135 h t _x17 _x24 _x27)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h5 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h6 : ¬ p 2 7 := fun t => c7162 h t _x1 _x20 _x17 _x24 _x27
  have h7 : p 1 3 := Classical.byContradiction (fun t => c2233 h h0 t _x20 h5 h1 h6)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c829 h t _x1 h0 h6 h1 h5)
  have h9 : p 0 3 := Classical.byContradiction (fun t => c519 h t _x1 h0 h6 h2 _x20)
  have h10 : ¬ p 1 5 := fun t => c1164 h h8 h3 _x24 h4 h7 t
  have h11 : ¬ p 3 7 := fun t => c2004 h h8 h3 _x24 h4 t _x27
  have h12 : ¬ p 4 7 := fun t => c1980 h h8 h9 h4 _x24 t _x27
  have h13 : ¬ p 1 2 := fun t => c208 h h3 h9 h7 t _x17 _x24
  exact c2181 h h10 h13 h1 h12 h11 _x20
theorem c7164 (_x5 : p 0 5) (_x14 : ¬ p 2 3) (_x9 : p 1 3) (_x13 : ¬ p 1 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : ¬ p 3 7 := fun t => c2004 h _x5 _x4 _x24 h0 t _x27
  have h3 : ¬ p 1 5 := fun t => c1164 h _x5 _x4 _x24 h0 _x9 t
  exact c2277 h _x13 h3 h1 _x15 _x14 h2
theorem c7165 (_x22 : ¬ p 3 7) (_x5 : ¬ p 0 5) (_x10 : p 1 4) (_x18 : ¬ p 2 7) (_x13 : ¬ p 1 7) (_x15 : ¬ p 2 4) (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x17 : p 2 6) (_x21 : p 3 6) (_x23 : ¬ p 4 5) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c2177 h _x13 t _x15 _x23 _x20 _x22)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c1709 h _x5 t _x22 _x18 _x15 _x23)
  exact c228 h _x4 h1 _x21 _x17 h0 _x10
theorem c7166 (_x18 : ¬ p 2 7) (_x20 : ¬ p 3 5) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c7163 h t _x20 _x17 _x24 _x27)
  have h1 : ¬ p 1 7 := fun t => c7161 h t _x20 _x17 _x24 _x27
  have h2 : ¬ p 2 4 := fun t => c7157 h t _x20 _x17 _x24 _x27
  have h3 : p 0 4 := Classical.byContradiction (fun t => c7135 h t _x17 _x24 _x27)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h5 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c2233 h h1 t _x20 h5 h2 _x18)
  have h8 : ¬ p 2 3 := fun t => c136 h h3 h0 h7 t _x17 _x24
  have h9 : p 1 4 := Classical.byContradiction (fun t => c2263 h h1 t h5 _x20 h8 _x18)
  have h10 : ¬ p 0 5 := fun t => c7164 h t h8 h7 h1 h2 h3 _x24 _x27
  have h11 : p 3 7 := Classical.byContradiction (fun t => c7165 h t h10 h9 _x18 h1 h2 _x20 h3 _x17 h4 h5)
  have h12 : ¬ p 0 7 := fun t => c1302 h t h0 h9 _x24 h4 h11
  have h13 : ¬ p 4 7 := fun t => c1308 h h3 h0 h6 h4 h11 t
  exact c1745 h h12 h10 _x20 h8 h2 h13
theorem c7167 (_x20 : ¬ p 3 5) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 5 := fun t => c7145 h t _x17 _x24 _x27
  have h1 : p 0 4 := Classical.byContradiction (fun t => c7135 h t _x17 _x24 _x27)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 2 4 := fun t => c7157 h t _x20 _x17 _x24 _x27
  have h5 : ¬ p 1 7 := fun t => c7161 h t _x20 _x17 _x24 _x27
  have h6 : p 0 1 := Classical.byContradiction (fun t => c7163 h t _x20 _x17 _x24 _x27)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c7166 h t _x20 _x17 _x24 _x27)
  have h8 : ¬ p 4 7 := fun t => c924 h h1 h6 h3 _x17 h7 t
  have h9 : p 1 3 := Classical.byContradiction (fun t => c2229 h h5 t _x20 h0 h4 h8)
  have h10 : ¬ p 1 5 := fun t => c2388 h t h9 h2 _x17 h7 _x27
  have h11 : ¬ p 2 3 := fun t => c136 h h1 h6 h9 t _x17 _x24
  exact c2273 h h5 h10 _x20 h11 h4 h8
theorem c7168 (_x18 : p 2 7) (_x15 : ¬ p 2 4) (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c7135 h t _x17 _x24 _x27)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c7167 h t _x17 _x24 _x27)
  have h3 : ¬ p 0 7 := fun t => c2002 h t h0 _x24 h1 h2 _x27
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 1 2 := fun t => c2374 h h5 t _x18 _x27 h2 h1
  have h7 : ¬ p 0 5 := fun t => c1932 h t h0 _x24 _x17 _x18 _x27
  exact c911 h h3 h7 h4 _x15 h6 _x13
theorem c7169 (_x5 : ¬ p 0 5) (_x6 : p 0 6) (_x18 : ¬ p 2 7) (_x15 : ¬ p 2 4) (_x13 : ¬ p 1 7) (_x7 : ¬ p 0 7) (_x20 : p 3 5) (_x16 : ¬ p 2 5) (_x4 : p 0 4) (_x17 : p 2 6) (_x21 : p 3 6) (_x24 : p 4 6) (_x23 : ¬ p 4 5) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c829 h _x5 t _x13 _x18 _x15 _x23)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c907 h _x7 _x5 _x16 _x15 t _x13)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c911 h _x7 _x5 _x23 _x15 t _x13)
  have h3 : ¬ p 1 5 := fun t => c1084 h _x4 h0 t _x20 _x21 _x24
  have h4 : ¬ p 2 3 := fun t => c230 h _x6 _x4 h1 h2 t _x21
  have h5 : ¬ p 0 3 := fun t => c228 h _x4 t _x21 _x17 h2 h1
  exact c579 h _x5 h5 h4 _x18 _x13 h3
theorem c7170 (_x5 : p 0 5) (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c7167 h t _x17 _x24 _x27)
  have h1 : ¬ p 2 5 := fun t => c7145 h t _x17 _x24 _x27
  have h2 : p 0 4 := Classical.byContradiction (fun t => c7135 h t _x17 _x24 _x27)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 1 4 := fun t => c1148 h _x5 h2 t h5 h3 h0
  have h7 : ¬ p 2 3 := fun t => c1618 h _x5 h2 _x24 _x17 t h0
  have h8 : ¬ p 3 7 := fun t => c2004 h _x5 h2 _x24 h3 t _x27
  exact c2261 h _x13 h6 h4 h1 h7 h8
theorem c7171 (_x15 : ¬ p 2 4) (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 5 := fun t => c7170 h t _x13 _x17 _x24 _x27
  have h1 : p 0 4 := Classical.byContradiction (fun t => c7135 h t _x17 _x24 _x27)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c7167 h t _x17 _x24 _x27)
  have h4 : ¬ p 0 7 := fun t => c2002 h t h1 _x24 h2 h3 _x27
  have h5 : ¬ p 2 5 := fun t => c7145 h t _x17 _x24 _x27
  have h6 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : ¬ p 2 7 := fun t => c7168 h t _x15 _x13 _x17 _x24 _x27
  have h9 : p 0 6 := Classical.byContradiction (fun t => c1967 h h4 t h7 h6 _x15 h8)
  exact c7169 h h0 h9 h8 _x15 _x13 h4 h3 h5 h1 _x17 h2 _x24 h6
theorem c7172 (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c7135 h t _x17 _x24 _x27)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c7167 h t _x17 _x24 _x27)
  have h3 : ¬ p 0 7 := fun t => c2002 h t h0 _x24 h1 h2 _x27
  have h4 : ¬ p 2 5 := fun t => c7145 h t _x17 _x24 _x27
  have h5 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h7 : ¬ p 0 5 := fun t => c7170 h t _x13 _x17 _x24 _x27
  have h8 : p 2 4 := Classical.byContradiction (fun t => c7171 h t _x13 _x17 _x24 _x27)
  have h9 : ¬ p 2 7 := fun t => c2602 h t h8 _x24 h1 h2 _x27
  have h10 : ¬ p 4 7 := fun t => c2612 h _x17 h8 t _x27 h2 h1
  have h11 : ¬ p 0 1 := fun t => c7147 h t h7 h3 _x13 h8 h4 h0 _x17 h1 h6
  have h12 : p 1 4 := Classical.byContradiction (fun t => c809 h h3 h11 t h5 h4 h9)
  have h13 : p 0 2 := Classical.byContradiction (fun t => c835 h t h11 _x13 h10 h5 h4)
  have h14 : p 1 2 := Classical.byContradiction (fun t => c797 h h3 h11 t h4 h5 h10)
  have h15 : ¬ p 1 5 := fun t => c2132 h t h12 h8 _x17 h1 h2
  have h16 : ¬ p 3 4 := fun t => c178 h h0 h13 h14 h6 h1 t
  exact c6838 h h15 h16 _x13 _x17 h13 h8 h3 _x24 h2 _x27
theorem c7173 (_x17 : p 2 6) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c7135 h t _x17 _x24 _x27)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c7167 h t _x17 _x24 _x27)
  have h5 : ¬ p 0 7 := fun t => c2002 h t h3 _x24 h0 h4 _x27
  have h6 : p 1 7 := Classical.byContradiction (fun t => c7172 h t _x17 _x24 _x27)
  have h7 : ¬ p 0 5 := fun t => c1476 h t h3 _x24 h2 h6 _x27
  have h8 : ¬ p 1 4 := fun t => c2530 h h6 t _x24 h0 h4 _x27
  have h9 : ¬ p 1 2 := fun t => c2362 h h6 t _x17 h0 h4 _x27
  have h10 : ¬ p 3 4 := fun t => c2562 h h6 h2 _x24 t h4 _x27
  have h11 : ¬ p 2 3 := fun t => c2414 h h6 h2 _x17 t h4 _x27
  have h12 : p 2 7 := Classical.byContradiction (fun t => c909 h h5 h7 h1 h8 h9 t)
  have h13 : p 0 1 := Classical.byContradiction (fun t => c1 h h7 t h9 h11 h10 h1)
  exact c932 h h3 h13 h6 h12 _x17 _x24
theorem c7174 (_x18 : p 2 7) (_x5 : ¬ p 0 5) (_x13 : p 1 7) (_x7 : ¬ p 0 7) (_x20 : p 3 5) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 3 4 := fun t => c2562 h _x13 h0 _x24 t _x20 _x27
  have h2 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h3 : ¬ p 1 4 := fun t => c2530 h _x13 t _x24 h2 _x20 _x27
  have h4 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h5 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 1 2 := fun t => c2374 h h0 t _x18 _x27 _x20 h2
  have h8 : ¬ p 2 5 := fun t => c2420 h _x13 h0 h2 _x20 t _x18
  have h9 : p 1 3 := Classical.byContradiction (fun t => c2087 h t h7 h4 h6 h5 h1)
  have h10 : p 4 7 := Classical.byContradiction (fun t => c905 h _x7 _x5 h8 h7 h3 t)
  exact c2504 h h0 h9 _x20 _x27 h10 _x24
theorem c7175 (_x13 : p 1 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h1 : ¬ p 0 7 := fun t => c2002 h t _x4 _x24 h0 _x20 _x27
  have h2 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 0 5 := fun t => c1476 h t _x4 _x24 h4 _x13 _x27
  have h7 : ¬ p 1 4 := fun t => c2530 h _x13 t _x24 h0 _x20 _x27
  have h8 : ¬ p 3 4 := fun t => c2562 h _x13 h4 _x24 t _x20 _x27
  have h9 : ¬ p 2 7 := fun t => c7174 h t h6 _x13 h1 _x20 _x24 _x27
  have h10 : p 3 7 := Classical.byContradiction (fun t => c2639 h h9 h2 h5 h3 h8 t)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c909 h h1 h6 h3 h7 t h9)
  have h12 : ¬ p 0 1 := fun t => c1316 h _x4 t _x13 h10 h0 _x24
  have h13 : ¬ p 2 4 := fun t => c2286 h _x13 h11 t _x24 h0 h10
  exact c687 h h6 h12 h7 h13 h2 h5
theorem c7176 (_x18 : ¬ p 2 7) (_x20 : p 3 5) (_x4 : p 0 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c7175 h t _x20 _x4 _x24 _x27
  have h1 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h2 : ¬ p 0 7 := fun t => c2002 h t _x4 _x24 h1 _x20 _x27
  have h3 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 1 4 := Classical.byContradiction (fun t => c2453 h h0 t h4 h6 h3 _x18)
  have h8 : ¬ p 4 7 := fun t => c2540 h h5 h7 t _x27 _x20 h1
  have h9 : ¬ p 0 5 := fun t => c1148 h t _x4 h7 h5 h1 _x20
  have h10 : p 1 2 := Classical.byContradiction (fun t => c2437 h h0 t h3 h6 h4 h8)
  have h11 : p 0 2 := Classical.byContradiction (fun t => c1909 h h2 t h3 h6 h4 h8)
  have h12 : p 0 6 := Classical.byContradiction (fun t => c1947 h t h9 h4 h8 _x18 h3)
  have h13 : p 2 4 := Classical.byContradiction (fun t => c1949 h h2 h9 h6 h3 t h8)
  have h14 : ¬ p 0 3 := fun t => c226 h _x4 t h1 h5 h10 h13
  have h15 : ¬ p 1 3 := fun t => c234 h h12 _x4 h13 h10 t h1
  exact c6559 h h8 h15 h11 _x20 h0 h4 h14 h13 _x24 h6
theorem c7177 (_x20 : p 3 5) (_x4 : p 0 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h1 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 0 7 := fun t => c2002 h t _x4 _x24 h1 _x20 _x27
  have h6 : ¬ p 1 7 := fun t => c7175 h t _x20 _x4 _x24 _x27
  have h7 : p 2 7 := Classical.byContradiction (fun t => c7176 h t _x20 _x4 _x24 _x27)
  have h8 : ¬ p 1 2 := fun t => c2374 h h3 t h7 _x27 _x20 h1
  have h9 : p 4 7 := Classical.byContradiction (fun t => c2437 h h6 h8 h0 h4 h2 t)
  have h10 : ¬ p 1 4 := fun t => c2540 h h3 t h9 _x27 _x20 h1
  have h11 : ¬ p 0 6 := fun t => c2012 h t _x4 h9 _x27 _x20 h1
  exact c1511 h h5 h11 h4 h2 h10 h6
theorem c7178 (_x10 : ¬ p 1 4) (_x7 : ¬ p 0 7) (_x18 : p 2 7) (_x13 : ¬ p 1 7) (_x20 : ¬ p 3 5) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 0 3 := Classical.byContradiction (fun t => c1249 h _x7 t _x20 h1 _x10 _x13)
  have h5 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h6 : p 4 7 := Classical.byContradiction (fun t => c1909 h _x7 h5 h0 h3 h1 t)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c865 h _x7 h5 t h1 _x10 _x13)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c1021 h _x7 h5 h0 h3 t _x13)
  exact c2472 h h2 h8 h7 _x18 h6 _x24
theorem c7179 (_x2 : ¬ p 0 2) (_x10 : p 1 4) (_x7 : ¬ p 0 7) (_x13 : ¬ p 1 7) (_x20 : ¬ p 3 5) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h1 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 1 5 := Classical.byContradiction (fun t => c1021 h _x7 _x2 h0 h2 t _x13)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c1837 h _x7 _x2 h0 h2 _x20 t)
  exact c2532 h h3 _x10 _x24 h1 h4 _x27
theorem c7181 (_x7 : ¬ p 0 7) (_x18 : p 2 7) (_x13 : ¬ p 1 7) (_x4 : p 0 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c7177 h t _x4 _x24 _x27
  have h1 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h2 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 1 4 := Classical.byContradiction (fun t => c7178 h t _x7 _x18 _x13 h0 _x24 _x27)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c7179 h t h5 _x7 _x13 h0 _x24 _x27)
  have h7 : ¬ p 1 5 := fun t => c876 h _x4 h6 _x18 _x27 t h5
  have h8 : ¬ p 3 7 := fun t => c1772 h _x4 h6 _x18 t h2 _x24
  have h9 : ¬ p 2 3 := fun t => c188 h _x4 h6 t h2 h3 h5
  exact c2405 h _x13 h7 h4 h1 h9 h8
theorem c7182 (_x18 : p 2 7) (_x13 : ¬ p 1 7) (_x4 : p 0 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h1 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 0 7 := Classical.byContradiction (fun t => c7181 h t _x18 _x13 _x4 _x24 _x27)
  have h6 : ¬ p 1 5 := fun t => c1474 h h5 _x4 _x24 h3 t _x27
  have h7 : ¬ p 2 3 := fun t => c1808 h h5 _x4 _x24 h1 t _x18
  have h8 : p 3 7 := Classical.byContradiction (fun t => c2405 h _x13 h6 h4 h0 h7 t)
  have h9 : ¬ p 0 5 := fun t => c2004 h t _x4 _x24 h1 h8 _x27
  have h10 : ¬ p 1 3 := fun t => c1350 h h5 _x4 _x24 h3 t h8
  have h11 : ¬ p 0 2 := fun t => c1772 h _x4 t _x18 h8 h1 _x24
  have h12 : ¬ p 1 4 := fun t => c1342 h h5 _x4 t h3 h1 h8
  exact c61 h h9 h11 h7 h10 h12 h2
theorem c7183 (_x7 : p 0 7) (_x13 : ¬ p 1 7) (_x4 : p 0 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : ¬ p 2 7 := fun t => c7182 h t _x13 _x4 _x24 _x27
  have h4 : p 1 4 := Classical.byContradiction (fun t => c2453 h _x13 t h2 h1 h0 h3)
  have h5 : ¬ p 3 5 := fun t => c7177 h t _x4 _x24 _x27
  have h6 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h8 : ¬ p 1 5 := fun t => c1474 h _x7 _x4 _x24 h7 t _x27
  have h9 : ¬ p 3 7 := fun t => c1342 h _x7 _x4 h4 h7 h6 t
  have h10 : p 1 2 := Classical.byContradiction (fun t => c2365 h _x13 t h0 h1 h5 h9)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c2405 h _x13 h8 h1 h0 t h9)
  have h12 : ¬ p 2 5 := fun t => c878 h _x7 _x4 h4 h10 t _x27
  have h13 : ¬ p 0 1 := fun t => c124 h _x4 t h10 h11 h6 _x24
  exact c7151 h h13 h9 h8 h3 _x13 h5 h12
theorem c7184 (_x13 : ¬ p 1 7) (_x4 : p 0 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c7177 h t _x4 _x24 _x27
  have h1 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 2 7 := fun t => c7182 h t _x13 _x4 _x24 _x27
  have h5 : p 1 4 := Classical.byContradiction (fun t => c2453 h _x13 t h2 h3 h1 h4)
  have h6 : ¬ p 0 7 := fun t => c7183 h t _x13 _x4 _x24 _x27
  have h7 : p 0 3 := Classical.byContradiction (fun t => c1853 h h6 t h0 h3 h1 h4)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c7179 h t h5 h6 _x13 h0 _x24 _x27)
  exact c5541 h h7 h8
theorem c7185 (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c7184 h t _x4 _x24 _x27)
  have h1 : ¬ p 3 5 := fun t => c7177 h t _x4 _x24 _x27
  have h2 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h3 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 0 3 := Classical.byContradiction (fun t => c1853 h _x7 t h1 h6 h2 _x18)
  have h8 : ¬ p 0 2 := fun t => c5541 h h7 t
  have h9 : ¬ p 4 7 := fun t => c1332 h _x4 h7 h3 h5 h0 t
  exact c1909 h _x7 h8 h2 h6 h4 h9
theorem c7186 (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c7184 h t _x4 _x24 _x27)
  have h1 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h2 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 0 7 := Classical.byContradiction (fun t => c7185 h t _x18 _x4 _x24 _x27)
  have h7 : ¬ p 1 5 := fun t => c1474 h h6 _x4 _x24 h4 t _x27
  have h8 : ¬ p 1 3 := fun t => c1352 h h6 _x4 _x24 h2 t h0
  have h9 : ¬ p 3 4 := fun t => c1346 h h6 _x4 t h2 h4 h0
  have h10 : p 3 7 := Classical.byContradiction (fun t => c2393 h h7 h8 t _x18 h1 h5)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c2087 h h8 t h1 h5 h3 h9)
  have h12 : p 2 4 := Classical.byContradiction (fun t => c2103 h h7 h8 h9 t h1 h5)
  exact c2286 h h0 h11 h12 _x24 h2 h10
theorem c7187 (_x7 : p 0 7) (_x4 : p 0 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c7186 h t _x4 _x24 _x27)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c7184 h t _x4 _x24 _x27)
  have h2 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h3 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 1 3 := fun t => c1352 h _x7 _x4 _x24 h3 t h1
  have h8 : ¬ p 3 4 := fun t => c1346 h _x7 _x4 t h3 h5 h1
  have h9 : ¬ p 1 2 := fun t => c966 h _x7 _x4 _x24 h5 t h0
  exact c2087 h h7 h9 h2 h6 h4 h8
theorem c7188 (_x4 : p 0 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h1 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 3 5 := fun t => c7177 h t _x4 _x24 _x27
  have h6 : p 1 7 := Classical.byContradiction (fun t => c7184 h t _x4 _x24 _x27)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c7186 h t _x4 _x24 _x27)
  have h8 : ¬ p 0 2 := fun t => c954 h _x4 t h7 h6 h3 _x24
  have h9 : ¬ p 0 7 := fun t => c7187 h t _x4 _x24 _x27
  have h10 : p 4 7 := Classical.byContradiction (fun t => c1909 h h9 h8 h0 h4 h2 t)
  have h11 : p 3 7 := Classical.byContradiction (fun t => c1837 h h9 h8 h0 h4 h5 t)
  have h12 : ¬ p 0 3 := fun t => c1332 h _x4 t h1 h3 h6 h10
  have h13 : ¬ p 0 1 := fun t => c1316 h _x4 t h6 h11 h1 _x24
  have h14 : p 3 4 := Classical.byContradiction (fun t => c1559 h h12 h8 h0 h4 h2 t)
  have h15 : ¬ p 2 4 := fun t => c7155 h h7 h13 h6 t _x4 _x24 _x27
  have h16 : p 1 2 := Classical.byContradiction (fun t => c7 h h12 h13 t h15 h2 h5)
  exact c2298 h h3 h16 h7 h11 h14 _x24
theorem c7189 (_x19 : p 3 4) (_x8 : p 1 2) (_x18 : p 2 7) (_x13 : p 1 7) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h1 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 3 7 := fun t => c2298 h h3 _x8 _x18 t _x19 _x24
  have h6 : ¬ p 2 3 := fun t => c2352 h _x13 h3 _x24 _x19 t _x18
  have h7 : ¬ p 4 7 := fun t => c2302 h h3 _x8 _x18 t _x19 h1
  exact c2585 h h0 h6 h5 h7 h2 h4
theorem c7190 (_x8 : p 1 2) (_x7 : ¬ p 0 7) (_x18 : p 2 7) (_x13 : p 1 7) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c7188 h t _x24 _x27
  have h1 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h2 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 3 5 := fun t => c2374 h h4 _x8 _x18 _x27 t h2
  have h7 : ¬ p 3 4 := fun t => c7189 h t _x8 _x18 _x13 _x24 _x27
  have h8 : p 0 2 := Classical.byContradiction (fun t => c1557 h h0 t h1 h5 h6 h7)
  have h9 : ¬ p 0 3 := fun t => c5541 h t h8
  have h10 : p 2 3 := Classical.byContradiction (fun t => c1571 h h0 h9 t h1 h5 h3)
  have h11 : ¬ p 4 7 := fun t => c2282 h _x13 _x8 h10 h2 _x24 t
  have h12 : ¬ p 1 4 := fun t => c2336 h _x13 t _x24 h2 h10 _x18
  have h13 : ¬ p 1 5 := fun t => c2410 h h4 t _x27 _x18 h10 h2
  exact c1245 h _x7 h9 h6 h13 h12 h11
theorem c7191 (_x25 : ¬ p 4 7) (_x15 : ¬ p 2 4) (_x9 : p 1 3) (_x1 : p 0 1) (_x7 : ¬ p 0 7) (_x18 : p 2 7) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c7188 h t _x24 _x27
  have h1 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 0 2 := Classical.byContradiction (fun t => c1909 h _x7 t h1 h3 h2 _x25)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c1949 h _x7 t h3 h1 _x15 _x25)
  have h6 : ¬ p 0 3 := fun t => c5541 h t h4
  have h7 : ¬ p 2 3 := fun t => c496 h h5 _x1 _x9 t _x18 _x27
  exact c1571 h h0 h6 h7 h1 h3 h2
theorem c7192 (_x19 : ¬ p 3 4) (_x7 : ¬ p 0 7) (_x18 : p 2 7) (_x13 : p 1 7) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 0 4 := fun t => c7188 h t _x24 _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h4 : ¬ p 1 2 := fun t => c7190 h t _x7 _x18 _x13 _x24 _x27
  have h5 : p 0 1 := Classical.byContradiction (fun t => c683 h h1 t h4 h3 h0 h2)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c2087 h t h4 h3 h0 h2 _x19)
  have h9 : ¬ p 2 4 := fun t => c2318 h _x13 h8 h6 _x24 t _x18
  have h10 : p 4 7 := Classical.byContradiction (fun t => c7191 h t h9 h8 h5 _x7 _x18 _x24 _x27)
  have h11 : ¬ p 3 5 := fun t => c2504 h h7 h8 t _x27 h10 _x24
  have h12 : ¬ p 0 2 := fun t => c928 h t h5 h7 _x24 h10 _x18
  exact c1557 h h1 h12 h3 h0 h11 _x19
theorem c7193 (_x7 : ¬ p 0 7) (_x18 : p 2 7) (_x13 : p 1 7) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c7188 h t _x24 _x27
  have h1 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h2 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 1 2 := fun t => c7190 h t _x7 _x18 _x13 _x24 _x27
  have h7 : p 0 1 := Classical.byContradiction (fun t => c683 h h0 t h6 h1 h5 h3)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c7192 h t _x7 _x18 _x13 _x24 _x27)
  have h9 : ¬ p 3 5 := fun t => c2562 h _x13 h4 _x24 h8 t _x27
  have h10 : ¬ p 2 4 := fun t => c2348 h _x13 h4 h2 h8 t _x18
  have h11 : p 0 3 := Classical.byContradiction (fun t => c1587 h h0 t h9 h5 h1 h10)
  have h12 : ¬ p 0 2 := fun t => c5541 h h11 t
  have h13 : ¬ p 4 7 := fun t => c1320 h h11 h7 _x13 t _x24 h2
  exact c1909 h _x7 h12 h1 h5 h3 h13
theorem c7194 (_x1 : p 0 1) (_x18 : p 2 7) (_x13 : p 1 7) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c7193 h t _x18 _x13 _x24 _x27)
  have h1 : ¬ p 0 4 := fun t => c7188 h t _x24 _x27
  have h2 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h3 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 3 5 := fun t => c1378 h h0 _x1 h4 h3 t _x27
  have h7 : ¬ p 2 4 := fun t => c926 h h0 _x1 h4 _x24 t _x18
  have h8 : p 0 3 := Classical.byContradiction (fun t => c1587 h h1 t h6 h5 h2 h7)
  have h9 : ¬ p 0 2 := fun t => c5541 h h8 t
  have h10 : ¬ p 3 4 := fun t => c1326 h h0 h8 t _x24 h4 _x13
  exact c1557 h h1 h9 h2 h5 h6 h10
theorem c7195 (_x18 : p 2 7) (_x13 : p 1 7) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c7188 h t _x24 _x27
  have h1 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h2 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 0 7 := Classical.byContradiction (fun t => c7193 h t _x18 _x13 _x24 _x27)
  have h7 : ¬ p 0 1 := fun t => c7194 h t _x18 _x13 _x24 _x27
  have h8 : p 1 2 := Classical.byContradiction (fun t => c683 h h0 h7 t h1 h5 h3)
  have h9 : ¬ p 0 3 := fun t => c654 h h6 t h2 h4 h8 _x18
  have h10 : ¬ p 3 4 := fun t => c7189 h t h8 _x18 _x13 _x24 _x27
  have h11 : p 2 3 := Classical.byContradiction (fun t => c1571 h h0 h9 t h1 h5 h3)
  have h12 : p 0 2 := Classical.byContradiction (fun t => c1559 h h9 t h1 h5 h3 h10)
  exact c630 h h6 h12 h11 h2 h4 _x13
theorem c7196 (_x19 : ¬ p 3 4) (_x8 : p 1 2) (_x13 : p 1 7) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h3 : ¬ p 0 4 := fun t => c7188 h t _x24 _x27
  have h4 : ¬ p 2 7 := fun t => c7195 h t _x13 _x24 _x27
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1925 h t h3 h0 h1 h2 h4)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h8 : p 3 7 := Classical.byContradiction (fun t => c2639 h h4 h2 h1 h0 _x19 t)
  have h9 : ¬ p 0 2 := fun t => c626 h h5 t _x8 h7 h6 h8
  have h10 : ¬ p 2 5 := fun t => c2360 h h7 _x8 t _x27 h8 h6
  have h11 : p 3 5 := Classical.byContradiction (fun t => c1557 h h3 h9 h2 h1 t _x19)
  have h12 : p 0 3 := Classical.byContradiction (fun t => c1559 h t h9 h2 h1 h0 _x19)
  have h13 : ¬ p 1 4 := fun t => c2530 h _x13 t _x24 h6 h11 _x27
  have h14 : ¬ p 0 6 := fun t => c1400 h t h12 h11 _x27 _x13 h7
  have h15 : ¬ p 1 5 := fun t => c1402 h h5 h12 h6 h7 t _x27
  exact c761 h h14 h3 h13 h15 h10 h2
theorem c7197 (_x8 : p 1 2) (_x13 : p 1 7) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h3 : ¬ p 0 4 := fun t => c7188 h t _x24 _x27
  have h4 : ¬ p 2 7 := fun t => c7195 h t _x13 _x24 _x27
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1925 h t h3 h0 h1 h2 h4)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c7196 h t _x8 _x13 _x24 _x27)
  have h9 : ¬ p 3 5 := fun t => c2562 h _x13 h7 _x24 h8 t _x27
  have h10 : ¬ p 0 3 := fun t => c1326 h h5 t h8 _x24 h7 _x13
  have h11 : p 2 3 := Classical.byContradiction (fun t => c1571 h h3 h10 t h2 h1 h0)
  have h12 : p 2 4 := Classical.byContradiction (fun t => c1587 h h3 h10 h9 h1 h2 t)
  have h13 : ¬ p 2 5 := fun t => c2418 h _x13 h7 h6 h11 t _x27
  have h14 : ¬ p 0 2 := fun t => c630 h h5 t h11 h6 h7 _x13
  have h15 : ¬ p 4 7 := fun t => c2282 h _x13 _x8 h11 h6 _x24 t
  have h16 : ¬ p 3 7 := fun t => c2286 h _x13 _x8 h12 _x24 h6 t
  exact c1659 h h3 h14 h13 h9 h16 h15
theorem c7198 (_x19 : p 3 4) (_x13 : p 1 7) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 0 4 := fun t => c7188 h t _x24 _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h4 : ¬ p 1 2 := fun t => c7197 h t _x13 _x24 _x27
  have h5 : p 0 1 := Classical.byContradiction (fun t => c683 h h1 t h4 h3 h0 h2)
  have h6 : ¬ p 2 7 := fun t => c7195 h t _x13 _x24 _x27
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1925 h t h1 h2 h0 h3 h6)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h10 : ¬ p 0 3 := fun t => c1326 h h7 t _x19 _x24 h9 _x13
  have h11 : ¬ p 3 7 := fun t => c1310 h h7 h5 h9 _x24 _x19 t
  have h12 : p 2 3 := Classical.byContradiction (fun t => c1571 h h1 h10 t h3 h0 h2)
  have h13 : p 2 5 := Classical.byContradiction (fun t => c1711 h h1 h10 h11 h6 t h2)
  exact c2418 h _x13 h9 h8 h12 h13 _x27
theorem c7199 (_x13 : p 1 7) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c7188 h t _x24 _x27
  have h1 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h2 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 2 7 := fun t => c7195 h t _x13 _x24 _x27
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1925 h t h0 h3 h5 h1 h6)
  have h8 : ¬ p 1 2 := fun t => c7197 h t _x13 _x24 _x27
  have h9 : p 0 1 := Classical.byContradiction (fun t => c683 h h0 t h8 h1 h5 h3)
  have h10 : ¬ p 3 5 := fun t => c1378 h h7 h9 h4 h2 t _x27
  have h11 : ¬ p 3 4 := fun t => c7198 h t _x13 _x24 _x27
  have h12 : p 3 7 := Classical.byContradiction (fun t => c2639 h h6 h1 h5 h3 h11 t)
  have h13 : p 1 3 := Classical.byContradiction (fun t => c2087 h t h8 h1 h5 h3 h11)
  have h14 : p 4 7 := Classical.byContradiction (fun t => c2637 h h6 h1 h5 h10 h11 t)
  have h15 : p 0 2 := Classical.byContradiction (fun t => c1557 h h0 t h1 h5 h10 h11)
  exact c5619 h h14 h12 h13 h5 h15
theorem c7200 (_x18 : ¬ p 2 7) (_x22 : p 3 7) (_x7 : p 0 7) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c7199 h t _x24 _x27
  have h1 : ¬ p 0 4 := fun t => c7188 h t _x24 _x27
  have h2 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h3 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 1 4 := Classical.byContradiction (fun t => c2453 h h0 t h4 h6 h2 _x18)
  have h8 : ¬ p 1 5 := fun t => c2532 h t h7 _x24 h3 _x22 _x27
  have h9 : ¬ p 0 1 := fun t => c1302 h _x7 t h7 _x24 h3 _x22
  have h10 : p 0 2 := Classical.byContradiction (fun t => c871 h h1 t _x18 h0 h8 h4)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c683 h h1 h9 t h2 h6 h4)
  exact c626 h _x7 h10 h11 h5 h3 _x22
theorem c7201 (_x8 : p 1 2) (_x22 : p 3 7) (_x7 : p 0 7) (_x19 : ¬ p 3 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c7200 h t _x22 _x7 _x24 _x27)
  have h1 : ¬ p 0 4 := fun t => c7188 h t _x24 _x27
  have h2 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h3 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 3 5 := fun t => c2374 h h4 _x8 h0 _x27 t h3
  have h7 : ¬ p 0 2 := fun t => c626 h _x7 t _x8 h4 h3 _x22
  exact c1557 h h1 h7 h2 h5 h6 _x19
theorem c7202 (_x8 : ¬ p 1 2) (_x7 : p 0 7) (_x19 : ¬ p 3 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c7199 h t _x24 _x27
  have h1 : ¬ p 0 4 := fun t => c7188 h t _x24 _x27
  have h2 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h3 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 0 1 := Classical.byContradiction (fun t => c683 h h1 t _x8 h2 h5 h4)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c2437 h h0 _x8 h2 h5 h4 t)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c2087 h t _x8 h2 h5 h4 _x19)
  exact c1298 h _x7 h6 h8 h3 _x24 h7
theorem c7203 (_x7 : p 0 7) (_x19 : ¬ p 3 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c7199 h t _x24 _x27
  have h1 : ¬ p 0 4 := fun t => c7188 h t _x24 _x27
  have h2 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h3 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 1 2 := Classical.byContradiction (fun t => c7202 h t _x7 _x19 _x24 _x27)
  have h8 : ¬ p 3 7 := fun t => c7201 h h7 t _x7 _x19 _x24 _x27
  have h9 : p 2 7 := Classical.byContradiction (fun t => c2639 h t h2 h6 h4 _x19 h8)
  have h10 : ¬ p 3 5 := fun t => c2374 h h5 h7 h9 _x27 t h3
  have h11 : ¬ p 0 3 := fun t => c654 h _x7 t h3 h5 h7 h9
  have h12 : p 0 1 := Classical.byContradiction (fun t => c1215 h h1 t h0 h8 h10 h4)
  have h13 : p 2 4 := Classical.byContradiction (fun t => c1587 h h1 h11 h10 h6 h2 t)
  exact c926 h _x7 h12 h5 _x24 h13 h9
theorem c7204 (_x20 : ¬ p 3 5) (_x6 : p 0 6) (_x19 : ¬ p 3 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h3 : ¬ p 0 4 := fun t => c7188 h t _x24 _x27
  have h4 : ¬ p 0 7 := fun t => c7203 h t _x19 _x24 _x27
  have h5 : p 2 7 := Classical.byContradiction (fun t => c1925 h h4 h3 h0 h1 h2 t)
  have h6 : ¬ p 1 7 := fun t => c7199 h t _x24 _x27
  have h7 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c1557 h h3 t h2 h1 _x20 _x19)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c1273 h h4 h3 _x19 _x20 t h6)
  exact c1028 h _x6 h8 h5 _x27 h9 h7
theorem c7205 (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h3 : ¬ p 0 4 := fun t => c7188 h t _x24 _x27
  have h4 : ¬ p 0 7 := fun t => c7203 h t _x19 _x24 _x27
  have h5 : p 2 7 := Classical.byContradiction (fun t => c1925 h h4 h3 h0 h1 h2 t)
  have h6 : ¬ p 1 7 := fun t => c7199 h t _x24 _x27
  have h7 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c2039 h h4 t h1 h0 _x19 _x22)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c7204 h t h9 _x19 _x24 _x27)
  have h11 : ¬ p 1 2 := fun t => c2374 h h8 t h5 _x27 h10 h7
  have h12 : ¬ p 0 2 := fun t => c1846 h h9 t h5 _x27 h10 h7
  exact c297 h h3 h12 h11 h6 _x22 _x19
theorem c7206 (_x8 : ¬ p 1 2) (_x19 : ¬ p 3 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c7205 h t _x19 _x24 _x27)
  have h1 : ¬ p 0 7 := fun t => c7203 h t _x19 _x24 _x27
  have h2 : ¬ p 1 7 := fun t => c7199 h t _x24 _x27
  have h3 : ¬ p 0 4 := fun t => c7188 h t _x24 _x27
  have h4 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h5 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h6 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h7 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h8 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h9 : p 0 1 := Classical.byContradiction (fun t => c683 h h3 t _x8 h4 h8 h6)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c1039 h h1 t h8 h4 _x8 h2)
  exact c1380 h h10 h9 h7 h5 h0 _x27
theorem c7207 (_x19 : ¬ p 3 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c7199 h t _x24 _x27
  have h1 : ¬ p 0 4 := fun t => c7188 h t _x24 _x27
  have h2 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h3 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 0 7 := fun t => c7203 h t _x19 _x24 _x27
  have h8 : p 2 7 := Classical.byContradiction (fun t => c1925 h h7 h1 h4 h6 h2 t)
  have h9 : p 3 7 := Classical.byContradiction (fun t => c7205 h t _x19 _x24 _x27)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c7206 h t _x19 _x24 _x27)
  have h11 : ¬ p 3 5 := fun t => c2374 h h5 h10 h8 _x27 t h3
  have h12 : ¬ p 1 4 := fun t => c2300 h t h10 h8 h9 h3 _x24
  exact c7178 h h12 h7 h8 h0 h11 _x24 _x27
theorem c7208 (_x22 : p 3 7) (_x7 : ¬ p 0 7) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h3 : ¬ p 0 4 := fun t => c7188 h t _x24 _x27
  have h4 : p 2 7 := Classical.byContradiction (fun t => c1925 h _x7 h3 h0 h1 h2 t)
  have h5 : p 3 4 := Classical.byContradiction (fun t => c7207 h t _x24 _x27)
  have h6 : ¬ p 1 7 := fun t => c7199 h t _x24 _x27
  have h7 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h9 : ¬ p 1 2 := fun t => c2298 h h8 t h4 _x22 h5 _x24
  have h10 : ¬ p 1 5 := fun t => c2554 h h8 t _x27 _x22 h5 _x24
  have h11 : p 0 1 := Classical.byContradiction (fun t => c683 h h3 t h9 h2 h1 h0)
  have h12 : p 0 2 := Classical.byContradiction (fun t => c1021 h _x7 t h2 h1 h10 h6)
  exact c616 h h12 h11 h8 h7 _x22 h4
theorem c7209 (_x8 : ¬ p 1 2) (_x7 : ¬ p 0 7) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c7199 h t _x24 _x27
  have h1 : ¬ p 0 4 := fun t => c7188 h t _x24 _x27
  have h2 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 0 1 := Classical.byContradiction (fun t => c683 h h1 t _x8 h2 h5 h3)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c2437 h h0 _x8 h2 h5 h3 t)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1039 h _x7 t h5 h2 _x8 h0)
  exact c1452 h h8 h6 h4 _x24 h7 _x27
theorem c7210 (_x7 : ¬ p 0 7) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c7207 h t _x24 _x27)
  have h1 : ¬ p 1 7 := fun t => c7199 h t _x24 _x27
  have h2 : ¬ p 0 4 := fun t => c7188 h t _x24 _x27
  have h3 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h4 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h5 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : p 2 7 := Classical.byContradiction (fun t => c1925 h _x7 h2 h5 h7 h3 t)
  have h9 : ¬ p 3 7 := fun t => c7208 h t _x7 _x24 _x27
  have h10 : p 1 2 := Classical.byContradiction (fun t => c7209 h t _x7 _x24 _x27)
  have h11 : ¬ p 3 5 := fun t => c2374 h h6 h10 h8 _x27 t h4
  have h12 : ¬ p 4 7 := fun t => c2302 h h6 h10 h8 t h0 h4
  have h13 : p 0 1 := Classical.byContradiction (fun t => c1215 h h2 t h1 h9 h11 h5)
  have h14 : p 1 4 := Classical.byContradiction (fun t => c7178 h t _x7 h8 h1 h11 _x24 _x27)
  have h15 : p 0 2 := Classical.byContradiction (fun t => c1837 h _x7 t h3 h7 h11 h9)
  have h16 : p 2 3 := Classical.byContradiction (fun t => c2585 h h3 t h9 h12 h5 h7)
  exact c156 h h15 h13 h14 _x24 h4 h16
theorem c7211 (_x1 : p 0 1) (_x8 : p 1 2) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c7210 h t _x24 _x27)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c7207 h t _x24 _x27)
  have h2 : ¬ p 0 4 := fun t => c7188 h t _x24 _x27
  have h3 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h4 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 3 5 := fun t => c1378 h h0 _x1 h5 h4 t _x27
  have h8 : ¬ p 3 7 := fun t => c1310 h h0 _x1 h5 _x24 h1 t
  have h9 : ¬ p 4 7 := fun t => c1306 h h0 _x1 h5 h4 h1 t
  have h10 : p 2 4 := Classical.byContradiction (fun t => c2607 h h3 t h9 h8 h7 h6)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c2007 h t h2 h9 h8 h7 h6)
  exact c126 h h11 _x1 _x8 h10 h1 h4
theorem c7212 (_x6 : p 0 6) (_x8 : p 1 2) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c7211 h t _x8 _x24 _x27
  have h1 : p 0 7 := Classical.byContradiction (fun t => c7210 h t _x24 _x27)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c7207 h t _x24 _x27)
  have h3 : ¬ p 1 7 := fun t => c7199 h t _x24 _x27
  have h4 : ¬ p 0 4 := fun t => c7188 h t _x24 _x27
  have h5 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h7 : ¬ p 3 5 := fun t => c2034 h h1 _x6 _x24 h2 t _x27
  have h8 : ¬ p 2 5 := fun t => c1046 h h1 _x6 h6 _x8 t _x27
  have h9 : p 3 7 := Classical.byContradiction (fun t => c1215 h h4 h0 h3 t h7 h5)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c831 h h4 h0 h3 t h8 h5)
  exact c2298 h h6 _x8 h10 h9 h2 _x24
theorem c7213 (_x8 : p 1 2) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c7210 h t _x24 _x27)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c7207 h t _x24 _x27)
  have h2 : ¬ p 1 7 := fun t => c7199 h t _x24 _x27
  have h3 : ¬ p 0 4 := fun t => c7188 h t _x24 _x27
  have h4 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h5 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : ¬ p 0 1 := fun t => c7211 h t _x8 _x24 _x27
  have h9 : ¬ p 0 6 := fun t => c7212 h t _x8 _x24 _x27
  have h10 : p 4 7 := Classical.byContradiction (fun t => c1457 h h9 h8 h2 t h5 h7)
  have h11 : ¬ p 0 2 := fun t => c938 h h0 t _x8 h6 _x24 h10
  have h12 : ¬ p 2 7 := fun t => c2302 h h6 _x8 t h10 h1 h4
  have h13 : ¬ p 1 5 := fun t => c2556 h h6 t _x27 h10 h1 h4
  exact c871 h h3 h11 h12 h2 h13 h5
theorem c7214 (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 3 6 := Classical.byContradiction (fun t => c7086 h t _x24 _x27)
  have h4 : ¬ p 2 6 := fun t => c7173 h t _x24 _x27
  have h5 : ¬ p 0 4 := fun t => c7188 h t _x24 _x27
  have h6 : ¬ p 1 7 := fun t => c7199 h t _x24 _x27
  have h7 : p 3 4 := Classical.byContradiction (fun t => c7207 h t _x24 _x27)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c7210 h t _x24 _x27)
  have h9 : ¬ p 1 2 := fun t => c7213 h t _x24 _x27
  have h10 : p 0 1 := Classical.byContradiction (fun t => c683 h h5 t h9 h4 h2 h0)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c2437 h h6 h9 h4 h2 h0 t)
  exact c1306 h h8 h10 h1 h3 h7 h11
theorem c7215 (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x25 : p 4 7) (_x1 : p 0 1) (_x8 : ¬ p 1 2) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 3 6 := fun t => c1306 h _x7 _x1 h0 t _x19 _x25
  have h2 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 1 5 := Classical.byContradiction (fun t => c773 h _x6 _x4 h3 t _x8 _x17)
  have h6 : ¬ p 0 3 := fun t => c1212 h t _x1 h5 _x27 _x25 _x19
  have h7 : ¬ p 3 5 := fun t => c1202 h _x7 _x1 h5 t _x19 _x25
  have h8 : p 2 5 := Classical.byContradiction (fun t => c1591 h _x4 h6 h1 _x17 t h3)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c227 h _x4 h6 h1 _x17 _x8 t)
  have h10 : p 2 4 := Classical.byContradiction (fun t => c1587 h _x4 h6 h7 h4 _x17 t)
  have h11 : p 3 7 := Classical.byContradiction (fun t => c657 h _x6 h6 t _x13 _x8 _x17)
  have h12 : p 1 3 := Classical.byContradiction (fun t => c207 h _x4 h6 t _x8 _x17 h2)
  exact c2244 h h9 h12 h11 _x27 h8 h10
theorem c7216 (_x17 : ¬ p 2 6) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x25 : p 4 7) (_x1 : p 0 1) (_x8 : ¬ p 1 2) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 3 6 := fun t => c1306 h _x7 _x1 h0 t _x19 _x25
  have h2 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h3 : p 0 6 := Classical.byContradiction (fun t => c7215 h t _x17 _x13 _x19 _x25 _x1 _x8 _x7 _x4 _x27)
  have h4 : ¬ p 1 3 := fun t => c1358 h _x7 h3 h0 t _x19 _x25
  have h5 : p 0 2 := Classical.byContradiction (fun t => c171 h _x4 t _x8 h4 h1 h2)
  have h6 : p 0 3 := Classical.byContradiction (fun t => c207 h _x4 t h4 _x8 _x17 h2)
  exact c5541 h h6 h5
theorem c7217 (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x25 : p 4 7) (_x1 : p 0 1) (_x8 : ¬ p 1 2) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 3 6 := fun t => c1306 h _x7 _x1 h0 t _x19 _x25
  have h2 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 2 6 := Classical.byContradiction (fun t => c7216 h t _x13 _x19 _x25 _x1 _x8 _x7 _x4 _x27)
  have h6 : ¬ p 2 5 := fun t => c994 h _x7 _x1 h0 h5 t _x27
  have h7 : ¬ p 2 4 := fun t => c922 h _x7 _x1 h0 h5 t _x25
  have h8 : p 1 3 := Classical.byContradiction (fun t => c2071 h t _x8 h6 h3 h2 h1)
  have h9 : p 3 7 := Classical.byContradiction (fun t => c2357 h _x13 _x8 h6 h4 h1 t)
  have h10 : p 0 3 := Classical.byContradiction (fun t => c1595 h _x4 t h1 h4 h6 h7)
  have h11 : ¬ p 2 7 := fun t => c2312 h h0 h8 _x19 _x25 t h5
  have h12 : ¬ p 2 3 := fun t => c610 h _x7 _x1 h0 h5 t h9
  have h13 : ¬ p 1 5 := fun t => c1212 h h10 _x1 t _x27 _x25 _x19
  exact c2407 h _x13 h13 h4 h1 h12 h11
theorem c7218 (_x17 : p 2 6) (_x19 : p 3 4) (_x25 : p 4 7) (_x1 : p 0 1) (_x8 : ¬ p 1 2) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c7217 h t _x19 _x25 _x1 _x8 _x7 _x4 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 3 6 := fun t => c1306 h _x7 _x1 h1 t _x19 _x25
  have h3 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : ¬ p 2 5 := fun t => c994 h _x7 _x1 h1 _x17 t _x27
  have h6 : ¬ p 2 3 := fun t => c2342 h h0 h1 _x17 t _x19 _x25
  have h7 : p 1 3 := Classical.byContradiction (fun t => c2071 h t _x8 h5 h4 h3 h2)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1613 h t _x4 h4 h5 h6 h2)
  exact c1358 h _x7 h8 h1 h7 _x19 _x25
theorem c7219 (_x19 : p 3 4) (_x25 : p 4 7) (_x1 : p 0 1) (_x8 : ¬ p 1 2) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 3 6 := fun t => c1306 h _x7 _x1 h2 t _x19 _x25
  have h5 : p 1 7 := Classical.byContradiction (fun t => c7217 h t _x19 _x25 _x1 _x8 _x7 _x4 _x27)
  have h6 : ¬ p 2 6 := fun t => c7218 h t _x19 _x25 _x1 _x8 _x7 _x4 _x27
  have h7 : p 2 3 := Classical.byContradiction (fun t => c7067 h t h6 _x4 h4 _x27)
  have h8 : ¬ p 0 2 := fun t => c288 h t _x1 h5 _x25 _x19 h7
  have h9 : p 1 5 := Classical.byContradiction (fun t => c727 h _x4 h8 _x8 t h3 h0)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c1551 h _x4 h8 h6 h4 t h1)
  exact c1202 h _x7 _x1 h9 h10 _x19 _x25
theorem c7220 (_x17 : ¬ p 2 6) (_x21 : ¬ p 3 6) (_x19 : ¬ p 3 4) (_x1 : p 0 1) (_x8 : ¬ p 1 2) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 2 3 := Classical.byContradiction (fun t => c7067 h t _x17 _x4 _x21 _x27)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c2087 h t _x8 _x17 h1 h0 _x19)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c2077 h t _x8 _x17 _x21 _x19 h0)
  have h5 : ¬ p 2 5 := fun t => c494 h _x7 _x1 h3 h2 t _x27
  have h6 : ¬ p 0 2 := fun t => c542 h _x7 t h2 h3 h4 _x27
  exact c1545 h _x4 h6 h5 h1 _x21 _x19
theorem c7221 (_x21 : ¬ p 3 6) (_x25 : p 4 7) (_x1 : p 0 1) (_x8 : ¬ p 1 2) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c7219 h t _x25 _x1 _x8 _x7 _x4 _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7220 h t _x21 h0 _x1 _x8 _x7 _x4 _x27)
  have h4 : ¬ p 2 5 := fun t => c994 h _x7 _x1 h1 h3 t _x27
  have h5 : ¬ p 2 4 := fun t => c922 h _x7 _x1 h1 h3 t _x25
  exact c6419 h h4 _x21 h0 _x4 h5 h2
theorem c7222 (_x17 : p 2 6) (_x13 : p 1 7) (_x25 : p 4 7) (_x1 : p 0 1) (_x8 : ¬ p 1 2) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c7221 h t _x25 _x1 _x8 _x7 _x4 _x27)
  have h2 : ¬ p 3 5 := fun t => c1378 h _x7 _x1 h0 h1 t _x27
  have h3 : ¬ p 3 4 := fun t => c7219 h t _x25 _x1 _x8 _x7 _x4 _x27
  have h4 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 2 5 := fun t => c994 h _x7 _x1 h0 _x17 t _x27
  have h7 : p 1 3 := Classical.byContradiction (fun t => c2075 h t _x8 h6 h5 h4 h3)
  have h8 : ¬ p 2 7 := fun t => c606 h _x7 _x1 h7 h1 _x17 t
  have h9 : ¬ p 0 2 := fun t => c638 h _x7 t _x17 h1 h7 _x13
  have h10 : ¬ p 0 3 := fun t => c7128 h h3 _x8 h8 h2 h6 t _x4 h1 _x27
  exact c1547 h h10 h9 h6 h5 h4 h3
theorem c7223 (_x13 : p 1 7) (_x25 : p 4 7) (_x1 : p 0 1) (_x8 : ¬ p 1 2) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c7221 h t _x25 _x1 _x8 _x7 _x4 _x27)
  have h2 : ¬ p 3 5 := fun t => c1378 h _x7 _x1 h0 h1 t _x27
  have h3 : ¬ p 3 4 := fun t => c7219 h t _x25 _x1 _x8 _x7 _x4 _x27
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 2 6 := fun t => c7222 h t _x13 _x25 _x1 _x8 _x7 _x4 _x27
  have h7 : p 0 2 := Classical.byContradiction (fun t => c1557 h _x4 t h6 h5 h2 h3)
  have h8 : ¬ p 0 3 := fun t => c5541 h t h7
  have h9 : ¬ p 2 3 := fun t => c630 h _x7 h7 t h1 h0 _x13
  exact c1571 h _x4 h8 h9 h6 h5 h4
theorem c7224 (_x17 : ¬ p 2 6) (_x13 : ¬ p 1 7) (_x20 : ¬ p 3 5) (_x19 : ¬ p 3 4) (_x25 : p 4 7) (_x8 : ¬ p 1 2) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 3 7 := Classical.byContradiction (fun t => c2293 h _x13 _x8 _x17 h0 _x19 t)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c2087 h t _x8 _x17 h2 h1 _x19)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c1557 h _x4 t _x17 h2 _x20 _x19)
  exact c5619 h _x25 h3 h4 h2 h5
theorem c7225 (_x25 : p 4 7) (_x1 : p 0 1) (_x8 : ¬ p 1 2) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 3 4 := fun t => c7219 h t _x25 _x1 _x8 _x7 _x4 _x27
  have h5 : p 3 6 := Classical.byContradiction (fun t => c7221 h t _x25 _x1 _x8 _x7 _x4 _x27)
  have h6 : ¬ p 3 5 := fun t => c1378 h _x7 _x1 h2 h5 t _x27
  have h7 : ¬ p 1 7 := fun t => c7223 h t _x25 _x1 _x8 _x7 _x4 _x27
  have h8 : p 2 6 := Classical.byContradiction (fun t => c7224 h t h7 h6 h4 _x25 _x8 _x4 _x27)
  have h9 : ¬ p 2 5 := fun t => c994 h _x7 _x1 h2 h8 t _x27
  have h10 : p 3 7 := Classical.byContradiction (fun t => c2189 h h7 _x8 h9 h1 h4 t)
  have h11 : p 1 3 := Classical.byContradiction (fun t => c2075 h t _x8 h9 h3 h0 h4)
  have h12 : ¬ p 0 2 := fun t => c634 h _x7 t h8 h2 h11 h10
  have h13 : ¬ p 2 3 := fun t => c610 h _x7 _x1 h2 h8 t h10
  exact c1519 h _x4 h12 h13 h6 h3 h0
theorem c7226 (_x17 : p 2 6) (_x21 : p 3 6) (_x19 : ¬ p 3 4) (_x1 : p 0 1) (_x8 : ¬ p 1 2) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 3 5 := fun t => c1378 h _x7 _x1 h0 _x21 t _x27
  have h2 : ¬ p 4 7 := fun t => c7225 h t _x1 _x8 _x7 _x4 _x27
  have h3 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 2 5 := fun t => c994 h _x7 _x1 h0 _x17 t _x27
  have h6 : p 1 3 := Classical.byContradiction (fun t => c2075 h t _x8 h5 h4 h3 _x19)
  have h7 : ¬ p 2 7 := fun t => c606 h _x7 _x1 h6 _x21 _x17 t
  have h8 : ¬ p 0 3 := fun t => c7128 h _x19 _x8 h7 h1 h5 t _x4 _x21 _x27
  exact c1703 h _x4 h8 h1 h5 h7 h2
theorem c7227 (_x21 : p 3 6) (_x19 : ¬ p 3 4) (_x1 : p 0 1) (_x8 : ¬ p 1 2) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c7225 h t _x1 _x8 _x7 _x4 _x27
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 3 5 := fun t => c1378 h _x7 _x1 h2 _x21 t _x27
  have h5 : ¬ p 2 6 := fun t => c7226 h t _x21 _x19 _x1 _x8 _x7 _x4 _x27
  have h6 : p 0 2 := Classical.byContradiction (fun t => c1557 h _x4 t h5 h3 h4 _x19)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c2437 h t _x8 h5 h3 h1 h0)
  have h8 : ¬ p 0 3 := fun t => c5541 h t h6
  have h9 : ¬ p 2 3 := fun t => c630 h _x7 h6 t _x21 h2 h7
  exact c1571 h _x4 h8 h9 h5 h3 h1
theorem c7228 (_x19 : ¬ p 3 4) (_x1 : p 0 1) (_x8 : ¬ p 1 2) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c7225 h t _x1 _x8 _x7 _x4 _x27
  have h1 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 3 6 := fun t => c7227 h t _x19 _x1 _x8 _x7 _x4 _x27
  have h6 : p 2 6 := Classical.byContradiction (fun t => c7220 h t h5 _x19 _x1 _x8 _x7 _x4 _x27)
  have h7 : ¬ p 2 5 := fun t => c994 h _x7 _x1 h3 h6 t _x27
  have h8 : p 1 3 := Classical.byContradiction (fun t => c2071 h t _x8 h7 h2 h1 h5)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c2429 h t _x8 h7 h4 h1 h0)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c1545 h _x4 t h7 h4 h5 _x19)
  have h11 : ¬ p 0 3 := fun t => c5541 h t h10
  have h12 : ¬ p 3 7 := fun t => c634 h _x7 h10 h6 h3 h8 t
  have h13 : ¬ p 0 5 := fun t => c1020 h t h10 h6 h3 h9 _x27
  exact c1987 h h13 h11 h12 h0 h1 h4
theorem c7229 (_x3 : ¬ p 0 3) (_x13 : p 1 7) (_x9 : p 1 3) (_x16 : ¬ p 2 5) (_x21 : ¬ p 3 6) (_x19 : p 3 4) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 0 2 := Classical.byContradiction (fun t => c1543 h _x3 t _x16 h1 h0 _x21)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c1595 h _x4 _x3 _x21 h2 _x16 t)
  exact c314 h _x7 h3 h4 _x19 _x9 _x13
theorem c7230 (_x17 : p 2 6) (_x21 : ¬ p 3 6) (_x1 : p 0 1) (_x8 : ¬ p 1 2) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c7228 h t _x1 _x8 _x7 _x4 _x27)
  have h1 : ¬ p 4 7 := fun t => c7225 h t _x1 _x8 _x7 _x4 _x27
  have h2 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 2 5 := fun t => c994 h _x7 _x1 h4 _x17 t _x27
  have h7 : p 1 3 := Classical.byContradiction (fun t => c2071 h t _x8 h6 h3 h2 _x21)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c2429 h t _x8 h6 h5 h2 h1)
  have h9 : p 0 3 := Classical.byContradiction (fun t => c7229 h t h8 h7 h6 _x21 h0 _x7 _x4 _x27)
  have h10 : ¬ p 0 2 := fun t => c5541 h h9 t
  have h11 : ¬ p 2 3 := fun t => c650 h _x7 h9 t _x17 h4 h8
  exact c1523 h _x4 h10 h11 _x21 h5 h3
theorem c7231 (_x3 : p 0 3) (_x13 : p 1 7) (_x17 : ¬ p 2 6) (_x21 : ¬ p 3 6) (_x19 : p 3 4) (_x8 : ¬ p 1 2) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : p 1 5 := Classical.byContradiction (fun t => c727 h _x4 h4 _x8 t h3 h0)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c1551 h _x4 h4 _x17 _x21 t h1)
  have h7 : ¬ p 1 4 := fun t => c1238 h _x7 _x3 _x19 t h5 _x27
  have h8 : ¬ p 0 6 := fun t => c1400 h t _x3 h6 _x27 _x13 h2
  exact c721 h h8 h4 _x8 h7 h1 h3
theorem c7232 (_x21 : ¬ p 3 6) (_x1 : p 0 1) (_x8 : ¬ p 1 2) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c7228 h t _x1 _x8 _x7 _x4 _x27)
  have h1 : ¬ p 4 7 := fun t => c7225 h t _x1 _x8 _x7 _x4 _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 2 6 := fun t => c7230 h t _x21 _x1 _x8 _x7 _x4 _x27
  have h5 : p 2 3 := Classical.byContradiction (fun t => c7067 h t h4 _x4 _x21 _x27)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c2437 h t _x8 h4 h3 h2 h1)
  have h7 : ¬ p 0 3 := fun t => c7231 h t h6 h4 _x21 h0 _x8 _x7 _x4 _x27
  have h8 : p 2 5 := Classical.byContradiction (fun t => c1591 h _x4 h7 _x21 h4 t h2)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c227 h _x4 h7 _x21 h4 _x8 t)
  exact c2254 h h6 h9 h0 h5 h8 _x27
theorem c7233 (_x3 : ¬ p 0 3) (_x13 : p 1 7) (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x21 : p 3 6) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 2 3 := Classical.byContradiction (fun t => c1571 h _x4 _x3 t _x17 h3 h1)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c1583 h _x4 _x3 _x20 t _x17 h0)
  exact c2418 h _x13 h2 _x21 h4 h5 _x27
theorem c7234 (_x3 : p 0 3) (_x21 : p 3 6) (_x8 : ¬ p 1 2) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : ¬ p 1 5 := fun t => c1402 h _x7 _x3 _x21 h1 t _x27
  exact c727 h _x4 h3 _x8 h4 h2 h0
theorem c7235 (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x20 : ¬ p 3 5) (_x21 : p 3 6) (_x25 : ¬ p 4 7) (_x8 : ¬ p 1 2) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 1 7 := Classical.byContradiction (fun t => c2437 h t _x8 _x17 h1 h0 _x25)
  exact c7233 h _x3 h2 _x17 _x20 _x21 _x4 _x27
theorem c7236 (_x1 : p 0 1) (_x8 : ¬ p 1 2) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 4 7 := fun t => c7225 h t _x1 _x8 _x7 _x4 _x27
  have h3 : p 3 6 := Classical.byContradiction (fun t => c7232 h t _x1 _x8 _x7 _x4 _x27)
  have h4 : ¬ p 3 5 := fun t => c1378 h _x7 _x1 h1 h3 t _x27
  have h5 : ¬ p 0 3 := fun t => c7234 h t h3 _x8 _x7 _x4 _x27
  have h6 : p 2 6 := Classical.byContradiction (fun t => c7235 h t h5 h4 h3 h2 _x8 _x4 _x27)
  have h7 : ¬ p 2 5 := fun t => c994 h _x7 _x1 h1 h6 t _x27
  have h8 : p 1 3 := Classical.byContradiction (fun t => c87 h _x4 h5 t _x8 h7 h0)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c1703 h _x4 h5 h4 h7 t h2)
  exact c606 h _x7 _x1 h8 h3 h6 h9
theorem c7237 (_x20 : ¬ p 3 5) (_x21 : p 3 6) (_x17 : p 2 6) (_x16 : p 2 5) (_x1 : ¬ p 0 1) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c1063 h _x4 _x1 t _x20 h1 h0)
  exact c7087 h h2 _x20 _x1 _x16 _x4 _x17 _x21 _x27
theorem c7238 (_x9 : p 1 3) (_x21 : p 3 6) (_x8 : ¬ p 1 2) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : ¬ p 0 1 := fun t => c7236 h t _x8 _x7 _x4 _x27
  have h4 : p 2 6 := Classical.byContradiction (fun t => c683 h _x4 h3 _x8 t h0 h2)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c679 h _x4 h3 _x8 t h0 h1)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c7237 h t _x21 h4 h5 h3 _x4 _x27)
  have h7 : ¬ p 0 2 := fun t => c1834 h _x7 t h4 _x21 h6 _x27
  have h8 : p 1 5 := Classical.byContradiction (fun t => c727 h _x4 h7 _x8 t h0 h1)
  have h9 : ¬ p 0 3 := fun t => c7234 h t _x21 _x8 _x7 _x4 _x27
  have h10 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h11 : ¬ p 1 7 := fun t => c2386 h t _x9 _x21 h4 h5 _x27
  have h12 : ¬ p 3 7 := fun t => c2396 h h10 _x9 t _x27 h5 h4
  have h13 : ¬ p 0 6 := fun t => c1430 h _x7 t h10 _x9 h6 _x27
  have h14 : ¬ p 2 7 := fun t => c2384 h h10 _x9 h6 _x27 t h4
  have h15 : p 1 4 := Classical.byContradiction (fun t => c951 h h13 h7 h14 h11 t h1)
  have h16 : p 2 4 := Classical.byContradiction (fun t => c345 h _x4 h9 h12 h11 _x8 t)
  exact c2132 h h8 h15 h16 h4 _x21 h6
theorem c7239 (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x8 : ¬ p 1 2) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c7238 h t _x21 _x8 _x7 _x4 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : ¬ p 0 1 := fun t => c7236 h t _x8 _x7 _x4 _x27
  have h5 : p 2 6 := Classical.byContradiction (fun t => c683 h _x4 h4 _x8 t h1 h3)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c679 h _x4 h4 _x8 t h1 h2)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c7237 h t _x21 h5 h6 h4 _x4 _x27)
  have h8 : ¬ p 0 2 := fun t => c1834 h _x7 t h5 _x21 h7 _x27
  have h9 : p 1 5 := Classical.byContradiction (fun t => c727 h _x4 h8 _x8 t h1 h2)
  have h10 : ¬ p 0 3 := fun t => c7234 h t _x21 _x8 _x7 _x4 _x27
  have h11 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h12 : p 4 7 := Classical.byContradiction (fun t => c327 h _x4 h10 h0 _x8 _x18 t)
  have h13 : ¬ p 1 4 := fun t => c2468 h h11 t h12 _x27 h6 h5
  have h14 : ¬ p 3 4 := fun t => c2556 h h11 h9 _x27 h12 t _x21
  have h15 : p 0 5 := Classical.byContradiction (fun t => c1107 h t h10 h0 h13 h2 h1)
  have h16 : p 1 7 := Classical.byContradiction (fun t => c319 h h10 h8 _x18 t h13 h14)
  exact c1418 h _x7 h15 h7 _x21 h11 h16
theorem c7240 (_x21 : p 3 6) (_x8 : ¬ p 1 2) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : ¬ p 0 1 := fun t => c7236 h t _x8 _x7 _x4 _x27
  have h3 : p 2 6 := Classical.byContradiction (fun t => c683 h _x4 h2 _x8 t h0 h1)
  have h4 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h5 : p 2 5 := Classical.byContradiction (fun t => c679 h _x4 h2 _x8 t h0 h4)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h7 : ¬ p 0 3 := fun t => c7234 h t _x21 _x8 _x7 _x4 _x27
  have h8 : p 3 5 := Classical.byContradiction (fun t => c7237 h t _x21 h3 h5 h2 _x4 _x27)
  have h9 : ¬ p 0 2 := fun t => c1834 h _x7 t h3 _x21 h8 _x27
  have h10 : p 1 5 := Classical.byContradiction (fun t => c727 h _x4 h9 _x8 t h0 h4)
  have h11 : ¬ p 1 3 := fun t => c7238 h t _x21 _x8 _x7 _x4 _x27
  have h12 : p 2 7 := Classical.byContradiction (fun t => c7239 h t _x21 _x8 _x7 _x4 _x27)
  have h13 : ¬ p 1 7 := fun t => c2402 h t h10 h8 _x21 h3 h12
  have h14 : ¬ p 2 3 := fun t => c2410 h h6 h10 _x27 h12 t _x21
  have h15 : p 3 4 := Classical.byContradiction (fun t => c6932 h h11 t h10 h9 _x7 h4 h12 h2 _x27)
  have h16 : p 4 7 := Classical.byContradiction (fun t => c335 h _x4 h7 h14 _x8 h13 t)
  exact c2628 h h3 h5 _x27 h16 h15 _x21
theorem c7241 (_x8 : ¬ p 1 2) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 0 1 := fun t => c7236 h t _x8 _x7 _x4 _x27
  have h5 : p 2 5 := Classical.byContradiction (fun t => c679 h _x4 h4 _x8 t h3 h0)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c683 h _x4 h4 _x8 t h3 h1)
  have h7 : ¬ p 3 6 := fun t => c7240 h t _x8 _x7 _x4 _x27
  have h8 : p 2 3 := Classical.byContradiction (fun t => c123 h _x4 h4 _x8 t h7 h0)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c1067 h _x4 h4 t h7 h3 h1)
  have h10 : ¬ p 3 7 := fun t => c2396 h h2 h9 t _x27 h5 h6
  have h11 : p 1 7 := Classical.byContradiction (fun t => c1315 h _x4 h4 t h10 h7 h0)
  have h12 : ¬ p 0 5 := fun t => c1034 h _x7 t h5 h6 h2 h11
  have h13 : ¬ p 3 5 := fun t => c2414 h h11 h2 h6 h8 t _x27
  have h14 : ¬ p 0 3 := fun t => c650 h _x7 t h8 h6 h2 h11
  have h15 : p 4 7 := Classical.byContradiction (fun t => c1987 h h12 h14 h10 t h0 h3)
  have h16 : p 1 4 := Classical.byContradiction (fun t => c1077 h h12 h4 t h0 h7 h13)
  exact c2468 h h2 h16 h15 _x27 h5 h6
theorem c7242 (_x16 : p 2 5) (_x20 : ¬ p 3 5) (_x17 : p 2 6) (_x21 : ¬ p 3 6) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c7241 h t _x7 _x4 _x27)
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 0 1 := fun t => c994 h _x7 t h2 _x17 _x16 _x27
  have h5 : ¬ p 0 6 := fun t => c1046 h _x7 t h2 h0 _x16 _x27
  have h6 : p 1 3 := Classical.byContradiction (fun t => c1067 h _x4 h4 t _x21 h3 h1)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c1073 h h5 h4 t h1 _x20 _x21)
  have h8 : ¬ p 0 3 := fun t => c566 h _x7 t h6 h0 _x16 _x27
  have h9 : ¬ p 3 7 := fun t => c2396 h h2 h6 t _x27 _x16 _x17
  have h10 : ¬ p 4 7 := fun t => c2468 h h2 h7 t _x27 _x16 _x17
  exact c1985 h h5 h8 h9 h10 h1 h3
theorem c7243 (_x20 : ¬ p 3 5) (_x17 : p 2 6) (_x21 : ¬ p 3 6) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 2 5 := fun t => c7242 h t _x20 _x17 _x21 _x7 _x4 _x27
  have h4 : p 0 2 := Classical.byContradiction (fun t => c1539 h _x4 t h3 _x20 _x21 h0)
  have h5 : ¬ p 0 3 := fun t => c5541 h t h4
  have h6 : ¬ p 1 5 := fun t => c1018 h _x7 h4 _x17 h1 t _x27
  have h7 : p 2 7 := Classical.byContradiction (fun t => c7082 h t _x20 h3 h5 _x17 _x7 _x4 _x21 _x27)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c1567 h _x4 h5 t h3 h2 h0)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c1083 h _x4 t h6 _x20 _x21 h0)
  have h10 : p 1 3 := Classical.byContradiction (fun t => c1111 h _x4 h5 t h6 h2 h0)
  have h11 : p 1 4 := Classical.byContradiction (fun t => c1139 h _x4 h5 _x21 h2 h6 t)
  have h12 : ¬ p 0 5 := fun t => c996 h t h9 h1 _x17 h7 _x27
  have h13 : ¬ p 3 7 := fun t => c610 h _x7 h9 h1 _x17 h8 t
  have h14 : ¬ p 4 7 := fun t => c302 h _x7 h4 h8 h10 h11 t
  exact c1987 h h12 h5 h13 h14 h0 h2
theorem c7244 (_x9 : p 1 3) (_x16 : ¬ p 2 5) (_x17 : p 2 6) (_x21 : ¬ p 3 6) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c7243 h t _x17 _x21 _x7 _x4 _x27)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c7241 h t _x7 _x4 _x27)
  have h2 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 0 2 := fun t => c530 h _x7 t h1 _x9 h0 _x27
  have h7 : ¬ p 0 6 := fun t => c1430 h _x7 t h4 _x9 h0 _x27
  have h8 : ¬ p 2 7 := fun t => c2384 h h4 _x9 h0 _x27 t _x17
  have h9 : p 2 3 := Classical.byContradiction (fun t => c1523 h _x4 h6 t _x21 h5 h3)
  have h10 : p 0 3 := Classical.byContradiction (fun t => c1543 h t h6 _x16 h3 h2 _x21)
  have h11 : p 3 7 := Classical.byContradiction (fun t => c2617 h h8 _x16 h3 h2 _x21 t)
  have h12 : p 4 7 := Classical.byContradiction (fun t => c1935 h h7 _x4 t h8 _x16 h5)
  have h13 : ¬ p 0 1 := fun t => c482 h _x7 t h1 h9 h0 _x27
  have h14 : ¬ p 1 7 := fun t => c2414 h t h4 _x17 h9 h0 _x27
  have h15 : ¬ p 2 4 := fun t => c326 h _x7 h10 _x9 h1 t h12
  exact c6864 h h14 h11 h15 _x7 h2 h8 h13 h0 _x27
theorem c7245 (_x16 : ¬ p 2 5) (_x17 : p 2 6) (_x21 : ¬ p 3 6) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c7243 h t _x17 _x21 _x7 _x4 _x27)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c7241 h t _x7 _x4 _x27)
  have h2 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 1 3 := fun t => c7244 h t _x16 _x17 _x21 _x7 _x4 _x27
  have h6 : p 0 1 := Classical.byContradiction (fun t => c1067 h _x4 t h5 _x21 h4 h3)
  have h7 : ¬ p 2 3 := fun t => c482 h _x7 h6 h1 t h0 _x27
  have h8 : p 0 2 := Classical.byContradiction (fun t => c1523 h _x4 t h7 _x21 h4 h3)
  have h9 : p 0 3 := Classical.byContradiction (fun t => c1567 h _x4 t h7 _x16 h4 h2)
  exact c5541 h h9 h8
theorem c7246 (_x17 : p 2 6) (_x21 : ¬ p 3 6) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c7241 h t _x7 _x4 _x27)
  have h1 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 3 5 := Classical.byContradiction (fun t => c7243 h t _x17 _x21 _x7 _x4 _x27)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c7245 h t _x17 _x21 _x7 _x4 _x27)
  have h7 : ¬ p 0 1 := fun t => c994 h _x7 t h3 _x17 h6 _x27
  have h8 : p 1 3 := Classical.byContradiction (fun t => c1067 h _x4 h7 t _x21 h4 h2)
  have h9 : ¬ p 3 7 := fun t => c2396 h h3 h8 t _x27 h6 _x17
  have h10 : ¬ p 0 2 := fun t => c530 h _x7 t h0 h8 h5 _x27
  have h11 : ¬ p 2 7 := fun t => c2384 h h3 h8 h5 _x27 t _x17
  exact c1771 h _x4 h10 h11 h9 _x21 h1
theorem c7247 (_x20 : p 3 5) (_x21 : ¬ p 3 6) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c7246 h t _x21 _x7 _x4 _x27
  have h1 : p 2 3 := Classical.byContradiction (fun t => c7067 h t h0 _x4 _x21 _x27)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c7241 h t _x7 _x4 _x27)
  have h3 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 0 1 := fun t => c482 h _x7 t h2 h1 _x20 _x27
  have h7 : p 1 3 := Classical.byContradiction (fun t => c1067 h _x4 h6 t _x21 h5 h4)
  have h8 : ¬ p 0 2 := fun t => c530 h _x7 t h2 h7 _x20 _x27
  have h9 : p 1 5 := Classical.byContradiction (fun t => c703 h h8 h6 t h4 h3 h0)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c691 h h8 h6 t h4 h5 h0)
  have h11 : ¬ p 0 3 := fun t => c574 h _x7 t h1 h2 h9 _x27
  have h12 : ¬ p 4 7 := fun t => c2168 h h10 h2 h1 _x20 _x27 t
  have h13 : p 2 5 := Classical.byContradiction (fun t => c1591 h _x4 h11 _x21 h0 t h4)
  have h14 : p 3 4 := Classical.byContradiction (fun t => c1559 h h11 h8 h0 h5 h4 t)
  have h15 : p 3 7 := Classical.byContradiction (fun t => c1767 h h11 h8 h0 h3 h12 t)
  exact c2194 h h10 h2 h13 _x27 h15 h14
theorem c7248 (_x9 : p 1 3) (_x21 : ¬ p 3 6) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c7246 h t _x21 _x7 _x4 _x27
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : ¬ p 3 5 := fun t => c7247 h t _x21 _x7 _x4 _x27
  have h3 : p 0 2 := Classical.byContradiction (fun t => c1551 h _x4 t h0 _x21 h2 h1)
  have h4 : ¬ p 0 3 := fun t => c5541 h t h3
  have h5 : p 2 5 := Classical.byContradiction (fun t => c1591 h _x4 h4 _x21 h0 t h1)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c7067 h t h0 _x4 _x21 _x27)
  have h7 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h8 : ¬ p 0 1 := fun t => c494 h _x7 t _x9 h6 h5 _x27
  have h9 : ¬ p 1 5 := fun t => c542 h _x7 h3 h6 _x9 t _x27
  exact c1083 h _x4 h8 h9 h2 _x21 h7
theorem c7249 (_x21 : ¬ p 3 6) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c7241 h t _x7 _x4 _x27)
  have h1 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 2 6 := fun t => c7246 h t _x21 _x7 _x4 _x27
  have h5 : ¬ p 3 5 := fun t => c7247 h t _x21 _x7 _x4 _x27
  have h6 : p 0 2 := Classical.byContradiction (fun t => c1551 h _x4 t h4 _x21 h5 h1)
  have h7 : ¬ p 0 3 := fun t => c5541 h t h6
  have h8 : p 2 5 := Classical.byContradiction (fun t => c1591 h _x4 h7 _x21 h4 t h1)
  have h9 : p 2 4 := Classical.byContradiction (fun t => c1587 h _x4 h7 h5 h3 h4 t)
  have h10 : ¬ p 0 6 := fun t => c1046 h _x7 t h2 h0 h8 _x27
  have h11 : ¬ p 1 3 := fun t => c7248 h t _x21 _x7 _x4 _x27
  have h12 : p 0 1 := Classical.byContradiction (fun t => c1067 h _x4 t h11 _x21 h3 h1)
  have h13 : p 1 4 := Classical.byContradiction (fun t => c1141 h h10 _x4 t h11 h5 h3)
  exact c806 h _x7 h12 h13 h9 h8 _x27
theorem c7250 (_x9 : ¬ p 1 3) (_x16 : p 2 5) (_x20 : ¬ p 3 5) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 1 2 := Classical.byContradiction (fun t => c7241 h t _x7 _x4 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 0 6 := fun t => c1046 h _x7 t h2 h1 _x16 _x27
  have h4 : p 3 6 := Classical.byContradiction (fun t => c7249 h t _x7 _x4 _x27)
  have h5 : ¬ p 3 7 := fun t => c2360 h h2 h1 _x16 _x27 t h4
  have h6 : p 4 7 := Classical.byContradiction (fun t => c2007 h h3 _x4 t h5 _x20 h0)
  have h7 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h8 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h9 : p 0 1 := Classical.byContradiction (fun t => c1061 h h3 t _x9 _x20 h8 h7)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c1141 h h3 _x4 t _x9 _x20 h0)
  have h11 : ¬ p 2 6 := fun t => c994 h _x7 h9 h2 t _x16 _x27
  have h12 : ¬ p 3 4 := fun t => c1306 h _x7 h9 h2 h4 t h6
  have h13 : ¬ p 0 2 := fun t => c816 h t h9 h10 h6 _x27 _x16
  have h14 : ¬ p 0 3 := fun t => c1330 h _x7 t h4 h2 h10 h6
  exact c1559 h h14 h13 h11 h0 h8 h12
theorem c7251 (_x1 : p 0 1) (_x9 : p 1 3) (_x16 : p 2 5) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c7241 h t _x7 _x4 _x27)
  have h1 : ¬ p 0 3 := fun t => c566 h _x7 t _x9 h0 _x16 _x27
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 2 6 := fun t => c994 h _x7 _x1 h3 t _x16 _x27
  have h6 : ¬ p 2 3 := fun t => c494 h _x7 _x1 _x9 t _x16 _x27
  exact c1571 h _x4 h1 h6 h5 h4 h2
theorem c7252 (_x16 : p 2 5) (_x20 : ¬ p 3 5) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c7249 h t _x7 _x4 _x27)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c7241 h t _x7 _x4 _x27)
  have h2 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 3 7 := fun t => c2360 h h4 h1 _x16 _x27 t h0
  have h7 : ¬ p 0 6 := fun t => c1046 h _x7 t h4 h1 _x16 _x27
  have h8 : p 4 7 := Classical.byContradiction (fun t => c2007 h h7 _x4 t h6 _x20 h5)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c7250 h t _x16 _x20 _x7 _x4 _x27)
  have h10 : ¬ p 0 3 := fun t => c566 h _x7 t h9 h1 _x16 _x27
  have h11 : ¬ p 0 1 := fun t => c7251 h t h9 _x16 _x7 _x4 _x27
  have h12 : p 1 4 := Classical.byContradiction (fun t => c1079 h h10 h11 t h2 h5 _x20)
  have h13 : ¬ p 2 6 := fun t => c7237 h _x20 h0 t _x16 h11 _x4 _x27
  have h14 : ¬ p 2 3 := fun t => c2216 h h12 h9 t _x16 _x27 h8
  exact c1571 h _x4 h10 h14 h13 h5 h3
theorem c7253 (_x17 : ¬ p 2 6) (_x1 : ¬ p 0 1) (_x20 : ¬ p 3 5) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 5 := fun t => c7252 h t _x20 _x7 _x4 _x27
  have h1 : p 3 6 := Classical.byContradiction (fun t => c7249 h t _x7 _x4 _x27)
  have h2 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c1583 h _x4 t _x20 h0 _x17 h2)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c699 h _x4 _x1 t h0 _x17 h2)
  exact c1402 h _x7 h4 h1 h3 h5 _x27
theorem c7254 (_x3 : p 0 3) (_x17 : p 2 6) (_x1 : ¬ p 0 1) (_x9 : p 1 3) (_x16 : ¬ p 2 5) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c7249 h t _x7 _x4 _x27)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c7241 h t _x7 _x4 _x27)
  have h2 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 2 7 := fun t => c646 h _x7 _x3 _x9 h3 _x17 t
  have h5 : ¬ p 1 7 := fun t => c656 h _x7 _x3 h0 _x17 h1 t
  exact c831 h _x4 _x1 h5 h4 _x16 h2
theorem c7255 (_x18 : ¬ p 2 7) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x17 : p 2 6) (_x16 : ¬ p 2 5) (_x20 : ¬ p 3 5) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 2 3 := Classical.byContradiction (fun t => c1567 h _x4 _x3 t _x16 h1 h0)
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : p 3 7 := Classical.byContradiction (fun t => c1711 h _x4 _x3 t _x18 _x16 h3)
  have h6 : p 4 7 := Classical.byContradiction (fun t => c1703 h _x4 _x3 _x20 _x16 _x18 t)
  exact c2340 h h4 _x10 h6 h5 h2 _x17
theorem c7256 (_x1 : ¬ p 0 1) (_x9 : p 1 3) (_x20 : ¬ p 3 5) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 5 := fun t => c7252 h t _x20 _x7 _x4 _x27
  have h1 : p 3 6 := Classical.byContradiction (fun t => c7249 h t _x7 _x4 _x27)
  have h2 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h3 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 2 6 := Classical.byContradiction (fun t => c7253 h t _x1 _x20 _x7 _x4 _x27)
  have h7 : ¬ p 0 3 := fun t => c7254 h t h6 _x1 _x9 h0 _x7 _x4 _x27
  have h8 : p 2 3 := Classical.byContradiction (fun t => c1567 h _x4 h7 t h0 h5 h2)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c1079 h h7 _x1 t h2 h5 _x20)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c7255 h t h9 h7 h6 h0 _x20 _x4 _x27)
  have h11 : ¬ p 0 6 := fun t => c664 h _x7 t h4 _x9 h8 h10
  have h12 : ¬ p 1 5 := fun t => c2410 h h4 t _x27 h10 h8 h1
  have h13 : ¬ p 4 7 := fun t => c2316 h h9 _x9 h1 h6 h10 t
  have h14 : p 2 4 := Classical.byContradiction (fun t => c1581 h h11 h7 _x20 h0 t h2)
  have h15 : p 3 4 := Classical.byContradiction (fun t => c1091 h h7 _x1 h12 h5 h2 t)
  have h16 : p 1 7 := Classical.byContradiction (fun t => c1457 h h11 _x1 t h13 h3 h5)
  have h17 : p 3 7 := Classical.byContradiction (fun t => c1985 h h11 h7 t h13 h3 h5)
  exact c2344 h h16 h4 h6 h14 h15 h17
theorem c7257 (_x17 : p 2 6) (_x1 : p 0 1) (_x9 : p 1 3) (_x16 : ¬ p 2 5) (_x20 : ¬ p 3 5) (_x21 : p 3 6) (_x8 : p 1 2) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x23 : ¬ p 4 5) : False := by
  have h0 : ¬ p 3 7 := fun t => c602 h _x7 _x1 _x8 _x17 _x21 t
  have h1 : ¬ p 2 7 := fun t => c606 h _x7 _x1 _x9 _x21 _x17 t
  have h2 : p 0 2 := Classical.byContradiction (fun t => c1671 h _x4 t h1 h0 _x20 _x23)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c1711 h _x4 t h0 h1 _x16 _x23)
  exact c5541 h h3 h2
theorem c7258 (_x9 : p 1 3) (_x20 : ¬ p 3 5) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 5 := fun t => c7252 h t _x20 _x7 _x4 _x27
  have h1 : p 3 6 := Classical.byContradiction (fun t => c7249 h t _x7 _x4 _x27)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c7241 h t _x7 _x4 _x27)
  have h3 : ¬ p 4 6 := fun t => c7214 h t _x27
  have h4 : ¬ p 4 5 := fun t => c7017 h t _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 0 1 := Classical.byContradiction (fun t => c7256 h t _x9 _x20 _x7 _x4 _x27)
  have h8 : ¬ p 2 6 := fun t => c7257 h t h7 _x9 h0 _x20 h1 h2 _x7 _x4 h4
  have h9 : p 0 3 := Classical.byContradiction (fun t => c1583 h _x4 t _x20 h0 h8 h3)
  have h10 : ¬ p 0 2 := fun t => c5541 h h9 t
  have h11 : ¬ p 1 5 := fun t => c1402 h _x7 h9 h1 h5 t _x27
  have h12 : ¬ p 2 7 := fun t => c654 h _x7 h9 h1 h5 h2 t
  have h13 : p 3 4 := Classical.byContradiction (fun t => c1557 h _x4 h10 h8 h6 _x20 t)
  have h14 : p 3 7 := Classical.byContradiction (fun t => c1671 h _x4 h10 h12 t _x20 h4)
  have h15 : p 1 7 := Classical.byContradiction (fun t => c871 h _x4 h10 h12 t h11 h4)
  have h16 : p 1 4 := Classical.byContradiction (fun t => c755 h _x4 h10 h8 h6 h11 t)
  have h17 : ¬ p 4 7 := fun t => c1306 h _x7 h7 h5 h1 h13 t
  have h18 : ¬ p 0 6 := fun t => c1364 h _x7 t h1 h13 h16 h15
  have h19 : ¬ p 0 5 := fun t => c1192 h t h7 h16 h13 h14 _x27
  exact c1947 h h18 h19 h4 h17 h12 h8
end A5.SixCert
