import A5Cert16
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c3415 (_x17 : ¬ p 2 6) (_x21 : ¬ p 3 6) (_x8 : p 1 2) (_x24 : ¬ p 4 6) (_x15 : ¬ p 2 4) (_x12 : p 1 6) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1785 h t _x3 _x21 _x17 _x15 _x25)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c141 h _x4 t _x9 _x21 _x17 _x15)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c1787 h _x4 _x3 _x21 _x17 t _x25)
  have h3 : ¬ p 0 5 := fun t => c1038 h h0 t _x26 _x12 _x8 h2
  have h4 : ¬ p 2 5 := fun t => c998 h h0 h1 _x12 _x26 t h2
  exact c1593 h h3 _x3 _x21 _x24 _x15 h4
theorem c3416 (_x7 : p 0 7) (_x17 : p 2 6) (_x21 : ¬ p 3 6) (_x8 : p 1 2) (_x24 : ¬ p 4 6) (_x15 : ¬ p 2 4) (_x12 : p 1 6) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c1010 h _x7 t _x8 _x12 _x26 _x27
  have h1 : ¬ p 0 1 := fun t => c986 h _x7 t _x8 _x17 _x26 _x27
  exact c143 h h0 h1 _x9 _x21 _x24 _x15
theorem c3417 (_x24 : ¬ p 4 6) (_x15 : ¬ p 2 4) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c3407 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 1 2 := Classical.byContradiction (fun t => c3408 h t _x24 _x15 _x4 _x3 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 3 6 := fun t => c3414 h t _x24 _x15 _x4 _x3 _x11 _x9 _x26 _x27
  have h4 : p 2 6 := Classical.byContradiction (fun t => c3415 h t h3 h2 _x24 _x15 h0 _x4 _x3 _x9 h1 _x26)
  have h5 : ¬ p 0 7 := fun t => c3416 h t h4 h3 h2 _x24 _x15 h0 _x9 _x26 _x27
  have h6 : p 0 1 := Classical.byContradiction (fun t => c1297 h h5 t _x9 h3 _x24 h1)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c1789 h h5 _x3 h3 _x24 _x15 t)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c1351 h h5 _x4 _x24 h3 _x9 t)
  have h9 : ¬ p 0 2 := fun t => c1000 h t h6 h0 _x26 _x27 h7
  have h10 : ¬ p 0 5 := fun t => c996 h t h6 h0 h4 h7 _x27
  have h11 : p 3 7 := Classical.byContradiction (fun t => c1757 h h5 h9 _x15 _x24 h3 t)
  have h12 : p 2 3 := Classical.byContradiction (fun t => c1753 h h5 h9 t h3 _x24 h1)
  have h13 : p 2 5 := Classical.byContradiction (fun t => c1593 h h10 _x3 h3 _x24 _x15 t)
  exact c2422 h h8 h0 _x26 h13 h12 h11
theorem c3418 (_x18 : p 2 7) (_x1 : p 0 1) (_x7 : ¬ p 0 7) (_x17 : p 2 6) (_x21 : ¬ p 3 6) (_x8 : p 1 2) (_x24 : p 4 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 1 4 := fun t => c2448 h t _x8 _x18 _x27 _x26 _x24
  have h2 : ¬ p 0 6 := fun t => c992 h t _x1 _x11 _x27 _x18 _x17
  exact c1361 h _x7 h2 _x21 _x9 h1 h0
theorem c3419 (_x2 : ¬ p 0 2) (_x10 : p 1 4) (_x18 : ¬ p 2 7) (_x17 : p 2 6) (_x8 : p 1 2) (_x24 : p 4 6) (_x15 : ¬ p 2 4) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 1 7 := Classical.byContradiction (fun t => c315 h _x3 _x2 _x15 h0 t _x9)
  have h2 : ¬ p 4 5 := fun t => c2434 h h1 _x8 _x17 _x24 t _x27
  have h3 : p 3 5 := Classical.byContradiction (fun t => c1675 h _x3 _x2 _x18 h0 h2 t)
  have h4 : ¬ p 3 7 := fun t => c2534 h h1 _x10 _x24 _x26 h3 t
  have h5 : ¬ p 2 5 := fun t => c2458 h h1 _x10 _x24 _x17 t _x27
  exact c1663 h _x3 _x2 h5 h2 h0 h4
theorem c3420 (_x1 : p 0 1) (_x7 : ¬ p 0 7) (_x17 : p 2 6) (_x21 : ¬ p 3 6) (_x8 : p 1 2) (_x15 : ¬ p 2 4) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c3417 h t _x15 _x4 _x3 _x11 _x9 _x26 _x27)
  have h1 : ¬ p 2 7 := fun t => c3418 h t _x1 _x7 _x17 _x21 _x8 h0 _x11 _x9 _x26 _x27
  have h2 : p 1 4 := Classical.byContradiction (fun t => c329 h _x7 _x3 _x9 t _x15 h1)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c3419 h t h2 h1 _x17 _x8 h0 _x15 _x3 _x9 _x26 _x27)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c331 h _x4 _x3 _x9 t h1 _x15)
  exact c1008 h h3 _x1 h4 _x27 _x26 _x17
theorem c3421 (_x7 : ¬ p 0 7) (_x17 : p 2 6) (_x21 : ¬ p 3 6) (_x8 : p 1 2) (_x15 : ¬ p 2 4) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c3417 h t _x15 _x4 _x3 _x11 _x9 _x26 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c3407 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 0 1 := fun t => c3420 h t _x7 _x17 _x21 _x8 _x15 _x4 _x3 _x11 _x9 _x26 _x27
  have h4 : p 2 3 := Classical.byContradiction (fun t => c253 h _x7 h3 _x9 t _x15 h2)
  have h5 : ¬ p 3 4 := fun t => c2044 h _x11 _x8 h4 t h0 _x26
  have h6 : ¬ p 3 7 := fun t => c2356 h h1 _x8 h4 t _x27 _x26
  have h7 : p 2 7 := Classical.byContradiction (fun t => c257 h _x7 h3 _x9 h5 _x15 t)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c263 h t h3 _x9 h6 h2 _x15)
  have h9 : ¬ p 1 4 := fun t => c2448 h t _x8 h7 _x27 _x26 h0
  have h10 : ¬ p 0 6 := fun t => c1028 h t h8 h7 _x27 _x11 h1
  exact c1361 h _x7 h10 _x21 _x9 h9 h2
theorem c3422 (_x17 : p 2 6) (_x21 : ¬ p 3 6) (_x8 : p 1 2) (_x15 : ¬ p 2 4) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c3417 h t _x15 _x4 _x3 _x11 _x9 _x26 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c3407 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c3421 h t _x17 _x21 _x8 _x15 _x4 _x3 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 0 2 := fun t => c1010 h h2 t _x8 h1 _x26 _x27
  have h4 : ¬ p 0 6 := fun t => c1050 h h2 t _x17 _x8 _x11 _x27
  have h5 : p 1 4 := Classical.byContradiction (fun t => c189 h h4 h3 _x15 t _x9 _x21)
  have h6 : ¬ p 2 7 := fun t => c2448 h h5 _x8 t _x27 _x26 h0
  exact c3419 h h3 h5 h6 _x17 _x8 h0 _x15 _x3 _x9 _x26 _x27
theorem c3423 (_x21 : ¬ p 3 6) (_x8 : p 1 2) (_x15 : ¬ p 2 4) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c3417 h t _x15 _x4 _x3 _x11 _x9 _x26 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c3407 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 2 6 := fun t => c3422 h t _x21 _x8 _x15 _x4 _x3 _x11 _x9 _x26 _x27
  have h4 : p 0 7 := Classical.byContradiction (fun t => c1785 h t _x3 _x21 h3 _x15 h2)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c141 h _x4 t _x9 _x21 h3 _x15)
  have h6 : ¬ p 0 2 := fun t => c1010 h h4 t _x8 h1 _x26 _x27
  have h7 : ¬ p 1 4 := fun t => c1442 h h4 h5 t h0 _x26 _x27
  exact c201 h _x4 h6 h3 _x21 _x9 h7
theorem c3424 (_x10 : ¬ p 1 4) (_x2 : ¬ p 0 2) (_x7 : p 0 7) (_x17 : ¬ p 2 6) (_x8 : p 1 2) (_x15 : ¬ p 2 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c323 h _x3 _x2 t _x25 _x10 _x9)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c209 h t _x3 _x9 _x10 _x15 _x17)
  exact c1054 h _x7 h1 _x26 _x11 _x8 h0
theorem c3425 (_x7 : p 0 7) (_x17 : ¬ p 2 6) (_x8 : p 1 2) (_x15 : ¬ p 2 4) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c3423 h t _x8 _x15 _x4 _x3 _x11 _x9 _x26 _x27)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c3417 h t _x15 _x4 _x3 _x11 _x9 _x26 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c3407 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 0 2 := fun t => c1010 h _x7 t _x8 h2 _x26 _x27
  have h5 : p 1 4 := Classical.byContradiction (fun t => c3424 h t h4 _x7 _x17 _x8 _x15 _x3 _x11 _x9 h3 _x26)
  have h6 : ¬ p 2 7 := fun t => c2448 h h5 _x8 t _x27 _x26 h1
  have h7 : ¬ p 3 7 := fun t => c2532 h _x11 h5 h1 h0 t _x27
  have h8 : ¬ p 0 1 := fun t => c1442 h _x7 t h5 h1 _x26 _x27
  exact c261 h _x4 h8 _x9 h7 h6 _x15
theorem c3426 (_x10 : p 1 4) (_x17 : ¬ p 2 6) (_x8 : p 1 2) (_x15 : ¬ p 2 4) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c3425 h t _x17 _x8 _x15 _x4 _x3 _x11 _x9 _x26 _x27
  have h1 : p 3 6 := Classical.byContradiction (fun t => c3423 h t _x8 _x15 _x4 _x3 _x11 _x9 _x26 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c3417 h t _x15 _x4 _x3 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 2 7 := fun t => c2448 h _x10 _x8 t _x27 _x26 h2
  have h5 : ¬ p 3 7 := fun t => c2532 h _x11 _x10 h2 h1 t _x27
  have h6 : p 1 7 := Classical.byContradiction (fun t => c331 h _x4 _x3 _x9 t h4 _x15)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c1795 h t _x3 h5 h3 _x15 _x17)
  have h8 : ¬ p 2 3 := fun t => c2354 h h6 _x8 t h1 _x26 _x27
  have h9 : ¬ p 3 5 := fun t => c2530 h h6 _x10 h2 h1 t _x27
  have h10 : ¬ p 0 5 := fun t => c1498 h h7 t _x27 h6 _x10 h2
  exact c1745 h h0 h10 h9 h8 _x15 h3
theorem c3427 (_x17 : ¬ p 2 6) (_x8 : p 1 2) (_x15 : ¬ p 2 4) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c3423 h t _x8 _x15 _x4 _x3 _x11 _x9 _x26 _x27)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c3417 h t _x15 _x4 _x3 _x11 _x9 _x26 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c3407 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 0 7 := fun t => c3425 h t _x17 _x8 _x15 _x4 _x3 _x11 _x9 _x26 _x27
  have h4 : ¬ p 1 4 := fun t => c3426 h t _x17 _x8 _x15 _x4 _x3 _x11 _x9 _x26 _x27
  have h5 : p 2 7 := Classical.byContradiction (fun t => c329 h h3 _x3 _x9 h4 _x15 t)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c209 h t _x3 _x9 h4 _x15 _x17)
  have h7 : ¬ p 4 5 := fun t => c2446 h h2 _x8 h5 _x27 t h1
  have h8 : ¬ p 3 5 := fun t => c2374 h h2 _x8 h5 _x27 t h0
  have h9 : ¬ p 3 7 := fun t => c2372 h _x11 _x8 h5 t h0 _x26
  have h10 : ¬ p 0 1 := fun t => c988 h h6 t _x8 h5 _x27 _x26
  exact c1193 h h3 h10 h4 h7 h8 h9
theorem c3428 (_x8 : p 1 2) (_x15 : ¬ p 2 4) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c3417 h t _x15 _x4 _x3 _x11 _x9 _x26 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c3407 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 3 6 := Classical.byContradiction (fun t => c3423 h t _x8 _x15 _x4 _x3 _x11 _x9 _x26 _x27)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c3427 h t _x8 _x15 _x4 _x3 _x11 _x9 _x26 _x27)
  have h5 : ¬ p 3 7 := fun t => c2364 h _x11 _x8 h4 h3 t _x27
  have h6 : ¬ p 0 7 := fun t => c3409 h t h5 h4 _x8 _x15 h1 _x9 _x26 _x27
  have h7 : p 0 1 := Classical.byContradiction (fun t => c3410 h t h6 h5 h3 _x15 h1 _x4 _x11 _x9 h2 _x27)
  have h8 : ¬ p 2 7 := fun t => c3411 h t h7 h5 h4 h3 _x8 _x15 h1 _x26 _x27
  have h9 : p 1 7 := Classical.byContradiction (fun t => c331 h _x4 _x3 _x9 t h8 _x15)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c329 h h6 _x3 _x9 t _x15 h8)
  have h11 : ¬ p 0 2 := fun t => c1008 h t h7 h9 _x27 _x26 h4
  exact c3419 h h11 h10 h8 h4 _x8 h0 _x15 _x3 _x9 _x26 _x27
theorem c3429 (_x17 : p 2 6) (_x8 : ¬ p 1 2) (_x24 : p 4 6) (_x15 : ¬ p 2 4) (_x12 : p 1 6) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c325 h t _x3 _x9 _x8 _x15 _x25)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c327 h _x4 _x3 _x9 _x8 t _x25)
  have h2 : ¬ p 1 4 := fun t => c2460 h _x11 t _x24 _x17 h1 _x27
  have h3 : ¬ p 0 5 := fun t => c1030 h h0 t _x11 _x12 _x17 h1
  have h4 : ¬ p 0 2 := fun t => c1018 h h0 t _x17 _x12 _x11 _x27
  have h5 : p 3 7 := Classical.byContradiction (fun t => c295 h _x3 h4 _x8 h2 _x25 t)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c113 h h3 _x4 _x15 _x8 _x9 t)
  exact c2404 h _x12 _x11 h6 h5 h1 _x17
theorem c3430 (_x10 : ¬ p 1 4) (_x8 : ¬ p 1 2) (_x24 : p 4 6) (_x15 : ¬ p 2 4) (_x12 : p 1 6) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c3429 h t _x8 _x24 _x15 _x12 _x4 _x3 _x11 _x9 _x25 _x27
  have h1 : p 0 7 := Classical.byContradiction (fun t => c325 h t _x3 _x9 _x8 _x15 _x25)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c327 h _x4 _x3 _x9 _x8 t _x25)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c227 h _x4 _x3 t h0 _x8 _x10)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c209 h t _x3 _x9 _x10 _x15 h0)
  have h5 : ¬ p 2 3 := fun t => c2410 h _x12 _x11 _x27 h2 t h3
  have h6 : ¬ p 2 5 := fun t => c1048 h h1 h4 _x12 _x11 t h2
  have h7 : p 1 7 := Classical.byContradiction (fun t => c335 h _x4 _x3 h5 _x8 t _x25)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c87 h _x4 _x3 _x9 _x8 h6 t)
  exact c1508 h h1 h4 _x24 h8 _x11 h7
theorem c3431 (_x15 : ¬ p 2 4) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c3407 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 4 6 := Classical.byContradiction (fun t => c3417 h t _x15 _x4 _x3 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 1 2 := fun t => c3428 h t _x15 _x4 _x3 _x11 _x9 _x26 _x27
  have h4 : p 0 7 := Classical.byContradiction (fun t => c325 h t _x3 _x9 h3 _x15 h1)
  have h5 : ¬ p 2 6 := fun t => c3429 h t h3 h2 _x15 h0 _x4 _x3 _x11 _x9 h1 _x27
  have h6 : p 1 4 := Classical.byContradiction (fun t => c3430 h t h3 h2 _x15 h0 _x4 _x3 _x11 _x9 h1 _x27)
  have h7 : ¬ p 0 6 := fun t => c1506 h h4 t h2 h6 _x11 _x27
  have h8 : p 3 7 := Classical.byContradiction (fun t => c1795 h h7 _x3 t h1 _x15 h5)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c233 h h7 _x4 _x15 h3 _x9 t)
  exact c2532 h _x11 h6 h2 h9 h8 _x27
theorem c3432 (_x7 : p 0 7) (_x17 : p 2 6) (_x18 : p 2 7) (_x8 : ¬ p 1 2) (_x15 : p 2 4) (_x12 : p 1 6) (_x4 : ¬ p 0 4) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c2482 h _x12 _x11 _x27 _x18 _x15 t
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : ¬ p 0 1 := fun t => c990 h _x7 t _x11 _x26 _x17 _x18
  have h3 : ¬ p 0 5 := fun t => c1030 h _x7 t _x11 _x12 _x17 _x18
  have h4 : ¬ p 0 2 := fun t => c1018 h _x7 t _x17 _x12 _x11 _x27
  have h5 : p 3 7 := Classical.byContradiction (fun t => c291 h _x4 h4 _x8 _x9 t h1)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c171 h _x4 h4 _x8 _x9 t h0)
  have h7 : ¬ p 3 4 := fun t => c2596 h _x17 _x15 t h5 _x27 _x26
  have h8 : ¬ p 2 3 := fun t => c2412 h _x12 _x11 _x27 h5 t _x17
  have h9 : ¬ p 4 5 := fun t => c2598 h _x18 _x15 t _x26 h6 h5
  exact c1 h h3 h2 _x8 h8 h7 h9
theorem c3433 (_x8 : ¬ p 1 2) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c3431 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c3407 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 2 7 := Classical.byContradiction (fun t => c327 h _x4 _x3 _x9 _x8 t h2)
  have h4 : ¬ p 1 4 := fun t => c2452 h h1 t h0 h3 _x27 _x26
  have h5 : ¬ p 4 6 := fun t => c2482 h h1 _x11 _x27 h3 h0 t
  have h6 : p 2 6 := Classical.byContradiction (fun t => c207 h _x4 _x3 _x9 _x8 t h5)
  have h7 : ¬ p 0 7 := fun t => c3432 h t h6 h3 _x8 h0 h1 _x4 _x11 _x9 _x26 _x27
  have h8 : p 2 3 := Classical.byContradiction (fun t => c333 h h7 _x3 t _x8 h4 h2)
  have h9 : ¬ p 3 6 := fun t => c2410 h h1 _x11 _x27 h3 h8 t
  have h10 : p 0 2 := Classical.byContradiction (fun t => c171 h _x4 t _x8 _x9 h9 h5)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c1361 h h7 t h9 _x9 h4 h2)
  exact c1028 h h11 h10 h3 _x27 _x11 h1
theorem c3434 (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x7 : ¬ p 0 7) (_x17 : p 2 6) (_x8 : p 1 2) (_x15 : p 2 4) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 0 1 := Classical.byContradiction (fun t => c1297 h _x7 t _x9 _x21 _x24 h0)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c1351 h _x7 _x4 _x24 _x21 _x9 t)
  have h3 : ¬ p 1 4 := fun t => c2450 h h2 t _x15 _x17 _x26 _x27
  have h4 : ¬ p 0 2 := fun t => c1008 h t h1 h2 _x27 _x26 _x17
  have h5 : p 2 7 := Classical.byContradiction (fun t => c323 h _x3 h4 t h0 h3 _x9)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c1361 h _x7 t _x21 _x9 h3 h0)
  exact c988 h h6 h1 _x8 h5 _x27 _x26
theorem c3435 (_x18 : p 2 7) (_x22 : ¬ p 3 7) (_x21 : p 3 6) (_x24 : ¬ p 4 6) (_x7 : ¬ p 0 7) (_x8 : p 1 2) (_x15 : p 2 4) (_x12 : p 1 6) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 1 4 := fun t => c2452 h _x12 t _x15 _x18 _x27 _x26
  have h2 : ¬ p 3 5 := fun t => c2374 h _x12 _x8 _x18 _x27 t _x21
  have h3 : p 0 6 := Classical.byContradiction (fun t => c1365 h _x7 t _x24 h1 _x9 _x22)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1289 h _x7 t h2 _x9 h1 h0)
  exact c1044 h h3 h4 _x27 _x18 _x8 _x12
theorem c3436 (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x21 : p 3 6) (_x24 : ¬ p 4 6) (_x7 : ¬ p 0 7) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c3407 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3431 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c3433 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 2 7 := fun t => c3435 h t _x22 _x21 _x24 _x7 h2 h1 h0 _x9 _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : p 0 2 := Classical.byContradiction (fun t => c323 h _x3 t h3 h4 _x10 _x9)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c351 h _x7 _x4 _x10 _x9 t h3)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c1365 h _x7 t _x24 _x10 _x9 _x22)
  have h8 : ¬ p 1 7 := fun t => c1012 h h7 h5 h2 t _x27 _x26
  have h9 : ¬ p 0 5 := fun t => c428 h t h5 h6 _x21 h0 _x11
  have h10 : ¬ p 4 5 := fun t => c2158 h h0 _x11 t h1 h6 _x21
  exact c1253 h h9 _x3 _x22 h8 _x10 h10
theorem c3437 (_x24 : ¬ p 4 6) (_x7 : ¬ p 0 7) (_x17 : p 2 6) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c3433 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3431 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c3407 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 3 6 := Classical.byContradiction (fun t => c3434 h t _x24 _x7 _x17 h0 h1 _x4 _x3 _x9 _x26 _x27)
  have h5 : ¬ p 3 7 := fun t => c2364 h _x11 h0 _x17 h4 t _x27
  have h6 : ¬ p 2 7 := fun t => c3435 h t h5 h4 _x24 _x7 h0 h1 h2 _x9 _x26 _x27
  have h7 : p 1 4 := Classical.byContradiction (fun t => c3436 h t h5 h4 _x24 _x7 _x4 _x3 _x11 _x9 _x26 _x27)
  have h8 : ¬ p 3 5 := fun t => c2132 h _x11 h7 h1 _x17 h4 t
  have h9 : ¬ p 1 7 := fun t => c2450 h t h7 h1 _x17 _x26 _x27
  have h10 : p 2 5 := Classical.byContradiction (fun t => c1703 h _x4 _x3 h8 t h6 h3)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c1323 h t _x3 _x9 h9 h3 _x24)
  have h12 : p 0 5 := Classical.byContradiction (fun t => c1281 h t _x4 h3 h9 _x9 h8)
  exact c788 h h11 h12 h10 h1 h7 h2
theorem c3438 (_x21 : p 3 6) (_x13 : ¬ p 1 7) (_x18 : ¬ p 2 7) (_x24 : p 4 6) (_x7 : ¬ p 0 7) (_x8 : p 1 2) (_x15 : p 2 4) (_x12 : p 1 6) (_x4 : ¬ p 0 4) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 3 5 := fun t => c2062 h _x11 _x8 _x15 _x24 _x21 t
  have h1 : ¬ p 3 4 := fun t => c2056 h _x11 _x8 _x15 t _x21 _x26
  have h2 : p 4 5 := Classical.byContradiction (fun t => c1279 h _x7 _x4 t h0 _x9 _x13)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1281 h t _x4 _x25 _x13 _x9 h0)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c317 h _x4 t _x18 _x13 _x9 h1)
  exact c730 h h3 h4 _x8 _x12 _x24 h2
theorem c3439 (_x7 : ¬ p 0 7) (_x17 : p 2 6) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c3433 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3431 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c3407 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 4 6 := Classical.byContradiction (fun t => c3437 h t _x7 _x17 _x4 _x3 _x11 _x9 _x26 _x27)
  have h5 : ¬ p 2 7 := fun t => c2482 h h2 _x11 _x27 t h1 h4
  have h6 : ¬ p 1 7 := fun t => c2426 h t h0 h1 h4 _x26 _x27
  have h7 : ¬ p 3 6 := fun t => c3438 h t h6 h5 h4 _x7 h0 h1 h2 _x4 _x11 _x9 h3 _x26
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1353 h t _x4 h3 h6 _x9 h7)
  have h9 : ¬ p 0 5 := fun t => c782 h h8 t _x11 h0 h1 h4
  have h10 : p 3 5 := Classical.byContradiction (fun t => c1281 h h9 _x4 h3 h6 _x9 t)
  have h11 : p 4 5 := Classical.byContradiction (fun t => c1233 h h9 _x3 _x9 h6 h3 t)
  have h12 : ¬ p 3 4 := fun t => c2156 h h2 _x11 h10 t h1 _x17
  have h13 : ¬ p 0 2 := fun t => c726 h h8 t h0 _x11 h11 h4
  exact c317 h _x4 h13 h5 h6 _x9 h12
theorem c3440 (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x2 : ¬ p 0 2) (_x17 : p 2 6) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c259 h _x2 _x1 _x9 t _x25 _x18)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c323 h _x3 _x2 _x18 _x25 t _x9)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c255 h _x4 _x1 _x9 t _x18 _x25)
  exact c2136 h _x11 h1 h0 h2 _x17 _x26
theorem c3441 (_x17 : p 2 6) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c3433 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3431 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c3407 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 0 7 := Classical.byContradiction (fun t => c3439 h t _x17 _x4 _x3 _x11 _x9 _x26 _x27)
  have h5 : ¬ p 0 2 := fun t => c1010 h h4 t h0 h2 _x26 _x27
  have h6 : ¬ p 0 1 := fun t => c986 h h4 t h0 _x17 _x26 _x27
  have h7 : ¬ p 0 6 := fun t => c1050 h h4 t _x17 h0 _x11 _x27
  have h8 : p 2 7 := Classical.byContradiction (fun t => c3440 h t h6 h5 _x17 _x4 _x3 _x11 _x9 h3 _x26)
  have h9 : ¬ p 1 4 := fun t => c2452 h h2 t h1 h8 _x27 _x26
  have h10 : ¬ p 4 6 := fun t => c2482 h h2 _x11 _x27 h8 h1 t
  have h11 : p 2 3 := Classical.byContradiction (fun t => c181 h h7 h5 t _x9 h9 h10)
  have h12 : p 3 7 := Classical.byContradiction (fun t => c1299 h h7 h6 _x9 t h3 h10)
  exact c2356 h h2 h0 h11 h12 _x27 _x26
theorem c3442 (_x24 : ¬ p 4 6) (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c3433 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c3407 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h2 : ¬ p 0 2 := fun t => c1010 h _x7 t h0 h1 _x26 _x27
  have h3 : ¬ p 2 6 := fun t => c3441 h t _x4 _x3 _x11 _x9 _x26 _x27
  have h4 : p 2 4 := Classical.byContradiction (fun t => c3431 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : p 3 7 := Classical.byContradiction (fun t => c1767 h _x3 h2 h3 _x24 h5 t)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c203 h _x3 h2 h3 _x24 t _x9)
  have h8 : ¬ p 2 3 := fun t => c2248 h _x11 h7 h4 t h6 _x27
  have h9 : ¬ p 2 7 := fun t => c2452 h h1 h7 h4 t _x27 _x26
  have h10 : p 0 1 := Classical.byContradiction (fun t => c135 h _x4 t _x9 h8 h3 _x24)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c1787 h _x4 _x3 t h3 h9 h5)
  exact c1374 h _x7 h10 _x11 _x26 h11 h6
theorem c3443 (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c3441 h t _x4 _x3 _x11 _x9 _x26 _x27
  have h1 : p 1 2 := Classical.byContradiction (fun t => c3433 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c3431 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c3407 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 0 2 := fun t => c1010 h _x7 t h1 h3 _x26 _x27
  have h6 : p 4 6 := Classical.byContradiction (fun t => c3442 h t _x7 _x4 _x3 _x11 _x9 _x26 _x27)
  have h7 : ¬ p 2 7 := fun t => c2482 h h3 _x11 _x27 t h2 h6
  have h8 : ¬ p 1 7 := fun t => c2426 h t h1 h2 h6 _x26 _x27
  have h9 : p 3 6 := Classical.byContradiction (fun t => c1787 h _x4 _x3 t h0 h7 h4)
  have h10 : p 3 4 := Classical.byContradiction (fun t => c317 h _x4 h5 h7 h8 _x9 t)
  exact c2056 h _x11 h1 h2 h10 h9 _x26
theorem c3444 (_x24 : p 4 6) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c3443 h t _x4 _x3 _x11 _x9 _x26 _x27
  have h1 : ¬ p 2 6 := fun t => c3441 h t _x4 _x3 _x11 _x9 _x26 _x27
  have h2 : p 1 2 := Classical.byContradiction (fun t => c3433 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c3431 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c3407 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 2 7 := fun t => c2482 h h4 _x11 _x27 t h3 _x24
  have h7 : ¬ p 1 7 := fun t => c2426 h t h2 h3 _x24 _x26 _x27
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1787 h _x4 _x3 t h1 h6 h5)
  exact c3438 h h8 h7 h6 _x24 h0 h2 h3 h4 _x4 _x11 _x9 h5 _x26
theorem c3445 (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c3407 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c3433 h t _x4 _x3 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 2 6 := fun t => c3441 h t _x4 _x3 _x11 _x9 _x26 _x27
  have h4 : ¬ p 0 7 := fun t => c3443 h t _x4 _x3 _x11 _x9 _x26 _x27
  have h5 : ¬ p 4 6 := fun t => c3444 h t _x4 _x3 _x11 _x9 _x26 _x27
  have h6 : p 2 3 := Classical.byContradiction (fun t => c1777 h h4 _x3 t h3 h5 h0)
  have h7 : ¬ p 3 7 := fun t => c2356 h h1 h2 h6 t _x27 _x26
  have h8 : ¬ p 3 6 := fun t => c3413 h h6 h3 t h2 h5 h1 _x4 _x3 _x11 _x26 _x27
  have h9 : p 2 7 := Classical.byContradiction (fun t => c1793 h _x4 _x3 h7 t h3 h5)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c1767 h _x3 t h3 h5 h0 h7)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c1297 h h4 t _x9 h8 h5 h0)
  exact c1000 h h10 h11 h1 _x26 _x27 h9
theorem c3446 (_x18 : p 2 7) (_x24 : ¬ p 4 6) (_x7 : ¬ p 0 7) (_x17 : ¬ p 2 6) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c1777 h _x7 _x3 t _x17 _x24 _x25)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c1321 h _x7 _x3 _x9 t _x24 _x25)
  have h2 : ¬ p 3 6 := fun t => c2410 h h1 _x11 _x27 _x18 h0 t
  have h3 : p 0 1 := Classical.byContradiction (fun t => c1297 h _x7 t _x9 h2 _x24 _x25)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c1785 h _x7 _x3 h2 _x17 t _x25)
  exact c826 h _x4 h3 _x11 _x27 _x18 h4
theorem c3447 (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x24 : ¬ p 4 6) (_x7 : ¬ p 0 7) (_x17 : ¬ p 2 6) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c1781 h _x7 _x3 t _x24 _x17 _x18)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c1321 h _x7 _x3 _x9 t _x24 _x25)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c2303 h _x9 t _x18 _x25 _x24 _x21)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c1775 h _x3 t _x18 _x25 _x24 _x21)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c1785 h _x7 _x3 _x21 _x17 t _x25)
  have h5 : ¬ p 0 6 := fun t => c766 h t _x4 h4 h2 _x11 _x26
  have h6 : ¬ p 4 5 := fun t => c732 h _x4 h3 h2 h1 _x26 t
  have h7 : ¬ p 3 5 := fun t => c2054 h h1 h2 h4 h0 t _x26
  exact c2031 h _x7 h5 _x21 h7 h6 _x25
theorem c3448 (_x24 : ¬ p 4 6) (_x7 : ¬ p 0 7) (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c3445 h t _x3 _x11 _x9 _x26 _x27)
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c1321 h _x7 _x3 _x9 t _x24 h1)
  have h3 : ¬ p 2 7 := fun t => c3446 h t _x24 _x7 _x17 h0 _x3 _x11 _x9 h1 _x27
  have h4 : p 3 4 := Classical.byContradiction (fun t => c1781 h _x7 _x3 t _x24 _x17 h3)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c3447 h t h3 _x24 _x7 _x17 h0 _x3 _x11 _x9 h1 _x26)
  have h6 : ¬ p 0 1 := fun t => c1090 h h0 t _x11 _x26 h5 h4
  have h7 : ¬ p 0 5 := fun t => c1156 h t h0 h4 h5 h2 _x11
  have h8 : p 1 2 := Classical.byContradiction (fun t => c913 h _x7 h6 t _x17 _x24 h1)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c1945 h _x7 h7 t _x24 _x17 h3)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c1941 h _x7 h7 t _x17 _x24 h1)
  exact c2070 h h2 h8 h10 h9 h4 h5
theorem c3449 (_x19 : p 3 4) (_x8 : p 1 2) (_x21 : p 3 6) (_x24 : p 4 6) (_x7 : ¬ p 0 7) (_x4 : p 0 4) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 2 3 := fun t => c2044 h _x11 _x8 t _x19 _x24 _x26
  have h1 : ¬ p 0 1 := fun t => c1090 h _x4 t _x11 _x26 _x21 _x19
  have h2 : ¬ p 2 4 := fun t => c2056 h _x11 _x8 t _x19 _x21 _x26
  exact c253 h _x7 h1 _x9 h0 h2 _x25
theorem c3450 (_x8 : p 1 2) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x7 : ¬ p 0 7) (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c3448 h t _x7 _x17 _x3 _x11 _x9 _x26 _x27)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c3445 h t _x3 _x11 _x9 _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 0 2 := fun t => c728 h h1 t _x8 _x11 _x26 h0
  have h4 : ¬ p 3 4 := fun t => c3449 h t _x8 _x21 h0 _x7 h1 _x11 _x9 h2 _x26
  have h5 : p 0 1 := Classical.byContradiction (fun t => c259 h h3 t _x9 h4 h2 _x18)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c1783 h t _x3 h4 h2 _x18 _x17)
  have h7 : ¬ p 1 7 := fun t => c1464 h h1 h5 t _x27 _x26 h0
  have h8 : ¬ p 2 4 := fun t => c766 h h6 h1 t _x8 _x11 _x26
  exact c315 h _x3 h3 h8 h2 h7 _x9
theorem c3451 (_x19 : ¬ p 3 4) (_x8 : ¬ p 1 2) (_x18 : ¬ p 2 7) (_x24 : p 4 6) (_x7 : ¬ p 0 7) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c325 h _x7 _x3 _x9 _x8 t _x25)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c251 h _x3 t _x8 _x18 _x25 _x19)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c289 h _x7 t _x8 _x9 _x19 _x25)
  exact c708 h h2 h1 _x11 _x26 _x24 h0
theorem c3452 (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x7 : ¬ p 0 7) (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c645 h _x7 _x3 _x9 t _x17 _x18)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c3448 h t _x7 _x17 _x3 _x11 _x9 _x26 _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c3445 h t _x3 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 1 2 := fun t => c3450 h t _x21 _x18 _x7 _x17 _x3 _x11 _x9 _x26 _x27
  have h5 : p 2 4 := Classical.byContradiction (fun t => c325 h _x7 _x3 _x9 h4 t h3)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c3451 h t h4 _x18 h1 _x7 _x3 _x11 _x9 h3 _x26)
  have h7 : ¬ p 3 7 := fun t => c2554 h h0 _x11 _x27 t h6 h1
  have h8 : ¬ p 0 5 := fun t => c1156 h t h2 h6 _x21 h0 _x11
  have h9 : ¬ p 2 5 := fun t => c2152 h h0 _x11 t h5 h6 _x21
  exact c593 h _x7 h8 h9 h4 _x9 h7
theorem c3453 (_x18 : ¬ p 2 7) (_x7 : ¬ p 0 7) (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c3448 h t _x7 _x17 _x3 _x11 _x9 _x26 _x27)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c3445 h t _x3 _x11 _x9 _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 3 6 := fun t => c3452 h t _x18 _x7 _x17 _x3 _x11 _x9 _x26 _x27
  have h4 : p 0 1 := Classical.byContradiction (fun t => c605 h _x7 t _x9 h3 _x17 _x18)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c1785 h _x7 _x3 h3 _x17 t h2)
  have h6 : ¬ p 1 7 := fun t => c1464 h h1 h4 t _x27 _x26 h0
  have h7 : ¬ p 0 2 := fun t => c708 h t h4 _x11 _x26 h0 h5
  exact c637 h _x7 h7 _x17 h3 _x9 h6
theorem c3454 (_x21 : ¬ p 3 6) (_x2 : ¬ p 0 2) (_x18 : p 2 7) (_x24 : p 4 6) (_x7 : ¬ p 0 7) (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c1785 h _x7 _x3 _x21 _x17 t _x25)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c637 h _x7 _x2 _x17 _x21 _x9 t)
  exact c2480 h h1 _x11 _x26 _x24 h0 _x18
theorem c3455 (_x15 : p 2 4) (_x21 : p 3 6) (_x18 : p 2 7) (_x24 : p 4 6) (_x7 : ¬ p 0 7) (_x4 : p 0 4) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 0 6 := fun t => c1924 h t _x4 _x15 _x18 _x27 _x26
  have h2 : ¬ p 3 4 := fun t => c2594 h _x18 _x15 t _x21 _x26 _x27
  have h3 : ¬ p 1 6 := fun t => c2482 h t _x11 _x27 _x18 _x15 _x24
  exact c1357 h _x7 h1 h3 _x9 h2 h0
theorem c3456 (_x7 : ¬ p 0 7) (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c3445 h t _x3 _x11 _x9 _x26 _x27)
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 4 6 := Classical.byContradiction (fun t => c3448 h t _x7 _x17 _x3 _x11 _x9 _x26 _x27)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c3453 h t _x7 _x17 _x3 _x11 _x9 _x26 _x27)
  have h4 : ¬ p 0 2 := fun t => c1920 h h0 t h3 _x27 _x26 h2
  have h5 : p 3 6 := Classical.byContradiction (fun t => c3454 h t h4 h3 h2 _x7 _x17 _x3 _x11 _x9 h1 _x26)
  have h6 : ¬ p 2 4 := fun t => c3455 h t h5 h3 h2 _x7 h0 _x11 _x9 _x26 _x27
  have h7 : p 1 2 := Classical.byContradiction (fun t => c325 h _x7 _x3 _x9 t h6 h1)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c315 h _x3 h4 h6 h1 t _x9)
  have h9 : ¬ p 1 4 := fun t => c2448 h t h7 h3 _x27 _x26 h2
  have h10 : ¬ p 3 7 := fun t => c2372 h _x11 h7 h3 t h5 _x26
  have h11 : ¬ p 2 3 := fun t => c2354 h h8 h7 t h5 _x26 _x27
  exact c2772 h h11 _x3 _x7 h6 h0 h9 h10 h2 _x26 _x27
theorem c3457 (_x21 : p 3 6) (_x13 : ¬ p 1 7) (_x12 : ¬ p 1 6) (_x24 : p 4 6) (_x7 : p 0 7) (_x17 : ¬ p 2 6) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 3 4 := fun t => c1994 h _x7 _x4 t _x21 _x26 _x27
  have h2 : p 2 7 := Classical.byContradiction (fun t => c2311 h _x12 _x9 h1 h0 t _x17)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2341 h _x13 _x12 _x17 t h1 h0)
  exact c1808 h _x7 _x4 _x24 _x21 h3 h2
theorem c3458 (_x24 : p 4 6) (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c3456 h t _x17 _x3 _x11 _x9 _x26 _x27)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c3445 h t _x3 _x11 _x9 _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 1 6 := fun t => c1474 h h0 h1 _x24 t _x11 _x27
  have h4 : ¬ p 1 7 := fun t => c1478 h h0 h1 _x24 _x26 _x11 t
  have h5 : ¬ p 3 6 := fun t => c3457 h t h4 h3 _x24 h0 _x17 h1 _x9 _x26 _x27
  have h6 : p 2 4 := Classical.byContradiction (fun t => c2313 h h4 _x9 h5 _x17 t h2)
  have h7 : ¬ p 1 2 := fun t => c886 h h0 h1 h6 t _x11 _x27
  have h8 : ¬ p 0 2 := fun t => c1898 h h0 t h6 _x24 _x26 _x27
  have h9 : p 3 4 := Classical.byContradiction (fun t => c2289 h h4 h7 _x17 h5 t h2)
  have h10 : p 3 7 := Classical.byContradiction (fun t => c635 h _x3 h8 _x17 h3 h4 t)
  have h11 : p 2 7 := Classical.byContradiction (fun t => c641 h _x3 h8 t h4 h3 h5)
  have h12 : ¬ p 2 3 := fun t => c2570 h h11 t h9 _x24 _x26 _x27
  have h13 : ¬ p 3 5 := fun t => c2006 h h0 h1 _x24 _x26 t h10
  have h14 : ¬ p 0 1 := fun t => c1210 h h1 t _x11 _x27 h10 h9
  have h15 : ¬ p 0 5 := fun t => c2024 h h0 t _x26 _x24 h9 h10
  exact c397 h h15 h14 h3 _x17 h12 h13
theorem c3459 (_x13 : ¬ p 1 7) (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 0 6 := Classical.byContradiction (fun t => c1323 h t _x3 _x9 _x13 h0 _x24)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c2313 h _x13 _x9 _x21 _x17 t h0)
  exact c1924 h h1 _x4 h2 _x18 _x27 _x26
theorem c3460 (_x15 : p 2 4) (_x13 : p 1 7) (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x7 : p 0 7) (_x4 : p 0 4) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c886 h _x7 _x4 _x15 t _x11 _x27
  have h1 : ¬ p 2 5 := fun t => c890 h _x7 _x4 _x15 t _x11 _x13
  have h2 : ¬ p 0 6 := fun t => c1924 h t _x4 _x15 _x18 _x27 _x26
  have h3 : ¬ p 0 5 := fun t => c892 h t _x4 _x15 _x18 _x13 _x11
  exact c473 h h2 h3 h1 h0 _x9 _x21
theorem c3461 (_x6 : ¬ p 0 6) (_x15 : ¬ p 2 4) (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x7 : p 0 7) (_x17 : ¬ p 2 6) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c1795 h _x6 _x3 t _x25 _x15 _x17)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c205 h _x6 _x3 _x9 t _x15 _x24)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c209 h _x6 _x3 _x9 t _x15 _x17)
  have h3 : ¬ p 3 5 := fun t => c1266 h _x7 _x4 h2 _x11 t h0
  have h4 : ¬ p 4 5 := fun t => c894 h _x7 _x4 t _x11 h1 _x18
  have h5 : ¬ p 0 2 := fun t => c876 h _x4 t _x18 _x27 _x11 h2
  exact c1529 h _x6 h5 _x15 h4 h3 _x21
theorem c3462 (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3458 h t _x17 _x3 _x11 _x9 _x26 _x27
  have h1 : p 0 7 := Classical.byContradiction (fun t => c3456 h t _x17 _x3 _x11 _x9 _x26 _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c3445 h t _x3 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 1 7 := Classical.byContradiction (fun t => c3459 h t _x18 _x21 h0 _x17 h2 _x3 _x9 _x26 _x27)
  have h5 : ¬ p 2 4 := fun t => c3460 h t h4 _x18 _x21 h1 h2 _x11 _x9 _x26 _x27
  have h6 : p 0 6 := Classical.byContradiction (fun t => c3461 h t h5 _x18 _x21 h0 h1 _x17 h2 _x3 _x11 _x9 h3 _x27)
  have h7 : ¬ p 1 4 := fun t => c1468 h h6 h2 t h4 _x27 _x26
  have h8 : ¬ p 0 2 := fun t => c1024 h h6 t _x18 h4 _x11 _x26
  have h9 : ¬ p 1 2 := fun t => c1054 h h1 h6 _x26 _x11 t _x18
  exact c175 h _x3 h8 h9 h7 h0 _x21
theorem c3463 (_x21 : ¬ p 3 6) (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3458 h t _x17 _x3 _x11 _x9 _x26 _x27
  have h1 : p 0 7 := Classical.byContradiction (fun t => c3456 h t _x17 _x3 _x11 _x9 _x26 _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c3445 h t _x3 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 2 7 := fun t => c3462 h t _x21 _x17 _x3 _x11 _x9 _x26 _x27
  have h5 : p 1 4 := Classical.byContradiction (fun t => c2315 h t _x9 _x21 _x17 h4 h3)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c2303 h _x9 t h4 h3 h0 _x21)
  have h7 : ¬ p 2 5 := fun t => c878 h h1 h2 h5 h6 t _x27
  have h8 : ¬ p 1 6 := fun t => c1466 h h1 h2 h5 t _x26 _x27
  have h9 : ¬ p 2 4 := fun t => c886 h h1 h2 t h6 _x11 _x27
  have h10 : p 3 5 := Classical.byContradiction (fun t => c2613 h h4 h7 t _x21 h0 h3)
  have h11 : p 3 4 := Classical.byContradiction (fun t => c2311 h h8 _x9 t h3 h4 _x17)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c2313 h t _x9 _x21 _x17 h9 h3)
  exact c1274 h h1 h2 h11 h10 _x11 h12
theorem c3464 (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c3445 h t _x3 _x11 _x9 _x26 _x27)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c3456 h t _x17 _x3 _x11 _x9 _x26 _x27)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c3463 h t _x17 _x3 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 3 4 := fun t => c1994 h h1 h0 t h2 _x26 _x27
  have h4 : ¬ p 4 6 := fun t => c3458 h t _x17 _x3 _x11 _x9 _x26 _x27
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c2311 h t _x9 h3 h5 _x18 _x17)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c2309 h t _x9 h3 h4 _x17 _x18)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1783 h t _x3 h3 h5 _x18 _x17)
  have h9 : ¬ p 1 4 := fun t => c1466 h h1 h0 t h6 _x26 _x27
  have h10 : ¬ p 3 5 := fun t => c1436 h h1 h8 h2 t _x11 h7
  have h11 : p 0 2 := Classical.byContradiction (fun t => c323 h _x3 t _x18 h5 h9 _x9)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c2231 h h9 _x9 h10 t _x18 h5)
  exact c1014 h h1 h11 h12 _x26 h6 h7
theorem c3465 (_x10 : ¬ p 1 4) (_x13 : p 1 7) (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c3463 h t _x17 _x3 _x11 _x9 _x26 _x27)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c3464 h t _x17 _x3 _x11 _x9 _x26 _x27)
  have h2 : ¬ p 2 3 := fun t => c2408 h _x13 _x11 _x26 h0 t h1
  have h3 : ¬ p 4 6 := fun t => c3458 h t _x17 _x3 _x11 _x9 _x26 _x27
  have h4 : p 0 7 := Classical.byContradiction (fun t => c3456 h t _x17 _x3 _x11 _x9 _x26 _x27)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c3445 h t _x3 _x11 _x9 _x26 _x27)
  have h6 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h7 : p 0 2 := Classical.byContradiction (fun t => c203 h _x3 t _x17 h3 _x10 _x9)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c153 h _x3 t _x10 h3 _x17 h2)
  have h9 : ¬ p 0 6 := fun t => c1024 h t h7 h1 _x13 _x11 _x26
  have h10 : ¬ p 3 7 := fun t => c1374 h h4 h8 _x11 _x26 h0 t
  have h11 : ¬ p 2 4 := fun t => c826 h h5 h8 _x11 _x27 h1 t
  exact c1795 h h9 _x3 h10 h6 h11 _x17
theorem c3466 (_x13 : p 1 7) (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c3464 h t _x17 _x3 _x11 _x9 _x26 _x27)
  have h1 : ¬ p 4 6 := fun t => c3458 h t _x17 _x3 _x11 _x9 _x26 _x27
  have h2 : p 0 7 := Classical.byContradiction (fun t => c3456 h t _x17 _x3 _x11 _x9 _x26 _x27)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c3445 h t _x3 _x11 _x9 _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : p 1 4 := Classical.byContradiction (fun t => c3465 h t _x13 _x17 _x3 _x11 _x9 _x26 _x27)
  have h6 : ¬ p 2 5 := fun t => c882 h h2 h3 h5 _x11 t h0
  have h7 : ¬ p 0 2 := fun t => c876 h h3 t h0 _x27 _x11 h5
  have h8 : ¬ p 1 6 := fun t => c1466 h h2 h3 h5 t _x26 _x27
  have h9 : ¬ p 0 6 := fun t => c1468 h t h3 h5 _x13 _x27 _x26
  have h10 : p 0 5 := Classical.byContradiction (fun t => c451 h t _x3 _x9 h8 _x17 h6)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c433 h h9 h7 h6 t _x9 h8)
  have h12 : p 3 7 := Classical.byContradiction (fun t => c1767 h _x3 h7 _x17 h1 h4 t)
  have h13 : p 2 4 := Classical.byContradiction (fun t => c195 h _x3 h7 t h1 h8 _x9)
  exact c1724 h h10 h3 h13 h0 h12 h11
theorem c3467 (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c3445 h t _x3 _x11 _x9 _x26 _x27)
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 0 7 := Classical.byContradiction (fun t => c3456 h t _x17 _x3 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 4 6 := fun t => c3458 h t _x17 _x3 _x11 _x9 _x26 _x27
  have h4 : p 3 6 := Classical.byContradiction (fun t => c3463 h t _x17 _x3 _x11 _x9 _x26 _x27)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c3464 h t _x17 _x3 _x11 _x9 _x26 _x27)
  have h6 : ¬ p 1 7 := fun t => c3466 h t _x17 _x3 _x11 _x9 _x26 _x27
  have h7 : p 0 6 := Classical.byContradiction (fun t => c1323 h t _x3 _x9 h6 h1 h3)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c2305 h h6 _x9 t _x17 h3 h1)
  have h9 : ¬ p 2 4 := fun t => c1924 h h7 h0 t h5 _x27 _x26
  have h10 : ¬ p 0 2 := fun t => c1826 h h2 t h8 h4 _x26 _x27
  exact c315 h _x3 h10 h9 h1 h6 _x9
theorem c3468 (_x13 : ¬ p 1 7) (_x18 : p 2 7) (_x24 : ¬ p 4 6) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c3467 h t _x3 _x11 _x9 _x26 _x27)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c3445 h t _x3 _x11 _x9 _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 0 6 := Classical.byContradiction (fun t => c1323 h t _x3 _x9 _x13 h2 _x24)
  have h4 : ¬ p 2 4 := fun t => c1924 h h3 h1 t _x18 _x27 _x26
  have h5 : ¬ p 4 5 := fun t => c1928 h h3 h1 t _x27 _x18 h0
  have h6 : ¬ p 0 1 := fun t => c992 h h3 t _x11 _x27 _x18 h0
  have h7 : p 0 2 := Classical.byContradiction (fun t => c315 h _x3 t h4 h2 _x13 _x9)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1319 h _x3 h6 _x13 h2 _x24 t)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c1219 h _x3 h6 _x13 h2 h5 t)
  exact c1846 h h3 h7 _x18 _x27 h9 h8
theorem c3469 (_x6 : p 0 6) (_x18 : p 2 7) (_x24 : ¬ p 4 6) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c3468 h t _x18 _x24 _x3 _x11 _x9 _x26 _x27)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c3467 h t _x3 _x11 _x9 _x26 _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c3445 h t _x3 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 2 4 := fun t => c1924 h _x6 h2 t _x18 _x27 _x26
  have h4 : ¬ p 4 5 := fun t => c1928 h _x6 h2 t _x27 _x18 h1
  have h5 : ¬ p 0 2 := fun t => c1024 h _x6 t _x18 h0 _x11 _x26
  have h6 : ¬ p 0 1 := fun t => c992 h _x6 t _x11 _x27 _x18 h1
  have h7 : ¬ p 0 5 := fun t => c1032 h _x6 t _x11 h0 _x18 h1
  have h8 : p 1 6 := Classical.byContradiction (fun t => c195 h _x3 h5 h3 _x24 t _x9)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c143 h h5 h6 _x9 t _x24 h3)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c13 h h7 h6 _x9 t h3 h4)
  exact c2410 h h8 _x11 _x27 _x18 h10 h9
theorem c3470 (_x21 : p 3 6) (_x8 : p 1 2) (_x12 : p 1 6) (_x15 : ¬ p 2 4) (_x6 : ¬ p 0 6) (_x18 : p 2 7) (_x24 : ¬ p 4 6) (_x17 : p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 3 7 := fun t => c2364 h _x11 _x8 _x17 _x21 t _x27
  have h2 : ¬ p 0 1 := fun t => c3411 h _x18 t h1 _x17 _x21 _x8 _x15 _x12 _x26 _x27
  exact c1299 h _x6 h2 _x9 h1 h0 _x24
theorem c3471 (_x15 : ¬ p 2 4) (_x2 : ¬ p 0 2) (_x18 : p 2 7) (_x24 : ¬ p 4 6) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c3469 h t _x18 _x24 _x3 _x11 _x9 _x26 _x27
  have h1 : p 2 6 := Classical.byContradiction (fun t => c3467 h t _x3 _x11 _x9 _x26 _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c3445 h t _x3 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c195 h _x3 _x2 _x15 _x24 t _x9)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c205 h h0 _x3 _x9 t _x15 _x24)
  have h6 : ¬ p 3 6 := fun t => c3470 h t h5 h4 _x15 h0 _x18 _x24 h1 _x11 _x9 _x26 _x27
  have h7 : p 0 1 := Classical.byContradiction (fun t => c143 h _x2 t _x9 h6 _x24 _x15)
  have h8 : p 3 7 := Classical.byContradiction (fun t => c1759 h h0 _x2 _x15 h3 t h6)
  have h9 : ¬ p 0 7 := fun t => c3416 h t h1 h6 h5 _x24 _x15 h4 _x9 _x26 _x27
  have h10 : ¬ p 4 5 := fun t => c804 h h2 h7 h5 _x18 _x27 t
  have h11 : ¬ p 2 3 := fun t => c2412 h h4 _x11 _x27 h8 t h1
  have h12 : ¬ p 3 5 := fun t => c2370 h h4 h5 _x18 h8 t _x26
  exact c1637 h h9 _x2 h11 h12 h10 h3
theorem c3472 (_x2 : ¬ p 0 2) (_x18 : p 2 7) (_x24 : ¬ p 4 6) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c3469 h t _x18 _x24 _x3 _x11 _x9 _x26 _x27
  have h1 : p 1 7 := Classical.byContradiction (fun t => c3468 h t _x18 _x24 _x3 _x11 _x9 _x26 _x27)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c3467 h t _x3 _x11 _x9 _x26 _x27)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c3445 h t _x3 _x11 _x9 _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : p 2 4 := Classical.byContradiction (fun t => c3471 h t _x2 _x18 _x24 _x3 _x11 _x9 _x26 _x27)
  have h6 : ¬ p 0 1 := fun t => c826 h h3 t _x11 _x27 _x18 h5
  have h7 : ¬ p 0 7 := fun t => c1922 h t h3 h5 h2 _x26 _x27
  have h8 : ¬ p 1 4 := fun t => c2450 h h1 t h5 h2 _x26 _x27
  have h9 : p 3 7 := Classical.byContradiction (fun t => c1299 h h0 h6 _x9 t h4 _x24)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c1321 h h7 _x3 _x9 t _x24 h4)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c301 h h7 _x2 t _x9 h8 h4)
  exact c2412 h h10 _x11 _x27 h9 h11 h2
theorem c3473 (_x18 : p 2 7) (_x24 : ¬ p 4 6) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c3467 h t _x3 _x11 _x9 _x26 _x27)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c3445 h t _x3 _x11 _x9 _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 1 7 := Classical.byContradiction (fun t => c3468 h t _x18 _x24 _x3 _x11 _x9 _x26 _x27)
  have h4 : ¬ p 0 6 := fun t => c3469 h t _x18 _x24 _x3 _x11 _x9 _x26 _x27
  have h5 : p 0 2 := Classical.byContradiction (fun t => c3472 h t _x18 _x24 _x3 _x11 _x9 _x26 _x27)
  have h6 : ¬ p 1 4 := fun t => c756 h h1 h5 h0 _x26 _x11 t
  have h7 : ¬ p 4 5 := fun t => c872 h h1 h5 _x18 h3 _x11 t
  have h8 : ¬ p 0 7 := fun t => c1022 h t h5 h0 _x26 _x11 h3
  have h9 : ¬ p 0 1 := fun t => c1008 h h5 t h3 _x27 _x26 h0
  have h10 : p 3 7 := Classical.byContradiction (fun t => c1365 h h8 h4 _x24 h6 _x9 t)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c1061 h h4 h9 _x9 t h7 _x24)
  have h12 : p 1 6 := Classical.byContradiction (fun t => c1321 h h8 _x3 _x9 t _x24 h2)
  exact c2404 h h12 _x11 h11 h10 _x18 h0
theorem c3474 (_x6 : ¬ p 0 6) (_x18 : ¬ p 2 7) (_x24 : ¬ p 4 6) (_x17 : p 2 6) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c1323 h _x6 _x3 _x9 t _x25 _x24)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c1779 h _x6 _x3 t _x18 _x25 _x24)
  have h2 : ¬ p 3 7 := fun t => c2406 h h0 _x11 _x26 _x17 h1 t
  have h3 : p 0 1 := Classical.byContradiction (fun t => c1299 h _x6 t _x9 h2 _x25 _x24)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c1791 h _x6 _x3 h2 _x18 t _x24)
  exact c706 h _x4 h3 _x11 _x26 _x17 h4
theorem c3475 (_x13 : p 1 7) (_x1 : p 0 1) (_x6 : p 0 6) (_x18 : ¬ p 2 7) (_x17 : p 2 6) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 1 4 := fun t => c1468 h _x6 _x4 t _x13 _x27 _x26
  have h2 : ¬ p 0 2 := fun t => c1008 h t _x1 _x13 _x27 _x26 _x17
  exact c323 h _x3 h2 _x18 h0 h1 _x9
theorem c3476 (_x12 : p 1 6) (_x10 : ¬ p 1 4) (_x20 : ¬ p 3 5) (_x2 : p 0 2) (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c752 h _x4 _x2 _x17 _x12 _x11 t
  have h1 : ¬ p 0 7 := fun t => c1018 h t _x2 _x17 _x12 _x11 _x27
  exact c1249 h h1 _x3 _x20 h0 _x10 _x13
theorem c3477 (_x1 : p 0 1) (_x24 : ¬ p 4 6) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 0 4 := Classical.byContradiction (fun t => c3445 h t _x3 _x11 _x9 _x26 _x27)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c3467 h t _x3 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 2 7 := fun t => c3473 h t _x24 _x3 _x11 _x9 _x26 _x27
  have h4 : p 0 6 := Classical.byContradiction (fun t => c3474 h t h3 _x24 h2 h1 _x3 _x11 _x9 h0 _x26)
  have h5 : ¬ p 2 4 := fun t => c706 h h1 _x1 _x11 _x26 h2 t
  have h6 : ¬ p 1 7 := fun t => c3475 h t _x1 h4 h3 h2 h1 _x3 _x9 _x26 _x27
  have h7 : p 3 6 := Classical.byContradiction (fun t => c2317 h h6 _x9 t _x24 h5 h3)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c315 h _x3 t h5 h0 h6 _x9)
  have h9 : ¬ p 3 5 := fun t => c392 h h8 _x1 _x11 t h7 h2
  have h10 : ¬ p 3 4 := fun t => c1090 h h1 _x1 _x11 _x26 h7 t
  have h11 : ¬ p 1 4 := fun t => c756 h h1 h8 h2 _x26 _x11 t
  have h12 : ¬ p 2 3 := fun t => c396 h h8 _x1 _x11 _x26 h7 t
  have h13 : ¬ p 1 6 := fun t => c3476 h t h11 h9 h8 h6 h2 h1 _x3 _x11 _x27
  exact c2351 h h6 h13 _x24 h10 h12 h3
theorem c3478 (_x2 : p 0 2) (_x21 : p 3 6) (_x1 : ¬ p 0 1) (_x6 : p 0 6) (_x18 : ¬ p 2 7) (_x24 : ¬ p 4 6) (_x17 : p 2 6) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 1 4 := fun t => c756 h _x4 _x2 _x17 _x26 _x11 t
  have h2 : p 2 3 := Classical.byContradiction (fun t => c273 h _x3 _x1 h1 h0 _x18 t)
  have h3 : ¬ p 3 7 := fun t => c1828 h _x6 _x2 h2 t _x27 _x26
  have h4 : ¬ p 4 5 := fun t => c1524 h _x4 _x2 h2 _x21 _x26 t
  have h5 : ¬ p 0 7 := fun t => c1826 h t _x2 h2 _x21 _x26 _x27
  have h6 : p 2 4 := Classical.byContradiction (fun t => c267 h _x3 _x1 h1 t _x18 h3)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c1311 h _x3 _x1 t _x24 h0 h3)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c809 h h5 _x1 h1 h4 t _x18)
  exact c770 h _x6 _x4 h6 h8 _x11 h7
theorem c3479 (_x13 : ¬ p 1 7) (_x24 : ¬ p 4 6) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c3477 h t _x24 _x3 _x11 _x9 _x26 _x27
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 0 4 := Classical.byContradiction (fun t => c3445 h t _x3 _x11 _x9 _x26 _x27)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c3467 h t _x3 _x11 _x9 _x26 _x27)
  have h4 : ¬ p 2 7 := fun t => c3473 h t _x24 _x3 _x11 _x9 _x26 _x27
  have h5 : p 0 6 := Classical.byContradiction (fun t => c3474 h t h4 _x24 h3 h2 _x3 _x11 _x9 h1 _x26)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c1319 h _x3 h0 _x13 h1 _x24 t)
  have h7 : ¬ p 0 2 := fun t => c3478 h t h6 h0 h5 h4 _x24 h3 h2 _x3 _x11 _x26 _x27
  have h8 : p 1 6 := Classical.byContradiction (fun t => c927 h h7 h0 t _x24 h1 h4)
  have h9 : p 2 4 := Classical.byContradiction (fun t => c315 h _x3 h7 t h1 _x13 _x9)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c323 h _x3 h7 h4 h1 t _x9)
  have h11 : ¬ p 1 2 := fun t => c766 h h5 h2 h9 t _x11 _x26
  have h12 : ¬ p 2 5 := fun t => c770 h h5 h2 h9 t _x11 h8
  have h13 : ¬ p 0 7 := fun t => c1922 h t h2 h9 h3 _x26 _x27
  have h14 : ¬ p 3 5 := fun t => c2132 h _x11 h10 h9 h3 h6 t
  exact c583 h h13 _x3 h14 h12 h11 _x13
theorem c3480 (_x24 : ¬ p 4 6) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c3467 h t _x3 _x11 _x9 _x26 _x27)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c3445 h t _x3 _x11 _x9 _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 2 7 := fun t => c3473 h t _x24 _x3 _x11 _x9 _x26 _x27
  have h4 : p 0 6 := Classical.byContradiction (fun t => c3474 h t h3 _x24 h0 h1 _x3 _x11 _x9 h2 _x26)
  have h5 : ¬ p 0 1 := fun t => c3477 h t _x24 _x3 _x11 _x9 _x26 _x27
  have h6 : p 1 7 := Classical.byContradiction (fun t => c3479 h t _x24 _x3 _x11 _x9 _x26 _x27)
  have h7 : ¬ p 1 4 := fun t => c1468 h h4 h1 t h6 _x27 _x26
  have h8 : p 0 2 := Classical.byContradiction (fun t => c323 h _x3 t h3 h2 h7 _x9)
  have h9 : ¬ p 0 7 := fun t => c1022 h t h8 h0 _x26 _x11 h6
  have h10 : ¬ p 3 6 := fun t => c3478 h h8 t h5 h4 h3 _x24 h0 h1 _x3 _x11 _x26 _x27
  exact c1297 h h9 h5 _x9 h10 _x24 h2
theorem c3481 (_x13 : p 1 7) (_x1 : ¬ p 0 1) (_x6 : p 0 6) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c3480 h t _x3 _x11 _x9 _x26 _x27)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c3467 h t _x3 _x11 _x9 _x26 _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c3445 h t _x3 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 0 7 := fun t => c1478 h t h2 h0 _x26 _x11 _x13
  have h5 : ¬ p 1 4 := fun t => c1468 h _x6 h2 t _x13 _x27 _x26
  have h6 : p 2 4 := Classical.byContradiction (fun t => c329 h h4 _x3 _x9 h5 t _x18)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c273 h _x3 _x1 h5 h3 _x18 t)
  have h8 : ¬ p 1 2 := fun t => c2426 h _x13 t h6 h0 _x26 _x27
  have h9 : ¬ p 3 5 := fun t => c1598 h _x6 h2 h6 h7 t _x26
  have h10 : p 3 4 := Classical.byContradiction (fun t => c3451 h t h8 _x18 h0 h4 _x3 _x11 _x9 h3 _x26)
  have h11 : p 0 5 := Classical.byContradiction (fun t => c597 h h4 t h9 _x9 h8 _x18)
  exact c1608 h h11 h2 h10 h7 h1 _x26
theorem c3482 (_x10 : ¬ p 1 4) (_x1 : ¬ p 0 1) (_x6 : p 0 6) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c3480 h t _x3 _x11 _x9 _x26 _x27)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c3467 h t _x3 _x11 _x9 _x26 _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c3445 h t _x3 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 0 2 := Classical.byContradiction (fun t => c323 h _x3 t _x18 h3 _x10 _x9)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c273 h _x3 _x1 _x10 h3 _x18 t)
  have h6 : ¬ p 1 2 := fun t => c728 h h2 h4 t _x11 _x26 h0
  have h7 : ¬ p 3 5 := fun t => c1520 h h2 h4 h5 t _x26 h0
  have h8 : ¬ p 3 7 := fun t => c1828 h _x6 h4 h5 t _x27 _x26
  have h9 : p 3 4 := Classical.byContradiction (fun t => c251 h _x3 _x1 h6 _x18 h3 t)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c489 h t _x1 h6 _x18 h8 h7)
  exact c1608 h h10 h2 h9 h5 h1 _x26
theorem c3483 (_x1 : ¬ p 0 1) (_x6 : p 0 6) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c3467 h t _x3 _x11 _x9 _x26 _x27)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c3445 h t _x3 _x11 _x9 _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 1 7 := fun t => c3481 h t _x1 _x6 _x18 _x3 _x11 _x9 _x26 _x27
  have h4 : p 1 4 := Classical.byContradiction (fun t => c3482 h t _x1 _x6 _x18 _x3 _x11 _x9 _x26 _x27)
  have h5 : ¬ p 2 5 := fun t => c762 h _x6 h1 h4 _x11 t h0
  have h6 : ¬ p 0 2 := fun t => c756 h h1 t h0 _x26 _x11 h4
  have h7 : p 0 5 := Classical.byContradiction (fun t => c571 h t _x3 _x9 h3 _x18 h5)
  have h8 : p 2 4 := Classical.byContradiction (fun t => c315 h _x3 h6 t h2 h3 _x9)
  exact c784 h _x6 h7 _x11 h4 h8 h0
theorem c3484 (_x1 : p 0 1) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c3480 h t _x3 _x11 _x9 _x26 _x27)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c3467 h t _x3 _x11 _x9 _x26 _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c3445 h t _x3 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 1 7 := fun t => c1464 h h2 _x1 t _x27 _x26 h0
  have h5 : ¬ p 2 4 := fun t => c706 h h2 _x1 _x11 _x26 h1 t
  have h6 : ¬ p 2 5 := fun t => c700 h h2 _x1 _x11 t h1 h0
  have h7 : p 0 2 := Classical.byContradiction (fun t => c315 h _x3 t h5 h3 h4 _x9)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c571 h t _x3 _x9 h4 _x18 h6)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c2229 h h4 _x9 t h6 h5 h3)
  have h10 : ¬ p 4 5 := fun t => c704 h h7 _x1 _x11 t h0 h1
  have h11 : ¬ p 3 4 := fun t => c1554 h h8 h7 h1 h0 t h9
  exact c2225 h h4 _x9 h11 h10 h6 _x18
theorem c3485 (_x13 : ¬ p 1 7) (_x2 : ¬ p 0 2) (_x14 : ¬ p 2 3) (_x19 : p 3 4) (_x5 : p 0 5) (_x6 : ¬ p 0 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c639 h _x6 _x2 _x18 _x13 _x9 t)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c651 h _x6 _x3 _x14 _x18 _x13 t)
  exact c1156 h _x5 _x4 _x19 h0 h1 _x11
theorem c3486 (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c3484 h t _x18 _x3 _x11 _x9 _x26 _x27
  have h1 : ¬ p 0 6 := fun t => c3483 h h0 t _x18 _x3 _x11 _x9 _x26 _x27
  have h2 : p 4 6 := Classical.byContradiction (fun t => c3480 h t _x3 _x11 _x9 _x26 _x27)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c3467 h t _x3 _x11 _x9 _x26 _x27)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c3445 h t _x3 _x11 _x9 _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 1 2 := fun t => c780 h _x5 h4 h2 h3 t _x11
  have h7 : p 3 4 := Classical.byContradiction (fun t => c251 h _x3 h0 h6 _x18 h5 t)
  have h8 : ¬ p 2 3 := fun t => c1608 h _x5 h4 h7 t h3 _x26
  have h9 : p 1 4 := Classical.byContradiction (fun t => c273 h _x3 h0 t h5 _x18 h8)
  have h10 : ¬ p 0 2 := fun t => c756 h h4 t h3 _x26 _x11 h9
  have h11 : p 1 7 := Classical.byContradiction (fun t => c3485 h t h10 h8 h7 _x5 h1 _x18 h4 _x3 _x11 _x9)
  have h12 : ¬ p 0 7 := fun t => c1478 h t h4 h2 _x26 _x11 h11
  have h13 : ¬ p 2 4 := fun t => c2450 h h11 h9 t h3 _x26 _x27
  exact c325 h h12 _x3 _x9 h6 h13 h5
theorem c3487 (_x13 : p 1 7) (_x23 : p 4 5) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c3480 h t _x3 _x11 _x9 _x26 _x27)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c3467 h t _x3 _x11 _x9 _x26 _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c3445 h t _x3 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 0 7 := fun t => c1478 h t h2 h0 _x26 _x11 _x13
  have h5 : ¬ p 2 4 := fun t => c2450 h _x13 _x10 t h1 _x26 _x27
  have h6 : ¬ p 1 2 := fun t => c2434 h _x13 t h1 h0 _x23 _x27
  exact c325 h h4 _x3 _x9 h6 h5 h3
theorem c3488 (_x2 : ¬ p 0 2) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 5 := fun t => c3486 h t _x18 _x3 _x11 _x9 _x26 _x27
  have h1 : ¬ p 0 1 := fun t => c3484 h t _x18 _x3 _x11 _x9 _x26 _x27
  have h2 : ¬ p 0 6 := fun t => c3483 h h1 t _x18 _x3 _x11 _x9 _x26 _x27
  have h3 : p 2 6 := Classical.byContradiction (fun t => c3467 h t _x3 _x11 _x9 _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : p 1 4 := Classical.byContradiction (fun t => c323 h _x3 _x2 _x18 h4 t _x9)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c259 h _x2 h1 _x9 t h4 _x18)
  have h7 : ¬ p 2 3 := fun t => c2136 h _x11 h5 h6 t h3 _x26
  have h8 : p 4 5 := Classical.byContradiction (fun t => c1689 h h0 _x3 h7 _x18 h4 t)
  have h9 : ¬ p 1 7 := fun t => c3487 h t h8 h5 _x3 _x11 _x9 _x26 _x27
  have h10 : p 3 6 := Classical.byContradiction (fun t => c639 h h2 _x2 _x18 h9 _x9 t)
  have h11 : p 2 4 := Classical.byContradiction (fun t => c285 h _x3 h1 h9 h4 t h7)
  have h12 : p 3 5 := Classical.byContradiction (fun t => c557 h h0 _x2 _x18 h9 _x9 t)
  exact c2132 h _x11 h5 h11 h3 h10 h12
theorem c3489 (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c3480 h t _x3 _x11 _x9 _x26 _x27)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c3467 h t _x3 _x11 _x9 _x26 _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c3445 h t _x3 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 0 1 := fun t => c3484 h t _x18 _x3 _x11 _x9 _x26 _x27
  have h5 : ¬ p 0 5 := fun t => c3486 h t _x18 _x3 _x11 _x9 _x26 _x27
  have h6 : p 0 2 := Classical.byContradiction (fun t => c3488 h t _x18 _x3 _x11 _x9 _x26 _x27)
  have h7 : ¬ p 1 4 := fun t => c756 h h2 h6 h1 _x26 _x11 t
  have h8 : ¬ p 1 2 := fun t => c728 h h2 h6 t _x11 _x26 h0
  have h9 : p 2 3 := Classical.byContradiction (fun t => c273 h _x3 h4 h7 h3 _x18 t)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c813 h h5 h4 h7 h3 _x18 t)
  have h11 : p 3 4 := Classical.byContradiction (fun t => c251 h _x3 h4 h8 _x18 h3 t)
  have h12 : ¬ p 3 5 := fun t => c1520 h h2 h6 h9 t _x26 h0
  have h13 : ¬ p 3 7 := fun t => c2626 h h1 h10 _x27 t h11 h0
  exact c489 h h5 h4 h8 _x18 h13 h12
theorem c3490 (_x20 : ¬ p 3 5) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x4 : p 0 4) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c53 h _x5 _x2 t _x10 _x19 _x20)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c69 h _x5 _x2 t _x10 _x9 _x20)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1289 h t _x5 _x20 _x9 _x10 _x25)
  exact c886 h h2 _x4 h1 h0 _x11 _x27
theorem c3491 (_x15 : p 2 4) (_x20 : p 3 5) (_x18 : p 2 7) (_x24 : p 4 6) (_x17 : p 2 6) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 4 := fun t => c2460 h _x11 t _x24 _x17 _x18 _x27
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : ¬ p 1 6 := fun t => c2482 h t _x11 _x27 _x18 _x15 _x24
  have h3 : ¬ p 0 7 := fun t => c1922 h t _x4 _x15 _x17 _x26 _x27
  have h4 : ¬ p 3 6 := fun t => c2602 h _x18 _x15 _x24 t _x20 _x27
  exact c1329 h h3 _x3 h4 h2 h0 h1
theorem c3492 (_x14 : p 2 3) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c3480 h t _x3 _x11 _x9 _x26 _x27)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c3467 h t _x3 _x11 _x9 _x26 _x27)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c3489 h t _x3 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 1 4 := fun t => c2460 h _x11 t h0 h1 h2 _x27
  have h4 : p 0 4 := Classical.byContradiction (fun t => c3445 h t _x3 _x11 _x9 _x26 _x27)
  have h5 : ¬ p 0 5 := fun t => c1932 h t h4 h0 h1 h2 _x27
  have h6 : ¬ p 0 2 := fun t => c1920 h h4 t h2 _x27 _x26 h0
  have h7 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h8 : ¬ p 3 4 := fun t => c2570 h h2 _x14 t h0 _x26 _x27
  have h9 : p 3 5 := Classical.byContradiction (fun t => c3490 h t h8 h3 h5 h6 h4 _x11 _x9 h7 _x27)
  have h10 : ¬ p 2 4 := fun t => c3491 h t h9 h2 h0 h1 h4 _x3 _x11 _x26 _x27
  have h11 : p 1 7 := Classical.byContradiction (fun t => c315 h _x3 h6 h10 h7 t _x9)
  have h12 : ¬ p 3 7 := fun t => c2406 h h11 _x11 _x26 h1 _x14 t
  have h13 : ¬ p 0 1 := fun t => c1464 h h4 t h11 _x27 _x26 h0
  exact c263 h h6 h13 _x9 h12 h7 h10
theorem c3493 (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 0 4 := Classical.byContradiction (fun t => c3445 h t _x3 _x11 _x9 _x26 _x27)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c3467 h t _x3 _x11 _x9 _x26 _x27)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c3480 h t _x3 _x11 _x9 _x26 _x27)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c3489 h t _x3 _x11 _x9 _x26 _x27)
  have h5 : ¬ p 0 2 := fun t => c1920 h h1 t h4 _x27 _x26 h3
  have h6 : ¬ p 0 5 := fun t => c1932 h t h1 h3 h2 h4 _x27
  have h7 : ¬ p 1 4 := fun t => c2460 h _x11 t h3 h2 h4 _x27
  have h8 : ¬ p 2 3 := fun t => c3492 h t _x3 _x11 _x9 _x26 _x27
  have h9 : p 4 5 := Classical.byContradiction (fun t => c61 h h6 h5 h8 _x9 h7 t)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c301 h t h5 h8 _x9 h7 h0)
  exact c1926 h h10 h1 h9 _x26 h2 h4
theorem c3494 (_x14 : ¬ p 2 3) (_x4 : p 0 4) (_x10 : ¬ p 1 4) (_x2 : ¬ p 0 2) (_x5 : ¬ p 0 5) (_x18 : p 2 7) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c61 h _x5 _x2 _x14 _x9 _x10 t)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c301 h t _x2 _x14 _x9 _x10 _x25)
  exact c1926 h h1 _x4 h0 _x26 _x17 _x18
theorem c3495 (_x24 : p 4 6) (_x1 : ¬ p 0 1) (_x23 : ¬ p 4 5) (_x14 : p 2 3) (_x4 : p 0 4) (_x2 : ¬ p 0 2) (_x18 : p 2 7) (_x3 : p 0 3) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 5 := fun t => c1568 h _x4 _x3 _x14 t _x26 _x24
  have h1 : ¬ p 3 4 := fun t => c2570 h _x18 _x14 t _x24 _x26 _x27
  exact c19 h _x2 _x1 _x9 h1 _x23 h0
theorem c3496 (_x4 : p 0 4) (_x10 : ¬ p 1 4) (_x2 : ¬ p 0 2) (_x5 : ¬ p 0 5) (_x18 : p 2 7) (_x17 : p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 2 3 := Classical.byContradiction (fun t => c3494 h t _x4 _x10 _x2 _x5 _x18 _x17 _x9 h1 _x26)
  have h3 : ¬ p 4 5 := fun t => c1572 h _x4 h0 h2 _x17 _x26 t
  have h4 : ¬ p 0 1 := fun t => c394 h h0 t _x11 _x26 _x17 h2
  have h5 : ¬ p 0 7 := fun t => c1850 h t h0 h2 _x17 _x26 _x27
  have h6 : ¬ p 0 6 := fun t => c1852 h t h0 h2 _x18 _x27 _x26
  have h7 : ¬ p 4 6 := fun t => c3495 h t h4 h3 h2 _x4 _x2 _x18 h0 _x9 _x26 _x27
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1065 h _x5 h4 _x9 t h7 h3)
  have h9 : p 3 7 := Classical.byContradiction (fun t => c1185 h _x5 h4 _x9 t h1 h3)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c1289 h h5 _x5 t _x9 _x10 h1)
  have h11 : ¬ p 1 7 := fun t => c2408 h t _x11 _x26 h8 h2 _x18
  have h12 : ¬ p 1 2 := fun t => c2372 h _x11 t _x18 h9 h8 _x26
  have h13 : ¬ p 2 4 := fun t => c1588 h _x4 h0 h10 _x26 _x17 t
  exact c983 h h5 h6 h7 h13 h12 h11
theorem c3497 (_x14 : p 2 3) (_x10 : ¬ p 1 4) (_x2 : ¬ p 0 2) (_x5 : ¬ p 0 5) (_x18 : p 2 7) (_x17 : p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c3496 h t _x10 _x2 _x5 _x18 _x17 _x11 _x9 _x26 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 0 7 := fun t => c1850 h t h1 _x14 _x17 _x26 _x27
  have h4 : ¬ p 0 6 := fun t => c1852 h t h1 _x14 _x18 _x27 _x26
  have h5 : p 3 6 := Classical.byContradiction (fun t => c1361 h h3 h4 t _x9 _x10 h2)
  have h6 : ¬ p 1 7 := fun t => c2408 h t _x11 _x26 h5 _x14 _x18
  have h7 : ¬ p 1 6 := fun t => c2410 h t _x11 _x27 _x18 _x14 h5
  have h8 : p 4 5 := Classical.byContradiction (fun t => c1491 h h4 _x5 t h2 h6 h7)
  have h9 : p 2 4 := Classical.byContradiction (fun t => c943 h h4 _x2 t h2 h6 h7)
  have h10 : p 3 7 := Classical.byContradiction (fun t => c1355 h h4 h0 h2 t _x9 h7)
  exact c2600 h _x17 h9 h8 _x27 h10 h5
theorem c3498 (_x10 : ¬ p 1 4) (_x2 : ¬ p 0 2) (_x5 : ¬ p 0 5) (_x18 : p 2 7) (_x17 : p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : ¬ p 0 4 := fun t => c3496 h t _x10 _x2 _x5 _x18 _x17 _x11 _x9 _x26 _x27
  have h3 : ¬ p 2 3 := fun t => c3497 h t _x10 _x2 _x5 _x18 _x17 _x11 _x9 _x26 _x27
  have h4 : p 1 7 := Classical.byContradiction (fun t => c303 h h2 _x2 h3 _x9 t h1)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c61 h _x5 _x2 h3 _x9 _x10 t)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c111 h _x5 h2 _x10 _x9 h3 t)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c301 h t _x2 h3 _x9 _x10 h1)
  have h8 : ¬ p 4 6 := fun t => c2474 h h4 _x11 h5 t _x17 _x18
  have h9 : ¬ p 0 6 := fun t => c1052 h h7 t _x17 h6 _x11 h4
  have h10 : ¬ p 3 5 := fun t => c1854 h h7 h0 t _x26 _x17 _x18
  exact c1169 h h9 _x5 h10 _x9 _x10 h8
theorem c3499 (_x14 : ¬ p 2 3) (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x10 : p 1 4) (_x2 : ¬ p 0 2) (_x5 : ¬ p 0 5) (_x18 : p 2 7) (_x17 : p 2 6) (_x3 : p 0 3) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 1 7 := Classical.byContradiction (fun t => c303 h _x4 _x2 _x14 _x9 t h0)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c183 h _x4 _x2 _x14 _x9 t _x24)
  have h3 : ¬ p 2 4 := fun t => c2450 h h1 _x10 t _x17 _x26 _x27
  have h4 : ¬ p 4 5 := fun t => c2454 h h1 _x10 t _x26 _x17 _x18
  have h5 : p 0 1 := Classical.byContradiction (fun t => c13 h _x5 t _x9 _x14 h3 h4)
  have h6 : p 3 7 := Classical.byContradiction (fun t => c1641 h _x5 _x2 _x14 t h0 h4)
  exact c1384 h _x3 h5 h2 _x26 _x27 h6
theorem c3500 (_x14 : p 2 3) (_x10 : p 1 4) (_x18 : p 2 7) (_x17 : p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c2460 h _x11 _x10 t _x17 _x18 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 3 4 := fun t => c2136 h _x11 _x10 t _x14 _x17 _x26
  have h4 : ¬ p 0 1 := fun t => c394 h h1 t _x11 _x26 _x17 _x14
  have h5 : ¬ p 0 7 := fun t => c1850 h t h1 _x14 _x17 _x26 _x27
  have h6 : ¬ p 0 6 := fun t => c1852 h t h1 _x14 _x18 _x27 _x26
  have h7 : p 1 6 := Classical.byContradiction (fun t => c1357 h h5 h6 t _x9 h3 h2)
  have h8 : p 3 7 := Classical.byContradiction (fun t => c1299 h h6 h4 _x9 t h2 h0)
  exact c2412 h h7 _x11 _x27 h8 _x14 _x17
theorem c3501 (_x2 : ¬ p 0 2) (_x5 : ¬ p 0 5) (_x18 : p 2 7) (_x17 : p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 1 4 := Classical.byContradiction (fun t => c3498 h t _x2 _x5 _x18 _x17 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 4 6 := fun t => c2460 h _x11 h2 t _x17 _x18 _x27
  have h4 : ¬ p 2 3 := fun t => c3500 h t h2 _x18 _x17 _x11 _x9 _x26 _x27
  have h5 : p 0 4 := Classical.byContradiction (fun t => c3499 h h4 t h3 h2 _x2 _x5 _x18 _x17 h0 _x9 _x26 _x27)
  have h6 : ¬ p 3 6 := fun t => c1140 h h5 h0 t _x26 _x11 h2
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1753 h t _x2 h4 h6 h3 h1)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c1521 h _x5 _x2 h4 h6 h3 t)
  exact c1926 h h7 h5 h8 _x26 _x17 _x18
theorem c3502 (_x7 : p 0 7) (_x14 : ¬ p 2 3) (_x10 : p 1 4) (_x21 : ¬ p 3 6) (_x2 : p 0 2) (_x17 : p 2 6) (_x11 : p 1 5) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 1 6 := fun t => c1018 h _x7 _x2 _x17 t _x11 _x27
  have h2 : ¬ p 1 7 := fun t => c1022 h _x7 _x2 _x17 _x26 _x11 t
  have h3 : ¬ p 2 4 := fun t => c854 h _x7 _x2 t _x10 _x11 _x27
  exact c2345 h h2 h1 _x21 _x14 h3 h0
theorem c3503 (_x10 : p 1 4) (_x5 : ¬ p 0 5) (_x18 : p 2 7) (_x17 : p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c3501 h t _x5 _x18 _x17 _x11 _x9 _x26 _x27)
  have h2 : ¬ p 3 6 := fun t => c1848 h h0 h1 _x18 _x27 _x26 t
  have h3 : ¬ p 3 7 := fun t => c1840 h h0 h1 _x17 _x26 _x27 t
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 0 4 := fun t => c876 h t h1 _x18 _x27 _x11 _x10
  have h6 : ¬ p 4 6 := fun t => c2460 h _x11 _x10 t _x17 _x18 _x27
  have h7 : ¬ p 2 3 := fun t => c3500 h t _x10 _x18 _x17 _x11 _x9 _x26 _x27
  have h8 : p 2 5 := Classical.byContradiction (fun t => c1739 h _x5 h5 h4 h3 h7 t)
  have h9 : ¬ p 0 7 := fun t => c3502 h t h7 _x10 h2 h1 _x17 _x11 _x26 _x27
  have h10 : p 0 1 := Classical.byContradiction (fun t => c1297 h h9 t _x9 h2 h6 h4)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c2013 h h9 _x5 t h2 h6 h4)
  have h12 : p 1 6 := Classical.byContradiction (fun t => c1349 h h9 h5 h6 t _x9 h3)
  exact c400 h h0 h10 h12 _x17 h8 h11
theorem c3504 (_x7 : ¬ p 0 7) (_x10 : ¬ p 1 4) (_x21 : ¬ p 3 6) (_x5 : ¬ p 0 5) (_x18 : p 2 7) (_x17 : p 2 6) (_x3 : p 0 3) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c1361 h _x7 t _x21 _x9 _x10 _x25)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c1289 h _x7 _x5 t _x9 _x10 _x25)
  exact c1856 h h0 _x3 h1 _x27 _x18 _x17
theorem c3505 (_x5 : ¬ p 0 5) (_x18 : p 2 7) (_x17 : p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 0 2 := Classical.byContradiction (fun t => c3501 h t _x5 _x18 _x17 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 3 7 := fun t => c1840 h h0 h2 _x17 _x26 _x27 t
  have h4 : ¬ p 3 6 := fun t => c1848 h h0 h2 _x18 _x27 _x26 t
  have h5 : ¬ p 1 4 := fun t => c3503 h t _x5 _x18 _x17 _x11 _x9 _x26 _x27
  have h6 : p 0 7 := Classical.byContradiction (fun t => c3504 h t h5 h4 _x5 _x18 _x17 h0 _x9 h1 _x27)
  have h7 : ¬ p 0 1 := fun t => c990 h h6 t _x11 _x26 _x17 _x18
  have h8 : ¬ p 3 5 := fun t => c1854 h h6 h0 t _x26 _x17 _x18
  exact c1197 h _x5 h7 h5 h1 h3 h8
theorem c3506 (_x7 : p 0 7) (_x10 : ¬ p 1 4) (_x2 : p 0 2) (_x21 : ¬ p 3 6) (_x22 : ¬ p 3 7) (_x18 : p 2 7) (_x17 : p 2 6) (_x3 : p 0 3) (_x11 : p 1 5) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 2 3 := fun t => c1850 h _x7 _x3 t _x17 _x26 _x27
  have h2 : ¬ p 1 6 := fun t => c1018 h _x7 _x2 _x17 t _x11 _x27
  have h3 : ¬ p 0 1 := fun t => c990 h _x7 t _x11 _x26 _x17 _x18
  have h4 : ¬ p 1 7 := fun t => c1022 h _x7 _x2 _x17 _x26 _x11 t
  have h5 : ¬ p 3 5 := fun t => c1854 h _x7 _x3 t _x26 _x17 _x18
  have h6 : p 0 6 := Classical.byContradiction (fun t => c1303 h t h3 _x10 h0 _x22 _x21)
  have h7 : p 2 4 := Classical.byContradiction (fun t => c2345 h h4 h2 _x21 h1 t h0)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c2559 h h4 h2 _x21 h5 t h0)
  exact c1968 h _x7 h6 _x26 h8 h7 _x18
theorem c3507 (_x10 : ¬ p 1 4) (_x2 : p 0 2) (_x18 : p 2 7) (_x17 : p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h1 : p 0 5 := Classical.byContradiction (fun t => c3505 h t _x18 _x17 _x11 _x9 _x26 _x27)
  have h2 : ¬ p 3 6 := fun t => c1860 h h1 h0 t _x17 _x18 _x27
  have h3 : ¬ p 3 7 := fun t => c1866 h h1 h0 t _x18 _x17 _x26
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 0 7 := fun t => c3506 h t _x10 _x2 h2 h3 _x18 _x17 h0 _x11 _x26 _x27
  have h6 : p 0 6 := Classical.byContradiction (fun t => c1361 h h5 t h2 _x9 _x10 h4)
  have h7 : ¬ p 3 5 := fun t => c1856 h h6 h0 t _x27 _x18 _x17
  have h8 : ¬ p 0 1 := fun t => c992 h h6 t _x11 _x27 _x18 _x17
  have h9 : ¬ p 1 7 := fun t => c1024 h h6 _x2 _x18 t _x11 _x26
  have h10 : ¬ p 1 6 := fun t => c1028 h h6 _x2 _x18 _x27 _x11 t
  have h11 : p 4 5 := Classical.byContradiction (fun t => c2559 h h9 h10 h2 h7 t h4)
  have h12 : p 4 6 := Classical.byContradiction (fun t => c1297 h h5 h8 _x9 h2 t h4)
  exact c1918 h h6 _x2 _x18 _x27 h11 h12
theorem c3508 (_x2 : p 0 2) (_x18 : p 2 7) (_x17 : p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h1 : p 0 5 := Classical.byContradiction (fun t => c3505 h t _x18 _x17 _x11 _x9 _x26 _x27)
  have h2 : ¬ p 3 6 := fun t => c1860 h h1 h0 t _x17 _x18 _x27
  have h3 : ¬ p 3 7 := fun t => c1866 h h1 h0 t _x18 _x17 _x26
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : p 1 4 := Classical.byContradiction (fun t => c3507 h t _x2 _x18 _x17 _x11 _x9 _x26 _x27)
  have h6 : ¬ p 0 4 := fun t => c876 h t _x2 _x18 _x27 _x11 h5
  have h7 : ¬ p 4 6 := fun t => c2460 h _x11 h5 t _x17 _x18 _x27
  have h8 : ¬ p 2 3 := fun t => c3500 h t h5 _x18 _x17 _x11 _x9 _x26 _x27
  have h9 : ¬ p 0 7 := fun t => c3502 h t h8 h5 h2 _x2 _x17 _x11 _x26 _x27
  have h10 : p 1 6 := Classical.byContradiction (fun t => c1349 h h9 h6 h7 t _x9 h3)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c1297 h h9 t _x9 h2 h7 h4)
  exact c1000 h _x2 h11 h10 _x26 _x27 _x18
theorem c3509 (_x10 : p 1 4) (_x18 : p 2 7) (_x17 : p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c3508 h t _x18 _x17 _x11 _x9 _x26 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c3505 h t _x18 _x17 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 3 7 := fun t => c1866 h h2 h1 t _x18 _x17 _x26
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 4 6 := fun t => c2460 h _x11 _x10 t _x17 _x18 _x27
  have h6 : ¬ p 2 3 := fun t => c3500 h t _x10 _x18 _x17 _x11 _x9 _x26 _x27
  have h7 : p 0 6 := Classical.byContradiction (fun t => c1755 h t h0 h6 h3 h4 h5)
  have h8 : ¬ p 3 4 := fun t => c1118 h h7 h1 t _x10 _x11 _x26
  have h9 : ¬ p 0 1 := fun t => c992 h h7 t _x11 _x27 _x18 _x17
  have h10 : ¬ p 1 7 := fun t => c1032 h h7 h2 _x11 t _x18 _x17
  exact c287 h h0 h9 h10 h4 h8 h6
theorem c3510 (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 4) (_x2 : ¬ p 0 2) (_x21 : ¬ p 3 6) (_x22 : ¬ p 3 7) (_x18 : p 2 7) (_x3 : p 0 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 2 3 := Classical.byContradiction (fun t => c275 h _x2 _x1 _x10 h0 _x22 t)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c1303 h t _x1 _x10 h0 _x22 _x21)
  exact c1852 h h2 _x3 h1 _x18 _x27 _x26
theorem c3511 (_x18 : p 2 7) (_x17 : p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 0 5 := Classical.byContradiction (fun t => c3505 h t _x18 _x17 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 3 7 := fun t => c1866 h h2 h0 t _x18 _x17 _x26
  have h4 : ¬ p 3 6 := fun t => c1860 h h2 h0 t _x17 _x18 _x27
  have h5 : ¬ p 0 2 := fun t => c3508 h t _x18 _x17 _x11 _x9 _x26 _x27
  have h6 : ¬ p 1 4 := fun t => c3509 h t _x18 _x17 _x11 _x9 _x26 _x27
  have h7 : p 0 1 := Classical.byContradiction (fun t => c3510 h t h6 h5 h4 h3 _x18 h0 _x26 _x27)
  have h8 : ¬ p 2 3 := fun t => c514 h h0 h7 _x11 _x27 _x18 t
  have h9 : ¬ p 0 7 := fun t => c990 h t h7 _x11 _x26 _x17 _x18
  exact c301 h h9 h5 h8 _x9 h6 h1
theorem c3512 (_x21 : ¬ p 3 6) (_x8 : ¬ p 1 2) (_x7 : p 0 7) (_x14 : ¬ p 2 3) (_x4 : p 0 4) (_x10 : ¬ p 1 4) (_x18 : ¬ p 2 7) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c2303 h _x9 _x8 _x18 _x25 t _x21)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c2337 h t _x10 _x25 _x18 _x14 _x21)
  exact c1474 h _x7 _x4 h0 h1 _x11 _x27
theorem c3513 (_x1 : p 0 1) (_x4 : p 0 4) (_x10 : ¬ p 1 4) (_x2 : ¬ p 0 2) (_x17 : p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c3511 h t _x17 _x11 _x9 _x26 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 2 3 := fun t => c394 h h1 _x1 _x11 _x26 _x17 t
  have h4 : p 0 7 := Classical.byContradiction (fun t => c301 h t _x2 h3 _x9 _x10 h2)
  have h5 : ¬ p 1 2 := fun t => c986 h h4 _x1 t _x17 _x26 _x27
  have h6 : p 3 6 := Classical.byContradiction (fun t => c3512 h t h5 h4 h3 _x4 _x10 h0 _x11 _x9 h2 _x27)
  have h7 : ¬ p 1 6 := fun t => c1402 h h4 h1 h6 t _x11 _x27
  have h8 : ¬ p 1 7 := fun t => c1406 h h4 h1 h6 _x26 _x11 t
  have h9 : ¬ p 2 5 := fun t => c388 h h1 _x1 _x11 t _x17 h6
  have h10 : p 4 6 := Classical.byContradiction (fun t => c2307 h h7 _x9 h3 h0 h2 t)
  have h11 : p 4 5 := Classical.byContradiction (fun t => c2213 h h8 _x9 h3 h9 t h2)
  exact c1088 h h1 _x1 _x11 h11 h10 h6
theorem c3514 (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x2 : ¬ p 0 2) (_x17 : p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c3511 h t _x17 _x11 _x9 _x26 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 0 4 := Classical.byContradiction (fun t => c321 h t _x2 h0 _x22 _x9 _x10)
  have h4 : ¬ p 0 1 := fun t => c3513 h t h3 _x10 _x2 _x17 _x11 _x9 _x26 _x27
  have h5 : p 3 4 := Classical.byContradiction (fun t => c259 h _x2 h4 _x9 t h2 h0)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c275 h _x2 h4 _x10 h2 _x22 t)
  have h7 : p 2 4 := Classical.byContradiction (fun t => c263 h _x2 h4 _x9 _x22 h2 t)
  have h8 : ¬ p 0 7 := fun t => c1850 h t h1 h6 _x17 _x26 _x27
  have h9 : ¬ p 0 5 := fun t => c1608 h t h3 h5 h6 _x17 _x26
  have h10 : ¬ p 3 5 := fun t => c1588 h h3 h1 t _x26 _x17 h7
  exact c1289 h h8 h9 h10 _x9 _x10 h2
theorem c3515 (_x14 : p 2 3) (_x19 : p 3 4) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x18 : ¬ p 2 7) (_x17 : p 2 6) (_x3 : p 0 3) (_x11 : p 1 5) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c2596 h _x17 t _x19 _x22 _x27 _x26
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : ¬ p 0 7 := fun t => c1850 h t _x3 _x14 _x17 _x26 _x27
  have h3 : ¬ p 1 6 := fun t => c2412 h t _x11 _x27 _x22 _x14 _x17
  have h4 : ¬ p 1 7 := fun t => c2406 h t _x11 _x26 _x17 _x14 _x22
  have h5 : p 0 6 := Classical.byContradiction (fun t => c975 h h2 t h3 _x10 h0 _x18)
  have h6 : ¬ p 2 5 := fun t => c1868 h h5 _x3 _x22 _x27 t _x17
  have h7 : ¬ p 1 2 := fun t => c454 h h5 _x3 _x14 t _x11 _x26
  have h8 : ¬ p 0 4 := fun t => c1996 h h5 t _x19 _x22 _x27 _x26
  have h9 : ¬ p 0 5 := fun t => c1884 h h5 t _x27 _x22 _x14 _x17
  exact c897 h h9 h8 h1 h4 h7 h6
theorem c3516 (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 4) (_x2 : ¬ p 0 2) (_x17 : p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c3514 h t _x10 _x2 _x17 _x11 _x9 _x26 _x27)
  have h1 : ¬ p 2 7 := fun t => c3511 h t _x17 _x11 _x9 _x26 _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 3 4 := Classical.byContradiction (fun t => c259 h _x2 _x1 _x9 t h3 h1)
  have h5 : ¬ p 2 3 := fun t => c3515 h t h4 h0 _x10 h1 _x17 h2 _x11 _x26 _x27
  have h6 : p 0 4 := Classical.byContradiction (fun t => c255 h t _x1 _x9 h5 h1 h3)
  have h7 : ¬ p 4 6 := fun t => c1992 h h6 h2 h0 _x27 _x26 t
  have h8 : ¬ p 0 6 := fun t => c1996 h t h6 h4 h0 _x27 _x26
  exact c181 h h8 _x2 h5 _x9 _x10 h7
theorem c3517 (_x10 : ¬ p 1 4) (_x2 : ¬ p 0 2) (_x17 : p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c3511 h t _x17 _x11 _x9 _x26 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 3 7 := Classical.byContradiction (fun t => c3514 h t _x10 _x2 _x17 _x11 _x9 _x26 _x27)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c3516 h t _x10 _x2 _x17 _x11 _x9 _x26 _x27)
  have h5 : ¬ p 1 6 := fun t => c1384 h h1 h4 t _x26 _x27 h3
  have h6 : ¬ p 2 3 := fun t => c394 h h1 h4 _x11 _x26 _x17 t
  have h7 : ¬ p 0 4 := fun t => c3513 h h4 t _x10 _x2 _x17 _x11 _x9 _x26 _x27
  have h8 : p 0 6 := Classical.byContradiction (fun t => c955 h t _x2 h0 h2 _x10 h5)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c303 h h7 _x2 h6 _x9 t h2)
  exact c1408 h h8 h1 h3 h9 _x11 _x26
theorem c3518 (_x1 : p 0 1) (_x22 : p 3 7) (_x10 : p 1 4) (_x17 : p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h1 : ¬ p 0 4 := fun t => c1260 h t h0 _x22 _x27 _x11 _x10
  have h2 : ¬ p 2 7 := fun t => c3511 h t _x17 _x11 _x9 _x26 _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 1 6 := fun t => c1384 h h0 _x1 t _x26 _x27 _x22
  have h5 : ¬ p 2 3 := fun t => c394 h h0 _x1 _x11 _x26 _x17 t
  have h6 : ¬ p 4 5 := fun t => c1196 h h0 _x1 _x10 t _x27 _x22
  have h7 : p 4 6 := Classical.byContradiction (fun t => c2307 h h4 _x9 h5 h2 h3 t)
  have h8 : ¬ p 3 5 := fun t => c1080 h h0 _x1 _x10 h7 _x26 t
  have h9 : ¬ p 0 7 := fun t => c1442 h t _x1 _x10 h7 _x26 _x27
  exact c1735 h h9 h1 h6 h8 h5 h2
theorem c3519 (_x22 : p 3 7) (_x2 : ¬ p 0 2) (_x17 : p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c3517 h t _x2 _x17 _x11 _x9 _x26 _x27)
  have h1 : ¬ p 2 7 := fun t => c3511 h t _x17 _x11 _x9 _x26 _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 0 4 := fun t => c1260 h t h2 _x22 _x27 _x11 h0
  have h5 : ¬ p 0 1 := fun t => c3518 h t _x22 h0 _x17 _x11 _x9 _x26 _x27
  have h6 : p 3 4 := Classical.byContradiction (fun t => c259 h _x2 h5 _x9 t h3 h1)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c255 h h4 h5 _x9 t h1 h3)
  exact c2136 h _x11 h0 h6 h7 _x17 _x26
theorem c3520 (_x1 : ¬ p 0 1) (_x2 : ¬ p 0 2) (_x17 : p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c3519 h t _x2 _x17 _x11 _x9 _x26 _x27
  have h1 : p 1 4 := Classical.byContradiction (fun t => c3517 h t _x2 _x17 _x11 _x9 _x26 _x27)
  have h2 : ¬ p 2 7 := fun t => c3511 h t _x17 _x11 _x9 _x26 _x27
  have h3 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : p 3 4 := Classical.byContradiction (fun t => c259 h _x2 _x1 _x9 t h4 h2)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c263 h _x2 _x1 _x9 h0 h4 t)
  have h7 : ¬ p 0 6 := fun t => c1118 h t h3 h5 h1 _x11 _x26
  have h8 : ¬ p 2 3 := fun t => c2136 h _x11 h1 h5 t _x17 _x26
  have h9 : ¬ p 1 7 := fun t => c2450 h t h1 h6 _x17 _x26 _x27
  have h10 : ¬ p 0 5 := fun t => c1576 h t h3 h5 h6 _x17 _x26
  have h11 : p 4 6 := Classical.byContradiction (fun t => c1299 h h7 _x1 _x9 h0 h4 t)
  have h12 : p 1 6 := Classical.byContradiction (fun t => c643 h h7 _x2 h2 h0 _x9 t)
  have h13 : p 0 4 := Classical.byContradiction (fun t => c255 h t _x1 _x9 h8 h2 h4)
  have h14 : p 3 5 := Classical.byContradiction (fun t => c557 h h10 _x2 h2 h9 _x9 t)
  exact c1128 h h13 h3 h14 _x11 h12 h11
theorem c3521 (_x4 : p 0 4) (_x2 : ¬ p 0 2) (_x17 : p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c3520 h t _x2 _x17 _x11 _x9 _x26 _x27)
  have h2 : ¬ p 2 3 := fun t => c394 h h0 h1 _x11 _x26 _x17 t
  have h3 : ¬ p 3 7 := fun t => c3519 h t _x2 _x17 _x11 _x9 _x26 _x27
  have h4 : p 1 4 := Classical.byContradiction (fun t => c3517 h t _x2 _x17 _x11 _x9 _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 3 6 := fun t => c1140 h _x4 h0 t _x26 _x11 h4
  have h7 : ¬ p 2 4 := fun t => c706 h _x4 h1 _x11 _x26 _x17 t
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1759 h t _x2 h7 h5 h3 h6)
  have h9 : ¬ p 2 5 := fun t => c762 h h8 _x4 h4 _x11 t _x17
  have h10 : ¬ p 1 7 := fun t => c1468 h h8 _x4 h4 t _x27 _x26
  have h11 : p 3 5 := Classical.byContradiction (fun t => c2229 h h10 _x9 t h9 h7 h5)
  have h12 : p 1 6 := Classical.byContradiction (fun t => c2345 h h10 t h6 h2 h7 h5)
  exact c1132 h _x4 h0 h11 _x26 h12 h4
theorem c3522 (_x2 : ¬ p 0 2) (_x17 : p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c3511 h t _x17 _x11 _x9 _x26 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 1 4 := Classical.byContradiction (fun t => c3517 h t _x2 _x17 _x11 _x9 _x26 _x27)
  have h4 : ¬ p 3 7 := fun t => c3519 h t _x2 _x17 _x11 _x9 _x26 _x27
  have h5 : p 0 1 := Classical.byContradiction (fun t => c3520 h t _x2 _x17 _x11 _x9 _x26 _x27)
  have h6 : ¬ p 2 3 := fun t => c394 h h1 h5 _x11 _x26 _x17 t
  have h7 : ¬ p 0 4 := fun t => c3521 h t _x2 _x17 _x11 _x9 _x26 _x27
  have h8 : p 1 2 := Classical.byContradiction (fun t => c291 h h7 _x2 t _x9 h4 h2)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c303 h h7 _x2 h6 _x9 t h2)
  have h10 : ¬ p 0 7 := fun t => c986 h t h5 h8 _x17 _x26 _x27
  have h11 : ¬ p 3 5 := fun t => c372 h h1 h5 h8 _x17 _x26 t
  have h12 : ¬ p 2 4 := fun t => c2450 h h9 h3 t _x17 _x26 _x27
  have h13 : ¬ p 3 6 := fun t => c1392 h h1 h5 h9 _x27 _x26 t
  have h14 : p 4 6 := Classical.byContradiction (fun t => c1753 h h10 _x2 h6 h13 t h2)
  have h15 : p 4 5 := Classical.byContradiction (fun t => c1735 h h10 h7 t h11 h6 h0)
  have h16 : p 0 6 := Classical.byContradiction (fun t => c1799 h t h7 h12 h0 h4 h13)
  exact c1462 h h16 h5 h9 _x27 h15 h14
theorem c3523 (_x1 : p 0 1) (_x10 : p 1 4) (_x17 : p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c3522 h t _x17 _x11 _x9 _x26 _x27)
  have h1 : ¬ p 0 4 := fun t => c756 h t h0 _x17 _x26 _x11 _x10
  have h2 : ¬ p 2 7 := fun t => c3511 h t _x17 _x11 _x9 _x26 _x27
  have h3 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 2 3 := fun t => c394 h h3 _x1 _x11 _x26 _x17 t
  have h6 : ¬ p 1 7 := fun t => c1008 h h0 _x1 t _x27 _x26 _x17
  have h7 : ¬ p 4 5 := fun t => c692 h h0 _x1 _x10 t _x26 _x17
  have h8 : p 2 5 := Classical.byContradiction (fun t => c2213 h h6 _x9 h5 t h7 h4)
  have h9 : ¬ p 4 6 := fun t => c696 h h0 _x1 _x10 t _x26 h8
  have h10 : ¬ p 3 6 := fun t => c388 h h3 _x1 _x11 h8 _x17 t
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1807 h t h1 h9 h10 h5 h2)
  exact c3502 h h11 h5 _x10 h10 h0 _x17 _x11 _x26 _x27
theorem c3524 (_x10 : p 1 4) (_x17 : p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c3522 h t _x17 _x11 _x9 _x26 _x27)
  have h2 : ¬ p 3 7 := fun t => c1840 h h0 h1 _x17 _x26 _x27 t
  have h3 : ¬ p 2 7 := fun t => c3511 h t _x17 _x11 _x9 _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 0 4 := fun t => c756 h t h1 _x17 _x26 _x11 _x10
  have h6 : ¬ p 0 1 := fun t => c3523 h t _x10 _x17 _x11 _x9 _x26 _x27
  have h7 : p 2 4 := Classical.byContradiction (fun t => c261 h h5 h6 _x9 h2 h3 t)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c255 h h5 h6 _x9 t h3 h4)
  have h9 : ¬ p 0 6 := fun t => c734 h t h1 h7 _x10 _x11 _x26
  have h10 : ¬ p 1 7 := fun t => c2450 h t _x10 h7 _x17 _x26 _x27
  have h11 : ¬ p 3 6 := fun t => c2128 h _x11 _x10 h7 h8 t _x26
  have h12 : ¬ p 3 4 := fun t => c2136 h _x11 _x10 t h8 _x17 _x26
  exact c1317 h h9 h6 h10 h4 h12 h11
theorem c3525 (_x21 : ¬ p 3 6) (_x13 : ¬ p 1 7) (_x15 : p 2 4) (_x4 : ¬ p 0 4) (_x7 : ¬ p 0 7) (_x14 : p 2 3) (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x18 : ¬ p 2 7) (_x3 : p 0 3) (_x11 : p 1 5) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c1303 h t _x1 _x10 _x25 _x22 _x21)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c1341 h _x7 _x4 _x10 t _x21 _x22)
  have h2 : ¬ p 4 5 := fun t => c1562 h h0 _x3 _x14 _x15 t _x26
  have h3 : ¬ p 2 5 := fun t => c458 h h0 _x3 _x14 t _x11 h1
  exact c831 h _x4 _x1 _x13 _x18 h3 h2
theorem c3526 (_x21 : p 3 6) (_x4 : ¬ p 0 4) (_x7 : ¬ p 0 7) (_x1 : ¬ p 0 1) (_x22 : ¬ p 3 7) (_x2 : p 0 2) (_x18 : ¬ p 2 7) (_x17 : p 2 6) (_x3 : p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c261 h _x4 _x1 _x9 _x22 _x18 t)
  have h1 : ¬ p 4 5 := fun t => c1532 h _x3 _x2 h0 t _x26 _x21
  have h2 : ¬ p 1 2 := fun t => c416 h _x3 _x2 t _x11 _x26 _x21
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1185 h t _x1 _x9 _x22 _x25 h1)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c357 h _x7 _x4 t _x9 h2 _x18)
  exact c1576 h h3 _x3 h4 h0 _x17 _x26
theorem c3527 (_x4 : ¬ p 0 4) (_x14 : p 2 3) (_x1 : ¬ p 0 1) (_x17 : p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h1 : ¬ p 0 7 := fun t => c1850 h t h0 _x14 _x17 _x26 _x27
  have h2 : ¬ p 1 4 := fun t => c3524 h t _x17 _x11 _x9 _x26 _x27
  have h3 : p 0 2 := Classical.byContradiction (fun t => c3522 h t _x17 _x11 _x9 _x26 _x27)
  have h4 : ¬ p 3 7 := fun t => c1840 h h0 h3 _x17 _x26 _x27 t
  have h5 : ¬ p 2 7 := fun t => c3511 h t _x17 _x11 _x9 _x26 _x27
  have h6 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h7 : p 2 4 := Classical.byContradiction (fun t => c261 h _x4 _x1 _x9 h4 h5 t)
  have h8 : ¬ p 3 6 := fun t => c3526 h t _x4 h1 _x1 h4 h3 h5 _x17 h0 _x11 _x9 h6 _x26
  have h9 : p 0 6 := Classical.byContradiction (fun t => c1303 h t _x1 h2 h6 h4 h8)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c1341 h h1 _x4 h2 t h8 h4)
  have h11 : p 1 7 := Classical.byContradiction (fun t => c3525 h h8 t h7 _x4 h1 _x14 _x1 h2 h4 h5 h0 _x11 h6 _x26)
  have h12 : ¬ p 4 5 := fun t => c1562 h h9 h0 _x14 h7 t _x26
  have h13 : ¬ p 0 5 := fun t => c1020 h t h3 _x17 h10 h11 _x27
  exact c1185 h h13 _x1 _x9 h4 h6 h12
theorem c3528 (_x14 : p 2 3) (_x1 : ¬ p 0 1) (_x17 : p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c3522 h t _x17 _x11 _x9 _x26 _x27)
  have h2 : ¬ p 3 7 := fun t => c1840 h h0 h1 _x17 _x26 _x27 t
  have h3 : ¬ p 2 7 := fun t => c3511 h t _x17 _x11 _x9 _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 0 7 := fun t => c1850 h t h0 _x14 _x17 _x26 _x27
  have h6 : p 0 4 := Classical.byContradiction (fun t => c3527 h t _x14 _x1 _x17 _x11 _x9 _x26 _x27)
  have h7 : ¬ p 4 5 := fun t => c1572 h h6 h0 _x14 _x17 _x26 t
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1185 h t _x1 _x9 h2 h4 h7)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c1181 h h5 _x1 _x9 t h7 h4)
  have h10 : ¬ p 3 4 := fun t => c1608 h h8 h6 t _x14 _x17 _x26
  have h11 : ¬ p 2 4 := fun t => c1588 h h6 h0 h9 _x26 _x17 t
  exact c257 h h5 _x1 _x9 h10 h11 h3
theorem c3529 (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x17 : p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c3528 h t _x1 _x17 _x11 _x9 _x26 _x27
  have h1 : ¬ p 1 4 := fun t => c3524 h t _x17 _x11 _x9 _x26 _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c3522 h t _x17 _x11 _x9 _x26 _x27)
  have h4 : ¬ p 3 7 := fun t => c1840 h h2 h3 _x17 _x26 _x27 t
  have h5 : ¬ p 2 7 := fun t => c3511 h t _x17 _x11 _x9 _x26 _x27
  have h6 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h7 : p 0 7 := Classical.byContradiction (fun t => c265 h t _x1 h1 _x15 h0 h4)
  have h8 : ¬ p 1 6 := fun t => c1018 h h7 h3 _x17 t _x11 _x27
  have h9 : p 3 6 := Classical.byContradiction (fun t => c2327 h h8 h1 _x15 h5 h4 t)
  have h10 : p 4 6 := Classical.byContradiction (fun t => c2307 h h8 _x9 h0 h5 h6 t)
  have h11 : ¬ p 1 2 := fun t => c416 h h2 h3 t _x11 _x26 h9
  have h12 : ¬ p 3 5 := fun t => c1834 h h7 h3 _x17 h9 t _x27
  have h13 : ¬ p 4 5 := fun t => c1906 h h7 h3 _x17 h10 t _x27
  exact c2199 h h1 h11 h5 h4 h12 h13
theorem c3530 (_x1 : ¬ p 0 1) (_x17 : p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 4 := fun t => c3524 h t _x17 _x11 _x9 _x26 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c3522 h t _x17 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 3 7 := fun t => c1840 h h1 h2 _x17 _x26 _x27 t
  have h4 : ¬ p 2 7 := fun t => c3511 h t _x17 _x11 _x9 _x26 _x27
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 2 3 := fun t => c3528 h t _x1 _x17 _x11 _x9 _x26 _x27
  have h7 : p 0 4 := Classical.byContradiction (fun t => c255 h t _x1 _x9 h6 h4 h5)
  have h8 : p 2 4 := Classical.byContradiction (fun t => c3529 h t _x1 _x17 _x11 _x9 _x26 _x27)
  have h9 : ¬ p 0 7 := fun t => c1922 h t h7 h8 _x17 _x26 _x27
  have h10 : ¬ p 3 5 := fun t => c1588 h h7 h1 t _x26 _x17 h8
  have h11 : p 3 4 := Classical.byContradiction (fun t => c269 h h9 _x1 h0 t h6 h4)
  have h12 : p 4 5 := Classical.byContradiction (fun t => c1193 h h9 _x1 h0 t h10 h3)
  exact c1560 h h1 h2 _x17 _x26 h12 h11
theorem c3531 (_x15 : p 2 4) (_x17 : p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c3530 h t _x17 _x11 _x9 _x26 _x27)
  have h2 : ¬ p 2 3 := fun t => c394 h h0 h1 _x11 _x26 _x17 t
  have h3 : ¬ p 1 4 := fun t => c3524 h t _x17 _x11 _x9 _x26 _x27
  have h4 : p 0 2 := Classical.byContradiction (fun t => c3522 h t _x17 _x11 _x9 _x26 _x27)
  have h5 : ¬ p 2 7 := fun t => c3511 h t _x17 _x11 _x9 _x26 _x27
  have h6 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h7 : ¬ p 0 4 := fun t => c706 h t h1 _x11 _x26 _x17 _x15
  have h8 : ¬ p 4 6 := fun t => c708 h h4 h1 _x11 _x26 t _x15
  have h9 : p 0 7 := Classical.byContradiction (fun t => c351 h t h7 h3 _x9 h2 h5)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c2307 h t _x9 h2 h5 h6 h8)
  exact c1018 h h9 h4 _x17 h10 _x11 _x27
theorem c3532 (_x21 : p 3 6) (_x1 : p 0 1) (_x10 : ¬ p 1 4) (_x2 : p 0 2) (_x18 : ¬ p 2 7) (_x17 : p 2 6) (_x3 : p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c392 h _x2 _x1 _x11 t _x21 _x17
  have h1 : ¬ p 2 5 := fun t => c388 h _x3 _x1 _x11 t _x17 _x21
  exact c2231 h _x10 _x9 h0 h1 _x18 _x25
theorem c3533 (_x17 : p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : ¬ p 2 7 := fun t => c3511 h t _x17 _x11 _x9 _x26 _x27
  have h3 : p 0 2 := Classical.byContradiction (fun t => c3522 h t _x17 _x11 _x9 _x26 _x27)
  have h4 : ¬ p 1 4 := fun t => c3524 h t _x17 _x11 _x9 _x26 _x27
  have h5 : p 0 1 := Classical.byContradiction (fun t => c3530 h t _x17 _x11 _x9 _x26 _x27)
  have h6 : ¬ p 2 3 := fun t => c394 h h0 h5 _x11 _x26 _x17 t
  have h7 : ¬ p 1 7 := fun t => c1008 h h3 h5 t _x27 _x26 _x17
  have h8 : ¬ p 2 4 := fun t => c3531 h t _x17 _x11 _x9 _x26 _x27
  have h9 : ¬ p 3 6 := fun t => c3532 h t h5 h4 h3 h2 _x17 h0 _x11 _x9 h1
  have h10 : p 1 6 := Classical.byContradiction (fun t => c2337 h t h4 h1 h2 h6 h9)
  have h11 : p 4 6 := Classical.byContradiction (fun t => c2317 h h7 _x9 h9 t h8 h2)
  have h12 : ¬ p 3 5 := fun t => c440 h h0 h3 _x17 h10 _x11 t
  have h13 : ¬ p 4 5 := fun t => c704 h h3 h5 _x11 t h11 _x17
  exact c2233 h h7 _x9 h12 h13 h8 h2
theorem c3534 (_x10 : ¬ p 1 4) (_x2 : p 0 2) (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 3 6 := Classical.byContradiction (fun t => c2315 h _x10 _x9 t h0 _x18 h2)
  have h4 : ¬ p 1 7 := fun t => c1392 h h1 _x1 t _x27 _x26 h3
  have h5 : ¬ p 2 3 := fun t => c396 h _x2 _x1 _x11 _x26 h3 t
  have h6 : p 4 6 := Classical.byContradiction (fun t => c2305 h h4 _x9 h5 h0 t h2)
  have h7 : ¬ p 4 5 := fun t => c1088 h h1 _x1 _x11 t h6 h3
  have h8 : ¬ p 3 4 := fun t => c1092 h h1 _x1 _x11 _x26 h6 t
  have h9 : p 3 5 := Classical.byContradiction (fun t => c2263 h h4 _x10 h7 t h5 _x18)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c2213 h h4 _x9 h5 t h7 h2)
  have h11 : p 1 6 := Classical.byContradiction (fun t => c2341 h h4 t h0 h5 h8 h2)
  exact c404 h _x2 _x1 h11 h3 h9 h10
theorem c3535 (_x20 : p 3 5) (_x22 : ¬ p 3 7) (_x12 : p 1 6) (_x10 : p 1 4) (_x2 : p 0 2) (_x1 : p 0 1) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 1 2 := fun t => c420 h _x3 _x2 t _x12 _x26 _x20
  have h1 : ¬ p 4 6 := fun t => c1080 h _x3 _x1 _x10 t _x26 _x20
  exact c2295 h _x9 h0 _x17 h1 _x25 _x22
theorem c3536 (_x24 : ¬ p 4 6) (_x12 : p 1 6) (_x2 : p 0 2) (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h2 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h3 : p 1 4 := Classical.byContradiction (fun t => c3534 h t _x2 _x18 _x1 _x11 _x9 _x26 _x27)
  have h4 : ¬ p 3 7 := fun t => c1384 h h1 _x1 _x12 _x26 _x27 t
  have h5 : ¬ p 3 5 := fun t => c3535 h t h4 _x12 h3 _x2 _x1 h2 h1 _x9 h0 _x26
  have h6 : p 1 2 := Classical.byContradiction (fun t => c2295 h _x9 t h2 _x24 h0 h4)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c2635 h _x18 h2 _x24 t h5 h4)
  have h8 : ¬ p 3 6 := fun t => c416 h h1 _x2 h6 _x11 _x26 t
  have h9 : ¬ p 0 7 := fun t => c1010 h t _x2 h6 _x12 _x26 _x27
  have h10 : ¬ p 0 4 := fun t => c732 h t _x2 h6 _x12 _x26 h7
  have h11 : ¬ p 3 4 := fun t => c1104 h h1 _x1 _x12 _x26 h7 t
  exact c1801 h h9 h10 h11 h8 h2 _x18
theorem c3537 (_x12 : p 1 6) (_x2 : p 0 2) (_x15 : ¬ p 2 4) (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c3534 h t _x2 _x18 _x1 _x11 _x9 _x26 _x27)
  have h1 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 3 7 := fun t => c1384 h h2 _x1 _x12 _x26 _x27 t
  have h5 : ¬ p 3 5 := fun t => c3535 h t h4 _x12 h0 _x2 _x1 h1 h2 _x9 h3 _x26
  have h6 : p 4 6 := Classical.byContradiction (fun t => c3536 h t _x12 _x2 _x18 _x1 _x11 _x9 _x26 _x27)
  have h7 : ¬ p 3 4 := fun t => c1092 h h2 _x1 _x11 _x26 h6 t
  have h8 : ¬ p 2 5 := fun t => c696 h _x2 _x1 h0 h6 _x26 t
  have h9 : ¬ p 0 7 := fun t => c1442 h t _x1 h0 h6 _x26 _x27
  have h10 : p 0 5 := Classical.byContradiction (fun t => c1747 h h9 t h5 h7 _x15 _x18)
  have h11 : p 1 7 := Classical.byContradiction (fun t => c2229 h t _x9 h5 h8 _x15 h3)
  have h12 : p 0 4 := Classical.byContradiction (fun t => c1729 h h9 t h7 h5 h8 _x18)
  exact c1476 h h10 h12 h6 _x12 h11 _x27
theorem c3538 (_x2 : p 0 2) (_x15 : ¬ p 2 4) (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 1 6 := fun t => c3537 h t _x2 _x15 _x18 _x1 _x11 _x9 _x26 _x27
  have h4 : p 3 4 := Classical.byContradiction (fun t => c2311 h h3 _x9 t h2 _x18 h0)
  have h5 : p 3 7 := Classical.byContradiction (fun t => c2323 h h3 _x9 t h2 _x15 h0)
  have h6 : ¬ p 4 6 := fun t => c1092 h h1 _x1 _x11 _x26 t h4
  have h7 : ¬ p 2 3 := fun t => c516 h _x2 _x1 _x11 _x27 h5 t
  exact c2307 h h3 _x9 h7 _x18 h2 h6
theorem c3539 (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c3538 h t _x15 _x18 _x1 _x11 _x9 _x26 _x27
  have h1 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 3 4 := Classical.byContradiction (fun t => c2311 h _x12 _x9 t h3 _x18 h1)
  have h5 : p 3 7 := Classical.byContradiction (fun t => c2323 h _x12 _x9 t h3 _x15 h1)
  have h6 : ¬ p 4 6 := fun t => c1092 h h2 _x1 _x11 _x26 t h4
  have h7 : ¬ p 0 4 := fun t => c1210 h t _x1 _x11 _x27 h5 h4
  have h8 : p 2 3 := Classical.byContradiction (fun t => c2307 h _x12 _x9 t _x18 h3 h6)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c947 h h7 h0 h1 _x12 t h3)
  have h10 : ¬ p 2 5 := fun t => c526 h h2 _x1 h9 _x27 t h8
  have h11 : ¬ p 3 6 := fun t => c1392 h h2 _x1 h9 _x27 _x26 t
  have h12 : ¬ p 0 6 := fun t => c1408 h t h2 h5 h9 _x11 _x26
  have h13 : ¬ p 4 5 := fun t => c1224 h h2 _x1 h9 _x27 t h4
  have h14 : p 3 5 := Classical.byContradiction (fun t => c2109 h _x12 _x9 t h10 _x15 h6)
  have h15 : p 0 7 := Classical.byContradiction (fun t => c1963 h t h12 h6 h13 h10 _x18)
  have h16 : p 1 2 := Classical.byContradiction (fun t => c171 h h7 h0 t _x9 h11 h6)
  exact c482 h h15 _x1 h16 h8 h14 _x27
theorem c3540 (_x19 : p 3 4) (_x10 : p 1 4) (_x24 : ¬ p 4 6) (_x12 : p 1 6) (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x11 : p 1 5) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c1104 h _x3 _x1 _x12 _x26 t _x19
  have h1 : ¬ p 0 5 := fun t => c1120 h t _x3 _x19 _x10 _x12 _x26
  have h2 : ¬ p 0 7 := fun t => c1238 h t _x3 _x19 _x10 _x11 _x27
  exact c1945 h h2 h1 h0 _x24 _x17 _x18
theorem c3541 (_x24 : ¬ p 4 6) (_x15 : ¬ p 2 4) (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c3539 h t _x15 _x18 _x1 _x11 _x9 _x26 _x27)
  have h2 : ¬ p 3 7 := fun t => c1384 h h0 _x1 h1 _x26 _x27 t
  have h3 : ¬ p 0 2 := fun t => c3538 h t _x15 _x18 _x1 _x11 _x9 _x26 _x27
  have h4 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : p 1 4 := Classical.byContradiction (fun t => c2321 h t _x9 h2 _x18 h4 _x24)
  have h7 : ¬ p 3 4 := fun t => c3540 h t h6 _x24 h1 _x18 _x1 h4 h0 _x11 _x26 _x27
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1765 h t h3 h4 _x24 h7 h2)
  have h9 : ¬ p 0 4 := fun t => c1466 h h8 t h6 h1 _x26 _x27
  have h10 : ¬ p 3 6 := fun t => c1402 h h8 h0 t h1 _x11 _x27
  exact c1763 h h9 h3 h4 h10 h2 h5
theorem c3542 (_x7 : p 0 7) (_x15 : ¬ p 2 4) (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c3541 h t _x15 _x18 _x1 _x11 _x9 _x26 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c3539 h t _x15 _x18 _x1 _x11 _x9 _x26 _x27)
  have h2 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h3 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 1 4 := fun t => c1442 h _x7 _x1 t h0 _x26 _x27
  have h6 : ¬ p 3 6 := fun t => c1402 h _x7 h3 t h1 _x11 _x27
  exact c2315 h h5 _x9 h6 h2 _x18 h4
theorem c3543 (_x15 : ¬ p 2 4) (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 0 2 := fun t => c3538 h t _x15 _x18 _x1 _x11 _x9 _x26 _x27
  have h4 : p 4 6 := Classical.byContradiction (fun t => c3541 h t _x15 _x18 _x1 _x11 _x9 _x26 _x27)
  have h5 : ¬ p 3 4 := fun t => c1092 h h1 _x1 _x11 _x26 h4 t
  have h6 : ¬ p 0 7 := fun t => c3542 h t _x15 _x18 _x1 _x11 _x9 _x26 _x27
  have h7 : p 1 7 := Classical.byContradiction (fun t => c313 h h6 h3 _x15 h5 _x9 t)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1761 h h6 h3 h0 t h5 h2)
  exact c1392 h h1 _x1 h7 _x27 _x26 h8
theorem c3544 (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x19 : ¬ p 3 4) (_x24 : p 4 6) (_x15 : p 2 4) (_x1 : p 0 1) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c289 h _x7 _x2 t _x9 _x19 _x25)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c1761 h _x7 _x2 _x17 t _x19 _x25)
  exact c128 h _x3 _x1 h0 _x15 _x24 h1
theorem c3545 (_x24 : p 4 6) (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c3543 h t _x18 _x1 _x11 _x9 _x26 _x27)
  have h1 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 3 4 := fun t => c1092 h h2 _x1 _x11 _x26 _x24 t
  have h5 : ¬ p 0 2 := fun t => c708 h t _x1 _x11 _x26 _x24 h0
  have h6 : p 1 6 := Classical.byContradiction (fun t => c2311 h t _x9 h4 h3 _x18 h1)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c3544 h t h5 h4 _x24 h0 _x1 h1 h2 _x9 h3)
  have h8 : ¬ p 1 4 := fun t => c1442 h h7 _x1 t _x24 _x26 _x27
  have h9 : ¬ p 3 6 := fun t => c1402 h h7 h2 t h6 _x11 _x27
  exact c2315 h h8 _x9 h9 h1 _x18 h3
theorem c3546 (_x21 : ¬ p 3 6) (_x7 : p 0 7) (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3545 h t _x18 _x1 _x11 _x9 _x26 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3543 h t _x18 _x1 _x11 _x9 _x26 _x27)
  have h2 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h3 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : p 1 4 := Classical.byContradiction (fun t => c2315 h t _x9 _x21 h2 _x18 h4)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c2303 h _x9 t _x18 h4 h0 _x21)
  have h7 : ¬ p 0 2 := fun t => c854 h _x7 t h1 h5 _x11 _x27
  have h8 : ¬ p 2 5 := fun t => c806 h _x7 _x1 h5 h1 t _x27
  have h9 : ¬ p 3 4 := fun t => c1238 h _x7 h3 t h5 _x11 _x27
  have h10 : ¬ p 0 4 := fun t => c886 h _x7 t h1 h6 _x11 _x27
  have h11 : ¬ p 2 3 := fun t => c574 h _x7 h3 t h6 _x11 _x27
  have h12 : ¬ p 4 5 := fun t => c794 h _x7 _x1 h6 h1 t _x27
  have h13 : p 0 5 := Classical.byContradiction (fun t => c1611 h t h10 h9 _x21 h2 h8)
  have h14 : p 1 7 := Classical.byContradiction (fun t => c2213 h t _x9 h11 h8 h12 h4)
  have h15 : p 1 6 := Classical.byContradiction (fun t => c2311 h t _x9 h9 h4 _x18 h2)
  have h16 : p 3 7 := Classical.byContradiction (fun t => c1763 h h10 h7 h2 _x21 t h4)
  exact c1410 h h13 h3 h16 h14 h15 _x26
theorem c3547 (_x7 : p 0 7) (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3545 h t _x18 _x1 _x11 _x9 _x26 _x27
  have h1 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 3 6 := Classical.byContradiction (fun t => c3546 h t _x7 _x18 _x1 _x11 _x9 _x26 _x27)
  have h5 : ¬ p 1 7 := fun t => c1392 h h2 _x1 t _x27 _x26 h4
  have h6 : ¬ p 3 7 := fun t => c1374 h _x7 _x1 _x11 _x26 h4 t
  have h7 : p 2 3 := Classical.byContradiction (fun t => c2305 h h5 _x9 t h1 h0 h3)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c2295 h _x9 t h1 h0 h3 h6)
  exact c574 h _x7 h2 h7 h8 _x11 _x27
theorem c3548 (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c3547 h t _x18 _x1 _x11 _x9 _x26 _x27
  have h1 : ¬ p 4 6 := fun t => c3545 h t _x18 _x1 _x11 _x9 _x26 _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c3543 h t _x18 _x1 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h4 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : ¬ p 1 7 := fun t => c1392 h h4 _x1 t _x27 _x26 _x21
  have h7 : p 2 3 := Classical.byContradiction (fun t => c2305 h h6 _x9 t h3 h1 h5)
  have h8 : ¬ p 0 2 := fun t => c396 h t _x1 _x11 _x26 _x21 h7
  have h9 : ¬ p 1 4 := fun t => c2128 h _x11 t h2 h7 _x21 _x26
  exact c949 h h0 h8 h3 h1 h9 h6
theorem c3549 (_x13 : ¬ p 1 7) (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h2 : ¬ p 3 6 := fun t => c3548 h t _x18 _x1 _x11 _x9 _x26 _x27
  have h3 : p 1 4 := Classical.byContradiction (fun t => c2315 h t _x9 h2 h1 _x18 h0)
  have h4 : ¬ p 0 7 := fun t => c3547 h t _x18 _x1 _x11 _x9 _x26 _x27
  have h5 : ¬ p 4 6 := fun t => c3545 h t _x18 _x1 _x11 _x9 _x26 _x27
  have h6 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c1351 h h4 t h5 h2 _x9 _x13)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c2305 h _x13 _x9 t h1 h5 h0)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c2309 h _x13 _x9 t h5 h1 _x18)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c637 h h4 t h1 h2 _x9 _x13)
  have h11 : ¬ p 3 5 := fun t => c68 h h7 h10 h8 t _x11 h3
  have h12 : ¬ p 2 5 := fun t => c100 h h7 h6 h8 t _x11 h3
  have h13 : ¬ p 1 6 := fun t => c3540 h h9 h3 h5 t _x18 _x1 h1 h6 _x11 _x26 _x27
  exact c2419 h _x13 h13 h2 h11 h12 _x18
theorem c3550 (_x14 : p 2 3) (_x13 : p 1 7) (_x10 : p 1 4) (_x24 : ¬ p 4 6) (_x15 : p 2 4) (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x11 : p 1 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c46 h _x3 _x1 _x11 t _x15 _x14
  have h1 : ¬ p 3 7 := fun t => c2248 h _x11 _x10 _x15 _x14 t _x27
  have h2 : ¬ p 3 5 := fun t => c2246 h _x13 _x10 _x15 _x14 t _x27
  exact c2635 h _x18 _x17 _x24 h0 h2 h1
theorem c3551 (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c3543 h t _x18 _x1 _x11 _x9 _x26 _x27)
  have h4 : ¬ p 4 6 := fun t => c3545 h t _x18 _x1 _x11 _x9 _x26 _x27
  have h5 : ¬ p 0 7 := fun t => c3547 h t _x18 _x1 _x11 _x9 _x26 _x27
  have h6 : ¬ p 3 6 := fun t => c3548 h t _x18 _x1 _x11 _x9 _x26 _x27
  have h7 : p 1 4 := Classical.byContradiction (fun t => c2315 h t _x9 h6 h0 _x18 h2)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c3549 h t _x18 _x1 _x11 _x9 _x26 _x27)
  have h9 : ¬ p 2 3 := fun t => c3550 h t h8 h7 h4 h3 _x18 _x1 h0 h1 _x11 _x27
  have h10 : p 1 6 := Classical.byContradiction (fun t => c2307 h t _x9 h9 _x18 h2 h4)
  have h11 : p 0 2 := Classical.byContradiction (fun t => c1753 h h5 t h9 h6 h4 h2)
  exact c3536 h h4 h10 h11 _x18 _x1 _x11 _x9 _x26 _x27
theorem c3552 (_x15 : p 2 4) (_x10 : p 1 4) (_x13 : p 1 7) (_x1 : p 0 1) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c3551 h t _x1 _x11 _x9 _x26 _x27)
  have h2 : ¬ p 2 3 := fun t => c514 h h0 _x1 _x11 _x27 h1 t
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 0 4 := fun t => c826 h t _x1 _x11 _x27 h1 _x15
  have h5 : ¬ p 1 6 := fun t => c2452 h t _x10 _x15 h1 _x27 _x26
  have h6 : ¬ p 3 7 := fun t => c268 h h0 _x1 _x10 _x15 h1 t
  have h7 : ¬ p 0 5 := fun t => c808 h t _x1 _x10 _x15 h1 _x27
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1355 h t h4 h3 h6 _x9 h5)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c1739 h h7 h4 h3 h6 h2 t)
  exact c1002 h h8 _x1 _x13 h1 h9 _x26
theorem c3553 (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x10 : p 1 4) (_x13 : p 1 7) (_x14 : ¬ p 2 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 3 7 := Classical.byContradiction (fun t => c2323 h _x12 _x9 t h2 _x15 h0)
  have h4 : ¬ p 0 4 := fun t => c1260 h t h1 h3 _x27 _x11 _x10
  have h5 : ¬ p 0 6 := fun t => c1408 h t h1 h3 _x13 _x11 _x26
  exact c235 h h5 h4 _x15 _x14 _x9 _x12
theorem c3554 (_x12 : p 1 6) (_x24 : ¬ p 4 6) (_x1 : p 0 1) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 2 7 := Classical.byContradiction (fun t => c3551 h t _x1 _x11 _x9 _x26 _x27)
  have h3 : ¬ p 2 3 := fun t => c514 h h0 _x1 _x11 _x27 h2 t
  have h4 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h5 : p 1 7 := Classical.byContradiction (fun t => c2305 h t _x9 h3 h4 _x24 h1)
  have h6 : ¬ p 3 6 := fun t => c1392 h h0 _x1 h5 _x27 _x26 t
  have h7 : ¬ p 0 2 := fun t => c1000 h t _x1 _x12 _x26 _x27 h2
  have h8 : ¬ p 3 7 := fun t => c1384 h h0 _x1 _x12 _x26 _x27 t
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1753 h t h7 h3 h6 _x24 h1)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c1755 h t h7 h3 h8 h1 _x24)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c2295 h _x9 t h4 _x24 h1 h8)
  exact c1054 h h9 h10 _x26 _x11 h11 h2
theorem c3555 (_x10 : p 1 4) (_x24 : ¬ p 4 6) (_x1 : p 0 1) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 6 := fun t => c3554 h t _x24 _x1 _x11 _x9 _x26 _x27
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c3551 h t _x1 _x11 _x9 _x26 _x27)
  have h4 : ¬ p 2 3 := fun t => c514 h h2 _x1 _x11 _x27 h3 t
  have h5 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h6 : p 1 7 := Classical.byContradiction (fun t => c2305 h t _x9 h4 h5 _x24 h1)
  have h7 : ¬ p 2 4 := fun t => c3552 h t _x10 h6 _x1 _x11 _x9 _x26 _x27
  exact c3553 h h0 h7 _x10 h6 h4 _x11 _x9 _x26 _x27
theorem c3556 (_x24 : ¬ p 4 6) (_x1 : p 0 1) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c3551 h t _x1 _x11 _x9 _x26 _x27)
  have h2 : ¬ p 2 3 := fun t => c514 h h0 _x1 _x11 _x27 h1 t
  have h3 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : p 1 7 := Classical.byContradiction (fun t => c2305 h t _x9 h2 h3 _x24 h4)
  have h6 : ¬ p 1 6 := fun t => c3554 h t _x24 _x1 _x11 _x9 _x26 _x27
  have h7 : ¬ p 1 4 := fun t => c3555 h t _x24 _x1 _x11 _x9 _x26 _x27
  have h8 : p 3 7 := Classical.byContradiction (fun t => c2339 h h6 h7 h4 t h2 h3)
  have h9 : ¬ p 0 6 := fun t => c1408 h t h0 h8 h5 _x11 _x26
  have h10 : ¬ p 2 5 := fun t => c508 h h0 _x1 _x11 t h1 h8
  have h11 : p 0 2 := Classical.byContradiction (fun t => c181 h h9 t h2 _x9 h7 _x24)
  have h12 : p 3 5 := Classical.byContradiction (fun t => c2111 h h7 _x9 t h10 h3 _x24)
  exact c560 h h0 h11 h1 h5 _x11 h12
theorem c3557 (_x10 : ¬ p 1 4) (_x21 : ¬ p 3 6) (_x4 : ¬ p 0 4) (_x13 : p 1 7) (_x14 : ¬ p 2 3) (_x18 : p 2 7) (_x17 : ¬ p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c201 h _x4 t _x17 _x21 _x9 _x10)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c231 h t _x4 _x10 _x9 _x14 _x17)
  exact c1024 h h1 h0 _x18 _x13 _x11 _x26
theorem c3558 (_x13 : p 1 7) (_x1 : p 0 1) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c3556 h t _x1 _x11 _x9 _x26 _x27)
  have h2 : ¬ p 3 4 := fun t => c1092 h h0 _x1 _x11 _x26 h1 t
  have h3 : p 2 7 := Classical.byContradiction (fun t => c3551 h t _x1 _x11 _x9 _x26 _x27)
  have h4 : ¬ p 2 3 := fun t => c514 h h0 _x1 _x11 _x27 h3 t
  have h5 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h6 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h7 : ¬ p 0 4 := fun t => c1464 h t _x1 _x13 _x27 _x26 h1
  have h8 : ¬ p 3 6 := fun t => c1392 h h0 _x1 _x13 _x27 _x26 t
  have h9 : ¬ p 2 4 := fun t => c2480 h _x13 _x11 _x26 h1 t h3
  have h10 : p 1 4 := Classical.byContradiction (fun t => c3557 h t h8 h7 _x13 h4 h3 h5 _x11 _x9 _x26)
  have h11 : ¬ p 0 7 := fun t => c1442 h t _x1 h10 h1 _x26 _x27
  have h12 : p 1 6 := Classical.byContradiction (fun t => c3553 h t h9 h10 _x13 h4 _x11 _x9 _x26 _x27)
  have h13 : p 0 2 := Classical.byContradiction (fun t => c1761 h h11 t h5 h8 h2 h6)
  exact c1000 h h13 _x1 h12 _x26 _x27 h3
theorem c3559 (_x1 : p 0 1) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 2 7 := Classical.byContradiction (fun t => c3551 h t _x1 _x11 _x9 _x26 _x27)
  have h4 : ¬ p 2 3 := fun t => c514 h h1 _x1 _x11 _x27 h3 t
  have h5 : p 4 6 := Classical.byContradiction (fun t => c3556 h t _x1 _x11 _x9 _x26 _x27)
  have h6 : ¬ p 3 4 := fun t => c1092 h h1 _x1 _x11 _x26 h5 t
  have h7 : ¬ p 1 7 := fun t => c3558 h t _x1 _x11 _x9 _x26 _x27
  have h8 : p 1 6 := Classical.byContradiction (fun t => c2341 h h7 t h0 h4 h6 h2)
  have h9 : ¬ p 2 4 := fun t => c2482 h h8 _x11 _x27 h3 t h5
  have h10 : ¬ p 0 2 := fun t => c1000 h t _x1 h8 _x26 _x27 h3
  have h11 : p 3 6 := Classical.byContradiction (fun t => c2313 h h7 _x9 t h0 h9 h2)
  have h12 : p 0 7 := Classical.byContradiction (fun t => c313 h t h10 h9 h6 _x9 h7)
  exact c1402 h h12 h1 h11 h8 _x11 _x27
theorem c3560 (_x2 : ¬ p 0 2) (_x18 : p 2 7) (_x14 : ¬ p 2 3) (_x13 : ¬ p 1 7) (_x24 : p 4 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c3559 h t _x11 _x9 _x26 _x27
  have h1 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 0 4 := Classical.byContradiction (fun t => c303 h t _x2 _x14 _x9 _x13 h3)
  have h5 : p 3 4 := Classical.byContradiction (fun t => c287 h _x2 h0 _x13 h3 t _x14)
  have h6 : ¬ p 3 7 := fun t => c1992 h h4 h2 t _x27 _x26 _x24
  have h7 : ¬ p 0 7 := fun t => c1970 h t h2 h5 _x24 _x26 _x27
  have h8 : p 3 6 := Classical.byContradiction (fun t => c623 h _x2 h0 _x13 h6 t h1)
  have h9 : p 2 4 := Classical.byContradiction (fun t => c263 h _x2 h0 _x9 h6 h3 t)
  exact c3455 h h9 h8 _x18 _x24 h7 h4 _x11 _x9 _x26 _x27
theorem c3561 (_x18 : p 2 7) (_x14 : ¬ p 2 3) (_x13 : ¬ p 1 7) (_x24 : p 4 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c3559 h t _x11 _x9 _x26 _x27
  have h1 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 0 2 := Classical.byContradiction (fun t => c3560 h t _x18 _x14 _x13 _x24 _x11 _x9 _x26 _x27)
  have h5 : ¬ p 3 6 := fun t => c1848 h h2 h4 _x18 _x27 _x26 t
  have h6 : ¬ p 0 4 := fun t => c1920 h t h4 _x18 _x27 _x26 _x24
  have h7 : p 2 4 := Classical.byContradiction (fun t => c2313 h _x13 _x9 h5 h1 t h3)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1353 h t h6 h3 _x13 _x9 h5)
  have h9 : ¬ p 1 6 := fun t => c2482 h t _x11 _x27 _x18 h7 _x24
  have h10 : ¬ p 0 7 := fun t => c1898 h t h4 h7 _x24 _x26 _x27
  have h11 : ¬ p 3 7 := fun t => c1792 h h8 h2 t _x18 h7 _x24
  exact c609 h h10 h0 h9 h1 _x14 h11
theorem c3562 (_x21 : ¬ p 3 6) (_x2 : p 0 2) (_x4 : p 0 4) (_x13 : ¬ p 1 7) (_x24 : p 4 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c728 h _x4 _x2 t _x11 _x26 _x24
  have h1 : ¬ p 0 1 := fun t => c3559 h t _x11 _x9 _x26 _x27
  have h2 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 0 7 := Classical.byContradiction (fun t => c2978 h t h2 h1 _x4 _x13 _x21 h0 _x24 _x26 _x27)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c2313 h _x13 _x9 _x21 h2 t h3)
  exact c1898 h h4 _x2 h5 _x24 _x26 _x27
theorem c3563 (_x2 : p 0 2) (_x14 : ¬ p 2 3) (_x13 : ¬ p 1 7) (_x24 : p 4 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : ¬ p 0 1 := fun t => c3559 h t _x11 _x9 _x26 _x27
  have h3 : ¬ p 2 7 := fun t => c3561 h t _x14 _x13 _x24 _x11 _x9 _x26 _x27
  have h4 : p 0 4 := Classical.byContradiction (fun t => c255 h t h2 _x9 _x14 h3 h1)
  have h5 : ¬ p 3 7 := fun t => c1992 h h4 h0 t _x27 _x26 _x24
  have h6 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h7 : p 3 6 := Classical.byContradiction (fun t => c3562 h t _x2 h4 _x13 _x24 _x11 _x9 _x26 _x27)
  have h8 : ¬ p 1 4 := fun t => c1140 h h4 h0 h7 _x26 _x11 t
  have h9 : p 1 6 := Classical.byContradiction (fun t => c2339 h t h8 h1 h5 _x14 h6)
  have h10 : ¬ p 2 5 := fun t => c744 h h4 _x2 t _x11 h9 _x24
  have h11 : ¬ p 4 5 := fun t => c1136 h h4 h0 h7 h9 _x11 t
  exact c2213 h _x13 _x9 _x14 h10 h11 h1
theorem c3564 (_x14 : ¬ p 2 3) (_x13 : ¬ p 1 7) (_x24 : p 4 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c3559 h t _x11 _x9 _x26 _x27
  have h1 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 2 7 := fun t => c3561 h t _x14 _x13 _x24 _x11 _x9 _x26 _x27
  have h5 : p 0 4 := Classical.byContradiction (fun t => c255 h t h0 _x9 _x14 h4 h3)
  have h6 : ¬ p 3 7 := fun t => c1992 h h5 h2 t _x27 _x26 _x24
  have h7 : p 0 6 := Classical.byContradiction (fun t => c607 h t h0 _x9 h6 h4 h1)
  have h8 : ¬ p 0 2 := fun t => c3563 h t _x14 _x13 _x24 _x11 _x9 _x26 _x27
  have h9 : p 3 4 := Classical.byContradiction (fun t => c259 h h8 h0 _x9 t h3 h4)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c275 h h8 h0 t h3 h6 _x14)
  exact c1118 h h7 h2 h9 h10 _x11 _x26
theorem c3565 (_x4 : p 0 4) (_x2 : ¬ p 0 2) (_x13 : ¬ p 1 7) (_x24 : p 4 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c3564 h t _x13 _x24 _x11 _x9 _x26 _x27)
  have h1 : ¬ p 0 1 := fun t => c3559 h t _x11 _x9 _x26 _x27
  have h2 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h3 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 3 7 := fun t => c1992 h _x4 h3 t _x27 _x26 _x24
  have h6 : ¬ p 2 5 := fun t => c1568 h _x4 h3 h0 t _x26 _x24
  have h7 : p 3 6 := Classical.byContradiction (fun t => c623 h _x2 h1 _x13 h5 t h2)
  have h8 : p 2 4 := Classical.byContradiction (fun t => c263 h _x2 h1 _x9 h5 h4 t)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c523 h _x2 h1 _x13 h5 t h6)
  have h10 : ¬ p 1 4 := fun t => c1140 h _x4 h3 h7 _x26 _x11 t
  have h11 : ¬ p 2 7 := fun t => c1708 h _x4 h3 h9 _x27 t h8
  have h12 : ¬ p 0 6 := fun t => c1598 h t _x4 h8 h0 h9 _x26
  exact c919 h h12 h1 h10 h4 h11 h2
theorem c3566 (_x22 : ¬ p 3 7) (_x2 : ¬ p 0 2) (_x13 : ¬ p 1 7) (_x24 : p 4 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h2 : ¬ p 0 4 := fun t => c3565 h t _x2 _x13 _x24 _x11 _x9 _x26 _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c947 h h2 _x2 h1 t _x13 h0)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c3564 h t _x13 _x24 _x11 _x9 _x26 _x27)
  have h5 : ¬ p 0 1 := fun t => c3559 h t _x11 _x9 _x26 _x27
  have h6 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c1763 h h2 _x2 h1 t _x22 h0)
  have h8 : p 2 4 := Classical.byContradiction (fun t => c263 h _x2 h5 _x9 _x22 h0 t)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c291 h h2 _x2 t _x9 _x22 h0)
  have h10 : ¬ p 2 7 := fun t => c2410 h h3 _x11 _x27 t h4 h7
  have h11 : ¬ p 0 7 := fun t => c1402 h t h6 h7 h3 _x11 _x27
  exact c3438 h h7 _x13 h10 _x24 h11 h9 h8 h3 h2 _x11 _x9 h0 _x26
theorem c3567 (_x2 : ¬ p 0 2) (_x13 : ¬ p 1 7) (_x24 : p 4 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c3564 h t _x13 _x24 _x11 _x9 _x26 _x27)
  have h1 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 0 4 := fun t => c3565 h t _x2 _x13 _x24 _x11 _x9 _x26 _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c947 h h4 _x2 h1 t _x13 h3)
  have h6 : p 3 7 := Classical.byContradiction (fun t => c3566 h t _x2 _x13 _x24 _x11 _x9 _x26 _x27)
  have h7 : ¬ p 3 4 := fun t => c2554 h h5 _x11 _x27 h6 t _x24
  have h8 : ¬ p 1 2 := fun t => c2356 h h5 t h0 h6 _x27 _x26
  have h9 : ¬ p 0 6 := fun t => c1412 h t h2 h6 _x27 _x11 h5
  exact c237 h h9 h4 h7 _x9 h8 h1
theorem c3568 (_x22 : p 3 7) (_x2 : p 0 2) (_x14 : p 2 3) (_x13 : ¬ p 1 7) (_x24 : p 4 6) (_x1 : ¬ p 0 1) (_x17 : ¬ p 2 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 2 4 := fun t => c2592 h t _x14 _x22 _x27 _x26 _x24
  have h2 : ¬ p 0 6 := fun t => c1828 h t _x2 _x14 _x22 _x27 _x26
  exact c933 h h2 _x1 _x13 h0 h1 _x17
theorem c3569 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x2 : p 0 2) (_x13 : ¬ p 1 7) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c969 h _x6 _x4 _x25 _x13 t _x17)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c1353 h _x6 _x4 _x25 _x13 _x9 t)
  exact c416 h _x3 _x2 h0 _x11 _x26 h1
theorem c3570 (_x4 : ¬ p 0 4) (_x22 : ¬ p 3 7) (_x2 : p 0 2) (_x14 : p 2 3) (_x13 : ¬ p 1 7) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c3559 h t _x11 _x9 _x26 _x27
  have h1 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 0 6 := Classical.byContradiction (fun t => c3569 h t _x4 _x2 _x13 h1 h2 _x11 _x9 h3 _x26)
  have h5 : ¬ p 2 7 := fun t => c1852 h h4 h2 _x14 t _x27 _x26
  have h6 : p 1 6 := Classical.byContradiction (fun t => c923 h _x4 h0 t h1 h5 h3)
  have h7 : p 2 4 := Classical.byContradiction (fun t => c261 h _x4 h0 _x9 _x22 h5 t)
  have h8 : ¬ p 3 5 := fun t => c426 h h4 _x2 _x14 t _x11 h6
  have h9 : ¬ p 2 5 := fun t => c458 h h4 h2 _x14 t _x11 h6
  have h10 : ¬ p 1 4 := fun t => c734 h h4 _x2 h7 t _x11 _x26
  exact c2231 h h10 _x9 h8 h9 h5 h3
theorem c3571 (_x13 : ¬ p 1 7) (_x24 : p 4 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c3559 h t _x11 _x9 _x26 _x27
  have h1 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 2 3 := Classical.byContradiction (fun t => c3564 h t _x13 _x24 _x11 _x9 _x26 _x27)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c3567 h t _x13 _x24 _x11 _x9 _x26 _x27)
  have h6 : ¬ p 3 7 := fun t => c3568 h t h5 h4 _x13 _x24 h0 h1 _x26 _x27
  have h7 : p 0 4 := Classical.byContradiction (fun t => c3570 h t h6 h5 h4 _x13 _x11 _x9 _x26 _x27)
  have h8 : ¬ p 2 7 := fun t => c1920 h h7 h5 t _x27 _x26 _x24
  have h9 : ¬ p 2 5 := fun t => c1568 h h7 h2 h4 t _x26 _x24
  have h10 : ¬ p 3 5 := fun t => c1520 h h7 h5 h4 t _x26 _x24
  have h11 : p 3 6 := Classical.byContradiction (fun t => c3562 h t h5 h7 _x13 _x24 _x11 _x9 _x26 _x27)
  have h12 : p 1 4 := Classical.byContradiction (fun t => c2231 h t _x9 h10 h9 h8 h3)
  exact c1140 h h7 h2 h11 _x26 _x11 h12
theorem c3572 (_x14 : p 2 3) (_x21 : p 3 6) (_x8 : ¬ p 1 2) (_x22 : ¬ p 3 7) (_x4 : p 0 4) (_x2 : p 0 2) (_x24 : p 4 6) (_x3 : p 0 3) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 2 5 := fun t => c1568 h _x4 _x3 _x14 t _x26 _x24
  have h1 : ¬ p 4 5 := fun t => c1524 h _x4 _x2 _x14 _x21 _x26 t
  exact c2191 h _x9 _x8 h0 h1 _x25 _x22
theorem c3573 (_x4 : p 0 4) (_x2 : p 0 2) (_x24 : p 4 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c3571 h t _x24 _x11 _x9 _x26 _x27)
  have h1 : ¬ p 0 1 := fun t => c3559 h t _x11 _x9 _x26 _x27
  have h2 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h3 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 2 7 := fun t => c1920 h _x4 _x2 t _x27 _x26 _x24
  have h6 : ¬ p 3 7 := fun t => c1992 h _x4 h3 t _x27 _x26 _x24
  have h7 : ¬ p 0 7 := fun t => c1478 h t _x4 _x24 _x26 _x11 h0
  have h8 : ¬ p 1 2 := fun t => c728 h _x4 _x2 t _x11 _x26 _x24
  have h9 : p 0 6 := Classical.byContradiction (fun t => c607 h t h1 _x9 h6 h5 h2)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c605 h h7 h1 _x9 t h2 h5)
  have h11 : ¬ p 1 4 := fun t => c1468 h h9 _x4 t h0 _x27 _x26
  have h12 : ¬ p 2 3 := fun t => c3572 h t h10 h8 h6 _x4 _x2 _x24 h3 _x9 h4 _x26
  have h13 : p 3 4 := Classical.byContradiction (fun t => c269 h h7 h1 h11 t h12 h5)
  have h14 : p 1 6 := Classical.byContradiction (fun t => c609 h h7 h1 t h2 h12 h6)
  have h15 : ¬ p 2 5 := fun t => c1548 h h3 _x2 t _x26 _x24 h13
  have h16 : ¬ p 4 5 := fun t => c1122 h h9 h3 h13 t _x11 h14
  exact c2191 h _x9 h8 h15 h16 h4 h6
theorem c3574 (_x18 : p 2 7) (_x2 : p 0 2) (_x24 : p 4 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c3573 h t _x2 _x24 _x11 _x9 _x26 _x27
  have h1 : p 1 7 := Classical.byContradiction (fun t => c3571 h t _x24 _x11 _x9 _x26 _x27)
  have h2 : ¬ p 0 1 := fun t => c3559 h t _x11 _x9 _x26 _x27
  have h3 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h4 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h5 : ¬ p 3 6 := fun t => c1848 h h4 _x2 _x18 _x27 _x26 t
  have h6 : ¬ p 2 4 := fun t => c2480 h h1 _x11 _x26 _x24 t _x18
  exact c141 h h0 h2 _x9 h5 h3 h6
theorem c3575 (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x4 : ¬ p 0 4) (_x2 : p 0 2) (_x1 : ¬ p 0 1) (_x17 : ¬ p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c2315 h t _x9 _x21 _x17 _x18 _x25)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c605 h t _x1 _x9 _x21 _x17 _x18)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c141 h _x4 _x1 _x9 _x21 _x17 t)
  exact c854 h h1 _x2 h2 h0 _x11 _x27
theorem c3576 (_x2 : p 0 2) (_x24 : p 4 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c3571 h t _x24 _x11 _x9 _x26 _x27)
  have h1 : ¬ p 0 1 := fun t => c3559 h t _x11 _x9 _x26 _x27
  have h2 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h3 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 0 4 := fun t => c3573 h t _x2 _x24 _x11 _x9 _x26 _x27
  have h6 : ¬ p 2 7 := fun t => c3574 h t _x2 _x24 _x11 _x9 _x26 _x27
  have h7 : p 1 6 := Classical.byContradiction (fun t => c923 h h5 h1 t h2 h6 h4)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c3575 h t h6 h5 _x2 h1 h2 _x11 _x9 h4 _x27)
  have h9 : ¬ p 0 7 := fun t => c1406 h t h3 h8 _x26 _x11 h0
  have h10 : ¬ p 1 2 := fun t => c416 h h3 _x2 t _x11 _x26 h8
  have h11 : ¬ p 0 5 := fun t => c1404 h t h3 h8 h7 h0 _x27
  have h12 : ¬ p 2 5 := fun t => c432 h h3 _x2 t _x11 h7 h8
  have h13 : p 3 4 := Classical.byContradiction (fun t => c357 h h9 h5 t _x9 h10 h6)
  have h14 : p 3 7 := Classical.byContradiction (fun t => c501 h h11 h1 _x9 t h6 h12)
  exact c2552 h h0 _x11 _x26 _x24 h13 h14
theorem c3577 (_x18 : ¬ p 2 7) (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x13 : p 1 7) (_x24 : p 4 6) (_x1 : ¬ p 0 1) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c255 h _x4 _x1 _x9 t _x18 _x25)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c259 h _x2 _x1 _x9 t _x25 _x18)
  have h2 : ¬ p 3 7 := fun t => c2552 h _x13 _x11 _x26 _x24 h1 t
  have h3 : ¬ p 1 2 := fun t => c2044 h _x11 t h0 h1 _x24 _x26
  exact c291 h _x4 _x2 h3 _x9 h2 _x25
theorem c3578 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x13 : p 1 7) (_x24 : p 4 6) (_x1 : ¬ p 0 1) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c3577 h t _x4 _x2 _x13 _x24 _x1 _x11 _x9 _x25 _x26)
  have h1 : ¬ p 2 4 := fun t => c2480 h _x13 _x11 _x26 _x24 t h0
  have h2 : p 3 6 := Classical.byContradiction (fun t => c141 h _x4 _x1 _x9 t _x17 h1)
  have h3 : ¬ p 2 3 := fun t => c2408 h _x13 _x11 _x26 h2 t h0
  have h4 : ¬ p 0 7 := fun t => c1406 h t _x3 h2 _x26 _x11 _x13
  exact c253 h h4 _x1 _x9 h3 h1 _x25
theorem c3579 (_x24 : p 4 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c3559 h t _x11 _x9 _x26 _x27
  have h1 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 1 7 := Classical.byContradiction (fun t => c3571 h t _x24 _x11 _x9 _x26 _x27)
  have h5 : ¬ p 0 2 := fun t => c3576 h t _x24 _x11 _x9 _x26 _x27
  have h6 : p 0 4 := Classical.byContradiction (fun t => c3578 h t h5 h4 _x24 h0 h1 h2 _x11 _x9 h3 _x26)
  have h7 : ¬ p 3 7 := fun t => c1992 h h6 h2 t _x27 _x26 _x24
  have h8 : ¬ p 0 7 := fun t => c1478 h t h6 _x24 _x26 _x11 h4
  have h9 : p 2 4 := Classical.byContradiction (fun t => c263 h h5 h0 _x9 h7 h3 t)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c633 h h8 h5 h1 t _x9 h7)
  have h11 : ¬ p 2 7 := fun t => c2480 h h4 _x11 _x26 _x24 h9 t
  have h12 : ¬ p 2 5 := fun t => c2490 h h4 h10 _x24 h9 t _x27
  have h13 : ¬ p 0 5 := fun t => c1476 h t h6 _x24 h10 h4 _x27
  exact c501 h h13 h0 _x9 h7 h11 h12
theorem c3580 (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x1 : ¬ p 0 1) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c917 h _x7 _x1 t _x24 _x17 _x18)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c1297 h _x7 _x1 _x9 t _x24 _x25)
  exact c1140 h _x4 _x3 h1 _x26 _x11 h0
theorem c3581 (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x2 : ¬ p 0 2) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3579 h t _x11 _x9 _x26 _x27
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h3 : ¬ p 0 1 := fun t => c3559 h t _x11 _x9 _x26 _x27
  have h4 : p 1 7 := Classical.byContradiction (fun t => c935 h _x2 h3 t h1 h0 h2)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c927 h _x2 h3 t h0 h1 _x18)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c3580 h t _x18 _x4 h0 h3 h2 h5 _x11 _x9 h1 _x26)
  have h8 : ¬ p 3 5 := fun t => c1398 h h7 h5 t _x26 h6 h4
  have h9 : ¬ p 3 6 := fun t => c1402 h h7 h5 t h6 _x11 _x27
  have h10 : ¬ p 4 5 := fun t => c1470 h h7 _x4 t _x26 h6 h4
  exact c2631 h _x18 h2 h9 h8 h10 h1
theorem c3582 (_x7 : p 0 7) (_x4 : p 0 4) (_x2 : ¬ p 0 2) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c3581 h t _x4 _x2 _x11 _x9 _x26 _x27)
  have h1 : ¬ p 4 6 := fun t => c3579 h t _x11 _x9 _x26 _x27
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h4 : ¬ p 0 1 := fun t => c3559 h t _x11 _x9 _x26 _x27
  have h5 : p 1 7 := Classical.byContradiction (fun t => c935 h _x2 h4 t h2 h1 h3)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c139 h _x2 h4 _x9 t h1 h3)
  have h7 : ¬ p 3 6 := fun t => c1994 h _x7 _x4 h6 t _x26 _x27
  have h8 : p 2 4 := Classical.byContradiction (fun t => c143 h _x2 h4 _x9 h7 h1 t)
  exact c3460 h h8 h5 h0 h7 _x7 _x4 _x11 _x9 _x26 _x27
theorem c3583 (_x4 : p 0 4) (_x2 : ¬ p 0 2) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3579 h t _x11 _x9 _x26 _x27
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h3 : ¬ p 0 1 := fun t => c3559 h t _x11 _x9 _x26 _x27
  have h4 : p 1 7 := Classical.byContradiction (fun t => c935 h _x2 h3 t h1 h0 h2)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c3581 h t _x4 _x2 _x11 _x9 _x26 _x27)
  have h7 : ¬ p 0 7 := fun t => c3582 h t _x4 _x2 _x11 _x9 _x26 _x27
  have h8 : p 1 2 := Classical.byContradiction (fun t => c913 h h7 h3 t h2 h0 h1)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c1297 h h7 h3 _x9 t h0 h1)
  have h10 : ¬ p 2 3 := fun t => c2408 h h4 _x11 _x26 h9 t h6
  have h11 : ¬ p 1 4 := fun t => c1140 h _x4 h5 h9 _x26 _x11 t
  have h12 : ¬ p 3 7 := fun t => c2372 h _x11 h8 h6 t h9 _x26
  exact c275 h _x2 h3 h11 h1 h12 h10
theorem c3584 (_x18 : p 2 7) (_x2 : ¬ p 0 2) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c3559 h t _x11 _x9 _x26 _x27
  have h1 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h2 : ¬ p 4 6 := fun t => c3579 h t _x11 _x9 _x26 _x27
  have h3 : ¬ p 0 4 := fun t => c3583 h t _x2 _x11 _x9 _x26 _x27
  have h4 : p 2 3 := Classical.byContradiction (fun t => c135 h h3 h0 _x9 t h1 h2)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : p 1 7 := Classical.byContradiction (fun t => c935 h _x2 h0 t h5 h2 h1)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c139 h _x2 h0 _x9 t h2 h1)
  have h8 : ¬ p 3 6 := fun t => c2408 h h6 _x11 _x26 t h4 _x18
  have h9 : ¬ p 1 4 := fun t => c2256 h _x11 t h7 h4 _x18 _x27
  exact c201 h h3 _x2 h1 h8 _x9 h9
theorem c3585 (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x24 : ¬ p 4 6) (_x1 : ¬ p 0 1) (_x17 : ¬ p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c135 h _x4 _x1 _x9 t _x17 _x24)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c2315 h t _x9 _x21 _x17 _x18 _x25)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c143 h _x2 _x1 _x9 _x21 _x24 t)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c1763 h _x4 _x2 _x17 _x21 t _x25)
  exact c2248 h _x11 h1 h2 h0 h3 _x27
theorem c3586 (_x2 : ¬ p 0 2) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3579 h t _x11 _x9 _x26 _x27
  have h1 : ¬ p 0 1 := fun t => c3559 h t _x11 _x9 _x26 _x27
  have h2 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h3 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : p 1 7 := Classical.byContradiction (fun t => c935 h _x2 h1 t h4 h0 h2)
  have h6 : ¬ p 0 4 := fun t => c3583 h t _x2 _x11 _x9 _x26 _x27
  have h7 : p 2 3 := Classical.byContradiction (fun t => c135 h h6 h1 _x9 t h2 h0)
  have h8 : ¬ p 2 7 := fun t => c3584 h t _x2 _x11 _x9 _x26 _x27
  have h9 : p 3 6 := Classical.byContradiction (fun t => c3585 h t h8 h6 _x2 h0 h1 h2 _x11 _x9 h4 _x27)
  have h10 : ¬ p 0 7 := fun t => c1406 h t h3 h9 _x26 _x11 h5
  have h11 : ¬ p 1 2 := fun t => c2354 h h5 t h7 h9 _x26 _x27
  exact c913 h h10 h1 h11 h2 h0 h4
theorem c3587 (_x18 : ¬ p 2 7) (_x4 : ¬ p 0 4) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c3586 h t _x11 _x9 _x26 _x27)
  have h1 : ¬ p 4 6 := fun t => c3579 h t _x11 _x9 _x26 _x27
  have h2 : ¬ p 0 1 := fun t => c3559 h t _x11 _x9 _x26 _x27
  have h3 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h4 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : p 3 6 := Classical.byContradiction (fun t => c3575 h t _x18 _x4 h0 h2 h3 _x11 _x9 h5 _x27)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c931 h _x4 h2 t _x18 h3 h1)
  have h8 : ¬ p 0 7 := fun t => c1406 h t h4 h6 _x26 _x11 h7
  have h9 : ¬ p 1 2 := fun t => c416 h h4 h0 t _x11 _x26 h6
  exact c913 h h8 h2 h9 h3 h1 h5
theorem c3588 (_x4 : ¬ p 0 4) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c3586 h t _x11 _x9 _x26 _x27)
  have h1 : ¬ p 4 6 := fun t => c3579 h t _x11 _x9 _x26 _x27
  have h2 : ¬ p 0 1 := fun t => c3559 h t _x11 _x9 _x26 _x27
  have h3 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h4 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : p 2 3 := Classical.byContradiction (fun t => c135 h _x4 h2 _x9 t h3 h1)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c3587 h t _x4 _x11 _x9 _x26 _x27)
  have h8 : ¬ p 3 6 := fun t => c1848 h h4 h0 h7 _x27 _x26 t
  have h9 : ¬ p 0 6 := fun t => c1852 h t h4 h6 h7 _x27 _x26
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1297 h t h2 _x9 h8 h1 h5)
  have h11 : p 2 4 := Classical.byContradiction (fun t => c141 h _x4 h2 _x9 h8 h3 t)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c1353 h h9 _x4 h5 t _x9 h8)
  have h13 : ¬ p 4 5 := fun t => c858 h h10 h0 h11 t _x11 h12
  have h14 : ¬ p 3 5 := fun t => c546 h h10 h0 h6 t _x11 h12
  have h15 : ¬ p 1 2 := fun t => c574 h h10 h4 h6 t _x11 _x27
  exact c2083 h _x9 h15 h3 h1 h13 h14
theorem c3589 (_x13 : p 1 7) (_x10 : ¬ p 1 4) (_x21 : ¬ p 3 6) (_x18 : p 2 7) (_x4 : p 0 4) (_x2 : p 0 2) (_x1 : ¬ p 0 1) (_x3 : p 0 3) (_x11 : p 1 5) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 0 6 := fun t => c1024 h t _x2 _x18 _x13 _x11 _x26
  have h1 : ¬ p 3 5 := fun t => c560 h _x3 _x2 _x18 _x13 _x11 t
  have h2 : ¬ p 4 5 := fun t => c872 h _x4 _x2 _x18 _x13 _x11 t
  exact c1073 h h0 _x1 _x10 h2 h1 _x21
theorem c3590 (_x18 : p 2 7) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c3588 h t _x11 _x9 _x26 _x27)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c3586 h t _x11 _x9 _x26 _x27)
  have h2 : ¬ p 4 6 := fun t => c3579 h t _x11 _x9 _x26 _x27
  have h3 : ¬ p 0 1 := fun t => c3559 h t _x11 _x9 _x26 _x27
  have h4 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h5 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h6 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h7 : ¬ p 3 6 := fun t => c1848 h h5 h1 _x18 _x27 _x26 t
  have h8 : ¬ p 1 4 := fun t => c876 h h0 h1 _x18 _x27 _x11 t
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1297 h t h3 _x9 h7 h2 h6)
  have h10 : ¬ p 1 7 := fun t => c3589 h t h8 h7 _x18 h0 h1 h3 h5 _x11 _x26
  have h11 : p 2 3 := Classical.byContradiction (fun t => c2305 h h10 _x9 t h4 h2 h6)
  have h12 : p 2 4 := Classical.byContradiction (fun t => c2313 h h10 _x9 h7 h4 t h6)
  have h13 : ¬ p 4 5 := fun t => c1692 h h0 h5 h11 _x18 _x27 t
  have h14 : ¬ p 1 2 := fun t => c574 h h9 h5 h11 t _x11 _x27
  have h15 : ¬ p 3 5 := fun t => c1708 h h0 h5 t _x27 _x18 h12
  exact c2083 h _x9 h14 h4 h2 h13 h15
theorem c3591 (_x10 : p 1 4) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h2 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h3 : ¬ p 0 1 := fun t => c3559 h t _x11 _x9 _x26 _x27
  have h4 : ¬ p 4 6 := fun t => c3579 h t _x11 _x9 _x26 _x27
  have h5 : p 0 4 := Classical.byContradiction (fun t => c3588 h t _x11 _x9 _x26 _x27)
  have h6 : ¬ p 2 7 := fun t => c3590 h t _x11 _x9 _x26 _x27
  have h7 : p 0 7 := Classical.byContradiction (fun t => c3580 h t h6 h5 h4 h3 h2 h1 _x11 _x9 h0 _x26)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c3586 h t _x11 _x9 _x26 _x27)
  have h9 : ¬ p 3 7 := fun t => c1260 h h5 h1 t _x27 _x11 _x10
  have h10 : ¬ p 2 4 := fun t => c854 h h7 h8 t _x10 _x11 _x27
  have h11 : ¬ p 1 6 := fun t => c1466 h h7 h5 _x10 t _x26 _x27
  exact c2323 h h11 _x9 h9 h0 h10 h2
theorem c3592 (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c3493 h t _x11 _x9 _x26 _x27)
  have h2 : ¬ p 2 6 := fun t => c3533 h t _x11 _x9 _x26 _x27
  have h3 : ¬ p 0 1 := fun t => c3559 h t _x11 _x9 _x26 _x27
  have h4 : ¬ p 4 6 := fun t => c3579 h t _x11 _x9 _x26 _x27
  have h5 : p 0 2 := Classical.byContradiction (fun t => c3586 h t _x11 _x9 _x26 _x27)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c3588 h t _x11 _x9 _x26 _x27)
  have h7 : ¬ p 2 7 := fun t => c3590 h t _x11 _x9 _x26 _x27
  have h8 : p 0 7 := Classical.byContradiction (fun t => c3580 h t h7 h6 h4 h3 h2 h1 _x11 _x9 h0 _x26)
  have h9 : ¬ p 1 4 := fun t => c3591 h t _x11 _x9 _x26 _x27
  have h10 : p 0 6 := Classical.byContradiction (fun t => c919 h t h3 h9 h0 h7 h2)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c2315 h h9 _x9 t h2 h7 h0)
  have h12 : p 3 7 := Classical.byContradiction (fun t => c2321 h h9 _x9 t h7 h2 h4)
  have h13 : ¬ p 4 5 := fun t => c2000 h h10 h6 t _x27 h12 h11
  have h14 : ¬ p 1 6 := fun t => c1402 h h8 h1 h11 t _x11 _x27
  have h15 : ¬ p 3 4 := fun t => c1994 h h8 h6 t h11 _x26 _x27
  have h16 : ¬ p 2 5 := fun t => c1832 h h10 h5 t _x27 h12 h11
  exact c2105 h h14 _x9 h15 h13 h16 h2
theorem c3593 (_x7 : p 0 7) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : ¬ p 2 3 := fun t => c1826 h _x7 _x2 t _x21 _x26 _x27
  have h3 : ¬ p 3 4 := fun t => c1994 h _x7 _x4 t _x21 _x26 _x27
  have h4 : p 4 5 := Classical.byContradiction (fun t => c2217 h h0 _x9 h2 _x18 h1 t)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c2311 h t _x9 h3 h1 _x18 _x17)
  have h6 : ¬ p 1 2 := fun t => c732 h _x4 _x2 t h5 _x26 h4
  have h7 : ¬ p 3 7 := fun t => c1998 h _x7 _x4 h4 _x26 _x21 t
  have h8 : ¬ p 4 6 := fun t => c1978 h _x7 _x3 _x21 t h4 _x27
  exact c2295 h _x9 h6 _x17 h8 h1 h7
theorem c3594 (_x23 : p 4 5) (_x24 : p 4 6) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x3 : p 0 3) (_x2 : p 0 2) (_x21 : p 3 6) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 2 3 := fun t => c1524 h _x4 _x2 t _x21 _x26 _x23
  have h1 : ¬ p 2 5 := fun t => c1544 h _x3 _x2 t _x23 _x24 _x21
  exact c2267 h _x11 _x10 _x25 _x22 h0 h1
theorem c3595 (_x22 : ¬ p 3 7) (_x17 : ¬ p 2 6) (_x10 : ¬ p 1 4) (_x3 : p 0 3) (_x2 : p 0 2) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c2321 h _x10 _x9 _x22 _x18 _x17 t)
  have h1 : ¬ p 4 5 := fun t => c3594 h t h0 _x22 _x10 _x3 _x2 _x21 _x4 _x11 _x25 _x26
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2239 h _x10 _x9 _x22 _x18 t h1)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2217 h _x11 _x9 t _x18 _x25 h1)
  exact c1568 h _x4 _x3 h3 h2 _x26 h0
theorem c3596 (_x17 : ¬ p 2 6) (_x10 : ¬ p 1 4) (_x3 : p 0 3) (_x2 : p 0 2) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : ¬ p 0 7 := fun t => c3593 h t _x17 _x3 _x2 _x21 _x18 _x4 _x9 _x26 _x27
  have h3 : p 3 7 := Classical.byContradiction (fun t => c3595 h t _x17 _x10 _x3 _x2 _x21 _x18 _x4 h0 _x9 h1 _x26)
  have h4 : ¬ p 4 6 := fun t => c1992 h _x4 _x3 h3 _x27 _x26 t
  have h5 : p 0 1 := Classical.byContradiction (fun t => c917 h h2 t _x10 h4 _x17 _x18)
  have h6 : ¬ p 1 7 := fun t => c1392 h _x3 h5 t _x27 _x26 _x21
  have h7 : p 2 5 := Classical.byContradiction (fun t => c2469 h h6 h0 t _x17 h4 h1)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c2309 h h6 _x9 t h4 _x17 _x18)
  exact c1546 h _x4 _x2 h7 _x26 _x21 h8
theorem c3597 (_x16 : p 2 5) (_x22 : ¬ p 3 7) (_x17 : p 2 6) (_x3 : p 0 3) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 4 5 := fun t => c1592 h _x4 _x3 _x21 _x17 _x16 t
  have h1 : ¬ p 2 4 := fun t => c1596 h _x4 _x3 _x21 _x26 _x16 t
  exact c2237 h _x11 _x9 _x22 _x18 h1 h0
theorem c3598 (_x10 : ¬ p 1 4) (_x3 : p 0 3) (_x2 : p 0 2) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 2 6 := Classical.byContradiction (fun t => c3596 h t _x10 _x3 _x2 _x21 _x18 _x4 _x9 _x26 _x27)
  have h3 : ¬ p 3 7 := fun t => c1840 h _x3 _x2 h2 _x26 _x27 t
  have h4 : ¬ p 2 5 := fun t => c3597 h t h3 h2 _x3 _x21 _x18 _x4 h0 _x9 _x26
  have h5 : p 2 4 := Classical.byContradiction (fun t => c2241 h h0 _x9 h3 h1 t h4)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c2231 h _x10 _x9 t h4 _x18 h1)
  exact c1588 h _x4 _x3 h6 _x26 h2 h5
theorem c3599 (_x17 : p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c3598 h t _x3 _x2 _x21 _x18 _x4 _x9 _x26 _x27)
  have h1 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 1 2 := fun t => c228 h _x4 _x3 _x21 _x17 t h0
  have h4 : ¬ p 3 7 := fun t => c1840 h _x3 _x2 _x17 _x26 _x27 t
  have h5 : ¬ p 2 5 := fun t => c3597 h t h4 _x17 _x3 _x21 _x18 _x4 h1 _x9 _x26
  have h6 : p 2 4 := Classical.byContradiction (fun t => c2241 h h1 _x9 h4 h2 t h5)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c2191 h _x9 h3 h5 t h2 h4)
  exact c1532 h _x3 _x2 h6 h7 _x26 _x21
theorem c3600 (_x15 : p 2 4) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x3 : p 0 3) (_x2 : p 0 2) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x11 : ¬ p 1 5) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 1 6 := fun t => c192 h _x3 _x2 _x15 _x10 t _x21
  have h1 : ¬ p 4 5 := fun t => c1532 h _x3 _x2 _x15 t _x26 _x21
  exact c2475 h h0 _x11 h1 _x25 _x18 _x17
theorem c3601 (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x2 : p 0 2) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c2323 h t _x9 _x22 _x25 _x15 _x17)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2241 h _x11 _x9 _x22 _x25 _x15 t)
  exact c748 h _x4 _x2 h1 _x26 h0 _x10
theorem c3602 (_x16 : p 2 5) (_x3 : p 0 3) (_x2 : p 0 2) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h2 : p 1 4 := Classical.byContradiction (fun t => c3598 h t _x3 _x2 _x21 _x18 _x4 _x9 _x26 _x27)
  have h3 : ¬ p 2 6 := fun t => c3599 h t _x3 _x2 _x21 _x18 _x4 _x9 _x26 _x27
  have h4 : ¬ p 2 4 := fun t => c3600 h t h3 h2 _x3 _x2 _x21 _x18 h1 h0 _x26
  have h5 : p 3 7 := Classical.byContradiction (fun t => c3601 h t h4 h3 h2 _x2 _x4 h1 _x9 h0 _x26)
  have h6 : ¬ p 4 6 := fun t => c1992 h _x4 _x3 h5 _x27 _x26 t
  have h7 : ¬ p 1 7 := fun t => c868 h _x4 _x2 _x16 _x27 t h2
  have h8 : ¬ p 3 4 := fun t => c1546 h _x4 _x2 _x16 _x26 _x21 t
  exact c2309 h h7 _x9 h8 h6 h3 _x18
theorem c3603 (_x3 : p 0 3) (_x2 : p 0 2) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 1 4 := Classical.byContradiction (fun t => c3598 h t _x3 _x2 _x21 _x18 _x4 _x9 _x26 _x27)
  have h3 : ¬ p 2 6 := fun t => c3599 h t _x3 _x2 _x21 _x18 _x4 _x9 _x26 _x27
  have h4 : ¬ p 2 4 := fun t => c3600 h t h3 h2 _x3 _x2 _x21 _x18 h0 h1 _x26
  have h5 : p 3 7 := Classical.byContradiction (fun t => c3601 h t h4 h3 h2 _x2 _x4 h0 _x9 h1 _x26)
  have h6 : ¬ p 4 6 := fun t => c1992 h _x4 _x3 h5 _x27 _x26 t
  have h7 : ¬ p 2 5 := fun t => c3602 h t _x3 _x2 _x21 _x18 _x4 _x9 _x26 _x27
  have h8 : p 3 4 := Classical.byContradiction (fun t => c2227 h h0 _x9 t h1 _x18 h7)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c2469 h t h0 h7 h3 h6 h1)
  exact c2522 h h9 h2 h8 _x21 _x26 _x27
theorem c3604 (_x16 : ¬ p 2 5) (_x3 : ¬ p 0 3) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 0 7 := Classical.byContradiction (fun t => c569 h t _x3 _x9 h0 _x16 _x18)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c2227 h h0 _x9 t h1 _x18 _x16)
  exact c1994 h h2 _x4 h3 _x21 _x26 _x27
theorem c3605 (_x17 : ¬ p 2 6) (_x19 : ¬ p 3 4) (_x16 : p 2 5) (_x3 : ¬ p 0 3) (_x2 : p 0 2) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c2311 h t _x9 _x19 _x25 _x18 _x17)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c1783 h t _x3 _x19 _x25 _x18 _x17)
  have h2 : ¬ p 1 7 := fun t => c1016 h h1 _x2 _x16 _x27 t h0
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1243 h t _x3 _x19 _x25 h2 _x11)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c2309 h h2 _x9 _x19 t _x17 _x18)
  have h5 : ¬ p 1 2 := fun t => c778 h h3 _x4 h4 h0 t _x16
  have h6 : ¬ p 3 5 := fun t => c1540 h _x4 _x2 _x16 t _x21 h4
  exact c2201 h _x11 h5 _x18 _x25 _x19 h6
theorem c3606 (_x24 : p 4 6) (_x2 : p 0 2) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h2 : ¬ p 0 3 := fun t => c3603 h t _x2 _x21 _x18 _x4 _x9 _x26 _x27
  have h3 : p 2 5 := Classical.byContradiction (fun t => c3604 h t h2 _x21 _x18 _x4 _x9 _x26 _x27)
  have h4 : ¬ p 3 4 := fun t => c1546 h _x4 _x2 h3 _x26 _x21 t
  have h5 : p 2 6 := Classical.byContradiction (fun t => c3605 h t h4 h3 h2 _x2 _x21 _x18 _x4 h1 _x9 h0 _x27)
  have h6 : ¬ p 3 5 := fun t => c1540 h _x4 _x2 h3 t _x21 _x24
  have h7 : ¬ p 0 7 := fun t => c1930 h t _x4 _x24 h5 h3 _x27
  have h8 : p 1 2 := Classical.byContradiction (fun t => c2201 h h1 t _x18 h0 h4 h6)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c1245 h h7 h2 h6 h1 t h0)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c1285 h h7 t h1 _x9 h4 h0)
  exact c760 h h10 _x4 h9 h8 h5 _x26
theorem c3607 (_x5 : p 0 5) (_x20 : ¬ p 3 5) (_x8 : p 1 2) (_x24 : ¬ p 4 6) (_x17 : p 2 6) (_x16 : p 2 5) (_x3 : ¬ p 0 3) (_x2 : p 0 2) (_x21 : p 3 6) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 1 4 := fun t => c760 h _x5 _x4 t _x8 _x17 _x26
  have h2 : ¬ p 3 7 := fun t => c1836 h _x5 _x2 _x17 _x21 t _x27
  have h3 : p 0 6 := Classical.byContradiction (fun t => c1125 h t _x3 _x20 _x11 h1 _x24)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c1245 h t _x3 _x20 _x11 h1 h0)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c2543 h t _x11 _x20 h2 h0 _x24)
  exact c1046 h h4 h3 h5 _x8 _x16 _x27
theorem c3608 (_x5 : ¬ p 0 5) (_x8 : p 1 2) (_x24 : ¬ p 4 6) (_x19 : ¬ p 3 4) (_x3 : ¬ p 0 3) (_x2 : p 0 2) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 1 7 := Classical.byContradiction (fun t => c1243 h _x5 _x3 _x19 h1 t h0)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c1165 h t _x5 h0 _x9 _x19 _x24)
  exact c1012 h h3 _x2 _x8 h2 _x27 _x26
theorem c3609 (_x8 : p 1 2) (_x2 : p 0 2) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c3606 h t _x2 _x21 _x18 _x4 _x9 _x26 _x27
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h3 : ¬ p 0 3 := fun t => c3603 h t _x2 _x21 _x18 _x4 _x9 _x26 _x27
  have h4 : p 2 5 := Classical.byContradiction (fun t => c3604 h t h3 _x21 _x18 _x4 _x9 _x26 _x27)
  have h5 : ¬ p 3 4 := fun t => c1546 h _x4 _x2 h4 _x26 _x21 t
  have h6 : p 2 6 := Classical.byContradiction (fun t => c3605 h t h5 h4 h3 _x2 _x21 _x18 _x4 h2 _x9 h1 _x27)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c3608 h t _x8 h0 h5 h3 _x2 _x9 _x26 _x27)
  have h8 : ¬ p 1 4 := fun t => c760 h h7 _x4 t _x8 h6 _x26
  have h9 : p 3 5 := Classical.byContradiction (fun t => c3607 h h7 t _x8 h0 h6 h4 h3 _x2 _x21 _x4 h2 _x26 _x27)
  have h10 : ¬ p 2 4 := fun t => c1604 h h7 _x4 t h6 _x21 h9
  have h11 : ¬ p 0 7 := fun t => c1834 h t _x2 h6 _x21 h9 _x27
  exact c329 h h11 h3 _x9 h8 h10 _x18
theorem c3610 (_x2 : p 0 2) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : ¬ p 0 3 := fun t => c3603 h t _x2 _x21 _x18 _x4 _x9 _x26 _x27
  have h3 : p 2 5 := Classical.byContradiction (fun t => c3604 h t h2 _x21 _x18 _x4 _x9 _x26 _x27)
  have h4 : ¬ p 3 4 := fun t => c1546 h _x4 _x2 h3 _x26 _x21 t
  have h5 : p 2 6 := Classical.byContradiction (fun t => c3605 h t h4 h3 h2 _x2 _x21 _x18 _x4 h0 _x9 h1 _x27)
  have h6 : ¬ p 1 2 := fun t => c3609 h t _x2 _x21 _x18 _x4 _x9 _x26 _x27
  have h7 : p 3 5 := Classical.byContradiction (fun t => c2201 h h0 h6 _x18 h1 h4 t)
  have h8 : ¬ p 0 7 := fun t => c1834 h t _x2 h5 _x21 h7 _x27
  have h9 : ¬ p 4 5 := fun t => c1552 h _x4 _x2 h5 _x21 h7 t
  exact c1229 h h8 h2 _x9 h0 h9 h1
theorem c3611 (_x8 : ¬ p 1 2) (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x16 : p 2 5) (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 0 1 := Classical.byContradiction (fun t => c259 h _x2 t _x9 _x19 h0 _x18)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c289 h t _x2 _x8 _x9 _x19 h0)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c299 h _x3 _x2 _x8 t h0 _x19)
  have h4 : ¬ p 2 4 := fun t => c1922 h h2 _x4 t _x17 _x26 _x27
  have h5 : ¬ p 1 6 := fun t => c994 h h2 h1 t _x17 _x16 _x27
  have h6 : ¬ p 0 6 := fun t => c3475 h h3 h1 t _x18 _x17 _x4 _x3 _x9 _x26 _x27
  exact c223 h h6 _x3 _x19 h4 _x8 h5
theorem c3612 (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x16 : p 2 5) (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 1 4 := Classical.byContradiction (fun t => c323 h _x3 _x2 _x18 h0 t _x9)
  have h2 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h3 : p 1 2 := Classical.byContradiction (fun t => c3611 h t _x17 _x19 _x16 _x3 _x2 _x18 _x4 _x9 _x26 _x27)
  have h4 : ¬ p 0 5 := fun t => c760 h t _x4 h1 h3 _x17 _x26
  have h5 : ¬ p 0 7 := fun t => c878 h t _x4 h1 h3 _x16 _x27
  exact c1285 h h5 h4 h2 _x9 _x19 h0
theorem c3613 (_x19 : ¬ p 3 4) (_x16 : p 2 5) (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 1 4 := Classical.byContradiction (fun t => c323 h _x3 _x2 _x18 h0 t _x9)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c259 h _x2 t _x9 _x19 h0 _x18)
  have h3 : ¬ p 2 6 := fun t => c3612 h t _x19 _x16 _x3 _x2 _x18 _x4 _x9 _x26 _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c2311 h t _x9 _x19 h0 _x18 h3)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c1783 h t _x3 _x19 h0 _x18 h3)
  have h6 : ¬ p 2 4 := fun t => c718 h _x4 h2 h4 _x26 _x16 t
  have h7 : ¬ p 1 7 := fun t => c1468 h h5 _x4 h1 t _x27 _x26
  exact c315 h _x3 _x2 h6 h0 h7 _x9
theorem c3614 (_x3 : ¬ p 0 3) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c3610 h t _x21 _x18 _x4 _x9 _x26 _x27
  have h1 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 2 5 := Classical.byContradiction (fun t => c3604 h t _x3 _x21 _x18 _x4 _x9 _x26 _x27)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c323 h _x3 h0 _x18 h2 t _x9)
  have h5 : p 3 4 := Classical.byContradiction (fun t => c3613 h t h3 _x3 h0 _x18 _x4 _x9 _x26 _x27)
  have h6 : ¬ p 1 7 := fun t => c2522 h t h4 h5 _x21 _x26 _x27
  have h7 : ¬ p 0 7 := fun t => c1994 h t _x4 h5 _x21 _x26 _x27
  have h8 : ¬ p 1 2 := fun t => c2074 h h4 t h3 _x26 _x21 h5
  have h9 : p 3 5 := Classical.byContradiction (fun t => c559 h _x3 h0 _x18 h6 h1 t)
  have h10 : p 2 4 := Classical.byContradiction (fun t => c315 h _x3 h0 t h2 h6 _x9)
  have h11 : ¬ p 1 6 := fun t => c2130 h t h4 h10 h3 h9 _x21
  have h12 : ¬ p 0 6 := fun t => c1602 h t _x4 h10 h3 h9 _x21
  have h13 : p 2 6 := Classical.byContradiction (fun t => c645 h h7 _x3 _x9 h11 t _x18)
  have h14 : p 3 7 := Classical.byContradiction (fun t => c659 h h12 _x3 t _x18 h8 h11)
  exact c2596 h h13 h10 h5 h14 _x27 _x26
end A5.SixCert
