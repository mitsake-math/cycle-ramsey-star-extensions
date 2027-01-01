import A5Cert31
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c6449 (_x2 : p 0 2) (_x7 : p 0 7) (_x6 : ¬ p 0 6) (_x9 : p 1 3) (_x14 : p 2 3) (_x23 : ¬ p 4 5) (_x19 : ¬ p 3 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : ¬ p 1 5 := fun t => c542 h _x7 _x2 _x14 _x9 t _x27
  exact c1121 h _x6 h0 _x19 _x23 h1 _x12
theorem c6450 (_x7 : p 0 7) (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x25 : ¬ p 4 7) (_x9 : p 1 3) (_x14 : p 2 3) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c6442 h t _x19 _x15 _x12 _x27
  have h1 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 0 2 := fun t => c6449 h t _x7 _x6 _x9 _x14 h0 _x19 _x12 _x27
  have h4 : p 0 1 := Classical.byContradiction (fun t => c719 h h3 t _x12 h2 h0 _x15)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c1913 h _x6 h3 t _x25 h0 h2)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c747 h h1 h3 t h2 _x12 _x10)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c1525 h _x6 h3 _x15 _x19 t h2)
  exact c498 h _x7 h4 _x9 h7 h6 h5
theorem c6451 (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x25 : ¬ p 4 7) (_x13 : p 1 7) (_x9 : p 1 3) (_x14 : p 2 3) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c6442 h t _x19 _x15 _x12 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 0 7 := fun t => c6450 h t _x6 _x10 _x25 _x9 _x14 _x19 _x15 _x12 _x27
  have h3 : p 3 5 := Classical.byContradiction (fun t => c2037 h h2 _x6 h1 t _x19 _x25)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c1453 h h2 t _x12 h1 h0 _x25)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c1967 h h2 _x6 h1 h0 _x15 t)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c1493 h h2 t h1 _x12 _x10 _x25)
  exact c518 h h6 h4 _x13 h5 _x14 h3
theorem c6452 (_x9 : p 1 3) (_x22 : p 3 7) (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c6445 h t _x22 _x17 _x19 _x15 _x12 _x27)
  have h1 : ¬ p 4 5 := fun t => c6442 h t _x19 _x15 _x12 _x27
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 1 7 := Classical.byContradiction (fun t => c6448 h t _x9 h0 _x22 _x17 h1 _x15 _x12 _x27)
  have h5 : ¬ p 4 7 := fun t => c2306 h h4 _x9 h0 _x17 h2 t
  have h6 : ¬ p 1 4 := fun t => c2334 h h4 t h2 _x17 h0 _x22
  have h7 : p 0 6 := Classical.byContradiction (fun t => c6451 h t h6 h5 h4 _x9 h0 _x19 _x15 _x12 _x27)
  have h8 : ¬ p 0 5 := fun t => c1884 h h7 t _x27 _x22 h0 _x17
  have h9 : ¬ p 0 7 := fun t => c668 h t h7 _x17 h0 _x9 h4
  exact c1493 h h9 h8 h3 _x12 h6 h5
theorem c6453 (_x22 : p 3 7) (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c6442 h t _x19 _x15 _x12 _x27
  have h1 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 2 3 := Classical.byContradiction (fun t => c6445 h t _x22 _x17 _x19 _x15 _x12 _x27)
  have h4 : ¬ p 1 3 := fun t => c6452 h t _x22 _x17 _x19 _x15 _x12 _x27
  have h5 : p 0 3 := Classical.byContradiction (fun t => c1115 h h1 t h4 _x12 h2 h0)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c1151 h t h1 _x19 h4 _x12 h2)
  have h7 : ¬ p 0 2 := fun t => c5541 h h5 t
  have h8 : ¬ p 0 6 := fun t => c1884 h t h6 _x27 _x22 h3 _x17
  exact c193 h h8 h7 _x15 _x19 h4 _x12
theorem c6454 (_x9 : ¬ p 1 3) (_x14 : p 2 3) (_x13 : p 1 7) (_x23 : ¬ p 4 5) (_x19 : ¬ p 3 4) (_x4 : ¬ p 0 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c1115 h _x4 t _x9 _x12 h0 _x23)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c1151 h t _x4 _x19 _x9 _x12 h0)
  have h3 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h4 : ¬ p 1 2 := fun t => c576 h h2 h1 _x14 t _x13 _x27
  exact c731 h _x4 h3 h4 _x12 h0 _x23
theorem c6455 (_x5 : p 0 5) (_x9 : p 1 3) (_x14 : p 2 3) (_x13 : p 1 7) (_x22 : ¬ p 3 7) (_x17 : p 2 6) (_x23 : ¬ p 4 5) (_x4 : ¬ p 0 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 4 7 := fun t => c2306 h _x13 _x9 _x14 _x17 h0 t
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 0 2 := fun t => c544 h _x5 t _x14 _x9 _x13 _x27
  have h4 : p 1 2 := Classical.byContradiction (fun t => c731 h _x4 h3 t _x12 h2 _x23)
  have h5 : ¬ p 0 3 := fun t => c576 h _x5 t _x14 h4 _x13 _x27
  have h6 : ¬ p 0 6 := fun t => c1042 h t _x5 _x27 _x13 h4 _x17
  exact c1985 h h6 h5 _x22 h1 _x23 h2
theorem c6456 (_x14 : p 2 3) (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c6442 h t _x19 _x15 _x12 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 3 7 := fun t => c6453 h t _x17 _x19 _x15 _x12 _x27
  have h3 : p 1 7 := Classical.byContradiction (fun t => c2567 h t _x12 h1 h0 _x19 h2)
  have h4 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c6454 h t _x14 h3 h0 _x19 h4 _x12 _x27)
  have h7 : ¬ p 4 7 := fun t => c2306 h h3 h6 _x14 _x17 h5 t
  have h8 : ¬ p 0 5 := fun t => c6455 h t h6 _x14 h3 h2 _x17 h0 h4 _x12 _x27
  have h9 : p 1 2 := Classical.byContradiction (fun t => c767 h h8 h4 _x15 t _x12 h1)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c2009 h h8 h4 h7 h2 t h1)
  have h11 : ¬ p 2 5 := fun t => c2386 h h3 h6 h10 _x17 t _x27
  have h12 : ¬ p 3 5 := fun t => c2362 h h3 h9 _x17 h10 t _x27
  have h13 : p 0 1 := Classical.byContradiction (fun t => c717 h h4 t _x12 h1 h11 _x15)
  have h14 : p 0 3 := Classical.byContradiction (fun t => c1713 h h8 t h2 h7 _x15 h11)
  have h15 : p 1 4 := Classical.byContradiction (fun t => c2535 h _x12 t h7 h2 h12 h1)
  exact c154 h h14 h13 h15 h5 _x17 _x14
theorem c6457 (_x17 : p 2 6) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c6442 h t _x19 _x15 _x12 _x27
  have h1 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 3 7 := fun t => c6453 h t _x17 _x19 _x15 _x12 _x27
  have h4 : p 1 7 := Classical.byContradiction (fun t => c2567 h t _x12 h2 h0 _x19 h3)
  have h5 : ¬ p 2 3 := fun t => c6456 h t _x17 _x19 _x15 _x12 _x27
  have h6 : p 1 2 := Classical.byContradiction (fun t => c2041 h _x12 t h5 _x19 h0 h2)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c2089 h _x12 t h5 _x15 h0 h2)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c6444 h t h5 h0 _x19 _x15 h2)
  have h9 : ¬ p 0 5 := fun t => c1042 h h8 t _x27 h4 h6 _x17
  have h10 : p 3 6 := Classical.byContradiction (fun t => c1599 h h9 h1 _x15 h5 t h2)
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1749 h t h9 h0 _x15 h5 h3)
  have h12 : ¬ p 2 5 := fun t => c2386 h h4 h7 h10 _x17 t _x27
  have h13 : ¬ p 2 7 := fun t => c670 h h11 h8 h10 h7 h6 t
  exact c1731 h h9 h1 _x19 h3 h13 h12
theorem c6458 (_x14 : ¬ p 2 3) (_x13 : p 1 7) (_x22 : ¬ p 3 7) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x23 : ¬ p 4 5) (_x19 : ¬ p 3 4) (_x4 : ¬ p 0 4) (_x15 : ¬ p 2 4) (_x24 : p 4 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c1571 h _x4 t _x14 _x17 _x26 _x23)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c6444 h t _x14 _x23 _x19 _x15 _x26)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c2585 h _x17 _x14 _x22 t _x23 _x26)
  exact c1324 h h1 h0 _x9 _x13 h2 _x24
theorem c6459 (_x3 : p 0 3) (_x6 : p 0 6) (_x14 : p 2 3) (_x13 : p 1 7) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x23 : ¬ p 4 5) (_x4 : ¬ p 0 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : ¬ p 4 7 := fun t => c1324 h _x6 _x3 _x9 _x13 t h0
  have h4 : p 1 2 := Classical.byContradiction (fun t => c731 h _x4 h2 t _x12 h1 _x23)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1909 h t h2 _x17 h1 _x23 h3)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c751 h _x4 h2 _x17 _x12 t _x23)
  exact c574 h h5 _x3 _x14 h4 h6 _x27
theorem c6460 (_x3 : ¬ p 0 3) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h2 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h3 : ¬ p 4 5 := fun t => c6442 h t _x19 _x15 _x12 _x27
  have h4 : ¬ p 2 6 := fun t => c6457 h t _x19 _x15 _x12 _x27
  have h5 : p 1 3 := Classical.byContradiction (fun t => c6422 h t h4 _x19 h2 _x15 _x12)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c2343 h t _x12 h4 _x15 _x19 _x22)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c6458 h t h6 _x22 h5 h4 h3 _x19 h2 _x15 h1 h0)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c2639 h t h4 h0 h3 _x19 _x22)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c159 h _x3 t _x12 h4 _x15 _x19)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c1575 h t _x3 _x19 _x15 h4 h0)
  exact c496 h h10 h9 h5 h7 h8 _x27
theorem c6461 (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h1 : ¬ p 2 6 := fun t => c6457 h t _x19 _x15 _x12 _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c6422 h t h1 _x19 h0 _x15 _x12)
  have h3 : ¬ p 4 5 := fun t => c6442 h t _x19 _x15 _x12 _x27
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 1 7 := Classical.byContradiction (fun t => c2343 h t _x12 h1 _x15 _x19 _x22)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c6458 h t h6 _x22 h2 h1 h3 _x19 h0 _x15 h4 h5)
  have h8 : p 0 3 := Classical.byContradiction (fun t => c6460 h t _x22 _x19 _x15 _x12 _x27)
  have h9 : ¬ p 0 2 := fun t => c5541 h h8 t
  have h10 : ¬ p 0 6 := fun t => c6459 h h8 t h7 h6 h2 h1 h3 h0 _x12 _x27
  have h11 : p 1 2 := Classical.byContradiction (fun t => c731 h h0 h9 t _x12 h5 h3)
  have h12 : p 1 5 := Classical.byContradiction (fun t => c751 h h0 h9 h1 _x12 t h3)
  have h13 : p 0 7 := Classical.byContradiction (fun t => c1815 h t h10 h1 _x15 _x19 _x22)
  exact c574 h h13 h8 h7 h11 h12 _x27
theorem c6462 (_x3 : p 0 3) (_x14 : p 2 3) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c6457 h t _x19 _x15 _x12 _x27
  have h1 : ¬ p 4 5 := fun t => c6442 h t _x19 _x15 _x12 _x27
  have h2 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : p 1 2 := Classical.byContradiction (fun t => c731 h h2 h4 t _x12 h3 h1)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c719 h h4 t _x12 h3 h1 _x15)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c1557 h h2 h4 h0 h3 t _x19)
  have h8 : ¬ p 0 7 := fun t => c482 h t h6 h5 _x14 h7 _x27
  have h9 : ¬ p 2 7 := fun t => c492 h _x3 h6 h5 t _x27 h7
  exact c1925 h h8 h2 h1 h3 h0 h9
theorem c6463 (_x14 : p 2 3) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c6461 h t _x19 _x15 _x12 _x27)
  have h1 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h2 : ¬ p 2 6 := fun t => c6457 h t _x19 _x15 _x12 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c6422 h t h2 _x19 h1 _x15 _x12)
  have h4 : ¬ p 4 5 := fun t => c6442 h t _x19 _x15 _x12 _x27
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 0 3 := fun t => c6462 h t _x14 _x19 _x15 _x12 _x27
  have h7 : p 0 5 := Classical.byContradiction (fun t => c1575 h t h6 _x19 _x15 h2 h5)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c1559 h h6 t h2 h5 h4 _x19)
  have h9 : ¬ p 1 5 := fun t => c6377 h h4 h6 t h2 _x14 _x19 _x15 _x12 _x27
  have h10 : ¬ p 1 7 := fun t => c544 h h7 h8 _x14 h3 t _x27
  have h11 : ¬ p 4 7 := fun t => c5571 h h7 t h0 h3 h5 h8
  exact c2477 h h10 h9 h5 h2 _x15 h11
theorem c6464 (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 4 5 := fun t => c6442 h t _x19 _x15 _x12 _x27
  have h3 : ¬ p 2 6 := fun t => c6457 h t _x19 _x15 _x12 _x27
  have h4 : p 3 7 := Classical.byContradiction (fun t => c6461 h t _x19 _x15 _x12 _x27)
  have h5 : ¬ p 2 3 := fun t => c6463 h t _x19 _x15 _x12 _x27
  have h6 : p 0 3 := Classical.byContradiction (fun t => c1571 h h0 t h5 h3 h1 h2)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c157 h h0 t _x12 h3 h5 _x19)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c6444 h t h5 h2 _x19 _x15 h1)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c2159 h _x12 t h2 _x19 h5 h3)
  have h10 : ¬ p 0 2 := fun t => c5541 h h6 t
  have h11 : ¬ p 3 6 := fun t => c1376 h h8 h7 h9 _x27 h4 t
  exact c1523 h h0 h10 h5 h11 h1 h2
theorem c6465 (_x17 : ¬ p 2 6) (_x14 : ¬ p 2 3) (_x23 : ¬ p 4 5) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c6464 h t _x15 _x12 _x27)
  have h1 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 0 3 := Classical.byContradiction (fun t => c1571 h h1 t _x14 _x17 h3 _x23)
  have h5 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h6 : p 1 2 := Classical.byContradiction (fun t => c731 h h1 h5 t _x12 h3 _x23)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c719 h h5 t _x12 h3 _x23 _x15)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1523 h h1 h5 _x14 t h3 _x23)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c751 h h1 h5 _x17 _x12 t _x23)
  have h10 : ¬ p 4 7 := fun t => c1212 h h4 h7 h9 _x27 t h0
  have h11 : p 3 7 := Classical.byContradiction (fun t => c2585 h _x17 _x14 t h10 _x23 h3)
  have h12 : ¬ p 2 5 := fun t => c488 h h4 h7 h6 t _x27 h11
  have h13 : ¬ p 1 4 := fun t => c2532 h h9 t h2 h8 h11 _x27
  exact c747 h h1 h5 h12 h3 _x12 h13
theorem c6466 (_x3 : p 0 3) (_x17 : p 2 6) (_x23 : ¬ p 4 5) (_x19 : p 3 4) (_x4 : ¬ p 0 4) (_x15 : ¬ p 2 4) (_x24 : p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 1 2 := Classical.byContradiction (fun t => c731 h _x4 h0 t _x12 _x26 _x23)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c719 h h0 t _x12 _x26 _x23 _x15)
  exact c132 h _x3 h2 h1 _x17 _x24 _x19
theorem c6467 (_x22 : p 3 7) (_x21 : p 3 6) (_x1 : p 0 1) (_x8 : p 1 2) (_x2 : ¬ p 0 2) (_x6 : p 0 6) (_x17 : p 2 6) (_x9 : p 1 3) (_x19 : p 3 4) (_x4 : ¬ p 0 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 5 := fun t => c2626 h _x17 t _x27 _x22 _x19 _x24
  have h1 : ¬ p 1 7 := fun t => c2294 h t _x8 _x17 _x24 _x19 _x22
  have h2 : ¬ p 1 5 := fun t => c1376 h _x6 _x1 t _x27 _x22 _x21
  have h3 : ¬ p 4 7 := fun t => c2296 h _x9 _x8 _x17 _x24 t _x22
  exact c863 h _x4 _x2 h0 h2 h1 h3
theorem c6468 (_x13 : p 1 7) (_x22 : ¬ p 3 7) (_x21 : p 3 6) (_x8 : p 1 2) (_x2 : ¬ p 0 2) (_x17 : p 2 6) (_x9 : p 1 3) (_x23 : ¬ p 4 5) (_x19 : p 3 4) (_x4 : ¬ p 0 4) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c2310 h _x13 _x9 _x19 _x24 _x17 t
  have h1 : ¬ p 3 5 := fun t => c2362 h _x13 _x8 _x17 _x21 t _x27
  exact c1671 h _x4 _x2 h0 _x22 h1 _x23
theorem c6469 (_x2 : ¬ p 0 2) (_x14 : ¬ p 2 3) (_x23 : ¬ p 4 5) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h2 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h3 : p 3 4 := Classical.byContradiction (fun t => c6464 h t _x15 _x12 _x27)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c6465 h t _x14 _x23 _x15 _x12 _x27)
  have h5 : ¬ p 0 3 := fun t => c6466 h t h4 _x23 h3 h2 _x15 h1 _x12 h0
  have h6 : p 0 6 := Classical.byContradiction (fun t => c1561 h t h5 _x14 _x15 _x23 h0)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c2089 h _x12 t _x14 _x15 _x23 h0)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c731 h h2 _x2 t _x12 h0 _x23)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c719 h _x2 t _x12 h0 _x23 _x15)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c1523 h h2 _x2 _x14 t h0 _x23)
  have h11 : ¬ p 3 7 := fun t => c6467 h t h10 h9 h8 _x2 h6 h4 h7 h3 h2 h1 _x27
  have h12 : ¬ p 1 7 := fun t => c6468 h t h11 h10 h8 _x2 h4 h7 _x23 h3 h2 h1 _x27
  have h13 : p 0 7 := Classical.byContradiction (fun t => c1469 h t h2 _x23 h0 _x12 h12)
  have h14 : p 1 5 := Classical.byContradiction (fun t => c2277 h h12 t _x23 _x15 _x14 h11)
  exact c1434 h h13 h6 h10 h7 h14 _x27
theorem c6470 (_x14 : ¬ p 2 3) (_x23 : ¬ p 4 5) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c6464 h t _x15 _x12 _x27)
  have h1 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c2089 h _x12 t _x14 _x15 _x23 h3)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c6465 h t _x14 _x23 _x15 _x12 _x27)
  have h6 : ¬ p 0 3 := fun t => c6466 h t h5 _x23 h0 h1 _x15 h2 _x12 h3
  have h7 : p 0 2 := Classical.byContradiction (fun t => c6469 h t _x14 _x23 _x15 _x12 _x27)
  have h8 : ¬ p 0 1 := fun t => c140 h h7 t h4 h0 h2 h5
  have h9 : p 2 5 := Classical.byContradiction (fun t => c717 h h1 h8 _x12 h3 t _x15)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c45 h h6 h8 t _x23 _x15 _x14)
  exact c2108 h h10 h4 h0 h2 h5 h9
theorem c6471 (_x16 : p 2 5) (_x17 : p 2 6) (_x23 : ¬ p 4 5) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c6464 h t _x15 _x12 _x27)
  have h4 : ¬ p 0 3 := fun t => c6466 h t _x17 _x23 h3 h0 _x15 h2 _x12 h1
  have h5 : p 1 3 := Classical.byContradiction (fun t => c1115 h h0 h4 t _x12 h1 _x23)
  have h6 : ¬ p 3 7 := fun t => c2626 h _x17 _x16 _x27 t h3 h2
  have h7 : ¬ p 1 5 := fun t => c2108 h t h5 h3 h2 _x17 _x16
  have h8 : p 1 7 := Classical.byContradiction (fun t => c1255 h h0 h4 h6 t h7 _x23)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c1135 h h0 h4 t _x12 h7 _x23)
  exact c2386 h h8 h5 h9 _x17 _x16 _x27
theorem c6472 (_x17 : p 2 6) (_x23 : ¬ p 4 5) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c6470 h t _x23 _x15 _x12 _x27)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c6464 h t _x15 _x12 _x27)
  have h2 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 0 3 := fun t => c6466 h t _x17 _x23 h1 h2 _x15 h3 _x12 h4
  have h6 : p 1 3 := Classical.byContradiction (fun t => c1115 h h2 h5 t _x12 h4 _x23)
  have h7 : ¬ p 2 5 := fun t => c6471 h t _x17 _x23 _x15 _x12 _x27
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1595 h h2 h5 t h4 h7 _x15)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c717 h h2 t _x12 h4 h7 _x15)
  have h10 : ¬ p 0 2 := fun t => c140 h t h9 h6 h1 h3 _x17
  have h11 : p 1 2 := Classical.byContradiction (fun t => c731 h h2 h10 t _x12 h4 _x23)
  have h12 : p 1 4 := Classical.byContradiction (fun t => c747 h h2 h10 h7 h4 _x12 t)
  have h13 : ¬ p 0 6 := fun t => c122 h t h9 h11 h0 h1 h3
  have h14 : p 1 5 := Classical.byContradiction (fun t => c737 h h13 h10 _x15 _x23 t _x12)
  have h15 : ¬ p 3 5 := fun t => c2146 h h14 h12 h3 _x17 h0 t
  have h16 : ¬ p 3 7 := fun t => c2364 h h14 h11 _x17 h8 t _x27
  have h17 : ¬ p 4 7 := fun t => c2436 h h14 h11 _x17 h3 t _x27
  exact c2007 h h13 h2 h17 h16 h15 h4
theorem c6473 (_x16 : ¬ p 2 5) (_x3 : ¬ p 0 3) (_x9 : p 1 3) (_x11 : p 1 5) (_x1 : p 0 1) (_x23 : ¬ p 4 5) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c6464 h t _x15 _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 2 6 := fun t => c6472 h t _x23 _x15 _x12 _x27
  have h4 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h5 : p 3 5 := Classical.byContradiction (fun t => c1587 h h4 _x3 t h2 h3 _x15)
  have h6 : ¬ p 0 6 := fun t => c1082 h t _x1 _x11 h5 h1 h0
  have h7 : p 2 3 := Classical.byContradiction (fun t => c6470 h t _x23 _x15 _x12 _x27)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1595 h h4 _x3 t h2 _x16 _x15)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c775 h h6 h4 _x23 _x16 t _x12)
  have h10 : ¬ p 4 7 := fun t => c2508 h _x11 _x9 h8 h0 t _x27
  have h11 : ¬ p 0 7 := fun t => c482 h t _x1 h9 h7 h5 _x27
  exact c1959 h h11 h6 h3 _x16 _x23 h10
theorem c6474 (_x3 : ¬ p 0 3) (_x9 : p 1 3) (_x11 : p 1 5) (_x1 : p 0 1) (_x23 : ¬ p 4 5) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c6472 h t _x23 _x15 _x12 _x27
  have h1 : p 2 3 := Classical.byContradiction (fun t => c6470 h t _x23 _x15 _x12 _x27)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c6464 h t _x15 _x12 _x27)
  have h3 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 3 5 := Classical.byContradiction (fun t => c1587 h h3 _x3 t h4 h0 _x15)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c6473 h t _x3 _x9 _x11 _x1 _x23 _x15 _x12 _x27)
  have h7 : ¬ p 0 7 := fun t => c494 h t _x1 _x9 h1 h6 _x27
  have h8 : p 1 7 := Classical.byContradiction (fun t => c961 h h7 h3 _x15 h0 _x12 t)
  have h9 : ¬ p 0 2 := fun t => c528 h t _x1 h8 _x27 h5 h1
  have h10 : ¬ p 4 7 := fun t => c2270 h h8 _x11 h6 h1 h2 t
  exact c1909 h h7 h9 h0 h4 _x23 h10
theorem c6475 (_x3 : p 0 3) (_x11 : p 1 5) (_x1 : p 0 1) (_x23 : ¬ p 4 5) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c6470 h t _x23 _x15 _x12 _x27)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c6464 h t _x15 _x12 _x27)
  have h2 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h6 : ¬ p 2 7 := fun t => c514 h _x3 _x1 _x11 _x27 t h0
  have h7 : ¬ p 4 7 := fun t => c1212 h _x3 _x1 _x11 _x27 t h1
  have h8 : p 1 2 := Classical.byContradiction (fun t => c731 h h2 h5 t _x12 h4 _x23)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c1913 h t h5 h6 h7 _x23 h4)
  exact c122 h h9 _x1 h8 h0 h1 h3
theorem c6476 (_x11 : p 1 5) (_x1 : p 0 1) (_x23 : ¬ p 4 5) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c6472 h t _x23 _x15 _x12 _x27
  have h1 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h2 : ¬ p 0 3 := fun t => c6475 h t _x11 _x1 _x23 _x15 _x12 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c211 h h1 h2 t _x12 h0 _x15)
  exact c6474 h h2 h3 _x11 _x1 _x23 _x15 _x12 _x27
theorem c6477 (_x1 : p 0 1) (_x23 : ¬ p 4 5) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c6472 h t _x23 _x15 _x12 _x27
  have h1 : p 2 3 := Classical.byContradiction (fun t => c6470 h t _x23 _x15 _x12 _x27)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c6464 h t _x15 _x12 _x27)
  have h3 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 1 5 := fun t => c6476 h t _x1 _x23 _x15 _x12 _x27
  have h6 : p 0 5 := Classical.byContradiction (fun t => c771 h t h3 _x15 h0 _x12 h5)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c751 h h3 t h0 _x12 h5 _x23)
  have h8 : ¬ p 4 7 := fun t => c1636 h h6 h7 h1 h2 t _x27
  have h9 : ¬ p 0 3 := fun t => c5541 h t h7
  have h10 : p 1 7 := Classical.byContradiction (fun t => c2477 h t h5 h4 h0 _x15 h8)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c1587 h h3 h9 t h4 h0 _x15)
  exact c528 h h7 _x1 h10 _x27 h11 h1
theorem c6478 (_x23 : ¬ p 4 5) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c6464 h t _x15 _x12 _x27)
  have h1 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 2 3 := Classical.byContradiction (fun t => c6470 h t _x23 _x15 _x12 _x27)
  have h5 : ¬ p 2 6 := fun t => c6472 h t _x23 _x15 _x12 _x27
  have h6 : ¬ p 0 1 := fun t => c6477 h t _x23 _x15 _x12 _x27
  have h7 : p 1 2 := Classical.byContradiction (fun t => c683 h h1 h6 t h5 h3 _x23)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c717 h h1 h6 _x12 h3 t _x15)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c705 h h1 h6 t h3 h5 _x15)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c719 h t h6 _x12 h3 _x23 _x15)
  have h11 : p 0 5 := Classical.byContradiction (fun t => c709 h t h6 _x12 h5 _x15 _x23)
  have h12 : ¬ p 4 7 := fun t => c2164 h h9 h7 h4 h0 t _x27
  have h13 : ¬ p 0 6 := fun t => c1622 h t h11 h8 h4 h0 h2
  have h14 : ¬ p 0 3 := fun t => c5541 h t h10
  have h15 : p 2 7 := Classical.byContradiction (fun t => c923 h h1 h6 _x12 h5 t h12)
  have h16 : p 3 5 := Classical.byContradiction (fun t => c1585 h h13 h14 t _x23 _x15 h5)
  have h17 : p 1 7 := Classical.byContradiction (fun t => c1457 h h13 h6 t h12 _x23 h3)
  have h18 : p 1 3 := Classical.byContradiction (fun t => c211 h h1 h14 t _x12 h5 _x15)
  exact c558 h h11 h10 h15 h17 h18 h16
theorem c6479 (_x25 : ¬ p 4 7) (_x14 : p 2 3) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x11 : p 1 5) (_x1 : ¬ p 0 1) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c6478 h t _x15 _x12 _x27)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c6464 h t _x15 _x12 _x27)
  have h2 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 2 7 := Classical.byContradiction (fun t => c923 h h2 _x1 _x12 _x17 t _x25)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c921 h t _x1 _x12 _x17 _x15 _x25)
  have h6 : ¬ p 1 4 := fun t => c2256 h _x11 t h1 _x14 h4 _x27
  have h7 : ¬ p 1 2 := fun t => c2208 h _x9 t h4 _x27 h0 h1
  have h8 : ¬ p 0 5 := fun t => c592 h h5 t _x11 _x9 _x14 h4
  exact c759 h h8 h2 h6 h7 _x17 h3
theorem c6480 (_x14 : p 2 3) (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x1 : ¬ p 0 1) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h1 : p 1 3 := Classical.byContradiction (fun t => c211 h h0 _x3 t _x12 _x17 _x15)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 2 5 := Classical.byContradiction (fun t => c717 h h0 _x1 _x12 h2 t _x15)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c6478 h t _x15 _x12 _x27)
  have h5 : p 3 4 := Classical.byContradiction (fun t => c6464 h t _x15 _x12 _x27)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c6479 h t _x14 h1 _x17 _x11 _x1 _x15 _x12 _x27)
  have h8 : ¬ p 1 7 := fun t => c2270 h t _x11 h3 _x14 h5 h7
  have h9 : ¬ p 3 6 := fun t => c2580 h h3 _x14 t h6 h7 _x27
  have h10 : ¬ p 2 7 := fun t => c2218 h _x11 h1 _x14 t h7 h4
  exact c619 h _x3 _x1 h8 h10 _x17 h9
theorem c6481 (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x1 : ¬ p 0 1) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c6478 h t _x15 _x12 _x27)
  have h1 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c211 h h1 _x3 t _x12 _x17 _x15)
  have h4 : ¬ p 2 3 := fun t => c6480 h t _x17 _x3 _x11 _x1 _x15 _x12 _x27
  have h5 : p 3 6 := Classical.byContradiction (fun t => c161 h h1 _x1 _x12 t h4 _x15)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c219 h h1 _x3 h4 _x17 _x12 t)
  have h7 : ¬ p 1 7 := fun t => c2506 h t h3 h5 h2 h0 _x27
  have h8 : ¬ p 3 7 := fun t => c2532 h _x11 h6 h2 h5 t _x27
  exact c281 h h1 _x1 h7 h8 h4 _x15
theorem c6482 (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x1 : ¬ p 0 1) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 2 5 := Classical.byContradiction (fun t => c717 h h0 _x1 _x12 h1 t _x15)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c6464 h t _x15 _x12 _x27)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c6481 h t _x3 _x11 _x1 _x15 _x12 _x27)
  have h6 : ¬ p 3 7 := fun t => c2626 h h5 h2 _x27 t h3 h4
  have h7 : ¬ p 1 3 := fun t => c2108 h _x11 t h3 h4 h5 h2
  have h8 : p 2 7 := Classical.byContradiction (fun t => c261 h h0 _x1 h7 h6 t _x15)
  have h9 : ¬ p 3 5 := fun t => c2634 h h8 h5 h4 h3 t _x27
  have h10 : ¬ p 1 4 := fun t => c2460 h _x11 t h4 h5 h8 _x27
  exact c1131 h h0 _x3 h9 h1 _x12 h10
theorem c6483 (_x17 : p 2 6) (_x11 : p 1 5) (_x1 : ¬ p 0 1) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c6482 h t _x11 _x1 _x15 _x12 _x27)
  have h1 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 2 5 := Classical.byContradiction (fun t => c717 h h1 _x1 _x12 h2 t _x15)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c6464 h t _x15 _x12 _x27)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : ¬ p 3 7 := fun t => c2626 h _x17 h3 _x27 t h4 h5
  have h7 : ¬ p 1 3 := fun t => c2108 h _x11 t h4 h5 _x17 h3
  have h8 : ¬ p 0 5 := fun t => c1580 h t h0 h4 h5 _x17 h3
  have h9 : p 2 7 := Classical.byContradiction (fun t => c261 h h1 _x1 h7 h6 t _x15)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1421 h t h8 h2 _x12 h7 h6)
  exact c1782 h h10 h0 h4 h5 _x17 h9
theorem c6484 (_x9 : ¬ p 1 3) (_x11 : p 1 5) (_x1 : ¬ p 0 1) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c6483 h t _x11 _x1 _x15 _x12 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c6482 h t _x11 _x1 _x15 _x12 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : p 4 5 := Classical.byContradiction (fun t => c6478 h t _x15 _x12 _x27)
  have h4 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c141 h h4 _x1 _x9 t h0 _x15)
  have h7 : ¬ p 0 7 := fun t => c1978 h t h1 h6 h5 h3 _x27
  have h8 : p 1 7 := Classical.byContradiction (fun t => c961 h h7 h4 _x15 h0 _x12 t)
  have h9 : p 3 7 := Classical.byContradiction (fun t => c633 h h7 h2 h0 _x12 _x9 t)
  exact c2546 h h8 _x11 h3 h5 h6 h9
theorem c6485 (_x11 : p 1 5) (_x1 : ¬ p 0 1) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 2 5 := Classical.byContradiction (fun t => c717 h h0 _x1 _x12 h1 t _x15)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c6478 h t _x15 _x12 _x27)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c6464 h t _x15 _x12 _x27)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c6482 h t _x11 _x1 _x15 _x12 _x27)
  have h6 : ¬ p 2 6 := fun t => c6483 h t _x11 _x1 _x15 _x12 _x27
  have h7 : p 1 3 := Classical.byContradiction (fun t => c6484 h t _x11 _x1 _x15 _x12 _x27)
  have h8 : ¬ p 3 6 := fun t => c6424 h t h5 h7 h6 h3 _x15 _x12 _x27
  have h9 : p 2 3 := Classical.byContradiction (fun t => c161 h h0 _x1 _x12 h8 t _x15)
  have h10 : p 4 7 := Classical.byContradiction (fun t => c6479 h t h9 h7 h6 _x11 _x1 _x15 _x12 _x27)
  have h11 : ¬ p 0 7 := fun t => c1686 h t h5 h9 h2 h3 h10
  have h12 : ¬ p 1 7 := fun t => c2270 h t _x11 h2 h9 h4 h10
  exact c961 h h11 h0 _x15 h6 _x12 h12
theorem c6486 (_x3 : p 0 3) (_x1 : ¬ p 0 1) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 2 5 := Classical.byContradiction (fun t => c717 h h1 _x1 _x12 h2 t _x15)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c6464 h t _x15 _x12 _x27)
  have h5 : ¬ p 1 5 := fun t => c6485 h t _x1 _x15 _x12 _x27
  have h6 : p 2 6 := Classical.byContradiction (fun t => c705 h h1 _x1 h5 h2 t _x15)
  have h7 : ¬ p 3 7 := fun t => c2626 h h6 h3 _x27 t h4 h0
  have h8 : p 4 5 := Classical.byContradiction (fun t => c6478 h t _x15 _x12 _x27)
  have h9 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h10 : ¬ p 0 5 := fun t => c1580 h t _x3 h4 h0 h6 h3
  have h11 : ¬ p 0 6 := fun t => c1578 h t _x3 h4 h8 h3 h6
  have h12 : p 1 2 := Classical.byContradiction (fun t => c767 h h10 h1 _x15 t _x12 h2)
  have h13 : ¬ p 1 7 := fun t => c2434 h t h12 h6 h0 h8 _x27
  have h14 : p 2 3 := Classical.byContradiction (fun t => c281 h h1 _x1 h13 h7 t _x15)
  have h15 : p 4 7 := Classical.byContradiction (fun t => c943 h h11 h9 _x15 t h13 _x12)
  have h16 : p 3 6 := Classical.byContradiction (fun t => c1387 h h10 _x1 h13 h7 t h2)
  exact c2580 h h3 h14 h16 h0 h15 _x27
theorem c6487 (_x13 : ¬ p 1 7) (_x3 : ¬ p 0 3) (_x22 : ¬ p 3 7) (_x11 : ¬ p 1 5) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x19 : p 3 4) (_x4 : ¬ p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c705 h _x4 _x1 _x11 _x26 t _x15)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c281 h _x4 _x1 _x13 _x22 t _x15)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c1409 h t _x3 _x22 _x13 _x12 _x26)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c1407 h t _x3 _x22 _x13 _x11 _x26)
  exact c1632 h h3 h2 _x23 _x19 h1 h0
theorem c6488 (_x1 : ¬ p 0 1) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c6478 h t _x15 _x12 _x27)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c6464 h t _x15 _x12 _x27)
  have h2 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 2 5 := Classical.byContradiction (fun t => c717 h h2 _x1 _x12 h4 t _x15)
  have h6 : ¬ p 1 5 := fun t => c6485 h t _x1 _x15 _x12 _x27
  have h7 : p 2 6 := Classical.byContradiction (fun t => c705 h h2 _x1 h6 h4 t _x15)
  have h8 : ¬ p 3 7 := fun t => c2626 h h7 h5 _x27 t h1 h3
  have h9 : ¬ p 0 3 := fun t => c6486 h t _x1 _x15 _x12 _x27
  have h10 : p 1 7 := Classical.byContradiction (fun t => c6487 h t h9 h8 h6 _x1 h0 h1 h2 _x15 _x12 h4)
  have h11 : ¬ p 1 2 := fun t => c2434 h h10 t h7 h3 h0 _x27
  have h12 : p 0 5 := Classical.byContradiction (fun t => c767 h t h2 _x15 h11 _x12 h4)
  have h13 : p 0 6 := Classical.byContradiction (fun t => c765 h t h2 _x15 h11 h6 h4)
  have h14 : p 3 6 := Classical.byContradiction (fun t => c225 h h2 h9 t _x12 h11 _x15)
  have h15 : p 4 7 := Classical.byContradiction (fun t => c247 h h9 _x1 h11 _x15 t h8)
  exact c2028 h h13 h12 _x27 h15 h1 h14
theorem c6489 (_x13 : p 1 7) (_x17 : p 2 6) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c6488 h t _x15 _x12 _x27)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c6478 h t _x15 _x12 _x27)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c6464 h t _x15 _x12 _x27)
  have h3 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 1 2 := fun t => c2434 h _x13 t _x17 h4 h1 _x27
  have h7 : ¬ p 0 6 := fun t => c1462 h t h0 _x13 _x27 h1 h4
  have h8 : p 0 5 := Classical.byContradiction (fun t => c767 h t h3 _x15 h6 _x12 h5)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c225 h h3 _x3 t _x12 h6 _x15)
  have h10 : ¬ p 3 7 := fun t => c1214 h h8 h0 _x13 t h2 h1
  have h11 : ¬ p 2 7 := fun t => c2630 h t _x17 h9 h2 h1 _x27
  exact c659 h h7 _x3 h10 h11 h6 _x12
theorem c6490 (_x22 : ¬ p 3 7) (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x3 : ¬ p 0 3) (_x1 : p 0 1) (_x23 : p 4 5) (_x4 : ¬ p 0 4) (_x15 : ¬ p 2 4) (_x24 : p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c345 h _x4 _x3 _x22 _x13 t _x15)
  have h1 : p 0 5 := Classical.byContradiction (fun t => c1409 h t _x3 _x22 _x13 _x12 _x26)
  exact c682 h h1 _x1 h0 _x17 _x24 _x23
theorem c6491 (_x17 : p 2 6) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c6488 h t _x15 _x12 _x27)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c6478 h t _x15 _x12 _x27)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c6464 h t _x15 _x12 _x27)
  have h3 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 1 7 := fun t => c6489 h t _x17 _x3 _x15 _x12 _x27
  have h7 : p 3 7 := Classical.byContradiction (fun t => c6490 h t h6 _x17 _x3 h0 h1 h3 _x15 h4 _x12 h5)
  have h8 : ¬ p 2 5 := fun t => c2626 h _x17 t _x27 h7 h2 h4
  have h9 : ¬ p 2 3 := fun t => c2590 h _x17 t h7 _x27 h1 h4
  have h10 : p 3 6 := Classical.byContradiction (fun t => c1595 h h3 _x3 t h5 h8 _x15)
  have h11 : ¬ p 2 7 := fun t => c2630 h t _x17 h10 h2 h1 _x27
  have h12 : p 1 3 := Classical.byContradiction (fun t => c331 h h3 _x3 t h6 h11 _x15)
  have h13 : p 0 6 := Classical.byContradiction (fun t => c963 h t h3 _x15 h11 h6 _x12)
  have h14 : p 3 5 := Classical.byContradiction (fun t => c2423 h h6 _x12 h5 t h9 h11)
  exact c1062 h h13 h0 h12 h14 h1 h4
theorem c6492 (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c6488 h t _x15 _x12 _x27)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c6478 h t _x15 _x12 _x27)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c6464 h t _x15 _x12 _x27)
  have h3 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 2 6 := fun t => c6491 h t _x3 _x15 _x12 _x27
  have h7 : p 1 3 := Classical.byContradiction (fun t => c211 h h3 _x3 t _x12 h6 _x15)
  have h8 : p 3 5 := Classical.byContradiction (fun t => c1587 h h3 _x3 t h5 h6 _x15)
  have h9 : ¬ p 0 7 := fun t => c1178 h t h0 h7 h2 h1 _x27
  have h10 : p 1 7 := Classical.byContradiction (fun t => c961 h h9 h3 _x15 h6 _x12 t)
  have h11 : ¬ p 3 6 := fun t => c2506 h h10 h7 t h4 h1 _x27
  have h12 : p 1 2 := Classical.byContradiction (fun t => c225 h h3 _x3 h11 _x12 t _x15)
  have h13 : p 2 5 := Classical.byContradiction (fun t => c1595 h h3 _x3 h11 h5 t _x15)
  have h14 : p 4 7 := Classical.byContradiction (fun t => c1785 h h9 _x3 h11 h6 _x15 t)
  exact c2186 h h10 h12 h13 h8 h2 h14
theorem c6493 (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c6488 h t _x15 _x12 _x27)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c6478 h t _x15 _x12 _x27)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c6464 h t _x15 _x12 _x27)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c6492 h t _x15 _x12 _x27)
  have h4 : ¬ p 1 7 := fun t => c1224 h h3 h0 t _x27 h1 h2
  have h5 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h6 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h7 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h8 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h9 : p 0 7 := Classical.byContradiction (fun t => c961 h t h6 _x15 _x17 _x12 h4)
  have h10 : p 4 7 := Classical.byContradiction (fun t => c947 h h6 h5 _x17 _x12 h4 t)
  have h11 : ¬ p 1 3 := fun t => c1178 h h9 h0 t h2 h1 _x27
  have h12 : ¬ p 3 6 := fun t => c1978 h h9 h3 t h7 h1 _x27
  have h13 : ¬ p 1 5 := fun t => c1212 h h3 h0 t _x27 h10 h2
  have h14 : p 1 4 := Classical.byContradiction (fun t => c201 h h6 h5 _x17 h12 h11 t)
  have h15 : p 0 5 := Classical.byContradiction (fun t => c441 h t h5 _x17 h12 h11 h13)
  have h16 : ¬ p 3 7 := fun t => c5217 h h2 h9 _x17 h8 h14 _x15 t h15 _x27 h6 h3
  have h17 : ¬ p 3 5 := fun t => c1190 h h9 h0 h14 h2 t _x27
  have h18 : p 2 7 := Classical.byContradiction (fun t => c2393 h h13 h11 h16 t _x17 h8)
  have h19 : p 2 5 := Classical.byContradiction (fun t => c2397 h h4 h13 t _x17 h12 h16)
  exact c5683 h h17 h19 h12 _x17 h14 h18 h9 h5 h6 h13
theorem c6494 (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 0 4 := fun t => c6418 h t _x15 _x12 _x27
  have h3 : p 3 4 := Classical.byContradiction (fun t => c6464 h t _x15 _x12 _x27)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c6478 h t _x15 _x12 _x27)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c6488 h t _x15 _x12 _x27)
  have h6 : p 0 3 := Classical.byContradiction (fun t => c6492 h t _x15 _x12 _x27)
  have h7 : ¬ p 0 2 := fun t => c5541 h h6 t
  have h8 : ¬ p 1 7 := fun t => c1224 h h6 h5 t _x27 h4 h3
  have h9 : p 2 6 := Classical.byContradiction (fun t => c6493 h t _x15 _x12 _x27)
  have h10 : ¬ p 1 2 := fun t => c132 h h6 h5 t h9 h0 h3
  have h11 : p 0 5 := Classical.byContradiction (fun t => c767 h t h2 _x15 h10 _x12 h1)
  have h12 : ¬ p 2 3 := fun t => c1570 h h11 h6 t h9 h0 h4
  have h13 : ¬ p 2 5 := fun t => c1580 h h11 h6 h3 h0 h9 t
  have h14 : p 3 7 := Classical.byContradiction (fun t => c2421 h h8 _x12 h1 h13 h12 t)
  have h15 : p 1 4 := Classical.byContradiction (fun t => c747 h h2 h7 h13 h1 _x12 t)
  exact c1196 h h6 h5 h15 h4 _x27 h14
theorem c6495 (_x16 : ¬ p 2 5) (_x19 : p 3 4) (_x13 : ¬ p 1 7) (_x23 : p 4 5) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x3 : p 0 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1013 h t h0 _x16 h2 _x12 _x13)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c747 h _x4 h0 _x16 h2 _x12 t)
  have h5 : ¬ p 1 3 := fun t => c1178 h h3 _x1 t _x19 _x23 _x27
  have h6 : ¬ p 2 3 := fun t => c1682 h h3 _x3 t h1 _x23 _x27
  have h7 : ¬ p 0 6 := fun t => c1958 h h3 t _x17 h1 _x23 _x27
  have h8 : ¬ p 1 5 := fun t => c1238 h h3 _x3 _x19 h4 t _x27
  exact c421 h h7 h0 h6 h5 h8 h2
theorem c6496 (_x19 : p 3 4) (_x13 : ¬ p 1 7) (_x23 : p 4 5) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x3 : p 0 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 1 2 := fun t => c132 h _x3 _x1 t _x17 h2 _x19
  have h5 : p 2 5 := Classical.byContradiction (fun t => c6495 h t _x19 _x13 _x23 _x4 _x17 _x3 _x1 _x12 _x27)
  have h6 : ¬ p 0 7 := fun t => c1694 h t _x3 _x19 h1 h5 _x27
  have h7 : ¬ p 1 5 := fun t => c40 h _x3 _x1 t h5 h1 _x19
  have h8 : ¬ p 3 7 := fun t => c2626 h _x17 h5 _x27 t _x19 h2
  have h9 : ¬ p 0 6 := fun t => c1578 h t _x3 _x19 _x23 h5 _x17
  have h10 : p 3 5 := Classical.byContradiction (fun t => c1431 h h6 h9 _x12 h7 t h8)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c625 h h6 h0 h4 _x12 t h8)
  have h12 : p 2 7 := Classical.byContradiction (fun t => c1053 h h6 h9 h3 h7 h4 t)
  exact c2602 h h12 h1 h2 h11 h10 _x27
theorem c6497 (_x7 : ¬ p 0 7) (_x16 : p 2 5) (_x19 : ¬ p 3 4) (_x13 : ¬ p 1 7) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x3 : p 0 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c1345 h _x7 _x4 _x19 t _x12 _x13)
  have h4 : ¬ p 3 7 := fun t => c2604 h _x16 h1 h2 h3 t _x27
  have h5 : ¬ p 1 2 := fun t => c128 h _x3 _x1 t h1 h2 h3
  have h6 : ¬ p 1 4 := fun t => c148 h _x3 _x1 t h1 _x17 h3
  exact c293 h _x7 h0 h5 h6 _x19 h4
theorem c6498 (_x16 : p 2 5) (_x13 : ¬ p 1 7) (_x23 : p 4 5) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x3 : p 0 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c6496 h t _x13 _x23 _x4 _x17 _x3 _x1 _x12 _x27
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c6497 h t _x16 h0 _x13 _x4 _x17 _x3 _x1 _x12 _x27)
  have h5 : ¬ p 1 2 := fun t => c794 h h4 _x1 t h2 _x23 _x27
  have h6 : ¬ p 1 4 := fun t => c806 h h4 _x1 t h2 _x16 _x27
  have h7 : ¬ p 3 6 := fun t => c1978 h h4 _x3 t h3 _x23 _x27
  have h8 : ¬ p 0 6 := fun t => c1958 h h4 t _x17 h2 _x23 _x27
  exact c173 h h8 h1 h5 h6 h0 h7
theorem c6499 (_x13 : ¬ p 1 7) (_x23 : p 4 5) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x3 : p 0 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 3 4 := fun t => c6496 h t _x13 _x23 _x4 _x17 _x3 _x1 _x12 _x27
  have h4 : ¬ p 2 5 := fun t => c6498 h t _x13 _x23 _x4 _x17 _x3 _x1 _x12 _x27
  have h5 : p 3 6 := Classical.byContradiction (fun t => c1545 h _x4 h0 h4 h2 t h3)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c747 h _x4 h0 h4 h2 _x12 t)
  exact c148 h _x3 _x1 h6 h1 _x17 h5
theorem c6500 (_x23 : p 4 5) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x3 : p 0 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 1 7 := Classical.byContradiction (fun t => c6499 h t _x23 _x4 _x17 _x3 _x1 _x12 _x27)
  have h5 : ¬ p 3 4 := fun t => c1224 h _x3 _x1 h4 _x27 _x23 t
  have h6 : ¬ p 1 2 := fun t => c2434 h h4 t _x17 h2 _x23 _x27
  have h7 : ¬ p 0 6 := fun t => c1462 h t _x1 h4 _x27 _x23 h2
  have h8 : p 3 6 := Classical.byContradiction (fun t => c177 h _x4 h0 h6 _x12 t h5)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c239 h h7 _x4 h5 t h6 _x12)
  have h10 : ¬ p 1 4 := fun t => c148 h _x3 _x1 t h1 _x17 h8
  have h11 : ¬ p 2 5 := fun t => c526 h _x3 _x1 h4 _x27 t h9
  exact c747 h _x4 h0 h11 h3 _x12 h10
theorem c6501 (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x3 : p 0 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 4 5 := fun t => c6500 h t _x4 _x17 _x3 _x1 _x12 _x27
  have h5 : p 1 2 := Classical.byContradiction (fun t => c731 h _x4 h0 t _x12 h3 h4)
  have h6 : ¬ p 3 4 := fun t => c132 h _x3 _x1 h5 _x17 h2 t
  have h7 : ¬ p 3 6 := fun t => c128 h _x3 _x1 h5 h1 h2 t
  have h8 : p 2 3 := Classical.byContradiction (fun t => c1523 h _x4 h0 t h7 h3 h4)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c1545 h _x4 h0 t h3 h7 h6)
  have h10 : ¬ p 1 4 := fun t => c154 h _x3 _x1 t h2 _x17 h8
  have h11 : ¬ p 1 7 := fun t => c526 h _x3 _x1 t _x27 h9 h8
  have h12 : ¬ p 3 7 := fun t => c488 h _x3 _x1 h5 h9 _x27 t
  exact c2525 h h11 h10 h4 h3 h7 h12
theorem c6502 (_x19 : ¬ p 3 4) (_x13 : ¬ p 1 7) (_x23 : ¬ p 4 5) (_x4 : p 0 4) (_x17 : p 2 6) (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 3 7 := Classical.byContradiction (fun t => c2567 h _x13 _x12 h3 _x23 _x19 t)
  have h5 : ¬ p 2 5 := fun t => c1716 h _x4 _x3 h4 _x27 t h1
  have h6 : ¬ p 2 7 := fun t => c1794 h _x4 _x3 h4 t _x17 h2
  have h7 : p 1 3 := Classical.byContradiction (fun t => c2225 h _x13 t _x19 _x23 h5 h6)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1025 h t h0 h6 _x13 _x12 h3)
  have h9 : ¬ p 1 4 := fun t => c1264 h h8 _x4 t h7 h4 _x27
  exact c4201 h _x27 h3 _x12 h1 _x19 h4 h9 h8 _x4 _x3
theorem c6503 (_x18 : ¬ p 2 7) (_x8 : ¬ p 1 2) (_x19 : p 3 4) (_x13 : ¬ p 1 7) (_x23 : ¬ p 4 5) (_x3 : p 0 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1025 h t h0 _x18 _x13 _x12 h3)
  have h5 : p 4 7 := Classical.byContradiction (fun t => c2441 h _x12 _x8 _x18 t _x23 h3)
  have h6 : ¬ p 2 3 := fun t => c1684 h h4 _x3 t h1 h5 _x27
  have h7 : ¬ p 1 5 := fun t => c1212 h _x3 _x1 t _x27 h5 _x19
  have h8 : ¬ p 3 6 := fun t => c1980 h h4 _x3 t h2 h5 _x27
  exact c2407 h _x13 h7 h3 h8 h6 _x18
theorem c6504 (_x13 : ¬ p 1 7) (_x23 : ¬ p 4 5) (_x17 : p 2 6) (_x3 : p 0 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c6501 h t _x17 _x3 _x1 _x12 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c6502 h t _x13 _x23 h0 _x17 _x3 _x12 _x27)
  have h5 : ¬ p 1 2 := fun t => c132 h _x3 _x1 t _x17 h3 h4
  have h6 : p 2 7 := Classical.byContradiction (fun t => c6503 h t h5 h4 _x13 _x23 _x3 _x1 _x12 _x27)
  have h7 : ¬ p 3 5 := fun t => c1708 h h0 _x3 t _x27 h6 h2
  have h8 : ¬ p 1 5 := fun t => c826 h h0 _x1 t _x27 h6 h2
  have h9 : ¬ p 3 7 := fun t => c1794 h h0 _x3 t h6 _x17 h3
  have h10 : ¬ p 0 7 := fun t => c1782 h t _x3 h4 h3 _x17 h6
  exact c533 h h10 h1 h5 h8 h7 h9
theorem c6505 (_x19 : p 3 4) (_x23 : ¬ p 4 5) (_x17 : p 2 6) (_x3 : p 0 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c6501 h t _x17 _x3 _x1 _x12 _x27)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c6504 h t _x23 _x17 _x3 _x1 _x12 _x27)
  have h3 : ¬ p 2 7 := fun t => c932 h h0 _x1 h2 t _x17 h1
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h5 : ¬ p 2 5 := fun t => c838 h h0 _x1 h2 _x27 t h4
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 1 2 := fun t => c132 h _x3 _x1 t _x17 h1 _x19
  have h8 : ¬ p 3 5 := fun t => c1222 h h0 _x1 h2 _x27 t _x19
  have h9 : p 4 7 := Classical.byContradiction (fun t => c2441 h _x12 h7 h3 t _x23 h6)
  have h10 : p 3 7 := Classical.byContradiction (fun t => c2369 h _x12 h7 h3 t h8 h6)
  have h11 : ¬ p 1 5 := fun t => c1212 h _x3 _x1 t _x27 h9 _x19
  exact c6302 h h2 h11 h10 h8 h7 h5 _x1 _x19 h0 h1 _x12
theorem c6506 (_x8 : ¬ p 1 2) (_x19 : ¬ p 3 4) (_x18 : ¬ p 2 7) (_x13 : p 1 7) (_x23 : ¬ p 4 5) (_x3 : p 0 3) (_x1 : p 0 1) (_x15 : p 2 4) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2041 h _x12 _x8 t _x19 _x23 _x26)
  have h1 : p 4 7 := Classical.byContradiction (fun t => c2441 h _x12 _x8 _x18 t _x23 _x26)
  exact c286 h _x3 _x1 _x13 h1 _x15 h0
theorem c6507 (_x23 : ¬ p 4 5) (_x17 : p 2 6) (_x3 : p 0 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c6501 h t _x17 _x3 _x1 _x12 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 1 7 := Classical.byContradiction (fun t => c6504 h t _x23 _x17 _x3 _x1 _x12 _x27)
  have h6 : ¬ p 2 5 := fun t => c838 h h0 _x1 h5 _x27 t h2
  have h7 : ¬ p 2 7 := fun t => c932 h h0 _x1 h5 t _x17 h3
  have h8 : ¬ p 3 4 := fun t => c6505 h t _x23 _x17 _x3 _x1 _x12 _x27
  have h9 : p 1 2 := Classical.byContradiction (fun t => c6506 h t h8 h7 h5 _x23 _x3 _x1 h2 _x12 h4)
  have h10 : ¬ p 3 7 := fun t => c346 h h0 _x3 t h5 h9 h2
  have h11 : ¬ p 0 7 := fun t => c968 h t h0 h3 _x17 h9 h5
  exact c1661 h h11 h1 h6 _x23 h8 h10
theorem c6508 (_x13 : p 1 7) (_x17 : p 2 6) (_x3 : p 0 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c6507 h t _x17 _x3 _x1 _x12 _x27)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c6501 h t _x17 _x3 _x1 _x12 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 1 3 := fun t => c1236 h h1 _x3 t _x13 _x27 h0
  have h6 : ¬ p 0 6 := fun t => c1462 h t _x1 _x13 _x27 h0 h4
  have h7 : ¬ p 2 5 := fun t => c838 h h1 _x1 _x13 _x27 t h3
  have h8 : ¬ p 2 7 := fun t => c932 h h1 _x1 _x13 t _x17 h4
  have h9 : p 3 7 := Classical.byContradiction (fun t => c643 h h6 h2 h8 t h5 _x12)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c433 h h6 h2 h7 t h5 _x12)
  exact c1216 h h1 _x1 _x13 h9 h10 h0
theorem c6509 (_x18 : ¬ p 2 7) (_x17 : p 2 6) (_x3 : p 0 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c6508 h t _x17 _x3 _x1 _x12 _x27
  have h1 : p 4 5 := Classical.byContradiction (fun t => c6507 h t _x17 _x3 _x1 _x12 _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c6501 h t _x17 _x3 _x1 _x12 _x27)
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 0 5 := Classical.byContradiction (fun t => c1025 h t h3 _x18 h0 _x12 h6)
  have h8 : ¬ p 3 6 := fun t => c1590 h h7 _x3 t _x17 h4 h1
  have h9 : ¬ p 2 3 := fun t => c1570 h h7 _x3 t _x17 h5 h1
  have h10 : ¬ p 1 2 := fun t => c682 h h7 _x1 t _x17 h5 h1
  have h11 : p 0 7 := Classical.byContradiction (fun t => c629 h t h3 h9 h8 _x12 h0)
  have h12 : ¬ p 2 5 := fun t => c1930 h h11 h2 h5 _x17 t _x27
  have h13 : p 3 7 := Classical.byContradiction (fun t => c2357 h h0 h10 h12 h6 h8 t)
  have h14 : p 1 3 := Classical.byContradiction (fun t => c2389 h h0 t h8 h6 h12 _x18)
  exact c1188 h h2 _x1 h14 h13 _x27 h1
theorem c6510 (_x17 : p 2 6) (_x3 : p 0 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c6501 h t _x17 _x3 _x1 _x12 _x27)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c6507 h t _x17 _x3 _x1 _x12 _x27)
  have h4 : ¬ p 1 7 := fun t => c6508 h t _x17 _x3 _x1 _x12 _x27
  have h5 : p 2 7 := Classical.byContradiction (fun t => c6509 h t _x17 _x3 _x1 _x12 _x27)
  have h6 : ¬ p 3 5 := fun t => c1708 h h2 _x3 t _x27 h5 h0
  have h7 : ¬ p 3 7 := fun t => c1794 h h2 _x3 t h5 _x17 h1
  have h8 : ¬ p 0 5 := fun t => c1932 h t h2 h1 _x17 h5 _x27
  have h9 : ¬ p 0 6 := fun t => c1928 h t h2 h3 _x27 h5 _x17
  exact c1419 h h9 h8 h6 h7 h4 _x12
theorem c6511 (_x18 : p 2 7) (_x13 : ¬ p 1 7) (_x23 : p 4 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c6510 h t _x3 _x1 _x12 _x27
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t _x27 _x18 h2
  have h6 : ¬ p 1 5 := fun t => c826 h _x4 _x1 t _x27 _x18 h2
  have h7 : ¬ p 1 2 := fun t => c804 h _x4 _x1 t _x18 _x27 _x23
  have h8 : ¬ p 2 3 := fun t => c1692 h _x4 _x3 t _x18 _x27 _x23
  have h9 : p 3 7 := Classical.byContradiction (fun t => c2365 h _x13 h7 h0 h4 h5 t)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c425 h t h1 h8 h5 h6 _x12)
  exact c1990 h h10 _x3 h9 _x27 _x23 h3
theorem c6512 (_x22 : p 3 7) (_x13 : ¬ p 1 7) (_x23 : p 4 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 2 7 := fun t => c6511 h t _x13 _x23 _x4 _x3 _x1 _x12 _x27
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1025 h t h1 h2 _x13 _x12 h0)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : ¬ p 2 5 := fun t => c1716 h _x4 _x3 _x22 _x27 t h4
  have h7 : ¬ p 1 3 := fun t => c1188 h _x4 _x1 t _x22 _x27 _x23
  have h8 : ¬ p 3 6 := fun t => c2004 h h3 _x4 h5 t _x22 _x27
  exact c2389 h _x13 h7 h8 h0 h6 h2
theorem c6513 (_x16 : ¬ p 2 5) (_x22 : ¬ p 3 7) (_x13 : ¬ p 1 7) (_x23 : p 4 5) (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1013 h t h0 _x16 h2 _x12 _x13)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c2421 h _x13 _x12 h2 _x16 t _x22)
  exact c1682 h h3 _x3 h4 h1 _x23 _x27
theorem c6514 (_x14 : p 2 3) (_x13 : ¬ p 1 7) (_x23 : p 4 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c6512 h t _x13 _x23 _x4 _x3 _x1 _x12 _x27
  have h1 : p 2 5 := Classical.byContradiction (fun t => c6513 h t h0 _x13 _x23 _x3 _x12 _x27)
  have h2 : ¬ p 2 6 := fun t => c6510 h t _x3 _x1 _x12 _x27
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h5 : ¬ p 0 7 := fun t => c1682 h t _x3 _x14 h4 _x23 _x27
  have h6 : ¬ p 1 3 := fun t => c16 h _x4 _x1 t _x14 h1 _x23
  exact c633 h h5 h3 h2 _x12 h6 h0
theorem c6515 (_x13 : ¬ p 1 7) (_x23 : p 4 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c6510 h t _x3 _x1 _x12 _x27
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 3 7 := fun t => c6512 h t _x13 _x23 _x4 _x3 _x1 _x12 _x27
  have h6 : p 2 5 := Classical.byContradiction (fun t => c6513 h t h5 _x13 _x23 _x3 _x12 _x27)
  have h7 : ¬ p 2 3 := fun t => c6514 h t _x13 _x23 _x4 _x3 _x1 _x12 _x27
  have h8 : p 1 5 := Classical.byContradiction (fun t => c2405 h _x13 t h4 h0 h7 h5)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c631 h t h1 h7 h5 _x13 _x12)
  exact c698 h h9 _x1 h8 h6 h2 h3
theorem c6516 (_x23 : p 4 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c6510 h t _x3 _x1 _x12 _x27
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c6515 h t _x23 _x4 _x3 _x1 _x12 _x27)
  have h5 : ¬ p 3 4 := fun t => c1224 h _x3 _x1 h4 _x27 _x23 t
  have h6 : ¬ p 1 3 := fun t => c1236 h _x4 _x3 t h4 _x27 _x23
  have h7 : ¬ p 0 6 := fun t => c1462 h t _x1 h4 _x27 _x23 h3
  have h8 : ¬ p 2 5 := fun t => c838 h _x4 _x1 h4 _x27 t h2
  have h9 : p 3 5 := Classical.byContradiction (fun t => c433 h h7 h1 h8 t h6 _x12)
  have h10 : ¬ p 2 7 := fun t => c1708 h _x4 _x3 h9 _x27 t h2
  have h11 : ¬ p 4 7 := fun t => c1220 h _x3 _x1 h4 t _x23 h9
  exact c2311 h _x12 h6 h5 h11 h10 h0
theorem c6517 (_x6 : ¬ p 0 6) (_x13 : p 1 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h1 : ¬ p 2 5 := fun t => c838 h _x4 _x1 _x13 _x27 t h0
  have h2 : ¬ p 4 5 := fun t => c6516 h t _x4 _x3 _x1 _x12 _x27
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 1 4 := Classical.byContradiction (fun t => c745 h _x6 h3 h1 h2 t _x12)
  have h6 : ¬ p 3 5 := fun t => c1252 h _x4 _x3 t _x27 _x13 h5
  have h7 : p 1 3 := Classical.byContradiction (fun t => c433 h _x6 h3 h1 h6 t _x12)
  have h8 : ¬ p 2 7 := fun t => c332 h _x4 _x3 h7 _x13 t h0
  have h9 : p 4 7 := Classical.byContradiction (fun t => c1913 h _x6 h3 h8 t h2 h4)
  have h10 : ¬ p 2 3 := fun t => c286 h _x3 _x1 _x13 h9 h0 t
  have h11 : ¬ p 1 5 := fun t => c1232 h _x4 _x3 h7 t _x27 h9
  exact c425 h _x6 h3 h10 h6 h11 _x12
theorem c6518 (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x6 : p 0 6) (_x13 : p 1 7) (_x23 : ¬ p 4 5) (_x3 : p 0 3) (_x15 : p 2 4) (_x24 : p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 1 2 := fun t => c206 h _x6 _x3 _x9 t _x15 _x24
  have h1 : ¬ p 4 7 := fun t => c1324 h _x6 _x3 _x9 _x13 t _x24
  exact c2441 h _x12 h0 _x18 h1 _x23 _x26
theorem c6519 (_x13 : p 1 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c6516 h t _x4 _x3 _x1 _x12 _x27
  have h1 : ¬ p 2 6 := fun t => c6510 h t _x3 _x1 _x12 _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 2 5 := fun t => c838 h _x4 _x1 _x13 _x27 t h2
  have h6 : p 0 6 := Classical.byContradiction (fun t => c6517 h t _x13 _x4 _x3 _x1 _x12 _x27)
  have h7 : ¬ p 2 7 := fun t => c930 h h6 _x1 _x13 t h2 h3
  have h8 : ¬ p 1 3 := fun t => c6518 h t h7 h6 _x13 h0 _x3 h2 h3 _x12 h4
  have h9 : p 3 4 := Classical.byContradiction (fun t => c2105 h _x12 h8 t h0 h5 h1)
  have h10 : p 3 7 := Classical.byContradiction (fun t => c2391 h _x12 h8 t h7 h5 h4)
  exact c1314 h h6 _x1 _x13 h10 h9 h3
theorem c6520 (_x18 : ¬ p 2 7) (_x9 : ¬ p 1 3) (_x6 : p 0 6) (_x13 : ¬ p 1 7) (_x23 : ¬ p 4 5) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x1 : p 0 1) (_x15 : p 2 4) (_x24 : p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 0 5 := Classical.byContradiction (fun t => c1025 h t h0 _x18 _x13 _x12 _x26)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c2453 h _x13 t _x23 _x26 _x17 _x18)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c2381 h _x13 _x9 t _x26 _x17 _x18)
  have h4 : ¬ p 2 3 := fun t => c26 h h1 _x1 h2 _x15 t h3
  have h5 : ¬ p 1 5 := fun t => c1126 h _x6 _x3 h3 t h2 _x24
  have h6 : ¬ p 3 6 := fun t => c1078 h h1 _x1 h2 _x24 t h3
  exact c2407 h _x13 h5 _x26 h6 h4 _x18
theorem c6521 (_x9 : ¬ p 1 3) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c6519 h t _x4 _x3 _x1 _x12 _x27
  have h1 : ¬ p 4 5 := fun t => c6516 h t _x4 _x3 _x1 _x12 _x27
  have h2 : ¬ p 2 6 := fun t => c6510 h t _x3 _x1 _x12 _x27
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 2 7 := Classical.byContradiction (fun t => c6520 h t _x9 _x6 h0 h1 h2 _x3 _x1 h4 h5 _x12 h6)
  have h8 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t _x27 h7 h4
  have h9 : ¬ p 0 5 := fun t => c1954 h _x6 t _x27 h7 h4 h5
  exact c437 h h9 h3 h2 _x12 _x9 h8
theorem c6522 (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c6519 h t _x4 _x3 _x1 _x12 _x27
  have h1 : ¬ p 4 5 := fun t => c6516 h t _x4 _x3 _x1 _x12 _x27
  have h2 : ¬ p 2 6 := fun t => c6510 h t _x3 _x1 _x12 _x27
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 1 3 := Classical.byContradiction (fun t => c6521 h t _x6 _x4 _x3 _x1 _x12 _x27)
  have h8 : ¬ p 2 3 := fun t => c134 h _x6 _x1 h7 t h4 h5
  have h9 : ¬ p 1 2 := fun t => c206 h _x6 _x3 h7 t h4 h5
  have h10 : p 3 4 := Classical.byContradiction (fun t => c2041 h _x12 h9 h8 t h1 h6)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c2437 h h0 h9 h2 h6 h1 t)
  have h12 : p 2 7 := Classical.byContradiction (fun t => c6503 h t h9 h10 h0 h1 _x3 _x1 _x12 _x27)
  have h13 : ¬ p 1 5 := fun t => c2224 h t h7 h10 h4 h12 _x27
  have h14 : ¬ p 0 7 := fun t => c258 h t _x1 h7 h10 h4 h12
  have h15 : ¬ p 3 5 := fun t => c1184 h _x4 _x1 h7 t _x27 h11
  exact c545 h h14 h3 h8 h15 h13 h0
theorem c6523 (_x18 : p 2 7) (_x9 : p 1 3) (_x4 : p 0 4) (_x3 : p 0 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c6522 h t _x4 _x3 _x1 _x12 _x27
  have h1 : ¬ p 1 7 := fun t => c6519 h t _x4 _x3 _x1 _x12 _x27
  have h2 : ¬ p 4 5 := fun t => c6516 h t _x4 _x3 _x1 _x12 _x27
  have h3 : ¬ p 2 6 := fun t => c6510 h t _x3 _x1 _x12 _x27
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t _x27 _x18 h5
  have h8 : ¬ p 1 5 := fun t => c826 h _x4 _x1 t _x27 _x18 h5
  have h9 : ¬ p 3 7 := fun t => c262 h _x4 _x1 _x9 t _x18 h5
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1021 h t h4 h3 h6 h8 h1)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c425 h h0 h4 t h7 h8 _x12)
  have h12 : p 3 4 := Classical.byContradiction (fun t => c2567 h h1 _x12 h6 h2 t h9)
  have h13 : p 2 5 := Classical.byContradiction (fun t => c2415 h h1 _x12 h3 t h7 h9)
  exact c1726 h h10 _x4 h12 h11 h13 _x27
theorem c6524 (_x9 : p 1 3) (_x4 : p 0 4) (_x3 : p 0 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c6522 h t _x4 _x3 _x1 _x12 _x27
  have h1 : ¬ p 1 7 := fun t => c6519 h t _x4 _x3 _x1 _x12 _x27
  have h2 : ¬ p 4 5 := fun t => c6516 h t _x4 _x3 _x1 _x12 _x27
  have h3 : ¬ p 2 6 := fun t => c6510 h t _x3 _x1 _x12 _x27
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 2 7 := fun t => c6523 h t _x9 _x4 _x3 _x1 _x12 _x27
  have h7 : p 0 5 := Classical.byContradiction (fun t => c1025 h t h4 h6 h1 _x12 h5)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c2453 h h1 t h2 h5 h3 h6)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c1913 h h0 h4 h6 t h2 h5)
  exact c1228 h h7 _x3 _x9 h8 h9 _x27
theorem c6525 (_x18 : ¬ p 2 7) (_x9 : ¬ p 1 3) (_x6 : ¬ p 0 6) (_x13 : ¬ p 1 7) (_x23 : ¬ p 4 5) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x1 : p 0 1) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 1 4 := Classical.byContradiction (fun t => c2453 h _x13 t _x23 h1 _x17 _x18)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c1913 h _x6 h0 _x18 t _x23 h1)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c2381 h _x13 _x9 t h1 _x17 _x18)
  exact c1200 h _x3 _x1 h2 h3 _x27 h4
theorem c6526 (_x4 : p 0 4) (_x3 : p 0 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c6510 h t _x3 _x1 _x12 _x27
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 4 5 := fun t => c6516 h t _x4 _x3 _x1 _x12 _x27
  have h5 : ¬ p 1 7 := fun t => c6519 h t _x4 _x3 _x1 _x12 _x27
  have h6 : ¬ p 0 6 := fun t => c6522 h t _x4 _x3 _x1 _x12 _x27
  have h7 : ¬ p 1 3 := fun t => c6524 h t _x4 _x3 _x1 _x12 _x27
  have h8 : p 2 7 := Classical.byContradiction (fun t => c6525 h t h7 h6 h5 h4 h0 _x3 _x1 _x27)
  have h9 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t _x27 h8 h2
  have h10 : p 2 5 := Classical.byContradiction (fun t => c433 h h6 h1 t h9 h7 _x12)
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1439 h t h6 h3 h9 h7 h5)
  have h12 : ¬ p 3 7 := fun t => c1716 h _x4 _x3 t _x27 h10 h2
  have h13 : ¬ p 3 4 := fun t => c1694 h h11 _x3 t h2 h10 _x27
  exact c2567 h h5 _x12 h3 h4 h13 h12
theorem c6527 (_x23 : ¬ p 4 5) (_x3 : p 0 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c6526 h t _x3 _x1 _x12 _x27
  have h1 : ¬ p 2 6 := fun t => c6510 h t _x3 _x1 _x12 _x27
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 1 2 := Classical.byContradiction (fun t => c731 h h0 h2 t _x12 h5 _x23)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c751 h h0 h2 h1 _x12 t _x23)
  have h8 : ¬ p 3 6 := fun t => c128 h _x3 _x1 h6 h3 h4 t
  have h9 : p 2 3 := Classical.byContradiction (fun t => c1523 h h0 h2 t h8 h5 _x23)
  have h10 : ¬ p 0 7 := fun t => c574 h t _x3 h9 h6 h7 _x27
  have h11 : ¬ p 2 7 := fun t => c514 h _x3 _x1 h7 _x27 t h9
  exact c1925 h h10 h0 _x23 h5 h1 h11
theorem c6528 (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x3 : p 0 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c6527 h t _x3 _x1 _x12 _x27)
  have h1 : ¬ p 0 4 := fun t => c6526 h t _x3 _x1 _x12 _x27
  have h2 : ¬ p 2 6 := fun t => c6510 h t _x3 _x1 _x12 _x27
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 1 4 := Classical.byContradiction (fun t => c957 h _x7 h1 t _x12 h2 _x18)
  have h8 : ¬ p 3 7 := fun t => c1196 h _x3 _x1 h7 h0 _x27 t
  have h9 : p 1 3 := Classical.byContradiction (fun t => c633 h _x7 h3 h2 _x12 t h8)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c1837 h _x7 h3 h2 h6 t h8)
  have h11 : ¬ p 0 6 := fun t => c1062 h t _x1 h9 h10 h0 h5
  have h12 : ¬ p 4 7 := fun t => c1200 h _x3 _x1 h7 t _x27 h10
  have h13 : ¬ p 2 5 := fun t => c28 h _x3 _x1 h7 h4 t h10
  exact c1935 h h11 h1 h12 _x18 h13 h6
theorem c6529 (_x7 : p 0 7) (_x3 : p 0 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c6527 h t _x3 _x1 _x12 _x27)
  have h1 : ¬ p 0 4 := fun t => c6526 h t _x3 _x1 _x12 _x27
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 1 2 := fun t => c794 h _x7 _x1 t h3 h0 _x27
  have h6 : ¬ p 3 6 := fun t => c1978 h _x7 _x3 t h4 h0 _x27
  have h7 : ¬ p 2 3 := fun t => c1682 h _x7 _x3 t h3 h0 _x27
  have h8 : p 3 4 := Classical.byContradiction (fun t => c177 h h1 h2 h5 _x12 h6 t)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c187 h h1 h2 h7 h6 _x12 t)
  have h10 : ¬ p 1 7 := fun t => c1224 h _x3 _x1 t _x27 h0 h8
  have h11 : ¬ p 2 5 := fun t => c1694 h _x7 _x3 h8 h3 t _x27
  have h12 : ¬ p 3 7 := fun t => c1196 h _x3 _x1 h9 h0 _x27 t
  exact c6513 h h11 h12 h10 h0 _x3 _x12 _x27
theorem c6530 (_x16 : ¬ p 2 5) (_x3 : p 0 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6529 h t _x3 _x1 _x12 _x27
  have h1 : p 2 7 := Classical.byContradiction (fun t => c6528 h h0 t _x3 _x1 _x12 _x27)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c6527 h t _x3 _x1 _x12 _x27)
  have h3 : ¬ p 0 4 := fun t => c6526 h t _x3 _x1 _x12 _x27
  have h4 : ¬ p 2 6 := fun t => c6510 h t _x3 _x1 _x12 _x27
  have h5 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h6 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h8 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h9 : p 1 7 := Classical.byContradiction (fun t => c1013 h h0 h5 _x16 h8 _x12 t)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c747 h h3 h5 _x16 h8 _x12 t)
  have h11 : ¬ p 3 4 := fun t => c1224 h _x3 _x1 h9 _x27 h2 t
  have h12 : ¬ p 0 5 := fun t => c830 h t _x1 h9 h1 h6 h2
  have h13 : ¬ p 3 7 := fun t => c1196 h _x3 _x1 h10 h2 _x27 t
  have h14 : p 4 7 := Classical.byContradiction (fun t => c5025 h h8 h7 t h0 h10 h13 h4 h12 h1 _x12 h3)
  have h15 : ¬ p 2 3 := fun t => c274 h _x3 _x1 h10 h14 h1 t
  exact c1607 h h12 h3 h11 h15 h4 h8
theorem c6531 (_x22 : ¬ p 3 7) (_x3 : p 0 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6529 h t _x3 _x1 _x12 _x27
  have h1 : p 2 7 := Classical.byContradiction (fun t => c6528 h h0 t _x3 _x1 _x12 _x27)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c6527 h t _x3 _x1 _x12 _x27)
  have h3 : ¬ p 2 6 := fun t => c6510 h t _x3 _x1 _x12 _x27
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : p 3 5 := Classical.byContradiction (fun t => c1837 h h0 h4 h3 h7 t _x22)
  have h9 : ¬ p 3 6 := fun t => c2602 h h1 h5 h6 t h8 _x27
  have h10 : ¬ p 1 2 := fun t => c8 h _x3 _x1 t h5 h2 h8
  exact c625 h h0 h4 h10 _x12 h9 _x22
theorem c6532 (_x3 : p 0 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 2 6 := fun t => c6510 h t _x3 _x1 _x12 _x27
  have h3 : ¬ p 0 4 := fun t => c6526 h t _x3 _x1 _x12 _x27
  have h4 : p 4 5 := Classical.byContradiction (fun t => c6527 h t _x3 _x1 _x12 _x27)
  have h5 : ¬ p 0 7 := fun t => c6529 h t _x3 _x1 _x12 _x27
  have h6 : p 2 7 := Classical.byContradiction (fun t => c6528 h h5 t _x3 _x1 _x12 _x27)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c6530 h t _x3 _x1 _x12 _x27)
  have h8 : p 3 7 := Classical.byContradiction (fun t => c6531 h t _x3 _x1 _x12 _x27)
  have h9 : ¬ p 0 5 := fun t => c1710 h t _x3 h8 h6 h0 h4
  have h10 : ¬ p 1 2 := fun t => c488 h _x3 _x1 t h7 _x27 h8
  have h11 : ¬ p 1 4 := fun t => c1196 h _x3 _x1 t h4 _x27 h8
  exact c759 h h9 h3 h11 h10 h2 h1
theorem c6533 (_x16 : p 2 5) (_x4 : ¬ p 0 4) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x7 : ¬ p 0 7) (_x18 : p 2 7) (_x23 : p 4 5) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 3 6 := fun t => c2604 h _x16 h1 h2 t _x22 _x27
  have h4 : p 1 4 := Classical.byContradiction (fun t => c227 h _x4 h0 h3 _x17 _x8 t)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c655 h _x7 h0 h3 _x17 _x8 t)
  have h6 : ¬ p 0 5 := fun t => c808 h t _x1 h4 h1 _x18 _x27
  have h7 : ¬ p 0 6 := fun t => c1462 h t _x1 h5 _x27 _x23 h2
  have h8 : ¬ p 2 3 := fun t => c2262 h h5 h4 _x23 _x16 t _x22
  have h9 : ¬ p 3 5 := fun t => c2250 h h5 h4 h1 _x16 t _x22
  exact c479 h h7 h6 h9 h8 _x8 _x12
theorem c6534 (_x5 : ¬ p 0 5) (_x16 : ¬ p 2 5) (_x8 : ¬ p 1 2) (_x18 : p 2 7) (_x23 : p 4 5) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 2 3 := Classical.byContradiction (fun t => c455 h _x5 _x3 t _x8 _x12 h1)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c465 h _x5 _x3 t _x12 _x8 _x16)
  exact c2578 h _x18 h2 h3 h0 _x23 _x27
theorem c6535 (_x16 : ¬ p 2 5) (_x8 : ¬ p 1 2) (_x7 : ¬ p 0 7) (_x18 : p 2 7) (_x23 : p 4 5) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 0 5 := Classical.byContradiction (fun t => c6534 h t _x16 _x8 _x18 _x23 h0 _x12 _x27)
  have h5 : ¬ p 0 6 := fun t => c1954 h t h4 _x27 _x18 h1 h2
  have h6 : ¬ p 1 7 := fun t => c830 h h4 _x1 t _x18 h1 _x23
  exact c1055 h _x7 h5 h3 _x16 _x8 h6
theorem c6536 (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x7 : ¬ p 0 7) (_x18 : p 2 7) (_x23 : p 4 5) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c6535 h t _x8 _x7 _x18 _x23 _x1 _x12 _x27)
  have h4 : ¬ p 3 6 := fun t => c2604 h h3 h1 h2 t _x22 _x27
  have h5 : p 0 4 := Classical.byContradiction (fun t => c6533 h h3 t _x8 _x17 _x22 _x7 _x18 _x23 _x1 _x12 _x27)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c655 h _x7 h0 h4 _x17 _x8 t)
  exact c838 h h5 _x1 h6 _x27 h3 h1
theorem c6537 (_x13 : p 1 7) (_x16 : p 2 5) (_x4 : ¬ p 0 4) (_x8 : p 1 2) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h1 : ¬ p 1 3 := fun t => c2180 h t _x8 h0 _x23 _x27 _x22
  have h2 : ¬ p 0 2 := fun t => c840 h t _x1 _x13 _x27 _x23 h0
  have h3 : ¬ p 3 4 := fun t => c2190 h _x13 _x8 _x16 _x23 t _x22
  exact c197 h _x4 h2 _x17 _x12 h1 h3
theorem c6538 (_x16 : p 2 5) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x7 : ¬ p 0 7) (_x18 : p 2 7) (_x23 : p 4 5) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c6536 h t _x17 _x22 _x7 _x18 _x23 _x1 _x12 _x27)
  have h2 : ¬ p 1 3 := fun t => c2180 h t h1 h0 _x23 _x27 _x22
  have h3 : ¬ p 0 4 := fun t => c804 h t _x1 h1 _x18 _x27 _x23
  have h4 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 3 6 := fun t => c2604 h _x16 h0 h5 t _x22 _x27
  have h8 : ¬ p 1 7 := fun t => c6537 h t _x16 h3 h1 _x17 _x22 _x23 _x1 _x12 _x27
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1423 h _x7 t h6 h7 h2 h8)
  have h10 : p 4 7 := Classical.byContradiction (fun t => c1331 h h3 h4 h7 _x12 h8 t)
  exact c802 h h9 _x1 h1 _x18 h10 _x23
theorem c6539 (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x7 : ¬ p 0 7) (_x18 : p 2 7) (_x23 : p 4 5) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 1 2 := Classical.byContradiction (fun t => c6536 h t _x17 _x22 _x7 _x18 _x23 _x1 _x12 _x27)
  have h5 : ¬ p 1 3 := fun t => c2180 h t h4 h1 _x23 _x27 _x22
  have h6 : ¬ p 2 5 := fun t => c6538 h t _x17 _x22 _x7 _x18 _x23 _x1 _x12 _x27
  have h7 : p 0 2 := Classical.byContradiction (fun t => c435 h h0 t h6 h3 _x12 h5)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c451 h t h0 h5 _x12 _x17 h6)
  have h9 : ¬ p 3 4 := fun t => c1648 h h8 h7 h1 t _x22 _x27
  have h10 : ¬ p 1 7 := fun t => c840 h h7 _x1 t _x27 _x23 h1
  have h11 : ¬ p 0 6 := fun t => c1918 h t h7 _x18 _x27 _x23 h2
  have h12 : ¬ p 4 7 := fun t => c802 h h8 _x1 h4 _x18 t _x23
  exact c1327 h h11 h0 h9 h12 h10 _x12
theorem c6540 (_x22 : p 3 7) (_x7 : ¬ p 0 7) (_x18 : p 2 7) (_x23 : p 4 5) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 2 6 := Classical.byContradiction (fun t => c6539 h t _x22 _x7 _x18 _x23 _x1 _x12 _x27)
  have h5 : ¬ p 3 5 := fun t => c2636 h _x18 h4 h2 _x23 t _x22
  have h6 : p 1 7 := Classical.byContradiction (fun t => c1397 h _x7 h0 h5 h3 _x12 t)
  have h7 : ¬ p 1 2 := fun t => c2434 h h6 t h4 h2 _x23 _x27
  have h8 : ¬ p 0 2 := fun t => c840 h t _x1 h6 _x27 _x23 h1
  exact c419 h h0 h8 h7 _x12 h3 h5
theorem c6541 (_x13 : p 1 7) (_x16 : p 2 5) (_x8 : ¬ p 1 2) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x7 : ¬ p 0 7) (_x23 : p 4 5) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 0 2 := fun t => c840 h t _x1 _x13 _x27 _x23 h1
  have h4 : ¬ p 0 6 := fun t => c1462 h t _x1 _x13 _x27 _x23 h2
  have h5 : ¬ p 1 4 := fun t => c2458 h _x13 t h2 _x17 _x16 _x27
  have h6 : p 4 7 := Classical.byContradiction (fun t => c295 h h0 h3 _x8 h5 t _x22)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c625 h _x7 h3 _x8 _x12 t _x22)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c661 h _x7 h4 _x12 _x8 t _x22)
  exact c2580 h _x16 h8 h7 h2 h6 _x27
theorem c6542 (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x7 : ¬ p 0 7) (_x18 : p 2 7) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 3 5 := Classical.byContradiction (fun t => c1397 h _x7 h0 t h3 _x12 _x13)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c1409 h t h0 _x22 _x13 _x12 h3)
  have h6 : ¬ p 3 6 := fun t => c2602 h _x18 h1 h2 t h4 _x27
  have h7 : ¬ p 0 4 := fun t => c1932 h h5 t h2 _x17 _x18 _x27
  have h8 : ¬ p 1 4 := fun t => c808 h h5 _x1 t h1 _x18 _x27
  exact c1341 h _x7 h7 h8 _x12 h6 _x22
theorem c6543 (_x17 : p 2 6) (_x7 : ¬ p 0 7) (_x18 : p 2 7) (_x23 : p 4 5) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c6540 h t _x7 _x18 _x23 _x1 _x12 _x27
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c6542 h t _x17 h0 _x7 _x18 _x1 _x12 _x27)
  have h3 : ¬ p 1 2 := fun t => c2434 h h2 t _x17 h1 _x23 _x27
  have h4 : ¬ p 2 5 := fun t => c6541 h h2 t h3 _x17 h0 _x7 _x23 _x1 _x12 _x27
  exact c6535 h h4 h3 _x7 _x18 _x23 _x1 _x12 _x27
theorem c6544 (_x2 : ¬ p 0 2) (_x8 : ¬ p 1 2) (_x22 : ¬ p 3 7) (_x7 : ¬ p 0 7) (_x18 : p 2 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 3 5 := Classical.byContradiction (fun t => c419 h _x3 _x2 _x8 _x12 h2 t)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c625 h _x7 _x2 _x8 _x12 t _x22)
  exact c2602 h _x18 h0 h1 h4 h3 _x27
theorem c6545 (_x8 : ¬ p 1 2) (_x7 : ¬ p 0 7) (_x18 : p 2 7) (_x23 : p 4 5) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c6543 h t _x7 _x18 _x23 _x1 _x12 _x27
  have h1 : ¬ p 3 7 := fun t => c6540 h t _x7 _x18 _x23 _x1 _x12 _x27
  have h2 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c6544 h t _x8 h1 _x7 _x18 h2 _x12 _x27)
  have h6 : ¬ p 1 7 := fun t => c840 h h5 _x1 t _x27 _x23 h3
  have h7 : ¬ p 0 6 := fun t => c1918 h t h5 _x18 _x27 _x23 h4
  exact c657 h h7 h2 h1 h6 _x8 h0
theorem c6546 (_x13 : ¬ p 1 7) (_x4 : ¬ p 0 4) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x7 : ¬ p 0 7) (_x23 : p 4 5) (_x3 : ¬ p 0 3) (_x1 : p 0 1) (_x15 : p 2 4) (_x24 : p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c649 h _x7 _x3 t _x17 _x12 _x13)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c1397 h _x7 _x3 t _x26 _x12 _x13)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c1409 h t _x3 _x22 _x13 _x12 _x26)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c635 h _x3 t _x17 _x12 _x13 _x22)
  have h4 : ¬ p 3 6 := fun t => c1522 h h2 h3 h0 t _x24 _x23
  have h5 : ¬ p 1 4 := fun t => c26 h h2 _x1 t _x15 h0 h1
  exact c1341 h _x7 _x4 h5 _x12 h4 _x22
theorem c6547 (_x7 : ¬ p 0 7) (_x18 : p 2 7) (_x23 : p 4 5) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 3 7 := fun t => c6540 h t _x7 _x18 _x23 _x1 _x12 _x27
  have h5 : ¬ p 2 6 := fun t => c6543 h t _x7 _x18 _x23 _x1 _x12 _x27
  have h6 : p 1 2 := Classical.byContradiction (fun t => c6545 h t _x7 _x18 _x23 _x1 _x12 _x27)
  have h7 : ¬ p 0 4 := fun t => c804 h t _x1 h6 _x18 _x27 _x23
  have h8 : p 1 7 := Classical.byContradiction (fun t => c6546 h t h7 h5 h4 _x7 _x23 h0 _x1 h1 h2 _x12 h3)
  have h9 : ¬ p 0 2 := fun t => c840 h t _x1 h8 _x27 _x23 h1
  have h10 : p 1 3 := Classical.byContradiction (fun t => c633 h _x7 h9 h5 _x12 t h4)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c1837 h _x7 h9 h5 h3 t h4)
  exact c2234 h h8 h10 h11 _x23 h1 _x18
theorem c6548 (_x2 : ¬ p 0 2) (_x11 : ¬ p 1 5) (_x8 : ¬ p 1 2) (_x18 : p 2 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 3 5 := Classical.byContradiction (fun t => c419 h _x3 _x2 _x8 _x12 h2 t)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c415 h _x3 _x2 _x8 _x11 h2 t)
  exact c2602 h _x18 h0 h1 h4 h3 _x27
theorem c6549 (_x18 : p 2 7) (_x23 : p 4 5) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c6547 h t _x18 _x23 _x1 _x12 _x27)
  have h4 : ¬ p 1 2 := fun t => c794 h h3 _x1 t h1 _x23 _x27
  have h5 : ¬ p 1 5 := fun t => c822 h h3 _x1 t _x23 h1 _x18
  have h6 : p 0 2 := Classical.byContradiction (fun t => c6548 h t h5 h4 _x18 h0 _x12 _x27)
  have h7 : ¬ p 1 7 := fun t => c840 h h6 _x1 t _x27 _x23 h1
  have h8 : ¬ p 2 6 := fun t => c1906 h h3 h6 t h2 _x23 _x27
  have h9 : ¬ p 0 6 := fun t => c1918 h t h6 _x18 _x27 _x23 h2
  have h10 : p 3 7 := Classical.byContradiction (fun t => c657 h h9 h0 t h7 h4 h8)
  have h11 : ¬ p 3 5 := fun t => c1650 h h3 h6 h1 _x23 t h10
  exact c461 h h9 h0 h11 h5 h4 h8
theorem c6550 (_x20 : ¬ p 3 5) (_x2 : p 0 2) (_x13 : ¬ p 1 7) (_x7 : p 0 7) (_x23 : p 4 5) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 2 6 := fun t => c1906 h _x7 _x2 t h0 _x23 _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h3 : ¬ p 1 2 := fun t => c794 h _x7 _x1 t h2 _x23 _x27
  have h4 : ¬ p 2 7 := fun t => c6549 h t _x23 _x1 _x12 _x27
  have h5 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 1 3 := Classical.byContradiction (fun t => c2381 h _x13 t _x20 h6 h1 h4)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c2423 h _x13 _x12 h6 _x20 t h4)
  have h9 : p 3 7 := Classical.byContradiction (fun t => c2369 h _x12 h3 h4 t _x20 h6)
  have h10 : ¬ p 4 7 := fun t => c264 h _x2 _x1 h7 h9 t h2
  have h11 : ¬ p 3 4 := fun t => c1178 h _x7 _x1 h7 t _x23 _x27
  have h12 : ¬ p 0 6 := fun t => c134 h t _x1 h7 h8 h2 h0
  exact c1327 h h12 h5 h11 h10 _x13 _x12
theorem c6551 (_x2 : p 0 2) (_x13 : ¬ p 1 7) (_x7 : p 0 7) (_x23 : p 4 5) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c6549 h t _x23 _x1 _x12 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 2 6 := fun t => c1906 h _x7 _x2 t h2 _x23 _x27
  have h5 : p 3 5 := Classical.byContradiction (fun t => c6550 h t _x2 _x13 _x7 _x23 _x1 _x12 _x27)
  have h6 : ¬ p 3 4 := fun t => c1646 h _x7 _x2 h1 t h5 _x27
  have h7 : ¬ p 1 3 := fun t => c24 h _x2 _x1 t h5 _x23 h1
  have h8 : ¬ p 3 7 := fun t => c1650 h _x7 _x2 h1 _x23 h5 t
  have h9 : p 4 7 := Classical.byContradiction (fun t => c2311 h _x12 h7 h6 t h0 h4)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c2393 h t h7 h8 h0 h4 h3)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c2391 h _x12 h7 h8 h0 t h3)
  exact c818 h _x7 _x1 h10 h11 h1 h9
theorem c6552 (_x13 : ¬ p 1 7) (_x7 : p 0 7) (_x23 : p 4 5) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h1 : ¬ p 1 2 := fun t => c794 h _x7 _x1 t h0 _x23 _x27
  have h2 : ¬ p 2 7 := fun t => c6549 h t _x23 _x1 _x12 _x27
  have h3 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 0 2 := fun t => c6551 h t _x13 _x7 _x23 _x1 _x12 _x27
  have h7 : p 3 5 := Classical.byContradiction (fun t => c419 h h3 h6 h1 _x12 h5 t)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1025 h t h6 h2 _x13 _x12 h5)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c641 h h3 h6 h2 _x13 _x12 t)
  have h10 : ¬ p 1 3 := fun t => c1066 h h8 _x1 t h9 h4 _x23
  have h11 : ¬ p 0 4 := fun t => c2002 h _x7 t h4 h9 h7 _x27
  have h12 : ¬ p 4 7 := fun t => c2014 h _x7 h8 h7 h9 h4 t
  exact c327 h h11 h3 h10 h1 h2 h12
theorem c6553 (_x7 : p 0 7) (_x23 : p 4 5) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c6549 h t _x23 _x1 _x12 _x27
  have h1 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 1 2 := fun t => c794 h _x7 _x1 t h2 _x23 _x27
  have h6 : p 1 7 := Classical.byContradiction (fun t => c6552 h t _x7 _x23 _x1 _x12 _x27)
  have h7 : ¬ p 0 2 := fun t => c840 h t _x1 h6 _x27 _x23 h2
  have h8 : ¬ p 0 6 := fun t => c1462 h t _x1 h6 _x27 _x23 h3
  have h9 : p 3 5 := Classical.byContradiction (fun t => c419 h h1 h7 h5 _x12 h4 t)
  have h10 : p 3 7 := Classical.byContradiction (fun t => c659 h h8 h1 t h0 h5 _x12)
  have h11 : ¬ p 0 4 := fun t => c1216 h t _x1 h6 h10 h9 _x23
  have h12 : ¬ p 1 4 := fun t => c1194 h _x7 _x1 t _x23 h9 h10
  have h13 : p 4 7 := Classical.byContradiction (fun t => c971 h h8 h11 t h0 h5 _x12)
  have h14 : p 2 5 := Classical.byContradiction (fun t => c747 h h11 h7 t h4 _x12 h12)
  have h15 : ¬ p 0 5 := fun t => c834 h t _x1 h6 h13 h2 h14
  have h16 : ¬ p 1 3 := fun t => c1182 h _x7 _x1 t h9 _x23 h13
  have h17 : ¬ p 3 6 := fun t => c2604 h h14 h2 h3 t h10 _x27
  exact c411 h h15 h7 h5 h16 h17 h4
theorem c6554 (_x9 : ¬ p 1 3) (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x23 : p 4 5) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c645 h _x7 _x3 _x9 _x12 t _x18)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c663 h _x7 _x6 _x12 _x9 t _x18)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c643 h _x6 _x2 _x18 t _x9 _x12)
  exact c2590 h h1 h2 h3 _x27 _x23 h0
theorem c6555 (_x13 : p 1 7) (_x23 : p 4 5) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6553 h t _x23 _x1 _x12 _x27
  have h1 : ¬ p 2 7 := fun t => c6549 h t _x23 _x1 _x12 _x27
  have h2 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 0 2 := fun t => c840 h t _x1 _x13 _x27 _x23 h3
  have h7 : ¬ p 0 6 := fun t => c1462 h t _x1 _x13 _x27 _x23 h4
  have h8 : p 1 3 := Classical.byContradiction (fun t => c6554 h t h7 h6 h0 h1 _x23 h2 _x12 _x27)
  have h9 : ¬ p 2 3 := fun t => c2210 h _x13 h8 t h3 _x23 _x27
  have h10 : ¬ p 3 6 := fun t => c2506 h _x13 h8 t h4 _x23 _x27
  have h11 : p 0 5 := Classical.byContradiction (fun t => c1879 h h0 t h5 h10 h9 h1)
  have h12 : p 1 2 := Classical.byContradiction (fun t => c653 h h0 h2 h10 _x12 t h1)
  have h13 : p 2 5 := Classical.byContradiction (fun t => c1861 h h0 h2 h10 h5 t h1)
  have h14 : ¬ p 4 7 := fun t => c834 h h11 _x1 _x13 t h3 h13
  have h15 : ¬ p 2 6 := fun t => c2434 h _x13 h12 t h4 _x23 _x27
  have h16 : p 3 4 := Classical.byContradiction (fun t => c1783 h h7 h2 t h14 h1 h15)
  have h17 : p 3 5 := Classical.byContradiction (fun t => c1895 h h0 h7 h5 t h9 h1)
  exact c2174 h _x13 h12 h3 h16 h17 _x27
theorem c6556 (_x2 : ¬ p 0 2) (_x23 : p 4 5) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6553 h t _x23 _x1 _x12 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h3 : ¬ p 1 7 := fun t => c6555 h t _x23 _x1 _x12 _x27
  have h4 : p 3 5 := Classical.byContradiction (fun t => c1397 h h0 h2 t h1 _x12 h3)
  have h5 : ¬ p 2 7 := fun t => c6549 h t _x23 _x1 _x12 _x27
  have h6 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1025 h t _x2 h5 h3 _x12 h1)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c641 h h2 _x2 h5 h3 _x12 t)
  have h10 : ¬ p 1 3 := fun t => c1066 h h8 _x1 t h9 h7 _x23
  have h11 : ¬ p 1 4 := fun t => c1078 h h8 _x1 t h7 h9 h4
  have h12 : p 2 6 := Classical.byContradiction (fun t => c645 h h0 h2 h10 _x12 t h5)
  have h13 : p 0 6 := Classical.byContradiction (fun t => c6554 h h10 t _x2 h0 h5 _x23 h2 _x12 _x27)
  have h14 : p 3 4 := Classical.byContradiction (fun t => c319 h h2 _x2 h5 h3 h11 t)
  exact c1628 h h13 h8 h4 h14 h6 h12
theorem c6557 (_x23 : p 4 5) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 2 7 := fun t => c6549 h t _x23 _x1 _x12 _x27
  have h5 : ¬ p 0 7 := fun t => c6553 h t _x23 _x1 _x12 _x27
  have h6 : ¬ p 1 7 := fun t => c6555 h t _x23 _x1 _x12 _x27
  have h7 : p 3 5 := Classical.byContradiction (fun t => c1397 h h5 h0 t h3 _x12 h6)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c6556 h t _x23 _x1 _x12 _x27)
  have h9 : ¬ p 1 3 := fun t => c24 h h8 _x1 t h7 _x23 h1
  have h10 : p 2 6 := Classical.byContradiction (fun t => c645 h h5 h0 h9 _x12 t h4)
  have h11 : ¬ p 1 5 := fun t => c704 h h8 _x1 t _x23 h2 h10
  have h12 : p 2 5 := Classical.byContradiction (fun t => c569 h h5 h0 h9 h11 t h4)
  have h13 : p 3 6 := Classical.byContradiction (fun t => c1405 h h5 h0 t h3 h11 h6)
  have h14 : ¬ p 0 4 := fun t => c1540 h t h8 h12 h7 h13 h2
  have h15 : ¬ p 0 6 := fun t => c1530 h t h8 h1 _x23 h7 h13
  have h16 : p 4 7 := Classical.byContradiction (fun t => c5744 h h4 _x23 h15 h6 h13 h8 h0 h14 h11 h9 t _x27)
  exact c2612 h h10 h1 h16 _x27 h7 h13
theorem c6558 (_x6 : ¬ p 0 6) (_x17 : p 2 6) (_x20 : p 3 5) (_x4 : p 0 4) (_x13 : ¬ p 1 7) (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c6557 h t _x1 _x12 _x27
  have h1 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c651 h _x6 h1 t _x18 _x13 _x12)
  have h4 : ¬ p 0 5 := fun t => c1618 h t _x4 h2 _x17 h3 _x20
  have h5 : ¬ p 4 7 := fun t => c2576 h _x17 h3 _x20 _x27 t h2
  exact c1491 h _x6 h4 h0 h5 _x13 _x12
theorem c6559 (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x2 : p 0 2) (_x20 : p 3 5) (_x13 : ¬ p 1 7) (_x23 : ¬ p 4 5) (_x3 : ¬ p 0 3) (_x15 : p 2 4) (_x24 : p 4 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c1233 h t _x3 _x9 _x13 _x25 _x23)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c2509 h _x13 _x9 t _x26 _x23 _x25)
  exact c1534 h h0 _x2 _x15 _x24 h1 _x20
theorem c6560 (_x9 : ¬ p 1 3) (_x2 : p 0 2) (_x13 : ¬ p 1 7) (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h2 : p 3 5 := Classical.byContradiction (fun t => c1397 h _x7 h1 t h0 _x12 _x13)
  have h3 : ¬ p 4 5 := fun t => c6557 h t _x1 _x12 _x27
  have h4 : p 0 4 := Classical.byContradiction (fun t => c1469 h _x7 t h3 h0 _x12 _x13)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c645 h _x7 h1 _x9 _x12 t _x18)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c6558 h t h7 h2 h4 _x13 _x18 _x1 _x12 _x27)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c6559 h t _x9 _x2 h2 _x13 h3 h1 h5 h6 h0)
  have h10 : ¬ p 2 5 := fun t => c1940 h h8 h4 h9 _x27 t h7
  have h11 : ¬ p 0 5 := fun t => c1956 h h8 t _x27 h9 h5 h7
  exact c571 h h11 h1 _x9 _x13 _x18 h10
theorem c6561 (_x2 : p 0 2) (_x13 : ¬ p 1 7) (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h2 : p 3 5 := Classical.byContradiction (fun t => c1397 h _x7 h1 t h0 _x12 _x13)
  have h3 : ¬ p 4 5 := fun t => c6557 h t _x1 _x12 _x27
  have h4 : p 0 4 := Classical.byContradiction (fun t => c1469 h _x7 t h3 h0 _x12 _x13)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c6560 h t _x2 _x13 _x7 _x18 _x1 _x12 _x27)
  have h8 : ¬ p 3 6 := fun t => c144 h _x2 _x1 h7 t h6 h5
  have h9 : ¬ p 2 5 := fun t => c22 h h4 _x1 h7 h2 t h5
  exact c1861 h _x7 h1 h8 h0 h9 _x18
theorem c6562 (_x13 : ¬ p 1 7) (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c6557 h t _x1 _x12 _x27
  have h1 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 0 4 := Classical.byContradiction (fun t => c1469 h _x7 t h0 h3 _x12 _x13)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c1397 h _x7 h1 t h3 _x12 _x13)
  have h6 : ¬ p 0 2 := fun t => c6561 h t _x13 _x7 _x18 _x1 _x12 _x27
  have h7 : p 2 5 := Classical.byContradiction (fun t => c1013 h _x7 h6 t h3 _x12 _x13)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1025 h t h6 _x18 _x13 _x12 h3)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c641 h h1 h6 _x18 _x13 _x12 t)
  have h10 : ¬ p 1 3 := fun t => c22 h h4 _x1 t h5 h7 h2
  have h11 : ¬ p 2 6 := fun t => c1604 h h8 h4 h2 t h9 h5
  exact c645 h _x7 h1 h10 _x12 h11 _x18
theorem c6563 (_x9 : ¬ p 1 3) (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c6562 h t _x7 _x18 _x1 _x12 _x27)
  have h1 : ¬ p 4 5 := fun t => c6557 h t _x1 _x12 _x27
  have h2 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 0 4 := Classical.byContradiction (fun t => c1115 h t h2 _x9 _x12 h5 h1)
  have h7 : ¬ p 2 5 := fun t => c838 h h6 _x1 h0 _x27 t h3
  have h8 : p 3 7 := Classical.byContradiction (fun t => c2391 h _x12 _x9 t _x18 h7 h5)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c1861 h _x7 h2 t h5 h7 _x18)
  exact c1316 h h6 _x1 h0 h8 h9 h4
theorem c6564 (_x4 : p 0 4) (_x9 : p 1 3) (_x13 : p 1 7) (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x23 : ¬ p 4 5) (_x3 : ¬ p 0 3) (_x1 : p 0 1) (_x15 : p 2 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 2 5 := fun t => c838 h _x4 _x1 _x13 _x27 t _x15
  have h2 : p 3 4 := Classical.byContradiction (fun t => c1697 h _x7 _x3 t _x23 h1 _x18)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c1861 h _x7 _x3 t h0 h1 _x18)
  have h4 : ¬ p 3 5 := fun t => c1222 h _x4 _x1 _x13 _x27 t h2
  have h5 : ¬ p 2 6 := fun t => c142 h _x4 _x1 _x9 h3 t _x15
  exact c1853 h _x7 _x3 h4 h0 h5 _x18
theorem c6565 (_x16 : ¬ p 2 5) (_x4 : ¬ p 0 4) (_x9 : p 1 3) (_x13 : p 1 7) (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x23 : ¬ p 4 5) (_x3 : ¬ p 0 3) (_x1 : p 0 1) (_x15 : p 2 4) (_x24 : p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c1925 h _x7 _x4 _x23 _x26 t _x18)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c1697 h _x7 _x3 t _x23 _x16 _x18)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c1861 h _x7 _x3 t _x26 _x16 _x18)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c1711 h _x4 _x3 t _x18 _x16 _x23)
  have h4 : ¬ p 0 2 := fun t => c140 h t _x1 _x9 h1 _x24 h0
  have h5 : ¬ p 1 4 := fun t => c2326 h _x13 t _x15 h0 h2 h3
  exact c747 h _x4 h4 _x16 _x26 _x12 h5
theorem c6566 (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c6557 h t _x1 _x12 _x27
  have h1 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 1 7 := Classical.byContradiction (fun t => c6562 h t _x7 _x18 _x1 _x12 _x27)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c6563 h t _x7 _x18 _x1 _x12 _x27)
  have h7 : ¬ p 0 4 := fun t => c6564 h t h6 h5 _x7 _x18 h0 h1 _x1 h2 _x27
  have h8 : p 2 6 := Classical.byContradiction (fun t => c1925 h _x7 h7 h0 h4 t _x18)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c6565 h t h7 h6 h5 _x7 _x18 h0 h1 _x1 h2 h3 _x12 h4)
  have h10 : ¬ p 0 6 := fun t => c1006 h t _x1 h5 _x27 h9 h8
  have h11 : ¬ p 3 4 := fun t => c2222 h h5 h6 t h2 h9 _x27
  have h12 : ¬ p 1 4 := fun t => c2458 h h5 t h3 h8 h9 _x27
  have h13 : ¬ p 3 6 := fun t => c2386 h h5 h6 t h8 h9 _x27
  have h14 : p 3 7 := Classical.byContradiction (fun t => c2039 h _x7 h10 h4 h0 h11 t)
  have h15 : p 3 5 := Classical.byContradiction (fun t => c1131 h h7 h1 t h4 _x12 h12)
  have h16 : p 4 7 := Classical.byContradiction (fun t => c1329 h _x7 h1 h13 _x12 h12 t)
  exact c2616 h h8 h9 h15 h14 h16 h3
theorem c6567 (_x16 : p 2 5) (_x4 : ¬ p 0 4) (_x9 : p 1 3) (_x13 : p 1 7) (_x7 : p 0 7) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c6557 h t _x1 _x12 _x27
  have h1 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 0 6 := fun t => c1962 h _x7 t h3 h2 _x16 _x27
  have h6 : ¬ p 1 4 := fun t => c806 h _x7 _x1 t h2 _x16 _x27
  have h7 : ¬ p 2 3 := fun t => c494 h _x7 _x1 _x9 t _x16 _x27
  have h8 : ¬ p 3 4 := fun t => c2222 h _x13 _x9 t h2 _x16 _x27
  have h9 : p 3 5 := Classical.byContradiction (fun t => c1131 h _x4 h1 t h4 _x12 h6)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c1513 h h5 t h7 h8 h0 h4)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c2041 h _x12 t h7 h8 h0 h4)
  exact c530 h _x7 h10 h11 _x9 h9 _x27
theorem c6568 (_x10 : ¬ p 1 4) (_x19 : ¬ p 3 4) (_x16 : ¬ p 2 5) (_x4 : ¬ p 0 4) (_x9 : p 1 3) (_x13 : p 1 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 0 2 := Classical.byContradiction (fun t => c747 h _x4 t _x16 h0 _x12 _x10)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c2133 h _x12 _x10 _x19 t _x16 h0)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1119 h t _x3 _x19 _x10 _x12 h0)
  exact c544 h h3 h1 h2 _x9 _x13 _x27
theorem c6569 (_x19 : ¬ p 3 4) (_x22 : p 3 7) (_x4 : ¬ p 0 4) (_x9 : p 1 3) (_x13 : p 1 7) (_x7 : p 0 7) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 5 := fun t => c6567 h t _x4 _x9 _x13 _x7 _x1 _x12 _x27
  have h1 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 1 4 := Classical.byContradiction (fun t => c6568 h t _x19 h0 _x4 _x9 _x13 h1 _x12 _x27)
  have h6 : ¬ p 0 6 := fun t => c1366 h _x7 t h3 h5 _x9 _x22
  have h7 : ¬ p 2 3 := fun t => c266 h _x7 _x1 h5 h2 t _x22
  exact c1605 h h6 _x4 _x19 h7 h0 h4
theorem c6570 (_x4 : ¬ p 0 4) (_x9 : p 1 3) (_x13 : p 1 7) (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c6566 h t _x18 _x1 _x12 _x27)
  have h1 : ¬ p 4 5 := fun t => c6557 h t _x1 _x12 _x27
  have h2 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 2 5 := fun t => c6567 h t _x4 _x9 _x13 h0 _x1 _x12 _x27
  have h6 : p 3 7 := Classical.byContradiction (fun t => c1711 h _x4 h2 t _x18 h5 h1)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c6569 h t h6 _x4 _x9 _x13 h0 _x1 _x12 _x27)
  have h8 : ¬ p 0 6 := fun t => c1368 h h0 t h4 h7 _x9 _x13
  have h9 : ¬ p 1 2 := fun t => c246 h h0 _x1 t h3 h7 h6
  exact c775 h h8 _x4 h1 h5 h9 _x12
theorem c6571 (_x19 : p 3 4) (_x16 : ¬ p 2 5) (_x4 : p 0 4) (_x9 : p 1 3) (_x13 : p 1 7) (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h1 : ¬ p 2 3 := fun t => c356 h _x7 _x4 h0 t _x9 _x13
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 1 5 := fun t => c1270 h _x7 _x4 _x19 _x9 t _x27
  have h4 : ¬ p 0 6 := fun t => c1368 h _x7 t h2 _x19 _x9 _x13
  exact c457 h h4 _x3 h1 _x16 h3 _x12
theorem c6572 (_x9 : p 1 3) (_x13 : p 1 7) (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c6566 h t _x18 _x1 _x12 _x27)
  have h1 : ¬ p 4 5 := fun t => c6557 h t _x1 _x12 _x27
  have h2 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c6570 h t _x9 _x13 _x18 _x1 _x12 _x27)
  have h6 : ¬ p 2 5 := fun t => c838 h h5 _x1 _x13 _x27 t h3
  have h7 : ¬ p 3 6 := fun t => c1352 h h0 h5 h4 t _x9 _x13
  have h8 : ¬ p 3 4 := fun t => c6571 h t h6 h5 _x9 _x13 h0 h2 _x12 _x27
  have h9 : p 1 2 := Classical.byContradiction (fun t => c2069 h _x12 t h6 h1 h8 h7)
  have h10 : ¬ p 1 5 := fun t => c886 h h0 h5 h3 h9 t _x27
  have h11 : ¬ p 0 6 := fun t => c984 h h0 t h4 h3 h9 _x13
  exact c1121 h h11 h2 h8 h1 h10 _x12
theorem c6573 (_x13 : p 1 7) (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c6557 h t _x1 _x12 _x27
  have h1 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 1 3 := fun t => c6572 h t _x13 _x18 _x1 _x12 _x27
  have h6 : p 0 4 := Classical.byContradiction (fun t => c1115 h t h1 h5 _x12 h4 h0)
  have h7 : ¬ p 2 5 := fun t => c838 h h6 _x1 _x13 _x27 t h2
  have h8 : p 3 7 := Classical.byContradiction (fun t => c2391 h _x12 h5 t _x18 h7 h4)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c435 h h1 t h7 h4 _x12 h5)
  have h10 : ¬ p 3 6 := fun t => c1316 h h6 _x1 _x13 h8 t h3
  have h11 : ¬ p 2 3 := fun t => c282 h h6 _x1 _x13 h8 t h2
  have h12 : ¬ p 3 4 := fun t => c284 h h9 _x1 _x13 h8 t h2
  have h13 : p 4 7 := Classical.byContradiction (fun t => c2581 h _x18 h11 h10 h4 h0 t)
  have h14 : p 2 6 := Classical.byContradiction (fun t => c2105 h _x12 h5 h12 h0 h7 t)
  exact c936 h h9 _x1 _x13 h13 h3 h14
theorem c6574 (_x16 : ¬ p 2 5) (_x9 : ¬ p 1 3) (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c6573 h t _x18 _x1 _x12 _x27
  have h1 : ¬ p 4 5 := fun t => c6557 h t _x1 _x12 _x27
  have h2 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 3 4 := Classical.byContradiction (fun t => c2225 h h0 _x9 t h1 _x16 _x18)
  have h6 : p 3 7 := Classical.byContradiction (fun t => c2391 h _x12 _x9 t _x18 _x16 h4)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c435 h h2 t _x16 h4 _x12 _x9)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c571 h t h2 _x9 h0 _x18 _x16)
  exact c1648 h h8 h7 h3 h5 h6 _x27
theorem c6575 (_x9 : ¬ p 1 3) (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c6566 h t _x18 _x1 _x12 _x27)
  have h1 : ¬ p 4 5 := fun t => c6557 h t _x1 _x12 _x27
  have h2 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 2 5 := Classical.byContradiction (fun t => c6574 h t _x9 _x18 _x1 _x12 _x27)
  have h7 : ¬ p 0 6 := fun t => c1962 h h0 t h4 h3 h6 _x27
  have h8 : ¬ p 1 4 := fun t => c806 h h0 _x1 t h3 h6 _x27
  exact c1105 h h7 h2 _x9 h8 h1 h5
theorem c6576 (_x16 : p 2 5) (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c6575 h t _x18 _x1 _x12 _x27)
  have h1 : ¬ p 1 7 := fun t => c6573 h t _x18 _x1 _x12 _x27
  have h2 : p 0 7 := Classical.byContradiction (fun t => c6566 h t _x18 _x1 _x12 _x27)
  have h3 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : ¬ p 0 6 := fun t => c1962 h h2 t h5 h4 _x16 _x27
  have h7 : ¬ p 2 3 := fun t => c494 h h2 _x1 h0 t _x16 _x27
  exact c651 h h6 h3 h7 _x18 h1 _x12
theorem c6577 (_x6 : ¬ p 0 6) (_x16 : ¬ p 2 5) (_x9 : p 1 3) (_x13 : ¬ p 1 7) (_x7 : p 0 7) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x1 : p 0 1) (_x15 : p 2 4) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c651 h _x6 _x3 t _x18 _x13 _x12)
  have h1 : p 3 7 := Classical.byContradiction (fun t => c1863 h _x6 _x3 t _x18 _x16 _x26)
  have h2 : ¬ p 1 4 := fun t => c266 h _x7 _x1 t _x15 h0 h1
  have h3 : ¬ p 4 7 := fun t => c254 h _x7 _x1 _x9 h0 _x15 t
  exact c2463 h _x12 h2 h3 _x18 _x16 _x26
theorem c6578 (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 0 7 := Classical.byContradiction (fun t => c6566 h t _x18 _x1 _x12 _x27)
  have h5 : ¬ p 1 7 := fun t => c6573 h t _x18 _x1 _x12 _x27
  have h6 : p 1 3 := Classical.byContradiction (fun t => c6575 h t _x18 _x1 _x12 _x27)
  have h7 : ¬ p 2 5 := fun t => c6576 h t _x18 _x1 _x12 _x27
  have h8 : p 0 6 := Classical.byContradiction (fun t => c6577 h t h7 h6 h5 h4 _x18 h0 _x1 h1 _x12 h3)
  have h9 : ¬ p 2 3 := fun t => c134 h h8 _x1 h6 t h1 h2
  have h10 : p 3 5 := Classical.byContradiction (fun t => c2423 h h5 _x12 h3 t h9 _x18)
  have h11 : p 3 7 := Classical.byContradiction (fun t => c2421 h h5 _x12 h3 h7 h9 t)
  have h12 : ¬ p 3 4 := fun t => c2034 h h4 h8 h2 t h10 _x27
  have h13 : ¬ p 1 4 := fun t => c1366 h h4 h8 h2 t h6 h11
  exact c2133 h _x12 h13 h12 h9 h7 h3
theorem c6579 (_x6 : p 0 6) (_x7 : p 0 7) (_x16 : ¬ p 2 5) (_x9 : p 1 3) (_x18 : p 2 7) (_x23 : ¬ p 4 5) (_x1 : p 0 1) (_x15 : p 2 4) (_x24 : p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 3 4 := fun t => c258 h _x7 _x1 _x9 t _x15 _x18
  have h1 : ¬ p 1 7 := fun t => c930 h _x6 _x1 t _x18 _x15 _x24
  have h2 : ¬ p 2 3 := fun t => c134 h _x6 _x1 _x9 t _x15 _x24
  have h3 : p 3 7 := Classical.byContradiction (fun t => c2567 h h1 _x12 _x26 _x23 h0 t)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c2133 h _x12 t h0 h2 _x16 _x26)
  exact c1366 h _x7 _x6 _x24 h4 _x9 h3
theorem c6580 (_x7 : p 0 7) (_x16 : ¬ p 2 5) (_x9 : p 1 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c6578 h t _x1 _x12 _x27)
  have h1 : ¬ p 4 5 := fun t => c6557 h t _x1 _x12 _x27
  have h2 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 3 4 := fun t => c258 h _x7 _x1 _x9 t h3 h0
  have h7 : ¬ p 0 6 := fun t => c6579 h t _x7 _x16 _x9 h0 h1 _x1 h3 h4 _x12 h5
  have h8 : p 2 6 := Classical.byContradiction (fun t => c1577 h h7 h2 h6 h1 _x16 t)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c1121 h h7 h2 h6 h1 t _x12)
  have h10 : ¬ p 1 4 := fun t => c918 h _x7 _x1 t h4 h8 h0
  have h11 : ¬ p 0 4 := fun t => c826 h t _x1 h9 _x27 h0 h3
  have h12 : p 0 2 := Classical.byContradiction (fun t => c747 h h11 t _x16 h5 _x12 h10)
  have h13 : p 3 5 := Classical.byContradiction (fun t => c1131 h h11 h2 t h5 _x12 h10)
  exact c500 h h12 _x1 _x9 h13 _x27 h0
theorem c6581 (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x16 : ¬ p 2 5) (_x9 : p 1 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c6578 h t _x1 _x12 _x27)
  have h1 : ¬ p 4 5 := fun t => c6557 h t _x1 _x12 _x27
  have h2 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h3 : p 0 2 := Classical.byContradiction (fun t => c745 h _x6 t _x16 h1 _x10 _x12)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c1129 h _x6 h2 t h1 _x10 _x12)
  exact c500 h h3 _x1 _x9 h4 _x27 h0
theorem c6582 (_x2 : p 0 2) (_x25 : p 4 7) (_x13 : p 1 7) (_x20 : ¬ p 3 5) (_x6 : ¬ p 0 6) (_x7 : ¬ p 0 7) (_x16 : ¬ p 2 5) (_x9 : p 1 3) (_x1 : p 0 1) (_x15 : p 2 4) (_x24 : p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c264 h _x2 _x1 _x9 t _x25 _x15
  have h1 : ¬ p 2 6 := fun t => c936 h _x2 _x1 _x13 _x25 _x24 t
  exact c1887 h _x7 _x6 h1 _x16 _x20 h0
theorem c6583 (_x6 : ¬ p 0 6) (_x16 : ¬ p 2 5) (_x9 : p 1 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6580 h t _x16 _x9 _x1 _x12 _x27
  have h1 : p 2 7 := Classical.byContradiction (fun t => c6578 h t _x1 _x12 _x27)
  have h2 : ¬ p 4 5 := fun t => c6557 h t _x1 _x12 _x27
  have h3 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 1 4 := Classical.byContradiction (fun t => c6581 h t _x6 _x16 _x9 _x1 _x12 _x27)
  have h8 : ¬ p 3 5 := fun t => c2236 h h7 _x9 t _x27 h1 h4
  have h9 : p 1 7 := Classical.byContradiction (fun t => c1397 h h0 h3 h8 h6 _x12 t)
  have h10 : ¬ p 3 6 := fun t => c2318 h h9 _x9 t h5 h4 h1
  have h11 : p 4 7 := Classical.byContradiction (fun t => c1981 h h0 h3 h10 h6 h2 t)
  have h12 : ¬ p 0 2 := fun t => c6582 h t h11 h9 h8 _x6 h0 _x16 _x9 _x1 h4 h5
  have h13 : p 3 4 := Classical.byContradiction (fun t => c1541 h _x6 h12 _x16 h2 t h10)
  have h14 : p 1 5 := Classical.byContradiction (fun t => c431 h h3 h12 _x16 t _x12 h10)
  exact c2224 h h14 _x9 h13 h4 h1 _x27
theorem c6584 (_x16 : ¬ p 2 5) (_x9 : p 1 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c6578 h t _x1 _x12 _x27)
  have h1 : ¬ p 4 5 := fun t => c6557 h t _x1 _x12 _x27
  have h2 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 0 7 := fun t => c6580 h t _x16 _x9 _x1 _x12 _x27
  have h7 : p 0 6 := Classical.byContradiction (fun t => c6583 h t _x16 _x9 _x1 _x12 _x27)
  have h8 : ¬ p 1 7 := fun t => c930 h h7 _x1 t h0 h3 h4
  have h9 : ¬ p 2 3 := fun t => c134 h h7 _x1 _x9 t h3 h4
  have h10 : p 0 4 := Classical.byContradiction (fun t => c1469 h h6 t h1 h5 _x12 h8)
  have h11 : p 1 5 := Classical.byContradiction (fun t => c577 h h6 h2 h9 _x16 t h8)
  exact c826 h h10 _x1 h11 _x27 h0 h3
theorem c6585 (_x6 : p 0 6) (_x9 : p 1 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c6584 h t _x9 _x1 _x12 _x27)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c6578 h t _x1 _x12 _x27)
  have h2 : ¬ p 4 5 := fun t => c6557 h t _x1 _x12 _x27
  have h3 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 1 7 := fun t => c930 h _x6 _x1 t h1 h4 h5
  have h8 : ¬ p 0 7 := fun t => c1962 h t _x6 h5 h4 h0 _x27
  have h9 : p 0 4 := Classical.byContradiction (fun t => c1469 h h8 t h2 h6 _x12 h7)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c1397 h h8 h3 t h6 _x12 h7)
  exact c22 h h9 _x1 _x9 h10 h0 h4
theorem c6586 (_x13 : ¬ p 1 7) (_x7 : ¬ p 0 7) (_x16 : p 2 5) (_x9 : p 1 3) (_x23 : ¬ p 4 5) (_x3 : ¬ p 0 3) (_x1 : p 0 1) (_x15 : p 2 4) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c1469 h _x7 t _x23 _x26 _x12 _x13)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c1397 h _x7 _x3 t _x26 _x12 _x13)
  exact c22 h h0 _x1 _x9 h1 _x16 _x15
theorem c6587 (_x7 : ¬ p 0 7) (_x9 : p 1 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c6584 h t _x9 _x1 _x12 _x27)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c6578 h t _x1 _x12 _x27)
  have h2 : ¬ p 4 5 := fun t => c6557 h t _x1 _x12 _x27
  have h3 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 1 7 := Classical.byContradiction (fun t => c6586 h t _x7 h0 _x9 h2 h3 _x1 h4 _x12 h6)
  have h8 : ¬ p 3 6 := fun t => c2318 h h7 _x9 t h5 h4 h1
  have h9 : ¬ p 0 4 := fun t => c838 h t _x1 h7 _x27 h0 h4
  have h10 : p 4 7 := Classical.byContradiction (fun t => c1981 h _x7 h3 h8 h6 h2 t)
  have h11 : p 1 5 := Classical.byContradiction (fun t => c1135 h h9 h3 h8 _x12 t h2)
  have h12 : p 3 7 := Classical.byContradiction (fun t => c1997 h _x7 h9 h2 h6 h8 t)
  exact c2242 h h11 _x9 h12 h10 h4 h0
theorem c6588 (_x9 : p 1 3) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c6578 h t _x1 _x12 _x27)
  have h1 : ¬ p 4 5 := fun t => c6557 h t _x1 _x12 _x27
  have h2 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c6584 h t _x9 _x1 _x12 _x27)
  have h5 : ¬ p 0 6 := fun t => c6585 h t _x9 _x1 _x12 _x27
  have h6 : p 0 7 := Classical.byContradiction (fun t => c6587 h t _x9 _x1 _x12 _x27)
  have h7 : ¬ p 3 5 := fun t => c498 h h6 _x1 _x9 t h4 h0
  have h8 : ¬ p 1 4 := fun t => c806 h h6 _x1 t h3 h4 _x27
  exact c1129 h h5 h2 h7 h1 h8 _x12
theorem c6589 (_x7 : p 0 7) (_x16 : p 2 5) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c6588 h t _x1 _x12 _x27
  have h1 : ¬ p 4 5 := fun t => c6557 h t _x1 _x12 _x27
  have h2 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 0 6 := fun t => c1962 h _x7 t h4 h3 _x16 _x27
  have h7 : ¬ p 1 4 := fun t => c806 h _x7 _x1 t h3 _x16 _x27
  exact c1105 h h6 h2 h0 h7 h1 h5
theorem c6590 (_x16 : p 2 5) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c6578 h t _x1 _x12 _x27)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : ¬ p 4 5 := fun t => c6557 h t _x1 _x12 _x27
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h5 : ¬ p 1 3 := fun t => c6588 h t _x1 _x12 _x27
  have h6 : p 0 4 := Classical.byContradiction (fun t => c1115 h t h4 h5 _x12 h3 h2)
  have h7 : ¬ p 1 5 := fun t => c826 h h6 _x1 t _x27 h0 h1
  have h8 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h9 : ¬ p 1 7 := fun t => c838 h h6 _x1 t _x27 _x16 h1
  have h10 : ¬ p 0 7 := fun t => c6589 h t _x16 _x1 _x12 _x27
  have h11 : p 4 7 := Classical.byContradiction (fun t => c1229 h h10 h4 h5 h7 h2 t)
  have h12 : p 3 5 := Classical.byContradiction (fun t => c1397 h h10 h4 t h3 _x12 h9)
  have h13 : p 3 6 := Classical.byContradiction (fun t => c1405 h h10 h4 t h3 h7 h9)
  exact c2614 h h0 _x16 h12 h13 h8 h11
theorem c6591 (_x20 : p 3 5) (_x7 : ¬ p 0 7) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c6578 h t _x1 _x12 _x27)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : ¬ p 4 5 := fun t => c6557 h t _x1 _x12 _x27
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h5 : ¬ p 1 3 := fun t => c6588 h t _x1 _x12 _x27
  have h6 : p 0 4 := Classical.byContradiction (fun t => c1115 h t h4 h5 _x12 h3 h2)
  have h7 : ¬ p 1 5 := fun t => c826 h h6 _x1 t _x27 h0 h1
  have h8 : p 4 7 := Classical.byContradiction (fun t => c1229 h _x7 h4 h5 h7 h2 t)
  have h9 : ¬ p 2 5 := fun t => c6590 h t _x1 _x12 _x27
  have h10 : p 0 2 := Classical.byContradiction (fun t => c435 h h4 t h9 h3 _x12 h5)
  have h11 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h12 : ¬ p 3 6 := fun t => c2602 h h0 h1 h11 t _x20 _x27
  have h13 : ¬ p 2 3 := fun t => c1640 h h6 h10 t _x20 _x27 h8
  have h14 : p 1 7 := Classical.byContradiction (fun t => c1405 h _x7 h4 h12 h3 h7 t)
  have h15 : p 0 6 := Classical.byContradiction (fun t => c457 h t h4 h13 h9 h7 _x12)
  exact c930 h h15 _x1 h14 h0 h1 h11
theorem c6592 (_x13 : p 1 7) (_x16 : ¬ p 2 5) (_x11 : ¬ p 1 5) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x18 : p 2 7) (_x3 : ¬ p 0 3) (_x1 : p 0 1) (_x15 : p 2 4) (_x24 : p 4 6) : False := by
  have h0 : ¬ p 0 6 := fun t => c930 h t _x1 _x13 _x18 _x15 _x24
  have h1 : ¬ p 2 6 := fun t => c932 h _x4 _x1 _x13 _x18 t _x24
  exact c449 h h0 _x3 _x9 _x11 _x16 h1
theorem c6593 (_x7 : ¬ p 0 7) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h3 : p 2 7 := Classical.byContradiction (fun t => c6578 h t _x1 _x12 _x27)
  have h4 : ¬ p 1 3 := fun t => c6588 h t _x1 _x12 _x27
  have h5 : ¬ p 4 5 := fun t => c6557 h t _x1 _x12 _x27
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 0 4 := Classical.byContradiction (fun t => c1115 h t h2 h4 _x12 h6 h5)
  have h8 : ¬ p 1 5 := fun t => c826 h h7 _x1 t _x27 h3 h1
  have h9 : ¬ p 2 5 := fun t => c6590 h t _x1 _x12 _x27
  have h10 : ¬ p 1 7 := fun t => c6592 h t h9 h8 h7 h4 h3 h2 _x1 h1 h0
  have h11 : ¬ p 3 5 := fun t => c6591 h t _x7 _x1 _x12 _x27
  exact c1397 h _x7 h2 h11 h6 _x12 h10
theorem c6594 (_x6 : ¬ p 0 6) (_x7 : p 0 7) (_x16 : ¬ p 2 5) (_x11 : ¬ p 1 5) (_x9 : ¬ p 1 3) (_x18 : p 2 7) (_x23 : ¬ p 4 5) (_x3 : ¬ p 0 3) (_x1 : p 0 1) (_x24 : p 4 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c1105 h _x6 _x3 _x9 t _x23 _x26)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c449 h _x6 _x3 _x9 _x11 _x16 t)
  exact c918 h _x7 _x1 h0 _x24 h1 _x18
theorem c6595 (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 0 3 := fun t => c6532 h t _x1 _x12 _x27
  have h4 : ¬ p 4 5 := fun t => c6557 h t _x1 _x12 _x27
  have h5 : p 2 7 := Classical.byContradiction (fun t => c6578 h t _x1 _x12 _x27)
  have h6 : ¬ p 1 3 := fun t => c6588 h t _x1 _x12 _x27
  have h7 : p 0 4 := Classical.byContradiction (fun t => c1115 h t h3 h6 _x12 h2 h4)
  have h8 : ¬ p 1 5 := fun t => c826 h h7 _x1 t _x27 h5 h0
  have h9 : ¬ p 2 5 := fun t => c6590 h t _x1 _x12 _x27
  have h10 : p 0 2 := Classical.byContradiction (fun t => c435 h h3 t h9 h2 _x12 h6)
  have h11 : ¬ p 1 7 := fun t => c6592 h t h9 h8 h7 h6 h5 h3 _x1 h0 h1
  have h12 : p 0 7 := Classical.byContradiction (fun t => c6593 h t _x1 _x12 _x27)
  have h13 : p 0 6 := Classical.byContradiction (fun t => c6594 h t h12 h9 h8 h6 h5 h4 h3 _x1 h1 h2)
  have h14 : ¬ p 0 5 := fun t => c1954 h h13 t _x27 h5 h0 h1
  have h15 : p 4 7 := Classical.byContradiction (fun t => c1233 h h14 h3 h6 h11 t h4)
  have h16 : p 3 7 := Classical.byContradiction (fun t => c1409 h h14 h3 t h11 _x12 h2)
  have h17 : ¬ p 2 3 := fun t => c1756 h h13 h10 t h16 h15 h1
  have h18 : ¬ p 1 2 := fun t => c916 h h13 _x1 t h5 h15 h1
  exact c455 h h14 h3 h17 h18 _x12 h2
theorem c6596 (_x4 : p 0 4) (_x18 : p 2 7) (_x16 : ¬ p 2 5) (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 2 3 := Classical.byContradiction (fun t => c405 h _x3 h0 _x12 h1 _x16 t)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 3 5 := fun t => c1718 h _x7 _x4 h3 h2 t _x27
  have h6 : ¬ p 3 6 := fun t => c1808 h _x7 _x4 h4 t h2 _x18
  have h7 : p 2 6 := Classical.byContradiction (fun t => c399 h _x3 h0 _x12 t _x16 h5)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c367 h _x3 h0 t _x16 h1 h6)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c403 h t h0 _x12 h6 h5 _x16)
  have h10 : ¬ p 3 7 := fun t => c1806 h _x7 _x4 h4 h7 h2 t
  have h11 : ¬ p 1 5 := fun t => c886 h _x7 _x4 h3 h8 t _x27
  have h12 : ¬ p 1 7 := fun t => c968 h _x7 _x4 h4 h7 h8 t
  have h13 : ¬ p 4 5 := fun t => c1906 h _x7 h9 h7 h4 t _x27
  have h14 : p 3 4 := Classical.byContradiction (fun t => c2567 h h12 _x12 h1 h13 t h10)
  exact c6333 h h11 _x7 _x3 h10 h0 h14 _x4 _x12 _x27
theorem c6597 (_x23 : ¬ p 4 5) (_x11 : ¬ p 1 5) (_x18 : p 2 7) (_x16 : ¬ p 2 5) (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c6596 h t _x18 _x16 _x7 _x3 _x12 _x27
  have h1 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 2 3 := Classical.byContradiction (fun t => c405 h _x3 h1 _x12 h2 _x16 t)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : p 3 4 := Classical.byContradiction (fun t => c1103 h _x3 h1 _x12 h2 _x23 t)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c711 h h0 h1 _x12 t _x16 _x23)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c1115 h h0 _x3 t _x12 h2 _x23)
  have h8 : ¬ p 1 7 := fun t => c2310 h t h7 h5 h4 h6 _x18
  have h9 : ¬ p 0 6 := fun t => c1824 h _x7 t h4 h5 h3 _x18
  have h10 : ¬ p 3 5 := fun t => c2634 h _x18 h6 h4 h5 t _x27
  have h11 : p 3 7 := Classical.byContradiction (fun t => c1215 h h0 h1 h8 t h10 _x23)
  have h12 : p 4 7 := Classical.byContradiction (fun t => c1219 h _x3 h1 h8 t _x23 h10)
  have h13 : p 1 2 := Classical.byContradiction (fun t => c3004 h h9 h10 _x3 h11 _x12 _x11 t _x23 h4 _x27)
  exact c2296 h h7 h13 h6 h4 h12 h11
theorem c6598 (_x11 : ¬ p 1 5) (_x18 : p 2 7) (_x16 : ¬ p 2 5) (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c6596 h t _x18 _x16 _x7 _x3 _x12 _x27
  have h1 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 2 3 := Classical.byContradiction (fun t => c405 h _x3 h1 _x12 h2 _x16 t)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c6597 h t _x11 _x18 _x16 _x7 _x3 _x12 _x27)
  have h6 : ¬ p 3 6 := fun t => c2578 h _x18 h3 t h4 h5 _x27
  have h7 : p 3 4 := Classical.byContradiction (fun t => c1089 h h0 h1 _x11 h2 h6 t)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c431 h _x3 t _x16 _x11 _x12 h6)
  exact c1634 h _x7 h8 h3 h7 h5 _x27
theorem c6599 (_x19 : p 3 4) (_x23 : p 4 5) (_x11 : p 1 5) (_x18 : p 2 7) (_x14 : p 2 3) (_x16 : ¬ p 2 5) (_x7 : p 0 7) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : ¬ p 3 6 := fun t => c2578 h _x18 _x14 t h0 _x23 _x27
  have h2 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 1 3 := fun t => c2224 h _x11 t _x19 h3 _x18 _x27
  have h6 : ¬ p 0 2 := fun t => c1634 h _x7 t _x14 _x19 _x23 _x27
  exact c383 h h6 h2 h5 h1 h4 _x16
theorem c6600 (_x23 : p 4 5) (_x18 : p 2 7) (_x16 : ¬ p 2 5) (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c6598 h t _x18 _x16 _x7 _x3 _x12 _x27)
  have h1 : ¬ p 0 4 := fun t => c6596 h t _x18 _x16 _x7 _x3 _x12 _x27
  have h2 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 2 3 := Classical.byContradiction (fun t => c405 h _x3 h2 _x12 h3 _x16 t)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : ¬ p 3 6 := fun t => c2578 h _x18 h4 t h5 _x23 _x27
  have h7 : p 1 2 := Classical.byContradiction (fun t => c367 h _x3 h2 t _x16 h3 h6)
  have h8 : ¬ p 3 4 := fun t => c6599 h t _x23 h0 _x18 h4 _x16 _x7 _x12 _x27
  have h9 : p 3 5 := Classical.byContradiction (fun t => c1101 h h1 h2 _x12 h3 t h8)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c1545 h h1 t _x16 h3 h6 h8)
  have h11 : ¬ p 1 7 := fun t => c546 h _x7 h10 h4 h9 h0 t
  have h12 : ¬ p 4 7 := fun t => c846 h _x7 h10 h7 h0 _x23 t
  exact c1331 h h1 _x3 h6 _x12 h11 h12
theorem c6601 (_x18 : p 2 7) (_x16 : ¬ p 2 5) (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 0 4 := fun t => c6596 h t _x18 _x16 _x7 _x3 _x12 _x27
  have h4 : p 1 5 := Classical.byContradiction (fun t => c6598 h t _x18 _x16 _x7 _x3 _x12 _x27)
  have h5 : ¬ p 4 5 := fun t => c6600 h t _x18 _x16 _x7 _x3 _x12 _x27
  have h6 : p 3 4 := Classical.byContradiction (fun t => c1103 h _x3 h0 _x12 h2 h5 t)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c1115 h h3 _x3 t _x12 h2 h5)
  exact c2224 h h4 h7 h6 h1 _x18 _x27
theorem c6602 (_x4 : ¬ p 0 4) (_x23 : ¬ p 4 5) (_x11 : p 1 5) (_x16 : ¬ p 2 5) (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 3 4 := Classical.byContradiction (fun t => c1103 h _x3 h0 _x12 h1 _x23 t)
  have h3 : ¬ p 2 7 := fun t => c6601 h t _x16 _x7 _x3 _x12 _x27
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h5 : p 3 7 := Classical.byContradiction (fun t => c1711 h _x4 _x3 t h3 _x16 _x23)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c711 h _x4 h0 _x12 t _x16 _x23)
  have h7 : ¬ p 0 6 := fun t => c1816 h _x7 t h6 h4 h2 h5
  have h8 : ¬ p 1 2 := fun t => c2176 h _x11 t h4 h2 h5 _x27
  exact c775 h h7 _x4 _x23 _x16 h8 _x12
theorem c6603 (_x4 : p 0 4) (_x11 : p 1 5) (_x16 : ¬ p 2 5) (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c6601 h t _x16 _x7 _x3 _x12 _x27
  have h1 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 2 3 := Classical.byContradiction (fun t => c405 h _x3 h1 _x12 h2 _x16 t)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : ¬ p 3 5 := fun t => c1718 h _x7 _x4 h4 h3 t _x27
  have h7 : ¬ p 1 2 := fun t => c886 h _x7 _x4 h4 t _x11 _x27
  have h8 : p 2 6 := Classical.byContradiction (fun t => c399 h _x3 h1 _x12 t _x16 h6)
  have h9 : p 3 7 := Classical.byContradiction (fun t => c2369 h _x12 h7 h0 t h6 h2)
  exact c1806 h _x7 _x4 h5 h8 h3 h9
theorem c6605 (_x22 : ¬ p 3 7) (_x23 : p 4 5) (_x16 : ¬ p 2 5) (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c6601 h t _x16 _x7 _x3 _x12 _x27
  have h1 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 0 6 := Classical.byContradiction (fun t => c1863 h t _x3 _x22 h0 _x16 h3)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c611 h _x3 h1 _x12 t h0 _x22)
  exact c1958 h _x7 h4 h5 h2 _x23 _x27
theorem c6606 (_x11 : p 1 5) (_x16 : ¬ p 2 5) (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c6601 h t _x16 _x7 _x3 _x12 _x27
  have h1 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 2 3 := Classical.byContradiction (fun t => c405 h _x3 h1 _x12 h2 _x16 t)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : ¬ p 0 4 := fun t => c6603 h t _x11 _x16 _x7 _x3 _x12 _x27
  have h7 : p 4 5 := Classical.byContradiction (fun t => c6602 h h6 t _x11 _x16 _x7 _x3 _x12 _x27)
  have h8 : p 3 7 := Classical.byContradiction (fun t => c6605 h t h7 _x16 _x7 _x3 _x12 _x27)
  have h9 : ¬ p 2 6 := fun t => c2590 h t h3 h8 _x27 h7 h5
  have h10 : ¬ p 0 6 := fun t => c1822 h _x7 t h5 h4 h3 h8
  have h11 : ¬ p 1 4 := fun t => c2248 h _x11 t h4 h3 h8 _x27
  have h12 : ¬ p 1 7 := fun t => c2278 h t _x11 h7 h4 h3 h8
  exact c959 h h10 h6 h11 h12 h0 h9
theorem c6607 (_x23 : p 4 5) (_x13 : p 1 7) (_x6 : ¬ p 0 6) (_x22 : p 3 7) (_x11 : ¬ p 1 5) (_x16 : ¬ p 2 5) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 2 3 := Classical.byContradiction (fun t => c405 h _x3 h0 _x12 h1 _x16 t)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 2 6 := fun t => c2590 h t h2 _x22 _x27 _x23 h4
  have h6 : ¬ p 1 3 := fun t => c2210 h _x13 t h2 h3 _x23 _x27
  exact c449 h _x6 _x3 h6 _x11 _x16 h5
theorem c6608 (_x16 : ¬ p 2 5) (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 2 3 := Classical.byContradiction (fun t => c405 h _x3 h0 _x12 h3 _x16 t)
  have h5 : ¬ p 2 7 := fun t => c6601 h t _x16 _x7 _x3 _x12 _x27
  have h6 : ¬ p 1 5 := fun t => c6606 h t _x16 _x7 _x3 _x12 _x27
  have h7 : p 3 7 := Classical.byContradiction (fun t => c507 h _x3 h0 h6 _x16 h5 t)
  have h8 : ¬ p 0 6 := fun t => c1822 h _x7 t h2 h1 h4 h7
  have h9 : p 1 7 := Classical.byContradiction (fun t => c1001 h h8 h0 t h5 _x16 h3)
  have h10 : ¬ p 4 5 := fun t => c6607 h t h9 h8 h7 h6 _x16 _x3 _x12 _x27
  have h11 : p 3 4 := Classical.byContradiction (fun t => c1103 h _x3 h0 _x12 h3 h10 t)
  have h12 : ¬ p 0 4 := fun t => c6359 h h6 _x7 _x3 h7 h0 h11 t _x12 _x27
  have h13 : p 4 7 := Classical.byContradiction (fun t => c819 h h12 h0 h6 _x16 h5 t)
  have h14 : p 2 6 := Classical.byContradiction (fun t => c711 h h12 h0 _x12 t _x16 h10)
  have h15 : p 1 3 := Classical.byContradiction (fun t => c1115 h h12 _x3 t _x12 h3 h10)
  exact c2306 h h9 h15 h4 h14 h2 h13
theorem c6609 (_x23 : ¬ p 4 5) (_x11 : ¬ p 1 5) (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c6608 h t _x7 _x3 _x12 _x27)
  have h3 : ¬ p 0 6 := fun t => c1962 h _x7 t h0 h1 h2 _x27
  have h4 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 3 4 := Classical.byContradiction (fun t => c1103 h _x3 h4 _x12 h5 _x23 t)
  have h7 : ¬ p 0 4 := fun t => c6332 h h2 _x11 _x7 _x3 h4 h6 t h0 _x27
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1135 h h7 _x3 t _x12 _x11 _x23)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c1115 h h7 _x3 t _x12 h5 _x23)
  have h10 : ¬ p 3 7 := fun t => c2604 h h2 h1 h0 h8 t _x27
  have h11 : ¬ p 1 7 := fun t => c2222 h t h9 h6 h1 h2 _x27
  exact c1407 h h3 _x3 h10 h11 _x11 h5
theorem c6610 (_x9 : p 1 3) (_x13 : p 1 7) (_x11 : ¬ p 1 5) (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c6609 h t _x11 _x7 _x3 _x12 _x27)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c6608 h t _x7 _x3 _x12 _x27)
  have h4 : ¬ p 0 6 := fun t => c1962 h _x7 t h1 h2 h3 _x27
  have h5 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 2 3 := fun t => c2210 h _x13 _x9 t h2 h0 _x27
  have h8 : ¬ p 3 6 := fun t => c2506 h _x13 _x9 t h1 h0 _x27
  have h9 : ¬ p 3 4 := fun t => c2222 h _x13 _x9 t h2 h3 _x27
  have h10 : p 1 2 := Classical.byContradiction (fun t => c453 h h4 _x3 h7 t _x11 h6)
  have h11 : p 1 4 := Classical.byContradiction (fun t => c1117 h h4 _x3 h9 t _x11 h6)
  have h12 : p 0 4 := Classical.byContradiction (fun t => c1089 h t h5 _x11 h6 h8 h9)
  exact c878 h _x7 h12 h11 h10 h3 _x27
theorem c6611 (_x4 : p 0 4) (_x22 : ¬ p 3 7) (_x11 : ¬ p 1 5) (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c6608 h t _x7 _x3 _x12 _x27)
  have h3 : ¬ p 0 6 := fun t => c1962 h _x7 t h0 h1 h2 _x27
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1407 h h3 _x3 _x22 t _x11 h4)
  have h6 : ¬ p 1 3 := fun t => c6610 h t h5 _x11 _x7 _x3 _x12 _x27
  have h7 : p 4 5 := Classical.byContradiction (fun t => c6609 h t _x11 _x7 _x3 _x12 _x27)
  have h8 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h9 : ¬ p 3 4 := fun t => c6333 h _x11 _x7 _x3 _x22 h8 t _x4 _x12 _x27
  have h10 : ¬ p 2 6 := fun t => c1930 h _x7 _x4 h0 t h2 _x27
  have h11 : ¬ p 1 2 := fun t => c896 h _x7 _x4 h7 h2 t h5
  have h12 : p 1 4 := Classical.byContradiction (fun t => c1117 h h3 _x3 h9 t _x11 h4)
  have h13 : p 2 7 := Classical.byContradiction (fun t => c611 h _x3 h8 _x12 h10 t _x22)
  have h14 : p 0 5 := Classical.byContradiction (fun t => c447 h t _x3 h6 h11 h10 h4)
  exact c884 h h14 _x4 h12 h5 h13 h2
theorem c6612 (_x10 : p 1 4) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x13 : p 1 7) (_x16 : p 2 5) (_x7 : p 0 7) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 0 5 := fun t => c908 h _x7 t _x16 h1 _x10 _x13
  have h5 : ¬ p 2 6 := fun t => c2458 h _x13 _x10 h2 t _x16 _x27
  have h6 : ¬ p 2 3 := fun t => c2254 h _x13 _x10 _x19 t _x16 _x27
  exact c375 h h4 h0 _x9 h6 h5 h3
theorem c6613 (_x22 : ¬ p 3 7) (_x11 : ¬ p 1 5) (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c6608 h t _x7 _x3 _x12 _x27)
  have h3 : ¬ p 0 6 := fun t => c1962 h _x7 t h0 h1 h2 _x27
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1407 h h3 _x3 _x22 t _x11 h4)
  have h6 : ¬ p 1 3 := fun t => c6610 h t h5 _x11 _x7 _x3 _x12 _x27
  have h7 : ¬ p 0 4 := fun t => c6611 h t _x22 _x11 _x7 _x3 _x12 _x27
  have h8 : p 3 4 := Classical.byContradiction (fun t => c1149 h h3 h7 t h6 _x11 h4)
  have h9 : ¬ p 1 4 := fun t => c6612 h t h8 h6 h5 h2 _x7 _x12 _x27
  have h10 : p 3 5 := Classical.byContradiction (fun t => c1141 h h3 h7 h9 h6 t h4)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c1139 h h7 _x3 t h4 _x11 h9)
  have h12 : ¬ p 2 7 := fun t => c2602 h t h1 h0 h11 h10 _x27
  have h13 : ¬ p 0 2 := fun t => c1646 h _x7 t h1 h8 h10 _x27
  exact c6093 h h12 h1 _x27 h9 h5 h11 h13 _x22 h7 _x12
theorem c6615 (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c6613 h t _x11 _x7 _x3 _x12 _x27)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c6609 h t _x11 _x7 _x3 _x12 _x27)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c6608 h t _x7 _x3 _x12 _x27)
  have h3 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 2 6 := fun t => c1930 h _x7 _x4 h4 t h2 _x27
  have h7 : ¬ p 2 3 := fun t => c1734 h _x7 _x4 h1 h2 t h0
  exact c393 h _x3 h3 _x11 h5 h6 h7
theorem c6616 (_x11 : ¬ p 1 5) (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c6608 h t _x7 _x3 _x12 _x27)
  have h1 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 4 5 := Classical.byContradiction (fun t => c6609 h t _x11 _x7 _x3 _x12 _x27)
  have h6 : p 3 7 := Classical.byContradiction (fun t => c6613 h t _x11 _x7 _x3 _x12 _x27)
  have h7 : ¬ p 3 6 := fun t => c2604 h h0 h2 h3 t h6 _x27
  have h8 : ¬ p 0 4 := fun t => c6615 h t _x11 _x7 _x3 _x12 _x27
  have h9 : p 3 4 := Classical.byContradiction (fun t => c1089 h h8 h1 _x11 h4 h7 t)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c1139 h h8 _x3 h7 h4 _x11 t)
  have h11 : ¬ p 2 6 := fun t => c2626 h t h0 _x27 h6 h9 h3
  have h12 : ¬ p 0 2 := fun t => c1662 h _x7 t h0 h5 h9 h6
  have h13 : ¬ p 1 3 := fun t => c2244 h h10 t h6 _x27 h0 h2
  exact c443 h _x3 h12 h11 h4 _x11 h13
theorem c6617 (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x11 : p 1 5) (_x16 : p 2 5) (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 1 2 := fun t => c2176 h _x11 t _x15 _x19 _x22 _x27
  have h2 : ¬ p 0 5 := fun t => c1744 h _x7 t _x16 _x15 _x19 _x22
  exact c447 h h2 _x3 _x9 h1 _x17 h0
theorem c6618 (_x9 : ¬ p 1 3) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x4 : ¬ p 0 4) (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c6608 h t _x7 _x3 _x12 _x27)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 3 6 := fun t => c2604 h h0 h1 h2 t _x22 _x27
  have h4 : p 1 5 := Classical.byContradiction (fun t => c6616 h t _x7 _x3 _x12 _x27)
  have h5 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 3 4 := fun t => c6617 h t _x9 _x17 _x22 h4 h0 _x7 _x3 h1 _x27
  have h8 : p 1 2 := Classical.byContradiction (fun t => c129 h _x4 h5 t _x17 h3 h7)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1151 h t _x4 h7 _x9 _x12 h6)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c157 h _x4 h5 _x12 _x17 t h7)
  exact c590 h _x7 h9 h4 h8 h10 _x22
theorem c6619 (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x4 : ¬ p 0 4) (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c6608 h t _x7 _x3 _x12 _x27)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 3 6 := fun t => c2604 h h0 h1 h2 t _x22 _x27
  have h4 : p 1 5 := Classical.byContradiction (fun t => c6616 h t _x7 _x3 _x12 _x27)
  have h5 : ¬ p 0 6 := fun t => c1962 h _x7 t h2 h1 h0 _x27
  have h6 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : p 1 3 := Classical.byContradiction (fun t => c6618 h t _x17 _x22 _x4 _x7 _x3 _x12 _x27)
  have h9 : ¬ p 1 4 := fun t => c2244 h t h8 _x22 _x27 h0 h1
  have h10 : ¬ p 0 2 := fun t => c550 h _x7 t h0 h4 h8 _x22
  have h11 : ¬ p 4 7 := fun t => c2242 h h4 h8 _x22 t h1 h0
  have h12 : p 2 7 := Classical.byContradiction (fun t => c919 h h5 h6 h9 h11 t _x17)
  have h13 : p 4 5 := Classical.byContradiction (fun t => c1075 h _x3 h6 h9 t h7 h3)
  have h14 : p 1 2 := Classical.byContradiction (fun t => c227 h _x4 _x3 h3 _x17 t h9)
  have h15 : p 2 3 := Classical.byContradiction (fun t => c219 h _x4 _x3 t _x17 _x12 h9)
  exact c6146 h h4 h13 h12 h14 _x3 h11 h15 h10 _x22 _x12 _x27
theorem c6620 (_x22 : p 3 7) (_x4 : ¬ p 0 4) (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c6608 h t _x7 _x3 _x12 _x27)
  have h3 : ¬ p 0 6 := fun t => c1962 h _x7 t h0 h1 h2 _x27
  have h4 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 3 6 := fun t => c2604 h h2 h1 h0 t _x22 _x27
  have h7 : p 2 6 := Classical.byContradiction (fun t => c6619 h t _x22 _x4 _x7 _x3 _x12 _x27)
  have h8 : ¬ p 3 4 := fun t => c2626 h h7 h2 _x27 _x22 t h0
  have h9 : p 4 5 := Classical.byContradiction (fun t => c1103 h _x3 h4 _x12 h5 t h8)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c1101 h _x4 h4 _x12 h5 t h8)
  have h11 : ¬ p 2 3 := fun t => c2590 h h7 t _x22 _x27 h9 h0
  have h12 : ¬ p 2 7 := fun t => c2636 h t h7 h0 h9 h10 _x22
  have h13 : ¬ p 4 7 := fun t => c2616 h h7 h2 h10 _x22 t h0
  exact c1809 h h3 _x4 h13 h12 h11 h6
theorem c6621 (_x21 : ¬ p 3 6) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x11 : p 1 5) (_x16 : p 2 5) (_x7 : p 0 7) (_x1 : ¬ p 0 1) (_x24 : p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c1307 h _x4 _x1 _x12 _x21 _x22 t)
  have h1 : ¬ p 1 7 := fun t => c2470 h t _x11 _x16 _x17 _x24 h0
  have h2 : ¬ p 0 5 := fun t => c1942 h _x7 t _x16 _x17 _x24 h0
  exact c1387 h h2 _x1 h1 _x22 _x21 _x26
theorem c6622 (_x17 : p 2 6) (_x4 : ¬ p 0 4) (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c6620 h t _x4 _x7 _x3 _x12 _x27
  have h1 : p 1 5 := Classical.byContradiction (fun t => c6616 h t _x7 _x3 _x12 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c6608 h t _x7 _x3 _x12 _x27)
  have h5 : ¬ p 0 6 := fun t => c1962 h _x7 t h2 h3 h4 _x27
  have h6 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : p 3 6 := Classical.byContradiction (fun t => c6621 h t _x17 h0 _x4 h1 h4 _x7 h6 h2 _x12 h7)
  have h9 : ¬ p 1 3 := fun t => c2122 h h1 t h8 h2 h3 h4
  have h10 : p 4 5 := Classical.byContradiction (fun t => c1115 h _x4 _x3 h9 _x12 h7 t)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c1355 h h5 _x4 t h0 h9 _x12)
  have h12 : ¬ p 0 2 := fun t => c1906 h _x7 t _x17 h2 h10 _x27
  have h13 : ¬ p 1 2 := fun t => c2436 h h1 t _x17 h2 h11 _x27
  have h14 : ¬ p 3 5 := fun t => c2612 h _x17 h3 h11 _x27 t h8
  exact c419 h _x3 h12 h13 _x12 h7 h14
theorem c6623 (_x21 : p 3 6) (_x4 : ¬ p 0 4) (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c6620 h t _x4 _x7 _x3 _x12 _x27
  have h1 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h2 : ¬ p 2 6 := fun t => c6622 h t _x4 _x7 _x3 _x12 _x27
  have h3 : p 2 7 := Classical.byContradiction (fun t => c611 h _x3 h1 _x12 h2 t h0)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c6616 h t _x7 _x3 _x12 _x27)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c6608 h t _x7 _x3 _x12 _x27)
  have h8 : ¬ p 0 6 := fun t => c1962 h _x7 t h5 h6 h7 _x27
  have h9 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h10 : ¬ p 1 3 := fun t => c2122 h h4 t _x21 h5 h6 h7
  have h11 : ¬ p 3 5 := fun t => c2602 h h3 h6 h5 _x21 t _x27
  have h12 : p 4 5 := Classical.byContradiction (fun t => c1115 h _x4 _x3 h10 _x12 h9 t)
  have h13 : p 4 7 := Classical.byContradiction (fun t => c1355 h h8 _x4 t h0 h10 _x12)
  have h14 : p 1 2 := Classical.byContradiction (fun t => c371 h _x3 h1 t h2 h9 h11)
  have h15 : p 0 2 := Classical.byContradiction (fun t => c379 h t h1 h10 h11 h9 h2)
  exact c846 h _x7 h15 h14 h4 h12 h13
theorem c6624 (_x20 : ¬ p 3 5) (_x4 : ¬ p 0 4) (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c6620 h t _x4 _x7 _x3 _x12 _x27
  have h1 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h2 : ¬ p 2 6 := fun t => c6622 h t _x4 _x7 _x3 _x12 _x27
  have h3 : p 2 7 := Classical.byContradiction (fun t => c611 h _x3 h1 _x12 h2 t h0)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c6616 h t _x7 _x3 _x12 _x27)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c6608 h t _x7 _x3 _x12 _x27)
  have h8 : ¬ p 0 6 := fun t => c1962 h _x7 t h5 h6 h7 _x27
  have h9 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h10 : p 3 4 := Classical.byContradiction (fun t => c1101 h _x4 h1 _x12 h9 _x20 t)
  have h11 : p 1 4 := Classical.byContradiction (fun t => c1131 h _x4 _x3 _x20 h9 _x12 t)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c1385 h h8 h1 t h0 _x20 h9)
  have h13 : ¬ p 1 3 := fun t => c2224 h h4 t h10 h6 h3 _x27
  exact c6612 h h11 h10 h13 h12 h7 _x7 _x12 _x27
theorem c6625 (_x13 : p 1 7) (_x9 : ¬ p 1 3) (_x23 : p 4 5) (_x20 : p 3 5) (_x18 : p 2 7) (_x17 : ¬ p 2 6) (_x4 : ¬ p 0 4) (_x11 : p 1 5) (_x7 : p 0 7) (_x15 : p 2 4) (_x12 : ¬ p 1 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c858 h _x7 t _x15 _x23 _x11 _x13
  have h1 : ¬ p 3 4 := fun t => c2276 h _x13 _x11 _x20 t _x15 _x18
  exact c197 h _x4 h0 _x17 _x12 _x9 h1
theorem c6626 (_x13 : ¬ p 1 7) (_x20 : p 3 5) (_x21 : ¬ p 3 6) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c1387 h t _x1 _x13 _x22 _x21 _x26)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c1347 h _x6 _x4 t _x22 _x13 _x12)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c657 h _x6 _x3 _x22 _x13 t _x17)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c623 h t _x1 _x13 _x22 _x21 _x17)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c1343 h _x6 _x4 t _x13 _x22 _x21)
  exact c54 h h0 h3 h2 h4 h1 _x20
theorem c6627 (_x23 : p 4 5) (_x13 : p 1 7) (_x20 : p 3 5) (_x18 : p 2 7) (_x17 : ¬ p 2 6) (_x4 : ¬ p 0 4) (_x11 : p 1 5) (_x7 : p 0 7) (_x15 : p 2 4) (_x12 : ¬ p 1 6) : False := by
  have h0 : ¬ p 1 3 := fun t => c2234 h _x13 t _x20 _x23 _x15 _x18
  exact c6625 h _x13 h0 _x23 _x20 _x18 _x17 _x4 _x11 _x7 _x15 _x12
theorem c6628 (_x4 : ¬ p 0 4) (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c6616 h t _x7 _x3 _x12 _x27)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c6608 h t _x7 _x3 _x12 _x27)
  have h4 : ¬ p 0 6 := fun t => c1962 h _x7 t h1 h2 h3 _x27
  have h5 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 3 7 := fun t => c6620 h t _x4 _x7 _x3 _x12 _x27
  have h8 : ¬ p 2 6 := fun t => c6622 h t _x4 _x7 _x3 _x12 _x27
  have h9 : p 2 7 := Classical.byContradiction (fun t => c611 h _x3 h5 _x12 h8 t h7)
  have h10 : ¬ p 3 6 := fun t => c6623 h t _x4 _x7 _x3 _x12 _x27
  have h11 : p 4 7 := Classical.byContradiction (fun t => c1307 h _x4 h5 _x12 h10 h7 t)
  have h12 : p 3 5 := Classical.byContradiction (fun t => c6624 h t _x4 _x7 _x3 _x12 _x27)
  have h13 : p 1 7 := Classical.byContradiction (fun t => c6626 h t h12 h10 h8 h7 _x4 h4 _x3 h5 _x12 h6)
  have h14 : ¬ p 3 4 := fun t => c2276 h h13 h0 h12 t h2 h9
  have h15 : ¬ p 2 3 := fun t => c2274 h h13 h0 h12 t h2 h11
  have h16 : ¬ p 4 5 := fun t => c6627 h t h13 h12 h9 h8 _x4 h0 _x7 h2 _x12
  exact c5839 h h5 _x3 h8 _x12 h16 h14 h15 h10 _x7 h13 _x27
theorem c6629 (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 2 5 := Classical.byContradiction (fun t => c6608 h t _x7 _x3 _x12 _x27)
  have h5 : ¬ p 0 6 := fun t => c1962 h _x7 t h2 h1 h4 _x27
  have h6 : p 1 5 := Classical.byContradiction (fun t => c6616 h t _x7 _x3 _x12 _x27)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c6628 h t _x7 _x3 _x12 _x27)
  have h8 : ¬ p 1 2 := fun t => c886 h _x7 h7 h1 t h6 _x27
  have h9 : ¬ p 2 6 := fun t => c1930 h _x7 h7 h2 t h4 _x27
  have h10 : ¬ p 1 7 := fun t => c890 h _x7 h7 h1 h4 h6 t
  have h11 : p 3 5 := Classical.byContradiction (fun t => c371 h _x3 h0 h8 h9 h3 t)
  have h12 : p 3 7 := Classical.byContradiction (fun t => c657 h h5 _x3 t h10 h8 h9)
  exact c1722 h _x7 h7 h1 h4 h11 h12
theorem c6630 (_x17 : ¬ p 2 6) (_x13 : ¬ p 1 7) (_x11 : p 1 5) (_x4 : p 0 4) (_x22 : p 3 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6629 h t _x3 _x12 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 2 3 := Classical.byContradiction (fun t => c649 h h0 _x3 t _x17 _x12 _x13)
  have h4 : ¬ p 0 5 := fun t => c1720 h t _x4 h1 h3 _x22 _x27
  have h5 : ¬ p 1 4 := fun t => c2248 h _x11 t h1 h3 _x22 _x27
  have h6 : p 1 2 := Classical.byContradiction (fun t => c1039 h h0 h4 h2 _x17 t _x13)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c1493 h h0 h4 h2 _x12 h5 t)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c1119 h h4 _x3 t h5 _x12 h2)
  exact c2164 h _x11 h6 h3 h8 h7 _x27
theorem c6631 (_x8 : p 1 2) (_x17 : p 2 6) (_x11 : p 1 5) (_x4 : p 0 4) (_x22 : p 3 7) (_x7 : ¬ p 0 7) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 3 6 := fun t => c2364 h _x11 _x8 _x17 t _x22 _x27
  have h4 : ¬ p 0 5 := fun t => c780 h t _x4 h1 _x17 _x8 _x11
  have h5 : ¬ p 3 4 := fun t => c2176 h _x11 _x8 h0 t _x22 _x27
  have h6 : ¬ p 4 7 := fun t => c2436 h _x11 _x8 _x17 h1 t _x27
  exact c2021 h _x7 h4 h2 h3 h5 h6
theorem c6632 (_x23 : p 4 5) (_x17 : p 2 6) (_x20 : p 3 5) (_x22 : p 3 7) (_x7 : ¬ p 0 7) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 2 3 := fun t => c2590 h _x17 t _x22 _x27 _x23 h2
  have h4 : ¬ p 2 7 := fun t => c2636 h t _x17 h2 _x23 _x20 _x22
  have h5 : ¬ p 3 6 := fun t => c2600 h _x17 h1 _x23 _x27 _x22 t
  exact c613 h _x7 h0 _x12 h5 h3 h4
theorem c6633 (_x17 : p 2 6) (_x20 : p 3 5) (_x22 : p 3 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6629 h t _x3 _x12 _x27
  have h1 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 4 5 := fun t => c6632 h t _x17 _x20 _x22 h0 _x12 _x27
  have h5 : p 3 4 := Classical.byContradiction (fun t => c1103 h _x3 h1 _x12 h3 h4 t)
  have h6 : p 4 7 := Classical.byContradiction (fun t => c1453 h h0 h1 _x12 h3 h4 t)
  have h7 : ¬ p 2 5 := fun t => c2626 h _x17 t _x27 _x22 h5 h2
  have h8 : ¬ p 2 3 := fun t => c2576 h _x17 t _x20 _x27 h6 h2
  exact c405 h _x3 h1 _x12 h3 h7 h8
theorem c6634 (_x19 : p 3 4) (_x13 : p 1 7) (_x20 : p 3 5) (_x11 : p 1 5) (_x22 : p 3 7) (_x7 : ¬ p 0 7) (_x1 : ¬ p 0 1) (_x15 : p 2 4) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 2 5 := fun t => c2272 h _x13 _x11 t _x15 _x19 _x22
  have h1 : ¬ p 2 7 := fun t => c2276 h _x13 _x11 _x20 _x19 _x15 t
  exact c997 h _x7 _x1 _x12 _x26 h0 h1
theorem c6635 (_x20 : p 3 5) (_x11 : p 1 5) (_x4 : p 0 4) (_x22 : p 3 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6629 h t _x3 _x12 _x27
  have h1 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 2 6 := fun t => c6633 h t _x20 _x22 _x3 _x12 _x27
  have h6 : p 1 7 := Classical.byContradiction (fun t => c6630 h h5 t _x11 _x4 _x22 _x3 _x12 _x27)
  have h7 : ¬ p 3 4 := fun t => c6634 h t h6 _x20 _x11 _x22 h0 h1 h2 _x12 h4
  have h8 : p 4 5 := Classical.byContradiction (fun t => c1103 h _x3 h1 _x12 h4 t h7)
  have h9 : ¬ p 2 3 := fun t => c2278 h h6 _x11 h8 h2 t _x22
  have h10 : ¬ p 3 6 := fun t => c2546 h h6 _x11 h8 h3 t _x22
  have h11 : ¬ p 1 2 := fun t => c2178 h h6 t h2 h8 _x20 _x22
  have h12 : p 2 7 := Classical.byContradiction (fun t => c613 h h0 h1 _x12 h10 h9 t)
  have h13 : p 0 5 := Classical.byContradiction (fun t => c455 h t _x3 h9 h11 _x12 h4)
  exact c892 h h13 _x4 h2 h12 h6 _x11
theorem c6636 (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x11 : p 1 5) (_x4 : p 0 4) (_x22 : p 3 7) (_x7 : ¬ p 0 7) (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x15 : p 2 4) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c1397 h _x7 _x3 _x20 _x26 _x12 t)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c1853 h _x7 _x3 _x20 _x26 _x17 t)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c399 h _x3 _x1 _x12 _x17 t _x20)
  have h3 : ¬ p 0 5 := fun t => c892 h t _x4 _x15 h1 h0 _x11
  have h4 : ¬ p 3 4 := fun t => c2272 h h0 _x11 h2 _x15 t _x22
  have h5 : p 2 3 := Classical.byContradiction (fun t => c397 h h3 _x1 _x12 _x17 t _x20)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c1119 h h3 _x3 h4 t _x12 _x26)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c1103 h _x3 _x1 _x12 _x26 t h4)
  exact c2262 h h0 h6 h7 h2 h5 _x22
theorem c6637 (_x23 : p 4 5) (_x2 : p 0 2) (_x17 : p 2 6) (_x13 : p 1 7) (_x11 : p 1 5) (_x4 : p 0 4) (_x22 : p 3 7) (_x7 : ¬ p 0 7) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 2 3 := fun t => c2590 h _x17 t _x22 _x27 _x23 h2
  have h4 : ¬ p 3 6 := fun t => c2600 h _x17 h1 _x23 _x27 _x22 t
  have h5 : ¬ p 2 7 := fun t => c872 h _x4 _x2 t _x13 _x11 _x23
  exact c613 h _x7 h0 _x12 h4 h3 h5
theorem c6638 (_x11 : p 1 5) (_x4 : p 0 4) (_x22 : p 3 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6629 h t _x3 _x12 _x27
  have h1 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 3 5 := fun t => c6635 h t _x11 _x4 _x22 _x3 _x12 _x27
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1397 h h0 _x3 h4 h3 _x12 t)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c6636 h t h4 _x11 _x4 _x22 h0 _x3 h1 h2 _x12 h3)
  have h7 : ¬ p 1 2 := fun t => c6631 h t h6 _x11 _x4 _x22 h0 _x12 _x27
  have h8 : p 0 2 := Classical.byContradiction (fun t => c419 h _x3 t h7 _x12 h3 h4)
  have h9 : ¬ p 4 5 := fun t => c6637 h t h8 h6 h5 _x11 _x4 _x22 h0 _x12 _x27
  have h10 : p 3 4 := Classical.byContradiction (fun t => c1103 h _x3 h1 _x12 h3 h9 t)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c1453 h h0 h1 _x12 h3 h9 t)
  have h12 : ¬ p 2 5 := fun t => c2272 h h5 _x11 t h2 h10 _x22
  have h13 : ¬ p 3 6 := fun t => c1764 h _x4 h8 h6 t _x22 h11
  exact c367 h _x3 h1 h7 h12 h3 h13
theorem c6639 (_x19 : p 3 4) (_x17 : p 2 6) (_x13 : p 1 7) (_x4 : p 0 4) (_x22 : p 3 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c6638 h t _x4 _x22 _x3 _x12 _x27
  have h1 : ¬ p 0 7 := fun t => c6629 h t _x3 _x12 _x27
  have h2 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 2 5 := fun t => c2626 h _x17 t _x27 _x22 _x19 h3
  have h6 : ¬ p 1 2 := fun t => c2294 h _x13 t _x17 h3 _x19 _x22
  have h7 : p 2 7 := Classical.byContradiction (fun t => c997 h h1 h2 _x12 h4 h5 t)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c367 h _x3 h2 h6 h5 h4 t)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c6548 h t h0 h6 h7 _x3 _x12 _x27)
  exact c1772 h _x4 h9 h7 _x22 h8 h3
theorem c6640 (_x17 : p 2 6) (_x13 : p 1 7) (_x4 : p 0 4) (_x22 : p 3 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6629 h t _x3 _x12 _x27
  have h1 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 3 4 := fun t => c6639 h t _x17 _x13 _x4 _x22 _x3 _x12 _x27
  have h6 : p 4 5 := Classical.byContradiction (fun t => c1103 h _x3 h1 _x12 h4 t h5)
  have h7 : ¬ p 2 3 := fun t => c2590 h _x17 t _x22 _x27 h6 h3
  have h8 : ¬ p 3 6 := fun t => c2600 h _x17 h2 h6 _x27 _x22 t
  have h9 : ¬ p 1 2 := fun t => c2434 h _x13 t _x17 h3 h6 _x27
  have h10 : p 2 7 := Classical.byContradiction (fun t => c613 h h0 h1 _x12 h8 h7 t)
  have h11 : p 0 5 := Classical.byContradiction (fun t => c455 h t _x3 h7 h9 _x12 h4)
  exact c1932 h h11 _x4 h3 _x17 h10 _x27
theorem c6641 (_x19 : ¬ p 3 4) (_x17 : ¬ p 2 6) (_x4 : p 0 4) (_x22 : p 3 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h3 : ¬ p 1 5 := fun t => c6638 h t _x4 _x22 _x3 _x12 _x27
  have h4 : p 2 3 := Classical.byContradiction (fun t => c393 h _x3 h2 h3 h1 _x17 t)
  have h5 : ¬ p 0 5 := fun t => c1720 h t _x4 h0 h4 _x22 _x27
  have h6 : ¬ p 0 7 := fun t => c6629 h t _x3 _x12 _x27
  have h7 : p 2 7 := Classical.byContradiction (fun t => c989 h h6 h2 h3 h1 _x17 t)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c1103 h _x3 h2 _x12 h1 t _x19)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c1119 h h5 _x3 _x19 t _x12 h1)
  have h10 : ¬ p 0 2 := fun t => c1644 h _x4 t h4 _x22 _x27 h8
  have h11 : ¬ p 1 2 := fun t => c2172 h h9 t h4 _x22 _x27 h8
  exact c6548 h h10 h3 h11 h7 _x3 _x12 _x27
theorem c6642 (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x4 : p 0 4) (_x22 : p 3 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h3 : ¬ p 1 5 := fun t => c6638 h t _x4 _x22 _x3 _x12 _x27
  have h4 : p 2 3 := Classical.byContradiction (fun t => c393 h _x3 h2 h3 h1 _x17 t)
  have h5 : ¬ p 0 5 := fun t => c1720 h t _x4 h0 h4 _x22 _x27
  have h6 : ¬ p 0 7 := fun t => c6629 h t _x3 _x12 _x27
  have h7 : p 2 7 := Classical.byContradiction (fun t => c989 h h6 h2 h3 h1 _x17 t)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c6548 h t h3 _x8 h7 _x3 _x12 _x27)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c467 h h5 _x3 t _x17 _x8 h3)
  exact c1772 h _x4 h9 h7 _x22 h10 h8
theorem c6643 (_x13 : p 1 7) (_x4 : p 0 4) (_x22 : p 3 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c6638 h t _x4 _x22 _x3 _x12 _x27
  have h1 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : ¬ p 2 6 := fun t => c6640 h t _x13 _x4 _x22 _x3 _x12 _x27
  have h5 : p 3 4 := Classical.byContradiction (fun t => c6641 h t h4 _x4 _x22 _x3 _x12 _x27)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c6642 h t h4 _x4 _x22 _x3 _x12 _x27)
  have h7 : ¬ p 3 6 := fun t => c2286 h _x13 h6 h2 h3 t _x22
  have h8 : ¬ p 0 2 := fun t => c298 h _x4 t h6 _x13 _x22 h5
  have h9 : ¬ p 3 5 := fun t => c2174 h _x13 h6 h2 h5 t _x27
  exact c391 h h8 h1 h0 h9 h7 h4
theorem c6644 (_x4 : p 0 4) (_x22 : p 3 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6629 h t _x3 _x12 _x27
  have h1 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 1 5 := fun t => c6638 h t _x4 _x22 _x3 _x12 _x27
  have h6 : ¬ p 1 7 := fun t => c6643 h t _x4 _x22 _x3 _x12 _x27
  have h7 : p 3 5 := Classical.byContradiction (fun t => c1397 h h0 _x3 t h4 _x12 h6)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1405 h h0 _x3 t h4 h5 h6)
  have h9 : ¬ p 2 6 := fun t => c6633 h t h7 _x22 _x3 _x12 _x27
  have h10 : ¬ p 2 7 := fun t => c2602 h t h2 h3 h8 h7 _x27
  exact c989 h h0 h1 h5 h4 h9 h10
theorem c6645 (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x13 : ¬ p 1 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6629 h t _x3 _x12 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 3 5 := Classical.byContradiction (fun t => c1397 h h0 _x3 t h1 _x12 _x13)
  have h3 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c1405 h h0 _x3 t h1 _x11 _x13)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c989 h h0 h3 _x11 h1 _x17 t)
  exact c2602 h h7 h4 h5 h6 h2 _x27
theorem c6646 (_x13 : ¬ p 1 7) (_x22 : p 3 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c6644 h t _x22 _x3 _x12 _x27
  have h1 : ¬ p 0 7 := fun t => c6629 h t _x3 _x12 _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 4 5 := Classical.byContradiction (fun t => c1469 h h1 h0 t h4 _x12 _x13)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c1397 h h1 _x3 t h4 _x12 _x13)
  have h7 : ¬ p 2 6 := fun t => c6633 h t h6 _x22 _x3 _x12 _x27
  have h8 : p 2 3 := Classical.byContradiction (fun t => c649 h h1 _x3 t h7 _x12 _x13)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c6645 h t h7 _x13 _x3 _x12 _x27)
  have h10 : ¬ p 1 4 := fun t => c2248 h h9 t h2 h8 _x22 _x27
  have h11 : p 2 7 := Classical.byContradiction (fun t => c957 h h1 h0 h10 _x12 h7 t)
  have h12 : ¬ p 3 6 := fun t => c2602 h h11 h2 h3 t h6 _x27
  have h13 : p 4 7 := Classical.byContradiction (fun t => c1331 h h0 _x3 h12 _x12 _x13 t)
  have h14 : p 1 2 := Classical.byContradiction (fun t => c655 h h1 _x3 h12 h7 t _x13)
  exact c2170 h h9 h14 h8 _x22 h13 h5
theorem c6647 (_x20 : p 3 5) (_x21 : ¬ p 3 6) (_x11 : p 1 5) (_x17 : ¬ p 2 6) (_x13 : p 1 7) (_x4 : ¬ p 0 4) (_x22 : p 3 7) (_x7 : ¬ p 0 7) (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x15 : p 2 4) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 3 4 := fun t => c6634 h t _x13 _x20 _x11 _x22 _x7 _x1 _x15 _x12 _x26
  have h1 : p 4 5 := Classical.byContradiction (fun t => c1103 h _x3 _x1 _x12 _x26 t h0)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c129 h _x4 _x1 t _x17 _x21 h0)
  exact c2178 h _x13 h2 _x15 h1 _x20 _x22
theorem c6648 (_x20 : ¬ p 3 5) (_x11 : p 1 5) (_x17 : ¬ p 2 6) (_x13 : p 1 7) (_x4 : ¬ p 0 4) (_x22 : p 3 7) (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x15 : p 2 4) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c1101 h _x4 _x1 _x12 _x26 _x20 t)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c399 h _x3 _x1 _x12 _x17 t _x20)
  exact c2272 h _x13 _x11 h1 _x15 h0 _x22
theorem c6649 (_x11 : p 1 5) (_x17 : ¬ p 2 6) (_x13 : p 1 7) (_x4 : ¬ p 0 4) (_x22 : p 3 7) (_x7 : ¬ p 0 7) (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x15 : p 2 4) (_x24 : p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c6648 h t _x11 _x17 _x13 _x4 _x22 _x3 _x1 _x15 _x12 _x26)
  have h1 : ¬ p 3 4 := fun t => c6634 h t _x13 h0 _x11 _x22 _x7 _x1 _x15 _x12 _x26
  have h2 : p 3 6 := Classical.byContradiction (fun t => c6647 h h0 t _x11 _x17 _x13 _x4 _x22 _x7 _x3 _x1 _x15 _x12 _x26)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c1103 h _x3 _x1 _x12 _x26 t h1)
  exact c2546 h _x13 _x11 h3 _x24 h2 _x22
theorem c6650 (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6629 h t _x3 _x12 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h5 : ¬ p 0 4 := fun t => c6644 h t _x22 _x3 _x12 _x27
  have h6 : p 1 7 := Classical.byContradiction (fun t => c6646 h t _x22 _x3 _x12 _x27)
  have h7 : ¬ p 1 5 := fun t => c6649 h t _x17 h6 h5 _x22 h0 _x3 h2 h4 h3 _x12 h1
  have h8 : p 2 7 := Classical.byContradiction (fun t => c989 h h0 h2 h7 h1 _x17 t)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c393 h _x3 h2 h7 h1 _x17 t)
  have h10 : ¬ p 2 5 := fun t => c2604 h t h4 h3 _x21 _x22 _x27
  have h11 : ¬ p 1 2 := fun t => c2286 h h6 t h4 h3 _x21 _x22
  have h12 : ¬ p 1 3 := fun t => c2318 h h6 t _x21 h3 h4 h8
  have h13 : ¬ p 4 5 := fun t => c2578 h h8 h9 _x21 h3 t _x27
  exact c87 h h5 _x3 h12 h11 h10 h13
end A5.SixCert
