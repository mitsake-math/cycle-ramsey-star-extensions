import A5SevenCircS09
namespace A5.SevenCirc
variable {p:P} (h:Bad p)
include h
theorem c2469 (_x10 : ¬ p 1 5) (_x8 : ¬ p 1 3) (_x16 : p 3 4) (_x19 : ¬ p 4 5) (_x2 : ¬ p 0 2) (_x12 : ¬ p 2 3) (_x17 : p 3 5) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c806 h t _x2 _x12 _x8 _x10 h0)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c42 h t _x2 _x12 _x8 _x10)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c374 h _x10 _x8 _x12 t _x19)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c424 h _x10 _x8 _x12 t h0)
  exact c1219 h h1 h2 _x17 _x16 h3 h4
theorem c2470 (_x10 : p 1 5) (_x16 : p 3 4) (_x19 : ¬ p 4 5) (_x2 : ¬ p 0 2) (_x4 : p 0 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 2 4 := fun t => c365 h _x10 _x7 t _x16 _x17
  have h2 : ¬ p 0 1 := fun t => c153 h _x4 t _x10 _x17 _x16
  have h3 : p 0 6 := Classical.byContradiction (fun t => c314 h t _x2 h1 _x19 h0)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c912 h _x2 h2 t h0 _x19 h1)
  exact c1081 h h3 _x4 _x16 _x17 _x10 h4
theorem c2471 (_x13 : ¬ p 2 4) (_x8 : p 1 3) (_x10 : ¬ p 1 5) (_x16 : p 3 4) (_x19 : ¬ p 4 5) (_x2 : ¬ p 0 2) (_x4 : p 0 4) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c314 h t _x2 _x13 _x19 h0)
  have h2 : ¬ p 2 6 := fun t => c741 h h1 _x4 _x16 _x8 _x7 t
  have h3 : ¬ p 1 6 := fun t => c191 h h1 _x4 _x16 _x8 t
  exact c456 h h3 _x10 _x19 _x13 h2
theorem c2472 (_x16 : p 3 4) (_x19 : ¬ p 4 5) (_x12 : ¬ p 2 3) (_x4 : p 0 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 2 := fun t => c2468 h t _x12 _x7 _x4 _x17
  have h2 : ¬ p 1 5 := fun t => c2470 h t _x16 _x19 h1 _x4 _x17 _x7
  have h3 : p 1 3 := Classical.byContradiction (fun t => c2469 h h2 t _x16 _x19 h1 _x12 _x17)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c2471 h t h3 h2 _x16 _x19 h1 _x4 _x7)
  have h5 : ¬ p 0 3 := fun t => c21 h _x4 t h3 _x7 h4
  have h6 : ¬ p 0 5 := fun t => c617 h t _x4 h4 _x7 h3 _x17
  have h7 : p 3 6 := Classical.byContradiction (fun t => c292 h h6 h1 _x12 t h0)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c304 h h6 h5 _x12 t h0)
  have h9 : ¬ p 4 6 := fun t => c391 h h3 _x7 h4 t h7
  have h10 : ¬ p 0 1 := fun t => c645 h _x4 t h3 h7 h8 h4
  have h11 : ¬ p 0 6 := fun t => c737 h t _x4 h4 _x7 h3 h7
  exact c222 h h11 h10 h2 _x19 h9
theorem c2473 (_x19 : ¬ p 4 5) (_x12 : ¬ p 2 3) (_x4 : p 0 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 2 := fun t => c2468 h t _x12 _x7 _x4 _x17
  have h2 : ¬ p 3 4 := fun t => c2472 h t _x19 _x12 _x4 _x17 _x7
  have h3 : p 0 5 := Classical.byContradiction (fun t => c242 h t h1 _x12 h2 _x19)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c482 h t _x12 h2 _x19 h0)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c1106 h t h1 _x12 h2 _x19 h0)
  have h6 : ¬ p 1 3 := fun t => c861 h h5 h3 _x17 t _x7 h4
  have h7 : ¬ p 1 5 := fun t => c141 h h5 h3 t _x7 h4
  have h8 : p 4 6 := Classical.byContradiction (fun t => c460 h h7 h6 h2 t h0)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c552 h h1 t h7 _x19 h2 _x12)
  exact c99 h _x4 h9 _x7 h4 h8
theorem c2474 (_x10 : ¬ p 1 5) (_x8 : ¬ p 1 3) (_x16 : ¬ p 3 4) (_x12 : ¬ p 2 3) (_x4 : p 0 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 4 5 := Classical.byContradiction (fun t => c2473 h t _x12 _x4 _x17 _x7)
  have h2 : ¬ p 0 2 := fun t => c2468 h t _x12 _x7 _x4 _x17
  have h3 : p 4 6 := Classical.byContradiction (fun t => c460 h _x10 _x8 _x16 t h0)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c806 h t h2 _x12 _x8 _x10 h0)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c42 h t h2 _x12 _x8 _x10)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c424 h _x10 _x8 _x12 t h0)
  have h7 : ¬ p 0 1 := fun t => c99 h _x4 t _x7 h6 h3
  have h8 : ¬ p 3 6 := fun t => c355 h h5 _x4 h3 t _x17
  have h9 : ¬ p 2 4 := fun t => c335 h h4 h5 h1 t h6
  exact c1532 h h2 h7 _x10 h0 h8 _x16 h9
theorem c2475 (_x6 : p 0 6) (_x10 : p 1 5) (_x8 : ¬ p 1 3) (_x12 : ¬ p 2 3) (_x4 : p 0 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 4 5 := Classical.byContradiction (fun t => c2473 h t _x12 _x4 _x17 _x7)
  have h2 : ¬ p 0 2 := fun t => c2468 h t _x12 _x7 _x4 _x17
  have h3 : ¬ p 3 6 := fun t => c353 h _x6 _x4 h1 _x17 t
  have h4 : ¬ p 1 6 := fun t => c233 h _x6 _x4 h1 _x10 t
  have h5 : ¬ p 2 6 := fun t => c965 h _x6 _x4 h1 _x10 _x7 t
  have h6 : p 0 1 := Classical.byContradiction (fun t => c56 h h2 t _x8 h3 h5)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c422 h h4 _x8 _x12 t h0)
  exact c75 h _x4 h6 _x7 h7 h1
theorem c2476 (_x8 : ¬ p 1 3) (_x16 : ¬ p 3 4) (_x12 : ¬ p 2 3) (_x4 : p 0 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 4 5 := Classical.byContradiction (fun t => c2473 h t _x12 _x4 _x17 _x7)
  have h2 : ¬ p 0 2 := fun t => c2468 h t _x12 _x7 _x4 _x17
  have h3 : p 1 5 := Classical.byContradiction (fun t => c2474 h t _x8 _x16 _x12 _x4 _x17 _x7)
  have h4 : ¬ p 0 6 := fun t => c2475 h t h3 _x8 _x12 _x4 _x17 _x7
  have h5 : p 4 6 := Classical.byContradiction (fun t => c266 h h4 h2 _x12 _x16 t)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c66 h h4 h2 _x12 _x8 t)
  have h7 : ¬ p 2 6 := fun t => c441 h h3 _x7 t h5 h1
  have h8 : ¬ p 0 5 := fun t => c235 h t _x4 h5 h6 h3
  have h9 : ¬ p 0 3 := fun t => c1055 h _x4 t _x17 h3 h6 h5
  exact c304 h h8 h9 _x12 h7 h0
theorem c2477 (_x16 : ¬ p 3 4) (_x12 : ¬ p 2 3) (_x4 : p 0 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 4 5 := Classical.byContradiction (fun t => c2473 h t _x12 _x4 _x17 _x7)
  have h2 : ¬ p 0 2 := fun t => c2468 h t _x12 _x7 _x4 _x17
  have h3 : p 1 3 := Classical.byContradiction (fun t => c2476 h t _x16 _x12 _x4 _x17 _x7)
  have h4 : ¬ p 0 1 := fun t => c147 h _x4 t h3 _x17 h1
  have h5 : ¬ p 2 4 := fun t => c367 h h3 _x7 t h1 _x17
  have h6 : p 1 4 := Classical.byContradiction (fun t => c12 h h2 h4 t _x16 _x12)
  have h7 : ¬ p 0 5 := fun t => c165 h t _x4 h6 h3 _x17
  have h8 : p 4 6 := Classical.byContradiction (fun t => c316 h h7 h2 h5 t h0)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c292 h h7 h2 _x12 t h0)
  have h10 : ¬ p 2 6 := fun t => c1267 h h3 _x7 t h8 h1 _x17
  have h11 : ¬ p 1 5 := fun t => c465 h t h3 h9 h8 h1
  exact c128 h h2 h4 h11 h0 h10
theorem c2478 (_x8 : p 1 3) (_x12 : ¬ p 2 3) (_x4 : p 0 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2477 h t _x12 _x4 _x17 _x7)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c2473 h t _x12 _x4 _x17 _x7)
  have h3 : ¬ p 0 2 := fun t => c2468 h t _x12 _x7 _x4 _x17
  have h4 : ¬ p 0 1 := fun t => c147 h _x4 t _x8 _x17 h2
  have h5 : ¬ p 2 4 := fun t => c367 h _x8 _x7 t h2 _x17
  have h6 : ¬ p 2 5 := fun t => c371 h _x8 _x7 t h2 h1
  have h7 : p 1 6 := Classical.byContradiction (fun t => c132 h h3 h4 t h0 h6)
  have h8 : ¬ p 0 6 := fun t => c1087 h t _x4 h2 _x17 _x8 h7
  have h9 : ¬ p 4 6 := fun t => c461 h h7 _x8 _x17 h2 t
  have h10 : p 0 5 := Classical.byContradiction (fun t => c334 h h8 t h6 h5 h9)
  have h11 : p 0 3 := Classical.byContradiction (fun t => c278 h h8 t _x12 h5 h9)
  have h12 : p 1 4 := Classical.byContradiction (fun t => c878 h h8 h4 t h5 h6 h0)
  have h13 : p 1 5 := Classical.byContradiction (fun t => c900 h h3 h4 t h0 h9 h5)
  exact c161 h h10 h11 h1 h12 h13
theorem c2479 (_x10 : p 1 5) (_x12 : ¬ p 2 3) (_x4 : p 0 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 3 := fun t => c2478 h t _x12 _x4 _x17 _x7
  have h2 : p 3 4 := Classical.byContradiction (fun t => c2477 h t _x12 _x4 _x17 _x7)
  have h3 : ¬ p 0 2 := fun t => c2468 h t _x12 _x7 _x4 _x17
  have h4 : ¬ p 2 4 := fun t => c365 h _x10 _x7 t h2 _x17
  have h5 : ¬ p 0 1 := fun t => c153 h _x4 t _x10 _x17 h2
  have h6 : ¬ p 0 6 := fun t => c2475 h t _x10 h1 _x12 _x4 _x17 _x7
  have h7 : p 1 6 := Classical.byContradiction (fun t => c66 h h6 h3 _x12 h1 t)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c638 h h6 h5 h1 _x12 h4 t)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c758 h h6 h5 h1 _x12 t h0)
  exact c1249 h h7 _x7 h9 _x17 h2 h8
theorem c2480 (_x12 : ¬ p 2 3) (_x4 : p 0 4) (_x7 : p 1 2) (_x17 : p 3 5) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 2 := fun t => c2468 h t _x12 _x7 _x4 _x17
  have h2 : p 3 4 := Classical.byContradiction (fun t => c2477 h t _x12 _x4 _x17 _x7)
  have h3 : ¬ p 1 3 := fun t => c2478 h t _x12 _x4 _x17 _x7
  have h4 : ¬ p 1 5 := fun t => c2479 h t _x12 _x4 _x17 _x7
  have h5 : p 0 6 := Classical.byContradiction (fun t => c806 h t h1 _x12 h3 h4 h0)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c42 h t h1 _x12 h3 h4)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c424 h h4 h3 _x12 t h0)
  have h8 : ¬ p 2 4 := fun t => c1219 h h5 h6 _x17 h2 t h7
  have h9 : ¬ p 4 6 := fun t => c357 h h5 h6 _x17 h2 t
  exact c1276 h h4 h3 _x12 h8 h9 h0
theorem c2481 (_x10 : ¬ p 1 5) (_x8 : ¬ p 1 3) (_x16 : p 3 4) (_x2 : ¬ p 0 2) (_x12 : p 2 3) (_x4 : p 0 4) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 1 := fun t => c1 h _x4 t _x7 _x12 _x16
  have h2 : p 2 6 := Classical.byContradiction (fun t => c128 h _x2 h1 _x10 h0 t)
  have h3 : ¬ p 0 6 := fun t => c287 h t _x4 _x16 _x12 h2
  have h4 : p 0 3 := Classical.byContradiction (fun t => c206 h h3 t _x8 _x10 h0)
  have h5 : ¬ p 1 4 := fun t => c23 h _x4 h4 _x12 _x7 t
  have h6 : ¬ p 4 6 := fun t => c279 h _x4 h4 _x12 h2 t
  have h7 : p 4 5 := Classical.byContradiction (fun t => c218 h h3 h1 h5 t h0)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c934 h h3 _x2 t _x10 h5 h6)
  exact c255 h _x4 h4 _x12 h8 h7
theorem c2482 (_x10 : p 1 5) (_x16 : p 3 4) (_x2 : ¬ p 0 2) (_x4 : p 0 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2480 h t _x4 _x7 _x17)
  have h1 : ¬ p 4 5 := fun t => c361 h _x10 _x7 h0 _x16 t
  exact c2470 h _x10 _x16 h1 _x2 _x4 _x17 _x7
theorem c2483 (_x16 : p 3 4) (_x2 : ¬ p 0 2) (_x4 : p 0 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2480 h t _x4 _x7 _x17)
  have h2 : ¬ p 0 1 := fun t => c1 h _x4 t _x7 h1 _x16
  have h3 : ¬ p 1 5 := fun t => c2482 h t _x16 _x2 _x4 _x17 _x7
  have h4 : p 2 6 := Classical.byContradiction (fun t => c128 h _x2 h2 h3 h0 t)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c2481 h h3 t _x16 _x2 h1 _x4 _x7)
  have h6 : ¬ p 0 6 := fun t => c287 h t _x4 _x16 h1 h4
  have h7 : ¬ p 4 6 := fun t => c395 h h5 _x7 h4 t _x16
  have h8 : p 2 4 := Classical.byContradiction (fun t => c900 h _x2 h2 h3 h0 h7 t)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c222 h h6 h2 h3 t h7)
  exact c367 h h5 _x7 h8 h9 _x17
theorem c2484 (_x19 : p 4 5) (_x10 : ¬ p 1 5) (_x8 : p 1 3) (_x2 : ¬ p 0 2) (_x4 : p 0 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2480 h t _x4 _x7 _x17)
  have h2 : ¬ p 0 1 := fun t => c507 h _x4 t _x7 h1 _x17 _x19
  have h3 : ¬ p 1 4 := fun t => c363 h t _x7 h1 _x17 _x19
  have h4 : ¬ p 2 4 := fun t => c367 h _x8 _x7 t _x19 _x17
  have h5 : p 2 6 := Classical.byContradiction (fun t => c128 h _x2 h2 _x10 h0 t)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c90 h t _x2 h4 h3 _x10)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c926 h t _x2 h4 h3 _x10 h0)
  exact c311 h h7 h6 _x17 h1 h5
theorem c2485 (_x15 : p 2 6) (_x6 : p 0 6) (_x10 : ¬ p 1 5) (_x8 : p 1 3) (_x16 : ¬ p 3 4) (_x4 : p 0 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2480 h t _x4 _x7 _x17)
  have h1 : ¬ p 0 5 := fun t => c311 h _x6 t _x17 h0 _x15
  have h2 : ¬ p 0 3 := fun t => c69 h _x6 t _x8 _x7 _x15
  have h3 : ¬ p 1 4 := fun t => c117 h _x6 _x4 t _x7 _x15
  exact c162 h h1 h2 _x16 h3 _x10
theorem c2486 (_x6 : p 0 6) (_x10 : ¬ p 1 5) (_x8 : p 1 3) (_x2 : ¬ p 0 2) (_x4 : p 0 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 4 5 := fun t => c2484 h t _x10 _x8 _x2 _x4 _x17 _x7
  have h2 : ¬ p 3 4 := fun t => c2483 h t _x2 _x4 _x17 _x7
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2480 h t _x4 _x7 _x17)
  have h4 : ¬ p 2 6 := fun t => c2485 h t _x6 _x10 _x8 h2 _x4 _x17 _x7
  have h5 : p 0 1 := Classical.byContradiction (fun t => c128 h _x2 t _x10 h0 h4)
  have h6 : p 0 3 := Classical.byContradiction (fun t => c1152 h t _x2 h4 h0 h1 h2)
  have h7 : ¬ p 3 6 := fun t => c49 h _x6 h5 _x7 h3 t
  have h8 : ¬ p 1 6 := fun t => c71 h _x6 h6 h3 _x7 t
  exact c480 h h8 _x10 h1 h2 h7
theorem c2487 (_x10 : ¬ p 1 5) (_x8 : p 1 3) (_x2 : ¬ p 0 2) (_x4 : p 0 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 3 4 := fun t => c2483 h t _x2 _x4 _x17 _x7
  have h2 : ¬ p 4 5 := fun t => c2484 h t _x10 _x8 _x2 _x4 _x17 _x7
  have h3 : ¬ p 0 6 := fun t => c2486 h t _x10 _x8 _x2 _x4 _x17 _x7
  have h4 : p 2 4 := Classical.byContradiction (fun t => c314 h h3 _x2 t h2 h0)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c338 h h3 t h1 h2 h0)
  exact c21 h _x4 h5 _x8 _x7 h4
theorem c2488 (_x3 : p 0 3) (_x6 : ¬ p 0 6) (_x10 : p 1 5) (_x8 : p 1 3) (_x2 : ¬ p 0 2) (_x4 : p 0 4) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 4 5 := fun t => c159 h _x4 _x3 _x8 _x10 t
  have h2 : ¬ p 2 4 := fun t => c21 h _x4 _x3 _x8 _x7 t
  exact c314 h _x6 _x2 h2 h1 h0
theorem c2489 (_x6 : ¬ p 0 6) (_x8 : p 1 3) (_x2 : ¬ p 0 2) (_x4 : p 0 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2487 h t _x8 _x2 _x4 _x17 _x7)
  have h2 : ¬ p 3 4 := fun t => c2483 h t _x2 _x4 _x17 _x7
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2480 h t _x4 _x7 _x17)
  have h4 : ¬ p 0 3 := fun t => c2488 h t _x6 h1 _x8 _x2 _x4 _x7
  have h5 : p 4 5 := Classical.byContradiction (fun t => c338 h _x6 h4 h2 t h0)
  have h6 : ¬ p 0 1 := fun t => c507 h _x4 t _x7 h3 _x17 h5
  have h7 : ¬ p 1 4 := fun t => c363 h t _x7 h3 _x17 h5
  have h8 : ¬ p 2 4 := fun t => c367 h _x8 _x7 t h5 _x17
  have h9 : p 3 6 := Classical.byContradiction (fun t => c174 h _x6 h6 h7 h2 t)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c186 h _x6 h4 h2 h7 t)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c878 h _x6 h6 h7 h8 t h0)
  exact c429 h h10 h1 h11 h3 h9
theorem c2490 (_x19 : p 4 5) (_x3 : ¬ p 0 3) (_x8 : p 1 3) (_x2 : ¬ p 0 2) (_x4 : p 0 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c2489 h t _x8 _x2 _x4 _x17 _x7)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2487 h t _x8 _x2 _x4 _x17 _x7)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c2480 h t _x4 _x7 _x17)
  have h3 : ¬ p 1 4 := fun t => c363 h t _x7 h2 _x17 _x19
  have h4 : ¬ p 2 4 := fun t => c367 h _x8 _x7 t _x19 _x17
  have h5 : ¬ p 3 6 := fun t => c1085 h h0 _x4 _x19 h1 _x8 t
  have h6 : ¬ p 1 6 := fun t => c2003 h h0 _x4 _x19 _x17 h2 _x7 t
  exact c696 h _x3 _x2 h4 h3 h6 h5
theorem c2491 (_x3 : ¬ p 0 3) (_x8 : p 1 3) (_x2 : ¬ p 0 2) (_x4 : p 0 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c2489 h t _x8 _x2 _x4 _x17 _x7)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c2487 h t _x8 _x2 _x4 _x17 _x7)
  have h3 : ¬ p 3 4 := fun t => c2483 h t _x2 _x4 _x17 _x7
  have h4 : p 2 3 := Classical.byContradiction (fun t => c2480 h t _x4 _x7 _x17)
  have h5 : ¬ p 4 5 := fun t => c2490 h t _x3 _x8 _x2 _x4 _x17 _x7
  have h6 : p 2 6 := Classical.byContradiction (fun t => c1152 h _x3 _x2 t h0 h5 h3)
  have h7 : ¬ p 0 5 := fun t => c311 h h1 t _x17 h4 h6
  have h8 : ¬ p 1 4 := fun t => c117 h h1 _x4 t _x7 h6
  have h9 : ¬ p 1 6 := fun t => c431 h t h2 _x17 h4 h6
  exact c1048 h h7 _x3 h3 h8 h9 h0
theorem c2492 (_x8 : p 1 3) (_x2 : ¬ p 0 2) (_x4 : p 0 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2480 h t _x4 _x7 _x17)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c2487 h t _x8 _x2 _x4 _x17 _x7)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c2489 h t _x8 _x2 _x4 _x17 _x7)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c2491 h t _x8 _x2 _x4 _x17 _x7)
  have h5 : ¬ p 1 4 := fun t => c163 h _x4 h4 _x17 h2 t
  have h6 : ¬ p 2 4 := fun t => c21 h _x4 h4 _x8 _x7 t
  have h7 : ¬ p 1 6 := fun t => c209 h h3 h4 _x17 h2 t
  have h8 : ¬ p 0 5 := fun t => c47 h t h4 h1 _x7 h2
  exact c928 h h8 _x2 h6 h5 h7 h0
theorem c2493 (_x3 : p 0 3) (_x6 : p 0 6) (_x10 : p 1 5) (_x2 : ¬ p 0 2) (_x4 : p 0 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 3 := fun t => c2492 h t _x2 _x4 _x17 _x7
  have h2 : ¬ p 3 4 := fun t => c2483 h t _x2 _x4 _x17 _x7
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2480 h t _x4 _x7 _x17)
  have h4 : ¬ p 1 6 := fun t => c209 h _x6 _x3 _x17 _x10 t
  have h5 : ¬ p 4 5 := fun t => c599 h _x4 _x3 h3 _x7 _x10 t
  exact c458 h h4 h1 h2 h5 h0
theorem c2494 (_x11 : ¬ p 1 6) (_x3 : ¬ p 0 3) (_x6 : p 0 6) (_x10 : p 1 5) (_x8 : ¬ p 1 3) (_x16 : ¬ p 3 4) (_x2 : ¬ p 0 2) (_x4 : p 0 4) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 4 5 := Classical.byContradiction (fun t => c458 h _x11 _x8 _x16 t h0)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c68 h _x3 _x2 t _x11 _x8)
  exact c965 h _x6 _x4 h1 _x10 _x7 h2
theorem c2495 (_x6 : p 0 6) (_x10 : p 1 5) (_x2 : ¬ p 0 2) (_x4 : p 0 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 3 := fun t => c2492 h t _x2 _x4 _x17 _x7
  have h2 : ¬ p 3 4 := fun t => c2483 h t _x2 _x4 _x17 _x7
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2480 h t _x4 _x7 _x17)
  have h4 : ¬ p 0 3 := fun t => c2493 h t _x6 _x10 _x2 _x4 _x17 _x7
  have h5 : p 1 6 := Classical.byContradiction (fun t => c2494 h t h4 _x6 _x10 h1 h2 _x2 _x4 _x7)
  have h6 : ¬ p 4 5 := fun t => c2003 h _x6 _x4 t _x17 h3 _x7 h5
  have h7 : ¬ p 2 6 := fun t => c431 h h5 _x10 _x17 h3 t
  exact c1152 h h4 _x2 h7 h0 h6 h2
theorem c2496 (_x3 : ¬ p 0 3) (_x10 : p 1 5) (_x2 : ¬ p 0 2) (_x4 : p 0 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 6 := fun t => c2495 h t _x10 _x2 _x4 _x17 _x7
  have h2 : ¬ p 1 3 := fun t => c2492 h t _x2 _x4 _x17 _x7
  have h3 : ¬ p 3 4 := fun t => c2483 h t _x2 _x4 _x17 _x7
  have h4 : p 2 3 := Classical.byContradiction (fun t => c2480 h t _x4 _x7 _x17)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c338 h h1 _x3 h3 t h0)
  have h6 : ¬ p 0 1 := fun t => c507 h _x4 t _x7 h4 _x17 h5
  have h7 : ¬ p 1 4 := fun t => c363 h t _x7 h4 _x17 h5
  have h8 : p 2 4 := Classical.byContradiction (fun t => c8 h _x2 h6 h2 h3 t)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c174 h h1 h6 h7 h3 t)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c186 h h1 _x3 h3 h7 t)
  exact c1341 h h10 _x10 h5 h8 h4 h9
theorem c2497 (_x10 : p 1 5) (_x2 : ¬ p 0 2) (_x4 : p 0 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2480 h t _x4 _x7 _x17)
  have h2 : ¬ p 0 6 := fun t => c2495 h t _x10 _x2 _x4 _x17 _x7
  have h3 : p 0 3 := Classical.byContradiction (fun t => c2496 h t _x10 _x2 _x4 _x17 _x7)
  have h4 : ¬ p 2 4 := fun t => c609 h _x4 h3 _x17 _x10 _x7 t
  have h5 : ¬ p 4 5 := fun t => c599 h _x4 h3 h1 _x7 _x10 t
  exact c314 h h2 _x2 h4 h5 h0
theorem c2498 (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x4 : p 0 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 3 4 := fun t => c2483 h t _x2 _x4 _x17 _x7
  have h2 : ¬ p 1 3 := fun t => c2492 h t _x2 _x4 _x17 _x7
  have h3 : ¬ p 1 5 := fun t => c2497 h t _x2 _x4 _x17 _x7
  have h4 : p 4 6 := Classical.byContradiction (fun t => c460 h h3 h2 h1 t h0)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c2480 h t _x4 _x7 _x17)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c1682 h _x6 _x2 t h1 h2 h3 h0)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c206 h _x6 t h2 h3 h0)
  have h8 : ¬ p 2 5 := fun t => c259 h _x4 h7 _x17 t h6
  have h9 : ¬ p 1 6 := fun t => c719 h _x4 h7 h5 _x7 t h4
  exact c138 h _x6 _x2 h8 h3 h9
theorem c2499 (_x3 : p 0 3) (_x6 : p 0 6) (_x20 : p 4 6) (_x8 : ¬ p 1 3) (_x16 : ¬ p 3 4) (_x12 : p 2 3) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 6 := fun t => c71 h _x6 _x3 _x12 _x7 t
  have h2 : ¬ p 4 5 := fun t => c341 h _x6 _x3 _x17 t _x20
  exact c458 h h1 _x8 _x16 h2 h0
theorem c2500 (_x2 : ¬ p 0 2) (_x4 : p 0 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2480 h t _x4 _x7 _x17)
  have h2 : ¬ p 3 4 := fun t => c2483 h t _x2 _x4 _x17 _x7
  have h3 : ¬ p 1 3 := fun t => c2492 h t _x2 _x4 _x17 _x7
  have h4 : ¬ p 1 5 := fun t => c2497 h t _x2 _x4 _x17 _x7
  have h5 : p 4 6 := Classical.byContradiction (fun t => c460 h h4 h3 h2 t h0)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c2498 h t _x2 _x4 _x17 _x7)
  have h7 : ¬ p 0 3 := fun t => c2499 h t h6 h5 h3 h2 h1 _x17 _x7
  have h8 : p 2 6 := Classical.byContradiction (fun t => c828 h h7 _x2 t h0 h4 h3)
  have h9 : ¬ p 0 5 := fun t => c311 h h6 t _x17 h1 h8
  have h10 : ¬ p 4 5 := fun t => c485 h h8 h1 _x17 t h5
  have h11 : ¬ p 0 1 := fun t => c99 h _x4 t _x7 h8 h5
  exact c146 h h9 h11 h3 h2 h10
theorem c2501 (_x16 : ¬ p 3 4) (_x8 : ¬ p 1 3) (_x10 : ¬ p 1 5) (_x19 : ¬ p 4 5) (_x2 : p 0 2) (_x4 : p 0 4) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 1 6 := Classical.byContradiction (fun t => c458 h t _x8 _x16 _x19 h0)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c460 h _x10 _x8 _x16 t h0)
  exact c111 h _x4 _x2 _x7 h1 h2
theorem c2502 (_x16 : p 3 4) (_x3 : ¬ p 0 3) (_x6 : p 0 6) (_x10 : ¬ p 1 5) (_x4 : p 0 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 0 2 := Classical.byContradiction (fun t => c2500 h t _x4 _x17 _x7)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c2480 h t _x4 _x7 _x17)
  have h3 : ¬ p 0 1 := fun t => c1 h _x4 t _x7 h2 _x16
  have h4 : ¬ p 2 5 := fun t => c249 h _x4 h1 t _x17 _x16
  have h5 : ¬ p 4 6 := fun t => c265 h _x6 h1 h2 _x16 t
  have h6 : ¬ p 1 6 := fun t => c743 h _x6 _x4 _x16 h2 _x7 t
  have h7 : p 3 6 := Classical.byContradiction (fun t => c200 h _x3 h3 _x10 h0 t)
  have h8 : p 2 4 := Classical.byContradiction (fun t => c454 h h6 _x10 h4 t h5)
  exact c269 h _x6 h1 h8 _x16 h7
theorem c2503 (_x3 : ¬ p 0 3) (_x6 : p 0 6) (_x10 : ¬ p 1 5) (_x4 : p 0 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2480 h t _x4 _x7 _x17)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c2500 h t _x4 _x17 _x7)
  have h2 : ¬ p 4 5 := fun t => c243 h _x4 h1 h0 _x17 t
  have h3 : ¬ p 3 4 := fun t => c2502 h t _x3 _x6 _x10 _x4 _x17 _x7
  have h4 : p 0 1 := Classical.byContradiction (fun t => c156 h _x3 t _x10 h2 h3)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c2501 h h3 t _x10 h2 h1 _x4 _x7)
  have h6 : ¬ p 3 6 := fun t => c49 h _x6 h4 _x7 h0 t
  have h7 : ¬ p 1 6 := fun t => c65 h _x6 h1 h0 h5 t
  exact c480 h h7 _x10 h2 h3 h6
theorem c2504 (_x8 : p 1 3) (_x9 : ¬ p 1 4) (_x6 : p 0 6) (_x10 : ¬ p 1 5) (_x2 : p 0 2) (_x4 : p 0 4) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 3 4 := fun t => c13 h _x4 _x2 _x7 _x8 t
  have h2 : ¬ p 3 6 := fun t => c61 h _x6 _x2 _x7 _x8 t
  exact c472 h _x10 _x9 h1 h2 h0
theorem c2505 (_x6 : p 0 6) (_x10 : ¬ p 1 5) (_x4 : p 0 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2480 h t _x4 _x7 _x17)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c2500 h t _x4 _x17 _x7)
  have h3 : ¬ p 4 5 := fun t => c243 h _x4 h2 h1 _x17 t
  have h4 : p 0 3 := Classical.byContradiction (fun t => c2503 h t _x6 _x10 _x4 _x17 _x7)
  have h5 : ¬ p 1 4 := fun t => c23 h _x4 h4 h1 _x7 t
  have h6 : ¬ p 1 6 := fun t => c71 h _x6 h4 h1 _x7 t
  have h7 : ¬ p 1 3 := fun t => c2504 h t h5 _x6 _x10 h2 _x4 _x7
  have h8 : p 3 4 := Classical.byContradiction (fun t => c2501 h t h7 _x10 h3 h2 _x4 _x7)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c468 h h5 h7 t h0 h3)
  have h10 : ¬ p 2 5 := fun t => c249 h _x4 h2 t _x17 h8
  have h11 : ¬ p 4 6 := fun t => c265 h _x6 h2 h1 h8 t
  have h12 : ¬ p 2 4 := fun t => c269 h _x6 h2 t h8 h9
  exact c454 h h6 _x10 h10 h12 h11
theorem c2506 (_x8 : ¬ p 1 3) (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 5) (_x19 : ¬ p 4 5) (_x2 : p 0 2) (_x12 : p 2 3) (_x4 : p 0 4) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2501 h t _x8 _x10 _x19 _x2 _x4 _x7)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c206 h _x6 t _x8 _x10 h0)
  have h3 : ¬ p 0 1 := fun t => c1 h _x4 t _x7 _x12 h1
  have h4 : ¬ p 1 4 := fun t => c15 h h2 _x2 _x7 t h1
  exact c218 h _x6 h3 h4 _x19 h0
theorem c2507 (_x10 : ¬ p 1 5) (_x4 : p 0 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2480 h t _x4 _x7 _x17)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c2500 h t _x4 _x17 _x7)
  have h3 : ¬ p 4 5 := fun t => c243 h _x4 h2 h1 _x17 t
  have h4 : ¬ p 0 6 := fun t => c2505 h t _x10 _x4 _x17 _x7
  have h5 : p 1 3 := Classical.byContradiction (fun t => c2506 h t h4 _x10 h3 h2 h1 _x4 _x7)
  have h6 : ¬ p 0 5 := fun t => c37 h t h2 _x7 h5 _x17
  have h7 : ¬ p 3 4 := fun t => c13 h _x4 h2 _x7 h5 t
  have h8 : ¬ p 1 4 := fun t => c17 h _x4 h2 h1 h5 t
  have h9 : p 3 6 := Classical.byContradiction (fun t => c360 h h4 h6 h3 h7 t)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c240 h h4 h6 h3 h8 t)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c218 h h4 t h8 h3 h0)
  exact c59 h h2 h11 h10 h9 h1
theorem c2508 (_x4 : p 0 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2480 h t _x4 _x7 _x17)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c2500 h t _x4 _x17 _x7)
  have h3 : ¬ p 4 5 := fun t => c243 h _x4 h2 h1 _x17 t
  have h4 : p 1 5 := Classical.byContradiction (fun t => c2507 h t _x4 _x17 _x7)
  have h5 : ¬ p 0 3 := fun t => c39 h t h2 _x7 h4 _x17
  have h6 : ¬ p 3 4 := fun t => c561 h _x4 h2 _x7 h4 _x17 t
  have h7 : ¬ p 0 1 := fun t => c35 h h2 t h4 _x17 h1
  have h8 : p 0 6 := Classical.byContradiction (fun t => c338 h t h5 h6 h3 h0)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c1032 h h5 h7 t h0 h3 h6)
  exact c809 h h8 h2 h1 _x17 h4 h9
theorem c2509 (_x6 : p 0 6) (_x16 : ¬ p 3 4) (_x12 : p 2 3) (_x10 : p 1 5) (_x2 : p 0 2) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 0 1 := fun t => c35 h _x2 t _x10 _x17 _x12
  have h1 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h2 : ¬ p 1 6 := fun t => c809 h _x6 _x2 _x12 _x17 _x10 t
  have h3 : ¬ p 3 6 := fun t => c797 h _x6 _x2 _x7 _x10 _x17 t
  exact c178 h h1 h0 h2 h3 _x16
theorem c2510 (_x16 : ¬ p 3 4) (_x12 : p 2 3) (_x10 : p 1 5) (_x2 : p 0 2) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 1 := fun t => c35 h _x2 t _x10 _x17 _x12
  have h2 : ¬ p 0 3 := fun t => c39 h t _x2 _x7 _x10 _x17
  have h3 : ¬ p 0 6 := fun t => c2509 h t _x16 _x12 _x10 _x2 _x17 _x7
  have h4 : p 4 5 := Classical.byContradiction (fun t => c338 h h3 h2 _x16 t h0)
  have h5 : ¬ p 1 4 := fun t => c363 h t _x7 _x12 _x17 h4
  have h6 : p 1 6 := Classical.byContradiction (fun t => c186 h h3 h2 _x16 h5 t)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c174 h h3 h1 h5 _x16 t)
  have h8 : ¬ p 2 6 := fun t => c431 h h6 _x10 _x17 _x12 t
  have h9 : ¬ p 0 5 := fun t => c811 h t _x2 _x12 h7 h6 _x10
  have h10 : ¬ p 2 4 := fun t => c1241 h h6 _x7 t h4 _x17 h7
  exact c1168 h h9 h2 _x16 h10 h8 h0
theorem c2511 (_x12 : p 2 3) (_x10 : p 1 5) (_x2 : p 0 2) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 3 := fun t => c39 h t _x2 _x7 _x10 _x17
  have h2 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h3 : ¬ p 0 1 := fun t => c35 h _x2 t _x10 _x17 _x12
  have h4 : p 3 4 := Classical.byContradiction (fun t => c2510 h t _x12 _x10 _x2 _x17 _x7)
  have h5 : ¬ p 4 5 := fun t => c361 h _x10 _x7 _x12 h4 t
  have h6 : p 1 6 := Classical.byContradiction (fun t => c228 h h2 h3 t h0 h5)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c348 h h2 h1 t h0 h5)
  have h8 : ¬ p 2 6 := fun t => c431 h h6 _x10 _x17 _x12 t
  have h9 : ¬ p 0 6 := fun t => c809 h t _x2 _x12 _x17 _x10 h6
  have h10 : ¬ p 2 5 := fun t => c429 h h6 _x10 t _x12 h7
  exact c330 h h9 h2 h5 h10 h8
theorem c2512 (_x6 : ¬ p 0 6) (_x16 : p 3 4) (_x12 : ¬ p 2 3) (_x3 : ¬ p 0 3) (_x10 : p 1 5) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 2 4 := fun t => c365 h _x10 _x7 t _x16 _x17
  have h2 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h3 : p 3 6 := Classical.byContradiction (fun t => c286 h _x6 h2 h1 _x12 t)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c1154 h _x6 _x3 _x12 h1 t h0)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c326 h _x6 h2 h1 t h0)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c278 h _x6 _x3 _x12 h1 t)
  have h7 : ¬ p 2 6 := fun t => c1261 h _x10 _x7 t h3 _x16 h4
  have h8 : ¬ p 1 3 := fun t => c371 h t _x7 h5 h4 _x16
  have h9 : ¬ p 1 4 := fun t => c1251 h t _x7 h5 _x17 h3 h6
  exact c736 h _x6 h2 h9 h8 _x12 h7
theorem c2513 (_x16 : p 3 4) (_x10 : p 1 5) (_x2 : p 0 2) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 2 3 := fun t => c2511 h t _x10 _x2 _x17 _x7
  have h2 : ¬ p 0 3 := fun t => c39 h t _x2 _x7 _x10 _x17
  have h3 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h4 : ¬ p 2 4 := fun t => c365 h _x10 _x7 t _x16 _x17
  have h5 : p 0 6 := Classical.byContradiction (fun t => c2512 h t _x16 h1 h2 _x10 _x17 _x7)
  have h6 : ¬ p 3 6 := fun t => c797 h h5 _x2 _x7 _x10 _x17 t
  have h7 : p 2 6 := Classical.byContradiction (fun t => c284 h h3 h2 h6 t h4)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1192 h t h3 h4 h1 h6 h0)
  exact c141 h h5 h8 _x10 _x7 h7
theorem c2514 (_x6 : p 0 6) (_x10 : p 1 5) (_x2 : p 0 2) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 3 4 := fun t => c2513 h t _x10 _x2 _x17 _x7
  have h2 : ¬ p 2 3 := fun t => c2511 h t _x10 _x2 _x17 _x7
  have h3 : ¬ p 0 3 := fun t => c39 h t _x2 _x7 _x10 _x17
  have h4 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h5 : ¬ p 3 6 := fun t => c797 h _x6 _x2 _x7 _x10 _x17 t
  have h6 : p 4 5 := Classical.byContradiction (fun t => c348 h h4 h3 h5 h0 t)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c352 h t h4 h1 h5 h0)
  have h8 : ¬ p 4 6 := fun t => c917 h _x6 _x2 _x7 _x10 h6 t
  have h9 : ¬ p 2 6 := fun t => c141 h _x6 h7 _x10 _x7 t
  exact c280 h h4 h3 h2 h9 h8
theorem c2515 (_x10 : p 1 5) (_x2 : p 0 2) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h2 : ¬ p 0 3 := fun t => c39 h t _x2 _x7 _x10 _x17
  have h3 : ¬ p 2 3 := fun t => c2511 h t _x10 _x2 _x17 _x7
  have h4 : ¬ p 3 4 := fun t => c2513 h t _x10 _x2 _x17 _x7
  have h5 : ¬ p 0 6 := fun t => c2514 h t _x10 _x2 _x17 _x7
  have h6 : p 2 6 := Classical.byContradiction (fun t => c288 h h5 h1 h4 h3 t)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c338 h h5 h2 h4 t h0)
  have h8 : ¬ p 3 6 := fun t => c417 h _x10 _x7 h6 t _x17
  have h9 : ¬ p 4 6 := fun t => c441 h _x10 _x7 h6 t h7
  have h10 : p 0 5 := Classical.byContradiction (fun t => c352 h t h1 h4 h8 h0)
  have h11 : ¬ p 1 3 := fun t => c37 h h10 _x2 _x7 t _x17
  have h12 : ¬ p 1 6 := fun t => c139 h h10 _x2 h6 t _x10
  exact c184 h h1 h2 h11 h12 h9
theorem c2516 (_x6 : ¬ p 0 6) (_x16 : ¬ p 3 4) (_x12 : ¬ p 2 3) (_x2 : p 0 2) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 5 := fun t => c2515 h t _x2 _x17 _x7
  have h2 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h3 : p 1 3 := Classical.byContradiction (fun t => c1078 h _x6 h2 _x16 t h1 h0)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c1198 h _x6 h2 _x16 _x12 t h0)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c230 h _x6 h2 t h1 h0)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c288 h _x6 h2 _x16 _x12 t)
  have h7 : ¬ p 0 5 := fun t => c37 h t _x2 _x7 h3 _x17
  have h8 : ¬ p 1 6 := fun t => c425 h t h3 _x17 h4 h6
  have h9 : ¬ p 4 6 := fun t => c1295 h h5 h3 _x17 h4 h6 t
  exact c236 h h7 h2 h9 h8 h1
theorem c2517 (_x5 : ¬ p 0 5) (_x6 : p 0 6) (_x16 : ¬ p 3 4) (_x12 : ¬ p 2 3) (_x2 : p 0 2) (_x4 : ¬ p 0 4) (_x17 : p 3 5) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 3 6 := Classical.byContradiction (fun t => c352 h _x5 _x4 _x16 t h0)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c264 h _x5 _x4 _x16 _x12 t)
  exact c293 h _x6 _x2 h2 _x17 h1
theorem c2518 (_x15 : p 2 6) (_x20 : p 4 6) (_x5 : p 0 5) (_x16 : ¬ p 3 4) (_x10 : ¬ p 1 5) (_x2 : p 0 2) (_x4 : ¬ p 0 4) (_x17 : p 3 5) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 3 6 := fun t => c297 h _x5 _x2 _x15 t _x17
  have h2 : p 1 4 := Classical.byContradiction (fun t => c472 h _x10 t _x16 h1 h0)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c1018 h _x4 t _x10 h0 h1 _x16)
  exact c103 h _x2 h3 h2 _x20 _x15
theorem c2519 (_x16 : ¬ p 3 4) (_x12 : ¬ p 2 3) (_x2 : p 0 2) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 5 := fun t => c2515 h t _x2 _x17 _x7
  have h2 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h3 : p 0 6 := Classical.byContradiction (fun t => c2516 h t _x16 _x12 _x2 _x17 _x7)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c2517 h t h3 _x16 _x12 _x2 h2 _x17)
  have h5 : ¬ p 1 3 := fun t => c37 h h4 _x2 _x7 t _x17
  have h6 : p 4 6 := Classical.byContradiction (fun t => c460 h h1 h5 _x16 t h0)
  have h7 : ¬ p 2 6 := fun t => c2518 h t h6 h4 _x16 h1 _x2 h2 _x17
  exact c424 h h1 h5 _x12 h7 h0
theorem c2520 (_x5 : p 0 5) (_x6 : p 0 6) (_x12 : ¬ p 2 3) (_x2 : p 0 2) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2519 h t _x12 _x2 _x17 _x7)
  have h2 : ¬ p 1 5 := fun t => c2515 h t _x2 _x17 _x7
  have h3 : ¬ p 4 6 := fun t => c357 h _x6 _x5 _x17 h1 t
  have h4 : ¬ p 1 3 := fun t => c37 h _x5 _x2 _x7 t _x17
  have h5 : ¬ p 2 4 := fun t => c245 h _x5 _x2 t h1 _x17
  exact c1276 h h2 h4 _x12 h5 h3 h0
theorem c2521 (_x8 : ¬ p 1 3) (_x20 : ¬ p 4 6) (_x5 : ¬ p 0 5) (_x12 : ¬ p 2 3) (_x10 : ¬ p 1 5) (_x4 : ¬ p 0 4) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 0 1 := Classical.byContradiction (fun t => c224 h _x4 t _x10 h0 _x20)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c2012 h _x5 _x4 _x20 t _x12 _x8 _x10)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c1092 h _x5 _x4 _x20 t _x8 _x10)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c1040 h _x4 t _x8 _x10 h0 _x20)
  exact c51 h h4 h1 _x7 h2 h3
theorem c2522 (_x20 : ¬ p 4 6) (_x5 : ¬ p 0 5) (_x6 : p 0 6) (_x16 : p 3 4) (_x12 : ¬ p 2 3) (_x10 : ¬ p 1 5) (_x2 : p 0 2) (_x4 : ¬ p 0 4) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 0 1 := Classical.byContradiction (fun t => c224 h _x4 t _x10 h0 _x20)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c2521 h t _x20 _x5 _x12 _x10 _x4 _x7)
  have h3 : ¬ p 3 6 := fun t => c61 h _x6 _x2 _x7 h2 t
  have h4 : ¬ p 2 4 := fun t => c7 h _x2 h1 h2 _x16 t
  exact c1192 h _x5 _x4 h4 _x12 h3 h0
theorem c2523 (_x6 : p 0 6) (_x12 : ¬ p 2 3) (_x2 : p 0 2) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c2519 h t _x12 _x2 _x17 _x7)
  have h1 : ¬ p 1 5 := fun t => c2515 h t _x2 _x17 _x7
  have h2 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h3 : ¬ p 0 5 := fun t => c2520 h t _x6 _x12 _x2 _x17 _x7
  have h4 : p 4 6 := Classical.byContradiction (fun t => c2522 h t h3 _x6 h0 _x12 h1 _x2 h2 _x7)
  have h5 : ¬ p 1 4 := fun t => c109 h _x6 _x2 _x7 t h4
  have h6 : ¬ p 2 5 := fun t => c1129 h _x6 _x2 t _x17 h0 h4
  have h7 : ¬ p 1 3 := fun t => c673 h _x6 _x2 _x7 t h0 h4
  exact c616 h h3 h2 h5 h7 _x12 h6
theorem c2524 (_x12 : ¬ p 2 3) (_x2 : p 0 2) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 5 := fun t => c2515 h t _x2 _x17 _x7
  have h2 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h3 : p 3 4 := Classical.byContradiction (fun t => c2519 h t _x12 _x2 _x17 _x7)
  have h4 : ¬ p 0 6 := fun t => c2523 h t _x12 _x2 _x17 _x7
  have h5 : p 1 4 := Classical.byContradiction (fun t => c230 h h4 h2 t h1 h0)
  have h6 : ¬ p 0 3 := fun t => c15 h t _x2 _x7 h5 h3
  have h7 : ¬ p 2 5 := fun t => c369 h h5 _x7 t _x17 h3
  exact c302 h h4 h6 _x12 h7 h0
theorem c2525 (_x16 : p 3 4) (_x11 : p 1 6) (_x9 : p 1 4) (_x12 : p 2 3) (_x10 : ¬ p 1 5) (_x2 : p 0 2) (_x4 : ¬ p 0 4) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 1 := fun t => c11 h _x2 t _x9 _x16 _x12
  have h2 : ¬ p 4 6 := fun t => c385 h _x11 _x7 _x12 _x16 t
  exact c224 h _x4 h1 _x10 h0 h2
theorem c2526 (_x6 : ¬ p 0 6) (_x2 : p 0 2) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2524 h t _x2 _x17 _x7)
  have h2 : ¬ p 1 5 := fun t => c2515 h t _x2 _x17 _x7
  have h3 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h4 : p 1 4 := Classical.byContradiction (fun t => c230 h _x6 h3 t h2 h0)
  have h5 : ¬ p 4 5 := fun t => c363 h h4 _x7 h1 _x17 t
  have h6 : p 1 6 := Classical.byContradiction (fun t => c234 h _x6 h3 h5 h2 t)
  have h7 : ¬ p 3 4 := fun t => c2525 h t h6 h4 h1 h2 _x2 h3 _x7
  have h8 : p 1 3 := Classical.byContradiction (fun t => c1078 h _x6 h3 h7 t h2 h0)
  have h9 : p 0 3 := Classical.byContradiction (fun t => c338 h _x6 t h7 h5 h0)
  have h10 : ¬ p 0 5 := fun t => c37 h t _x2 _x7 h8 _x17
  have h11 : ¬ p 3 6 := fun t => c63 h h9 _x2 _x7 h6 t
  exact c352 h h10 h3 h7 h11 h0
theorem c2527 (_x8 : p 1 3) (_x16 : ¬ p 3 4) (_x2 : p 0 2) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c2526 h t _x2 _x17 _x7)
  have h2 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h3 : ¬ p 0 5 := fun t => c37 h t _x2 _x7 _x8 _x17
  have h4 : ¬ p 3 6 := fun t => c61 h h1 _x2 _x7 _x8 t
  exact c352 h h3 h2 _x16 h4 h0
theorem c2528 (_x16 : ¬ p 3 4) (_x2 : p 0 2) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c2526 h t _x2 _x17 _x7)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c2524 h t _x2 _x17 _x7)
  have h3 : ¬ p 1 5 := fun t => c2515 h t _x2 _x17 _x7
  have h4 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h5 : ¬ p 1 3 := fun t => c2527 h t _x16 _x2 _x17 _x7
  have h6 : p 4 6 := Classical.byContradiction (fun t => c460 h h3 h5 _x16 t h0)
  have h7 : ¬ p 4 5 := fun t => c1109 h h1 _x2 h2 _x17 t h6
  have h8 : ¬ p 0 3 := fun t => c2499 h t h1 h6 h5 _x16 h2 _x17 _x7
  exact c160 h h4 h8 h5 h3 h7
theorem c2529 (_x2 : p 0 2) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h2 : ¬ p 1 5 := fun t => c2515 h t _x2 _x17 _x7
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2524 h t _x2 _x17 _x7)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c2526 h t _x2 _x17 _x7)
  have h5 : p 3 4 := Classical.byContradiction (fun t => c2528 h t _x2 _x17 _x7)
  have h6 : ¬ p 4 6 := fun t => c265 h h4 _x2 h3 h5 t
  have h7 : p 0 1 := Classical.byContradiction (fun t => c224 h h1 t h2 h0 h6)
  have h8 : ¬ p 3 6 := fun t => c49 h h4 h7 _x7 h3 t
  have h9 : ¬ p 0 5 := fun t => c25 h t h7 _x7 h3 _x17
  have h10 : p 1 3 := Classical.byContradiction (fun t => c1092 h h9 h1 h6 h8 t h2)
  have h11 : p 1 6 := Classical.byContradiction (fun t => c236 h h9 h1 h6 t h2)
  exact c65 h h4 _x2 h3 h10 h11
theorem c2530 (_x20 : ¬ p 4 6) (_x8 : p 1 3) (_x16 : p 3 4) (_x10 : ¬ p 1 5) (_x6 : p 0 6) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 2 := fun t => c2529 h t _x17 _x7
  have h2 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h3 : p 0 1 := Classical.byContradiction (fun t => c224 h h2 t _x10 h0 _x20)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c320 h h2 h1 t h0 _x20)
  have h5 : ¬ p 4 5 := fun t => c371 h _x8 _x7 h4 t _x16
  have h6 : ¬ p 2 6 := fun t => c761 h _x6 h3 _x8 _x17 h4 t
  exact c324 h h2 h1 h6 h0 h5
theorem c2531 (_x8 : p 1 3) (_x16 : p 3 4) (_x10 : ¬ p 1 5) (_x6 : p 0 6) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 2 := fun t => c2529 h t _x17 _x7
  have h2 : p 4 6 := Classical.byContradiction (fun t => c2530 h t _x8 _x16 _x10 _x6 _x17 _x7)
  have h3 : ¬ p 0 1 := fun t => c169 h _x6 t _x8 _x16 h2
  have h4 : ¬ p 2 6 := fun t => c395 h _x8 _x7 t h2 _x16
  exact c128 h h1 h3 _x10 h0 h4
theorem c2532 (_x20 : p 4 6) (_x16 : p 3 4) (_x10 : ¬ p 1 5) (_x6 : p 0 6) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 3 := fun t => c2531 h t _x16 _x10 _x6 _x17 _x7
  have h2 : ¬ p 0 2 := fun t => c2529 h t _x17 _x7
  have h3 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h4 : ¬ p 0 5 := fun t => c357 h _x6 t _x17 _x16 _x20
  have h5 : p 2 3 := Classical.byContradiction (fun t => c42 h h4 h2 t h1 _x10)
  have h6 : ¬ p 0 1 := fun t => c625 h _x6 t _x7 h5 _x16 _x20
  have h7 : ¬ p 1 6 := fun t => c385 h t _x7 h5 _x16 _x20
  have h8 : p 2 6 := Classical.byContradiction (fun t => c128 h h2 h6 _x10 h0 t)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c228 h h3 h6 h7 h0 t)
  exact c485 h h8 h5 _x17 h9 _x20
theorem c2533 (_x16 : p 3 4) (_x10 : ¬ p 1 5) (_x6 : p 0 6) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 2 := fun t => c2529 h t _x17 _x7
  have h2 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h3 : ¬ p 1 3 := fun t => c2531 h t _x16 _x10 _x6 _x17 _x7
  have h4 : ¬ p 4 6 := fun t => c2532 h t _x16 _x10 _x6 _x17 _x7
  have h5 : p 0 1 := Classical.byContradiction (fun t => c224 h h2 t _x10 h0 h4)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c320 h h2 h1 t h0 h4)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c1040 h h2 t h3 _x10 h0 h4)
  exact c27 h h7 h5 _x7 h6 _x17
theorem c2534 (_x8 : ¬ p 1 3) (_x10 : ¬ p 1 5) (_x6 : p 0 6) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 3 4 := fun t => c2533 h t _x10 _x6 _x17 _x7
  have h2 : ¬ p 0 2 := fun t => c2529 h t _x17 _x7
  have h3 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h4 : p 2 5 := Classical.byContradiction (fun t => c582 h h3 h2 t _x10 _x8 h1)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c460 h _x10 _x8 h1 t h0)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c168 h t h3 h1 _x8 _x10)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c1770 h h3 h2 t h0 _x10 _x8 h1)
  have h8 : ¬ p 2 4 := fun t => c333 h _x6 h6 h4 t h5
  have h9 : ¬ p 1 4 := fun t => c977 h _x6 h6 h4 _x7 t h5
  have h10 : ¬ p 0 3 := fun t => c305 h _x6 t _x17 h4 h7
  exact c20 h h10 h2 h8 h9 _x8
theorem c2535 (_x15 : p 2 6) (_x3 : ¬ p 0 3) (_x14 : p 2 5) (_x20 : p 4 6) (_x10 : ¬ p 1 5) (_x6 : p 0 6) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c2534 h t _x10 _x6 _x17 _x7)
  have h2 : ¬ p 3 4 := fun t => c2533 h t _x10 _x6 _x17 _x7
  have h3 : ¬ p 1 6 := fun t => c425 h t h1 _x17 _x14 _x15
  have h4 : ¬ p 0 1 := fun t => c761 h _x6 t h1 _x17 _x14 _x15
  have h5 : ¬ p 4 5 := fun t => c1267 h h1 _x7 _x15 _x20 t _x17
  exact c1032 h _x3 h4 h3 h0 h5 h2
theorem c2536 (_x3 : ¬ p 0 3) (_x14 : p 2 5) (_x20 : p 4 6) (_x10 : ¬ p 1 5) (_x6 : p 0 6) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 3 4 := fun t => c2533 h t _x10 _x6 _x17 _x7
  have h2 : ¬ p 0 2 := fun t => c2529 h t _x17 _x7
  have h3 : ¬ p 2 6 := fun t => c2535 h t _x3 _x14 _x20 _x10 _x6 _x17 _x7
  have h4 : p 0 1 := Classical.byContradiction (fun t => c128 h h2 t _x10 h0 h3)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c1152 h _x3 h2 h3 h0 t h1)
  exact c869 h _x6 h4 _x7 _x14 h5 _x20
theorem c2537 (_x3 : p 0 3) (_x20 : p 4 6) (_x10 : ¬ p 1 5) (_x6 : p 0 6) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c2534 h t _x10 _x6 _x17 _x7)
  have h2 : ¬ p 0 2 := fun t => c2529 h t _x17 _x7
  have h3 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h4 : ¬ p 1 4 := fun t => c181 h _x6 _x3 h1 t _x20
  have h5 : ¬ p 2 6 := fun t => c69 h _x6 _x3 h1 _x7 t
  exact c948 h h3 h2 h5 h0 _x10 h4
theorem c2538 (_x20 : p 4 6) (_x10 : ¬ p 1 5) (_x6 : p 0 6) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c2534 h t _x10 _x6 _x17 _x7)
  have h2 : ¬ p 3 4 := fun t => c2533 h t _x10 _x6 _x17 _x7
  have h3 : ¬ p 0 2 := fun t => c2529 h t _x17 _x7
  have h4 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h5 : ¬ p 0 3 := fun t => c2537 h t _x20 _x10 _x6 _x17 _x7
  have h6 : ¬ p 2 5 := fun t => c2536 h h5 t _x20 _x10 _x6 _x17 _x7
  have h7 : p 3 6 := Classical.byContradiction (fun t => c1138 h h4 h3 h6 h0 t h2)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c252 h h5 h3 h6 t h2)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c92 h h4 h3 h6 _x10 t)
  have h10 : ¬ p 2 4 := fun t => c391 h h1 _x7 t _x20 h7
  have h11 : ¬ p 1 6 := fun t => c473 h t h9 h8 _x17 h7
  have h12 : ¬ p 2 6 := fun t => c1267 h h1 _x7 t _x20 h8 _x17
  have h13 : ¬ p 0 5 := fun t => c1097 h _x6 t _x17 h1 h9 _x20
  exact c964 h h13 h4 h10 h12 h11 _x10
theorem c2539 (_x10 : ¬ p 1 5) (_x6 : p 0 6) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 2 := fun t => c2529 h t _x17 _x7
  have h2 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h3 : ¬ p 3 4 := fun t => c2533 h t _x10 _x6 _x17 _x7
  have h4 : p 1 3 := Classical.byContradiction (fun t => c2534 h t _x10 _x6 _x17 _x7)
  have h5 : ¬ p 4 6 := fun t => c2538 h t _x10 _x6 _x17 _x7
  have h6 : p 0 1 := Classical.byContradiction (fun t => c224 h h2 t _x10 h0 h5)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c320 h h2 h1 t h0 h5)
  have h8 : ¬ p 3 6 := fun t => c749 h _x6 h6 _x7 h7 _x17 t
  have h9 : ¬ p 2 6 := fun t => c761 h _x6 h6 h4 _x17 h7 t
  exact c274 h h2 h1 h9 h8 h3
theorem c2540 (_x8 : p 1 3) (_x15 : ¬ p 2 6) (_x14 : p 2 5) (_x6 : p 0 6) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h2 : ¬ p 0 2 := fun t => c2529 h t _x17 _x7
  have h3 : p 4 5 := Classical.byContradiction (fun t => c324 h h1 h2 _x15 h0 t)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c2539 h t _x6 _x17 _x7)
  have h5 : ¬ p 2 4 := fun t => c367 h _x8 _x7 t h3 _x17
  have h6 : ¬ p 3 4 := fun t => c371 h _x8 _x7 _x14 h3 t
  have h7 : p 0 5 := Classical.byContradiction (fun t => c328 h t h1 h5 _x15 h0)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c274 h h1 h2 _x15 t h6)
  exact c213 h _x6 h7 h4 _x8 h8
theorem c2541 (_x16 : ¬ p 3 4) (_x8 : ¬ p 1 3) (_x15 : ¬ p 2 6) (_x20 : ¬ p 4 6) (_x10 : p 1 5) (_x6 : p 0 6) (_x2 : ¬ p 0 2) (_x4 : ¬ p 0 4) (_x17 : p 3 5) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c276 h t _x2 _x15 _x20 _x16)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c702 h _x4 _x2 _x15 t _x8 _x16)
  exact c209 h _x6 h0 _x17 _x10 h1
theorem c2542 (_x15 : ¬ p 2 6) (_x20 : ¬ p 4 6) (_x6 : p 0 6) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h2 : ¬ p 0 2 := fun t => c2529 h t _x17 _x7
  have h3 : p 2 5 := Classical.byContradiction (fun t => c320 h h1 h2 t h0 _x20)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c2539 h t _x6 _x17 _x7)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c324 h h1 h2 _x15 h0 t)
  have h6 : ¬ p 1 3 := fun t => c2540 h t _x15 h3 _x6 _x17 _x7
  have h7 : p 3 4 := Classical.byContradiction (fun t => c2541 h t h6 _x15 _x20 h4 _x6 h2 h1 _x17)
  have h8 : ¬ p 2 3 := fun t => c361 h h4 _x7 t h7 h5
  have h9 : ¬ p 1 4 := fun t => c369 h t _x7 h3 _x17 h7
  exact c18 h h1 h2 h8 h6 h9
theorem c2543 (_x20 : ¬ p 4 6) (_x6 : p 0 6) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2539 h t _x6 _x17 _x7)
  have h2 : ¬ p 0 2 := fun t => c2529 h t _x17 _x7
  have h3 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h4 : p 2 5 := Classical.byContradiction (fun t => c320 h h3 h2 t h0 _x20)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c2542 h t _x20 _x6 _x17 _x7)
  have h6 : ¬ p 3 6 := fun t => c417 h h1 _x7 h5 t _x17
  have h7 : ¬ p 0 3 := fun t => c845 h _x6 t _x17 h1 _x7 h5
  have h8 : ¬ p 0 1 := fun t => c125 h _x6 t h1 h4 h5
  have h9 : p 2 3 := Classical.byContradiction (fun t => c268 h h3 h2 t h6 _x20)
  have h10 : p 4 5 := Classical.byContradiction (fun t => c348 h h3 h7 h6 h0 t)
  have h11 : p 1 3 := Classical.byContradiction (fun t => c172 h h3 h8 t h6 _x20)
  have h12 : p 1 4 := Classical.byContradiction (fun t => c176 h h7 h8 t _x20 h6)
  exact c375 h h12 h11 h9 h4 h10
theorem c2544 (_x15 : p 2 6) (_x6 : p 0 6) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c2543 h t _x6 _x17 _x7)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c2539 h t _x6 _x17 _x7)
  have h3 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h4 : ¬ p 3 6 := fun t => c417 h h2 _x7 _x15 t _x17
  have h5 : ¬ p 0 3 := fun t => c845 h _x6 t _x17 h2 _x7 _x15
  have h6 : ¬ p 4 5 := fun t => c441 h h2 _x7 _x15 h1 t
  exact c348 h h3 h5 h4 h0 h6
theorem c2545 (_x14 : p 2 5) (_x6 : p 0 6) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c2543 h t _x6 _x17 _x7)
  have h2 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h3 : ¬ p 0 2 := fun t => c2529 h t _x17 _x7
  have h4 : ¬ p 2 6 := fun t => c2544 h t _x6 _x17 _x7
  have h5 : p 4 5 := Classical.byContradiction (fun t => c324 h h2 h3 h4 h0 t)
  have h6 : ¬ p 0 3 := fun t => c341 h _x6 t _x17 h5 h1
  have h7 : ¬ p 1 3 := fun t => c2540 h t h4 _x14 _x6 _x17 _x7
  have h8 : ¬ p 1 6 := fun t => c437 h t _x7 _x14 h5 h1
  exact c68 h h6 h3 h4 h8 h7
theorem c2546 (_x6 : p 0 6) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 2 := fun t => c2529 h t _x17 _x7
  have h2 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h3 : p 1 5 := Classical.byContradiction (fun t => c2539 h t _x6 _x17 _x7)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c2543 h t _x6 _x17 _x7)
  have h5 : ¬ p 2 6 := fun t => c2544 h t _x6 _x17 _x7
  have h6 : p 4 5 := Classical.byContradiction (fun t => c324 h h2 h1 h5 h0 t)
  have h7 : ¬ p 0 3 := fun t => c341 h _x6 t _x17 h6 h4
  have h8 : ¬ p 0 1 := fun t => c221 h _x6 t h3 h6 h4
  have h9 : ¬ p 2 5 := fun t => c2545 h t _x6 _x17 _x7
  have h10 : p 1 6 := Classical.byContradiction (fun t => c132 h h1 h8 t h0 h9)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c296 h h7 h1 h9 h0 t)
  have h12 : ¬ p 3 4 := fun t => c477 h h10 h3 _x17 t h4
  have h13 : ¬ p 2 3 := fun t => c1229 h h10 _x7 t _x17 h6 h4
  have h14 : ¬ p 1 4 := fun t => c473 h h10 t h6 _x17 h11
  exact c12 h h1 h8 h14 h12 h13
theorem c2547 (_x14 : ¬ p 2 5) (_x3 : ¬ p 0 3) (_x19 : p 4 5) (_x20 : p 4 6) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 6 := fun t => c2546 h t _x17 _x7
  have h2 : ¬ p 0 2 := fun t => c2529 h t _x17 _x7
  have h3 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h4 : p 2 4 := Classical.byContradiction (fun t => c326 h h1 h3 t _x14 h0)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c302 h h1 _x3 t _x14 h0)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c296 h _x3 h2 _x14 h0 t)
  have h7 : ¬ p 1 3 := fun t => c367 h t _x7 h4 _x19 _x17
  have h8 : ¬ p 1 5 := fun t => c1233 h t _x7 h5 h6 _x20 _x19
  exact c206 h h1 _x3 h7 h8 h0
theorem c2548 (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 6) (_x20 : p 4 6) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h2 : ¬ p 0 2 := fun t => c2529 h t _x17 _x7
  have h3 : p 4 5 := Classical.byContradiction (fun t => c324 h h1 h2 _x15 h0 t)
  have h4 : ¬ p 0 6 := fun t => c2546 h t _x17 _x7
  have h5 : p 2 5 := Classical.byContradiction (fun t => c2547 h t _x3 h3 _x20 _x17 _x7)
  have h6 : ¬ p 1 6 := fun t => c437 h t _x7 h5 h3 _x20
  have h7 : p 1 3 := Classical.byContradiction (fun t => c68 h _x3 h2 _x15 h6 t)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c116 h h1 h2 _x15 h6 t)
  have h9 : ¬ p 2 4 := fun t => c367 h h7 _x7 t h3 _x17
  have h10 : ¬ p 3 6 := fun t => c1255 h h7 _x7 h5 h3 _x20 t
  have h11 : ¬ p 2 3 := fun t => c363 h h8 _x7 t _x17 h3
  exact c286 h h4 h1 h9 h11 h10
theorem c2549 (_x14 : p 2 5) (_x15 : ¬ p 2 6) (_x20 : p 4 6) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h2 : ¬ p 0 2 := fun t => c2529 h t _x17 _x7
  have h3 : p 4 5 := Classical.byContradiction (fun t => c324 h h1 h2 _x15 h0 t)
  have h4 : ¬ p 0 6 := fun t => c2546 h t _x17 _x7
  have h5 : ¬ p 1 6 := fun t => c437 h t _x7 _x14 h3 _x20
  have h6 : p 1 4 := Classical.byContradiction (fun t => c116 h h1 h2 _x15 h5 t)
  have h7 : ¬ p 2 3 := fun t => c363 h h6 _x7 t _x17 h3
  have h8 : ¬ p 3 4 := fun t => c369 h h6 _x7 _x14 _x17 t
  exact c288 h h4 h1 h8 h7 _x15
theorem c2550 (_x15 : ¬ p 2 6) (_x20 : p 4 6) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 6 := fun t => c2546 h t _x17 _x7
  have h2 : ¬ p 0 2 := fun t => c2529 h t _x17 _x7
  have h3 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h4 : p 4 5 := Classical.byContradiction (fun t => c324 h h3 h2 _x15 h0 t)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c2548 h t _x15 _x20 _x17 _x7)
  have h6 : ¬ p 2 5 := fun t => c2549 h t _x15 _x20 _x17 _x7
  have h7 : p 2 4 := Classical.byContradiction (fun t => c326 h h1 h3 t h6 h0)
  have h8 : ¬ p 1 3 := fun t => c367 h t _x7 h7 h4 _x17
  have h9 : ¬ p 0 1 := fun t => c511 h h5 t _x7 h7 h4 _x17
  have h10 : p 2 3 := Classical.byContradiction (fun t => c54 h h1 h9 h8 t _x15)
  have h11 : p 1 6 := Classical.byContradiction (fun t => c132 h h2 h9 t h0 h6)
  exact c1229 h h11 _x7 h10 _x17 h4 _x20
theorem c2551 (_x19 : p 4 5) (_x20 : p 4 6) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c2550 h t _x20 _x17 _x7)
  have h2 : ¬ p 0 6 := fun t => c2546 h t _x17 _x7
  have h3 : ¬ p 0 2 := fun t => c2529 h t _x17 _x7
  have h4 : ¬ p 1 3 := fun t => c1267 h t _x7 h1 _x20 _x19 _x17
  have h5 : ¬ p 1 5 := fun t => c441 h t _x7 h1 _x20 _x19
  have h6 : ¬ p 2 3 := fun t => c485 h h1 t _x17 _x19 _x20
  exact c806 h h2 h3 h6 h4 h5 h0
theorem c2552 (_x12 : ¬ p 2 3) (_x20 : p 4 6) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 6 := fun t => c2546 h t _x17 _x7
  have h2 : ¬ p 0 2 := fun t => c2529 h t _x17 _x7
  have h3 : ¬ p 4 5 := fun t => c2551 h t _x20 _x17 _x7
  have h4 : p 2 4 := Classical.byContradiction (fun t => c314 h h1 h2 t h3 h0)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c2550 h t _x20 _x17 _x7)
  have h6 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h7 : p 3 6 := Classical.byContradiction (fun t => c1116 h h6 h2 _x12 t h0 h3)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c1106 h h1 h2 _x12 t h3 h0)
  have h9 : ¬ p 1 5 := fun t => c417 h t _x7 h5 h7 _x17
  have h10 : ¬ p 1 3 := fun t => c391 h t _x7 h4 _x20 h7
  exact c2469 h h9 h10 h8 h3 h2 _x12 _x17
theorem c2553 (_x10 : ¬ p 1 5) (_x8 : ¬ p 1 3) (_x20 : p 4 6) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2552 h t _x20 _x17 _x7)
  have h2 : ¬ p 4 5 := fun t => c2551 h t _x20 _x17 _x7
  have h3 : ¬ p 0 6 := fun t => c2546 h t _x17 _x7
  have h4 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h5 : p 1 4 := Classical.byContradiction (fun t => c230 h h3 h4 t _x10 h0)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c1086 h h3 h4 h2 _x10 _x8 t)
  exact c387 h h5 _x7 h1 h6 _x20
theorem c2554 (_x8 : ¬ p 1 3) (_x20 : p 4 6) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2552 h t _x20 _x17 _x7)
  have h2 : ¬ p 0 6 := fun t => c2546 h t _x17 _x7
  have h3 : ¬ p 0 2 := fun t => c2529 h t _x17 _x7
  have h4 : ¬ p 4 5 := fun t => c2551 h t _x20 _x17 _x7
  have h5 : p 2 4 := Classical.byContradiction (fun t => c314 h h2 h3 t h4 h0)
  have h6 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h7 : p 1 5 := Classical.byContradiction (fun t => c2553 h t _x8 _x20 _x17 _x7)
  have h8 : ¬ p 3 4 := fun t => c365 h h7 _x7 h5 t _x17
  have h9 : ¬ p 1 6 := fun t => c1337 h t h7 _x17 h1 h5 _x20
  exact c192 h h2 h6 h8 _x8 h9
theorem c2555 (_x20 : p 4 6) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 6 := fun t => c2546 h t _x17 _x7
  have h2 : ¬ p 0 2 := fun t => c2529 h t _x17 _x7
  have h3 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h4 : p 2 6 := Classical.byContradiction (fun t => c2550 h t _x20 _x17 _x7)
  have h5 : ¬ p 4 5 := fun t => c2551 h t _x20 _x17 _x7
  have h6 : p 2 4 := Classical.byContradiction (fun t => c314 h h1 h2 t h5 h0)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c2554 h t _x20 _x17 _x7)
  have h8 : ¬ p 3 4 := fun t => c395 h h7 _x7 h4 _x20 t
  have h9 : ¬ p 3 6 := fun t => c391 h h7 _x7 h6 _x20 t
  have h10 : p 0 5 := Classical.byContradiction (fun t => c352 h t h3 h8 h9 h0)
  have h11 : p 0 3 := Classical.byContradiction (fun t => c338 h h1 t h8 h5 h0)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c1134 h h1 h2 t h5 h8 h9)
  exact c45 h h10 h11 h7 _x7 h12
theorem c2556 (_x13 : p 2 4) (_x8 : p 1 3) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h2 : ¬ p 0 2 := fun t => c2529 h t _x17 _x7
  have h3 : ¬ p 4 6 := fun t => c2555 h t _x17 _x7
  have h4 : p 2 5 := Classical.byContradiction (fun t => c320 h h1 h2 t h0 h3)
  have h5 : ¬ p 0 6 := fun t => c2546 h t _x17 _x7
  have h6 : ¬ p 4 5 := fun t => c367 h _x8 _x7 _x13 t _x17
  have h7 : ¬ p 1 4 := fun t => c379 h t _x8 _x17 h4 _x13
  have h8 : p 0 1 := Classical.byContradiction (fun t => c218 h h5 t h7 h6 h0)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c230 h h5 h1 h7 t h0)
  have h10 : ¬ p 0 3 := fun t => c27 h t h8 _x7 h4 _x17
  have h11 : ¬ p 3 4 := fun t => c365 h h9 _x7 _x13 t _x17
  exact c338 h h5 h10 h11 h6 h0
theorem c2557 (_x8 : p 1 3) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h2 : ¬ p 0 2 := fun t => c2529 h t _x17 _x7
  have h3 : ¬ p 4 6 := fun t => c2555 h t _x17 _x7
  have h4 : p 2 5 := Classical.byContradiction (fun t => c320 h h1 h2 t h0 h3)
  have h5 : ¬ p 0 6 := fun t => c2546 h t _x17 _x7
  have h6 : ¬ p 2 4 := fun t => c2556 h t _x8 _x17 _x7
  have h7 : p 4 5 := Classical.byContradiction (fun t => c314 h h5 h2 h6 t h0)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c316 h t h2 h6 h3 h0)
  have h9 : ¬ p 3 4 := fun t => c371 h _x8 _x7 h4 h7 t
  have h10 : ¬ p 0 3 := fun t => c45 h h8 t _x8 _x7 h4
  have h11 : p 2 3 := Classical.byContradiction (fun t => c266 h h5 h2 t h9 h3)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c270 h h5 h2 h6 h9 t)
  have h13 : p 2 6 := Classical.byContradiction (fun t => c276 h h10 h2 t h3 h9)
  have h14 : ¬ p 1 4 := fun t => c375 h t _x8 h11 h4 h7
  have h15 : ¬ p 1 5 := fun t => c417 h t _x7 h13 h12 _x17
  exact c926 h h5 h2 h6 h14 h15 h0
theorem c2558 (_x16 : ¬ p 3 4) (_x13 : ¬ p 2 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 4 6 := fun t => c2555 h t _x17 _x7
  have h2 : ¬ p 0 2 := fun t => c2529 h t _x17 _x7
  have h3 : p 0 5 := Classical.byContradiction (fun t => c316 h t h2 _x13 h1 h0)
  have h4 : ¬ p 1 3 := fun t => c2557 h t _x17 _x7
  have h5 : ¬ p 0 6 := fun t => c2546 h t _x17 _x7
  have h6 : p 0 1 := Classical.byContradiction (fun t => c8 h h2 t h4 _x16 _x13)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c266 h h5 h2 t _x16 h1)
  exact c25 h h3 h6 _x7 h7 _x17
theorem c2559 (_x13 : ¬ p 2 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 3 := fun t => c2557 h t _x17 _x7
  have h2 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h3 : ¬ p 0 2 := fun t => c2529 h t _x17 _x7
  have h4 : ¬ p 4 6 := fun t => c2555 h t _x17 _x7
  have h5 : p 2 5 := Classical.byContradiction (fun t => c320 h h2 h3 t h0 h4)
  have h6 : ¬ p 0 6 := fun t => c2546 h t _x17 _x7
  have h7 : p 0 5 := Classical.byContradiction (fun t => c316 h t h3 _x13 h4 h0)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c2558 h t _x13 _x17 _x7)
  have h9 : ¬ p 1 4 := fun t => c369 h t _x7 h5 _x17 h8
  have h10 : p 2 3 := Classical.byContradiction (fun t => c686 h h6 h3 t h1 h9 h4)
  have h11 : p 0 3 := Classical.byContradiction (fun t => c20 h t h3 _x13 h9 h1)
  have h12 : p 1 5 := Classical.byContradiction (fun t => c926 h h6 h3 _x13 h9 t h0)
  exact c47 h h7 h11 h10 _x7 h12
theorem c2560 (_x16 : p 3 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 2 4 := Classical.byContradiction (fun t => c2559 h t _x17 _x7)
  have h2 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h3 : ¬ p 0 2 := fun t => c2529 h t _x17 _x7
  have h4 : ¬ p 4 6 := fun t => c2555 h t _x17 _x7
  have h5 : p 2 5 := Classical.byContradiction (fun t => c320 h h2 h3 t h0 h4)
  have h6 : ¬ p 0 6 := fun t => c2546 h t _x17 _x7
  have h7 : ¬ p 1 5 := fun t => c365 h t _x7 h1 _x16 _x17
  have h8 : ¬ p 1 4 := fun t => c369 h t _x7 h5 _x17 _x16
  exact c230 h h6 h2 h8 h7 h0
theorem c2561 (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 4 := fun t => c2508 h t _x17 _x7
  have h2 : ¬ p 0 2 := fun t => c2529 h t _x17 _x7
  have h3 : ¬ p 0 6 := fun t => c2546 h t _x17 _x7
  have h4 : ¬ p 4 6 := fun t => c2555 h t _x17 _x7
  have h5 : p 2 5 := Classical.byContradiction (fun t => c320 h h1 h2 t h0 h4)
  have h6 : ¬ p 1 3 := fun t => c2557 h t _x17 _x7
  have h7 : p 2 4 := Classical.byContradiction (fun t => c2559 h t _x17 _x7)
  have h8 : ¬ p 3 4 := fun t => c2560 h t _x17 _x7
  have h9 : p 1 5 := Classical.byContradiction (fun t => c1078 h h3 h1 h8 h6 t h0)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c170 h h3 t h6 h8 h4)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c266 h h3 h2 t h8 h4)
  have h12 : p 1 6 := Classical.byContradiction (fun t => c192 h h3 h1 h8 h6 t)
  have h13 : ¬ p 1 4 := fun t => c381 h h9 t h7 h11 _x17
  have h14 : ¬ p 0 3 := fun t => c27 h t h10 _x7 h5 _x17
  have h15 : ¬ p 2 6 := fun t => c431 h h12 h9 _x17 h11 t
  exact c708 h h14 h2 h15 h4 h13 h6
theorem c2562 (_x10 : p 1 5) (_x14 : p 2 5) (_x16 : ¬ p 3 4) (_x13 : p 2 4) (_x6 : ¬ p 0 6) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h2 : p 0 4 := Classical.byContradiction (fun t => c350 h _x6 t _x16 h1 h0)
  have h3 : ¬ p 0 5 := fun t => c95 h t h2 _x13 _x7 _x10
  have h4 : ¬ p 0 1 := fun t => c81 h h2 t _x10 _x14 _x13
  have h5 : p 4 6 := Classical.byContradiction (fun t => c358 h _x6 h3 h1 _x16 t)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c150 h h3 h4 t _x16 h1)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c194 h _x6 h4 t h1 h0)
  have h8 : ¬ p 3 6 := fun t => c391 h h7 _x7 _x13 h5 t
  have h9 : ¬ p 0 2 := fun t => c91 h h2 t _x14 _x10 h6
  have h10 : ¬ p 2 6 := fun t => c451 h _x10 h6 h5 t _x14
  exact c298 h h3 h9 h10 h8 h1
theorem c2563 (_x3 : ¬ p 0 3) (_x20 : p 4 6) (_x10 : ¬ p 1 5) (_x14 : p 2 5) (_x16 : ¬ p 3 4) (_x6 : ¬ p 0 6) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h2 : p 1 6 := Classical.byContradiction (fun t => c210 h _x6 _x3 h1 _x10 t)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c338 h _x6 _x3 _x16 t h0)
  exact c437 h h2 _x7 _x14 h3 _x20
theorem c2564 (_x9 : p 1 4) (_x14 : p 2 5) (_x16 : ¬ p 3 4) (_x13 : p 2 4) (_x6 : ¬ p 0 6) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 5 := fun t => c2562 h t _x14 _x16 _x13 _x6 _x7
  have h2 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h3 : p 0 4 := Classical.byContradiction (fun t => c350 h _x6 t _x16 h2 h0)
  have h4 : ¬ p 0 5 := fun t => c93 h t h3 _x9 _x7 _x14
  have h5 : p 4 6 := Classical.byContradiction (fun t => c358 h _x6 h4 h2 _x16 t)
  have h6 : p 0 3 := Classical.byContradiction (fun t => c2563 h t h5 h1 _x14 _x16 _x6 _x7)
  have h7 : ¬ p 2 3 := fun t => c23 h h3 h6 t _x7 _x9
  have h8 : ¬ p 1 3 := fun t => c21 h h3 h6 t _x7 _x13
  have h9 : p 2 6 := Classical.byContradiction (fun t => c856 h _x6 h4 h1 h8 h7 t)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c290 h _x6 t h7 h2 h0)
  have h11 : p 1 6 := Classical.byContradiction (fun t => c216 h _x6 h4 h2 h8 t)
  exact c115 h h3 h10 h9 h11 _x9
theorem c2565 (_x14 : p 2 5) (_x16 : ¬ p 3 4) (_x13 : p 2 4) (_x6 : ¬ p 0 6) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h2 : p 0 4 := Classical.byContradiction (fun t => c350 h _x6 t _x16 h1 h0)
  have h3 : ¬ p 1 5 := fun t => c2562 h t _x14 _x16 _x13 _x6 _x7
  have h4 : ¬ p 1 4 := fun t => c2564 h t _x14 _x16 _x13 _x6 _x7
  have h5 : p 1 6 := Classical.byContradiction (fun t => c470 h t h4 _x16 h1 h0)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c472 h h3 h4 _x16 t h0)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c1046 h _x6 t _x16 h4 h3 h0)
  exact c729 h h2 h7 h6 h5 _x7 _x13
theorem c2566 (_x3 : p 0 3) (_x10 : ¬ p 1 5) (_x16 : ¬ p 3 4) (_x13 : p 2 4) (_x6 : ¬ p 0 6) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 2 5 := fun t => c2565 h t _x16 _x13 _x6 _x7
  have h2 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h3 : p 0 4 := Classical.byContradiction (fun t => c350 h _x6 t _x16 h2 h0)
  have h4 : ¬ p 1 3 := fun t => c21 h h3 _x3 t _x7 _x13
  have h5 : p 0 1 := Classical.byContradiction (fun t => c194 h _x6 t h4 h2 h0)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c460 h _x10 h4 _x16 t h0)
  have h7 : ¬ p 2 6 := fun t => c99 h h3 h5 _x7 t h6
  have h8 : ¬ p 3 6 := fun t => c631 h _x3 h5 _x7 _x13 h6 t
  exact c428 h _x10 h4 h8 h7 h1
theorem c2567 (_x10 : ¬ p 1 5) (_x16 : ¬ p 3 4) (_x13 : p 2 4) (_x6 : ¬ p 0 6) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 2 5 := fun t => c2565 h t _x16 _x13 _x6 _x7
  have h2 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h3 : p 0 4 := Classical.byContradiction (fun t => c350 h _x6 t _x16 h2 h0)
  have h4 : ¬ p 0 3 := fun t => c2566 h t _x10 _x16 _x13 _x6 _x7
  have h5 : p 1 6 := Classical.byContradiction (fun t => c210 h _x6 h4 h2 _x10 t)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c306 h _x6 h4 h2 h1 t)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c206 h _x6 h4 t _x10 h0)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c302 h _x6 h4 t h1 h0)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c1046 h _x6 h4 _x16 t _x10 h0)
  have h10 : ¬ p 0 2 := fun t => c115 h h3 t h6 h5 h9
  have h11 : ¬ p 4 6 := fun t => c399 h h9 h7 h8 h6 t
  exact c1130 h _x6 h10 h1 h2 _x16 h11
theorem c2568 (_x3 : ¬ p 0 3) (_x20 : p 4 6) (_x10 : p 1 5) (_x14 : ¬ p 2 5) (_x16 : ¬ p 3 4) (_x6 : ¬ p 0 6) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h2 : p 2 6 := Classical.byContradiction (fun t => c306 h _x6 _x3 h1 _x14 t)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c338 h _x6 _x3 _x16 t h0)
  exact c441 h _x10 _x7 h2 _x20 h3
theorem c2569 (_x16 : ¬ p 3 4) (_x13 : p 2 4) (_x6 : ¬ p 0 6) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h2 : p 0 4 := Classical.byContradiction (fun t => c350 h _x6 t _x16 h1 h0)
  have h3 : ¬ p 2 5 := fun t => c2565 h t _x16 _x13 _x6 _x7
  have h4 : p 1 5 := Classical.byContradiction (fun t => c2567 h t _x16 _x13 _x6 _x7)
  have h5 : ¬ p 0 5 := fun t => c95 h t h2 _x13 _x7 h4
  have h6 : p 4 6 := Classical.byContradiction (fun t => c358 h _x6 h5 h1 _x16 t)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c2568 h t h6 h4 h3 _x16 _x6 _x7)
  have h8 : ¬ p 1 3 := fun t => c21 h h2 h7 t _x7 _x13
  have h9 : p 0 1 := Classical.byContradiction (fun t => c194 h _x6 t h8 h1 h0)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c216 h _x6 h5 h1 h8 t)
  have h11 : ¬ p 2 6 := fun t => c99 h h2 h9 _x7 t h6
  have h12 : ¬ p 2 3 := fun t => c719 h h2 h7 t _x7 h10 h6
  exact c312 h _x6 h5 h1 h12 h11
theorem c2570 (_x15 : ¬ p 2 6) (_x4 : ¬ p 0 4) (_x8 : p 1 3) (_x5 : ¬ p 0 5) (_x10 : p 1 5) (_x14 : ¬ p 2 5) (_x13 : p 2 4) (_x6 : ¬ p 0 6) (_x17 : ¬ p 3 5) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c330 h _x6 _x4 t _x14 _x15)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c312 h _x6 _x5 _x17 t _x15)
  exact c373 h _x10 _x8 h1 _x13 h0
theorem c2571 (_x3 : p 0 3) (_x10 : p 1 5) (_x14 : ¬ p 2 5) (_x13 : p 2 4) (_x6 : ¬ p 0 6) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2569 h t _x13 _x6 _x7)
  have h2 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h3 : ¬ p 0 1 := fun t => c3 h _x3 t _x7 _x13 h1
  have h4 : ¬ p 0 5 := fun t => c607 h t _x3 h1 _x13 _x7 _x10
  have h5 : p 1 3 := Classical.byContradiction (fun t => c194 h _x6 h3 t h2 h0)
  have h6 : ¬ p 0 4 := fun t => c21 h t _x3 h5 _x7 _x13
  have h7 : p 2 6 := Classical.byContradiction (fun t => c2570 h t h6 h5 h4 _x10 _x14 _x13 _x6 h2)
  have h8 : ¬ p 4 6 := fun t => c395 h h5 _x7 h7 t h1
  have h9 : p 0 2 := Classical.byContradiction (fun t => c320 h h6 t _x14 h0 h8)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c220 h h4 h3 t h8 h0)
  exact c19 h _x3 h9 _x13 h10 h5
theorem c2572 (_x10 : p 1 5) (_x14 : ¬ p 2 5) (_x13 : p 2 4) (_x6 : ¬ p 0 6) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2569 h t _x13 _x6 _x7)
  have h2 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h3 : ¬ p 0 3 := fun t => c2571 h t _x10 _x14 _x13 _x6 _x7
  have h4 : p 2 6 := Classical.byContradiction (fun t => c306 h _x6 h3 h2 _x14 t)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c302 h _x6 h3 t _x14 h0)
  have h6 : ¬ p 4 5 := fun t => c361 h _x10 _x7 h5 h1 t
  have h7 : p 4 6 := Classical.byContradiction (fun t => c342 h _x6 h3 h2 h6 t)
  have h8 : ¬ p 1 3 := fun t => c395 h t _x7 h4 h7 h1
  have h9 : ¬ p 1 6 := fun t => c385 h t _x7 h5 h1 h7
  have h10 : p 0 1 := Classical.byContradiction (fun t => c194 h _x6 t h8 h2 h0)
  have h11 : p 0 4 := Classical.byContradiction (fun t => c1044 h t h3 h8 h9 h0 h6)
  exact c1 h h11 h10 _x7 h5 h1
theorem c2573 (_x3 : ¬ p 0 3) (_x10 : ¬ p 1 5) (_x14 : ¬ p 2 5) (_x16 : p 3 4) (_x13 : p 2 4) (_x6 : ¬ p 0 6) (_x17 : ¬ p 3 5) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 1 6 := Classical.byContradiction (fun t => c210 h _x6 _x3 _x17 _x10 t)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c306 h _x6 _x3 _x17 _x14 t)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c206 h _x6 _x3 t _x10 h0)
  exact c401 h h1 h3 _x16 _x13 h2
theorem c2574 (_x14 : ¬ p 2 5) (_x13 : p 2 4) (_x6 : ¬ p 0 6) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2569 h t _x13 _x6 _x7)
  have h2 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h3 : ¬ p 1 5 := fun t => c2572 h t _x14 _x13 _x6 _x7
  have h4 : p 0 3 := Classical.byContradiction (fun t => c2573 h t h3 _x14 h1 _x13 _x6 h2)
  have h5 : ¬ p 0 1 := fun t => c3 h h4 t _x7 _x13 h1
  have h6 : p 3 6 := Classical.byContradiction (fun t => c198 h _x6 h5 h3 h2 t)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c126 h _x6 h5 h3 _x14 t)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c194 h _x6 h5 t h2 h0)
  have h9 : ¬ p 4 6 := fun t => c391 h h8 _x7 _x13 t h6
  have h10 : ¬ p 0 4 := fun t => c283 h t h4 h6 h7 _x13
  exact c224 h h10 h5 h3 h0 h9
theorem c2575 (_x3 : p 0 3) (_x10 : ¬ p 1 5) (_x13 : p 2 4) (_x6 : ¬ p 0 6) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2569 h t _x13 _x6 _x7)
  have h2 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h3 : ¬ p 0 1 := fun t => c3 h _x3 t _x7 _x13 h1
  have h4 : p 3 6 := Classical.byContradiction (fun t => c198 h _x6 h3 _x10 h2 t)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c194 h _x6 h3 t h2 h0)
  have h6 : ¬ p 4 6 := fun t => c391 h h5 _x7 _x13 t h4
  have h7 : ¬ p 0 4 := fun t => c21 h t _x3 h5 _x7 _x13
  exact c224 h h7 h3 _x10 h0 h6
theorem c2576 (_x10 : ¬ p 1 5) (_x13 : p 2 4) (_x6 : ¬ p 0 6) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2574 h t _x13 _x6 _x7)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c2569 h t _x13 _x6 _x7)
  have h3 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h4 : ¬ p 0 3 := fun t => c2575 h t _x10 _x13 _x6 _x7
  have h5 : p 1 6 := Classical.byContradiction (fun t => c210 h _x6 h4 h3 _x10 t)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c206 h _x6 h4 t _x10 h0)
  have h7 : ¬ p 3 6 := fun t => c389 h h5 _x7 _x13 h2 t
  have h8 : ¬ p 4 5 := fun t => c371 h h6 _x7 h1 t h2
  have h9 : ¬ p 2 6 := fun t => c401 h h5 h6 h2 _x13 t
  have h10 : p 0 4 := Classical.byContradiction (fun t => c354 h _x6 t h8 h3 h7)
  have h11 : p 0 2 := Classical.byContradiction (fun t => c300 h h4 t h9 h0 h3)
  exact c13 h h10 h11 _x7 h6 h2
theorem c2577 (_x13 : p 2 4) (_x6 : ¬ p 0 6) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h2 : p 3 4 := Classical.byContradiction (fun t => c2569 h t _x13 _x6 _x7)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c2574 h t _x13 _x6 _x7)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c2576 h t _x13 _x6 _x7)
  have h5 : ¬ p 1 3 := fun t => c377 h h4 t h2 _x13 h3
  have h6 : p 0 1 := Classical.byContradiction (fun t => c194 h _x6 t h5 h1 h0)
  have h7 : ¬ p 0 3 := fun t => c3 h t h6 _x7 _x13 h2
  have h8 : ¬ p 0 4 := fun t => c81 h t h6 h4 h3 _x13
  have h9 : p 4 6 := Classical.byContradiction (fun t => c344 h h8 h7 h1 h0 t)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c1070 h _x6 h8 t h5 h1 h0)
  have h11 : ¬ p 1 6 := fun t => c453 h t h4 h3 _x13 h9
  have h12 : ¬ p 0 5 := fun t => c77 h t h6 h10 _x13 h3
  exact c216 h _x6 h12 h1 h5 h11
theorem c2578 (_x4 : ¬ p 0 4) (_x8 : ¬ p 1 3) (_x3 : ¬ p 0 3) (_x10 : p 1 5) (_x13 : ¬ p 2 4) (_x6 : ¬ p 0 6) (_x17 : ¬ p 3 5) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c1180 h _x4 _x3 _x17 h0 t _x13)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c344 h _x4 _x3 _x17 h0 t)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c1070 h _x6 _x4 t _x8 _x17 h0)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c260 h _x4 _x3 _x17 t _x13)
  exact c451 h _x10 h3 h2 h1 h4
theorem c2579 (_x8 : ¬ p 1 3) (_x3 : ¬ p 0 3) (_x10 : p 1 5) (_x16 : p 3 4) (_x6 : ¬ p 0 6) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 2 4 := fun t => c2577 h t _x6 _x7
  have h2 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h3 : p 0 1 := Classical.byContradiction (fun t => c194 h _x6 t _x8 h2 h0)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c2578 h t _x8 _x3 _x10 h1 _x6 h2)
  have h5 : ¬ p 2 3 := fun t => c1 h h4 h3 _x7 t _x16
  have h6 : p 0 2 := Classical.byContradiction (fun t => c290 h _x6 t h5 h2 h0)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c1154 h _x6 _x3 h5 h1 t h0)
  exact c87 h h4 h6 _x7 _x10 h7
theorem c2580 (_x2 : ¬ p 0 2) (_x8 : p 1 3) (_x3 : ¬ p 0 3) (_x16 : p 3 4) (_x13 : ¬ p 2 4) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h2 : p 2 6 := Classical.byContradiction (fun t => c300 h _x3 _x2 t h0 h1)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c1128 h _x3 _x2 _x13 t h0 h1)
  exact c395 h _x8 _x7 h2 h3 _x16
theorem c2581 (_x3 : ¬ p 0 3) (_x10 : p 1 5) (_x16 : p 3 4) (_x6 : ¬ p 0 6) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 2 4 := fun t => c2577 h t _x6 _x7
  have h2 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h3 : p 1 3 := Classical.byContradiction (fun t => c2579 h t _x3 _x10 _x16 _x6 _x7)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c2580 h t h3 _x3 _x16 h1 _x7)
  have h5 : ¬ p 0 4 := fun t => c13 h t h4 _x7 h3 _x16
  have h6 : p 2 6 := Classical.byContradiction (fun t => c1180 h h5 _x3 h2 h0 t h1)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c344 h h5 _x3 h2 h0 t)
  exact c395 h h3 _x7 h6 h7 _x16
theorem c2582 (_x4 : ¬ p 0 4) (_x10 : p 1 5) (_x16 : p 3 4) (_x6 : ¬ p 0 6) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c2581 h t _x10 _x16 _x6 _x7)
  have h2 : ¬ p 2 4 := fun t => c2577 h t _x6 _x7
  have h3 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h4 : p 2 3 := Classical.byContradiction (fun t => c1190 h _x6 _x4 h2 t h3 h0)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c326 h _x6 _x4 h2 t h0)
  have h6 : ¬ p 1 4 := fun t => c383 h _x10 t _x16 h4 h5
  have h7 : ¬ p 4 5 := fun t => c361 h _x10 _x7 h4 _x16 t
  have h8 : ¬ p 0 1 := fun t => c33 h h1 t _x10 h5 h4
  exact c218 h _x6 h8 h6 h7 h0
theorem c2583 (_x8 : p 1 3) (_x10 : p 1 5) (_x16 : p 3 4) (_x6 : ¬ p 0 6) (_x7 : p 1 2) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c2582 h t _x10 _x16 _x6 _x7)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c2581 h t _x10 _x16 _x6 _x7)
  have h2 : ¬ p 0 2 := fun t => c13 h h0 t _x7 _x8 _x16
  exact c2488 h h1 _x6 _x10 _x8 h2 h0 _x7
theorem c2584 (_x10 : p 1 5) (_x16 : p 3 4) (_x6 : ¬ p 0 6) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 2 4 := fun t => c2577 h t _x6 _x7
  have h2 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h3 : p 0 3 := Classical.byContradiction (fun t => c2581 h t _x10 _x16 _x6 _x7)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c2582 h t _x10 _x16 _x6 _x7)
  have h5 : ¬ p 1 3 := fun t => c2583 h t _x10 _x16 _x6 _x7
  have h6 : p 0 1 := Classical.byContradiction (fun t => c194 h _x6 t h5 h2 h0)
  have h7 : ¬ p 2 3 := fun t => c1 h h4 h6 _x7 t _x16
  have h8 : ¬ p 4 5 := fun t => c155 h h3 h6 _x10 t _x16
  have h9 : p 0 2 := Classical.byContradiction (fun t => c290 h _x6 t h7 h2 h0)
  have h10 : p 4 6 := Classical.byContradiction (fun t => c488 h h1 h7 h2 h0 t)
  have h11 : p 1 6 := Classical.byContradiction (fun t => c1274 h t h5 h7 h1 h8 h0)
  exact c683 h h3 h9 _x7 h11 h10 _x16
theorem c2585 (_x8 : ¬ p 1 3) (_x4 : p 0 4) (_x3 : p 0 3) (_x16 : p 3 4) (_x6 : ¬ p 0 6) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 5 := fun t => c2584 h t _x16 _x6 _x7
  have h2 : ¬ p 2 4 := fun t => c2577 h t _x6 _x7
  have h3 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h4 : p 0 1 := Classical.byContradiction (fun t => c194 h _x6 t _x8 h3 h0)
  have h5 : ¬ p 2 3 := fun t => c1 h _x4 h4 _x7 t _x16
  have h6 : p 4 6 := Classical.byContradiction (fun t => c1276 h h1 _x8 h5 h2 t h0)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c424 h h1 _x8 h5 t h0)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c290 h _x6 t h5 h3 h0)
  exact c275 h _x3 h8 h7 h6 _x16
theorem c2586 (_x4 : p 0 4) (_x3 : p 0 3) (_x16 : p 3 4) (_x6 : ¬ p 0 6) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 5 := fun t => c2584 h t _x16 _x6 _x7
  have h2 : ¬ p 2 4 := fun t => c2577 h t _x6 _x7
  have h3 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h4 : p 1 3 := Classical.byContradiction (fun t => c2585 h t _x4 _x3 _x16 _x6 _x7)
  have h5 : ¬ p 0 2 := fun t => c13 h _x4 t _x7 h4 _x16
  have h6 : p 2 3 := Classical.byContradiction (fun t => c290 h _x6 h5 t h3 h0)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c926 h _x6 h5 h2 t h1 h0)
  exact c23 h _x4 _x3 h6 _x7 h7
theorem c2587 (_x3 : p 0 3) (_x16 : p 3 4) (_x6 : ¬ p 0 6) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 5 := fun t => c2584 h t _x16 _x6 _x7
  have h2 : ¬ p 2 4 := fun t => c2577 h t _x6 _x7
  have h3 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h4 : ¬ p 0 4 := fun t => c2586 h t _x3 _x16 _x6 _x7
  have h5 : p 1 4 := Classical.byContradiction (fun t => c230 h _x6 h4 t h1 h0)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c326 h _x6 h4 h2 t h0)
  have h7 : ¬ p 0 2 := fun t => c15 h _x3 t _x7 h5 _x16
  have h8 : ¬ p 0 5 := fun t => c605 h t _x3 _x16 h5 _x7 h6
  have h9 : p 4 5 := Classical.byContradiction (fun t => c314 h _x6 h7 h2 t h0)
  have h10 : p 4 6 := Classical.byContradiction (fun t => c316 h h8 h7 h2 t h0)
  have h11 : ¬ p 1 6 := fun t => c437 h t _x7 h6 h9 h10
  have h12 : ¬ p 1 3 := fun t => c371 h t _x7 h6 h9 _x16
  exact c216 h _x6 h8 h3 h12 h11
theorem c2588 (_x16 : p 3 4) (_x6 : ¬ p 0 6) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 2 4 := fun t => c2577 h t _x6 _x7
  have h2 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h3 : ¬ p 1 5 := fun t => c2584 h t _x16 _x6 _x7
  have h4 : ¬ p 0 3 := fun t => c2587 h t _x16 _x6 _x7
  have h5 : p 1 3 := Classical.byContradiction (fun t => c206 h _x6 h4 t h3 h0)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c2580 h t h5 h4 _x16 h1 _x7)
  have h7 : ¬ p 0 4 := fun t => c13 h t h6 _x7 h5 _x16
  have h8 : p 2 6 := Classical.byContradiction (fun t => c1180 h h7 h4 h2 h0 t h1)
  have h9 : p 4 6 := Classical.byContradiction (fun t => c344 h h7 h4 h2 h0 t)
  exact c395 h h5 _x7 h8 h9 _x16
theorem c2589 (_x3 : ¬ p 0 3) (_x10 : ¬ p 1 5) (_x15 : p 2 6) (_x2 : p 0 2) (_x16 : ¬ p 3 4) (_x6 : ¬ p 0 6) (_x17 : ¬ p 3 5) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 0 4 := Classical.byContradiction (fun t => c350 h _x6 t _x16 _x17 h0)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c210 h _x6 _x3 _x17 _x10 t)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c1046 h _x6 _x3 _x16 t _x10 h0)
  exact c115 h h1 _x2 _x15 h2 h3
theorem c2590 (_x9 : p 1 4) (_x10 : ¬ p 1 5) (_x6 : ¬ p 0 6) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h2 : ¬ p 3 4 := fun t => c2588 h t _x6 _x7
  have h3 : ¬ p 2 4 := fun t => c2577 h t _x6 _x7
  have h4 : p 0 2 := Classical.byContradiction (fun t => c1118 h _x6 t h3 h2 h1 h0)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c494 h t h3 h2 h1 h0)
  have h6 : p 0 3 := Classical.byContradiction (fun t => c2589 h t _x10 h5 h4 h2 _x6 h1)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c350 h _x6 t h2 h1 h0)
  have h8 : ¬ p 2 3 := fun t => c23 h h7 h6 t _x7 _x9
  have h9 : ¬ p 3 6 := fun t => c731 h h7 h6 t h5 _x7 _x9
  have h10 : p 4 6 := Classical.byContradiction (fun t => c488 h h3 h8 h1 h0 t)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c198 h _x6 t _x10 h1 h9)
  exact c99 h h7 h11 _x7 h5 h10
theorem c2591 (_x10 : ¬ p 1 5) (_x6 : ¬ p 0 6) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h2 : ¬ p 2 4 := fun t => c2577 h t _x6 _x7
  have h3 : ¬ p 3 4 := fun t => c2588 h t _x6 _x7
  have h4 : p 2 6 := Classical.byContradiction (fun t => c494 h t h2 h3 h1 h0)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c1118 h _x6 t h2 h3 h1 h0)
  have h6 : p 0 3 := Classical.byContradiction (fun t => c2589 h t _x10 h4 h5 h3 _x6 h1)
  have h7 : ¬ p 1 4 := fun t => c2590 h t _x10 _x6 _x7
  have h8 : p 1 6 := Classical.byContradiction (fun t => c470 h t h7 h3 h1 h0)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c472 h _x10 h7 h3 t h0)
  exact c63 h h6 h5 _x7 h8 h9
theorem c2592 (_x6 : ¬ p 0 6) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h2 : ¬ p 2 4 := fun t => c2577 h t _x6 _x7
  have h3 : ¬ p 3 4 := fun t => c2588 h t _x6 _x7
  have h4 : p 0 4 := Classical.byContradiction (fun t => c350 h _x6 t h3 h1 h0)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c1118 h _x6 t h2 h3 h1 h0)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c494 h t h2 h3 h1 h0)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c2591 h t _x6 _x7)
  have h8 : ¬ p 4 5 := fun t => c87 h h4 h5 _x7 h7 t
  have h9 : p 0 3 := Classical.byContradiction (fun t => c338 h _x6 t h3 h8 h0)
  have h10 : ¬ p 4 6 := fun t => c2465 h t h6 h3 h8 h5 h4 _x7
  have h11 : p 2 3 := Classical.byContradiction (fun t => c488 h h2 t h1 h0 h10)
  have h12 : p 0 5 := Classical.byContradiction (fun t => c358 h _x6 t h1 h3 h10)
  exact c47 h h12 h9 h11 _x7 h7
theorem c2593 (_x4 : p 0 4) (_x2 : p 0 2) (_x16 : ¬ p 3 4) (_x8 : ¬ p 1 3) (_x15 : p 2 6) (_x10 : p 1 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h2 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h3 : ¬ p 4 5 := fun t => c965 h h1 _x4 t _x10 _x7 _x15
  have h4 : ¬ p 1 4 := fun t => c117 h h1 _x4 t _x7 _x15
  have h5 : ¬ p 4 6 := fun t => c2465 h t _x15 _x16 h3 _x2 _x4 _x7
  exact c464 h h4 _x8 h2 h0 h5
theorem c2594 (_x2 : p 0 2) (_x16 : ¬ p 3 4) (_x15 : p 2 6) (_x3 : p 0 3) (_x10 : p 1 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h2 : ¬ p 0 5 := fun t => c141 h h1 t _x10 _x7 _x15
  have h3 : ¬ p 1 3 := fun t => c69 h h1 _x3 t _x7 _x15
  have h4 : ¬ p 0 4 := fun t => c2593 h t _x2 _x16 h3 _x15 _x10 _x7
  have h5 : p 3 6 := Classical.byContradiction (fun t => c352 h h2 h4 _x16 t h0)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c1080 h h2 h4 _x16 h3 t h0)
  exact c63 h _x3 _x2 _x7 h6 h5
theorem c2595 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x16 : ¬ p 3 4) (_x8 : ¬ p 1 3) (_x15 : p 2 6) (_x10 : p 1 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h2 : ¬ p 0 5 := fun t => c141 h h1 t _x10 _x7 _x15
  have h3 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h4 : p 2 4 := Classical.byContradiction (fun t => c246 h h2 _x2 t _x16 h3)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c250 h _x4 _x2 t h3 _x16)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c1080 h h2 _x4 _x16 _x8 t h0)
  have h7 : ¬ p 0 1 := fun t => c125 h h1 t _x10 h5 _x15
  have h8 : ¬ p 4 5 := fun t => c455 h h6 _x10 t h4 _x15
  exact c146 h h2 h7 _x8 _x16 h8
theorem c2596 (_x16 : ¬ p 3 4) (_x15 : p 2 6) (_x3 : p 0 3) (_x10 : p 1 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h2 : ¬ p 0 5 := fun t => c141 h h1 t _x10 _x7 _x15
  have h3 : ¬ p 1 3 := fun t => c69 h h1 _x3 t _x7 _x15
  have h4 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h5 : ¬ p 0 2 := fun t => c2594 h t _x16 _x15 _x3 _x10 _x7
  have h6 : p 2 4 := Classical.byContradiction (fun t => c246 h h2 h5 t _x16 h4)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c2595 h t h5 _x16 h3 _x15 _x10 _x7)
  have h8 : ¬ p 4 5 := fun t => c965 h h1 h7 t _x10 _x7 _x15
  have h9 : ¬ p 1 6 := fun t => c119 h h1 h7 h6 _x7 t
  exact c458 h h9 h3 _x16 h8 h0
theorem c2597 (_x15 : p 2 6) (_x3 : p 0 3) (_x10 : p 1 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h2 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h3 : ¬ p 1 3 := fun t => c69 h h1 _x3 t _x7 _x15
  have h4 : ¬ p 0 5 := fun t => c141 h h1 t _x10 _x7 _x15
  have h5 : p 3 4 := Classical.byContradiction (fun t => c2596 h t _x15 _x3 _x10 _x7)
  have h6 : ¬ p 1 4 := fun t => c725 h h1 _x3 h5 t _x7 _x15
  have h7 : ¬ p 2 4 := fun t => c281 h h1 _x3 h5 t _x15
  have h8 : ¬ p 4 5 := fun t => c1865 h h1 _x3 h5 t _x10 _x7 _x15
  have h9 : p 0 4 := Classical.byContradiction (fun t => c166 h h4 t h6 h3 h2)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c468 h h6 h3 t h0 h8)
  have h11 : p 0 2 := Classical.byContradiction (fun t => c574 h h4 t h7 h6 h3 h2)
  exact c273 h h9 h11 _x15 h10 h5
theorem c2598 (_x8 : ¬ p 1 3) (_x9 : ¬ p 1 4) (_x19 : ¬ p 4 5) (_x2 : p 0 2) (_x16 : p 3 4) (_x15 : ¬ p 2 6) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h2 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h3 : p 2 4 := Classical.byContradiction (fun t => c1300 h _x9 _x8 h2 h0 _x15 t)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c468 h _x9 _x8 t h0 _x19)
  exact c269 h h1 _x2 h3 _x16 h4
theorem c2599 (_x2 : p 0 2) (_x16 : p 3 4) (_x3 : p 0 3) (_x10 : p 1 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c2597 h t _x3 _x10 _x7
  have h1 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h2 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h3 : ¬ p 4 5 := fun t => c563 h _x3 _x2 _x7 _x10 t _x16
  have h4 : ¬ p 1 4 := fun t => c15 h _x3 _x2 _x7 t _x16
  have h5 : p 1 3 := Classical.byContradiction (fun t => c2598 h t h4 h3 _x2 _x16 h0 _x7)
  have h6 : ¬ p 4 6 := fun t => c673 h h1 _x2 _x7 h5 _x16 t
  have h7 : ¬ p 0 4 := fun t => c13 h t _x2 _x7 h5 _x16
  have h8 : ¬ p 2 5 := fun t => c43 h _x3 _x2 t _x10 h5
  have h9 : ¬ p 3 6 := fun t => c61 h h1 _x2 _x7 h5 t
  have h10 : p 0 5 := Classical.byContradiction (fun t => c332 h t h7 h6 h0 h8)
  have h11 : p 2 4 := Classical.byContradiction (fun t => c498 h h0 t h3 h2 h9)
  exact c577 h h10 _x2 h11 _x16 h5 _x10
theorem c2600 (_x19 : p 4 5) (_x16 : p 3 4) (_x3 : p 0 3) (_x10 : p 1 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 2 := fun t => c2599 h t _x16 _x3 _x10 _x7
  have h2 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h3 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h4 : ¬ p 2 3 := fun t => c361 h _x10 _x7 t _x16 _x19
  have h5 : ¬ p 0 1 := fun t => c155 h _x3 t _x10 _x19 _x16
  have h6 : ¬ p 1 6 := fun t => c1049 h h2 _x3 _x16 _x19 _x10 t
  exact c792 h h1 h5 h6 h0 h3 h4
theorem c2601 (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 6) (_x19 : ¬ p 4 5) (_x2 : ¬ p 0 2) (_x15 : ¬ p 2 6) (_x3 : p 0 3) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 0 4 := Classical.byContradiction (fun t => c324 h t _x2 _x15 h0 _x19)
  have h2 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h3 : p 2 4 := Classical.byContradiction (fun t => c912 h _x2 _x1 _x11 h0 _x19 t)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c764 h _x2 _x1 t h2 h0 _x15)
  exact c21 h h1 _x3 h4 _x7 h3
theorem c2602 (_x11 : ¬ p 1 6) (_x19 : ¬ p 4 5) (_x2 : ¬ p 0 2) (_x16 : p 3 4) (_x15 : ¬ p 2 6) (_x3 : p 0 3) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 0 4 := Classical.byContradiction (fun t => c324 h t _x2 _x15 h0 _x19)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h3 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h4 : p 0 1 := Classical.byContradiction (fun t => c2601 h t _x11 _x19 _x2 _x15 _x3 _x7)
  have h5 : ¬ p 2 4 := fun t => c3 h _x3 h4 _x7 t _x16
  have h6 : ¬ p 2 3 := fun t => c1 h h1 h4 _x7 t _x16
  have h7 : p 1 3 := Classical.byContradiction (fun t => c1298 h _x11 t h3 _x19 h5 _x15)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c488 h h5 h6 h3 h0 t)
  exact c169 h h2 h4 h7 _x16 h8
theorem c2603 (_x16 : p 3 4) (_x3 : p 0 3) (_x10 : p 1 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 2 6 := fun t => c2597 h t _x3 _x10 _x7
  have h2 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h3 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h4 : ¬ p 0 2 := fun t => c2599 h t _x16 _x3 _x10 _x7
  have h5 : ¬ p 4 5 := fun t => c2600 h t _x16 _x3 _x10 _x7
  have h6 : p 0 4 := Classical.byContradiction (fun t => c324 h t h4 h1 h0 h5)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c2602 h t h5 h4 _x16 h1 _x3 _x7)
  have h8 : ¬ p 1 3 := fun t => c191 h h2 h6 _x16 t h7
  have h9 : ¬ p 2 4 := fun t => c119 h h2 h6 t _x7 h7
  have h10 : ¬ p 1 4 := fun t => c185 h h2 _x3 _x16 t h7
  exact c1300 h h10 h8 h3 h0 h1 h9
theorem c2604 (_x2 : ¬ p 0 2) (_x3 : p 0 3) (_x10 : p 1 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h2 : ¬ p 2 6 := fun t => c2597 h t _x3 _x10 _x7
  have h3 : ¬ p 3 4 := fun t => c2603 h t _x3 _x10 _x7
  have h4 : p 2 4 := Classical.byContradiction (fun t => c494 h h2 t h3 h1 h0)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c1150 h t _x2 h2 h0 h1 h3)
  have h7 : ¬ p 0 5 := fun t => c95 h t h6 h4 _x7 _x10
  have h8 : ¬ p 1 3 := fun t => c21 h h6 _x3 t _x7 h4
  have h9 : ¬ p 1 6 := fun t => c119 h h5 h6 h4 _x7 t
  exact c822 h h7 _x2 h2 h9 h8 h1
theorem c2605 (_x4 : p 0 4) (_x3 : p 0 3) (_x10 : p 1 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 0 2 := Classical.byContradiction (fun t => c2604 h t _x3 _x10 _x7)
  have h2 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h3 : ¬ p 2 6 := fun t => c2597 h t _x3 _x10 _x7
  have h4 : ¬ p 3 4 := fun t => c2603 h t _x3 _x10 _x7
  have h5 : p 2 4 := Classical.byContradiction (fun t => c494 h h3 t h4 h2 h0)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h7 : ¬ p 4 5 := fun t => c87 h _x4 h1 _x7 _x10 t
  have h8 : ¬ p 1 3 := fun t => c21 h _x4 _x3 t _x7 h5
  have h9 : ¬ p 1 6 := fun t => c119 h h6 _x4 h5 _x7 t
  exact c458 h h9 h8 h4 h7 h0
theorem c2606 (_x11 : ¬ p 1 6) (_x3 : p 0 3) (_x10 : p 1 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 4 := fun t => c2605 h t _x3 _x10 _x7
  have h2 : p 0 2 := Classical.byContradiction (fun t => c2604 h t _x3 _x10 _x7)
  have h3 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h4 : ¬ p 2 6 := fun t => c2597 h t _x3 _x10 _x7
  have h5 : ¬ p 3 4 := fun t => c2603 h t _x3 _x10 _x7
  have h6 : p 2 4 := Classical.byContradiction (fun t => c494 h h4 t h5 h3 h0)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c470 h _x11 t h5 h3 h0)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c1030 h h1 t _x11 h0 h3 h5)
  have h10 : ¬ p 4 6 := fun t => c109 h h7 h2 _x7 h8 t
  have h11 : ¬ p 2 3 := fun t => c9 h _x3 h9 h8 h6 t
  have h12 : ¬ p 4 5 := fun t => c83 h h2 h9 _x10 t h6
  exact c486 h h4 h11 h3 h12 h10
theorem c2607 (_x3 : p 0 3) (_x10 : p 1 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h2 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h3 : ¬ p 2 6 := fun t => c2597 h t _x3 _x10 _x7
  have h4 : ¬ p 3 4 := fun t => c2603 h t _x3 _x10 _x7
  have h5 : p 2 4 := Classical.byContradiction (fun t => c494 h h3 t h4 h2 h0)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c2604 h t _x3 _x10 _x7)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c2606 h t _x3 _x10 _x7)
  have h8 : ¬ p 2 3 := fun t => c71 h h1 _x3 t _x7 h7
  have h9 : ¬ p 4 5 := fun t => c929 h h1 h6 h5 t _x10 h7
  exact c482 h h3 h8 h4 h9 h0
theorem c2608 (_x13 : p 2 4) (_x11 : p 1 6) (_x2 : p 0 2) (_x10 : p 1 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 3 := fun t => c2607 h t _x10 _x7
  have h2 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h3 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h4 : ¬ p 0 4 := fun t => c119 h h2 t _x13 _x7 _x11
  have h5 : ¬ p 1 4 := fun t => c113 h h2 _x2 _x13 t _x11
  have h6 : ¬ p 4 5 := fun t => c929 h h2 _x2 _x13 t _x10 _x11
  have h7 : p 4 6 := Classical.byContradiction (fun t => c344 h h4 h1 h3 h0 t)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c152 h h1 t h5 h6 h3)
  exact c97 h h2 h8 _x7 _x13 h7
end A5.SevenCirc
