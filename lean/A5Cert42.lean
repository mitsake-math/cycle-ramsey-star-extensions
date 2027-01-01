import A5Cert41
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c8483 (_x23 : ¬ p 4 5) (_x24 : ¬ p 4 6) (_x14 : ¬ p 2 3) (_x9 : ¬ p 1 3) (_x7 : ¬ p 0 7) (_x5 : ¬ p 0 5) (_x19 : ¬ p 3 4) (_x12 : ¬ p 1 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 2 := Classical.byContradiction (fun t => c1633 h _x7 t _x14 _x19 _x23 h0)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c1113 h _x5 t _x9 _x12 _x24 _x23)
  exact c5541 h h2 h1
theorem c8484 (_x2 : ¬ p 0 2) (_x13 : p 1 7) (_x24 : ¬ p 4 6) (_x14 : ¬ p 2 3) (_x9 : ¬ p 1 3) (_x5 : ¬ p 0 5) (_x19 : ¬ p 3 4) (_x12 : ¬ p 1 6) (_x11 : p 1 5) (_x6 : p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c423 h _x5 _x2 _x14 _x9 _x12 t)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c1635 h _x5 _x2 _x14 _x19 t h0)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c183 h t _x2 _x14 _x9 _x12 _x24)
  exact c1480 h _x6 h3 h2 _x13 _x11 h1
theorem c8485 (_x13 : p 1 7) (_x24 : ¬ p 4 6) (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h2 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h3 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h4 : ¬ p 1 3 := fun t => c8473 h t _x7 _x11 _x15
  have h5 : ¬ p 2 3 := fun t => c8482 h t _x7 _x11 _x15
  have h6 : p 4 5 := Classical.byContradiction (fun t => c8483 h t _x24 h5 h4 _x7 h3 h2 h1)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c8484 h t _x13 _x24 h5 h4 h3 h2 h1 _x11 h7)
  have h9 : ¬ p 0 3 := fun t => c5541 h t h8
  have h10 : p 5 6 := Classical.byContradiction (fun t => c1393 h _x7 h9 h4 h1 t h0)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c1321 h _x7 h9 h4 h1 _x24 t)
  have h12 : ¬ p 2 6 := fun t => c2478 h _x13 _x11 h10 t _x15 h11
  exact c8371 h _x7 h6 h11 h12 h8 h4 h1 h7
theorem c8486 (_x24 : ¬ p 4 6) (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 3 := fun t => c8482 h t _x7 _x11 _x15
  have h2 : ¬ p 1 3 := fun t => c8473 h t _x7 _x11 _x15
  have h3 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h4 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h5 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h6 : ¬ p 1 7 := fun t => c8485 h t _x24 _x7 _x11 _x15
  have h7 : p 0 2 := Classical.byContradiction (fun t => c543 h h3 t h1 h2 h6 h0)
  have h8 : p 0 3 := Classical.byContradiction (fun t => c1325 h _x7 t h4 _x24 h5 h6)
  exact c5541 h h8 h7
theorem c8487 (_x2 : ¬ p 0 2) (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c8486 h t _x7 _x11 _x15)
  have h2 : ¬ p 2 3 := fun t => c8482 h t _x7 _x11 _x15
  have h3 : ¬ p 1 3 := fun t => c8473 h t _x7 _x11 _x15
  have h4 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h5 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h6 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h7 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h8 : p 5 6 := Classical.byContradiction (fun t => c423 h h4 _x2 h2 h3 h6 t)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c1635 h h4 _x2 h2 h5 t h0)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c543 h h4 _x2 h2 h3 t h0)
  have h11 : p 4 5 := Classical.byContradiction (fun t => c1633 h _x7 _x2 h2 h5 t h0)
  have h12 : ¬ p 2 7 := fun t => c2480 h h10 _x11 h8 h1 _x15 t
  have h13 : ¬ p 2 6 := fun t => c2478 h h10 _x11 h8 t _x15 h9
  have h14 : ¬ p 0 1 := fun t => c1458 h h7 t h10 h9 h11 h8
  exact c995 h h4 h14 h6 h13 h12 h0
theorem c8488 (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h2 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 1 3 := fun t => c8473 h t _x7 _x11 _x15
  have h5 : ¬ p 2 3 := fun t => c8482 h t _x7 _x11 _x15
  have h6 : p 4 6 := Classical.byContradiction (fun t => c8486 h t _x7 _x11 _x15)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c8487 h t _x7 _x11 _x15)
  have h8 : ¬ p 0 3 := fun t => c5541 h t h7
  have h9 : p 5 6 := Classical.byContradiction (fun t => c1393 h _x7 h8 h4 h2 t h0)
  have h10 : ¬ p 1 4 := fun t => c734 h h3 h7 _x15 t _x11 h9
  have h11 : ¬ p 0 1 := fun t => c708 h h7 t _x11 h9 h6 _x15
  have h12 : p 4 7 := Classical.byContradiction (fun t => c1227 h h1 h8 h4 h10 t h0)
  have h13 : p 4 5 := Classical.byContradiction (fun t => c1225 h _x7 h8 h4 h10 t h0)
  have h14 : p 2 7 := Classical.byContradiction (fun t => c495 h h1 h11 h4 h5 t h0)
  exact c1914 h h3 h7 h14 h12 h13 h9
theorem c8489 (_x26 : p 5 6) (_x2 : p 0 2) (_x3 : ¬ p 0 3) (_x14 : ¬ p 2 3) (_x24 : p 4 6) (_x9 : ¬ p 1 3) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c8488 h t _x11 _x15)
  have h2 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h3 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 1 4 := fun t => c734 h h4 _x2 _x15 t _x11 _x26
  have h6 : ¬ p 0 1 := fun t => c708 h _x2 t _x11 _x26 _x24 _x15
  have h7 : p 4 7 := Classical.byContradiction (fun t => c1227 h h2 _x3 _x9 h5 t h0)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c29 h h2 h6 h5 h3 _x14 t)
  exact c1966 h h1 h4 _x26 h8 _x15 h7
theorem c8490 (_x26 : ¬ p 5 6) (_x3 : ¬ p 0 3) (_x14 : ¬ p 2 3) (_x24 : p 4 6) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x5 : ¬ p 0 5) (_x19 : ¬ p 3 4) (_x12 : ¬ p 1 6) (_x6 : p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 7 := Classical.byContradiction (fun t => c2379 h _x12 _x9 _x14 t h0 _x26)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c455 h _x5 _x3 _x14 t _x12 _x26)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c1119 h _x5 _x3 _x19 t _x12 _x26)
  exact c982 h _x7 _x6 _x24 h3 h2 h1
theorem c8491 (_x3 : ¬ p 0 3) (_x14 : ¬ p 2 3) (_x24 : p 4 6) (_x9 : ¬ p 1 3) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c8488 h t _x11 _x15)
  have h2 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h3 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h4 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c8490 h t _x3 _x14 _x24 _x9 h1 h2 h3 h4 h5)
  have h7 : ¬ p 0 2 := fun t => c8489 h h6 t _x3 _x14 _x24 _x9 _x11 _x15
  have h8 : p 4 7 := Classical.byContradiction (fun t => c1635 h h2 h7 _x14 h3 t h0)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c543 h h2 h7 _x14 _x9 t h0)
  have h10 : ¬ p 2 5 := fun t => c1966 h h1 h5 h6 t _x15 h8
  have h11 : ¬ p 1 4 := fun t => c1510 h h1 h5 h6 _x11 t h8
  have h12 : ¬ p 1 2 := fun t => c984 h h1 h5 _x24 _x15 t h9
  exact c101 h h2 _x3 h3 h11 h12 h10
theorem c8492 (_x14 : ¬ p 2 3) (_x24 : p 4 6) (_x9 : ¬ p 1 3) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c8488 h t _x11 _x15)
  have h2 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h3 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h4 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : p 0 3 := Classical.byContradiction (fun t => c8491 h t _x14 _x24 _x9 _x11 _x15)
  have h7 : ¬ p 0 2 := fun t => c5541 h h6 t
  have h8 : p 5 6 := Classical.byContradiction (fun t => c423 h h2 h7 _x14 _x9 h4 t)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c1635 h h2 h7 _x14 h3 t h0)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c543 h h2 h7 _x14 _x9 t h0)
  have h11 : ¬ p 3 7 := fun t => c1408 h h5 h6 t h10 _x11 h8
  have h12 : ¬ p 2 5 := fun t => c1966 h h1 h5 h8 t _x15 h9
  have h13 : ¬ p 2 7 := fun t => c2480 h h10 _x11 h8 _x24 _x15 t
  have h14 : ¬ p 0 4 := fun t => c1478 h h1 t _x24 h8 _x11 h10
  exact c1731 h h2 h14 h3 h11 h13 h12
theorem c8493 (_x3 : p 0 3) (_x22 : ¬ p 3 7) (_x14 : p 2 3) (_x24 : p 4 6) (_x9 : ¬ p 1 3) (_x5 : ¬ p 0 5) (_x19 : ¬ p 3 4) (_x12 : ¬ p 1 6) (_x11 : p 1 5) (_x6 : p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 1 2 := Classical.byContradiction (fun t => c531 h _x5 h1 t _x9 _x22 h0)
  have h3 : ¬ p 5 6 := fun t => c454 h _x6 _x3 _x14 h2 _x11 t
  have h4 : ¬ p 1 4 := fun t => c214 h _x6 _x3 _x14 h2 t _x24
  exact c2523 h _x12 h4 _x19 _x22 h0 h3
theorem c8494 (_x8 : p 1 2) (_x24 : p 4 6) (_x9 : ¬ p 1 3) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h3 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h4 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h5 : p 2 3 := Classical.byContradiction (fun t => c8492 h t _x24 _x9 _x11 _x15)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c8488 h t _x11 _x15)
  have h7 : ¬ p 3 7 := fun t => c1822 h h6 h1 _x24 _x15 h5 t
  have h8 : ¬ p 0 3 := fun t => c8493 h t h7 h5 _x24 _x9 h4 h3 h2 _x11 h1
  have h9 : ¬ p 1 7 := fun t => c984 h h6 h1 _x24 _x15 _x8 t
  have h10 : p 0 4 := Classical.byContradiction (fun t => c1271 h h4 t h3 _x9 h9 h0)
  have h11 : p 5 6 := Classical.byContradiction (fun t => c1409 h h4 h8 h7 h9 h2 t)
  exact c766 h h1 h10 _x15 _x8 _x11 h11
theorem c8495 (_x26 : p 5 6) (_x2 : p 0 2) (_x18 : p 2 7) (_x3 : ¬ p 0 3) (_x24 : p 4 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h2 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 1 7 := fun t => c2480 h t _x11 _x26 _x24 _x15 _x18
  have h5 : ¬ p 1 4 := fun t => c734 h h3 _x2 _x15 t _x11 _x26
  exact c1239 h h1 _x3 h2 h5 h4 h0
theorem c8496 (_x24 : p 4 6) (_x9 : ¬ p 1 3) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c8488 h t _x11 _x15)
  have h2 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h3 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h4 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c8492 h t _x24 _x9 _x11 _x15)
  have h7 : ¬ p 3 7 := fun t => c1822 h h1 h5 _x24 _x15 h6 t
  have h8 : ¬ p 0 3 := fun t => c8493 h t h7 h6 _x24 _x9 h2 h3 h4 _x11 h5
  have h9 : ¬ p 1 2 := fun t => c8494 h t _x24 _x9 _x11 _x15
  have h10 : p 2 7 := Classical.byContradiction (fun t => c567 h h2 h8 _x9 h9 t h0)
  have h11 : p 0 2 := Classical.byContradiction (fun t => c531 h h2 t h9 _x9 h7 h0)
  have h12 : ¬ p 5 6 := fun t => c8495 h t h11 h10 h8 _x24 _x11 _x15
  have h13 : p 4 7 := Classical.byContradiction (fun t => c2499 h h4 _x9 h3 t h0 h12)
  have h14 : p 2 6 := Classical.byContradiction (fun t => c447 h h2 h8 _x9 h9 t h12)
  have h15 : p 0 1 := Classical.byContradiction (fun t => c1383 h h8 t h4 h12 h0 h7)
  have h16 : p 1 7 := Classical.byContradiction (fun t => c1409 h h2 h8 h7 t h4 h12)
  exact c936 h h11 h15 h16 h13 _x24 h14
theorem c8497 (_x2 : p 0 2) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h2 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h3 : ¬ p 4 6 := fun t => c8496 h t _x9 _x11 _x15
  have h4 : p 4 5 := Classical.byContradiction (fun t => c1113 h h1 _x3 _x9 h2 h3 t)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c8488 h t _x11 _x15)
  have h6 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h7 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h8 : ¬ p 1 7 := fun t => c858 h h5 _x2 _x15 h4 _x11 t
  have h9 : p 5 6 := Classical.byContradiction (fun t => c2497 h h8 _x9 h6 h3 t h0)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c1239 h h1 _x3 h6 t h8 h0)
  exact c734 h h7 _x2 _x15 h10 _x11 h9
theorem c8498 (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h2 : ¬ p 4 6 := fun t => c8496 h t _x9 _x11 _x15
  have h3 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h4 : ¬ p 0 2 := fun t => c8497 h t _x3 _x9 _x11 _x15
  have h5 : p 1 2 := Classical.byContradiction (fun t => c179 h _x3 h4 t h1 h2 h3)
  have h6 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h7 : p 4 5 := Classical.byContradiction (fun t => c1113 h h6 _x3 _x9 h1 h2 t)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c8488 h t _x11 _x15)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h10 : ¬ p 0 4 := fun t => c766 h h9 t _x15 h5 _x11 _x26
  have h11 : ¬ p 2 7 := fun t => c1968 h h8 h9 _x26 h7 _x15 t
  have h12 : ¬ p 0 1 := fun t => c674 h h9 t h5 _x15 h7 _x26
  have h13 : p 1 7 := Classical.byContradiction (fun t => c1271 h h6 h10 h3 _x9 t h0)
  have h14 : p 2 6 := Classical.byContradiction (fun t => c197 h h10 h4 t h1 _x9 h3)
  have h15 : p 4 7 := Classical.byContradiction (fun t => c259 h h4 h12 _x9 h3 t h11)
  exact c2478 h h13 _x11 _x26 h14 _x15 h15
theorem c8499 (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 6 := fun t => c8496 h t _x9 _x11 _x15
  have h2 : p 0 7 := Classical.byContradiction (fun t => c8488 h t _x11 _x15)
  have h3 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h4 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h5 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h6 : p 4 5 := Classical.byContradiction (fun t => c1113 h h3 _x3 _x9 h5 h1 t)
  have h7 : ¬ p 0 2 := fun t => c8497 h t _x3 _x9 _x11 _x15
  have h8 : p 1 2 := Classical.byContradiction (fun t => c179 h _x3 h7 t h5 h1 h4)
  have h9 : ¬ p 5 6 := fun t => c8498 h t _x3 _x9 _x11 _x15
  have h10 : p 0 4 := Classical.byContradiction (fun t => c1151 h h3 t h4 _x9 h5 h9)
  have h11 : p 1 7 := Classical.byContradiction (fun t => c2497 h t _x9 h4 h1 h9 h0)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c1547 h _x3 h7 t h9 h1 h4)
  exact c896 h h2 h10 h6 h12 h8 h11
theorem c8500 (_x26 : ¬ p 5 6) (_x9 : ¬ p 1 3) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8499 h t _x9 _x11 _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 4 6 := fun t => c8496 h t _x9 _x11 _x15
  have h4 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h5 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h6 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h7 : p 4 7 := Classical.byContradiction (fun t => c2499 h h6 _x9 h5 t h0 _x26)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c1059 h h4 t _x9 h5 h3 _x26)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c2497 h t _x9 h5 h3 _x26 h0)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c423 h h4 h2 t _x9 h6 _x26)
  exact c286 h h1 h8 h9 h7 _x15 h10
theorem c8501 (_x13 : p 1 7) (_x9 : ¬ p 1 3) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c8500 h t _x9 _x11 _x15)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8499 h t _x9 _x11 _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 4 6 := fun t => c8496 h t _x9 _x11 _x15
  have h4 : p 0 7 := Classical.byContradiction (fun t => c8488 h t _x11 _x15)
  have h5 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h6 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h7 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h8 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c8484 h h2 _x13 h3 t _x9 h5 h6 h7 _x11 h8)
  have h10 : ¬ p 3 6 := fun t => c1406 h h4 h1 t h0 _x11 _x13
  have h11 : ¬ p 2 5 := fun t => c578 h h4 h1 h9 t _x11 _x13
  have h12 : ¬ p 4 5 := fun t => c1562 h h8 h1 h9 _x15 t h0
  have h13 : ¬ p 1 2 := fun t => c454 h h8 h1 h9 t _x11 h0
  exact c2071 h _x9 h13 h11 h12 h3 h10
theorem c8502 (_x9 : ¬ p 1 3) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h2 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h3 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 4 6 := fun t => c8496 h t _x9 _x11 _x15
  have h6 : p 0 3 := Classical.byContradiction (fun t => c8499 h t _x9 _x11 _x15)
  have h7 : ¬ p 0 2 := fun t => c5541 h h6 t
  have h8 : p 5 6 := Classical.byContradiction (fun t => c8500 h t _x9 _x11 _x15)
  have h9 : ¬ p 1 7 := fun t => c8501 h t _x9 _x11 _x15
  have h10 : p 0 4 := Classical.byContradiction (fun t => c1271 h h1 t h2 _x9 h9 h0)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c543 h h1 h7 t _x9 h9 h0)
  have h12 : p 3 5 := Classical.byContradiction (fun t => c2561 h h9 h3 h5 h2 t h0)
  exact c1598 h h4 h10 _x15 h11 h12 h8
theorem c8503 (_x13 : ¬ p 1 7) (_x26 : p 5 6) (_x3 : p 0 3) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c8502 h t _x11 _x15)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c8488 h t _x11 _x15)
  have h4 : ¬ p 3 7 := fun t => c1438 h h3 h1 _x26 _x11 h2 t
  have h5 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h6 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h7 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h8 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h9 : p 2 6 := Classical.byContradiction (fun t => c1019 h h6 h5 t h8 _x13 h0)
  have h10 : ¬ p 1 4 := fun t => c210 h h1 _x3 h2 t _x15 h9
  have h11 : ¬ p 2 5 := fun t => c450 h h1 _x3 h2 _x11 t h9
  have h12 : p 0 1 := Classical.byContradiction (fun t => c1191 h h6 t h10 h7 h4 h0)
  have h13 : p 0 4 := Classical.byContradiction (fun t => c867 h t h5 h11 h0 _x13 h10)
  exact c706 h h13 h12 _x11 _x26 h9 _x15
theorem c8504 (_x26 : p 5 6) (_x3 : p 0 3) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 1 3 := Classical.byContradiction (fun t => c8502 h t _x11 _x15)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c8488 h t _x11 _x15)
  have h4 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 3 7 := fun t => c1438 h h3 h5 _x26 _x11 h2 t
  have h7 : p 1 7 := Classical.byContradiction (fun t => c8503 h t _x26 _x3 _x11 _x15)
  have h8 : ¬ p 3 6 := fun t => c1406 h h3 _x3 t _x26 _x11 h7
  have h9 : p 2 6 := Classical.byContradiction (fun t => c1835 h h4 h1 t h8 h6 h0)
  have h10 : ¬ p 4 7 := fun t => c2478 h h7 _x11 _x26 h9 _x15 t
  have h11 : ¬ p 1 4 := fun t => c980 h h3 h5 h9 _x15 t h7
  have h12 : ¬ p 2 3 := fun t => c668 h h3 h5 h9 t h2 h7
  exact c8427 h h12 h11 h6 h1 _x26 h10 _x11 _x15
theorem c8505 (_x17 : p 2 6) (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c8502 h t _x11 _x15)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c8488 h t _x11 _x15)
  have h2 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h3 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 1 4 := fun t => c980 h h1 h4 _x17 _x15 t _x13
  have h6 : ¬ p 2 5 := fun t => c1052 h h1 h4 _x17 t _x11 _x13
  have h7 : ¬ p 2 3 := fun t => c668 h h1 h4 _x17 t h0 _x13
  exact c2133 h h3 h5 h2 h7 h6 _x26
theorem c8506 (_x10 : ¬ p 1 4) (_x13 : p 1 7) (_x3 : p 0 3) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c8504 h t _x3 _x11 _x15
  have h2 : ¬ p 2 6 := fun t => c8505 h t _x13 h1 _x11 _x15
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h5 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h6 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h7 : p 3 7 := Classical.byContradiction (fun t => c2523 h h6 _x10 h5 t h0 h1)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c749 h h4 h3 h2 h6 _x10 t)
  have h9 : ¬ p 0 4 := fun t => c1256 h t _x3 h7 _x13 _x11 h8
  have h10 : ¬ p 2 3 := fun t => c2278 h _x13 _x11 h8 _x15 t h7
  exact c1607 h h4 h9 h5 h10 h2 h1
theorem c8507 (_x13 : p 1 7) (_x3 : p 0 3) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c8504 h t _x3 _x11 _x15
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : p 1 3 := Classical.byContradiction (fun t => c8502 h t _x11 _x15)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c8488 h t _x11 _x15)
  have h5 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h6 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h7 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c8506 h t _x13 _x3 _x11 _x15)
  have h9 : ¬ p 2 3 := fun t => c338 h h4 _x3 t _x15 h8 _x13
  have h10 : p 4 7 := Classical.byContradiction (fun t => c1635 h h5 h2 h9 h6 t h0)
  have h11 : p 4 6 := Classical.byContradiction (fun t => c1515 h h5 h2 h9 h6 t h1)
  exact c1324 h h7 _x3 h3 _x13 h10 h11
theorem c8508 (_x3 : p 0 3) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c8502 h t _x11 _x15)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c8488 h t _x11 _x15)
  have h3 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h4 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h5 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h8 : ¬ p 5 6 := fun t => c8504 h t _x3 _x11 _x15
  have h9 : ¬ p 1 7 := fun t => c8507 h t _x3 _x11 _x15
  have h10 : p 2 6 := Classical.byContradiction (fun t => c1019 h h3 h7 t h5 h9 h0)
  have h11 : ¬ p 1 4 := fun t => c210 h h6 _x3 h1 t _x15 h10
  have h12 : ¬ p 2 5 := fun t => c450 h h6 _x3 h1 _x11 t h10
  have h13 : p 3 6 := Classical.byContradiction (fun t => c2521 h h9 h11 h4 t h8 h0)
  have h14 : p 3 7 := Classical.byContradiction (fun t => c2523 h h5 h11 h4 t h0 h8)
  have h15 : p 0 4 := Classical.byContradiction (fun t => c747 h t h7 h12 h8 h5 h11)
  exact c1798 h h2 h15 _x15 h10 h13 h14
theorem c8509 (_x13 : ¬ p 1 7) (_x26 : ¬ p 5 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h2 : ¬ p 0 3 := fun t => c8508 h t _x11 _x15
  have h3 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h4 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h5 : p 1 4 := Classical.byContradiction (fun t => c1119 h h1 h2 h3 t h4 _x26)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c8502 h t _x11 _x15)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c8488 h t _x11 _x15)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c1403 h h1 h2 t h4 _x13 h0)
  have h10 : p 3 7 := Classical.byContradiction (fun t => c1409 h h1 h2 t _x13 h4 _x26)
  have h11 : ¬ p 0 2 := fun t => c190 h h8 t _x15 h5 h6 h9
  have h12 : ¬ p 4 6 := fun t => c1366 h h7 h8 t h5 h6 h10
  have h13 : p 1 2 := Classical.byContradiction (fun t => c179 h h2 h11 t h4 h12 h3)
  have h14 : p 2 7 := Classical.byContradiction (fun t => c1025 h h1 h11 t _x13 h4 _x26)
  exact c670 h h7 h8 h9 h6 h13 h14
theorem c8510 (_x2 : ¬ p 0 2) (_x26 : ¬ p 5 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 7 := Classical.byContradiction (fun t => c8509 h t _x26 _x11 _x15)
  have h2 : ¬ p 2 6 := fun t => c8505 h t h1 _x26 _x11 _x15
  have h3 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h4 : ¬ p 0 3 := fun t => c8508 h t _x11 _x15
  have h5 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h6 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h7 : p 1 4 := Classical.byContradiction (fun t => c1119 h h3 h4 h5 t h6 _x26)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c8502 h t _x11 _x15)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c8488 h t _x11 _x15)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h11 : p 3 7 := Classical.byContradiction (fun t => c1839 h h4 _x2 h2 _x26 h0 t)
  have h12 : p 4 5 := Classical.byContradiction (fun t => c1559 h h4 _x2 h2 _x26 t h5)
  have h13 : ¬ p 4 6 := fun t => c1366 h h9 h10 t h7 h8 h11
  have h14 : ¬ p 0 4 := fun t => c1278 h h9 t h12 _x11 h8 h11
  have h15 : ¬ p 2 7 := fun t => c2238 h _x11 h8 h11 t _x15 h12
  exact c1919 h h14 _x2 h15 h0 _x26 h13
theorem c8511 (_x26 : ¬ p 5 6) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c8508 h t _x11 _x15
  have h2 : p 1 3 := Classical.byContradiction (fun t => c8502 h t _x11 _x15)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c8488 h t _x11 _x15)
  have h4 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h5 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h6 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h7 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c1119 h h4 h1 h5 t h6 _x26)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c8509 h t _x26 _x11 _x15)
  have h10 : ¬ p 2 6 := fun t => c8505 h t h9 _x26 _x11 _x15
  have h11 : p 0 2 := Classical.byContradiction (fun t => c8510 h t _x26 _x11 _x15)
  have h12 : ¬ p 4 5 := fun t => c858 h h3 h11 _x15 t _x11 h9
  have h13 : ¬ p 3 6 := fun t => c190 h h7 h11 _x15 h8 h2 t
  have h14 : ¬ p 3 7 := fun t => c310 h h3 h11 _x15 h8 h2 t
  have h15 : p 0 1 := Classical.byContradiction (fun t => c1103 h h1 t h6 _x26 h12 h5)
  have h16 : p 2 7 := Classical.byContradiction (fun t => c2629 h t h10 h13 h5 h12 h0)
  have h17 : ¬ p 4 6 := fun t => c930 h h7 h15 h9 h16 _x15 t
  have h18 : p 4 7 := Classical.byContradiction (fun t => c1987 h h4 h1 h14 t h17 _x26)
  have h19 : p 2 3 := Classical.byContradiction (fun t => c1569 h h4 h1 t h10 h17 h12)
  exact c254 h h3 h15 h2 h19 _x15 h18
theorem c8512 (_x10 : p 1 4) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c8511 h t _x11 _x15)
  have h2 : ¬ p 0 3 := fun t => c8508 h t _x11 _x15
  have h3 : p 1 3 := Classical.byContradiction (fun t => c8502 h t _x11 _x15)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c8488 h t _x11 _x15)
  have h5 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h6 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h7 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h8 : ¬ p 0 2 := fun t => c734 h h7 t _x15 _x10 _x11 h1
  have h9 : ¬ p 4 7 := fun t => c1510 h h4 h7 h1 _x11 _x10 t
  have h10 : p 2 3 := Classical.byContradiction (fun t => c1635 h h5 h8 t h6 h9 h0)
  have h11 : ¬ p 4 6 := fun t => c2092 h _x11 h3 h10 _x15 t h1
  have h12 : ¬ p 3 6 := fun t => c2128 h _x11 _x10 _x15 h10 t h1
  exact c1979 h h5 h2 h12 h11 h9 h0
theorem c8513 (_x2 : ¬ p 0 2) (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h2 : ¬ p 0 3 := fun t => c8508 h t _x11 _x15
  have h3 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h4 : ¬ p 1 4 := fun t => c8512 h t _x11 _x15
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1239 h h1 h2 h3 h4 t h0)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c8502 h t _x11 _x15)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c8488 h t _x11 _x15)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c8511 h t _x11 _x15)
  have h10 : ¬ p 3 7 := fun t => c1438 h h8 h6 h9 _x11 h7 t
  have h11 : ¬ p 1 6 := fun t => c8331 h t _x11 _x15
  have h12 : p 2 6 := Classical.byContradiction (fun t => c199 h h2 _x2 t h11 h4 h3)
  have h13 : ¬ p 4 7 := fun t => c2478 h h5 _x11 h9 h12 _x15 t
  have h14 : ¬ p 2 3 := fun t => c668 h h8 h6 h12 t h7 h5
  exact c8427 h h14 h4 h10 _x2 h9 h13 _x11 _x15
theorem c8514 (_x11 : p 1 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 3 4 := fun t => c8413 h t _x11 _x15
  have h3 : ¬ p 0 5 := fun t => c8458 h t _x11 _x15
  have h4 : p 0 7 := Classical.byContradiction (fun t => c8488 h t _x11 _x15)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c8502 h t _x11 _x15)
  have h6 : ¬ p 0 3 := fun t => c8508 h t _x11 _x15
  have h7 : p 5 6 := Classical.byContradiction (fun t => c8511 h t _x11 _x15)
  have h8 : ¬ p 3 7 := fun t => c1438 h h4 h1 h7 _x11 h5 t
  have h9 : ¬ p 1 4 := fun t => c8512 h t _x11 _x15
  have h10 : p 1 7 := Classical.byContradiction (fun t => c1239 h h3 h6 h2 h9 t h0)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c1191 h h3 t h9 h2 h8 h0)
  have h12 : p 0 2 := Classical.byContradiction (fun t => c8513 h t _x11 _x15)
  have h13 : ¬ p 2 3 := fun t => c422 h h1 h12 t h5 _x11 h7
  have h14 : ¬ p 4 5 := fun t => c858 h h4 h12 _x15 t _x11 h10
  have h15 : ¬ p 2 6 := fun t => c1022 h h4 h12 t h7 _x11 h10
  have h16 : ¬ p 4 6 := fun t => c708 h h12 h11 _x11 h7 t _x15
  exact c1569 h h3 h6 h13 h15 h16 h14
theorem c8515 (_x22 : ¬ p 3 7) (_x23 : ¬ p 4 5) (_x18 : p 2 7) (_x14 : ¬ p 2 3) (_x9 : p 1 3) (_x7 : p 0 7) (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c1195 h _x3 t _x10 _x23 h0 _x22)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c2171 h _x10 t _x14 _x22 h0 _x23)
  have h5 : ¬ p 3 6 := fun t => c670 h _x7 h2 t _x9 h4 _x18
  have h6 : p 4 6 := Classical.byContradiction (fun t => c2531 h h1 _x10 t h5 _x22 h0)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c2527 h t _x10 _x23 h0 _x22 h5)
  exact c926 h _x7 h3 h7 h6 _x15 _x18
theorem c8516 (_x14 : ¬ p 2 3) (_x9 : p 1 3) (_x2 : p 0 2) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1237 h t _x3 _x19 _x10 h1 h0)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c2255 h h1 _x10 _x19 _x14 t h0)
  have h5 : ¬ p 4 5 := fun t => c1968 h h2 h3 _x26 t _x15 h4
  have h6 : p 3 7 := Classical.byContradiction (fun t => c8515 h t h5 h4 _x14 _x9 h2 _x10 _x3 _x15)
  have h7 : ¬ p 1 6 := fun t => c644 h h3 _x2 h4 h6 _x9 t
  have h8 : ¬ p 3 5 := fun t => c1842 h h3 _x2 h4 h6 t _x26
  have h9 : p 2 6 := Classical.byContradiction (fun t => c2159 h h7 h1 h5 _x19 _x14 t)
  have h10 : ¬ p 1 2 := fun t => c666 h h2 h3 h9 t _x9 h6
  have h11 : p 4 7 := Classical.byContradiction (fun t => c2163 h h1 h10 _x14 _x19 t h0)
  have h12 : p 0 5 := Classical.byContradiction (fun t => c93 h t _x3 _x14 h10 _x10 h5)
  have h13 : p 4 6 := Classical.byContradiction (fun t => c2045 h h7 h10 _x14 h8 h5 t)
  exact c1916 h h12 _x2 h4 h11 h13 _x26
theorem c8517 (_x12 : ¬ p 1 6) (_x22 : p 3 7) (_x14 : p 2 3) (_x9 : p 1 3) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1237 h t _x3 _x19 _x10 h1 h0)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 4 6 := fun t => c1822 h h2 h3 t _x15 _x14 _x22
  have h5 : ¬ p 2 5 := fun t => c1894 h h2 h3 _x26 t _x14 _x22
  have h6 : p 0 5 := Classical.byContradiction (fun t => c1123 h t _x3 _x19 h4 _x12 h1)
  have h7 : ¬ p 2 6 := fun t => c1878 h h2 h6 _x26 t _x14 _x22
  have h8 : p 1 7 := Classical.byContradiction (fun t => c2457 h t _x10 h4 h7 h5 h0)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c2137 h _x12 _x10 _x19 t h5 h7)
  exact c1440 h h2 h3 _x26 h9 _x9 h8
theorem c8518 (_x22 : p 3 7) (_x9 : p 1 3) (_x2 : p 0 2) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 3 := Classical.byContradiction (fun t => c8516 h t _x9 _x2 _x19 _x10 _x26 _x3 _x15)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c8517 h t _x22 h1 _x9 _x19 _x10 _x26 _x3 _x15)
  have h4 : ¬ p 0 5 := fun t => c424 h t _x2 h1 _x9 h3 _x26
  have h5 : ¬ p 1 7 := fun t => c632 h h2 _x2 h1 _x22 t h3
  exact c1239 h h4 _x3 _x19 _x10 h5 h0
theorem c8519 (_x9 : p 1 3) (_x2 : p 0 2) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1237 h t _x3 _x19 _x10 h1 h0)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c8516 h t _x9 _x2 _x19 _x10 _x26 _x3 _x15)
  have h5 : ¬ p 3 7 := fun t => c8518 h t _x9 _x2 _x19 _x10 _x26 _x3 _x15
  have h6 : p 0 4 := Classical.byContradiction (fun t => c1259 h t _x3 h5 h0 h1 _x10)
  have h7 : ¬ p 1 6 := fun t => c236 h h3 h6 _x15 h4 _x9 t
  have h8 : ¬ p 1 7 := fun t => c356 h h2 h6 _x15 h4 _x9 t
  have h9 : ¬ p 3 5 := fun t => c1598 h h3 h6 _x15 h4 t _x26
  have h10 : p 4 6 := Classical.byContradiction (fun t => c2553 h h7 h1 h0 h5 _x19 t)
  have h11 : p 0 5 := Classical.byContradiction (fun t => c1239 h t _x3 _x19 _x10 h8 h0)
  have h12 : ¬ p 0 1 := fun t => c134 h h3 t _x9 h4 _x15 h10
  have h13 : ¬ p 2 7 := fun t => c1952 h h2 h11 _x26 h10 _x15 t
  have h14 : p 4 7 := Classical.byContradiction (fun t => c1211 h _x3 h12 h1 h0 t _x19)
  have h15 : p 2 5 := Classical.byContradiction (fun t => c519 h _x3 h12 h8 h13 t h9)
  exact c1966 h h2 h3 _x26 h15 _x15 h14
theorem c8520 (_x5 : p 0 5) (_x24 : p 4 6) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x22 : ¬ p 3 7) (_x14 : p 2 3) (_x9 : ¬ p 1 3) (_x2 : p 0 2) (_x7 : p 0 7) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 3 5 := fun t => c1598 h h1 _x4 _x15 _x14 t _x26
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : ¬ p 2 7 := fun t => c1952 h _x7 _x5 _x26 _x24 _x15 t
  have h5 : ¬ p 3 6 := fun t => c1600 h _x5 _x4 _x15 _x14 t _x26
  have h6 : p 2 6 := Classical.byContradiction (fun t => c2383 h _x12 _x9 h2 h0 h4 t)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c4865 h h3 _x26 h5 t _x24 _x5 h4 _x12 h0 _x2)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c2527 h _x12 _x10 t h0 _x22 h5)
  exact c1910 h _x7 _x2 h6 _x26 h8 h7
theorem c8521 (_x12 : ¬ p 1 6) (_x22 : ¬ p 3 7) (_x14 : p 2 3) (_x2 : p 0 2) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : p 0 4 := Classical.byContradiction (fun t => c1259 h t _x3 _x22 h0 h1 _x10)
  have h3 : ¬ p 1 3 := fun t => c8519 h t _x2 _x19 _x10 _x26 _x3 _x15
  have h4 : p 0 7 := Classical.byContradiction (fun t => c1237 h t _x3 _x19 _x10 h1 h0)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c2553 h _x12 h1 h0 _x22 _x19 t)
  have h7 : ¬ p 0 5 := fun t => c8520 h t h6 _x12 h2 _x22 _x14 h3 _x2 h4 _x10 _x26 _x15
  have h8 : p 4 7 := Classical.byContradiction (fun t => c1257 h h7 _x3 _x22 t _x10 h1)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c1239 h h7 _x3 _x19 _x10 t h0)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c1191 h h7 t _x10 _x19 _x22 h0)
  have h11 : ¬ p 2 5 := fun t => c1966 h h4 h5 _x26 t _x15 h8
  have h12 : ¬ p 2 7 := fun t => c6592 h h9 h11 h1 h2 h3 t _x3 h10 _x15 h6
  exact c2259 h h1 _x10 _x19 _x22 h12 h11
theorem c8522 (_x5 : ¬ p 0 5) (_x12 : p 1 6) (_x22 : ¬ p 3 7) (_x2 : p 0 2) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c1257 h _x5 _x3 _x22 t _x10 h1)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1239 h _x5 _x3 _x19 _x10 t h0)
  exact c944 h h2 _x2 _x15 h3 h4 _x12
theorem c8523 (_x22 : ¬ p 3 7) (_x14 : p 2 3) (_x2 : p 0 2) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1237 h t _x3 _x19 _x10 h1 h0)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c1259 h t _x3 _x22 h0 h1 _x10)
  have h5 : ¬ p 3 5 := fun t => c1598 h h3 h4 _x15 _x14 t _x26
  have h6 : p 1 6 := Classical.byContradiction (fun t => c8521 h t _x22 _x14 _x2 _x19 _x10 _x26 _x3 _x15)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c8522 h t h6 _x22 _x2 _x19 _x10 _x3 _x15)
  have h8 : ¬ p 1 2 := fun t => c768 h h7 h4 _x15 t h6 _x26
  have h9 : ¬ p 3 6 := fun t => c1600 h h7 h4 _x15 _x14 t _x26
  have h10 : p 2 7 := Classical.byContradiction (fun t => c2205 h _x10 h8 t h0 h5 _x19)
  have h11 : p 4 6 := Classical.byContradiction (fun t => c2531 h h1 _x10 t h9 _x22 h0)
  exact c1952 h h2 h7 _x26 h11 _x15 h10
theorem c8524 (_x14 : p 2 3) (_x2 : p 0 2) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 3 := fun t => c8519 h t _x2 _x19 _x10 _x26 _x3 _x15
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1237 h t _x3 _x19 _x10 h2 h0)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 3 7 := Classical.byContradiction (fun t => c8523 h t _x14 _x2 _x19 _x10 _x26 _x3 _x15)
  have h6 : ¬ p 2 5 := fun t => c1894 h h3 h4 _x26 t _x14 h5
  have h7 : ¬ p 4 6 := fun t => c1822 h h3 h4 t _x15 _x14 h5
  have h8 : p 2 6 := Classical.byContradiction (fun t => c2107 h h2 h1 _x19 h7 t h6)
  have h9 : ¬ p 0 5 := fun t => c1878 h h3 t _x26 h8 _x14 h5
  have h10 : p 1 6 := Classical.byContradiction (fun t => c1123 h h9 _x3 _x19 h7 t h2)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c101 h h9 _x3 _x19 _x10 t h6)
  exact c662 h h3 h4 h10 h11 _x14 h5
theorem c8525 (_x5 : ¬ p 0 5) (_x12 : p 1 6) (_x9 : ¬ p 1 3) (_x2 : p 0 2) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c1239 h _x5 _x3 _x19 _x10 t h0)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c1227 h _x5 _x3 _x9 _x10 t h0)
  exact c944 h h1 _x2 _x15 h3 h2 _x12
theorem c8526 (_x12 : p 1 6) (_x2 : p 0 2) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1237 h t _x3 _x19 _x10 h1 h0)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 2 3 := fun t => c8524 h t _x2 _x19 _x10 _x26 _x3 _x15
  have h5 : p 2 7 := Classical.byContradiction (fun t => c2255 h h1 _x10 _x19 h4 t h0)
  have h6 : ¬ p 4 5 := fun t => c1968 h h2 h3 _x26 t _x15 h5
  have h7 : ¬ p 1 3 := fun t => c8519 h t _x2 _x19 _x10 _x26 _x3 _x15
  have h8 : p 0 5 := Classical.byContradiction (fun t => c8525 h t _x12 h7 _x2 _x19 _x10 _x3 _x15)
  have h9 : ¬ p 1 2 := fun t => c1038 h h2 h8 _x26 _x12 t h5
  have h10 : ¬ p 1 7 := fun t => c1026 h h8 _x2 h5 t _x12 _x26
  exact c2161 h h10 h9 h4 _x19 h6 h0
theorem c8527 (_x5 : p 0 5) (_x22 : p 3 7) (_x17 : p 2 6) (_x18 : p 2 7) (_x9 : ¬ p 1 3) (_x2 : p 0 2) (_x7 : p 0 7) (_x26 : p 5 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : ¬ p 3 6 := fun t => c1844 h _x5 _x2 _x18 _x22 t _x26
  have h3 : ¬ p 4 6 := fun t => c1952 h _x7 _x5 _x26 t _x15 _x18
  have h4 : ¬ p 4 7 := fun t => c1950 h _x7 _x5 _x26 _x17 _x15 t
  exact c2507 h h1 _x9 h2 h3 h4 h0
theorem c8528 (_x22 : p 3 7) (_x2 : p 0 2) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1237 h t _x3 _x19 _x10 h1 h0)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 2 3 := fun t => c8524 h t _x2 _x19 _x10 _x26 _x3 _x15
  have h5 : p 2 7 := Classical.byContradiction (fun t => c2255 h h1 _x10 _x19 h4 t h0)
  have h6 : ¬ p 4 5 := fun t => c1968 h h2 h3 _x26 t _x15 h5
  have h7 : ¬ p 1 6 := fun t => c8526 h t _x2 _x19 _x10 _x26 _x3 _x15
  have h8 : p 2 6 := Classical.byContradiction (fun t => c2159 h h7 h1 h6 _x19 h4 t)
  have h9 : ¬ p 1 3 := fun t => c8519 h t _x2 _x19 _x10 _x26 _x3 _x15
  have h10 : ¬ p 0 5 := fun t => c8527 h t _x22 h8 h5 h9 _x2 h2 _x26 _x15
  have h11 : p 4 6 := Classical.byContradiction (fun t => c1123 h h10 _x3 _x19 t h7 h1)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c1133 h h10 _x3 t h7 _x10 h6)
  exact c1758 h h2 _x2 _x15 h11 h12 _x22
theorem c8529 (_x2 : p 0 2) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1237 h t _x3 _x19 _x10 h1 h0)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 2 3 := fun t => c8524 h t _x2 _x19 _x10 _x26 _x3 _x15
  have h5 : p 2 7 := Classical.byContradiction (fun t => c2255 h h1 _x10 _x19 h4 t h0)
  have h6 : ¬ p 4 5 := fun t => c1968 h h2 h3 _x26 t _x15 h5
  have h7 : ¬ p 1 6 := fun t => c8526 h t _x2 _x19 _x10 _x26 _x3 _x15
  have h8 : ¬ p 3 7 := fun t => c8528 h t _x2 _x19 _x10 _x26 _x3 _x15
  have h9 : p 4 6 := Classical.byContradiction (fun t => c2553 h h7 h1 h0 h8 _x19 t)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c1195 h _x3 t _x10 h6 h0 h8)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c2171 h _x10 t h4 h8 h0 h6)
  have h12 : ¬ p 0 5 := fun t => c1952 h h2 t _x26 h9 _x15 h5
  have h13 : ¬ p 4 7 := fun t => c916 h h3 h10 h11 h5 t h9
  exact c1257 h h12 _x3 h8 h13 _x10 h1
theorem c8530 (_x5 : ¬ p 0 5) (_x12 : ¬ p 1 6) (_x25 : ¬ p 4 7) (_x2 : ¬ p 0 2) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : p 0 1 := Classical.byContradiction (fun t => c1211 h _x3 t h1 h0 _x25 _x19)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c1123 h _x5 _x3 _x19 t _x12 h1)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c1227 h _x5 _x3 t _x10 _x25 h0)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c65 h _x5 _x2 t _x19 _x10 h1)
  exact c134 h h3 h2 h5 h6 _x15 h4
theorem c8531 (_x12 : ¬ p 1 6) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1237 h t _x3 _x19 _x10 h1 h0)
  have h4 : ¬ p 0 2 := fun t => c8529 h t _x19 _x10 _x26 _x3 _x15
  have h5 : p 2 5 := Classical.byContradiction (fun t => c79 h _x3 h4 t h1 _x10 _x19)
  have h6 : ¬ p 4 7 := fun t => c1966 h h3 h2 _x26 h5 _x15 t
  have h7 : p 0 1 := Classical.byContradiction (fun t => c1211 h _x3 t h1 h0 h6 _x19)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c199 h _x3 h4 t _x12 _x10 _x19)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c2555 h _x12 h1 h0 h6 _x19 t)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c8530 h t _x12 h6 h4 _x19 _x10 _x3 _x15)
  have h11 : ¬ p 3 7 := fun t => c1870 h h3 h10 h5 h8 h9 t
  have h12 : p 1 2 := Classical.byContradiction (fun t => c535 h _x3 h4 t h1 h0 h11)
  have h13 : p 4 6 := Classical.byContradiction (fun t => c2553 h _x12 h1 h0 h11 _x19 t)
  exact c676 h h10 h7 h12 _x15 h13 _x26
theorem c8532 (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1237 h t _x3 _x19 _x10 h1 h0)
  have h4 : ¬ p 0 2 := fun t => c8529 h t _x19 _x10 _x26 _x3 _x15
  have h5 : p 2 5 := Classical.byContradiction (fun t => c79 h _x3 h4 t h1 _x10 _x19)
  have h6 : ¬ p 4 7 := fun t => c1966 h h3 h2 _x26 h5 _x15 t
  have h7 : p 0 1 := Classical.byContradiction (fun t => c1211 h _x3 t h1 h0 h6 _x19)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c8531 h t _x19 _x10 _x26 _x3 _x15)
  have h9 : ¬ p 2 7 := fun t => c998 h h3 h7 h8 _x26 h5 t
  have h10 : ¬ p 0 4 := fun t => c718 h t h7 h8 _x26 h5 _x15
  exact c875 h h10 h4 h9 h0 h1 _x10
theorem c8533 (_x16 : p 2 5) (_x1 : p 0 1) (_x7 : p 0 7) (_x2 : ¬ p 0 2) (_x12 : p 1 6) (_x19 : p 3 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : ¬ p 1 3 := fun t => c2102 h _x12 t _x19 _x15 _x16 _x26
  have h3 : ¬ p 2 7 := fun t => c998 h _x7 _x1 _x12 _x26 _x16 t
  exact c563 h _x3 _x2 h3 h0 h1 h2
theorem c8534 (_x18 : ¬ p 2 7) (_x25 : ¬ p 4 7) (_x2 : ¬ p 0 2) (_x12 : p 1 6) (_x19 : p 3 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x11 : ¬ p 1 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 5 := Classical.byContradiction (fun t => c873 h t _x2 _x18 _x25 _x10 _x11)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c323 h _x3 _x2 _x18 _x25 _x10 t)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c875 h t _x2 _x18 h0 _x11 _x10)
  exact c1152 h h1 h3 _x19 h2 _x12 _x26
theorem c8535 (_x1 : p 0 1) (_x18 : p 2 7) (_x7 : p 0 7) (_x2 : ¬ p 0 2) (_x12 : p 1 6) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h1 : ¬ p 4 5 := fun t => c1968 h _x7 h0 _x26 t _x15 _x18
  have h2 : p 3 4 := Classical.byContradiction (fun t => c8532 h t _x10 _x26 _x3 _x15)
  have h3 : ¬ p 2 5 := fun t => c8533 h t _x1 _x7 _x2 _x12 h2 _x26 _x3 _x15
  have h4 : ¬ p 1 3 := fun t => c258 h _x7 _x1 t h2 _x15 _x18
  exact c83 h _x3 _x2 h3 h1 _x10 h4
theorem c8536 (_x25 : ¬ p 4 7) (_x7 : p 0 7) (_x2 : ¬ p 0 2) (_x12 : p 1 6) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 4 := Classical.byContradiction (fun t => c8532 h t _x10 _x26 _x3 _x15)
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c8534 h t _x25 _x2 _x12 h1 _x10 _x26 _x3 h2)
  have h5 : ¬ p 3 6 := fun t => c1820 h _x7 h3 t h1 _x15 h4
  have h6 : ¬ p 4 5 := fun t => c1968 h _x7 h3 _x26 t _x15 h4
  have h7 : ¬ p 0 1 := fun t => c8535 h t h4 _x7 _x2 _x12 _x10 _x26 _x3 _x15
  have h8 : p 3 7 := Classical.byContradiction (fun t => c1195 h _x3 h7 _x10 h6 h0 t)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c1199 h _x3 h7 _x10 _x25 h0 t)
  have h10 : p 4 6 := Classical.byContradiction (fun t => c1087 h _x3 h7 h2 h6 t h5)
  exact c2606 h h4 _x15 h10 _x26 h9 h8
theorem c8537 (_x7 : p 0 7) (_x2 : ¬ p 0 2) (_x12 : p 1 6) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 4 := Classical.byContradiction (fun t => c8532 h t _x10 _x26 _x3 _x15)
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c8536 h t _x7 _x2 _x12 _x10 _x26 _x3 _x15)
  have h5 : ¬ p 1 3 := fun t => c1358 h _x7 h3 _x12 t h1 h4
  have h6 : ¬ p 2 5 := fun t => c1966 h _x7 h3 _x26 t _x15 h4
  have h7 : p 2 7 := Classical.byContradiction (fun t => c563 h _x3 _x2 t h0 h2 h5)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c83 h _x3 _x2 h6 t _x10 h5)
  exact c1968 h _x7 h3 _x26 h8 _x15 h7
theorem c8538 (_x23 : p 4 5) (_x25 : p 4 7) (_x18 : p 2 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x12 : p 1 6) (_x19 : p 3 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : ¬ p 1 2 := fun t => c2442 h _x12 t _x18 _x25 _x23 _x26
  have h4 : ¬ p 1 7 := fun t => c2496 h t _x12 _x26 _x23 _x15 _x18
  have h5 : p 3 7 := Classical.byContradiction (fun t => c535 h _x3 _x2 h3 h1 h0 t)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c573 h _x7 _x3 t h3 h1 h0)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c539 h _x3 _x2 h3 h4 h0 t)
  have h8 : ¬ p 1 3 := fun t => c2514 h _x12 t h5 _x25 _x23 _x26
  have h9 : ¬ p 2 6 := fun t => c2640 h _x18 t _x26 _x23 _x19 h5
  have h10 : ¬ p 4 6 := fun t => c2606 h _x18 _x15 t _x26 h7 h5
  have h11 : ¬ p 0 4 := fun t => c1598 h h2 t _x15 h6 h7 _x26
  exact c207 h h11 _x3 h8 h3 h9 h10
theorem c8539 (_x25 : p 4 7) (_x18 : p 2 7) (_x2 : ¬ p 0 2) (_x12 : p 1 6) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 7 := fun t => c8537 h t _x2 _x12 _x10 _x26 _x3 _x15
  have h2 : p 3 4 := Classical.byContradiction (fun t => c8532 h t _x10 _x26 _x3 _x15)
  have h3 : ¬ p 4 5 := fun t => c8538 h t _x25 _x18 h1 _x2 _x12 h2 _x26 _x3 _x15
  have h4 : p 1 3 := Classical.byContradiction (fun t => c1225 h h1 _x3 t _x10 h3 h0)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c841 h h1 _x2 t _x10 h3 h0)
  have h6 : ¬ p 2 6 := fun t => c2312 h _x12 h4 h2 _x25 _x18 t
  have h7 : ¬ p 3 5 := fun t => c2054 h _x12 h5 _x15 h2 t _x26
  have h8 : ¬ p 3 6 := fun t => c2302 h _x12 h5 _x18 _x25 h2 t
  exact c1833 h h1 _x2 h6 h8 h7 h0
theorem c8540 (_x18 : p 2 7) (_x2 : ¬ p 0 2) (_x12 : p 1 6) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 7 := fun t => c8537 h t _x2 _x12 _x10 _x26 _x3 _x15
  have h2 : p 3 4 := Classical.byContradiction (fun t => c8532 h t _x10 _x26 _x3 _x15)
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : ¬ p 4 7 := fun t => c8539 h t _x18 _x2 _x12 _x10 _x26 _x3 _x15
  have h5 : p 3 5 := Classical.byContradiction (fun t => c1245 h h1 _x3 t h3 _x10 h4)
  have h6 : ¬ p 1 2 := fun t => c2054 h _x12 t _x15 h2 h5 _x26
  have h7 : p 3 7 := Classical.byContradiction (fun t => c535 h _x3 _x2 h6 h3 h0 t)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c843 h t _x2 h6 _x10 h4 h0)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c847 h t _x2 h6 h3 h0 h4)
  exact c1724 h h8 h9 _x15 _x18 h7 h5
theorem c8541 (_x2 : ¬ p 0 2) (_x12 : p 1 6) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 4 := Classical.byContradiction (fun t => c8532 h t _x10 _x26 _x3 _x15)
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 0 7 := fun t => c8537 h t _x2 _x12 _x10 _x26 _x3 _x15
  have h5 : ¬ p 2 7 := fun t => c8540 h t _x2 _x12 _x10 _x26 _x3 _x15
  have h6 : p 1 3 := Classical.byContradiction (fun t => c563 h _x3 _x2 h5 h0 h2 t)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c875 h t _x2 h5 h0 h2 _x10)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c8534 h h5 t _x2 _x12 h1 _x10 _x26 _x3 h2)
  have h9 : ¬ p 2 5 := fun t => c2102 h _x12 h6 h1 _x15 t _x26
  have h10 : ¬ p 2 3 := fun t => c236 h h3 h7 _x15 t h6 _x12
  have h11 : ¬ p 3 7 := fun t => c1356 h h3 h7 h8 t h6 _x12
  have h12 : p 0 1 := Classical.byContradiction (fun t => c507 h _x3 t h2 h9 h5 h11)
  have h13 : p 1 7 := Classical.byContradiction (fun t => c577 h h4 _x3 h10 h9 h2 t)
  have h14 : ¬ p 3 6 := fun t => c1318 h h3 h12 h13 h8 h1 t
  have h15 : ¬ p 3 5 := fun t => c1102 h h7 h12 _x12 _x26 t h1
  have h16 : ¬ p 2 6 := fun t => c138 h h3 h12 h6 h1 _x15 t
  exact c1833 h h4 _x2 h16 h14 h15 h0
theorem c8542 (_x7 : ¬ p 0 7) (_x4 : p 0 4) (_x18 : ¬ p 2 7) (_x9 : ¬ p 1 3) (_x20 : ¬ p 3 5) (_x12 : p 1 6) (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c1225 h _x7 _x3 _x9 _x10 t h0)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c581 h _x7 _x3 _x20 h1 t _x18)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c569 h _x7 _x3 _x9 h1 t _x18)
  exact c776 h h2 _x4 h3 h5 h4 _x12
theorem c8543 (_x25 : p 4 7) (_x18 : ¬ p 2 7) (_x12 : p 1 6) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 4 := Classical.byContradiction (fun t => c8532 h t _x10 _x26 _x3 _x15)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c8541 h t _x12 _x10 _x26 _x3 _x15)
  have h4 : ¬ p 1 3 := fun t => c194 h h2 h3 _x15 h1 t _x12
  have h5 : ¬ p 3 5 := fun t => c1526 h h2 h3 _x15 h1 t _x26
  have h6 : ¬ p 1 7 := fun t => c944 h h2 h3 _x15 _x25 t _x12
  have h7 : p 0 4 := Classical.byContradiction (fun t => c1251 h t _x3 h5 h0 h6 _x10)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c8542 h t h7 _x18 h4 h5 _x12 _x10 _x3 _x15)
  have h9 : ¬ p 1 2 := fun t => c974 h h8 h2 _x12 t _x15 _x25
  have h10 : ¬ p 2 5 := fun t => c1966 h h8 h2 _x26 t _x15 _x25
  have h11 : p 0 5 := Classical.byContradiction (fun t => c567 h t _x3 h4 h9 _x18 h0)
  have h12 : ¬ p 2 6 := fun t => c7956 h h9 h4 _x12 _x18 h10 _x25 h5 _x3 t _x15
  have h13 : p 3 6 := Classical.byContradiction (fun t => c2385 h h6 h4 t h12 h10 h0)
  exact c2022 h h8 h11 _x26 h13 h1 _x25
theorem c8544 (_x18 : ¬ p 2 7) (_x12 : p 1 6) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 4 := Classical.byContradiction (fun t => c8532 h t _x10 _x26 _x3 _x15)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c8541 h t _x12 _x10 _x26 _x3 _x15)
  have h4 : ¬ p 1 3 := fun t => c194 h h2 h3 _x15 h1 t _x12
  have h5 : ¬ p 3 5 := fun t => c1526 h h2 h3 _x15 h1 t _x26
  have h6 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h7 : ¬ p 4 7 := fun t => c8543 h t _x18 _x12 _x10 _x26 _x3 _x15
  have h8 : p 2 3 := Classical.byContradiction (fun t => c2265 h h6 _x10 h7 _x18 t h5)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c1231 h t _x3 h4 h6 h0 h7)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c2231 h _x10 h4 h5 t _x18 h7)
  exact c1606 h h2 h9 h1 h8 h10 _x26
theorem c8545 (_x16 : p 2 5) (_x4 : p 0 4) (_x18 : p 2 7) (_x20 : ¬ p 3 5) (_x12 : p 1 6) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h1 : ¬ p 1 7 := fun t => c964 h h0 _x4 _x15 _x18 t _x12
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : ¬ p 4 7 := fun t => c1936 h h0 _x4 t _x18 _x16 _x26
  exact c8063 h _x26 _x16 h2 h1 _x12 h3 _x20 _x3 _x15
theorem c8546 (_x25 : ¬ p 4 7) (_x18 : p 2 7) (_x9 : ¬ p 1 3) (_x20 : ¬ p 3 5) (_x12 : p 1 6) (_x19 : p 3 4) (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1245 h t _x3 _x20 h1 _x10 _x25)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c1199 h _x3 t _x10 _x25 h0 _x20)
  have h5 : ¬ p 3 6 := fun t => c1820 h h3 h2 t _x19 _x15 _x18
  have h6 : ¬ p 4 6 := fun t => c926 h h3 h4 _x12 t _x15 _x18
  exact c2507 h h1 _x9 h5 h6 _x25 h0
theorem c8547 (_x4 : p 0 4) (_x12 : p 1 6) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c8544 h t _x12 _x10 _x26 _x3 _x15)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c8541 h t _x12 _x10 _x26 _x3 _x15)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c8532 h t _x10 _x26 _x3 _x15)
  have h4 : ¬ p 3 5 := fun t => c1526 h h0 h2 _x15 h3 t _x26
  have h5 : ¬ p 1 3 := fun t => c194 h h0 h2 _x15 h3 t _x12
  have h6 : p 4 7 := Classical.byContradiction (fun t => c8546 h t h1 h5 h4 _x12 h3 _x10 _x3 _x15)
  have h7 : ¬ p 4 5 := fun t => c1914 h h0 h2 h1 h6 t _x26
  have h8 : ¬ p 3 6 := fun t => c1774 h h0 h2 h1 h6 h3 t
  have h9 : ¬ p 2 5 := fun t => c8545 h t _x4 h1 h4 _x12 _x26 _x3 _x15
  have h10 : ¬ p 1 2 := fun t => c972 h h0 _x4 h6 h1 t _x12
  have h11 : p 4 6 := Classical.byContradiction (fun t => c2071 h h5 h10 h9 h7 t h8)
  have h12 : p 2 6 := Classical.byContradiction (fun t => c2079 h _x10 h10 t h8 h4 h7)
  have h13 : ¬ p 3 7 := fun t => c1770 h h0 h2 h1 t h3 h11
  exact c7967 h h10 h13 h5 _x12 h9 h6 _x3 h12 _x15
theorem c8548 (_x12 : p 1 6) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 4 := Classical.byContradiction (fun t => c8532 h t _x10 _x26 _x3 _x15)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c8541 h t _x12 _x10 _x26 _x3 _x15)
  have h4 : ¬ p 3 5 := fun t => c1526 h h2 h3 _x15 h1 t _x26
  have h5 : ¬ p 1 3 := fun t => c194 h h2 h3 _x15 h1 t _x12
  have h6 : p 2 7 := Classical.byContradiction (fun t => c8544 h t _x12 _x10 _x26 _x3 _x15)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c8546 h t h6 h5 h4 _x12 h1 _x10 _x3 _x15)
  have h8 : ¬ p 4 5 := fun t => c1914 h h2 h3 h6 h7 t _x26
  have h9 : ¬ p 0 4 := fun t => c8547 h t _x12 _x10 _x26 _x3 _x15
  have h10 : ¬ p 1 7 := fun t => c944 h h2 h3 _x15 h7 t _x12
  exact c1235 h h9 _x3 h5 h10 h0 h8
theorem c8549 (_x2 : p 0 2) (_x25 : p 4 7) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c8548 h t _x10 _x26 _x3 _x15
  have h2 : p 3 4 := Classical.byContradiction (fun t => c8532 h t _x10 _x26 _x3 _x15)
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 3 6 := fun t => c1774 h h4 _x2 _x18 _x25 h2 t
  have h6 : ¬ p 4 5 := fun t => c1914 h h4 _x2 _x18 _x25 t _x26
  have h7 : p 3 7 := Classical.byContradiction (fun t => c2527 h h1 _x10 h6 h0 t h5)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c1135 h t _x3 h5 h1 h3 h6)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1133 h t _x3 h5 h1 _x10 h6)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1401 h t _x3 h5 h1 h3 h0)
  have h11 : ¬ p 2 6 := fun t => c1816 h h10 h4 t _x15 h2 h7
  have h12 : ¬ p 4 6 := fun t => c1770 h h4 _x2 _x18 h7 h2 t
  have h13 : ¬ p 2 5 := fun t => c1936 h h4 h8 _x25 _x18 t _x26
  have h14 : p 1 3 := Classical.byContradiction (fun t => c3755 h h5 h3 h11 h0 h13 _x10 h7 h2 t h9 _x2)
  have h15 : ¬ p 1 7 := fun t => c314 h h10 _x2 _x15 h2 h14 t
  exact c2457 h h15 _x10 h12 h11 h13 h0
theorem c8550 (_x4 : p 0 4) (_x1 : ¬ p 0 1) (_x9 : p 1 3) (_x17 : p 2 6) (_x25 : p 4 7) (_x18 : p 2 7) (_x19 : p 3 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x6 : p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 5 := fun t => c1936 h _x6 _x4 _x25 _x18 t _x26
  have h2 : ¬ p 3 7 := fun t => c1804 h _x6 _x4 _x19 t _x18 _x17
  have h3 : ¬ p 1 2 := fun t => c238 h _x6 _x4 _x19 _x9 t _x17
  exact c487 h _x3 _x1 h3 h1 h0 h2
theorem c8551 (_x9 : p 1 3) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c8548 h t _x10 _x26 _x3 _x15
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : ¬ p 0 2 := fun t => c8549 h t _x25 _x18 _x10 _x26 _x3 _x15
  have h4 : p 2 6 := Classical.byContradiction (fun t => c439 h _x3 h3 t h1 h2 _x20)
  have h5 : p 3 4 := Classical.byContradiction (fun t => c8532 h t _x10 _x26 _x3 _x15)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : ¬ p 0 1 := fun t => c138 h h6 t _x9 h5 _x15 h4
  have h8 : ¬ p 0 4 := fun t => c8550 h t h7 _x9 h4 _x25 _x18 h5 _x26 _x3 h6
  have h9 : p 1 7 := Classical.byContradiction (fun t => c1251 h h8 _x3 _x20 h0 t _x10)
  have h10 : p 4 6 := Classical.byContradiction (fun t => c1127 h h8 _x3 _x20 h2 h1 t)
  exact c2310 h h9 _x9 h5 h10 h4 _x18
theorem c8552 (_x4 : ¬ p 0 4) (_x9 : ¬ p 1 3) (_x2 : ¬ p 0 2) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x12 : ¬ p 1 6) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x11 : ¬ p 1 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 5 := Classical.byContradiction (fun t => c81 h _x4 _x2 t _x20 _x9 _x10)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c1127 h _x4 _x3 _x20 _x11 _x12 t)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c1259 h _x4 _x3 t h0 _x11 _x10)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c67 h _x4 _x2 t _x20 _x11 _x10)
  exact c2588 h h1 h4 h3 _x25 h2 _x26
theorem c8553 (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c8548 h t _x10 _x26 _x3 _x15
  have h2 : p 3 4 := Classical.byContradiction (fun t => c8532 h t _x10 _x26 _x3 _x15)
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 0 2 := fun t => c8549 h t _x25 _x18 _x10 _x26 _x3 _x15
  have h6 : p 2 6 := Classical.byContradiction (fun t => c439 h _x3 h5 t h1 h3 _x20)
  have h7 : ¬ p 1 3 := fun t => c8551 h t _x25 _x20 _x18 _x10 _x26 _x3 _x15
  have h8 : p 0 4 := Classical.byContradiction (fun t => c8552 h t h7 h5 _x25 _x20 h1 _x10 _x26 _x3 h3)
  have h9 : ¬ p 2 5 := fun t => c1936 h h4 h8 _x25 _x18 t _x26
  have h10 : ¬ p 3 7 := fun t => c1804 h h4 h8 h2 t _x18 h6
  have h11 : p 3 6 := Classical.byContradiction (fun t => c431 h _x3 h5 h9 h3 h1 t)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c555 h _x3 h5 h9 h0 t h7)
  have h13 : p 1 2 := Classical.byContradiction (fun t => c535 h _x3 h5 t h3 h0 h10)
  exact c2290 h h12 h13 h6 h11 h2 _x25
theorem c8554 (_x20 : ¬ p 3 5) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c8548 h t _x10 _x26 _x3 _x15
  have h2 : p 3 4 := Classical.byContradiction (fun t => c8532 h t _x10 _x26 _x3 _x15)
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 4 7 := fun t => c8553 h t _x20 _x18 _x10 _x26 _x3 _x15
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1245 h t _x3 _x20 h3 _x10 h5)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c2539 h h1 _x10 h5 h0 _x20 t)
  exact c1820 h h6 h4 h7 h2 _x15 _x18
theorem c8555 (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c8532 h t _x10 _x26 _x3 _x15)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c8554 h t _x18 _x10 _x26 _x3 _x15)
  have h3 : ¬ p 0 2 := fun t => c1526 h h1 t _x15 h0 h2 _x26
  have h4 : ¬ p 1 6 := fun t => c8548 h t _x10 _x26 _x3 _x15
  have h5 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h6 : p 2 6 := Classical.byContradiction (fun t => c945 h _x7 h3 t h4 _x10 _x25)
  have h7 : ¬ p 0 5 := fun t => c1628 h h1 t h2 h0 _x15 h6
  have h8 : p 3 7 := Classical.byContradiction (fun t => c1257 h h7 _x3 t _x25 _x10 h5)
  have h9 : p 4 6 := Classical.byContradiction (fun t => c1485 h _x7 h7 h5 h4 t _x25)
  exact c2606 h _x18 _x15 h9 _x26 h2 h8
theorem c8556 (_x7 : p 0 7) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c8554 h t _x18 _x10 _x26 _x3 _x15)
  have h1 : ¬ p 1 6 := fun t => c8548 h t _x10 _x26 _x3 _x15
  have h2 : p 3 4 := Classical.byContradiction (fun t => c8532 h t _x10 _x26 _x3 _x15)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 3 6 := fun t => c1820 h _x7 h3 t h2 _x15 _x18
  have h5 : ¬ p 4 5 := fun t => c1968 h _x7 h3 _x26 t _x15 _x18
  have h6 : ¬ p 0 5 := fun t => c1748 h _x7 t h0 h2 _x15 _x18
  exact c1133 h h6 _x3 h4 h1 _x10 h5
theorem c8557 (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c8548 h t _x10 _x26 _x3 _x15
  have h2 : p 3 4 := Classical.byContradiction (fun t => c8532 h t _x10 _x26 _x3 _x15)
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c8554 h t _x18 _x10 _x26 _x3 _x15)
  have h6 : ¬ p 0 2 := fun t => c1526 h h4 t _x15 h2 h5 _x26
  have h7 : ¬ p 0 7 := fun t => c8556 h t _x18 _x10 _x26 _x3 _x15
  have h8 : p 2 6 := Classical.byContradiction (fun t => c1017 h h7 h6 t h1 h3 h0)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c8555 h h7 t _x18 _x10 _x26 _x3 _x15)
  exact c2638 h _x18 h8 _x26 h5 h2 h9
theorem c8558 (_x20 : p 3 5) (_x25 : p 4 7) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 7 := fun t => c8557 h t _x10 _x26 _x3 _x15
  have h2 : ¬ p 1 6 := fun t => c8548 h t _x10 _x26 _x3 _x15
  have h3 : p 3 4 := Classical.byContradiction (fun t => c8532 h t _x10 _x26 _x3 _x15)
  have h4 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 0 2 := fun t => c1526 h h5 t _x15 h3 _x20 _x26
  have h7 : ¬ p 0 7 := fun t => c2038 h t h5 _x26 _x20 h3 _x25
  have h8 : p 1 3 := Classical.byContradiction (fun t => c563 h _x3 h6 h1 h0 h4 t)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c875 h t h6 h1 h0 h4 _x10)
  have h10 : p 2 6 := Classical.byContradiction (fun t => c1017 h h7 h6 t h2 h4 h0)
  have h11 : ¬ p 0 1 := fun t => c138 h h5 t h8 h3 _x15 h10
  have h12 : ¬ p 2 3 := fun t => c1598 h h5 h9 _x15 t _x20 _x26
  exact c513 h _x3 h11 h4 h0 h1 h12
theorem c8559 (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x8 : p 1 2) (_x20 : ¬ p 3 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x19 : p 3 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x11 : ¬ p 1 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c439 h _x3 _x2 t _x12 _x11 _x20)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c563 h _x3 _x2 _x18 h0 _x11 t)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c811 h _x2 _x1 _x10 t h0 _x18)
  exact c2088 h h2 _x8 h1 _x26 h3 _x19
theorem c8560 (_x7 : ¬ p 0 7) (_x25 : p 4 7) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 5 := fun t => c8558 h t _x25 _x10 _x26 _x3 _x15
  have h2 : ¬ p 2 7 := fun t => c8557 h t _x10 _x26 _x3 _x15
  have h3 : ¬ p 1 6 := fun t => c8548 h t _x10 _x26 _x3 _x15
  have h4 : p 3 4 := Classical.byContradiction (fun t => c8532 h t _x10 _x26 _x3 _x15)
  have h5 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c1401 h _x7 _x3 t h3 h5 h0)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c581 h _x7 _x3 h1 h5 t h2)
  have h9 : ¬ p 0 1 := fun t => c126 h h6 t h8 _x15 h4 h7
  have h10 : p 2 3 := Classical.byContradiction (fun t => c509 h _x7 h9 h5 h1 t h2)
  have h11 : p 0 2 := Classical.byContradiction (fun t => c8559 h t h9 h8 h1 h2 h3 h4 _x10 _x26 _x3 h5)
  have h12 : ¬ p 3 7 := fun t => c1760 h h6 h11 _x15 _x25 t h7
  have h13 : ¬ p 4 5 := fun t => c1514 h h6 h11 h10 h4 t _x26
  exact c1195 h _x3 h9 _x10 h13 h0 h12
theorem c8561 (_x1 : ¬ p 0 1) (_x16 : ¬ p 2 5) (_x7 : p 0 7) (_x20 : ¬ p 3 5) (_x25 : p 4 7) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x19 : p 3 4) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c513 h _x3 _x1 h1 h0 _x18 t)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c399 h _x3 _x1 _x12 t _x16 _x20)
  exact c1814 h _x7 h2 h4 h3 _x19 _x25
theorem c8562 (_x14 : p 2 3) (_x2 : p 0 2) (_x7 : p 0 7) (_x25 : p 4 7) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x19 : p 3 4) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x6 : p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 6 := fun t => c1814 h _x7 _x6 t _x14 _x19 _x25
  have h2 : ¬ p 4 5 := fun t => c1514 h _x6 _x2 _x14 _x19 t _x26
  exact c2455 h _x12 _x10 h2 h0 _x18 h1
theorem c8563 (_x2 : p 0 2) (_x25 : p 4 7) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c8560 h t _x25 _x10 _x26 _x3 _x15)
  have h2 : ¬ p 2 7 := fun t => c8557 h t _x10 _x26 _x3 _x15
  have h3 : ¬ p 1 6 := fun t => c8548 h t _x10 _x26 _x3 _x15
  have h4 : p 3 4 := Classical.byContradiction (fun t => c8532 h t _x10 _x26 _x3 _x15)
  have h5 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : ¬ p 2 3 := fun t => c8562 h t _x2 h1 _x25 h2 h3 h4 _x10 _x26 h6
  have h8 : p 3 6 := Classical.byContradiction (fun t => c2409 h h3 h5 h0 h2 h7 t)
  have h9 : ¬ p 0 5 := fun t => c2022 h h1 t _x26 h8 h4 _x25
  have h10 : ¬ p 2 6 := fun t => c1762 h h1 _x2 t h8 h4 _x25
  exact c459 h h9 _x3 h7 h10 h3 h5
theorem c8564 (_x25 : p 4 7) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 7 := fun t => c8557 h t _x10 _x26 _x3 _x15
  have h2 : ¬ p 1 6 := fun t => c8548 h t _x10 _x26 _x3 _x15
  have h3 : p 3 4 := Classical.byContradiction (fun t => c8532 h t _x10 _x26 _x3 _x15)
  have h4 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 3 5 := fun t => c8558 h t _x25 _x10 _x26 _x3 _x15
  have h7 : p 0 7 := Classical.byContradiction (fun t => c8560 h t _x25 _x10 _x26 _x3 _x15)
  have h8 : ¬ p 2 5 := fun t => c1966 h h7 h5 _x26 t _x15 _x25
  have h9 : p 0 1 := Classical.byContradiction (fun t => c8561 h t h8 h7 h6 _x25 h1 h2 h3 _x3 _x15)
  have h10 : ¬ p 0 2 := fun t => c8563 h t _x25 _x10 _x26 _x3 _x15
  have h11 : p 2 6 := Classical.byContradiction (fun t => c439 h _x3 h10 t h2 h4 h6)
  have h12 : p 1 3 := Classical.byContradiction (fun t => c563 h _x3 h10 h1 h0 h4 t)
  exact c138 h h5 h9 h12 h3 _x15 h11
theorem c8565 (_x17 : p 2 6) (_x7 : p 0 7) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c8564 h t _x10 _x26 _x3 _x15
  have h2 : ¬ p 2 7 := fun t => c8557 h t _x10 _x26 _x3 _x15
  have h3 : p 3 4 := Classical.byContradiction (fun t => c8532 h t _x10 _x26 _x3 _x15)
  have h4 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 3 7 := fun t => c1816 h _x7 h5 _x17 _x15 h3 t
  have h7 : p 0 4 := Classical.byContradiction (fun t => c1259 h t _x3 h6 h0 h4 _x10)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1257 h t _x3 h6 h1 _x10 h4)
  have h9 : ¬ p 3 5 := fun t => c1628 h h5 h8 t h3 _x15 _x17
  have h10 : ¬ p 2 3 := fun t => c1608 h h8 h7 h3 t _x17 _x26
  exact c2265 h h4 _x10 h1 h2 h10 h9
theorem c8566 (_x7 : p 0 7) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c8564 h t _x10 _x26 _x3 _x15
  have h2 : ¬ p 2 7 := fun t => c8557 h t _x10 _x26 _x3 _x15
  have h3 : ¬ p 1 6 := fun t => c8548 h t _x10 _x26 _x3 _x15
  have h4 : p 3 4 := Classical.byContradiction (fun t => c8532 h t _x10 _x26 _x3 _x15)
  have h5 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : ¬ p 2 6 := fun t => c8565 h t _x7 _x10 _x26 _x3 _x15
  have h8 : p 4 5 := Classical.byContradiction (fun t => c2455 h h3 _x10 t h0 h2 h7)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c2467 h h3 _x10 h1 h0 t h7)
  have h10 : ¬ p 3 7 := fun t => c2040 h _x7 h6 _x26 h8 h4 t
  have h11 : p 0 4 := Classical.byContradiction (fun t => c1259 h t _x3 h10 h0 h5 _x10)
  have h12 : p 2 3 := Classical.byContradiction (fun t => c2411 h h3 h5 h0 h10 t h7)
  exact c1606 h h6 h11 h4 h12 h9 _x26
theorem c8567 (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c8532 h t _x10 _x26 _x3 _x15)
  have h4 : ¬ p 1 6 := fun t => c8548 h t _x10 _x26 _x3 _x15
  have h5 : ¬ p 2 7 := fun t => c8557 h t _x10 _x26 _x3 _x15
  have h6 : ¬ p 4 7 := fun t => c8564 h t _x10 _x26 _x3 _x15
  have h7 : ¬ p 0 7 := fun t => c8566 h t _x10 _x26 _x3 _x15
  have h8 : p 3 5 := Classical.byContradiction (fun t => c1245 h h7 _x3 t h1 _x10 h6)
  have h9 : ¬ p 0 2 := fun t => c1526 h h2 t _x15 h3 h8 _x26
  have h10 : p 0 4 := Classical.byContradiction (fun t => c875 h t h9 h5 h0 h1 _x10)
  have h11 : p 2 6 := Classical.byContradiction (fun t => c1017 h h7 h9 t h4 h1 h0)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c861 h h7 h9 t h1 _x10 h6)
  exact c1610 h h2 h10 h3 h8 h12 h11
theorem c8569 (_x9 : p 1 3) (_x4 : p 0 4) (_x17 : p 2 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x18 : ¬ p 2 7) (_x10 : p 1 4) (_x26 : p 5 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 0 1 := fun t => c138 h h1 t _x9 _x19 _x15 _x17
  have h3 : ¬ p 3 5 := fun t => c2116 h _x10 _x9 t _x26 _x17 _x15
  have h4 : ¬ p 2 3 := fun t => c232 h h1 _x4 _x10 _x9 t _x17
  exact c509 h _x7 h2 h0 h3 h4 _x18
theorem c8570 (_x9 : ¬ p 1 3) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x25 : ¬ p 4 7) (_x18 : ¬ p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c563 h _x3 t _x18 h0 h2 _x9)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c1229 h _x7 _x3 _x9 h2 t _x25)
  have h6 : ¬ p 3 5 := fun t => c1526 h h3 h4 _x15 _x19 t _x26
  have h7 : ¬ p 1 2 := fun t => c722 h h3 h4 t h1 h5 _x26
  exact c581 h _x7 _x3 h6 h2 h7 _x18
theorem c8571 (_x17 : p 2 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x25 : ¬ p 4 7) (_x18 : ¬ p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c8570 h t _x7 _x19 _x25 _x18 _x26 _x3 _x15)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 0 1 := fun t => c138 h h4 t h1 _x19 _x15 _x17
  have h6 : ¬ p 3 5 := fun t => c2116 h h2 h1 t _x26 _x17 _x15
  have h7 : ¬ p 0 4 := fun t => c8569 h h1 t _x17 _x7 _x19 _x18 h2 _x26 _x15
  have h8 : p 2 3 := Classical.byContradiction (fun t => c509 h _x7 h5 h3 h6 t _x18)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c819 h h7 h5 h3 t _x18 _x25)
  have h10 : ¬ p 1 6 := fun t => c2134 h t h2 _x19 h8 h9 _x26
  have h11 : ¬ p 3 6 := fun t => c2124 h h2 h1 t _x26 h9 _x15
  exact c1401 h _x7 _x3 h11 h10 h3 h0
theorem c8572 (_x4 : ¬ p 0 4) (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x18 : ¬ p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c1787 h _x4 _x3 t _x17 _x18 _x25)
  have h5 : ¬ p 0 2 := fun t => c190 h h3 t _x15 h1 _x9 h4
  have h6 : ¬ p 2 5 := fun t => c2124 h h1 _x9 h4 _x26 t _x15
  have h7 : p 1 6 := Classical.byContradiction (fun t => c1017 h _x7 h5 _x17 t h2 h0)
  have h8 : p 3 5 := Classical.byContradiction (fun t => c1703 h _x4 _x3 t h6 _x18 _x25)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c1687 h _x4 _x3 t h6 h0 _x25)
  exact c2126 h h7 h1 _x15 h9 h8 _x26
theorem c8573 (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x25 : ¬ p 4 7) (_x18 : ¬ p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c8570 h t _x7 _x19 _x25 _x18 _x26 _x3 _x15)
  have h5 : ¬ p 2 6 := fun t => c8571 h t _x7 _x19 _x25 _x18 _x26 _x3 _x15
  have h6 : p 0 4 := Classical.byContradiction (fun t => c8572 h t h5 h4 _x7 _x25 _x18 _x26 _x3 _x15)
  have h7 : ¬ p 3 5 := fun t => c1142 h h3 h6 h1 h4 t _x26
  have h8 : p 1 2 := Classical.byContradiction (fun t => c581 h _x7 _x3 h7 h2 t _x18)
  have h9 : ¬ p 2 5 := fun t => c758 h h3 h6 h1 h8 t _x26
  have h10 : ¬ p 3 6 := fun t => c234 h h3 h6 _x15 h8 h4 t
  exact c1857 h _x7 _x3 h10 h5 h9 h0
theorem c8574 (_x21 : ¬ p 3 6) (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x9 : p 1 3) (_x7 : p 0 7) (_x19 : p 3 4) (_x25 : ¬ p 4 7) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x11 : ¬ p 1 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 5 := Classical.byContradiction (fun t => c1859 h t _x3 _x21 _x17 _x18 h0)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c2631 h _x18 _x17 _x21 _x20 t _x25)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c2401 h t _x11 _x20 _x21 _x17 _x18)
  exact c1296 h _x7 h1 h2 _x19 _x9 h3
theorem c8575 (_x21 : p 3 6) (_x20 : ¬ p 3 5) (_x9 : p 1 3) (_x7 : p 0 7) (_x19 : p 3 4) (_x18 : ¬ p 2 7) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 1 7 := fun t => c1364 h _x7 h1 _x21 _x19 _x10 t
  have h3 : ¬ p 0 2 := fun t => c190 h h1 t _x15 _x10 _x9 _x21
  exact c559 h _x3 h3 _x18 h2 h0 _x20
theorem c8576 (_x9 : p 1 3) (_x4 : p 0 4) (_x19 : p 3 4) (_x25 : ¬ p 4 7) (_x18 : ¬ p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c8573 h t _x19 _x25 _x18 _x26 _x3 _x15)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 3 5 := fun t => c1142 h h4 _x4 h2 _x9 t _x26
  have h6 : ¬ p 3 6 := fun t => c8575 h t h5 _x9 h1 _x19 _x18 h2 _x3 _x15
  have h7 : p 2 6 := Classical.byContradiction (fun t => c8574 h h6 t h5 _x9 h1 _x19 _x25 _x18 _x3 h3)
  have h8 : ¬ p 1 2 := fun t => c238 h h4 _x4 _x19 _x9 t h7
  have h9 : ¬ p 0 1 := fun t => c138 h h4 t _x9 _x19 _x15 h7
  exact c491 h _x3 h9 h8 _x18 h0 h5
theorem c8577 (_x8 : ¬ p 1 2) (_x17 : p 2 6) (_x20 : ¬ p 3 5) (_x9 : ¬ p 1 3) (_x18 : ¬ p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c567 h t _x3 _x9 _x8 _x18 h0)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c491 h _x3 t _x8 _x18 h0 _x20)
  exact c688 h h2 h3 h1 _x15 _x17 _x26
theorem c8578 (_x17 : p 2 6) (_x20 : ¬ p 3 5) (_x9 : ¬ p 1 3) (_x4 : p 0 4) (_x7 : p 0 7) (_x18 : ¬ p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 1 7 := fun t => c980 h _x7 h1 _x17 _x15 h0 t
  have h3 : p 1 2 := Classical.byContradiction (fun t => c8577 h t _x17 _x20 _x9 _x18 _x26 _x3 _x15)
  have h4 : ¬ p 2 5 := fun t => c758 h h1 _x4 h0 h3 t _x26
  have h5 : ¬ p 0 5 := fun t => c760 h t _x4 h0 h3 _x17 _x26
  exact c571 h h5 _x3 _x9 h2 _x18 h4
theorem c8579 (_x4 : p 0 4) (_x19 : p 3 4) (_x25 : ¬ p 4 7) (_x18 : ¬ p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c8573 h t _x19 _x25 _x18 _x26 _x3 _x15)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 1 3 := fun t => c8576 h t _x4 _x19 _x25 _x18 _x26 _x3 _x15
  have h6 : p 0 2 := Classical.byContradiction (fun t => c563 h _x3 t _x18 h0 h3 h5)
  have h7 : ¬ p 3 5 := fun t => c1526 h h4 h6 _x15 _x19 t _x26
  have h8 : ¬ p 2 6 := fun t => c8578 h t h7 h5 _x4 h1 _x18 _x26 _x3 _x15
  have h9 : p 1 6 := Classical.byContradiction (fun t => c2383 h t h5 h7 h0 _x18 h8)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c2387 h h3 h5 t h8 _x18 h0)
  have h11 : ¬ p 2 3 := fun t => c188 h _x4 h6 t h10 h9 h2
  have h12 : ¬ p 2 5 := fun t => c748 h _x4 h6 t _x26 h9 h2
  have h13 : ¬ p 0 1 := fun t => c164 h h6 t h9 h10 _x19 _x15
  have h14 : ¬ p 1 7 := fun t => c1346 h h1 _x4 _x19 h10 h9 t
  exact c525 h _x3 h13 h14 h0 h12 h11
theorem c8580 (_x21 : p 3 6) (_x9 : p 1 3) (_x4 : ¬ p 0 4) (_x7 : p 0 7) (_x19 : p 3 4) (_x25 : ¬ p 4 7) (_x10 : p 1 4) (_x26 : p 5 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 1 7 := fun t => c1364 h _x7 h1 _x21 _x19 _x10 t
  have h3 : ¬ p 0 2 := fun t => c190 h h1 t _x15 _x10 _x9 _x21
  have h4 : ¬ p 2 5 := fun t => c2124 h _x10 _x9 _x21 _x26 t _x15
  exact c863 h _x4 h3 h4 h0 h2 _x25
theorem c8581 (_x19 : p 3 4) (_x25 : ¬ p 4 7) (_x18 : ¬ p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c8573 h t _x19 _x25 _x18 _x26 _x3 _x15)
  have h5 : ¬ p 0 4 := fun t => c8579 h t _x19 _x25 _x18 _x26 _x3 _x15
  have h6 : p 1 3 := Classical.byContradiction (fun t => c1231 h h5 _x3 t h2 h0 _x25)
  have h7 : ¬ p 3 6 := fun t => c8580 h t h6 h5 h4 _x19 _x25 h1 _x26 _x15
  have h8 : p 2 6 := Classical.byContradiction (fun t => c1787 h h5 _x3 h7 t _x18 _x25)
  have h9 : ¬ p 1 7 := fun t => c980 h h4 h3 h8 _x15 h1 t
  have h10 : ¬ p 3 5 := fun t => c2116 h h1 h6 t _x26 h8 _x15
  exact c1247 h h5 _x3 h10 h2 h9 _x25
theorem c8582 (_x25 : ¬ p 4 7) (_x18 : ¬ p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 3 4 := fun t => c8581 h t _x25 _x18 _x26 _x3 _x15
  have h5 : p 0 1 := Classical.byContradiction (fun t => c1211 h _x3 t h2 h0 _x25 h4)
  have h6 : ¬ p 2 5 := fun t => c686 h h3 h5 h1 _x15 t _x26
  have h7 : p 0 2 := Classical.byContradiction (fun t => c1667 h _x3 t h6 h0 _x25 h4)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1699 h t _x3 h4 _x25 _x18 h6)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c2227 h h2 t h4 _x25 _x18 h6)
  have h10 : ¬ p 3 6 := fun t => c190 h h3 h7 _x15 h1 h9 t
  have h11 : ¬ p 1 6 := fun t => c736 h h8 h7 _x15 h1 t _x26
  exact c2555 h h11 h2 h0 _x25 h4 h10
theorem c8583 (_x1 : p 0 1) (_x16 : ¬ p 2 5) (_x2 : p 0 2) (_x21 : ¬ p 3 6) (_x9 : p 1 3) (_x19 : ¬ p 3 4) (_x18 : ¬ p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c8582 h t _x18 _x26 _x3 _x15)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 3 7 := fun t => c264 h _x2 _x1 _x9 t h0 _x15
  have h5 : p 1 6 := Classical.byContradiction (fun t => c2399 h t h2 _x16 _x18 h4 _x21)
  have h6 : ¬ p 0 5 := fun t => c736 h t _x2 _x15 h1 h5 _x26
  have h7 : ¬ p 1 7 := fun t => c944 h h3 _x2 _x15 h0 t h5
  have h8 : ¬ p 4 5 := fun t => c720 h _x2 _x1 h5 _x26 t _x15
  have h9 : p 1 2 := Classical.byContradiction (fun t => c585 h h6 _x3 h4 h7 t _x16)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1241 h t _x3 _x19 h8 h2 h7)
  exact c974 h h10 h3 h5 h9 _x15 h0
theorem c8584 (_x16 : ¬ p 2 5) (_x2 : p 0 2) (_x21 : ¬ p 3 6) (_x9 : p 1 3) (_x19 : ¬ p 3 4) (_x18 : ¬ p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c8582 h t _x18 _x26 _x3 _x15)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 0 1 := fun t => c8583 h t _x16 _x2 _x21 _x9 _x19 _x18 _x26 _x3 _x15
  have h6 : p 2 3 := Classical.byContradiction (fun t => c513 h _x3 h5 h3 h0 _x18 t)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c387 h _x3 h5 h3 _x16 t _x21)
  have h8 : ¬ p 0 7 := fun t => c302 h t _x2 h6 _x9 h2 h1
  have h9 : ¬ p 0 4 := fun t => c232 h h4 t h2 _x9 h6 h7
  have h10 : ¬ p 3 5 := fun t => c2116 h h2 _x9 t _x26 h7 _x15
  exact c1729 h h8 h9 _x19 h10 _x16 _x18
theorem c8585 (_x2 : p 0 2) (_x21 : ¬ p 3 6) (_x9 : p 1 3) (_x19 : ¬ p 3 4) (_x18 : ¬ p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c8582 h t _x18 _x26 _x3 _x15)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c8584 h t _x2 _x21 _x9 _x19 _x18 _x26 _x3 _x15)
  have h6 : ¬ p 0 1 := fun t => c686 h h4 t h2 _x15 h5 _x26
  have h7 : ¬ p 0 7 := fun t => c1966 h t h4 _x26 h5 _x15 h1
  have h8 : p 2 3 := Classical.byContradiction (fun t => c513 h _x3 h6 h3 h0 _x18 t)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c1401 h h7 _x3 _x21 t h3 h0)
  have h10 : ¬ p 4 5 := fun t => c2090 h h9 _x9 h8 _x15 t _x26
  have h11 : ¬ p 1 7 := fun t => c944 h h4 _x2 _x15 h1 t h9
  exact c1223 h _x3 h6 h11 h0 h10 _x19
theorem c8586 (_x16 : p 2 5) (_x23 : p 4 5) (_x21 : ¬ p 3 6) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c8582 h t _x18 _x26 _x3 _x15)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 0 1 := fun t => c686 h h4 t h2 _x15 _x16 _x26
  have h6 : ¬ p 0 7 := fun t => c1966 h t h4 _x26 _x16 _x15 h1
  have h7 : p 2 3 := Classical.byContradiction (fun t => c513 h _x3 h5 h3 h0 _x18 t)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c1401 h h6 _x3 _x21 t h3 h0)
  exact c2090 h h8 _x9 h7 _x15 _x23 _x26
theorem c8587 (_x21 : ¬ p 3 6) (_x9 : p 1 3) (_x19 : ¬ p 3 4) (_x18 : ¬ p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c8582 h t _x18 _x26 _x3 _x15)
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 0 2 := fun t => c8585 h t _x21 _x9 _x19 _x18 _x26 _x3 _x15
  have h5 : p 4 5 := Classical.byContradiction (fun t => c1679 h _x3 h4 _x18 h0 t _x19)
  have h6 : ¬ p 2 5 := fun t => c8586 h t h5 _x21 _x9 _x18 _x26 _x3 _x15
  have h7 : p 1 6 := Classical.byContradiction (fun t => c431 h _x3 h4 h6 h2 t _x21)
  have h8 : ¬ p 3 7 := fun t => c2514 h h7 _x9 t h1 h5 _x26
  have h9 : p 1 2 := Classical.byContradiction (fun t => c535 h _x3 h4 t h2 h0 h8)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c507 h _x3 t h2 h6 _x18 h8)
  exact c674 h h3 h10 h9 _x15 h5 _x26
theorem c8588 (_x9 : p 1 3) (_x19 : ¬ p 3 4) (_x18 : ¬ p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c8582 h t _x18 _x26 _x3 _x15)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c8587 h t _x9 _x19 _x18 _x26 _x3 _x15)
  have h6 : ¬ p 0 7 := fun t => c1362 h t h4 h5 _x9 h2 h1
  have h7 : ¬ p 2 5 := fun t => c2124 h h2 _x9 h5 _x26 t _x15
  have h8 : p 4 5 := Classical.byContradiction (fun t => c1697 h h6 _x3 _x19 t h7 _x18)
  have h9 : ¬ p 0 5 := fun t => c1174 h h4 t h8 h2 _x9 h5
  have h10 : ¬ p 1 7 := fun t => c2510 h t _x9 h5 _x26 h8 h1
  have h11 : p 2 3 := Classical.byContradiction (fun t => c579 h h9 _x3 t _x18 h10 h3)
  have h12 : ¬ p 0 1 := fun t => c146 h h4 t h2 _x15 h11 h5
  have h13 : ¬ p 1 6 := fun t => c2090 h t _x9 h11 _x15 h8 _x26
  have h14 : ¬ p 2 6 := fun t => c2100 h h2 _x9 h11 t _x26 h8
  exact c995 h h9 h12 h13 h14 _x18 h0
theorem c8589 (_x17 : p 2 6) (_x1 : p 0 1) (_x7 : p 0 7) (_x16 : ¬ p 2 5) (_x2 : p 0 2) (_x9 : ¬ p 1 3) (_x19 : ¬ p 3 4) (_x18 : ¬ p 2 7) (_x10 : p 1 4) (_x26 : p 5 6) (_x15 : p 2 4) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h1 : ¬ p 1 7 := fun t => c980 h _x7 h0 _x17 _x15 _x10 t
  have h2 : ¬ p 4 5 := fun t => c692 h _x2 _x1 _x10 t _x26 _x17
  exact c2225 h h1 _x9 _x19 h2 _x16 _x18
theorem c8590 (_x16 : ¬ p 2 5) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x18 : ¬ p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : ¬ p 1 3 := fun t => c8588 h t _x19 _x18 _x26 _x3 _x15
  have h3 : p 0 2 := Classical.byContradiction (fun t => c563 h _x3 t _x18 h0 h1 h2)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c8582 h t _x18 _x26 _x3 _x15)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c569 h t _x3 h2 h1 _x16 _x18)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c507 h _x3 t h1 _x16 _x18 _x22)
  have h8 : ¬ p 2 6 := fun t => c8589 h t h7 h6 _x16 h3 h2 _x19 _x18 h5 _x26 _x15
  have h9 : p 4 6 := Classical.byContradiction (fun t => c2107 h h1 h2 _x19 t h8 _x16)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c2395 h t h2 _x22 h0 _x16 h8)
  have h11 : ¬ p 1 2 := fun t => c938 h h6 h3 t h10 h9 h4
  have h12 : ¬ p 0 5 := fun t => c736 h t h3 _x15 h5 h10 _x26
  exact c567 h h12 _x3 h2 h11 _x18 h0
theorem c8591 (_x21 : p 3 6) (_x19 : ¬ p 3 4) (_x18 : ¬ p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : ¬ p 1 3 := fun t => c8588 h t _x19 _x18 _x26 _x3 _x15
  have h3 : p 0 2 := Classical.byContradiction (fun t => c563 h _x3 t _x18 h0 h1 h2)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c8582 h t _x18 _x26 _x3 _x15)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : ¬ p 3 7 := fun t => c1760 h h6 h3 _x15 h4 t _x21
  have h8 : p 2 5 := Classical.byContradiction (fun t => c8590 h t h7 _x19 _x18 _x26 _x3 _x15)
  have h9 : ¬ p 0 1 := fun t => c686 h h6 t h5 _x15 h8 _x26
  have h10 : ¬ p 0 7 := fun t => c1966 h t h6 _x26 h8 _x15 h4
  have h11 : p 2 3 := Classical.byContradiction (fun t => c513 h _x3 h9 h1 h0 _x18 t)
  have h12 : p 0 4 := Classical.byContradiction (fun t => c1209 h t h9 h1 h0 h7 _x19)
  have h13 : p 4 5 := Classical.byContradiction (fun t => c1177 h h10 h9 h2 _x19 t h0)
  exact c1524 h h12 h3 h11 _x21 _x26 h13
theorem c8592 (_x16 : p 2 5) (_x21 : ¬ p 3 6) (_x2 : p 0 2) (_x9 : ¬ p 1 3) (_x19 : ¬ p 3 4) (_x25 : p 4 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 0 7 := fun t => c1966 h t h3 _x26 _x16 _x15 _x25
  have h5 : p 0 4 := Classical.byContradiction (fun t => c1269 h h4 t _x19 _x9 h2 h0)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c1401 h h4 _x3 _x21 t h2 h0)
  exact c748 h h5 _x2 _x16 _x26 h6 h1
theorem c8593 (_x19 : ¬ p 3 4) (_x18 : ¬ p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c8582 h t _x18 _x26 _x3 _x15)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 1 3 := fun t => c8588 h t _x19 _x18 _x26 _x3 _x15
  have h6 : p 0 2 := Classical.byContradiction (fun t => c563 h _x3 t _x18 h0 h3 h5)
  have h7 : ¬ p 3 6 := fun t => c8591 h t _x19 _x18 _x26 _x3 _x15
  have h8 : p 2 6 := Classical.byContradiction (fun t => c2387 h h3 h5 h7 t _x18 h0)
  have h9 : ¬ p 2 5 := fun t => c8592 h t h7 h6 h5 _x19 h1 _x26 _x3 _x15
  have h10 : p 0 7 := Classical.byContradiction (fun t => c569 h t _x3 h5 h3 h9 _x18)
  have h11 : ¬ p 1 7 := fun t => c980 h h10 h4 h8 _x15 h2 t
  have h12 : ¬ p 4 5 := fun t => c1910 h h10 h6 h8 _x26 t h1
  exact c2225 h h11 h5 _x19 h12 h9 _x18
theorem c8594 (_x17 : p 2 6) (_x7 : p 0 7) (_x9 : ¬ p 1 3) (_x18 : ¬ p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 4 := Classical.byContradiction (fun t => c8593 h t _x18 _x26 _x3 _x15)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 0 2 := Classical.byContradiction (fun t => c563 h _x3 t _x18 h0 h3 _x9)
  have h5 : ¬ p 3 5 := fun t => c1526 h h2 h4 _x15 h1 t _x26
  have h6 : p 4 7 := Classical.byContradiction (fun t => c8582 h t _x18 _x26 _x3 _x15)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c8577 h t _x17 h5 _x9 _x18 _x26 _x3 _x15)
  exact c978 h _x7 h2 _x17 h8 h7 h6
theorem c8595 (_x21 : p 3 6) (_x9 : ¬ p 1 3) (_x18 : ¬ p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : p 0 2 := Classical.byContradiction (fun t => c563 h _x3 t _x18 h0 h1 _x9)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c8593 h t _x18 _x26 _x3 _x15)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 1 2 := fun t => c174 h h5 h2 t h4 h3 _x21
  have h7 : ¬ p 0 5 := fun t => c1528 h t h2 _x15 h3 _x21 _x26
  exact c567 h h7 _x3 _x9 h6 _x18 h0
theorem c8596 (_x9 : ¬ p 1 3) (_x18 : ¬ p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 4 := Classical.byContradiction (fun t => c8593 h t _x18 _x26 _x3 _x15)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c563 h _x3 t _x18 h0 h3 _x9)
  have h6 : ¬ p 3 6 := fun t => c8595 h t _x9 _x18 _x26 _x3 _x15
  have h7 : p 2 6 := Classical.byContradiction (fun t => c2387 h h3 _x9 h6 t _x18 h0)
  have h8 : ¬ p 0 7 := fun t => c8594 h h7 t _x9 _x18 _x26 _x3 _x15
  have h9 : p 2 5 := Classical.byContradiction (fun t => c569 h h8 _x3 _x9 h3 t _x18)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c1401 h h8 _x3 h6 t h3 h0)
  have h11 : ¬ p 0 1 := fun t => c686 h h4 t h2 _x15 h9 _x26
  have h12 : ¬ p 2 3 := fun t => c186 h h4 h5 t h1 h2 h10
  exact c513 h _x3 h11 h3 h0 _x18 h12
theorem c8597 (_x17 : p 2 6) (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c8596 h t _x18 _x26 _x3 _x15)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c8593 h t _x18 _x26 _x3 _x15)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c8582 h t _x18 _x26 _x3 _x15)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h5 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : ¬ p 0 1 := fun t => c138 h h6 t h1 h2 _x15 _x17
  have h8 : ¬ p 3 5 := fun t => c2116 h h4 h1 t _x26 _x17 _x15
  have h9 : p 2 3 := Classical.byContradiction (fun t => c513 h _x3 h7 h5 h0 _x18 t)
  have h10 : ¬ p 4 5 := fun t => c2100 h h4 h1 h9 _x17 _x26 t
  have h11 : ¬ p 0 4 := fun t => c232 h h6 t h4 h1 h9 _x17
  have h12 : p 1 6 := Classical.byContradiction (fun t => c1135 h h11 _x3 _x21 t h5 h10)
  have h13 : ¬ p 0 2 := fun t => c186 h h6 t h9 h2 h4 h12
  have h14 : ¬ p 3 7 := fun t => c2340 h h12 h4 h3 t h9 _x17
  exact c511 h h13 h7 h5 h8 h14 _x18
theorem c8598 (_x12 : p 1 6) (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 6 := fun t => c8597 h t _x21 _x18 _x26 _x3 _x15
  have h2 : p 1 3 := Classical.byContradiction (fun t => c8596 h t _x18 _x26 _x3 _x15)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c8593 h t _x18 _x26 _x3 _x15)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c8582 h t _x18 _x26 _x3 _x15)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 2 5 := fun t => c2102 h _x12 h2 h3 _x15 t _x26
  have h7 : ¬ p 0 7 := fun t => c1358 h t h5 _x12 h2 h3 h4
  exact c1857 h h7 _x3 _x21 h1 h6 h0
theorem c8599 (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c8596 h t _x18 _x26 _x3 _x15)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c8593 h t _x18 _x26 _x3 _x15)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c8582 h t _x18 _x26 _x3 _x15)
  have h4 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 1 6 := fun t => c8598 h t _x21 _x18 _x26 _x3 _x15
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1401 h t _x3 _x21 h6 h4 h0)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c2409 h h6 h4 h0 _x18 t _x21)
  have h9 : ¬ p 2 5 := fun t => c1966 h h7 h5 _x26 t _x15 h3
  have h10 : ¬ p 3 5 := fun t => c2038 h h7 h5 _x26 t h2 h3
  have h11 : p 0 1 := Classical.byContradiction (fun t => c8561 h t h9 h7 h10 h3 _x18 h6 h2 _x3 _x15)
  exact c254 h h7 h11 h1 h8 _x15 h3
theorem c8600 (_x12 : p 1 6) (_x19 : ¬ p 3 4) (_x21 : p 3 6) (_x9 : ¬ p 1 3) (_x18 : p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 0 7 := fun t => c976 h t h3 _x12 h1 _x15 _x18
  have h5 : p 0 4 := Classical.byContradiction (fun t => c1269 h h4 t _x19 _x9 h2 h0)
  have h6 : ¬ p 1 7 := fun t => c964 h h3 h5 _x15 _x18 t _x12
  have h7 : p 4 5 := Classical.byContradiction (fun t => c1241 h h4 _x3 _x19 t h2 h6)
  have h8 : ¬ p 3 5 := fun t => c7501 h _x21 _x12 h7 h1 _x3 h4 _x9 _x15 t
  have h9 : ¬ p 2 5 := fun t => c8545 h t h5 _x18 h8 _x12 _x26 _x3 _x15
  have h10 : p 0 2 := Classical.byContradiction (fun t => c553 h h4 t h9 h8 _x9 h6)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c577 h h4 _x3 t h9 h2 h6)
  exact c188 h h5 h10 h11 _x21 _x12 h1
theorem c8601 (_x7 : ¬ p 0 7) (_x16 : ¬ p 2 5) (_x12 : ¬ p 1 6) (_x19 : ¬ p 3 4) (_x21 : p 3 6) (_x9 : ¬ p 1 3) (_x18 : p 2 7) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c1269 h _x7 t _x19 _x9 h1 h0)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c565 h _x7 _x3 _x9 t _x16 h0)
  have h5 : ¬ p 3 7 := fun t => c1800 h h2 h3 _x15 _x18 t _x21
  have h6 : ¬ p 2 3 := fun t => c230 h h2 h3 _x10 h4 t _x21
  have h7 : p 2 6 := Classical.byContradiction (fun t => c2395 h _x12 _x9 h5 h0 _x16 t)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c577 h _x7 _x3 h6 _x16 h1 t)
  exact c960 h h2 h3 _x10 h8 _x18 h7
theorem c8602 (_x16 : ¬ p 2 5) (_x19 : ¬ p 3 4) (_x21 : p 3 6) (_x9 : ¬ p 1 3) (_x18 : p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c8600 h t _x19 _x21 _x9 _x18 _x26 _x3 _x15
  have h2 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c8601 h t _x16 h1 _x19 _x21 _x9 _x18 h2 _x3 _x15)
  have h6 : ¬ p 4 5 := fun t => c1968 h h5 h4 _x26 t _x15 _x18
  have h7 : p 2 6 := Classical.byContradiction (fun t => c2105 h h1 _x9 _x19 h6 _x16 t)
  have h8 : ¬ p 1 7 := fun t => c980 h h5 h4 h7 _x15 h2 t
  have h9 : p 0 1 := Classical.byContradiction (fun t => c1223 h _x3 t h8 h0 h6 _x19)
  have h10 : ¬ p 4 7 := fun t => c920 h h4 h9 h2 t _x18 h7
  have h11 : ¬ p 0 5 := fun t => c688 h t h9 h2 _x15 h7 _x26
  exact c1243 h h11 _x3 _x19 h10 h8 h3
theorem c8603 (_x19 : ¬ p 3 4) (_x21 : p 3 6) (_x9 : ¬ p 1 3) (_x18 : p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c8602 h t _x19 _x21 _x9 _x18 _x26 _x3 _x15)
  have h5 : ¬ p 0 1 := fun t => c686 h h3 t h1 _x15 h4 _x26
  have h6 : p 4 7 := Classical.byContradiction (fun t => c1211 h _x3 h5 h2 h0 t _x19)
  have h7 : ¬ p 0 4 := fun t => c1936 h h3 t h6 _x18 h4 _x26
  have h8 : ¬ p 3 7 := fun t => c2610 h h4 _x15 h6 t _x21 _x26
  exact c1209 h h7 h5 h2 h0 h8 _x19
theorem c8604 (_x16 : p 2 5) (_x21 : p 3 6) (_x9 : ¬ p 1 3) (_x18 : p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c8603 h t _x21 _x9 _x18 _x26 _x3 _x15)
  have h3 : ¬ p 0 7 := fun t => c1820 h t h1 _x21 h2 _x15 _x18
  have h4 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h5 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h6 : ¬ p 4 7 := fun t => c2622 h _x18 _x16 _x26 _x21 h2 t
  have h7 : ¬ p 1 2 := fun t => c2074 h h4 t _x16 _x26 _x21 h2
  have h8 : p 0 4 := Classical.byContradiction (fun t => c1231 h t _x3 _x9 h5 h0 h6)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c573 h h3 _x3 t h7 h5 h0)
  exact c1606 h h1 h8 h2 h9 _x16 _x26
theorem c8605 (_x21 : p 3 6) (_x9 : ¬ p 1 3) (_x18 : p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c8603 h t _x21 _x9 _x18 _x26 _x3 _x15)
  have h5 : ¬ p 0 7 := fun t => c1820 h t h3 _x21 h4 _x15 _x18
  have h6 : ¬ p 2 5 := fun t => c8604 h t _x21 _x9 _x18 _x26 _x3 _x15
  have h7 : p 1 2 := Classical.byContradiction (fun t => c565 h h5 _x3 _x9 t h6 h0)
  have h8 : ¬ p 0 2 := fun t => c174 h h3 t h7 h1 h4 _x21
  have h9 : p 3 7 := Classical.byContradiction (fun t => c549 h h5 h8 h6 h2 _x9 t)
  have h10 : ¬ p 4 6 := fun t => c2300 h h1 h7 _x18 h9 _x21 t
  have h11 : ¬ p 0 4 := fun t => c1800 h h3 t _x15 _x18 h9 _x21
  have h12 : ¬ p 1 6 := fun t => c2328 h t h1 _x15 _x18 h9 _x21
  exact c1473 h h5 h11 h10 h12 h2 h0
theorem c8606 (_x7 : ¬ p 0 7) (_x25 : p 4 7) (_x16 : ¬ p 2 5) (_x19 : p 3 4) (_x21 : ¬ p 3 6) (_x9 : ¬ p 1 3) (_x18 : p 2 7) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c1401 h _x7 _x3 _x21 t h1 h0)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c1857 h _x7 _x3 _x21 t _x16 h0)
  have h5 : ¬ p 0 2 := fun t => c956 h h2 t _x18 _x25 _x10 h3
  have h6 : ¬ p 3 7 := fun t => c2332 h h3 _x10 _x19 t _x18 h4
  exact c549 h _x7 h5 _x16 h1 _x9 h6
theorem c8607 (_x4 : ¬ p 0 4) (_x16 : ¬ p 2 5) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x18 : p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 6 := fun t => c8605 h t _x9 _x18 _x26 _x3 _x15
  have h2 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 4 7 := Classical.byContradiction (fun t => c1231 h _x4 _x3 _x9 h3 h0 t)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c8606 h t h5 _x16 _x19 h1 _x9 _x18 h2 _x3 _x15)
  have h7 : ¬ p 1 6 := fun t => c976 h h6 h4 t h2 _x15 _x18
  have h8 : ¬ p 4 5 := fun t => c1968 h h6 h4 _x26 t _x15 _x18
  exact c1135 h _x4 _x3 h1 h7 h3 h8
theorem c8608 (_x22 : ¬ p 3 7) (_x25 : p 4 7) (_x12 : ¬ p 1 6) (_x7 : p 0 7) (_x16 : ¬ p 2 5) (_x21 : ¬ p 3 6) (_x9 : ¬ p 1 3) (_x10 : p 1 4) (_x6 : p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c2395 h _x12 _x9 _x22 h0 _x16 t)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c2359 h _x12 t _x16 h0 _x22 _x21)
  exact c978 h _x7 _x6 h1 h2 _x10 _x25
theorem c8609 (_x22 : p 3 7) (_x7 : p 0 7) (_x16 : ¬ p 2 5) (_x19 : p 3 4) (_x21 : ¬ p 3 6) (_x18 : p 2 7) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 1 6 := fun t => c976 h _x7 h1 t _x10 _x15 _x18
  have h3 : p 0 2 := Classical.byContradiction (fun t => c431 h _x3 t _x16 h0 h2 _x21)
  have h4 : ¬ p 2 6 := fun t => c1816 h _x7 h1 t _x15 _x19 _x22
  have h5 : ¬ p 0 1 := fun t => c272 h h3 t _x10 _x19 _x22 _x18
  exact c387 h _x3 h5 h0 _x16 h4 _x21
theorem c8610 (_x7 : p 0 7) (_x16 : ¬ p 2 5) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x18 : p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 3 6 := fun t => c8605 h t _x9 _x18 _x26 _x3 _x15
  have h1 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 1 6 := fun t => c976 h _x7 h3 t h1 _x15 _x18
  have h5 : ¬ p 4 5 := fun t => c1968 h _x7 h3 _x26 t _x15 _x18
  have h6 : ¬ p 3 7 := fun t => c8609 h t _x7 _x16 _x19 h0 _x18 h1 _x3 _x15
  have h7 : p 4 7 := Classical.byContradiction (fun t => c2547 h h4 h2 h5 t h6 h0)
  exact c8608 h h6 h7 h4 _x7 _x16 h0 _x9 h1 h3
theorem c8611 (_x16 : ¬ p 2 5) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x18 : p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 6 := fun t => c8605 h t _x9 _x18 _x26 _x3 _x15
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c8607 h t _x16 _x19 _x9 _x18 _x26 _x3 _x15)
  have h5 : ¬ p 0 7 := fun t => c8610 h t _x16 _x19 _x9 _x18 _x26 _x3 _x15
  have h6 : p 1 6 := Classical.byContradiction (fun t => c1401 h h5 _x3 h1 t h2 h0)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c565 h h5 _x3 _x9 t _x16 h0)
  have h8 : ¬ p 1 7 := fun t => c964 h h3 h4 _x15 _x18 t h6
  have h9 : ¬ p 2 3 := fun t => c240 h h3 h4 _x19 t h7 h6
  exact c577 h h5 _x3 h9 _x16 h2 h8
theorem c8612 (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x18 : p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 5 := Classical.byContradiction (fun t => c8611 h t _x19 _x9 _x18 _x26 _x3 _x15)
  have h2 : ¬ p 3 6 := fun t => c8605 h t _x9 _x18 _x26 _x3 _x15
  have h3 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h4 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c1401 h _x7 _x3 h2 t h4 h0)
  have h7 : ¬ p 2 3 := fun t => c2134 h h6 h3 _x19 t h1 _x26
  have h8 : ¬ p 4 7 := fun t => c2464 h h6 h3 t _x18 h1 _x26
  have h9 : p 1 2 := Classical.byContradiction (fun t => c573 h _x7 _x3 h7 t h4 h0)
  have h10 : p 0 4 := Classical.byContradiction (fun t => c1231 h t _x3 _x9 h4 h0 h8)
  exact c758 h h5 h10 h3 h9 h1 _x26
theorem c8613 (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x18 : p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 6 := fun t => c8605 h t _x9 _x18 _x26 _x3 _x15
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c8611 h t _x19 _x9 _x18 _x26 _x3 _x15)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c8612 h t _x19 _x9 _x18 _x26 _x3 _x15)
  have h6 : ¬ p 4 7 := fun t => c1966 h h5 h3 _x26 h4 _x15 t
  have h7 : p 0 4 := Classical.byContradiction (fun t => c1231 h t _x3 _x9 h2 h0 h6)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c2507 h h2 _x9 h1 t h6 h0)
  exact c1934 h h5 h7 h8 _x26 h4 _x18
theorem c8614 (_x16 : p 2 5) (_x9 : ¬ p 1 3) (_x18 : p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 4 := fun t => c8613 h t _x9 _x18 _x26 _x3 _x15
  have h2 : ¬ p 3 6 := fun t => c8605 h t _x9 _x18 _x26 _x3 _x15
  have h3 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h4 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 0 1 := fun t => c686 h h5 t h3 _x15 _x16 _x26
  have h7 : p 4 7 := Classical.byContradiction (fun t => c1211 h _x3 h6 h4 h0 t h1)
  have h8 : ¬ p 1 6 := fun t => c2464 h t h3 h7 _x18 _x16 _x26
  have h9 : ¬ p 0 7 := fun t => c1966 h t h5 _x26 _x16 _x15 h7
  exact c1401 h h9 _x3 h2 h8 h4 h0
theorem c8615 (_x7 : ¬ p 0 7) (_x9 : ¬ p 1 3) (_x18 : p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 5 := fun t => c8614 h t _x9 _x18 _x26 _x3 _x15
  have h2 : ¬ p 3 4 := fun t => c8613 h t _x9 _x18 _x26 _x3 _x15
  have h3 : ¬ p 3 6 := fun t => c8605 h t _x9 _x18 _x26 _x3 _x15
  have h4 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h5 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c1269 h _x7 t h2 _x9 h5 h0)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c1401 h _x7 _x3 h3 t h5 h0)
  have h9 : p 2 6 := Classical.byContradiction (fun t => c1857 h _x7 _x3 h3 t h1 h0)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c565 h _x7 _x3 _x9 t h1 h0)
  have h11 : ¬ p 4 7 := fun t => c972 h h6 h7 t _x18 h10 h8
  have h12 : ¬ p 0 5 := fun t => c760 h t h7 h4 h10 h9 _x26
  exact c1285 h _x7 h12 h5 _x9 h2 h11
theorem c8616 (_x9 : ¬ p 1 3) (_x18 : p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : ¬ p 3 6 := fun t => c8605 h t _x9 _x18 _x26 _x3 _x15
  have h4 : ¬ p 3 4 := fun t => c8613 h t _x9 _x18 _x26 _x3 _x15
  have h5 : ¬ p 2 5 := fun t => c8614 h t _x9 _x18 _x26 _x3 _x15
  have h6 : p 0 7 := Classical.byContradiction (fun t => c8615 h t _x9 _x18 _x26 _x3 _x15)
  have h7 : ¬ p 1 6 := fun t => c976 h h6 h2 t h1 _x15 _x18
  have h8 : ¬ p 4 5 := fun t => c1968 h h6 h2 _x26 t _x15 _x18
  have h9 : p 2 6 := Classical.byContradiction (fun t => c2105 h h7 _x9 h4 h8 h5 t)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c2557 h t h7 h3 h4 h8 h0)
  exact c980 h h6 h2 h9 _x15 h1 h10
theorem c8617 (_x7 : p 0 7) (_x16 : ¬ p 2 5) (_x21 : ¬ p 3 6) (_x18 : p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c8616 h t _x18 _x26 _x3 _x15)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 1 6 := fun t => c976 h _x7 h4 t h2 _x15 _x18
  have h6 : ¬ p 4 5 := fun t => c1968 h _x7 h4 _x26 t _x15 _x18
  have h7 : p 0 2 := Classical.byContradiction (fun t => c431 h _x3 t _x16 h3 h5 _x21)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c1135 h t _x3 _x21 h5 h3 h6)
  have h9 : ¬ p 3 7 := fun t => c322 h h8 h7 _x18 t h1 h2
  have h10 : ¬ p 2 3 := fun t => c352 h _x7 h8 h2 h1 t _x18
  have h11 : p 1 2 := Classical.byContradiction (fun t => c2359 h h5 t _x16 h0 h9 _x21)
  have h12 : p 4 7 := Classical.byContradiction (fun t => c2547 h h5 h3 h6 t h9 _x21)
  have h13 : p 2 6 := Classical.byContradiction (fun t => c2411 h h5 h3 h0 h9 h10 t)
  exact c978 h _x7 h4 h13 h11 h2 h12
theorem c8618 (_x25 : p 4 7) (_x22 : ¬ p 3 7) (_x23 : ¬ p 4 5) (_x17 : p 2 6) (_x12 : p 1 6) (_x7 : ¬ p 0 7) (_x16 : ¬ p 2 5) (_x9 : p 1 3) (_x18 : p 2 7) (_x10 : p 1 4) (_x6 : p 0 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c956 h _x6 t _x18 _x25 _x10 _x12
  have h1 : ¬ p 3 4 := fun t => c2312 h _x12 _x9 t _x25 _x18 _x17
  exact c1661 h _x7 h0 _x16 _x23 h1 _x22
theorem c8619 (_x23 : ¬ p 4 5) (_x7 : ¬ p 0 7) (_x16 : ¬ p 2 5) (_x21 : ¬ p 3 6) (_x9 : p 1 3) (_x18 : p 2 7) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c1857 h _x7 _x3 _x21 t _x16 h0)
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : p 1 6 := Classical.byContradiction (fun t => c1401 h _x7 _x3 _x21 t h2 h0)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c1977 h _x7 _x3 _x21 t _x23 h0)
  have h6 : ¬ p 3 7 := fun t => c2320 h h3 _x9 t _x18 _x15 h5
  have h7 : ¬ p 4 7 := fun t => c8618 h t h6 _x23 h1 h3 _x7 _x16 _x9 _x18 _x10 h4
  have h8 : p 0 1 := Classical.byContradiction (fun t => c1207 h _x3 t h2 _x23 h7 h6)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c1685 h _x7 _x3 t _x16 _x23 h7)
  exact c134 h h4 h8 _x9 h9 _x15 h5
theorem c8620 (_x16 : ¬ p 2 5) (_x21 : ¬ p 3 6) (_x18 : p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c8616 h t _x18 _x26 _x3 _x15)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : ¬ p 0 7 := fun t => c8617 h t _x16 _x21 _x18 _x26 _x3 _x15
  have h5 : p 1 6 := Classical.byContradiction (fun t => c1401 h h4 _x3 _x21 t h3 h0)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c1857 h h4 _x3 _x21 t _x16 h0)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c8619 h t h4 _x16 _x21 h1 _x18 h2 _x3 _x15)
  have h8 : ¬ p 2 3 := fun t => c2100 h h2 h1 t h6 _x26 h7
  have h9 : ¬ p 1 7 := fun t => c2496 h t h5 _x26 h7 _x15 _x18
  exact c577 h h4 _x3 h8 _x16 h3 h9
theorem c8621 (_x12 : p 1 6) (_x16 : p 2 5) (_x18 : p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h3 : ¬ p 0 1 := fun t => c686 h h1 t h2 _x15 _x16 _x26
  have h4 : p 1 3 := Classical.byContradiction (fun t => c8616 h t _x18 _x26 _x3 _x15)
  have h5 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h6 : ¬ p 3 4 := fun t => c2102 h _x12 h4 t _x15 _x16 _x26
  have h7 : ¬ p 4 7 := fun t => c2464 h _x12 h2 t _x18 _x16 _x26
  exact c1211 h _x3 h3 h5 h0 h7 h6
theorem c8622 (_x21 : ¬ p 3 6) (_x18 : p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c8616 h t _x18 _x26 _x3 _x15)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c8620 h t _x21 _x18 _x26 _x3 _x15)
  have h6 : ¬ p 0 1 := fun t => c686 h h4 t h2 _x15 h5 _x26
  have h7 : ¬ p 1 6 := fun t => c8621 h t h5 _x18 _x26 _x3 _x15
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1401 h t _x3 _x21 h7 h3 h0)
  have h9 : ¬ p 4 7 := fun t => c1966 h h8 h4 _x26 h5 _x15 t
  have h10 : ¬ p 4 5 := fun t => c1968 h h8 h4 _x26 t _x15 _x18
  have h11 : p 3 7 := Classical.byContradiction (fun t => c2547 h h7 h3 h10 h9 t _x21)
  have h12 : p 4 6 := Classical.byContradiction (fun t => c1087 h _x3 h6 h3 h10 t _x21)
  exact c1366 h h8 h4 h12 h2 h1 h11
theorem c8623 (_x7 : p 0 7) (_x16 : ¬ p 2 5) (_x21 : p 3 6) (_x9 : p 1 3) (_x18 : p 2 7) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 0 2 := fun t => c190 h h1 t _x15 _x10 _x9 _x21
  have h3 : ¬ p 3 4 := fun t => c1820 h _x7 h1 _x21 t _x15 _x18
  have h4 : ¬ p 4 7 := fun t => c1362 h _x7 h1 _x21 _x9 _x10 t
  exact c1667 h _x3 h2 _x16 h0 h4 h3
theorem c8624 (_x13 : ¬ p 1 7) (_x25 : ¬ p 4 7) (_x16 : ¬ p 2 5) (_x2 : ¬ p 0 2) (_x21 : p 3 6) (_x18 : p 2 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c863 h t _x2 _x16 h0 _x13 _x25)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c551 h _x3 _x2 _x16 h0 _x13 t)
  exact c1800 h h1 h2 _x15 _x18 h3 _x21
theorem c8625 (_x25 : ¬ p 4 7) (_x7 : ¬ p 0 7) (_x16 : ¬ p 2 5) (_x2 : ¬ p 0 2) (_x21 : p 3 6) (_x18 : p 2 7) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : p 3 4 := Classical.byContradiction (fun t => c1667 h _x3 _x2 _x16 h0 _x25 t)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c8624 h t _x25 _x16 _x2 _x21 _x18 _x3 _x15)
  have h4 : ¬ p 1 6 := fun t => c2348 h h3 t _x21 h2 _x15 _x18
  have h5 : ¬ p 2 6 := fun t => c2330 h h3 _x10 h2 _x21 t _x18
  exact c1017 h _x7 _x2 h5 h4 h1 h0
theorem c8626 (_x18 : p 2 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c8616 h t _x18 _x26 _x3 _x15)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c8622 h t _x18 _x26 _x3 _x15)
  have h6 : ¬ p 0 2 := fun t => c190 h h3 t _x15 h1 h4 h5
  have h7 : ¬ p 2 5 := fun t => c2124 h h1 h4 h5 _x26 t _x15
  have h8 : ¬ p 0 7 := fun t => c8623 h t h7 h5 h4 _x18 h1 _x3 _x15
  have h9 : p 4 7 := Classical.byContradiction (fun t => c8625 h t h8 h7 h6 h5 _x18 h1 _x3 _x15)
  have h10 : ¬ p 2 6 := fun t => c2316 h h1 h4 h5 t _x18 h9
  have h11 : p 1 6 := Classical.byContradiction (fun t => c1017 h h8 h6 h10 t h2 h0)
  have h12 : ¬ p 3 7 := fun t => c2328 h h11 h1 _x15 _x18 t h5
  have h13 : p 1 2 := Classical.byContradiction (fun t => c535 h _x3 h6 t h2 h0 h12)
  have h14 : ¬ p 4 6 := fun t => c2304 h h4 h13 _x18 h9 t h5
  have h15 : ¬ p 3 4 := fun t => c2302 h h11 h13 _x18 h9 t h5
  exact c2625 h h10 h7 h0 h12 h15 h14
theorem c8627 (_x22 : ¬ p 3 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 7 := fun t => c8626 h t _x26 _x3 _x15
  have h2 : p 1 3 := Classical.byContradiction (fun t => c8596 h t h1 _x26 _x3 _x15)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c8599 h t h1 _x26 _x3 _x15)
  have h5 : ¬ p 2 5 := fun t => c2124 h h3 h2 h4 _x26 t _x15
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : ¬ p 0 2 := fun t => c190 h h6 t _x15 h3 h2 h4
  have h8 : p 3 4 := Classical.byContradiction (fun t => c8593 h t h1 _x26 _x3 _x15)
  have h9 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h10 : p 1 2 := Classical.byContradiction (fun t => c535 h _x3 h7 t h9 h0 _x22)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c507 h _x3 t h9 h5 h1 _x22)
  exact c126 h h6 h11 h10 _x15 h8 h4
theorem c8628 (_x12 : p 1 6) (_x22 : p 3 7) (_x7 : ¬ p 0 7) (_x21 : p 3 6) (_x9 : p 1 3) (_x25 : p 4 7) (_x18 : ¬ p 2 7) (_x26 : p 5 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 0 4 := fun t => c1356 h h1 t _x25 _x22 _x9 _x12
  have h3 : ¬ p 1 2 := fun t => c2288 h _x12 t _x15 _x25 _x22 _x21
  have h4 : ¬ p 4 5 := fun t => c2514 h _x12 _x9 _x22 _x25 t _x26
  exact c893 h _x7 h2 h4 h0 h3 _x18
theorem c8629 (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c8567 h t _x26 _x3 _x15)
  have h4 : ¬ p 2 7 := fun t => c8626 h t _x26 _x3 _x15
  have h5 : p 4 7 := Classical.byContradiction (fun t => c8582 h t h4 _x26 _x3 _x15)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c8596 h t h4 _x26 _x3 _x15)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c8599 h t h4 _x26 _x3 _x15)
  have h8 : ¬ p 0 7 := fun t => c1362 h t h2 h7 h6 h3 h5
  have h9 : ¬ p 2 5 := fun t => c2124 h h3 h6 h7 _x26 t _x15
  have h10 : p 3 7 := Classical.byContradiction (fun t => c8627 h t _x26 _x3 _x15)
  have h11 : ¬ p 0 1 := fun t => c1304 h h2 t h3 h5 h10 h7
  have h12 : p 2 3 := Classical.byContradiction (fun t => c513 h _x3 h11 h1 h0 h4 t)
  have h13 : ¬ p 1 6 := fun t => c8628 h t h10 h8 h7 h6 h5 h4 _x26 _x15
  have h14 : p 2 6 := Classical.byContradiction (fun t => c993 h h8 h11 h13 t h9 h0)
  have h15 : ¬ p 4 5 := fun t => c2100 h h3 h6 h12 h14 _x26 t
  have h16 : ¬ p 0 4 := fun t => c232 h h2 t h3 h6 h12 h14
  have h17 : ¬ p 1 7 := fun t => c2314 h t h6 h7 h14 _x15 h5
  exact c831 h h16 h11 h17 h4 h9 h15
theorem c8630 (_x25 : p 4 7) (_x10 : p 1 4) (_x9 : p 1 3) (_x22 : p 3 7) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x26 : ¬ p 5 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 0 2 := fun t => c190 h h1 t _x15 _x10 _x9 _x21
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : ¬ p 0 7 := fun t => c1362 h t h1 _x21 _x9 _x10 _x25
  have h5 : ¬ p 0 1 := fun t => c1304 h h1 t _x10 _x25 _x22 _x21
  have h6 : p 2 6 := Classical.byContradiction (fun t => c989 h h4 h5 h3 _x26 t _x18)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c999 h h2 h5 t _x26 h0 _x18)
  exact c2324 h h7 _x9 _x22 _x25 _x15 h6
theorem c8631 (_x12 : p 1 6) (_x20 : p 3 5) (_x17 : p 2 6) (_x25 : ¬ p 4 7) (_x10 : p 1 4) (_x9 : p 1 3) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 0 2 := fun t => c190 h h1 t _x15 _x10 _x9 _x21
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : ¬ p 2 5 := fun t => c2130 h _x12 _x10 _x15 t _x20 _x21
  have h5 : ¬ p 4 5 := fun t => c2114 h _x12 _x9 _x20 t _x15 _x17
  have h6 : p 3 4 := Classical.byContradiction (fun t => c1667 h _x3 h2 h4 h0 _x25 t)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c823 h h2 t h3 h5 _x25 _x18)
  exact c138 h h1 h7 _x9 h6 _x15 _x17
theorem c8632 (_x17 : p 2 6) (_x10 : p 1 4) (_x9 : p 1 3) (_x22 : p 3 7) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h2 : ¬ p 4 7 := fun t => c8630 h t _x10 _x9 _x22 _x21 _x18 h1 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 0 2 := fun t => c190 h h3 t _x15 _x10 _x9 _x21
  have h5 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h6 : ¬ p 1 7 := fun t => c2326 h t _x10 _x15 _x17 _x21 _x22
  have h7 : p 3 5 := Classical.byContradiction (fun t => c559 h _x3 h4 _x18 h6 h5 t)
  have h8 : ¬ p 1 6 := fun t => c8631 h t h7 _x17 h2 _x10 _x9 _x21 _x18 _x3 _x15
  have h9 : p 0 1 := Classical.byContradiction (fun t => c999 h h4 t h8 h1 h0 _x18)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c1025 h t h4 _x18 h6 h8 h1)
  have h11 : ¬ p 2 5 := fun t => c382 h h10 h9 _x9 _x21 _x17 t
  have h12 : ¬ p 3 4 := fun t => c138 h h3 h9 _x9 t _x15 _x17
  exact c1667 h _x3 h4 h11 h0 h2 h12
theorem c8633 (_x10 : p 1 4) (_x9 : p 1 3) (_x22 : p 3 7) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 0 2 := fun t => c190 h h3 t _x15 _x10 _x9 _x21
  have h5 : ¬ p 4 7 := fun t => c8630 h t _x10 _x9 _x22 _x21 _x18 h1 _x15
  have h6 : ¬ p 2 6 := fun t => c8632 h t _x10 _x9 _x22 _x21 _x18 _x3 _x15
  have h7 : p 0 4 := Classical.byContradiction (fun t => c1911 h t h4 h6 h1 h0 h5)
  have h8 : ¬ p 1 2 := fun t => c234 h h3 h7 _x15 t _x9 _x21
  have h9 : ¬ p 1 7 := fun t => c1344 h h3 h7 _x10 t _x22 _x21
  have h10 : p 4 6 := Classical.byContradiction (fun t => c2443 h h2 h8 _x18 h5 t h1)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c539 h _x3 h4 h8 h9 h0 t)
  have h12 : p 0 7 := Classical.byContradiction (fun t => c1021 h t h4 h6 h1 h2 h9)
  have h13 : p 4 5 := Classical.byContradiction (fun t => c2437 h h9 h8 h6 h1 t h5)
  exact c2036 h h12 h3 h10 h13 h11 _x22
theorem c8634 (_x2 : ¬ p 0 2) (_x25 : ¬ p 4 7) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : p 2 6 := Classical.byContradiction (fun t => c2465 h h2 _x10 _x25 _x18 t h1)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c875 h t _x2 _x18 h0 h2 _x10)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c873 h t _x2 _x18 _x25 _x10 h2)
  have h6 : ¬ p 0 1 := fun t => c142 h h4 t _x9 _x21 h3 _x15
  have h7 : ¬ p 3 5 := fun t => c1604 h h5 h4 _x15 h3 _x21 t
  exact c1199 h _x3 h6 _x10 _x25 h0 h7
theorem c8635 (_x20 : ¬ p 3 5) (_x25 : ¬ p 4 7) (_x9 : p 1 3) (_x22 : p 3 7) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 4 := fun t => c8633 h t _x9 _x22 _x21 _x18 _x3 _x15
  have h2 : p 0 2 := Classical.byContradiction (fun t => c8634 h t _x25 h1 _x9 _x21 _x18 _x3 _x15)
  have h3 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h4 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h5 : p 2 6 := Classical.byContradiction (fun t => c2465 h h4 h1 _x25 _x18 t h3)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1245 h t _x3 _x20 h4 h1 _x25)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c2265 h h4 h1 _x25 _x18 t _x20)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c1199 h _x3 t h1 _x25 h0 _x20)
  have h10 : ¬ p 1 6 := fun t => c610 h h7 h9 t h5 h8 _x22
  have h11 : ¬ p 3 4 := fun t => c1816 h h7 h6 h5 _x15 t _x22
  have h12 : ¬ p 1 7 := fun t => c638 h h7 h2 h5 _x21 _x9 t
  exact c2565 h h12 h10 h3 _x20 h11 _x25
theorem c8636 (_x1 : p 0 1) (_x20 : p 3 5) (_x2 : p 0 2) (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x22 : p 3 7) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x26 : ¬ p 5 6) (_x15 : p 2 4) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h1 : ¬ p 1 7 := fun t => c624 h _x2 _x1 t _x22 _x21 _x17
  have h2 : ¬ p 2 5 := fun t => c378 h h0 _x1 _x9 _x20 t _x17
  have h3 : ¬ p 4 6 := fun t => c144 h _x2 _x1 _x9 _x21 t _x15
  exact c2461 h h1 _x10 h3 _x26 h2 _x18
theorem c8637 (_x25 : ¬ p 4 7) (_x9 : p 1 3) (_x22 : p 3 7) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 4 := fun t => c8633 h t _x9 _x22 _x21 _x18 _x3 _x15
  have h2 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c2465 h h3 h1 _x25 _x18 t h2)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c8634 h t _x25 h1 _x9 _x21 _x18 _x3 _x15)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c8635 h t _x25 _x9 _x22 _x21 _x18 _x3 _x15)
  have h8 : ¬ p 0 1 := fun t => c8636 h t h7 h6 h5 h1 _x9 _x22 _x21 _x18 h2 _x15
  have h9 : p 3 4 := Classical.byContradiction (fun t => c1211 h _x3 h8 h3 h0 _x25 t)
  have h10 : ¬ p 0 7 := fun t => c1816 h t h4 h5 _x15 h9 _x22
  have h11 : ¬ p 0 5 := fun t => c1628 h h4 t h7 h9 _x15 h5
  have h12 : ¬ p 1 6 := fun t => c194 h h4 h6 _x15 h9 _x9 t
  exact c1493 h h10 h11 h2 h12 h1 _x25
theorem c8638 (_x9 : p 1 3) (_x22 : p 3 7) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 1 4 := fun t => c8633 h t _x9 _x22 _x21 _x18 _x3 _x15
  have h5 : p 4 7 := Classical.byContradiction (fun t => c8637 h t _x9 _x22 _x21 _x18 _x3 _x15)
  have h6 : ¬ p 0 2 := fun t => c5619 h h5 _x22 _x9 h1 t
  have h7 : p 0 4 := Classical.byContradiction (fun t => c875 h t h6 _x18 h0 h2 h4)
  have h8 : ¬ p 1 2 := fun t => c234 h h3 h7 _x15 t _x9 _x21
  have h9 : ¬ p 1 6 := fun t => c1356 h h3 h7 h5 _x22 _x9 t
  have h10 : p 4 6 := Classical.byContradiction (fun t => c2447 h h4 h8 _x18 h0 h1 t)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c999 h h6 t h9 h1 h0 _x18)
  have h12 : p 0 7 := Classical.byContradiction (fun t => c1009 h t h6 h8 h9 h1 h0)
  exact c1298 h h12 h11 _x9 _x21 h10 h5
theorem c8639 (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 3 := fun t => c8638 h t _x22 _x21 _x18 _x3 _x15
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c563 h _x3 t _x18 h0 h2 h1)
  have h5 : ¬ p 4 7 := fun t => c1760 h h3 h4 _x15 t _x22 _x21
  have h6 : p 0 4 := Classical.byContradiction (fun t => c1231 h t _x3 h1 h2 h0 h5)
  have h7 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1227 h t _x3 h1 _x10 h5 h0)
  have h9 : p 2 6 := Classical.byContradiction (fun t => c2465 h h2 _x10 h5 _x18 t h7)
  have h10 : ¬ p 3 5 := fun t => c1604 h h8 h6 _x15 h9 _x21 t
  have h11 : ¬ p 0 7 := fun t => c1798 h t h6 _x15 h9 _x21 _x22
  exact c1245 h h11 _x3 h10 h2 _x10 h5
theorem c8640 (_x7 : ¬ p 0 7) (_x10 : p 1 4) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : p 0 2 := Classical.byContradiction (fun t => c563 h _x3 t _x18 h0 h1 _x9)
  have h3 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c1393 h _x7 _x3 _x9 t h3 h0)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c569 h _x7 _x3 _x9 h1 t _x18)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c1229 h _x7 _x3 _x9 h1 t _x25)
  exact c746 h h4 h2 h6 h7 _x10 h5
theorem c8641 (_x22 : p 3 7) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 1 3 := fun t => c8638 h t _x22 _x21 _x18 _x3 _x15
  have h5 : p 0 2 := Classical.byContradiction (fun t => c563 h _x3 t _x18 h0 h2 h4)
  have h6 : ¬ p 4 7 := fun t => c1760 h h3 h5 _x15 t _x22 _x21
  have h7 : p 0 4 := Classical.byContradiction (fun t => c1231 h t _x3 h4 h2 h0 h6)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c8639 h t _x22 _x21 _x18 _x3 _x15)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c8640 h t h8 h6 h4 _x18 _x3 _x15)
  have h10 : ¬ p 1 6 := fun t => c1342 h h9 h7 h8 t _x21 _x22
  have h11 : ¬ p 2 6 := fun t => c1798 h h9 h7 _x15 t _x21 _x22
  have h12 : ¬ p 4 6 := fun t => c1758 h h9 h5 _x15 t _x21 _x22
  have h13 : p 2 3 := Classical.byContradiction (fun t => c2379 h h10 h4 t _x18 h0 h1)
  have h14 : p 1 2 := Classical.byContradiction (fun t => c2435 h h2 t h11 h12 h6 h0)
  exact c230 h h3 h7 h8 h14 h13 _x21
theorem c8642 (_x12 : ¬ p 1 6) (_x10 : p 1 4) (_x9 : ¬ p 1 3) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 7 := fun t => c8641 h t _x21 _x18 _x3 _x15
  have h2 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c2379 h _x12 _x9 t _x18 h0 h2)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c1383 h _x3 t _x12 h2 h0 h1)
  exact c146 h h3 h5 _x10 _x15 h4 _x21
theorem c8643 (_x25 : ¬ p 4 7) (_x10 : p 1 4) (_x9 : ¬ p 1 3) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 6 := Classical.byContradiction (fun t => c8642 h t _x10 _x9 _x21 _x18 _x3 _x15)
  have h2 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : ¬ p 3 7 := fun t => c8641 h t _x21 _x18 _x3 _x15
  have h5 : p 2 6 := Classical.byContradiction (fun t => c2393 h h3 _x9 h4 _x18 t h2)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c563 h _x3 t _x18 h0 h3 _x9)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c1231 h t _x3 _x9 h3 h0 _x25)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c2515 h h3 _x9 h4 _x25 t h2)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c8640 h t _x10 _x25 _x9 _x18 _x3 _x15)
  have h10 : ¬ p 1 7 := fun t => c950 h h9 h6 h5 h8 _x10 t
  have h11 : ¬ p 2 3 := fun t => c188 h h7 h6 t _x21 h1 _x10
  have h12 : p 0 1 := Classical.byContradiction (fun t => c513 h _x3 t h3 h0 _x18 h11)
  have h13 : p 4 5 := Classical.byContradiction (fun t => c2217 h h3 _x9 h11 _x18 _x25 t)
  have h14 : p 0 5 := Classical.byContradiction (fun t => c579 h t _x3 h11 _x18 h10 h3)
  exact c710 h h14 h12 h1 h5 _x15 h13
theorem c8644 (_x10 : p 1 4) (_x9 : ¬ p 1 3) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : ¬ p 3 7 := fun t => c8641 h t _x21 _x18 _x3 _x15
  have h4 : p 2 6 := Classical.byContradiction (fun t => c2393 h h2 _x9 h3 _x18 t h1)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c563 h _x3 t _x18 h0 h2 _x9)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c8642 h t _x10 _x9 _x21 _x18 _x3 _x15)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c8643 h t _x10 _x9 _x21 _x18 _x3 _x15)
  have h9 : ¬ p 0 7 := fun t => c946 h t h5 h4 h7 _x10 h8
  have h10 : ¬ p 1 7 := fun t => c944 h h6 h5 _x15 h8 t h7
  have h11 : p 2 5 := Classical.byContradiction (fun t => c569 h h9 _x3 _x9 h2 t _x18)
  have h12 : ¬ p 3 5 := fun t => c2130 h h7 _x10 _x15 h11 t _x21
  have h13 : ¬ p 0 5 := fun t => c788 h h6 t h11 _x15 _x10 h7
  have h14 : ¬ p 4 5 := fun t => c746 h h6 h5 h11 t _x10 h7
  have h15 : p 1 2 := Classical.byContradiction (fun t => c581 h h9 _x3 h12 h2 t _x18)
  have h16 : p 3 4 := Classical.byContradiction (fun t => c1295 h h9 h13 h14 t _x9 h10)
  exact c174 h h6 h5 h15 _x10 h16 _x21
theorem c8645 (_x7 : ¬ p 0 7) (_x12 : p 1 6) (_x4 : p 0 4) (_x10 : ¬ p 1 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c1237 h _x7 _x3 t _x10 h1 h0)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c569 h _x7 _x3 _x9 h1 t _x18)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c8542 h _x7 _x4 _x18 _x9 t _x12 _x10 _x3 _x15)
  exact c1610 h h2 _x4 h3 h5 h4 _x17
theorem c8646 (_x25 : p 4 7) (_x7 : p 0 7) (_x10 : ¬ p 1 4) (_x17 : p 2 6) (_x2 : p 0 2) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : ¬ p 2 3 := fun t => c1818 h _x7 h2 _x21 t _x15 _x25
  have h4 : ¬ p 3 4 := fun t => c1762 h _x7 _x2 _x17 _x21 t _x25
  exact c2255 h h1 _x10 h4 h3 _x18 h0
theorem c8647 (_x12 : p 1 6) (_x9 : ¬ p 1 3) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : ¬ p 3 7 := fun t => c8641 h t _x21 _x18 _x3 _x15
  have h3 : ¬ p 1 4 := fun t => c8644 h t _x9 _x21 _x18 _x3 _x15
  have h4 : p 0 4 := Classical.byContradiction (fun t => c1259 h t _x3 h2 h0 h1 h3)
  have h5 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h6 : p 2 6 := Classical.byContradiction (fun t => c2393 h h1 _x9 h2 _x18 t h5)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c563 h _x3 t _x18 h0 h1 _x9)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c8645 h t _x12 h4 h3 h6 _x9 _x18 _x3 _x15)
  have h9 : ¬ p 4 7 := fun t => c8646 h t h8 h3 h6 h7 _x21 _x18 _x15
  have h10 : p 0 5 := Classical.byContradiction (fun t => c1227 h t _x3 _x9 h3 h9 h0)
  have h11 : ¬ p 3 5 := fun t => c1604 h h10 h4 _x15 h6 _x21 t
  have h12 : p 2 3 := Classical.byContradiction (fun t => c2265 h h1 h3 h9 _x18 t h11)
  have h13 : p 0 1 := Classical.byContradiction (fun t => c1199 h _x3 t h3 h9 h0 h11)
  exact c162 h h4 h13 _x12 _x21 h12 _x15
theorem c8648 (_x9 : ¬ p 1 3) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 7 := fun t => c8641 h t _x21 _x18 _x3 _x15
  have h2 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 0 2 := Classical.byContradiction (fun t => c563 h _x3 t _x18 h0 h3 _x9)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c2393 h h3 _x9 h1 _x18 t h2)
  have h6 : ¬ p 1 4 := fun t => c8644 h t _x9 _x21 _x18 _x3 _x15
  have h7 : p 4 6 := Classical.byContradiction (fun t => c2519 h h6 _x9 h1 h0 h2 t)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c1259 h t _x3 h1 h0 h3 h6)
  have h9 : ¬ p 1 6 := fun t => c8647 h t _x9 _x21 _x18 _x3 _x15
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1393 h t _x3 _x9 h9 h2 h0)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c2379 h h9 _x9 t _x18 h0 h2)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c2391 h h9 _x9 h1 _x18 t h2)
  have h13 : ¬ p 4 7 := fun t => c8646 h t h10 h6 h5 h4 _x21 _x18 _x15
  have h14 : ¬ p 0 5 := fun t => c1620 h t h8 h7 _x21 h11 h12
  exact c1227 h h14 _x3 _x9 h6 h13 h0
theorem c8649 (_x10 : ¬ p 1 4) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c8648 h t _x21 _x18 _x3 _x15)
  have h2 : ¬ p 3 7 := fun t => c8641 h t _x21 _x18 _x3 _x15
  have h3 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h4 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c1259 h t _x3 h2 h0 h4 _x10)
  have h7 : ¬ p 1 2 := fun t => c234 h h5 h6 _x15 t h1 _x21
  have h8 : p 4 6 := Classical.byContradiction (fun t => c2447 h _x10 h7 _x18 h0 h3 t)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c535 h _x3 t h7 h4 h0 h2)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c587 h t _x3 h2 _x18 h7 h4)
  have h11 : ¬ p 0 1 := fun t => c144 h h9 t h1 _x21 h8 _x15
  have h12 : ¬ p 3 5 := fun t => c1534 h h10 h9 _x15 h8 _x21 t
  exact c491 h _x3 h11 h7 _x18 h0 h12
theorem c8651 (_x16 : ¬ p 2 5) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c8648 h t _x21 _x18 _x3 _x15)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : ¬ p 3 7 := fun t => c8641 h t _x21 _x18 _x3 _x15
  have h5 : p 1 4 := Classical.byContradiction (fun t => c8649 h t _x21 _x18 _x3 _x15)
  have h6 : ¬ p 0 2 := fun t => c190 h h2 t _x15 h5 h1 _x21
  have h7 : p 1 2 := Classical.byContradiction (fun t => c535 h _x3 h6 t h3 h0 h4)
  have h8 : ¬ p 0 4 := fun t => c234 h h2 t _x15 h7 h1 _x21
  have h9 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h10 : p 2 6 := Classical.byContradiction (fun t => c1839 h _x3 h6 t h9 h0 h4)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c507 h _x3 t h3 _x16 _x18 h4)
  have h12 : p 3 4 := Classical.byContradiction (fun t => c1665 h h8 h6 _x16 h0 h4 t)
  exact c138 h h2 h11 h1 h12 _x15 h10
theorem c8652 (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 3 7 := fun t => c8641 h t _x21 _x18 _x3 _x15
  have h5 : p 1 3 := Classical.byContradiction (fun t => c8648 h t _x21 _x18 _x3 _x15)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c8649 h t _x21 _x18 _x3 _x15)
  have h7 : ¬ p 0 2 := fun t => c190 h h3 t _x15 h6 h5 _x21
  have h8 : p 2 6 := Classical.byContradiction (fun t => c1839 h _x3 h7 t h1 h0 h4)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c535 h _x3 h7 t h2 h0 h4)
  have h10 : ¬ p 0 4 := fun t => c234 h h3 t _x15 h9 h5 _x21
  have h11 : p 4 6 := Classical.byContradiction (fun t => c1991 h h10 _x3 h4 h0 h1 t)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c8651 h t _x21 _x18 _x3 _x15)
  have h13 : ¬ p 4 5 := fun t => c2120 h h6 h5 _x21 h8 h12 t
  have h14 : ¬ p 3 5 := fun t => c2112 h h6 h5 t h12 h8 h11
  exact c1671 h h10 h7 _x18 h4 h14 h13
theorem c8653 (_x4 : ¬ p 0 4) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h2 : ¬ p 3 6 := fun t => c8652 h t _x18 _x3 _x15
  have h3 : p 0 2 := Classical.byContradiction (fun t => c1847 h _x3 t _x18 h0 h1 h2)
  have h4 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : p 4 7 := Classical.byContradiction (fun t => c1983 h _x4 _x3 h2 h1 h0 t)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c1139 h _x4 _x3 h2 h1 h4 t)
  have h8 : ¬ p 3 7 := fun t => c5619 h h6 t _x9 h1 h3
  have h9 : p 1 2 := Classical.byContradiction (fun t => c2371 h h4 t _x18 h8 h2 h1)
  have h10 : p 4 6 := Classical.byContradiction (fun t => c1991 h _x4 _x3 h8 h0 h1 t)
  have h11 : ¬ p 1 7 := fun t => c940 h h5 h3 h9 t h6 h10
  have h12 : ¬ p 2 3 := fun t => c182 h h5 h3 t _x9 h7 h10
  exact c2407 h h11 h4 h1 h2 h12 _x18
theorem c8654 (_x24 : p 4 6) (_x10 : p 1 4) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 4 := Classical.byContradiction (fun t => c8653 h t _x9 _x18 _x3 _x15)
  have h2 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h3 : ¬ p 3 6 := fun t => c8652 h t _x18 _x3 _x15
  have h4 : p 0 2 := Classical.byContradiction (fun t => c1847 h _x3 t _x18 h0 h2 h3)
  have h5 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : ¬ p 2 3 := fun t => c182 h h6 h4 t _x9 _x10 _x24
  have h8 : p 1 7 := Classical.byContradiction (fun t => c2407 h t h5 h2 h3 h7 _x18)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c2409 h t h5 h0 _x18 h7 h3)
  have h10 : ¬ p 0 7 := fun t => c942 h t h4 _x15 _x24 h9 h8
  have h11 : p 0 5 := Classical.byContradiction (fun t => c1879 h h10 t h2 h3 h7 _x18)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c1861 h h10 _x3 h3 h2 t _x18)
  have h13 : p 2 6 := Classical.byContradiction (fun t => c1849 h h10 _x3 h7 t h2 h0)
  exact c764 h h11 h1 _x10 h9 h13 h12
theorem c8655 (_x14 : ¬ p 2 3) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x2 : p 0 2) (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x26 : ¬ p 5 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c2569 h _x18 _x14 t _x24 _x26 h0)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c2409 h t h1 h0 _x18 _x14 _x21)
  exact c194 h h2 _x2 _x15 h3 _x9 h4
theorem c8656 (_x10 : p 1 4) (_x22 : ¬ p 3 7) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h3 : ¬ p 3 6 := fun t => c8652 h t _x18 _x3 _x15
  have h4 : p 1 2 := Classical.byContradiction (fun t => c2371 h h1 t _x18 _x22 h3 h2)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c8653 h t _x9 _x18 _x3 _x15)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c1847 h _x3 t _x18 h0 h2 h3)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h8 : ¬ p 4 6 := fun t => c8654 h t _x10 _x9 _x18 _x3 _x15
  have h9 : p 2 3 := Classical.byContradiction (fun t => c8655 h t h8 _x9 h6 h3 _x18 h2 _x15)
  have h10 : ¬ p 2 6 := fun t => c232 h h7 h5 _x10 _x9 h9 t
  have h11 : ¬ p 1 6 := fun t => c236 h h7 h5 _x15 h9 _x9 t
  have h12 : p 0 5 := Classical.byContradiction (fun t => c1859 h t _x3 h3 h10 _x18 h0)
  have h13 : p 3 5 := Classical.byContradiction (fun t => c2403 h h11 h1 t _x22 _x18 h10)
  exact c114 h h12 h5 _x15 h4 _x9 h13
theorem c8657 (_x22 : ¬ p 3 7) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h2 : ¬ p 3 6 := fun t => c8652 h t _x18 _x3 _x15
  have h3 : p 0 2 := Classical.byContradiction (fun t => c1847 h _x3 t _x18 h0 h1 h2)
  have h4 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c2371 h h4 t _x18 _x22 h2 h1)
  have h7 : ¬ p 1 4 := fun t => c8656 h t _x22 _x9 _x18 _x3 _x15
  have h8 : p 4 6 := Classical.byContradiction (fun t => c2531 h h4 h7 t h2 _x22 h0)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c2537 h h4 h7 t _x22 h2 h1)
  have h10 : ¬ p 3 4 := fun t => c170 h h5 h3 h6 _x9 t h8
  have h11 : ¬ p 1 7 := fun t => c940 h h5 h3 h6 t h9 h8
  exact c2521 h h11 h7 h10 h2 h1 h0
theorem c8658 (_x8 : p 1 2) (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x4 : p 0 4) (_x9 : p 1 3) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : ¬ p 0 7 := fun t => c666 h t h2 _x17 _x8 _x9 _x22
  have h4 : ¬ p 3 4 := fun t => c238 h h2 _x4 t _x9 _x8 _x17
  exact c1237 h h3 _x3 h4 _x10 h1 h0
theorem c8659 (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 4 := Classical.byContradiction (fun t => c8653 h t _x9 _x18 _x3 _x15)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c8657 h t _x9 _x18 _x3 _x15)
  have h3 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h4 : ¬ p 3 6 := fun t => c8652 h t _x18 _x3 _x15
  have h5 : p 0 2 := Classical.byContradiction (fun t => c1847 h _x3 t _x18 h0 h3 h4)
  have h6 : ¬ p 4 7 := fun t => c5619 h t h2 _x9 h3 h5
  have h7 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h8 : p 2 6 := Classical.byContradiction (fun t => c2465 h h7 _x10 h6 _x18 t h3)
  have h9 : ¬ p 1 2 := fun t => c8658 h t h8 _x10 h2 h1 _x9 _x3 _x15
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1237 h t _x3 _x19 _x10 h7 h0)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c2255 h h7 _x10 _x19 t _x18 h0)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c2073 h _x10 h9 t h3 h4 _x19)
  exact c4717 h h10 h11 h12 h0 h2 _x9 h4 h8 _x10 _x15 h1
theorem c8660 (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h2 : ¬ p 3 6 := fun t => c8652 h t _x18 _x3 _x15
  have h3 : p 0 2 := Classical.byContradiction (fun t => c1847 h _x3 t _x18 h0 h1 h2)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c8657 h t _x9 _x18 _x3 _x15)
  have h5 : ¬ p 4 7 := fun t => c5619 h t h4 _x9 h1 h3
  have h6 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h7 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c2465 h h6 _x10 h5 _x18 t h1)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c8659 h t _x10 _x9 _x18 _x3 _x15)
  have h10 : ¬ p 0 7 := fun t => c1816 h t h7 h8 _x15 h9 h4
  have h11 : ¬ p 1 6 := fun t => c194 h h7 h3 _x15 h9 _x9 t
  exact c1329 h h10 _x3 h2 h11 _x10 h5
theorem c8661 (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h2 : ¬ p 3 6 := fun t => c8652 h t _x18 _x3 _x15
  have h3 : p 0 2 := Classical.byContradiction (fun t => c1847 h _x3 t _x18 h0 h1 h2)
  have h4 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : p 3 7 := Classical.byContradiction (fun t => c8657 h t _x9 _x18 _x3 _x15)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c8660 h t _x9 _x18 _x3 _x15)
  have h8 : ¬ p 0 7 := fun t => c310 h t h3 _x15 h7 _x9 h6
  have h9 : ¬ p 4 6 := fun t => c8654 h t h7 _x9 _x18 _x3 _x15
  have h10 : p 1 6 := Classical.byContradiction (fun t => c1401 h h8 _x3 h2 t h4 h0)
  have h11 : p 3 4 := Classical.byContradiction (fun t => c1969 h h8 _x3 t h9 h1 h0)
  exact c194 h h5 h3 _x15 h11 _x9 h10
theorem c8662 (_x7 : ¬ p 0 7) (_x10 : p 1 4) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 3 := fun t => c8661 h t _x18 _x3 _x15
  have h2 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h3 : ¬ p 3 6 := fun t => c8652 h t _x18 _x3 _x15
  have h4 : p 0 2 := Classical.byContradiction (fun t => c1847 h _x3 t _x18 h0 h2 h3)
  have h5 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c1393 h _x7 _x3 h1 t h2 h0)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c8640 h _x7 _x10 t h1 _x18 _x3 _x15)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c1405 h _x7 _x3 h3 h2 h5 t)
  exact c944 h h6 h4 _x15 h8 h9 h7
theorem c8663 (_x10 : p 1 4) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h2 : ¬ p 3 6 := fun t => c8652 h t _x18 _x3 _x15
  have h3 : ¬ p 1 3 := fun t => c8661 h t _x18 _x3 _x15
  have h4 : p 1 2 := Classical.byContradiction (fun t => c2375 h h3 t _x18 h0 h1 h2)
  have h5 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h6 : p 2 6 := Classical.byContradiction (fun t => c2387 h h5 h3 h2 t _x18 h0)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c8662 h t _x10 _x18 _x3 _x15)
  have h9 : ¬ p 1 7 := fun t => c980 h h8 h7 h6 _x15 _x10 t
  have h10 : ¬ p 4 7 := fun t => c978 h h8 h7 h6 h4 _x10 t
  have h11 : p 3 4 := Classical.byContradiction (fun t => c2549 h h9 h5 h1 h2 t h10)
  have h12 : p 2 3 := Classical.byContradiction (fun t => c2407 h h9 h5 h1 h2 t _x18)
  have h13 : p 0 1 := Classical.byContradiction (fun t => c1391 h _x3 t h9 h0 h1 h2)
  have h14 : p 4 6 := Classical.byContradiction (fun t => c2507 h h5 h3 h2 t h10 h0)
  exact c122 h h7 h13 h4 h12 h11 h14
theorem c8664 (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 3 6 := fun t => c8652 h t _x18 _x3 _x15
  have h5 : ¬ p 1 3 := fun t => c8661 h t _x18 _x3 _x15
  have h6 : p 2 6 := Classical.byContradiction (fun t => c2387 h h2 h5 h4 t _x18 h0)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c2375 h h5 t _x18 h0 h1 h4)
  have h8 : ¬ p 1 4 := fun t => c8663 h t _x18 _x3 _x15
  have h9 : p 0 4 := Classical.byContradiction (fun t => c1139 h t _x3 h4 h1 h2 h8)
  have h10 : p 4 7 := Classical.byContradiction (fun t => c2511 h h8 h5 h4 h1 h0 t)
  have h11 : ¬ p 1 7 := fun t => c970 h h3 h9 h10 t h7 h6
  have h12 : p 0 7 := Classical.byContradiction (fun t => c1405 h t _x3 h4 h1 h2 h11)
  have h13 : p 3 4 := Classical.byContradiction (fun t => c2521 h h11 h8 t h4 h1 h0)
  have h14 : p 2 3 := Classical.byContradiction (fun t => c2407 h h11 h2 h1 h4 t _x18)
  exact c1814 h h12 h3 h6 h14 h13 h10
theorem c8665 (_x13 : ¬ p 1 7) (_x24 : p 4 6) (_x14 : ¬ p 2 3) (_x17 : p 2 6) (_x25 : p 4 7) (_x21 : ¬ p 3 6) (_x7 : p 0 7) (_x26 : ¬ p 5 6) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 2 := Classical.byContradiction (fun t => c2353 h _x13 t _x14 _x21 _x26 h0)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c1391 h _x3 t _x13 h0 _x26 _x21)
  exact c914 h _x7 h2 h1 _x17 _x24 _x25
theorem c8666 (_x17 : p 2 6) (_x7 : p 0 7) (_x19 : p 3 4) (_x10 : ¬ p 1 4) (_x9 : ¬ p 1 3) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c8664 h t _x3 _x15)
  have h4 : ¬ p 3 6 := fun t => c1820 h _x7 h2 t _x19 _x15 h3
  have h5 : p 4 7 := Classical.byContradiction (fun t => c2511 h _x10 _x9 h4 h1 h0 t)
  have h6 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h7 : p 0 4 := Classical.byContradiction (fun t => c1139 h t _x3 h4 h1 h6 _x10)
  have h8 : ¬ p 3 7 := fun t => c1816 h _x7 h2 _x17 _x15 _x19 t
  have h9 : ¬ p 2 3 := fun t => c1814 h _x7 h2 _x17 t _x19 h5
  have h10 : p 4 6 := Classical.byContradiction (fun t => c2519 h _x10 _x9 h8 h0 h1 t)
  have h11 : p 1 7 := Classical.byContradiction (fun t => c8665 h t h10 h9 _x17 h5 h4 _x7 h1 _x3)
  have h12 : ¬ p 1 6 := fun t => c962 h _x7 h7 _x15 _x17 t h11
  have h13 : ¬ p 0 1 := fun t => c932 h h7 t h11 h3 _x17 h10
  exact c1383 h _x3 h13 h12 h1 h0 h8
theorem c8667 (_x14 : ¬ p 2 3) (_x12 : ¬ p 1 6) (_x13 : p 1 7) (_x2 : p 0 2) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : p 3 7 := Classical.byContradiction (fun t => c2411 h _x12 h2 h0 t _x14 _x17)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c393 h _x3 t h2 h1 _x17 _x14)
  exact c284 h _x2 h4 _x13 h3 _x19 _x15
theorem c8668 (_x13 : p 1 7) (_x2 : p 0 2) (_x17 : ¬ p 2 6) (_x7 : p 0 7) (_x19 : p 3 4) (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c8664 h t _x3 _x15)
  have h5 : ¬ p 3 6 := fun t => c1820 h _x7 h3 t _x19 _x15 h4
  have h6 : p 0 4 := Classical.byContradiction (fun t => c1139 h t _x3 h5 h2 h1 _x10)
  have h7 : ¬ p 1 6 := fun t => c964 h h3 h6 _x15 h4 _x13 t
  have h8 : p 2 3 := Classical.byContradiction (fun t => c8667 h t h7 _x13 _x2 _x17 _x19 _x3 _x15)
  have h9 : ¬ p 4 6 := fun t => c1824 h _x7 h3 t _x19 h8 h4
  have h10 : ¬ p 1 2 := fun t => c360 h _x7 h6 _x19 h8 t _x13
  have h11 : ¬ p 0 1 := fun t => c278 h h6 t _x13 h4 h8 _x19
  have h12 : p 3 7 := Classical.byContradiction (fun t => c2531 h h1 _x10 h9 h5 t h0)
  have h13 : p 0 5 := Classical.byContradiction (fun t => c1137 h t _x3 h5 h9 _x10 h1)
  have h14 : p 2 5 := Classical.byContradiction (fun t => c367 h _x3 h11 h10 t h2 h5)
  exact c1732 h h13 h6 _x19 h12 h4 h14
theorem c8669 (_x7 : p 0 7) (_x19 : p 3 4) (_x10 : ¬ p 1 4) (_x9 : ¬ p 1 3) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 7 := Classical.byContradiction (fun t => c8664 h t _x3 _x15)
  have h2 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 3 6 := fun t => c1820 h _x7 h4 t _x19 _x15 h1
  have h6 : p 4 7 := Classical.byContradiction (fun t => c2511 h _x10 _x9 h5 h2 h0 t)
  have h7 : ¬ p 2 6 := fun t => c8666 h t _x7 _x19 _x10 _x9 _x3 _x15
  have h8 : p 0 2 := Classical.byContradiction (fun t => c443 h _x3 t h7 h2 h3 _x9)
  have h9 : ¬ p 1 7 := fun t => c8668 h t h8 h7 _x7 _x19 _x10 _x3 _x15
  have h10 : p 0 1 := Classical.byContradiction (fun t => c1391 h _x3 t h9 h0 h2 h5)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c2385 h h9 _x9 h5 h7 t h0)
  have h12 : p 2 3 := Classical.byContradiction (fun t => c2377 h h9 _x9 t h7 h2 h0)
  have h13 : ¬ p 1 2 := fun t => c242 h _x7 h10 t h12 _x19 h6
  have h14 : ¬ p 0 5 := fun t => c1742 h _x7 t h11 h12 _x19 h6
  exact c447 h h14 _x3 _x9 h13 h7 h2
theorem c8670 (_x21 : p 3 6) (_x2 : p 0 2) (_x23 : p 4 5) (_x12 : p 1 6) (_x19 : p 3 4) (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 7 := Classical.byContradiction (fun t => c8664 h t _x3 _x15)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : ¬ p 0 1 := fun t => c164 h _x2 t _x12 _x21 _x19 _x15
  have h4 : ¬ p 4 7 := fun t => c1774 h h2 _x2 h1 t _x19 _x21
  have h5 : ¬ p 3 5 := fun t => c1530 h h2 _x2 _x15 _x23 t _x21
  exact c1199 h _x3 h3 _x10 h4 h0 h5
theorem c8671 (_x21 : ¬ p 3 6) (_x12 : p 1 6) (_x7 : ¬ p 0 7) (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c8664 h t _x3 _x15)
  have h1 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c1139 h t _x3 _x21 h1 h2 _x10)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1405 h _x7 _x3 _x21 h1 h2 t)
  exact c964 h h3 h4 _x15 h0 h5 _x12
theorem c8672 (_x19 : p 3 4) (_x10 : ¬ p 1 4) (_x9 : ¬ p 1 3) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 7 := Classical.byContradiction (fun t => c8664 h t _x3 _x15)
  have h2 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 0 7 := fun t => c8669 h t _x19 _x10 _x9 _x3 _x15
  have h6 : p 1 6 := Classical.byContradiction (fun t => c1393 h h5 _x3 _x9 t h2 h0)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c1225 h h5 _x3 _x9 _x10 t h0)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c8671 h t h6 h5 _x10 _x3 _x15)
  have h9 : ¬ p 1 7 := fun t => c2348 h t h6 h8 _x19 _x15 h1
  have h10 : ¬ p 0 2 := fun t => c8670 h h8 t h7 h6 _x19 _x10 _x3 _x15
  have h11 : p 2 6 := Classical.byContradiction (fun t => c443 h _x3 h10 t h2 h3 _x9)
  have h12 : p 2 3 := Classical.byContradiction (fun t => c541 h h5 h10 t _x9 h3 h0)
  have h13 : p 2 5 := Classical.byContradiction (fun t => c555 h _x3 h10 t h0 h9 _x9)
  have h14 : ¬ p 0 5 := fun t => c1632 h h4 t h7 _x19 h12 h11
  have h15 : ¬ p 0 4 := fun t => c1614 h h4 t h7 h13 h12 h8
  have h16 : p 4 7 := Classical.byContradiction (fun t => c1227 h h14 _x3 _x9 _x10 t h0)
  have h17 : p 3 5 := Classical.byContradiction (fun t => c1251 h h15 _x3 t h0 h9 _x10)
  exact c2632 h h1 h11 h8 h17 h7 h16
theorem c8673 (_x2 : ¬ p 0 2) (_x13 : ¬ p 1 7) (_x10 : ¬ p 1 4) (_x9 : ¬ p 1 3) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 4 := fun t => c8672 h t _x10 _x9 _x3 _x15
  have h2 : p 0 5 := Classical.byContradiction (fun t => c1239 h t _x3 h1 _x10 _x13 h0)
  have h3 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h4 : p 4 6 := Classical.byContradiction (fun t => c2497 h _x13 _x9 h1 t h3 h0)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c2521 h _x13 _x10 h1 t h3 h0)
  have h6 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1237 h t _x3 h1 _x10 h6 h0)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c8664 h t _x3 _x15)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h10 : p 2 6 := Classical.byContradiction (fun t => c443 h _x3 _x2 t h3 h6 _x9)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c555 h _x3 _x2 t h0 _x13 _x9)
  have h12 : ¬ p 4 5 := fun t => c1946 h h7 h2 t h4 h10 h8
  have h13 : ¬ p 3 7 := fun t => c1872 h h9 h2 h11 h8 t h5
  have h14 : ¬ p 4 7 := fun t => c1942 h h7 h2 h11 h10 h4 t
  have h15 : p 0 1 := Classical.byContradiction (fun t => c1195 h _x3 t _x10 h12 h0 h13)
  have h16 : p 1 6 := Classical.byContradiction (fun t => c2513 h t _x9 h13 h14 h12 h3)
  exact c926 h h7 h15 h16 h4 _x15 h8
theorem c8674 (_x13 : ¬ p 1 7) (_x10 : ¬ p 1 4) (_x9 : ¬ p 1 3) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : ¬ p 3 4 := fun t => c8672 h t _x10 _x9 _x3 _x15
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1237 h t _x3 h2 _x10 h1 h0)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c8664 h t _x3 _x15)
  have h5 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h6 : p 3 6 := Classical.byContradiction (fun t => c2521 h _x13 _x10 h2 t h5 h0)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c2497 h _x13 _x9 h2 t h5 h0)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1239 h t _x3 h2 _x10 _x13 h0)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c8673 h t _x13 _x10 _x9 _x3 _x15)
  have h10 : ¬ p 3 7 := fun t => c1758 h h3 h9 _x15 h7 h6 t
  have h11 : p 0 4 := Classical.byContradiction (fun t => c1259 h t _x3 h10 h0 h1 _x10)
  have h12 : p 1 6 := Classical.byContradiction (fun t => c2523 h t _x10 h2 h10 h0 h5)
  have h13 : ¬ p 2 3 := fun t => c1808 h h3 h11 h7 h6 t h4
  have h14 : ¬ p 0 1 := fun t => c926 h h3 t h12 h7 _x15 h4
  have h15 : p 2 6 := Classical.byContradiction (fun t => c2377 h _x13 _x9 h13 t h5 h0)
  have h16 : p 4 5 := Classical.byContradiction (fun t => c1195 h _x3 h14 _x10 t h0 h10)
  exact c1946 h h3 h8 h16 h7 h15 h4
theorem c8675 (_x12 : p 1 6) (_x2 : p 0 2) (_x10 : ¬ p 1 4) (_x9 : ¬ p 1 3) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 7 := Classical.byContradiction (fun t => c8674 h t _x10 _x9 _x3 _x15)
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : ¬ p 3 4 := fun t => c8672 h t _x10 _x9 _x3 _x15
  have h4 : p 0 7 := Classical.byContradiction (fun t => c1237 h t _x3 h3 _x10 h2 h0)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c8664 h t _x3 _x15)
  have h6 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h7 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h8 : ¬ p 4 6 := fun t => c942 h h4 _x2 _x15 t _x12 h1
  have h9 : ¬ p 0 4 := fun t => c964 h h7 t _x15 h5 h1 _x12
  exact c1111 h h9 _x3 _x9 h2 h6 h8
theorem c8676 (_x1 : p 0 1) (_x4 : p 0 4) (_x25 : p 4 7) (_x22 : p 3 7) (_x13 : p 1 7) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 2 6 := fun t => c934 h h1 _x1 _x13 _x25 _x15 t
  have h3 : ¬ p 2 3 := fun t => c282 h _x4 _x1 _x13 _x22 t _x15
  exact c2135 h h0 _x10 _x19 h3 h2 _x26
theorem c8677 (_x2 : p 0 2) (_x10 : ¬ p 1 4) (_x9 : ¬ p 1 3) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 7 := Classical.byContradiction (fun t => c8674 h t _x10 _x9 _x3 _x15)
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : ¬ p 3 4 := fun t => c8672 h t _x10 _x9 _x3 _x15
  have h4 : p 0 7 := Classical.byContradiction (fun t => c1237 h t _x3 h3 _x10 h2 h0)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c8664 h t _x3 _x15)
  have h6 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h7 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h8 : ¬ p 1 6 := fun t => c8675 h t _x2 _x10 _x9 _x3 _x15
  have h9 : p 3 7 := Classical.byContradiction (fun t => c2523 h h8 _x10 h3 t h0 h6)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c1119 h t _x3 h3 _x10 h8 h6)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c2499 h h8 _x9 h3 t h0 h6)
  have h12 : ¬ p 3 6 := fun t => c1760 h h7 _x2 _x15 h11 h9 t
  have h13 : p 0 4 := Classical.byContradiction (fun t => c1139 h t _x3 h12 h6 h2 _x10)
  have h14 : ¬ p 0 1 := fun t => c8676 h t h13 h11 h9 h1 h3 _x10 h6 _x15
  have h15 : p 4 5 := Classical.byContradiction (fun t => c1075 h _x3 h14 _x10 t h6 h12)
  have h16 : p 4 6 := Classical.byContradiction (fun t => c1091 h _x3 h14 h2 h6 t h3)
  have h17 : ¬ p 2 5 := fun t => c1964 h h4 h7 h16 h15 t h5
  have h18 : ¬ p 2 3 := fun t => c1642 h h10 _x2 t h9 h11 h15
  exact c2133 h h8 _x10 h3 h18 h17 h6
theorem c8678 (_x12 : ¬ p 1 6) (_x10 : ¬ p 1 4) (_x9 : ¬ p 1 3) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : ¬ p 3 4 := fun t => c8672 h t _x10 _x9 _x3 _x15
  have h3 : ¬ p 0 2 := fun t => c8677 h t _x10 _x9 _x3 _x15
  have h4 : p 2 5 := Classical.byContradiction (fun t => c79 h _x3 h3 t h1 _x10 h2)
  have h5 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h6 : p 2 6 := Classical.byContradiction (fun t => c443 h _x3 h3 t h5 h1 _x9)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c8674 h t _x10 _x9 _x3 _x15)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c8664 h t _x3 _x15)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h10 : p 3 7 := Classical.byContradiction (fun t => c2523 h _x12 _x10 h2 t h0 h5)
  have h11 : p 0 5 := Classical.byContradiction (fun t => c1119 h t _x3 h2 _x10 _x12 h5)
  have h12 : p 4 7 := Classical.byContradiction (fun t => c2499 h _x12 _x9 h2 t h0 h5)
  have h13 : ¬ p 3 6 := fun t => c1872 h h9 h11 h4 h8 h10 t
  have h14 : ¬ p 0 1 := fun t => c834 h h11 t h7 h12 _x15 h4
  have h15 : ¬ p 4 5 := fun t => c1948 h h9 h11 t h12 h8 h6
  exact c1075 h _x3 h14 _x10 h15 h5 h13
theorem c8679 (_x10 : ¬ p 1 4) (_x9 : ¬ p 1 3) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 7 := Classical.byContradiction (fun t => c8664 h t _x3 _x15)
  have h2 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 3 4 := fun t => c8672 h t _x10 _x9 _x3 _x15
  have h6 : p 1 7 := Classical.byContradiction (fun t => c8674 h t _x10 _x9 _x3 _x15)
  have h7 : ¬ p 0 2 := fun t => c8677 h t _x10 _x9 _x3 _x15
  have h8 : p 2 5 := Classical.byContradiction (fun t => c79 h _x3 h7 t h3 _x10 h5)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c8678 h t _x10 _x9 _x3 _x15)
  have h10 : ¬ p 0 4 := fun t => c964 h h4 t _x15 h1 h6 h9
  have h11 : ¬ p 0 5 := fun t => c1036 h h4 t h8 h1 h6 h9
  have h12 : p 4 7 := Classical.byContradiction (fun t => c1231 h h10 _x3 _x9 h3 h0 t)
  have h13 : p 3 6 := Classical.byContradiction (fun t => c1139 h h10 _x3 t h2 h3 _x10)
  have h14 : p 2 3 := Classical.byContradiction (fun t => c65 h h11 h7 t h5 _x10 h3)
  exact c2346 h h6 h9 h13 h14 _x15 h12
theorem c8680 (_x12 : p 1 6) (_x13 : p 1 7) (_x9 : ¬ p 1 3) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c8679 h t _x9 _x3 _x15)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c8664 h t _x3 _x15)
  have h3 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h4 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 0 7 := fun t => c976 h t h5 _x12 h1 _x15 h2
  have h7 : ¬ p 0 4 := fun t => c964 h h5 t _x15 h2 _x13 _x12
  have h8 : p 4 7 := Classical.byContradiction (fun t => c1231 h h7 _x3 _x9 h4 h0 t)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c1269 h h6 h7 t _x9 h4 h0)
  have h10 : p 4 6 := Classical.byContradiction (fun t => c1111 h h7 _x3 _x9 h4 h3 t)
  have h11 : ¬ p 0 2 := fun t => c956 h h5 t h2 h8 h1 _x12
  have h12 : ¬ p 2 3 := fun t => c2352 h _x13 _x12 h10 h9 t h2
  exact c541 h h6 h11 h12 _x9 h4 h0
theorem c8681 (_x19 : p 3 4) (_x2 : p 0 2) (_x7 : p 0 7) (_x12 : ¬ p 1 6) (_x13 : p 1 7) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h1 : ¬ p 2 6 := fun t => c980 h _x7 h0 t _x15 _x10 _x13
  have h2 : ¬ p 2 3 := fun t => c306 h _x7 _x2 t _x19 _x10 _x13
  exact c8667 h h2 _x12 _x13 _x2 h1 _x19 _x3 _x15
theorem c8682 (_x13 : p 1 7) (_x9 : ¬ p 1 3) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c8679 h t _x9 _x3 _x15)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c8664 h t _x3 _x15)
  have h3 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h4 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 1 6 := fun t => c8680 h t _x13 _x9 _x3 _x15
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1393 h t _x3 _x9 h6 h3 h0)
  have h8 : ¬ p 2 6 := fun t => c980 h h7 h5 t _x15 h1 _x13
  have h9 : p 0 2 := Classical.byContradiction (fun t => c443 h _x3 t h8 h3 h4 _x9)
  have h10 : ¬ p 4 6 := fun t => c952 h h5 h9 h2 _x13 h1 t
  have h11 : p 0 4 := Classical.byContradiction (fun t => c1111 h t _x3 _x9 h4 h3 h10)
  have h12 : ¬ p 3 4 := fun t => c8681 h t h9 h7 h6 _x13 h1 _x3 _x15
  have h13 : p 2 5 := Classical.byContradiction (fun t => c2107 h h4 _x9 h12 h10 h8 t)
  have h14 : p 0 5 := Classical.byContradiction (fun t => c1123 h t _x3 h12 h10 h6 h4)
  exact c884 h h14 h11 h1 _x13 h2 h13
theorem c8683 (_x17 : ¬ p 2 6) (_x19 : ¬ p 3 4) (_x7 : p 0 7) (_x9 : ¬ p 1 3) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c8679 h t _x9 _x3 _x15)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c8664 h t _x3 _x15)
  have h4 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h5 : ¬ p 1 7 := fun t => c8682 h t _x9 _x3 _x15
  have h6 : p 4 6 := Classical.byContradiction (fun t => c2497 h h5 _x9 _x19 t h4 h0)
  have h7 : ¬ p 1 2 := fun t => c982 h _x7 h1 h6 h2 t h3
  have h8 : p 2 3 := Classical.byContradiction (fun t => c2377 h h5 _x9 t _x17 h4 h0)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c447 h t _x3 _x9 h7 _x17 h4)
  have h10 : p 3 7 := Classical.byContradiction (fun t => c2367 h _x9 h7 _x17 h4 h0 t)
  have h11 : p 4 5 := Classical.byContradiction (fun t => c2087 h _x9 h7 _x17 h4 t _x19)
  exact c1750 h _x7 h9 h11 _x15 h8 h10
theorem c8684 (_x19 : ¬ p 3 4) (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1393 h t _x3 _x9 _x12 h1 h0)
  have h3 : ¬ p 1 7 := fun t => c8682 h t _x9 _x3 _x15
  have h4 : p 1 4 := Classical.byContradiction (fun t => c8679 h t _x9 _x3 _x15)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c8664 h t _x3 _x15)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c2499 h _x12 _x9 _x19 t h0 h1)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c2497 h h3 _x9 _x19 t h1 h0)
  have h9 : p 2 6 := Classical.byContradiction (fun t => c8683 h t _x19 h2 _x9 _x3 _x15)
  have h10 : ¬ p 0 1 := fun t => c920 h h6 t h4 h7 h5 h9
  have h11 : p 3 6 := Classical.byContradiction (fun t => c1391 h _x3 h10 h3 h0 h1 t)
  have h12 : p 3 7 := Classical.byContradiction (fun t => c1383 h _x3 h10 _x12 h1 h0 t)
  have h13 : p 4 5 := Classical.byContradiction (fun t => c1103 h _x3 h10 _x12 h1 t _x19)
  have h14 : ¬ p 0 2 := fun t => c1760 h h6 t _x15 h7 h12 h11
  have h15 : ¬ p 2 5 := fun t => c1964 h h2 h6 h8 h13 t h5
  exact c555 h _x3 h14 h15 h0 h3 _x9
end A5.SixCert
