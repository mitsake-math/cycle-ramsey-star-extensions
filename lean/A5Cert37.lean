import A5Cert36
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c7467 (_x22 : p 3 7) (_x10 : p 1 4) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c2200 h _x10 _x8 _x18 _x22 _x20 t
  have h1 : ¬ p 1 5 := fun t => c2252 h t _x10 _x15 _x18 _x22 _x20
  exact c1229 h _x7 _x3 _x9 h1 h0 _x25
theorem c7468 (_x11 : ¬ p 1 5) (_x22 : ¬ p 3 7) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 5 := Classical.byContradiction (fun t => c1229 h _x7 _x3 _x9 _x11 t _x25)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c1433 h _x7 _x6 t _x9 _x11 h0)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c1411 h _x6 _x3 _x22 h0 _x11 t)
  exact c2058 h h3 _x8 _x15 h1 _x20 h2
theorem c7469 (_x14 : p 2 3) (_x21 : ¬ p 3 6) (_x23 : p 4 5) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c7464 h t _x8 _x3 _x7 _x25 _x9 _x15 _x6 _x20 _x18)
  have h2 : ¬ p 0 5 := fun t => c7465 h _x8 t _x3 _x7 _x25 _x9 _x15 _x14 _x6 _x20 _x18
  have h3 : ¬ p 1 7 := fun t => c2264 h t h1 _x23 _x20 _x14 _x18
  exact c1425 h _x6 h2 h0 h3 _x9 _x21
theorem c7470 (_x5 : ¬ p 0 5) (_x16 : p 2 5) (_x21 : ¬ p 3 6) (_x10 : p 1 4) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 7 := Classical.byContradiction (fun t => c1425 h _x6 _x5 h0 t _x9 _x21)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c2027 h _x6 _x5 h0 _x25 t _x21)
  exact c2258 h h1 _x10 h2 _x20 _x16 _x18
theorem c7471 (_x13 : p 1 7) (_x5 : p 0 5) (_x12 : p 1 6) (_x23 : p 4 5) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 1 := fun t => c830 h _x5 t _x13 _x18 _x15 _x23
  have h2 : ¬ p 5 6 := fun t => c2496 h _x13 _x12 t _x23 _x15 _x18
  exact c1371 h _x6 h1 _x9 _x22 h0 h2
theorem c7472 (_x12 : p 1 6) (_x23 : p 4 5) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c7464 h t _x8 _x3 _x7 _x25 _x9 _x15 _x6 _x20 _x18)
  have h2 : ¬ p 3 7 := fun t => c7467 h t h1 _x8 _x3 _x7 _x25 _x9 _x15 _x20 _x18
  have h3 : ¬ p 3 6 := fun t => c2058 h _x12 _x8 _x15 _x23 _x20 t
  have h4 : ¬ p 2 3 := fun t => c7469 h t h3 _x23 _x8 _x3 _x7 _x25 _x9 _x15 _x6 _x20 _x18
  have h5 : p 2 5 := Classical.byContradiction (fun t => c1889 h _x7 _x6 h3 h4 t h0)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c7470 h t h5 h3 h1 _x25 _x9 _x6 _x20 _x18)
  have h7 : ¬ p 1 7 := fun t => c7471 h t h6 _x12 _x23 h2 _x9 _x15 _x6 _x18
  have h8 : p 2 6 := Classical.byContradiction (fun t => c667 h _x7 _x6 t h4 _x9 h7)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c1395 h _x6 _x3 _x9 h7 h0 t)
  have h10 : p 0 4 := Classical.byContradiction (fun t => c1353 h _x6 t _x25 h7 _x9 h3)
  exact c760 h h6 h10 h1 _x8 h8 h9
theorem c7473 (_x12 : ¬ p 1 6) (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c7464 h t _x8 _x3 _x7 _x25 _x9 _x15 _x6 _x20 _x18)
  have h2 : ¬ p 3 7 := fun t => c7467 h t h1 _x8 _x3 _x7 _x25 _x9 _x15 _x20 _x18
  have h3 : p 1 5 := Classical.byContradiction (fun t => c7468 h t h2 _x8 _x3 _x7 _x25 _x9 _x15 _x6 _x20)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c1321 h _x7 _x3 _x9 _x12 t _x25)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c1427 h _x6 t h0 h2 _x9 _x12)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c1357 h _x7 _x6 _x12 _x9 t _x25)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c1393 h _x7 _x3 _x9 _x12 t h0)
  have h8 : ¬ p 0 2 := fun t => c724 h h5 t _x8 h1 h4 h7
  have h9 : ¬ p 3 6 := fun t => c2062 h h3 _x8 _x15 h4 t _x20
  have h10 : ¬ p 2 6 := fun t => c2086 h h1 _x8 t h7 _x20 h6
  have h11 : ¬ p 1 7 := fun t => c2276 h t h3 _x20 h6 _x15 _x18
  exact c637 h _x7 h8 h10 h9 _x9 h11
theorem c7474 (_x8 : p 1 2) (_x3 : ¬ p 0 3) (_x18 : p 2 7) (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c7464 h t _x8 _x3 _x7 _x25 _x9 _x15 _x6 _x20 _x18)
  have h2 : ¬ p 3 7 := fun t => c7467 h t h1 _x8 _x3 _x7 _x25 _x9 _x15 _x20 _x18
  have h3 : p 1 5 := Classical.byContradiction (fun t => c7468 h t h2 _x8 _x3 _x7 _x25 _x9 _x15 _x6 _x20)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c7473 h t _x8 _x3 _x7 _x25 _x9 _x15 _x6 _x20 _x18)
  have h5 : ¬ p 4 5 := fun t => c7472 h h4 t _x8 _x3 _x7 _x25 _x9 _x15 _x6 _x20 _x18
  have h6 : p 4 6 := Classical.byContradiction (fun t => c1989 h _x6 _x3 h2 h0 h5 t)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c1985 h _x6 _x3 h2 _x25 h5 t)
  have h8 : ¬ p 3 6 := fun t => c2062 h h3 _x8 _x15 h6 t _x20
  have h9 : ¬ p 3 4 := fun t => c2054 h h4 _x8 _x15 t _x20 h7
  exact c2029 h _x7 _x6 h8 h9 h5 h0
theorem c7475 (_x23 : ¬ p 4 5) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 2 := fun t => c7474 h t _x3 _x18 _x7 _x25 _x9 _x15 _x6 _x20
  have h2 : p 2 6 := Classical.byContradiction (fun t => c7466 h h1 _x7 _x25 _x9 _x15 t _x6 _x20 _x18)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c1229 h _x7 _x3 _x9 t _x23 _x25)
  have h4 : ¬ p 3 7 := fun t => c2252 h h3 _x10 _x15 _x18 t _x20
  have h5 : ¬ p 3 6 := fun t => c2132 h h3 _x10 _x15 h2 t _x20
  have h6 : p 4 6 := Classical.byContradiction (fun t => c1989 h _x6 _x3 h4 h0 _x23 t)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c1985 h _x6 _x3 h4 _x25 _x23 t)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c1999 h _x6 t _x23 h0 h4 h5)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c2019 h _x6 t _x23 _x25 h4 h5)
  have h10 : ¬ p 2 3 := fun t => c2146 h h3 _x10 h6 h2 t _x20
  have h11 : ¬ p 0 2 := fun t => c754 h h9 t h2 h6 _x10 h3
  have h12 : ¬ p 1 7 := fun t => c2480 h t h3 h7 h6 _x15 _x18
  have h13 : ¬ p 1 6 := fun t => c772 h h9 h8 _x15 h2 t h3
  exact c629 h _x7 h11 h10 h5 h13 h12
theorem c7476 (_x12 : ¬ p 1 6) (_x23 : p 4 5) (_x10 : p 1 4) (_x17 : p 2 6) (_x8 : ¬ p 1 2) (_x3 : ¬ p 0 3) (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c1321 h _x7 _x3 _x9 _x12 t _x25)
  have h2 : ¬ p 3 7 := fun t => c2636 h _x18 _x17 h1 _x23 _x20 t
  have h3 : p 2 3 := Classical.byContradiction (fun t => c661 h _x7 _x6 _x12 _x8 t h2)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c1411 h _x6 _x3 h2 h0 t _x12)
  exact c2146 h h4 _x10 h1 _x17 h3 _x20
theorem c7477 (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 2 := fun t => c7474 h t _x3 _x18 _x7 _x25 _x9 _x15 _x6 _x20
  have h2 : p 2 6 := Classical.byContradiction (fun t => c7466 h h1 _x7 _x25 _x9 _x15 t _x6 _x20 _x18)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c565 h _x7 _x3 _x9 h1 t h0)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c7475 h t _x10 _x3 _x7 _x25 _x9 _x15 _x6 _x20 _x18)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c7476 h t h4 _x10 h2 h1 _x3 _x7 _x25 _x9 _x6 _x20 _x18)
  have h6 : ¬ p 3 6 := fun t => c2130 h h5 _x10 _x15 h3 _x20 t
  have h7 : ¬ p 2 3 := fun t => c2144 h h5 _x10 h4 _x20 t h2
  have h8 : p 1 5 := Classical.byContradiction (fun t => c1433 h _x7 _x6 h6 _x9 t h0)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c7470 h t h3 h6 _x10 _x25 _x9 _x6 _x20 _x18)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c671 h _x7 _x6 h6 h7 h1 t)
  have h11 : ¬ p 3 7 := fun t => c2252 h h8 _x10 _x15 _x18 t _x20
  exact c7471 h h10 h9 h5 h4 h11 _x9 _x15 _x6 _x18
theorem c7478 (_x3 : ¬ p 0 3) (_x7 : ¬ p 0 7) (_x18 : p 2 7) (_x20 : p 3 5) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 2 := fun t => c7474 h t _x3 _x18 _x7 _x25 _x9 _x15 _x6 _x20
  have h2 : p 2 6 := Classical.byContradiction (fun t => c7466 h h1 _x7 _x25 _x9 _x15 t _x6 _x20 _x18)
  have h3 : ¬ p 1 4 := fun t => c7477 h t _x3 _x7 _x25 _x9 _x15 _x6 _x20 _x18
  have h4 : p 3 6 := Classical.byContradiction (fun t => c1361 h _x7 _x6 t _x9 h3 _x25)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c1227 h t _x3 _x9 h3 _x25 h0)
  have h6 : p 4 5 := Classical.byContradiction (fun t => c1225 h _x7 _x3 _x9 h3 t h0)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c333 h _x7 _x3 t h1 h3 _x25)
  have h8 : ¬ p 0 4 := fun t => c1604 h h5 t _x15 h2 h4 _x20
  have h9 : p 1 5 := Classical.byContradiction (fun t => c1231 h h8 _x3 _x9 t h0 _x25)
  have h10 : ¬ p 1 7 := fun t => c2402 h t h9 _x20 h4 h2 _x18
  have h11 : ¬ p 1 6 := fun t => c2158 h t h9 h6 _x15 h7 h4
  have h12 : p 4 6 := Classical.byContradiction (fun t => c1323 h _x6 _x3 _x9 h10 _x25 t)
  have h13 : p 3 7 := Classical.byContradiction (fun t => c1339 h _x6 _x3 t _x25 h3 h11)
  exact c2636 h _x18 h2 h12 h6 _x20 h13
theorem c7479 (_x12 : ¬ p 1 6) (_x23 : p 4 5) (_x21 : p 3 6) (_x10 : ¬ p 1 4) (_x3 : p 0 3) (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x15 : p 2 4) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 0 5 := Classical.byContradiction (fun t => c1499 h _x6 t h0 _x25 _x10 _x12)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c945 h _x7 h1 t _x12 _x10 _x25)
  exact c1590 h h2 _x3 _x21 h3 _x15 _x23
theorem c7480 (_x23 : p 4 5) (_x10 : ¬ p 1 4) (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c7478 h t _x7 _x18 _x20 _x25 _x9 _x15 _x6)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : p 2 3 := Classical.byContradiction (fun t => c301 h _x7 h2 t _x9 _x10 _x25)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c1361 h _x7 _x6 t _x9 _x10 _x25)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c7479 h t _x23 h4 _x10 h1 _x7 _x25 _x15 _x6)
  have h6 : ¬ p 1 2 := fun t => c2058 h h5 t _x15 _x23 _x20 h4
  have h7 : ¬ p 1 5 := fun t => c2158 h h5 t _x23 _x15 h3 h4
  have h8 : p 2 6 := Classical.byContradiction (fun t => c7466 h h6 _x7 _x25 _x9 _x15 t _x6 _x20 _x18)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c1509 h _x7 _x6 t h7 _x10 _x25)
  have h10 : p 0 4 := Classical.byContradiction (fun t => c847 h t h2 h6 h7 h0 _x25)
  exact c1572 h h10 h1 h3 h8 h9 _x23
theorem c7481 (_x11 : ¬ p 1 5) (_x4 : ¬ p 0 4) (_x8 : p 1 2) (_x12 : p 1 6) (_x10 : ¬ p 1 4) (_x2 : ¬ p 0 2) (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 5 := Classical.byContradiction (fun t => c861 h _x7 _x2 t _x11 _x10 _x25)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c1505 h _x7 _x6 t _x10 _x11 h0)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c1269 h _x7 _x4 t _x9 _x11 h0)
  exact c2066 h _x12 _x8 h1 _x20 h3 h2
theorem c7482 (_x17 : p 2 6) (_x24 : ¬ p 4 6) (_x11 : p 1 5) (_x8 : p 1 2) (_x21 : p 3 6) (_x10 : ¬ p 1 4) (_x3 : p 0 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 7 := fun t => c2402 h t _x11 _x20 _x21 _x17 _x18
  have h2 : ¬ p 0 5 := fun t => c468 h t _x3 _x21 _x17 _x8 _x11
  exact c1497 h _x6 h2 h0 h1 _x10 _x24
theorem c7483 (_x10 : ¬ p 1 4) (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x18 : p 2 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c7478 h t _x7 _x18 _x20 _x25 _x9 _x15 _x6)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : p 3 6 := Classical.byContradiction (fun t => c1361 h _x7 _x6 t _x9 _x10 _x25)
  have h4 : ¬ p 4 5 := fun t => c7480 h t _x10 _x7 _x25 _x9 _x15 _x6 _x20 _x18
  have h5 : p 1 6 := Classical.byContradiction (fun t => c1501 h _x7 _x6 t _x10 h4 h0)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c841 h _x7 h2 t _x10 h4 h0)
  have h7 : ¬ p 0 4 := fun t => c226 h t h1 h3 h5 h6 _x15
  have h8 : p 1 5 := Classical.byContradiction (fun t => c7481 h t h7 h6 h5 _x10 h2 _x7 _x25 _x9 _x6 _x20)
  have h9 : ¬ p 4 6 := fun t => c2062 h h8 h6 _x15 t h3 _x20
  have h10 : ¬ p 2 6 := fun t => c7482 h t h9 h8 h6 h3 _x10 h1 _x6 _x20 _x18
  exact c1905 h _x7 h2 h10 h9 h4 h0
theorem c7484 (_x21 : p 3 6) (_x12 : p 1 6) (_x23 : ¬ p 4 5) (_x10 : p 1 4) (_x3 : p 0 3) (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 2 5 := fun t => c2130 h _x12 _x10 _x15 t _x20 _x21
  have h3 : p 2 6 := Classical.byContradiction (fun t => c1959 h _x7 _x6 t h2 _x23 _x25)
  have h4 : ¬ p 0 1 := fun t => c148 h _x3 t _x10 _x15 h3 _x21
  have h5 : ¬ p 1 5 := fun t => c2132 h t _x10 _x15 h3 _x21 _x20
  have h6 : p 3 4 := Classical.byContradiction (fun t => c1177 h _x7 h4 _x9 t _x23 h0)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c835 h h1 h4 t _x25 _x23 h2)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c823 h h1 h4 h5 _x23 _x25 t)
  exact c2348 h h7 _x12 _x21 h6 _x15 h8
theorem c7485 (_x12 : p 1 6) (_x23 : ¬ p 4 5) (_x10 : p 1 4) (_x3 : p 0 3) (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 3 6 := fun t => c7484 h t _x12 _x23 _x10 _x3 _x7 _x25 _x9 _x15 _x6 _x20
  have h3 : p 3 4 := Classical.byContradiction (fun t => c2029 h _x7 _x6 h2 t _x23 h0)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c1433 h _x7 _x6 h2 _x9 t h0)
  have h5 : ¬ p 2 6 := fun t => c2156 h _x12 h4 _x20 h3 _x15 t
  have h6 : p 2 5 := Classical.byContradiction (fun t => c1959 h _x7 _x6 h5 t _x23 _x25)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c637 h _x7 h1 h5 h2 _x9 t)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c1905 h _x7 h1 h5 t _x23 h0)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c1909 h _x7 h1 h5 t _x23 _x25)
  have h10 : ¬ p 0 1 := fun t => c28 h _x3 t _x10 _x15 h6 _x20
  have h11 : p 0 4 := Classical.byContradiction (fun t => c3578 h t h1 h7 h8 h10 h5 _x3 h4 _x9 _x25 h9)
  exact c1128 h h11 _x3 _x20 h4 _x12 h8
theorem c7486 (_x17 : ¬ p 2 6) (_x21 : ¬ p 3 6) (_x12 : ¬ p 1 6) (_x23 : ¬ p 4 5) (_x10 : p 1 4) (_x2 : ¬ p 0 2) (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c633 h _x7 _x2 _x17 _x12 _x9 t)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c1959 h _x7 _x6 _x17 t _x23 _x25)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c637 h _x7 _x2 _x17 _x21 _x9 t)
  exact c2250 h h2 _x10 _x15 h1 _x20 h0
theorem c7487 (_x18 : ¬ p 2 7) (_x17 : p 2 6) (_x11 : p 1 5) (_x12 : ¬ p 1 6) (_x23 : ¬ p 4 5) (_x10 : p 1 4) (_x2 : ¬ p 0 2) (_x7 : ¬ p 0 7) (_x9 : ¬ p 1 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 3 := Classical.byContradiction (fun t => c663 h _x7 _x6 _x12 _x9 t _x18)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c1917 h _x6 _x2 _x18 h0 _x23 t)
  exact c2146 h _x11 _x10 h2 _x17 h1 _x20
theorem c7488 (_x21 : ¬ p 3 6) (_x23 : ¬ p 4 5) (_x10 : p 1 4) (_x3 : p 0 3) (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 1 6 := fun t => c7485 h t _x23 _x10 _x3 _x7 _x25 _x9 _x15 _x6 _x20
  have h1 : p 3 4 := Classical.byContradiction (fun t => c1357 h _x7 _x6 h0 _x9 t _x25)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c1503 h _x7 _x6 h0 t _x23 _x25)
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : p 2 6 := Classical.byContradiction (fun t => c7486 h t _x21 h0 _x23 _x10 h3 _x7 _x25 _x9 _x15 _x6 _x20)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c7487 h t h4 h2 h0 _x23 _x10 h3 _x7 _x9 _x6 _x20)
  have h6 : ¬ p 1 7 := fun t => c2276 h t h2 _x20 h1 _x15 h5
  have h7 : p 0 5 := Classical.byContradiction (fun t => c1491 h _x6 t _x23 _x25 h6 h0)
  have h8 : p 5 6 := Classical.byContradiction (fun t => c2509 h h6 _x9 _x21 t _x23 _x25)
  exact c1576 h h7 _x3 h1 _x15 h4 h8
theorem c7489 (_x23 : ¬ p 4 5) (_x10 : p 1 4) (_x3 : p 0 3) (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 1 6 := fun t => c7485 h t _x23 _x10 _x3 _x7 _x25 _x9 _x15 _x6 _x20
  have h2 : p 1 5 := Classical.byContradiction (fun t => c1503 h _x7 _x6 h1 t _x23 _x25)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c7488 h t _x23 _x10 _x3 _x7 _x25 _x9 _x15 _x6 _x20)
  have h4 : ¬ p 2 6 := fun t => c2132 h h2 _x10 _x15 t h3 _x20
  have h5 : p 3 7 := Classical.byContradiction (fun t => c633 h _x7 h0 h4 h1 _x9 t)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c1959 h _x7 _x6 h4 t _x23 _x25)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c1909 h _x7 h0 h4 t _x23 _x25)
  have h8 : ¬ p 2 7 := fun t => c2252 h h2 _x10 _x15 t h5 _x20
  have h9 : ¬ p 0 1 := fun t => c28 h _x3 t _x10 _x15 h6 _x20
  have h10 : ¬ p 0 4 := fun t => c1596 h t _x3 h3 h7 h6 _x15
  exact c923 h h10 h9 h1 h4 h8 _x25
theorem c7490 (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x23 : p 4 5) (_x10 : p 1 4) (_x3 : p 0 3) (_x7 : ¬ p 0 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 1 5 := Classical.byContradiction (fun t => c1017 h _x7 h1 _x17 _x12 t h0)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c633 h _x7 h1 _x17 _x12 _x9 t)
  have h4 : ¬ p 2 7 := fun t => c2252 h h2 _x10 _x15 t h3 _x20
  have h5 : p 2 3 := Classical.byContradiction (fun t => c663 h _x7 _x6 _x12 _x9 t h4)
  have h6 : ¬ p 0 5 := fun t => c98 h t _x3 h5 _x15 _x10 h2
  have h7 : ¬ p 0 1 := fun t => c46 h _x3 t h2 _x23 _x15 h5
  exact c995 h h6 h7 _x12 _x17 h4 h0
theorem c7491 (_x21 : p 3 6) (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x23 : p 4 5) (_x10 : p 1 4) (_x3 : p 0 3) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 5 := fun t => c1590 h t _x3 _x21 _x17 _x15 _x23
  have h2 : ¬ p 1 2 := fun t => c2080 h _x10 t _x17 _x21 _x20 _x23
  have h3 : ¬ p 0 1 := fun t => c148 h _x3 t _x10 _x15 _x17 _x21
  have h4 : p 3 7 := Classical.byContradiction (fun t => c1427 h _x6 h1 h0 t _x9 _x12)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c1451 h h1 h3 _x12 t _x25 h0)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c1043 h _x6 h1 h0 t h2 _x12)
  exact c2636 h h6 _x17 h5 _x23 _x20 h4
theorem c7492 (_x18 : p 2 7) (_x11 : p 1 5) (_x21 : ¬ p 3 6) (_x19 : p 3 4) (_x12 : ¬ p 1 6) (_x23 : p 4 5) (_x10 : p 1 4) (_x3 : p 0 3) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 1 7 := fun t => c2276 h t _x11 _x20 _x19 _x15 _x18
  have h2 : ¬ p 3 7 := fun t => c2252 h _x11 _x10 _x15 _x18 t _x20
  have h3 : p 0 4 := Classical.byContradiction (fun t => c1353 h _x6 t _x25 h1 _x9 _x21)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c631 h _x6 h0 t h2 h1 _x12)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c627 h _x6 h0 t h1 h2 _x21)
  exact c96 h h3 _x3 h4 h5 _x11 _x23
theorem c7493 (_x12 : ¬ p 1 6) (_x10 : p 1 4) (_x3 : p 0 3) (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 5 := Classical.byContradiction (fun t => c7489 h t _x10 _x3 _x7 _x25 _x9 _x15 _x6 _x20)
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : p 3 4 := Classical.byContradiction (fun t => c1357 h _x7 _x6 _x12 _x9 t _x25)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c7490 h t _x12 h1 _x10 _x3 _x7 _x9 _x15 _x6 _x20)
  have h5 : ¬ p 3 6 := fun t => c7491 h t h4 _x12 h1 _x10 _x3 _x25 _x9 _x15 _x6 _x20
  have h6 : p 1 5 := Classical.byContradiction (fun t => c1433 h _x7 _x6 h5 _x9 t h0)
  have h7 : ¬ p 2 7 := fun t => c7492 h t h6 h5 h3 _x12 h1 _x10 _x3 _x25 _x9 _x15 _x6 _x20
  have h8 : p 2 3 := Classical.byContradiction (fun t => c663 h _x7 _x6 _x12 _x9 t h7)
  have h9 : p 3 7 := Classical.byContradiction (fun t => c643 h _x6 h2 h7 t _x9 _x12)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c639 h _x6 h2 h7 t _x9 h5)
  exact c2278 h h10 h6 h1 _x15 h8 h9
theorem c7494 (_x17 : p 2 6) (_x12 : p 1 6) (_x23 : p 4 5) (_x10 : p 1 4) (_x2 : ¬ p 0 2) (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 3 := fun t => c2144 h _x12 _x10 _x23 _x20 t _x17
  have h2 : p 1 5 := Classical.byContradiction (fun t => c541 h _x7 _x2 h1 _x9 t h0)
  have h3 : ¬ p 3 4 := fun t => c2156 h _x12 h2 _x20 t _x15 _x17
  have h4 : ¬ p 3 6 := fun t => c2132 h h2 _x10 _x15 _x17 t _x20
  have h5 : p 0 5 := Classical.byContradiction (fun t => c2027 h _x6 t h0 _x25 h3 h4)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c1773 h _x6 _x2 t _x25 h3 h4)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c1825 h _x7 _x2 h1 h4 t h0)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c1753 h _x7 _x2 h1 h4 t _x25)
  have h9 : ¬ p 0 4 := fun t => c772 h h5 t _x15 _x17 _x12 h2
  have h10 : ¬ p 1 7 := fun t => c2480 h t h2 h7 h8 _x15 h6
  exact c1353 h _x6 h9 _x25 h10 _x9 h4
theorem c7495 (_x18 : p 2 7) (_x10 : p 1 4) (_x3 : p 0 3) (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 4 5 := Classical.byContradiction (fun t => c7489 h t _x10 _x3 _x7 _x25 _x9 _x15 _x6 _x20)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c7493 h t _x10 _x3 _x7 _x25 _x9 _x15 _x6 _x20)
  have h4 : ¬ p 2 6 := fun t => c7494 h t h3 h2 _x10 h1 _x7 _x25 _x9 _x15 _x6 _x20
  have h5 : p 1 2 := Classical.byContradiction (fun t => c7466 h t _x7 _x25 _x9 _x15 h4 _x6 _x20 _x18)
  have h6 : ¬ p 3 7 := fun t => c2200 h _x10 h5 _x18 t _x20 h2
  have h7 : ¬ p 0 1 := fun t => c8 h _x3 t h5 _x15 h2 _x20
  have h8 : ¬ p 3 6 := fun t => c2058 h h3 h5 _x15 h2 _x20 t
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1835 h t h1 h4 h8 h6 h0)
  have h10 : ¬ p 1 7 := fun t => c7471 h t h9 h3 h2 h6 _x9 _x15 _x6 _x18
  exact c623 h h1 h7 h10 h6 h8 h4
theorem c7496 (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x23 : p 4 5) (_x3 : p 0 3) (_x7 : ¬ p 0 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c605 h _x7 t _x9 _x21 _x17 _x18)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c669 h _x7 _x6 _x21 _x9 t _x18)
  exact c8 h _x3 h0 h1 _x15 _x23 _x20
theorem c7497 (_x10 : p 1 4) (_x3 : p 0 3) (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 4 5 := Classical.byContradiction (fun t => c7489 h t _x10 _x3 _x7 _x25 _x9 _x15 _x6 _x20)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c7493 h t _x10 _x3 _x7 _x25 _x9 _x15 _x6 _x20)
  have h4 : ¬ p 2 6 := fun t => c7494 h t h3 h2 _x10 h1 _x7 _x25 _x9 _x15 _x6 _x20
  have h5 : ¬ p 2 7 := fun t => c7495 h t _x10 _x3 _x7 _x25 _x9 _x15 _x6 _x20
  have h6 : p 3 6 := Classical.byContradiction (fun t => c7496 h t h5 h4 h2 _x3 _x7 _x9 _x15 _x6 _x20)
  have h7 : ¬ p 2 5 := fun t => c2130 h h3 _x10 _x15 t _x20 h6
  have h8 : ¬ p 1 2 := fun t => c2058 h h3 t _x15 h2 _x20 h6
  have h9 : p 4 6 := Classical.byContradiction (fun t => c1903 h _x6 h1 h7 h0 _x25 t)
  have h10 : p 0 4 := Classical.byContradiction (fun t => c1939 h _x6 t _x25 h0 h7 h4)
  have h11 : p 1 5 := Classical.byContradiction (fun t => c1049 h _x7 _x6 h4 h8 t h0)
  exact c1128 h h10 _x3 _x20 h11 h3 h9
theorem c7498 (_x23 : p 4 5) (_x12 : p 1 6) (_x14 : p 2 3) (_x21 : p 3 6) (_x10 : ¬ p 1 4) (_x3 : p 0 3) (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 1 5 := fun t => c2158 h _x12 t _x23 _x15 _x14 _x21
  have h3 : ¬ p 1 2 := fun t => c2058 h _x12 t _x15 _x23 _x20 _x21
  have h4 : p 2 5 := Classical.byContradiction (fun t => c861 h _x7 h1 t h2 _x10 _x25)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c847 h t h1 h3 h2 h0 _x25)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c977 h _x7 _x6 t h3 _x10 _x25)
  exact c1592 h h5 _x3 _x21 h6 h4 _x23
theorem c7499 (_x3 : p 0 3) (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 1 4 := fun t => c7497 h t _x3 _x7 _x25 _x9 _x15 _x6 _x20
  have h3 : p 3 6 := Classical.byContradiction (fun t => c1361 h _x7 _x6 t _x9 h2 _x25)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c301 h _x7 h1 t _x9 h2 _x25)
  have h5 : ¬ p 2 7 := fun t => c7483 h h2 _x7 _x25 _x9 _x15 _x6 _x20 t
  have h6 : p 1 6 := Classical.byContradiction (fun t => c955 h _x6 h1 h5 _x25 h2 t)
  have h7 : ¬ p 4 5 := fun t => c7498 h t h6 h4 h3 h2 _x3 _x7 _x25 _x15 _x6 _x20
  have h8 : p 1 2 := Classical.byContradiction (fun t => c841 h _x7 h1 t h2 h7 h0)
  have h9 : p 4 6 := Classical.byContradiction (fun t => c1917 h _x6 h1 h5 h0 h7 t)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c811 h h1 t h2 h7 h0 h5)
  exact c128 h _x3 h10 h8 _x15 h9 h3
theorem c7500 (_x10 : ¬ p 1 4) (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c7499 h t _x7 _x25 _x9 _x15 _x6 _x20
  have h2 : ¬ p 2 7 := fun t => c7478 h h1 _x7 t _x20 _x25 _x9 _x15 _x6
  have h3 : p 3 6 := Classical.byContradiction (fun t => c1361 h _x7 _x6 t _x9 _x10 _x25)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1227 h t h1 _x9 _x10 _x25 h0)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c1225 h _x7 h1 _x9 _x10 t h0)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c323 h h1 t h2 _x25 _x10 _x9)
  have h7 : ¬ p 4 6 := fun t => c1534 h h4 h6 _x15 t h3 _x20
  have h8 : p 1 5 := Classical.byContradiction (fun t => c1505 h _x7 _x6 h7 _x10 t h0)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c1321 h _x7 h1 _x9 t h7 _x25)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c1779 h _x6 h1 t h2 _x25 h7)
  exact c2158 h h9 h8 h5 _x15 h10 h3
theorem c7501 (_x21 : p 3 6) (_x12 : p 1 6) (_x23 : p 4 5) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x7 : ¬ p 0 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 5 := fun t => c2130 h _x12 _x10 _x15 t _x20 _x21
  have h2 : ¬ p 1 2 := fun t => c2058 h _x12 t _x15 _x23 _x20 _x21
  exact c565 h _x7 _x3 _x9 h2 h1 h0
theorem c7502 (_x16 : ¬ p 2 5) (_x21 : ¬ p 3 6) (_x12 : p 1 6) (_x23 : p 4 5) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x7 : ¬ p 0 7) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c1857 h _x7 _x3 _x21 t _x16 h0)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c1889 h _x7 _x6 _x21 t _x16 h0)
  exact c2144 h _x12 _x10 _x23 _x20 h2 h1
theorem c7503 (_x14 : p 2 3) (_x11 : p 1 5) (_x21 : ¬ p 3 6) (_x12 : p 1 6) (_x23 : p 4 5) (_x10 : p 1 4) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 6 := fun t => c2144 h _x12 _x10 _x23 _x20 _x14 t
  have h2 : ¬ p 5 6 := fun t => c2126 h _x12 _x10 _x15 _x14 _x20 t
  have h3 : p 0 4 := Classical.byContradiction (fun t => c1787 h t _x3 _x21 h1 _x18 _x25)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c1847 h _x3 t _x18 h0 h2 _x21)
  exact c68 h h3 h4 _x14 _x20 _x11 _x10
theorem c7504 (_x12 : p 1 6) (_x23 : p 4 5) (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c7500 h t _x7 _x25 _x9 _x15 _x6 _x20)
  have h2 : ¬ p 0 3 := fun t => c7499 h t _x7 _x25 _x9 _x15 _x6 _x20
  have h3 : ¬ p 2 7 := fun t => c7478 h h2 _x7 t _x20 _x25 _x9 _x15 _x6
  have h4 : ¬ p 3 6 := fun t => c7501 h t _x12 _x23 h1 h2 _x7 _x9 _x15 _x20
  have h5 : p 1 5 := Classical.byContradiction (fun t => c1433 h _x7 _x6 h4 _x9 t h0)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c669 h _x7 _x6 h4 _x9 t h3)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c7502 h t h4 _x12 _x23 h1 h2 _x7 _x6 _x20)
  have h8 : ¬ p 2 3 := fun t => c7503 h t h5 h4 _x12 _x23 h1 h3 h2 _x25 _x15 _x20
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1881 h _x6 t h0 h3 h8 h4)
  have h10 : p 4 6 := Classical.byContradiction (fun t => c1779 h _x6 h2 h8 h3 _x25 t)
  have h11 : p 0 4 := Classical.byContradiction (fun t => c1809 h _x6 t _x25 h3 h8 h4)
  exact c778 h h9 h11 h10 _x12 h6 h7
theorem c7505 (_x12 : ¬ p 1 6) (_x10 : p 1 4) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c1321 h _x7 _x3 _x9 _x12 t _x25)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c1357 h _x7 _x6 _x12 _x9 t _x25)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c1393 h _x7 _x3 _x9 _x12 t h0)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c645 h _x7 _x3 _x9 _x12 t _x18)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c663 h _x7 _x6 _x12 _x9 t _x18)
  have h6 : ¬ p 1 2 := fun t => c2086 h _x10 t h4 h3 _x20 h2
  have h7 : p 0 5 := Classical.byContradiction (fun t => c567 h t _x3 _x9 h6 _x18 h0)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c327 h t _x3 _x9 h6 _x18 _x25)
  exact c1618 h h7 h8 h1 h4 h5 _x20
theorem c7506 (_x14 : p 2 3) (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c7499 h t _x7 _x25 _x9 _x15 _x6 _x20
  have h2 : ¬ p 2 7 := fun t => c7478 h h1 _x7 t _x20 _x25 _x9 _x15 _x6
  have h3 : p 1 4 := Classical.byContradiction (fun t => c7500 h t _x7 _x25 _x9 _x15 _x6 _x20)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c7505 h t h3 h2 h1 _x7 _x25 _x9 _x6 _x20)
  have h5 : ¬ p 4 5 := fun t => c7504 h h4 t _x7 _x25 _x9 _x15 _x6 _x20
  have h6 : p 1 5 := Classical.byContradiction (fun t => c1229 h _x7 h1 _x9 t h5 _x25)
  have h7 : ¬ p 5 6 := fun t => c2126 h h4 h3 _x15 _x14 _x20 t
  have h8 : ¬ p 4 6 := fun t => c2154 h h4 h6 _x20 _x14 _x15 t
  have h9 : p 1 7 := Classical.byContradiction (fun t => c1395 h _x6 h1 _x9 t h0 h7)
  have h10 : p 3 7 := Classical.byContradiction (fun t => c1985 h _x6 h1 t _x25 h5 h7)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c1963 h _x7 _x6 h8 h5 t h2)
  exact c2250 h h9 h3 _x15 h11 _x20 h10
theorem c7507 (_x3 : ¬ p 0 3) (_x7 : ¬ p 0 7) (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 7 := fun t => c7478 h _x3 _x7 t _x20 _x25 _x9 _x15 _x6
  have h2 : p 1 4 := Classical.byContradiction (fun t => c7500 h t _x7 _x25 _x9 _x15 _x6 _x20)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c7505 h t h2 h1 _x3 _x7 _x25 _x9 _x6 _x20)
  have h4 : ¬ p 4 5 := fun t => c7504 h h3 t _x7 _x25 _x9 _x15 _x6 _x20
  have h5 : ¬ p 2 3 := fun t => c7506 h t _x7 _x25 _x9 _x15 _x6 _x20
  have h6 : p 0 4 := Classical.byContradiction (fun t => c1691 h t _x3 h5 h1 h0 h4)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c1685 h _x7 _x3 h5 t h4 _x25)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c1779 h _x6 _x3 h5 h1 _x25 t)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1689 h t _x3 h5 h1 _x25 h4)
  have h10 : ¬ p 1 2 := fun t => c778 h h9 h6 h8 h3 t h7
  have h11 : ¬ p 3 6 := fun t => c2130 h h3 h2 _x15 h7 _x20 t
  exact c669 h _x7 _x6 h11 _x9 h10 h1
theorem c7508 (_x7 : ¬ p 0 7) (_x25 : ¬ p 4 7) (_x20 : p 3 5) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 0 3 := fun t => c7499 h t _x7 _x25 _x9 _x15 _x6 _x20
  exact c7507 h h0 _x7 _x6 _x20 _x25 _x9 _x15
theorem c7509 (_x18 : ¬ p 2 7) (_x14 : ¬ p 2 3) (_x12 : p 1 6) (_x23 : ¬ p 4 5) (_x3 : ¬ p 0 3) (_x7 : p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 4 := Classical.byContradiction (fun t => c1691 h t _x3 _x14 _x18 h0 _x23)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c2217 h t _x9 _x14 _x18 _x25 _x23)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c1779 h _x6 _x3 _x14 _x18 _x25 t)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1689 h t _x3 _x14 _x18 _x25 _x23)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c1851 h _x6 _x3 _x14 _x18 h0 t)
  have h6 : ¬ p 1 7 := fun t => c1478 h _x7 h1 h3 h5 h2 t
  have h7 : ¬ p 2 6 := fun t => c772 h h4 h1 _x15 t _x12 h2
  exact c647 h _x6 _x3 _x9 h6 _x18 h7
theorem c7510 (_x5 : p 0 5) (_x8 : ¬ p 1 2) (_x18 : p 2 7) (_x14 : ¬ p 2 3) (_x10 : p 1 4) (_x7 : p 0 7) (_x25 : ¬ p 4 7) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 4 := fun t => c1748 h _x7 _x5 _x20 t _x15 _x18
  have h2 : ¬ p 1 5 := fun t => c904 h _x7 _x5 t _x10 _x15 _x18
  exact c2163 h h2 _x8 _x14 h1 _x25 h0
theorem c7511 (_x4 : p 0 4) (_x24 : p 4 6) (_x18 : p 2 7) (_x14 : ¬ p 2 3) (_x12 : p 1 6) (_x23 : ¬ p 4 5) (_x10 : p 1 4) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h1 : ¬ p 0 1 := fun t => c926 h h0 t _x12 _x24 _x15 _x18
  have h2 : ¬ p 1 2 := fun t => c966 h h0 _x4 _x24 _x12 t _x18
  have h3 : ¬ p 2 6 := fun t => c958 h h0 _x4 _x10 _x12 t _x18
  have h4 : ¬ p 0 5 := fun t => c7510 h t h2 _x18 _x14 _x10 h0 _x25 _x15 _x20
  have h5 : p 1 5 := Classical.byContradiction (fun t => c471 h _x6 h4 t _x9 _x14 h3)
  have h6 : p 3 7 := Classical.byContradiction (fun t => c1185 h h4 h1 _x9 t _x25 _x23)
  exact c2252 h h5 _x10 _x15 _x18 h6 _x20
theorem c7512 (_x24 : p 4 6) (_x14 : ¬ p 2 3) (_x12 : p 1 6) (_x23 : ¬ p 4 5) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c7509 h t _x14 _x12 _x23 _x3 h1 _x25 _x9 _x15 _x6)
  have h3 : ¬ p 0 1 := fun t => c926 h h1 t _x12 _x24 _x15 h2
  have h4 : ¬ p 0 4 := fun t => c7511 h t _x24 h2 _x14 _x12 _x23 _x10 _x25 _x9 _x15 _x6 _x20
  have h5 : p 1 5 := Classical.byContradiction (fun t => c1231 h h4 _x3 _x9 t h0 _x25)
  have h6 : p 3 7 := Classical.byContradiction (fun t => c1187 h h4 h3 _x9 t h0 _x23)
  exact c2252 h h5 _x10 _x15 h2 h6 _x20
theorem c7513 (_x14 : ¬ p 2 3) (_x12 : p 1 6) (_x23 : ¬ p 4 5) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c7509 h t _x14 _x12 _x23 _x3 h1 _x25 _x9 _x15 _x6)
  have h3 : ¬ p 4 6 := fun t => c7512 h t _x14 _x12 _x23 _x10 _x3 _x25 _x9 _x15 _x6 _x20
  have h4 : p 3 7 := Classical.byContradiction (fun t => c1989 h _x6 _x3 t h0 _x23 h3)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c1109 h _x6 _x3 _x9 t _x23 h3)
  exact c2252 h h5 _x10 _x15 h2 h4 _x20
theorem c7514 (_x12 : p 1 6) (_x23 : ¬ p 4 5) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c7513 h t _x12 _x23 _x10 _x3 _x25 _x9 _x15 _x6 _x20)
  have h3 : ¬ p 5 6 := fun t => c2126 h _x12 _x10 _x15 h2 _x20 t
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1395 h _x6 _x3 _x9 t h0 h3)
  have h5 : p 3 4 := Classical.byContradiction (fun t => c1971 h _x6 _x3 t _x25 h0 h3)
  have h6 : p 3 7 := Classical.byContradiction (fun t => c1985 h _x6 _x3 t _x25 _x23 h3)
  have h7 : ¬ p 0 2 := fun t => c306 h h1 t h2 h5 _x10 h4
  have h8 : ¬ p 2 5 := fun t => c2250 h h4 _x10 _x15 t _x20 h6
  have h9 : ¬ p 4 6 := fun t => c2350 h h4 _x12 t _x15 h2 h6
  exact c1903 h _x6 h7 h8 h0 _x25 h9
theorem c7515 (_x24 : ¬ p 4 6) (_x14 : p 2 3) (_x12 : ¬ p 1 6) (_x23 : ¬ p 4 5) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c1989 h _x6 _x3 t h0 _x23 _x24)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c1323 h _x6 _x3 _x9 t _x25 _x24)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1113 h t _x3 _x9 _x12 _x24 _x23)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c1109 h _x6 _x3 _x9 t _x23 _x24)
  have h6 : ¬ p 0 2 := fun t => c548 h h4 t _x14 h2 h3 h5
  have h7 : ¬ p 1 2 := fun t => c600 h h1 h4 _x20 _x14 t h3
  have h8 : p 2 5 := Classical.byContradiction (fun t => c1903 h _x6 h6 t h0 _x25 _x24)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c169 h _x6 h6 h7 _x9 t _x24)
  exact c1744 h h1 h4 h8 _x15 h9 h2
theorem c7516 (_x16 : p 2 5) (_x13 : p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) (_x3 : ¬ p 0 3) (_x7 : p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 4 := fun t => c1722 h _x7 t _x15 _x16 _x20 _x22
  have h2 : ¬ p 1 5 := fun t => c2272 h _x13 t _x16 _x15 _x19 _x22
  exact c1231 h h1 _x3 _x9 h2 h0 _x25
theorem c7517 (_x11 : ¬ p 1 5) (_x16 : ¬ p 2 5) (_x22 : p 3 7) (_x24 : p 4 6) (_x14 : p 2 3) (_x3 : ¬ p 0 3) (_x7 : p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 4 := Classical.byContradiction (fun t => c1231 h t _x3 _x9 _x11 h0 _x25)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c449 h _x6 _x3 _x9 _x11 _x16 t)
  exact c1806 h _x7 h1 _x24 h2 _x14 _x22
theorem c7518 (_x13 : p 1 7) (_x19 : p 3 4) (_x22 : p 3 7) (_x24 : p 4 6) (_x14 : p 2 3) (_x23 : ¬ p 4 5) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h1 : ¬ p 2 5 := fun t => c7516 h t _x13 _x19 _x22 _x3 h0 _x25 _x9 _x15 _x20
  have h2 : p 1 5 := Classical.byContradiction (fun t => c7517 h t h1 _x22 _x24 _x14 _x3 h0 _x25 _x9 _x6)
  have h3 : ¬ p 0 2 := fun t => c546 h h0 t _x14 _x20 h2 _x13
  have h4 : ¬ p 2 7 := fun t => c2276 h _x13 h2 _x20 _x19 _x15 t
  have h5 : ¬ p 5 6 := fun t => c2552 h _x13 h2 t _x24 _x19 _x22
  exact c1913 h _x6 h3 h4 _x25 _x23 h5
theorem c7519 (_x19 : p 3 4) (_x22 : p 3 7) (_x24 : p 4 6) (_x14 : p 2 3) (_x23 : ¬ p 4 5) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h2 : ¬ p 1 7 := fun t => c7518 h t _x19 _x22 _x24 _x14 _x23 _x3 _x25 _x9 _x15 _x6 _x20
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1233 h t _x3 _x9 h2 _x25 _x23)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c1395 h _x6 _x3 _x9 h2 h0 t)
  exact c2024 h h1 h3 h4 _x24 _x19 _x22
theorem c7520 (_x19 : ¬ p 3 4) (_x14 : p 2 3) (_x12 : ¬ p 1 6) (_x23 : ¬ p 4 5) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c7515 h t _x14 _x12 _x23 _x3 _x25 _x9 _x15 _x6 _x20)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1175 h _x6 t _x23 _x19 _x9 _x12)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c1971 h _x6 _x3 _x19 _x25 h0 t)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1327 h _x6 _x3 _x19 _x25 t _x12)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c1121 h _x6 _x3 _x19 _x23 t _x12)
  have h7 : ¬ p 1 2 := fun t => c600 h h2 h3 _x20 _x14 t h5
  have h8 : ¬ p 2 7 := fun t => c2480 h h5 h6 h4 h1 _x15 t
  exact c2207 h _x9 h7 h8 h0 _x23 _x19
theorem c7521 (_x14 : p 2 3) (_x12 : ¬ p 1 6) (_x23 : ¬ p 4 5) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c7515 h t _x14 _x12 _x23 _x3 _x25 _x9 _x15 _x6 _x20)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c7520 h t _x14 _x12 _x23 _x3 _x25 _x9 _x15 _x6 _x20)
  have h4 : ¬ p 3 7 := fun t => c7519 h h3 t h2 _x14 _x23 _x3 _x25 _x9 _x15 _x6 _x20
  have h5 : p 1 4 := Classical.byContradiction (fun t => c1339 h _x6 _x3 h4 _x25 t _x12)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c1985 h _x6 _x3 h4 _x25 _x23 t)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c1427 h _x6 t h0 h4 _x9 _x12)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c1355 h _x6 t _x25 h4 _x9 _x12)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c1411 h _x6 _x3 h4 h0 t _x12)
  have h10 : ¬ p 0 1 := fun t => c26 h h7 t h5 _x15 _x14 _x20
  have h11 : ¬ p 2 7 := fun t => c904 h h1 h7 h9 h5 _x15 t
  have h12 : ¬ p 0 2 := fun t => c68 h h8 t _x14 _x20 h9 h5
  have h13 : ¬ p 3 6 := fun t => c2128 h h9 h5 _x15 _x14 t h6
  exact c615 h h12 h10 _x12 h13 h4 h11
theorem c7522 (_x12 : ¬ p 1 6) (_x23 : ¬ p 4 5) (_x22 : ¬ p 3 7) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c1985 h _x6 _x3 _x22 _x25 _x23 t)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c1989 h _x6 _x3 _x22 h0 _x23 t)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h4 : ¬ p 2 3 := fun t => c7521 h t _x12 _x23 _x3 _x25 _x9 _x15 _x6 _x20
  have h5 : p 1 4 := Classical.byContradiction (fun t => c1339 h _x6 _x3 _x22 _x25 t _x12)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c1427 h _x6 t h0 _x22 _x9 _x12)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c1411 h _x6 _x3 _x22 h0 t _x12)
  have h8 : ¬ p 2 7 := fun t => c904 h h3 h6 h7 h5 _x15 t
  have h9 : ¬ p 1 7 := fun t => c1496 h h3 h6 h1 h2 h5 t
  exact c651 h _x6 _x3 h4 h8 h9 _x12
theorem c7523 (_x23 : ¬ p 4 5) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c1989 h _x6 _x3 _x22 h0 _x23 t)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c1985 h _x6 _x3 _x22 _x25 _x23 t)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c7522 h t _x23 _x22 _x3 _x25 _x9 _x15 _x6 _x20)
  have h4 : ¬ p 1 4 := fun t => c7514 h h3 _x23 t _x3 _x25 _x9 _x15 _x6 _x20
  have h5 : ¬ p 1 2 := fun t => c2054 h h3 t _x15 _x19 _x20 h2
  have h6 : p 0 5 := Classical.byContradiction (fun t => c1227 h t _x3 _x9 h4 _x25 h0)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c2171 h h4 h5 t _x22 h0 _x23)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c295 h _x3 t h5 h4 _x25 _x22)
  exact c1516 h h6 h8 h7 _x19 h1 h2
theorem c7524 (_x24 : p 4 6) (_x14 : p 2 3) (_x12 : p 1 6) (_x23 : p 4 5) (_x22 : ¬ p 3 7) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h2 : ¬ p 1 2 := fun t => c2046 h _x12 t _x14 _x20 _x23 _x24
  have h3 : ¬ p 1 5 := fun t => c2154 h _x12 t _x20 _x14 _x15 _x24
  have h4 : p 0 4 := Classical.byContradiction (fun t => c1231 h t _x3 _x9 h3 h0 _x25)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c535 h _x3 t h2 h3 h0 _x22)
  have h6 : ¬ p 1 7 := fun t => c942 h h1 h5 _x15 _x24 _x12 t
  have h7 : ¬ p 5 6 := fun t => c1520 h h4 h5 _x14 _x20 t _x24
  exact c1395 h _x6 _x3 _x9 h6 h0 h7
theorem c7525 (_x26 : ¬ p 5 6) (_x24 : ¬ p 4 6) (_x22 : ¬ p 3 7) (_x3 : ¬ p 0 3) (_x7 : p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 7 := Classical.byContradiction (fun t => c1323 h _x6 _x3 _x9 t _x25 _x24)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c1971 h _x6 _x3 t _x25 h0 _x26)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1987 h t _x3 _x22 _x25 _x24 _x26)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c2519 h t _x9 _x22 h0 _x26 _x24)
  exact c1292 h _x7 h3 _x20 h2 h4 h1
theorem c7526 (_x14 : p 2 3) (_x12 : p 1 6) (_x23 : p 4 5) (_x22 : ¬ p 3 7) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h1 : ¬ p 4 6 := fun t => c7524 h t _x14 _x12 _x23 _x22 _x3 _x25 _x9 _x15 _x6 _x20
  have h2 : p 1 7 := Classical.byContradiction (fun t => c1323 h _x6 _x3 _x9 t _x25 h1)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c1299 h _x6 t _x9 _x22 _x25 h1)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c7525 h t h1 _x22 _x3 h0 _x25 _x9 _x6 _x20)
  have h5 : ¬ p 1 4 := fun t => c2126 h _x12 t _x15 _x14 _x20 h4
  have h6 : ¬ p 0 4 := fun t => c1470 h h0 t _x23 h4 _x12 h2
  have h7 : ¬ p 0 2 := fun t => c408 h t h3 _x12 h4 _x20 _x14
  have h8 : ¬ p 2 7 := fun t => c2424 h h2 _x12 h4 _x20 _x14 t
  exact c321 h h6 h7 h8 _x22 _x9 h5
theorem c7527 (_x24 : ¬ p 4 6) (_x12 : p 1 6) (_x23 : p 4 5) (_x22 : ¬ p 3 7) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 2 3 := fun t => c7526 h t _x12 _x23 _x22 _x3 _x25 _x9 _x15 _x6 _x20
  have h1 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c1755 h _x6 t h0 _x22 _x25 _x24)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c1299 h _x6 t _x9 _x22 _x25 _x24)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c7525 h t _x24 _x22 _x3 h1 _x25 _x9 _x6 _x20)
  exact c720 h h2 h3 _x12 h4 _x23 _x15
theorem c7528 (_x10 : ¬ p 1 4) (_x1 : ¬ p 0 1) (_x26 : p 5 6) (_x24 : p 4 6) (_x14 : ¬ p 2 3) (_x3 : ¬ p 0 3) (_x7 : p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 5 := Classical.byContradiction (fun t => c1227 h t _x3 _x9 _x10 _x25 h0)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c273 h _x3 _x1 _x10 _x25 t _x14)
  exact c1952 h _x7 h1 _x26 _x24 _x15 h2
theorem c7529 (_x2 : p 0 2) (_x26 : p 5 6) (_x12 : p 1 6) (_x23 : p 4 5) (_x22 : ¬ p 3 7) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c7527 h t _x12 _x23 _x22 _x3 _x25 _x9 _x15 _x6 _x20)
  have h2 : ¬ p 2 3 := fun t => c7526 h t _x12 _x23 _x22 _x3 _x25 _x9 _x15 _x6 _x20
  have h3 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h4 : ¬ p 1 7 := fun t => c942 h h3 _x2 _x15 h1 _x12 t
  have h5 : ¬ p 0 1 := fun t => c720 h _x2 t _x12 _x26 _x23 _x15
  have h6 : p 2 6 := Classical.byContradiction (fun t => c621 h _x6 h5 h4 _x22 h2 t)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c525 h _x3 h5 h4 h0 t h2)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c7528 h t h5 _x26 h1 h2 _x3 h3 _x25 _x9 _x15)
  have h9 : ¬ p 0 5 := fun t => c736 h t _x2 _x15 h8 _x12 _x26
  have h10 : ¬ p 3 4 := fun t => c2138 h _x12 h8 t _x20 h7 h6
  have h11 : ¬ p 3 6 := fun t => c2130 h _x12 h8 _x15 h7 _x20 t
  exact c2027 h _x6 h9 h0 _x25 h10 h11
theorem c7530 (_x5 : ¬ p 0 5) (_x21 : ¬ p 3 6) (_x10 : p 1 4) (_x16 : p 2 5) (_x14 : ¬ p 2 3) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 7 := Classical.byContradiction (fun t => c1881 h _x6 _x5 h0 t _x14 _x21)
  exact c7470 h _x5 _x16 _x21 _x10 _x25 _x9 _x6 _x20 h1
theorem c7531 (_x1 : ¬ p 0 1) (_x2 : ¬ p 0 2) (_x26 : p 5 6) (_x24 : p 4 6) (_x14 : ¬ p 2 3) (_x12 : p 1 6) (_x23 : p 4 5) (_x22 : ¬ p 3 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c503 h _x2 _x1 _x9 _x22 h0 t)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c275 h _x2 _x1 t _x25 _x22 _x14)
  have h4 : ¬ p 3 6 := fun t => c2130 h _x12 h3 _x15 h2 _x20 t
  have h5 : p 0 5 := Classical.byContradiction (fun t => c7530 h t h4 h3 h2 _x14 _x25 _x9 _x6 _x20)
  have h6 : ¬ p 2 7 := fun t => c1952 h h1 h5 _x26 _x24 _x15 t
  have h7 : ¬ p 1 7 := fun t => c1490 h h1 h5 _x23 _x24 _x12 t
  exact c617 h _x6 _x1 h7 h6 _x14 h4
theorem c7532 (_x5 : p 0 5) (_x1 : p 0 1) (_x26 : p 5 6) (_x2 : ¬ p 0 2) (_x24 : p 4 6) (_x12 : p 1 6) (_x23 : p 4 5) (_x3 : ¬ p 0 3) (_x7 : p 0 7) (_x25 : ¬ p 4 7) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 3 4 := fun t => c1098 h _x5 _x1 _x12 _x24 t _x20
  have h1 : ¬ p 1 7 := fun t => c1490 h _x7 _x5 _x23 _x24 _x12 t
  have h2 : ¬ p 1 2 := fun t => c676 h _x5 _x1 t _x15 _x24 _x26
  exact c299 h _x3 _x2 h2 h1 _x25 h0
theorem c7533 (_x2 : ¬ p 0 2) (_x12 : p 1 6) (_x23 : p 4 5) (_x22 : ¬ p 3 7) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c7527 h t _x12 _x23 _x22 _x3 _x25 _x9 _x15 _x6 _x20)
  have h2 : ¬ p 2 3 := fun t => c7526 h t _x12 _x23 _x22 _x3 _x25 _x9 _x15 _x6 _x20
  have h3 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c1827 h _x6 _x2 h2 _x22 h0 t)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c7531 h t _x2 h4 h1 h2 _x12 _x23 _x22 _x25 _x9 _x15 _x6 _x20)
  have h6 : ¬ p 2 7 := fun t => c926 h h3 h5 _x12 h1 _x15 t
  have h7 : p 1 5 := Classical.byContradiction (fun t => c563 h _x3 _x2 h6 h0 t _x9)
  have h8 : ¬ p 0 5 := fun t => c7532 h t h5 h4 _x2 h1 _x12 _x23 _x3 h3 _x25 _x15 _x20
  have h9 : p 2 6 := Classical.byContradiction (fun t => c1883 h _x6 h8 h0 _x22 h2 t)
  have h10 : p 3 4 := Classical.byContradiction (fun t => c1635 h h8 _x2 h2 t _x25 h0)
  exact c2156 h _x12 h7 _x20 h10 _x15 h9
theorem c7534 (_x12 : p 1 6) (_x23 : p 4 5) (_x22 : ¬ p 3 7) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c7527 h t _x12 _x23 _x22 _x3 _x25 _x9 _x15 _x6 _x20)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c7533 h t _x12 _x23 _x22 _x3 _x25 _x9 _x15 _x6 _x20)
  have h4 : ¬ p 1 7 := fun t => c942 h h1 h3 _x15 h2 _x12 t
  have h5 : ¬ p 5 6 := fun t => c7529 h h3 t _x12 _x23 _x22 _x3 _x25 _x9 _x15 _x6 _x20
  exact c1395 h _x6 _x3 _x9 h4 h0 h5
theorem c7535 (_x23 : p 4 5) (_x22 : ¬ p 3 7) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h2 : ¬ p 1 6 := fun t => c7534 h t _x23 _x22 _x3 _x25 _x9 _x15 _x6 _x20
  have h3 : p 1 4 := Classical.byContradiction (fun t => c1339 h _x6 _x3 _x22 _x25 t h2)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1427 h _x6 t h0 _x22 _x9 h2)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c1411 h _x6 _x3 _x22 h0 t h2)
  have h6 : ¬ p 2 7 := fun t => c904 h h1 h4 h5 h3 _x15 t
  have h7 : p 0 2 := Classical.byContradiction (fun t => c643 h _x6 t h6 _x22 _x9 h2)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c659 h _x6 _x3 _x22 h6 t h2)
  have h9 : ¬ p 1 7 := fun t => c858 h h1 h7 _x15 _x23 h5 t
  have h10 : ¬ p 3 4 := fun t => c54 h h4 h7 h8 h3 t _x20
  exact c1327 h _x6 _x3 h10 _x25 h9 h2
theorem c7536 (_x22 : ¬ p 3 7) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h2 : ¬ p 4 5 := fun t => c7535 h t _x22 _x3 _x25 _x9 _x15 _x6 _x20
  have h3 : p 4 6 := Classical.byContradiction (fun t => c1989 h _x6 _x3 _x22 h0 h2 t)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c1985 h _x6 _x3 _x22 _x25 h2 t)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c7522 h t h2 _x22 _x3 _x25 _x9 _x15 _x6 _x20)
  have h6 : ¬ p 3 4 := fun t => c7523 h h2 t _x22 _x3 _x25 _x9 _x15 _x6 _x20
  have h7 : ¬ p 1 4 := fun t => c7514 h h5 h2 t _x3 _x25 _x9 _x15 _x6 _x20
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1227 h t _x3 _x9 h7 _x25 h0)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c1195 h _x3 t h7 h2 h0 _x22)
  have h10 : ¬ p 2 7 := fun t => c1952 h h1 h8 h4 h3 _x15 t
  have h11 : ¬ p 1 2 := fun t => c676 h h8 h9 t _x15 h3 h4
  exact c2207 h _x9 h11 h10 h0 h2 h6
theorem c7537 (_x18 : ¬ p 2 7) (_x11 : p 1 5) (_x13 : p 1 7) (_x10 : ¬ p 1 4) (_x12 : p 1 6) (_x23 : ¬ p 4 5) (_x22 : p 3 7) (_x3 : ¬ p 0 3) (_x7 : p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 5 := Classical.byContradiction (fun t => c1227 h t _x3 _x9 _x10 _x25 h0)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c7509 h _x18 t _x12 _x23 _x3 _x7 _x25 _x9 _x15 _x6)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c323 h _x3 t _x18 _x25 _x10 _x9)
  exact c548 h h1 h3 h2 _x22 _x13 _x11
theorem c7538 (_x19 : ¬ p 3 4) (_x12 : p 1 6) (_x23 : ¬ p 4 5) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c7536 h t _x3 _x25 _x9 _x15 _x6 _x20)
  have h3 : ¬ p 1 4 := fun t => c7514 h _x12 _x23 t _x3 _x25 _x9 _x15 _x6 _x20
  have h4 : p 5 6 := Classical.byContradiction (fun t => c1105 h _x6 _x3 _x9 h3 _x23 t)
  have h5 : ¬ p 0 1 := fun t => c1382 h h1 t _x12 h4 _x20 h2
  have h6 : p 1 7 := Classical.byContradiction (fun t => c1223 h _x3 h5 t h0 _x23 _x19)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c1211 h _x3 h5 t h0 _x25 _x19)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c7537 h t h7 h6 h3 _x12 _x23 h2 _x3 h1 _x25 _x9 _x15 _x6)
  have h9 : ¬ p 2 6 := fun t => c2404 h _x12 h7 _x20 h2 h8 t
  have h10 : ¬ p 2 3 := fun t => c2424 h h6 _x12 h4 _x20 t h8
  exact c149 h _x6 h5 h3 _x19 h10 h9
theorem c7539 (_x12 : p 1 6) (_x23 : ¬ p 4 5) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c7536 h t _x3 _x25 _x9 _x15 _x6 _x20)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h3 : ¬ p 1 4 := fun t => c7514 h _x12 _x23 t _x3 _x25 _x9 _x15 _x6 _x20
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1227 h t _x3 _x9 h3 _x25 h0)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c1105 h _x6 _x3 _x9 h3 _x23 t)
  have h6 : ¬ p 0 1 := fun t => c1382 h h2 t _x12 h5 _x20 h1
  have h7 : p 3 4 := Classical.byContradiction (fun t => c7538 h t _x12 _x23 _x3 _x25 _x9 _x15 _x6 _x20)
  have h8 : ¬ p 1 2 := fun t => c2054 h _x12 t _x15 h7 _x20 h5
  have h9 : ¬ p 2 5 := fun t => c1744 h h2 h4 t _x15 h7 h1
  have h10 : ¬ p 4 6 := fun t => c2024 h h2 h4 h5 t h7 h1
  exact c677 h _x6 h6 h8 h9 _x23 h10
theorem c7540 (_x10 : ¬ p 1 4) (_x19 : p 3 4) (_x14 : ¬ p 2 3) (_x23 : ¬ p 4 5) (_x3 : ¬ p 0 3) (_x7 : p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 5 := Classical.byContradiction (fun t => c1227 h t _x3 _x9 _x10 _x25 h0)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c2219 h _x10 _x9 _x14 t h0 _x23)
  exact c1748 h _x7 h1 _x20 _x19 _x15 h2
theorem c7541 (_x5 : p 0 5) (_x10 : p 1 4) (_x19 : p 3 4) (_x14 : ¬ p 2 3) (_x23 : ¬ p 4 5) (_x22 : p 3 7) (_x7 : p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 1 5 := fun t => c1288 h _x7 _x5 t _x10 _x19 _x22
  have h1 : ¬ p 2 7 := fun t => c1748 h _x7 _x5 _x20 _x19 _x15 t
  exact c2217 h h0 _x9 _x14 h1 _x25 _x23
theorem c7542 (_x19 : p 3 4) (_x23 : ¬ p 4 5) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 1 6 := fun t => c7539 h t _x23 _x3 _x25 _x9 _x15 _x6 _x20
  have h1 : ¬ p 2 3 := fun t => c7521 h t h0 _x23 _x3 _x25 _x9 _x15 _x6 _x20
  have h2 : p 3 7 := Classical.byContradiction (fun t => c7536 h t _x3 _x25 _x9 _x15 _x6 _x20)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c7540 h t _x19 h1 _x23 _x3 h3 _x25 _x9 _x15 _x20)
  have h5 : ¬ p 0 5 := fun t => c7541 h t h4 _x19 h1 _x23 h2 h3 _x25 _x9 _x15 _x20
  have h6 : p 1 7 := Classical.byContradiction (fun t => c1491 h _x6 h5 _x23 _x25 t h0)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c475 h _x6 h5 t h1 _x9 h0)
  exact c7516 h h7 h6 _x19 h2 _x3 h3 _x25 _x9 _x15 _x20
theorem c7543 (_x10 : p 1 4) (_x11 : p 1 5) (_x13 : p 1 7) (_x26 : p 5 6) (_x14 : ¬ p 2 3) (_x22 : p 3 7) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 4 6 := fun t => c2534 h _x13 _x10 t _x26 _x20 _x22
  have h1 : ¬ p 2 7 := fun t => c2252 h _x11 _x10 _x15 t _x22 _x20
  exact c1779 h _x6 _x3 _x14 h1 _x25 h0
theorem c7544 (_x23 : ¬ p 4 5) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c7536 h t _x3 _x25 _x9 _x15 _x6 _x20)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h3 : ¬ p 1 6 := fun t => c7539 h t _x23 _x3 _x25 _x9 _x15 _x6 _x20
  have h4 : ¬ p 2 3 := fun t => c7521 h t h3 _x23 _x3 _x25 _x9 _x15 _x6 _x20
  have h5 : ¬ p 3 4 := fun t => c7542 h t _x23 _x3 _x25 _x9 _x15 _x6 _x20
  have h6 : p 5 6 := Classical.byContradiction (fun t => c1971 h _x6 _x3 h5 _x25 h0 t)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c1327 h _x6 _x3 h5 _x25 t h3)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c1121 h _x6 _x3 h5 _x23 t h3)
  have h9 : ¬ p 1 4 := fun t => c7543 h t h8 h7 h6 h4 h1 _x3 _x25 _x15 _x6 _x20
  have h10 : p 0 2 := Classical.byContradiction (fun t => c185 h _x6 t h4 h5 h9 h3)
  have h11 : p 2 7 := Classical.byContradiction (fun t => c2219 h h9 _x9 h4 t h0 _x23)
  have h12 : ¬ p 2 6 := fun t => c1838 h h2 h10 t h6 _x20 h1
  have h13 : ¬ p 0 1 := fun t => c512 h h10 t h8 _x20 h1 h11
  exact c149 h _x6 h13 h9 h5 h4 h12
theorem c7545 (_x19 : ¬ p 3 4) (_x12 : ¬ p 1 6) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c7536 h t _x3 _x25 _x9 _x15 _x6 _x20)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c7544 h t _x3 _x25 _x9 _x15 _x6 _x20)
  have h4 : ¬ p 0 2 := fun t => c1650 h h2 t _x15 h3 _x20 h1
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1327 h _x6 _x3 _x19 _x25 t _x12)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c1667 h _x3 h4 t h0 _x25 _x19)
  have h7 : ¬ p 1 2 := fun t => c2178 h h5 t _x15 h3 _x20 h1
  have h8 : ¬ p 0 4 := fun t => c1722 h h2 t _x15 h6 _x20 h1
  have h9 : ¬ p 1 4 := fun t => c2250 h h5 t _x15 h6 _x20 h1
  have h10 : p 4 6 := Classical.byContradiction (fun t => c169 h _x6 h4 h7 _x9 _x19 t)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c173 h _x6 h4 h7 h9 _x19 t)
  have h12 : p 1 5 := Classical.byContradiction (fun t => c1231 h h8 _x3 _x9 t h0 _x25)
  exact c2546 h h5 h12 h3 h10 h11 h1
theorem c7546 (_x10 : ¬ p 1 4) (_x12 : ¬ p 1 6) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 4 := Classical.byContradiction (fun t => c7545 h t _x12 _x3 _x25 _x9 _x15 _x6 _x20)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c7536 h t _x3 _x25 _x9 _x15 _x6 _x20)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c7544 h t _x3 _x25 _x9 _x15 _x6 _x20)
  have h5 : ¬ p 0 2 := fun t => c1650 h h3 t _x15 h4 _x20 h2
  have h6 : p 0 5 := Classical.byContradiction (fun t => c1227 h t _x3 _x9 _x10 _x25 h0)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c955 h _x6 h5 t _x25 _x10 _x12)
  exact c1748 h h3 h6 _x20 h1 _x15 h7
theorem c7547 (_x18 : p 2 7) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 5 := Classical.byContradiction (fun t => c7544 h t _x3 _x25 _x9 _x15 _x6 _x20)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c7536 h t _x3 _x25 _x9 _x15 _x6 _x20)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h4 : ¬ p 0 1 := fun t => c1194 h h3 t _x10 h1 _x20 h2
  have h5 : ¬ p 1 5 := fun t => c2252 h t _x10 _x15 _x18 h2 _x20
  have h6 : ¬ p 1 2 := fun t => c2200 h _x10 t _x18 h2 _x20 h1
  have h7 : p 0 4 := Classical.byContradiction (fun t => c1231 h t _x3 _x9 h5 h0 _x25)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c1447 h _x6 h4 h5 h0 _x25 t)
  have h9 : ¬ p 2 3 := fun t => c1736 h h3 h7 h1 _x20 t _x18
  have h10 : ¬ p 5 6 := fun t => c2606 h _x18 _x15 h8 t _x20 h2
  exact c453 h _x6 _x3 h9 h6 h5 h10
theorem c7548 (_x12 : ¬ p 1 6) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c7536 h t _x3 _x25 _x9 _x15 _x6 _x20)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c7544 h t _x3 _x25 _x9 _x15 _x6 _x20)
  have h4 : ¬ p 0 2 := fun t => c1650 h h2 t _x15 h3 _x20 h1
  have h5 : p 3 4 := Classical.byContradiction (fun t => c7545 h t _x12 _x3 _x25 _x9 _x15 _x6 _x20)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c7546 h t _x12 _x3 _x25 _x9 _x15 _x6 _x20)
  have h7 : ¬ p 0 1 := fun t => c1194 h h2 t h6 h3 _x20 h1
  have h8 : ¬ p 2 7 := fun t => c7547 h t h6 _x3 _x25 _x9 _x15 _x6 _x20
  have h9 : p 1 5 := Classical.byContradiction (fun t => c1027 h _x6 h4 h8 h0 t _x12)
  have h10 : p 4 6 := Classical.byContradiction (fun t => c927 h h4 h7 _x12 t _x25 h8)
  have h11 : p 5 6 := Classical.byContradiction (fun t => c999 h h4 h7 _x12 t h0 h8)
  have h12 : ¬ p 0 5 := fun t => c1288 h h2 t h9 h6 h5 h1
  have h13 : ¬ p 1 7 := fun t => c2552 h t h9 h11 h10 h5 h1
  have h14 : p 2 5 := Classical.byContradiction (fun t => c571 h h12 _x3 _x9 h13 h8 t)
  have h15 : p 1 2 := Classical.byContradiction (fun t => c1043 h _x6 h12 h0 h8 t _x12)
  have h16 : p 3 6 := Classical.byContradiction (fun t => c639 h _x6 h4 h8 h13 _x9 t)
  exact c2074 h h6 h15 h14 h11 h16 h5
theorem c7549 (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 6 := Classical.byContradiction (fun t => c7548 h t _x3 _x25 _x9 _x15 _x6 _x20)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c7536 h t _x3 _x25 _x9 _x15 _x6 _x20)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c7544 h t _x3 _x25 _x9 _x15 _x6 _x20)
  have h5 : ¬ p 0 2 := fun t => c1650 h h3 t _x15 h4 _x20 h2
  have h6 : ¬ p 0 1 := fun t => c1194 h h3 t _x10 h4 _x20 h2
  have h7 : ¬ p 2 7 := fun t => c7547 h t _x10 _x3 _x25 _x9 _x15 _x6 _x20
  have h8 : p 3 4 := Classical.byContradiction (fun t => c259 h h5 h6 _x9 t _x25 h7)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c563 h _x3 h5 h7 h0 t _x9)
  have h10 : ¬ p 2 6 := fun t => c2156 h h1 h9 _x20 h8 _x15 t
  have h11 : ¬ p 0 5 := fun t => c1288 h h3 t h9 _x10 h8 h2
  have h12 : ¬ p 0 4 := fun t => c1266 h h3 t _x10 h9 _x20 h2
  have h13 : p 1 7 := Classical.byContradiction (fun t => c647 h _x6 _x3 _x9 t h7 h10)
  have h14 : p 5 6 := Classical.byContradiction (fun t => c1937 h h11 h12 _x25 h7 h10 t)
  exact c2568 h h13 h1 h14 h4 h8 h2
theorem c7550 (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c7536 h t _x3 _x25 _x9 _x15 _x6 _x20)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c7544 h t _x3 _x25 _x9 _x15 _x6 _x20)
  have h4 : ¬ p 0 2 := fun t => c1650 h h1 t _x15 h3 _x20 h2
  have h5 : p 1 6 := Classical.byContradiction (fun t => c7548 h t _x3 _x25 _x9 _x15 _x6 _x20)
  have h6 : ¬ p 1 4 := fun t => c7549 h t _x3 _x25 _x9 _x15 _x6 _x20
  have h7 : p 0 5 := Classical.byContradiction (fun t => c1227 h t _x3 _x9 h6 _x25 h0)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c323 h _x3 h4 t _x25 h6 _x9)
  have h9 : ¬ p 2 3 := fun t => c1750 h h1 h7 h3 _x15 t h2
  have h10 : ¬ p 0 4 := fun t => c1724 h h7 t _x15 h8 h2 _x20
  have h11 : p 4 6 := Classical.byContradiction (fun t => c181 h _x6 h4 h9 _x9 h6 t)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c303 h h10 h4 h9 _x9 t _x25)
  exact c2564 h h12 h5 h11 h3 _x20 h2
theorem c7551 (_x13 : p 1 7) (_x5 : p 0 5) (_x10 : ¬ p 1 4) (_x12 : p 1 6) (_x3 : p 0 3) (_x7 : p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c1398 h _x7 _x3 _x20 t _x12 _x13
  have h2 : ¬ p 3 6 := fun t => c1418 h _x7 _x5 _x20 t _x12 _x13
  exact c2511 h _x10 _x9 h2 h1 h0 _x25
theorem c7553 (_x5 : ¬ p 0 5) (_x23 : ¬ p 4 5) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x12 : p 1 6) (_x3 : p 0 3) (_x7 : p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 3 6 := Classical.byContradiction (fun t => c1173 h _x6 _x5 _x23 _x10 _x9 t)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c843 h _x5 h1 t _x10 _x25 h0)
  exact c654 h _x7 _x3 h2 _x12 h3 _x18
theorem c7554 (_x8 : p 1 2) (_x13 : ¬ p 1 7) (_x19 : ¬ p 3 4) (_x5 : p 0 5) (_x18 : p 2 7) (_x12 : p 1 6) (_x3 : p 0 3) (_x7 : p 0 7) (_x25 : ¬ p 4 7) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 1 5 := fun t => c582 h _x7 _x3 _x20 t _x8 _x18
  have h1 : ¬ p 3 6 := fun t => c654 h _x7 _x3 t _x12 _x8 _x18
  have h2 : ¬ p 5 6 := fun t => c1038 h _x7 _x5 t _x12 _x8 _x18
  exact c2549 h _x13 h0 h2 h1 _x19 _x25
theorem c7555 (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x12 : p 1 6) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c7550 h t _x25 _x9 _x15 _x6 _x20)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h3 : ¬ p 4 5 := fun t => c1706 h h2 h0 _x20 t _x15 _x18
  have h4 : p 0 5 := Classical.byContradiction (fun t => c7553 h t h3 _x18 _x10 _x12 h0 h2 _x25 _x9 _x6)
  have h5 : ¬ p 3 4 := fun t => c1748 h h2 h4 _x20 t _x15 _x18
  have h6 : ¬ p 1 7 := fun t => c7551 h t h4 _x10 _x12 h0 h2 _x25 _x9 _x20
  have h7 : ¬ p 1 2 := fun t => c7554 h t h6 h5 h4 _x18 _x12 h0 h2 _x25 _x20
  have h8 : p 4 6 := Classical.byContradiction (fun t => c169 h _x6 h1 h7 _x9 h5 t)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c173 h _x6 h1 h7 _x10 h5 t)
  exact c1790 h h2 h0 h9 h8 _x15 _x18
theorem c7556 (_x5 : p 0 5) (_x10 : ¬ p 1 4) (_x12 : p 1 6) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 7 := fun t => c7555 h t _x10 _x12 _x25 _x9 _x15 _x6 _x20
  have h2 : p 0 3 := Classical.byContradiction (fun t => c7550 h t _x25 _x9 _x15 _x6 _x20)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h5 : ¬ p 1 7 := fun t => c7551 h t _x5 _x10 _x12 h2 h4 _x25 _x9 _x20
  have h6 : p 4 6 := Classical.byContradiction (fun t => c951 h _x6 h3 h1 h5 _x10 t)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c639 h _x6 h3 h1 h5 _x9 t)
  have h8 : ¬ p 2 5 := fun t => c1594 h _x5 h2 h7 h6 _x15 t
  have h9 : p 2 3 := Classical.byContradiction (fun t => c2215 h _x10 _x9 t h8 h0 _x25)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c815 h h3 t _x10 _x25 h0 h8)
  exact c166 h h2 h10 _x12 h6 _x15 h9
theorem c7557 (_x21 : p 3 6) (_x8 : p 1 2) (_x11 : p 1 5) (_x18 : ¬ p 2 7) (_x12 : p 1 6) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 6 := fun t => c2062 h _x11 _x8 _x15 t _x21 _x20
  have h2 : ¬ p 4 5 := fun t => c2058 h _x12 _x8 _x15 t _x20 _x21
  exact c1917 h _x6 _x2 _x18 h0 h2 h1
theorem c7558 (_x10 : ¬ p 1 4) (_x12 : p 1 6) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c7550 h t _x25 _x9 _x15 _x6 _x20)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h4 : ¬ p 2 7 := fun t => c7555 h t _x10 _x12 _x25 _x9 _x15 _x6 _x20
  have h5 : ¬ p 0 5 := fun t => c7556 h t _x10 _x12 _x25 _x9 _x15 _x6 _x20
  have h6 : p 1 5 := Classical.byContradiction (fun t => c873 h h5 h2 h4 _x25 _x10 t)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c843 h h5 h2 t _x10 _x25 h0)
  have h8 : ¬ p 3 6 := fun t => c7557 h t h7 h6 h4 _x12 h2 _x15 _x6 _x20
  have h9 : p 5 6 := Classical.byContradiction (fun t => c2511 h _x10 _x9 h8 t h0 _x25)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c639 h _x6 h2 h4 t _x9 h8)
  exact c1398 h h3 h1 _x20 h9 _x12 h10
theorem c7559 (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x5 : ¬ p 0 5) (_x10 : p 1 4) (_x3 : p 0 3) (_x7 : p 0 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 2 3 := Classical.byContradiction (fun t => c1881 h _x6 _x5 h0 _x18 t _x21)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c639 h _x6 h1 _x18 t _x9 _x21)
  exact c338 h _x7 _x3 h2 _x15 _x10 h3
theorem c7560 (_x18 : ¬ p 2 7) (_x5 : ¬ p 0 5) (_x12 : p 1 6) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c7558 h t _x12 _x25 _x9 _x15 _x6 _x20)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c7550 h t _x25 _x9 _x15 _x6 _x20)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c7559 h t _x18 _x5 h1 h2 h4 _x9 _x15 _x6)
  have h6 : ¬ p 2 5 := fun t => c2130 h _x12 h1 _x15 t _x20 h5
  have h7 : p 4 6 := Classical.byContradiction (fun t => c1903 h _x6 h3 h6 h0 _x25 t)
  have h8 : ¬ p 1 7 := fun t => c1334 h h4 h2 h5 h7 h1 t
  have h9 : p 2 3 := Classical.byContradiction (fun t => c543 h _x5 h3 t _x9 h8 h0)
  have h10 : ¬ p 5 6 := fun t => c2126 h _x12 h1 _x15 h9 _x20 t
  have h11 : ¬ p 1 5 := fun t => c2154 h _x12 t _x20 h9 _x15 h7
  exact c1023 h _x6 h3 _x18 h8 h11 h10
theorem c7561 (_x21 : p 3 6) (_x18 : p 2 7) (_x10 : p 1 4) (_x12 : p 1 6) (_x3 : p 0 3) (_x7 : p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 4 5 := fun t => c1706 h _x7 _x3 _x20 t _x15 _x18
  have h1 : ¬ p 1 2 := fun t => c654 h _x7 _x3 _x21 _x12 t _x18
  have h2 : ¬ p 3 7 := fun t => c2328 h _x12 _x10 _x15 _x18 t _x21
  have h3 : ¬ p 2 5 := fun t => c2130 h _x12 _x10 _x15 t _x20 _x21
  exact c2191 h _x9 h1 h3 h0 _x25 h2
theorem c7562 (_x5 : ¬ p 0 5) (_x12 : p 1 6) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c7558 h t _x12 _x25 _x9 _x15 _x6 _x20)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c7550 h t _x25 _x9 _x15 _x6 _x20)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c7560 h t _x5 _x12 _x25 _x9 _x15 _x6 _x20)
  have h5 : ¬ p 3 6 := fun t => c7561 h t h4 h1 _x12 h2 h3 _x25 _x9 _x15 _x20
  have h6 : p 3 4 := Classical.byContradiction (fun t => c2027 h _x6 _x5 h0 _x25 t h5)
  have h7 : ¬ p 2 5 := fun t => c7470 h _x5 t h5 h1 _x25 _x9 _x6 _x20 h4
  have h8 : ¬ p 1 2 := fun t => c342 h h3 h2 h6 h1 t h4
  exact c473 h _x6 _x5 h7 h8 _x9 h5
theorem c7563 (_x18 : p 2 7) (_x12 : p 1 6) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 5 := Classical.byContradiction (fun t => c7562 h t _x12 _x25 _x9 _x15 _x6 _x20)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c7558 h t _x12 _x25 _x9 _x15 _x6 _x20)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c7550 h t _x25 _x9 _x15 _x6 _x20)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h5 : ¬ p 1 5 := fun t => c904 h h4 h1 t h2 _x15 _x18
  have h6 : ¬ p 4 5 := fun t => c1706 h h4 h3 _x20 t _x15 _x18
  have h7 : ¬ p 3 6 := fun t => c7561 h t _x18 h2 _x12 h3 h4 _x25 _x9 _x15 _x20
  have h8 : ¬ p 3 4 := fun t => c1748 h h4 h1 _x20 t _x15 _x18
  have h9 : p 0 1 := Classical.byContradiction (fun t => c1085 h _x6 t h5 h6 h8 h7)
  have h10 : p 4 6 := Classical.byContradiction (fun t => c2507 h h5 _x9 h7 t _x25 h0)
  exact c926 h h4 h9 _x12 h10 _x15 _x18
theorem c7564 (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x5 : p 0 5) (_x10 : p 1 4) (_x2 : ¬ p 0 2) (_x7 : p 0 7) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c639 h _x6 _x2 _x18 t _x9 _x21)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c1773 h _x6 _x2 _x18 _x25 t _x21)
  exact c1292 h _x7 _x5 _x20 h1 _x10 h0
theorem c7565 (_x12 : p 1 6) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c7550 h t _x25 _x9 _x15 _x6 _x20)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c7558 h t _x12 _x25 _x9 _x15 _x6 _x20)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c7562 h t _x12 _x25 _x9 _x15 _x6 _x20)
  have h5 : ¬ p 2 7 := fun t => c7563 h t _x12 _x25 _x9 _x15 _x6 _x20
  have h6 : p 3 6 := Classical.byContradiction (fun t => c7564 h t h5 h4 h3 h1 h2 _x25 _x9 _x6 _x20)
  have h7 : ¬ p 1 7 := fun t => c1418 h h2 h4 _x20 h6 _x12 t
  have h8 : ¬ p 0 4 := fun t => c1148 h h4 t h3 _x12 h6 _x20
  have h9 : ¬ p 4 5 := fun t => c1134 h h4 h0 h6 _x12 h3 t
  have h10 : p 2 3 := Classical.byContradiction (fun t => c303 h h8 h1 t _x9 h7 _x25)
  have h11 : p 1 5 := Classical.byContradiction (fun t => c871 h h8 h1 h5 h7 t h9)
  exact c98 h h4 h0 h10 _x15 h3 h11
theorem c7566 (_x18 : ¬ p 2 7) (_x5 : p 0 5) (_x10 : p 1 4) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c7565 h t _x25 _x9 _x15 _x6 _x20
  have h2 : p 0 3 := Classical.byContradiction (fun t => c7550 h t _x25 _x9 _x15 _x6 _x20)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c1027 h _x6 h3 _x18 h0 t h1)
  have h6 : p 3 7 := Classical.byContradiction (fun t => c643 h _x6 h3 _x18 t _x9 h1)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c7564 h t _x18 _x5 _x10 h3 h4 _x25 _x9 _x6 _x20)
  have h8 : ¬ p 3 4 := fun t => c1288 h h4 _x5 h5 _x10 t h6
  have h9 : ¬ p 2 6 := fun t => c2132 h h5 _x10 _x15 t h7 _x20
  exact c2311 h h1 _x9 h8 _x25 _x18 h9
theorem c7567 (_x5 : p 0 5) (_x10 : p 1 4) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c7565 h t _x25 _x9 _x15 _x6 _x20
  have h2 : p 0 3 := Classical.byContradiction (fun t => c7550 h t _x25 _x9 _x15 _x6 _x20)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c7566 h t _x5 _x10 _x25 _x9 _x15 _x6 _x20)
  have h5 : ¬ p 1 5 := fun t => c904 h h3 _x5 t _x10 _x15 h4
  have h6 : ¬ p 4 5 := fun t => c1706 h h3 h2 _x20 t _x15 h4
  have h7 : ¬ p 3 4 := fun t => c1748 h h3 _x5 _x20 t _x15 h4
  have h8 : p 0 4 := Classical.byContradiction (fun t => c1483 h _x6 t _x25 h0 h5 h1)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c2555 h h1 h5 h0 _x25 h7 t)
  have h10 : p 5 6 := Classical.byContradiction (fun t => c2499 h h1 _x9 h7 _x25 h0 t)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c3694 h _x25 t _x15 h1 h10 h0 h5 h7 _x5 h8)
  have h12 : ¬ p 2 5 := fun t => c108 h h8 h2 _x20 t h11 _x10
  have h13 : ¬ p 4 6 := fun t => c1790 h h3 h2 h9 t _x15 h4
  have h14 : ¬ p 2 3 := fun t => c1600 h _x5 h8 _x15 t h9 h10
  exact c2093 h h1 _x9 h14 h12 h6 h13
theorem c7568 (_x13 : p 1 7) (_x10 : p 1 4) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c7565 h t _x25 _x9 _x15 _x6 _x20
  have h2 : ¬ p 0 5 := fun t => c7567 h t _x10 _x25 _x9 _x15 _x6 _x20
  have h3 : p 3 7 := Classical.byContradiction (fun t => c1427 h _x6 h2 h0 t _x9 h1)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c7550 h t _x25 _x9 _x15 _x6 _x20)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h6 : ¬ p 2 3 := fun t => c338 h h5 h4 t _x15 _x10 _x13
  have h7 : ¬ p 2 5 := fun t => c2250 h _x13 _x10 _x15 t _x20 h3
  exact c475 h _x6 h2 h7 h6 _x9 h1
theorem c7569 (_x10 : p 1 4) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c7565 h t _x25 _x9 _x15 _x6 _x20
  have h2 : p 0 3 := Classical.byContradiction (fun t => c7550 h t _x25 _x9 _x15 _x6 _x20)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 0 5 := fun t => c7567 h t _x10 _x25 _x9 _x15 _x6 _x20
  have h5 : ¬ p 1 7 := fun t => c7568 h t _x10 _x25 _x9 _x15 _x6 _x20
  have h6 : p 4 5 := Classical.byContradiction (fun t => c1491 h _x6 h4 t _x25 h5 h1)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c1019 h h4 h3 t h1 h5 h0)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1425 h _x6 h4 h0 h5 _x9 t)
  exact c7491 h h8 h7 h1 h6 _x10 h2 _x25 _x9 _x15 _x6 _x20
theorem c7570 (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x20 : p 3 5) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c7508 h t _x25 _x20 _x9 _x15 _x6)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c7550 h t _x25 _x9 _x15 _x6 _x20)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 1 6 := fun t => c7565 h t _x25 _x9 _x15 _x6 _x20
  have h5 : ¬ p 1 4 := fun t => c7569 h t _x25 _x9 _x15 _x6 _x20
  have h6 : p 0 5 := Classical.byContradiction (fun t => c1499 h _x6 t h0 _x25 h5 h4)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c955 h _x6 h3 t _x25 h5 h4)
  have h8 : ¬ p 3 4 := fun t => c1748 h h1 h6 _x20 t _x15 h7
  have h9 : p 5 6 := Classical.byContradiction (fun t => c2499 h h4 _x9 h8 _x25 h0 t)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c185 h _x6 h3 t h8 h5 h4)
  have h11 : ¬ p 2 6 := fun t => c1854 h h1 h2 _x20 h9 t h7
  exact c7463 h h1 _x25 _x15 h5 h11 h10 _x6 _x20 h7
theorem c7571 (_x7 : p 0 7) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x5 : p 0 5) (_x10 : ¬ p 1 4) (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h3 : ¬ p 2 3 := fun t => c1746 h _x7 _x5 _x20 t _x15 h2
  have h4 : ¬ p 2 5 := fun t => c1702 h _x7 _x3 _x20 t _x15 h2
  have h5 : p 4 6 := Classical.byContradiction (fun t => c181 h _x6 h1 h3 _x9 _x10 t)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c185 h _x6 h1 h3 t _x10 _x12)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c231 h _x6 t _x10 _x9 h3 _x17)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c1015 h _x6 h1 h4 h0 t _x12)
  have h9 : ¬ p 3 6 := fun t => c2014 h _x7 _x5 _x20 t h5 h2
  have h10 : ¬ p 2 7 := fun t => c1748 h _x7 _x5 _x20 h6 _x15 t
  have h11 : ¬ p 1 5 := fun t => c1274 h _x7 h7 h6 _x20 t h8
  exact c2409 h _x12 h11 h0 h10 h3 h9
theorem c7572 (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x5 : p 0 5) (_x10 : ¬ p 1 4) (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h3 : ¬ p 0 7 := fun t => c7571 h t _x17 _x3 _x5 _x10 _x12 _x9 _x15 _x6 _x20
  have h4 : p 4 5 := Classical.byContradiction (fun t => c1501 h h3 _x6 _x12 _x10 t h0)
  have h5 : p 3 7 := Classical.byContradiction (fun t => c633 h h3 h1 _x17 _x12 _x9 t)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c1017 h h3 h1 _x17 _x12 t h0)
  have h7 : ¬ p 2 5 := fun t => c1714 h _x5 _x3 h5 h2 _x15 t
  have h8 : ¬ p 0 1 := fun t => c1208 h _x3 t h6 h4 h2 h5
  exact c993 h h3 h8 _x12 _x17 h7 h0
theorem c7573 (_x16 : ¬ p 2 5) (_x11 : p 1 5) (_x21 : ¬ p 3 6) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x12 : ¬ p 1 6) (_x25 : p 4 7) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 7 := Classical.byContradiction (fun t => c1015 h _x6 _x2 _x16 h0 t _x12)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c1889 h _x7 _x6 _x21 t _x16 h0)
  exact c2274 h h1 _x11 _x20 h2 _x15 _x25
theorem c7574 (_x7 : ¬ p 0 7) (_x3 : p 0 3) (_x5 : p 0 5) (_x10 : ¬ p 1 4) (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7572 h t _x3 _x5 _x10 _x12 _x9 _x15 _x6 _x20)
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c1501 h _x7 _x6 _x12 _x10 t h0)
  have h5 : ¬ p 3 6 := fun t => c1590 h _x5 _x3 t h1 _x15 h4
  have h6 : p 1 5 := Classical.byContradiction (fun t => c1433 h _x7 _x6 h5 _x9 t h0)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c7573 h t h6 h5 _x7 h2 _x12 h3 _x15 _x6 _x20)
  have h8 : ¬ p 3 7 := fun t => c1714 h _x5 _x3 t h3 _x15 h7
  have h9 : p 2 7 := Classical.byContradiction (fun t => c643 h _x6 h2 t h8 _x9 _x12)
  have h10 : p 0 4 := Classical.byContradiction (fun t => c1341 h _x7 t _x10 _x12 h5 h8)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c625 h _x7 h2 t _x12 h5 h8)
  exact c900 h _x5 h10 h3 h9 h11 h6
theorem c7575 (_x3 : p 0 3) (_x5 : p 0 5) (_x10 : ¬ p 1 4) (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7572 h t _x3 _x5 _x10 _x12 _x9 _x15 _x6 _x20)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c7574 h t _x3 _x5 _x10 _x12 _x9 _x15 _x6 _x20)
  have h5 : ¬ p 2 3 := fun t => c1746 h h4 _x5 _x20 t _x15 h1
  have h6 : ¬ p 5 6 := fun t => c1950 h h4 _x5 t h3 _x15 h1
  have h7 : p 4 6 := Classical.byContradiction (fun t => c181 h _x6 h2 h5 _x9 _x10 t)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c185 h _x6 h2 h5 t _x10 _x12)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c2379 h _x12 _x9 h5 t h0 h6)
  exact c1782 h h4 _x3 h8 h7 h3 h9
theorem c7576 (_x7 : p 0 7) (_x17 : p 2 6) (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h2 : ¬ p 2 3 := fun t => c1746 h _x7 _x5 _x20 t _x15 h1
  have h3 : ¬ p 5 6 := fun t => c1950 h _x7 _x5 t _x17 _x15 h1
  have h4 : p 3 7 := Classical.byContradiction (fun t => c1827 h _x6 _x2 h2 t h0 h3)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c1851 h _x6 _x3 h2 t h0 h3)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c421 h _x6 _x2 h2 _x9 t h3)
  have h7 : ¬ p 0 4 := fun t => c1724 h _x5 t _x15 h5 h4 _x20
  have h8 : ¬ p 3 6 := fun t => c1874 h _x7 _x5 _x20 t _x17 h5
  have h9 : ¬ p 1 4 := fun t => c2252 h h6 t _x15 h5 h4 _x20
  exact c187 h h7 _x2 h2 h8 _x12 h9
theorem c7577 (_x17 : p 2 6) (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h2 : ¬ p 0 7 := fun t => c7576 h t _x17 _x2 _x3 _x5 _x12 _x9 _x15 _x6 _x20
  have h3 : p 5 6 := Classical.byContradiction (fun t => c1393 h h2 _x3 _x9 _x12 t h0)
  have h4 : ¬ p 3 7 := fun t => c2608 h _x17 _x15 h1 t _x20 h3
  have h5 : p 1 5 := Classical.byContradiction (fun t => c1411 h _x6 _x3 h4 h0 t _x12)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c643 h _x6 _x2 t h4 _x9 _x12)
  have h7 : ¬ p 1 4 := fun t => c2466 h h5 t h1 h6 _x17 h3
  have h8 : ¬ p 3 4 := fun t => c2638 h h6 _x17 h3 _x20 t h1
  exact c1359 h h2 _x6 _x12 h7 h8 h4
theorem c7578 (_x7 : ¬ p 0 7) (_x17 : ¬ p 2 6) (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x25 : p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c1393 h _x7 _x3 _x9 _x12 t h0)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c633 h _x7 _x2 _x17 _x12 _x9 t)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c1017 h _x7 _x2 _x17 _x12 t h0)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c645 h _x7 _x3 _x9 _x12 _x17 t)
  have h5 : ¬ p 0 4 := fun t => c1724 h _x5 t _x15 h4 h2 _x20
  have h6 : ¬ p 1 2 := fun t => c2182 h h3 t _x15 _x25 h2 _x20
  have h7 : ¬ p 4 6 := fun t => c2606 h h4 _x15 t h1 _x20 h2
  exact c207 h h5 _x3 _x9 h6 _x17 h7
theorem c7579 (_x18 : p 2 7) (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h2 : ¬ p 2 6 := fun t => c7577 h t _x2 _x3 _x5 _x12 _x9 _x15 _x6 _x20
  have h3 : p 0 7 := Classical.byContradiction (fun t => c7578 h t h2 _x2 _x3 _x5 _x12 h1 _x9 _x15 _x20)
  have h4 : ¬ p 2 3 := fun t => c1746 h h3 _x5 _x20 t _x15 h1
  have h5 : ¬ p 3 4 := fun t => c1748 h h3 _x5 _x20 t _x15 _x18
  have h6 : p 1 4 := Classical.byContradiction (fun t => c185 h _x6 _x2 h4 h5 t _x12)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c197 h t _x2 h2 _x12 _x9 h5)
  have h8 : ¬ p 1 5 := fun t => c904 h h3 _x5 t h6 _x15 _x18
  have h9 : ¬ p 3 7 := fun t => c1724 h _x5 h7 _x15 _x18 t _x20
  exact c1411 h _x6 _x3 h9 h0 h8 _x12
theorem c7580 (_x4 : p 0 4) (_x8 : ¬ p 1 2) (_x13 : p 1 7) (_x22 : p 3 7) (_x11 : p 1 5) (_x7 : p 0 7) (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 1 4 := fun t => c1266 h _x7 _x4 t _x11 _x20 _x22
  have h1 : ¬ p 3 4 := fun t => c1274 h _x7 _x4 t _x20 _x11 _x13
  exact c221 h _x6 _x3 h1 h0 _x8 _x17
theorem c7581 (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h2 : ¬ p 2 6 := fun t => c7577 h t _x2 _x3 _x5 _x12 _x9 _x15 _x6 _x20
  have h3 : p 0 7 := Classical.byContradiction (fun t => c7578 h t h2 _x2 _x3 _x5 _x12 h1 _x9 _x15 _x20)
  have h4 : ¬ p 2 3 := fun t => c1746 h h3 _x5 _x20 t _x15 h1
  have h5 : ¬ p 2 7 := fun t => c7579 h t _x2 _x3 _x5 _x12 _x9 _x15 _x6 _x20
  have h6 : p 1 5 := Classical.byContradiction (fun t => c1027 h _x6 _x2 h5 h0 t _x12)
  have h7 : p 3 7 := Classical.byContradiction (fun t => c643 h _x6 _x2 h5 t _x9 _x12)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c651 h _x6 _x3 h4 h5 t _x12)
  have h9 : ¬ p 1 2 := fun t => c902 h h3 _x5 h6 t _x15 h1
  have h10 : ¬ p 0 4 := fun t => c7580 h t h9 h8 h7 h6 h3 h2 _x3 _x6 _x20
  have h11 : p 3 4 := Classical.byContradiction (fun t => c197 h h10 _x2 h2 _x12 _x9 t)
  have h12 : p 1 4 := Classical.byContradiction (fun t => c219 h h10 _x3 h4 h2 _x12 t)
  exact c1288 h h3 _x5 h6 h12 h11 h7
theorem c7582 (_x17 : ¬ p 2 6) (_x11 : p 1 5) (_x22 : ¬ p 3 7) (_x2 : p 0 2) (_x3 : ¬ p 0 3) (_x5 : p 0 5) (_x25 : p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 7 := fun t => c860 h _x5 _x2 _x15 _x25 t _x11
  have h2 : p 5 6 := Classical.byContradiction (fun t => c1395 h _x6 _x3 _x9 h1 h0 t)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c647 h _x6 _x3 _x9 h1 t _x17)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c657 h _x6 _x3 _x22 h1 t _x17)
  have h5 : ¬ p 4 6 := fun t => c1916 h _x5 _x2 h3 _x25 t h2
  have h6 : ¬ p 1 4 := fun t => c874 h _x5 _x2 h3 _x25 t _x11
  have h7 : ¬ p 0 7 := fun t => c902 h t _x5 _x11 h4 _x15 _x25
  exact c1365 h h7 _x6 h5 h6 _x9 _x22
theorem c7583 (_x18 : p 2 7) (_x7 : ¬ p 0 7) (_x17 : p 2 6) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x2 : p 0 2) (_x3 : ¬ p 0 3) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x25 : p 4 7) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 3 4 := fun t => c2638 h _x18 _x17 _x26 _x20 t _x25
  have h1 : ¬ p 4 6 := fun t => c1916 h _x5 _x2 _x18 _x25 t _x26
  exact c1325 h _x7 _x3 h0 h1 _x12 _x13
theorem c7584 (_x24 : ¬ p 4 6) (_x14 : p 2 3) (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x22 : ¬ p 3 7) (_x2 : p 0 2) (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c1365 h _x7 _x6 _x24 t _x9 _x22)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c1349 h _x7 t _x24 _x12 _x9 _x22)
  exact c68 h h1 _x2 _x14 _x20 _x11 h0
theorem c7585 (_x3 : ¬ p 0 3) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c7581 h t _x3 _x5 _x12 _x9 _x15 _x6 _x20)
  have h3 : ¬ p 3 7 := fun t => c1654 h _x5 h2 _x15 h1 t _x20
  have h4 : p 1 5 := Classical.byContradiction (fun t => c1411 h _x6 _x3 h3 h0 t _x12)
  have h5 : ¬ p 1 7 := fun t => c860 h _x5 h2 _x15 h1 t h4
  have h6 : p 5 6 := Classical.byContradiction (fun t => c1395 h _x6 _x3 _x9 h5 h0 t)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c7582 h t h4 h3 h2 _x3 _x5 h1 _x9 _x15 _x6)
  have h8 : ¬ p 0 7 := fun t => c1950 h t _x5 h6 h7 _x15 h1
  have h9 : ¬ p 2 7 := fun t => c7583 h t h8 h7 h6 h5 h2 _x3 _x5 _x12 h1 _x20
  have h10 : p 2 3 := Classical.byContradiction (fun t => c663 h h8 _x6 _x12 _x9 t h9)
  have h11 : p 4 6 := Classical.byContradiction (fun t => c7584 h t h10 h8 h4 h3 h2 _x12 _x9 _x6 _x20)
  have h12 : ¬ p 1 4 := fun t => c754 h _x5 h2 h7 h11 t h4
  have h13 : ¬ p 3 4 := fun t => c1516 h _x5 h2 h10 t h11 h6
  exact c1359 h h8 _x6 _x12 h12 h13 h3
theorem c7586 (_x18 : ¬ p 2 7) (_x7 : ¬ p 0 7) (_x10 : p 1 4) (_x3 : p 0 3) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 2 3 := Classical.byContradiction (fun t => c663 h _x7 _x6 _x12 _x9 t _x18)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c1027 h _x6 h1 _x18 h0 t _x12)
  exact c98 h _x5 _x3 h2 _x15 _x10 h3
theorem c7587 (_x11 : p 1 5) (_x18 : p 2 7) (_x7 : ¬ p 0 7) (_x17 : p 2 6) (_x10 : p 1 4) (_x3 : p 0 3) (_x5 : p 0 5) (_x25 : p 4 7) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 3 6 := fun t => c2132 h _x11 _x10 _x15 _x17 t _x20
  have h3 : ¬ p 2 3 := fun t => c98 h _x5 _x3 t _x15 _x10 _x11
  have h4 : ¬ p 5 6 := fun t => c2466 h _x11 _x10 _x25 _x18 _x17 t
  exact c1825 h _x7 h1 h3 h2 h4 h0
theorem c7588 (_x7 : ¬ p 0 7) (_x17 : p 2 6) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c7585 h t _x5 _x12 _x9 _x15 _x6 _x20)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c7575 h h1 _x5 t _x12 _x9 _x15 _x6 _x20)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c7586 h t _x7 h2 h1 _x5 _x12 _x9 _x15 _x6)
  have h5 : ¬ p 1 5 := fun t => c7587 h t h4 _x7 _x17 h2 h1 _x5 h3 _x15 _x20
  have h6 : p 3 6 := Classical.byContradiction (fun t => c1433 h _x7 _x6 t _x9 h5 h0)
  have h7 : ¬ p 0 4 := fun t => c1788 h t h1 h6 _x17 h4 h3
  have h8 : ¬ p 4 5 := fun t => c2632 h h4 _x17 h6 _x20 t h3
  have h9 : p 3 4 := Classical.byContradiction (fun t => c1269 h _x7 h7 t _x9 h5 h0)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c1471 h _x6 h7 h8 h0 t _x12)
  exact c2330 h h10 h2 h9 h6 _x17 h4
theorem c7589 (_x17 : p 2 6) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c7585 h t _x5 _x12 _x9 _x15 _x6 _x20)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c7575 h h0 _x5 t _x12 _x9 _x15 _x6 _x20)
  have h2 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h3 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c7588 h t _x17 _x5 _x12 _x9 _x15 _x6 _x20)
  have h5 : ¬ p 2 3 := fun t => c1746 h h4 _x5 _x20 t _x15 h3
  have h6 : ¬ p 5 6 := fun t => c1950 h h4 _x5 t _x17 _x15 h3
  have h7 : ¬ p 1 5 := fun t => c1246 h h4 h0 _x20 t h1 h3
  exact c421 h _x6 h2 h5 _x9 h7 h6
theorem c7590 (_x7 : p 0 7) (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 6 := fun t => c7589 h t _x5 _x12 _x9 _x15 _x6 _x20
  have h2 : p 0 3 := Classical.byContradiction (fun t => c7585 h t _x5 _x12 _x9 _x15 _x6 _x20)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c7575 h h2 _x5 t _x12 _x9 _x15 _x6 _x20)
  have h4 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h5 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h6 : ¬ p 2 5 := fun t => c1702 h _x7 h2 _x20 t _x15 h5
  have h7 : p 1 7 := Classical.byContradiction (fun t => c1015 h _x6 h4 h6 h0 t _x12)
  have h8 : p 3 7 := Classical.byContradiction (fun t => c2395 h _x12 _x9 t h0 h6 h1)
  have h9 : ¬ p 3 4 := fun t => c1292 h _x7 _x5 _x20 t h3 h7
  have h10 : ¬ p 0 4 := fun t => c1268 h _x5 t h3 h7 h8 _x20
  exact c197 h h10 h4 h1 _x12 _x9 h9
theorem c7591 (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c7585 h t _x5 _x12 _x9 _x15 _x6 _x20)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 1 4 := Classical.byContradiction (fun t => c7575 h h2 _x5 t _x12 _x9 _x15 _x6 _x20)
  have h5 : ¬ p 2 6 := fun t => c7589 h t _x5 _x12 _x9 _x15 _x6 _x20
  have h6 : ¬ p 0 7 := fun t => c7590 h t _x5 _x12 _x9 _x15 _x6 _x20
  have h7 : p 3 7 := Classical.byContradiction (fun t => c633 h h6 h3 h5 _x12 _x9 t)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c1017 h h6 h3 h5 _x12 t h0)
  exact c1258 h _x5 h2 h7 h1 h4 h8
theorem c7592 (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x7 : ¬ p 0 7) (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 0 5 := fun t => c7591 h t _x12 _x9 _x15 _x6 _x20
  have h3 : p 3 7 := Classical.byContradiction (fun t => c1427 h _x6 h2 h0 t _x9 _x12)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1019 h h2 h1 _x17 _x12 t h0)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c1017 h _x7 h1 _x17 _x12 t h0)
  have h7 : ¬ p 4 5 := fun t => c7490 h _x17 _x12 t _x10 _x3 _x7 _x9 _x15 _x6 _x20
  have h8 : ¬ p 0 4 := fun t => c1248 h t _x3 _x20 h6 h5 h4
  have h9 : ¬ p 2 7 := fun t => c2252 h h6 _x10 _x15 t h3 _x20
  exact c1927 h _x6 h8 h7 h0 h9 _x17
theorem c7593 (_x10 : p 1 4) (_x7 : ¬ p 0 7) (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 0 5 := fun t => c7591 h t _x12 _x9 _x15 _x6 _x20
  have h3 : p 3 7 := Classical.byContradiction (fun t => c1427 h _x6 h2 h0 t _x9 _x12)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c7592 h t _x10 _x7 _x3 _x12 _x9 _x15 _x6 _x20)
  have h6 : ¬ p 5 6 := fun t => c2608 h h5 _x15 h4 h3 _x20 t
  have h7 : p 1 2 := Classical.byContradiction (fun t => c1009 h _x7 h1 t _x12 h6 h0)
  have h8 : ¬ p 0 1 := fun t => c248 h _x3 t h7 _x15 h4 h3
  have h9 : ¬ p 3 6 := fun t => c2292 h _x10 h7 h5 t h3 h4
  exact c1369 h _x7 h8 _x9 h9 h6 h0
theorem c7594 (_x17 : p 2 6) (_x23 : p 4 5) (_x10 : ¬ p 1 4) (_x7 : ¬ p 0 7) (_x3 : p 0 3) (_x22 : p 3 7) (_x12 : ¬ p 1 6) (_x25 : p 4 7) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 5 6 := fun t => c2608 h _x17 _x15 _x25 _x22 _x20 t
  have h3 : p 1 2 := Classical.byContradiction (fun t => c1009 h _x7 h1 t _x12 h2 h0)
  have h4 : ¬ p 0 1 := fun t => c248 h _x3 t h3 _x15 _x25 _x22
  have h5 : p 4 6 := Classical.byContradiction (fun t => c1441 h _x7 h4 _x10 t h2 h0)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c999 h h1 h4 _x12 h2 h0 t)
  exact c2636 h h6 _x17 h5 _x23 _x20 _x22
theorem c7595 (_x7 : ¬ p 0 7) (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 0 5 := fun t => c7591 h t _x12 _x9 _x15 _x6 _x20
  have h3 : p 3 7 := Classical.byContradiction (fun t => c1427 h _x6 h2 h0 t _x9 _x12)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h5 : ¬ p 1 4 := fun t => c7593 h t _x7 _x3 _x12 _x9 _x15 _x6 _x20
  have h6 : p 4 5 := Classical.byContradiction (fun t => c1501 h _x7 _x6 _x12 h5 t h0)
  have h7 : ¬ p 2 6 := fun t => c7594 h t h6 h5 _x7 _x3 h3 _x12 h4 _x15 _x20
  have h8 : p 1 7 := Classical.byContradiction (fun t => c1019 h h2 h1 h7 _x12 t h0)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c1017 h _x7 h1 h7 _x12 t h0)
  have h10 : ¬ p 0 4 := fun t => c1248 h t _x3 _x20 h9 h8 h4
  have h11 : ¬ p 2 3 := fun t => c2274 h h8 h9 _x20 t _x15 h4
  exact c231 h _x6 h10 h5 _x9 h11 h7
theorem c7596 (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 5 := fun t => c7591 h t _x12 _x9 _x15 _x6 _x20
  have h2 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : p 0 7 := Classical.byContradiction (fun t => c7595 h t _x3 _x12 _x9 _x15 _x6 _x20)
  have h5 : ¬ p 2 5 := fun t => c1702 h h4 _x3 _x20 t _x15 h2
  have h6 : p 1 7 := Classical.byContradiction (fun t => c1015 h _x6 h3 h5 h0 t _x12)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c475 h _x6 h1 h5 t _x9 _x12)
  have h8 : ¬ p 1 4 := fun t => c338 h h4 _x3 h7 _x15 t h6
  have h9 : ¬ p 1 5 := fun t => c2274 h h6 t _x20 h7 _x15 h2
  have h10 : p 4 5 := Classical.byContradiction (fun t => c745 h _x6 h3 h5 t h8 _x12)
  have h11 : p 2 7 := Classical.byContradiction (fun t => c1027 h _x6 h3 t h0 h9 _x12)
  exact c1706 h h4 _x3 _x20 h10 _x15 h11
theorem c7597 (_x16 : ¬ p 2 5) (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x5 : ¬ p 0 5) (_x12 : ¬ p 1 6) (_x25 : p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c435 h _x3 _x2 _x16 t _x12 _x9)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c451 h _x5 _x3 _x9 _x12 t _x16)
  exact c2608 h h1 _x15 _x25 _x22 _x20 h0
theorem c7598 (_x17 : p 2 6) (_x8 : ¬ p 1 2) (_x18 : p 2 7) (_x23 : p 4 5) (_x2 : ¬ p 0 2) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x5 : ¬ p 0 5) (_x25 : p 4 7) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 6 := fun t => c2608 h _x17 _x15 _x25 _x22 _x20 t
  have h1 : ¬ p 4 6 := fun t => c2636 h _x18 _x17 t _x23 _x20 _x22
  exact c723 h _x5 _x2 _x8 _x10 h1 h0
theorem c7599 (_x17 : ¬ p 2 6) (_x18 : p 2 7) (_x11 : ¬ p 1 5) (_x2 : ¬ p 0 2) (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x5 : ¬ p 0 5) (_x12 : ¬ p 1 6) (_x25 : p 4 7) (_x9 : ¬ p 1 3) (_x20 : p 3 5) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c203 h _x3 _x2 _x17 t _x10 _x9)
  have h1 : p 5 6 := Classical.byContradiction (fun t => c443 h _x3 _x2 _x17 t _x11 _x9)
  have h2 : ¬ p 2 3 := fun t => c2574 h _x18 t _x20 h1 h0 _x25
  exact c459 h _x5 _x3 h2 _x17 _x12 _x11
theorem c7600 (_x11 : ¬ p 1 5) (_x23 : p 4 5) (_x2 : ¬ p 0 2) (_x10 : ¬ p 1 4) (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c7596 h t _x12 _x9 _x15 _x6 _x20
  have h2 : ¬ p 0 5 := fun t => c7591 h t _x12 _x9 _x15 _x6 _x20
  have h3 : p 3 7 := Classical.byContradiction (fun t => c1427 h _x6 h2 h0 t _x9 _x12)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c1027 h _x6 _x2 t h0 _x11 _x12)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c7599 h t h5 _x11 _x2 _x10 h1 h2 _x12 h4 _x9 _x20)
  have h7 : ¬ p 5 6 := fun t => c2608 h h6 _x15 h4 h3 _x20 t
  have h8 : ¬ p 4 6 := fun t => c2636 h h5 h6 t _x23 _x20 h3
  exact c1107 h h2 h1 _x9 _x10 h8 h7
theorem c7601 (_x23 : p 4 5) (_x2 : ¬ p 0 2) (_x10 : ¬ p 1 4) (_x7 : p 0 7) (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 5 := fun t => c7591 h t _x12 _x9 _x15 _x6 _x20
  have h2 : p 3 7 := Classical.byContradiction (fun t => c1427 h _x6 h1 h0 t _x9 _x12)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h4 : ¬ p 0 3 := fun t => c7596 h t _x12 _x9 _x15 _x6 _x20
  have h5 : p 2 5 := Classical.byContradiction (fun t => c7597 h t _x2 h4 h2 h1 _x12 h3 _x9 _x15 _x20)
  have h6 : ¬ p 0 4 := fun t => c1722 h _x7 t _x15 h5 _x20 h2
  have h7 : p 1 5 := Classical.byContradiction (fun t => c7600 h t _x23 _x2 _x10 _x12 _x9 _x15 _x6 _x20)
  have h8 : ¬ p 1 2 := fun t => c2182 h h7 t _x15 h3 h2 _x20
  have h9 : p 2 7 := Classical.byContradiction (fun t => c1043 h _x6 h1 h0 t h8 _x12)
  have h10 : ¬ p 2 6 := fun t => c7598 h t h8 h9 _x23 _x2 _x10 h2 h1 h3 _x15 _x20
  have h11 : p 1 7 := Classical.byContradiction (fun t => c1019 h h1 _x2 h10 _x12 t h0)
  exact c6627 h _x23 h11 _x20 h9 h10 h6 h7 _x7 _x15 _x12
theorem c7602 (_x2 : ¬ p 0 2) (_x10 : ¬ p 1 4) (_x7 : p 0 7) (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c7596 h t _x12 _x9 _x15 _x6 _x20
  have h2 : ¬ p 0 5 := fun t => c7591 h t _x12 _x9 _x15 _x6 _x20
  have h3 : p 3 7 := Classical.byContradiction (fun t => c1427 h _x6 h2 h0 t _x9 _x12)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h5 : ¬ p 4 5 := fun t => c7601 h t _x2 _x10 _x7 _x12 _x9 _x15 _x6 _x20
  have h6 : p 5 6 := Classical.byContradiction (fun t => c1105 h _x6 h1 _x9 _x10 h5 t)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c749 h h2 _x2 t _x12 _x10 h5)
  exact c2608 h h7 _x15 h4 h3 _x20 h6
theorem c7603 (_x10 : ¬ p 1 4) (_x7 : p 0 7) (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c7596 h t _x12 _x9 _x15 _x6 _x20
  have h2 : ¬ p 0 5 := fun t => c7591 h t _x12 _x9 _x15 _x6 _x20
  have h3 : p 3 7 := Classical.byContradiction (fun t => c1427 h _x6 h2 h0 t _x9 _x12)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c7602 h t _x10 _x7 _x12 _x9 _x15 _x6 _x20)
  have h5 : ¬ p 4 5 := fun t => c1650 h _x7 h4 _x15 t _x20 h3
  have h6 : p 3 6 := Classical.byContradiction (fun t => c1173 h _x6 h2 h5 _x10 _x9 t)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c1113 h h2 h1 _x9 _x12 t h5)
  exact c1758 h _x7 h4 _x15 h7 h6 h3
theorem c7604 (_x7 : p 0 7) (_x24 : p 4 6) (_x19 : p 3 4) (_x2 : p 0 2) (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x5 : ¬ p 0 5) (_x12 : ¬ p 1 6) (_x25 : p 4 7) (_x9 : ¬ p 1 3) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 2 5 := fun t => c1658 h _x7 _x2 t _x20 _x19 _x25
  have h1 : ¬ p 2 6 := fun t => c1766 h _x7 _x2 t _x24 _x19 _x22
  exact c451 h _x5 _x3 _x9 _x12 h1 h0
theorem c7605 (_x23 : ¬ p 4 5) (_x2 : p 0 2) (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c7596 h t _x12 _x9 _x15 _x6 _x20
  have h2 : ¬ p 0 5 := fun t => c7591 h t _x12 _x9 _x15 _x6 _x20
  have h3 : p 3 7 := Classical.byContradiction (fun t => c1427 h _x6 h2 h0 t _x9 _x12)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h5 : p 3 4 := Classical.byContradiction (fun t => c1175 h _x6 h2 _x23 t _x9 _x12)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c1113 h h2 h1 _x9 _x12 t _x23)
  have h7 : ¬ p 0 7 := fun t => c7604 h t h6 h5 _x2 h1 h3 h2 _x12 h4 _x9 _x20
  have h8 : p 5 6 := Classical.byContradiction (fun t => c1393 h h7 h1 _x9 _x12 t h0)
  have h9 : ¬ p 2 6 := fun t => c2608 h t _x15 h4 h3 _x20 h8
  have h10 : ¬ p 2 7 := fun t => c2606 h t _x15 h6 h8 _x20 h3
  exact c645 h h7 h1 _x9 _x12 h9 h10
theorem c7606 (_x2 : p 0 2) (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c7596 h t _x12 _x9 _x15 _x6 _x20
  have h2 : ¬ p 0 5 := fun t => c7591 h t _x12 _x9 _x15 _x6 _x20
  have h3 : p 3 7 := Classical.byContradiction (fun t => c1427 h _x6 h2 h0 t _x9 _x12)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c7605 h t _x2 _x12 _x9 _x15 _x6 _x20)
  have h6 : ¬ p 0 7 := fun t => c1650 h t _x2 _x15 h5 _x20 h3
  have h7 : p 5 6 := Classical.byContradiction (fun t => c1393 h h6 h1 _x9 _x12 t h0)
  have h8 : ¬ p 2 6 := fun t => c2608 h t _x15 h4 h3 _x20 h7
  have h9 : p 2 5 := Classical.byContradiction (fun t => c451 h h2 h1 _x9 _x12 h8 t)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c645 h h6 h1 _x9 _x12 h8 t)
  have h11 : ¬ p 0 4 := fun t => c1660 h t _x2 h9 _x20 h3 h4
  have h12 : ¬ p 3 6 := fun t => c2610 h h9 _x15 h4 h3 t h7
  have h13 : ¬ p 4 6 := fun t => c2606 h h10 _x15 t h7 _x20 h3
  have h14 : p 1 7 := Classical.byContradiction (fun t => c1425 h _x6 h2 h0 t _x9 h12)
  have h15 : p 1 2 := Classical.byContradiction (fun t => c207 h h11 h1 _x9 t h8 h13)
  exact c2178 h h14 h15 _x15 h5 _x20 h3
theorem c7607 (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x5 : ¬ p 0 5) (_x12 : ¬ p 1 6) (_x25 : p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 5 := Classical.byContradiction (fun t => c7597 h t _x2 _x3 _x22 _x5 _x12 _x25 _x9 _x15 _x20)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c1393 h _x7 _x3 _x9 _x12 t h0)
  have h3 : ¬ p 2 6 := fun t => c2608 h t _x15 _x25 _x22 _x20 h2
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1019 h _x5 _x2 h3 _x12 t h0)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c1017 h _x7 _x2 h3 _x12 t h0)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c645 h _x7 _x3 _x9 _x12 h3 t)
  have h7 : ¬ p 1 4 := fun t => c2250 h h4 t _x15 h1 _x20 _x22
  have h8 : ¬ p 4 6 := fun t => c2480 h h4 h5 h2 t _x15 h6
  exact c203 h _x3 _x2 h3 h8 h7 _x9
theorem c7608 (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h2 : ¬ p 0 5 := fun t => c7591 h t _x12 _x9 _x15 _x6 _x20
  have h3 : p 3 7 := Classical.byContradiction (fun t => c1427 h _x6 h2 h0 t _x9 _x12)
  have h4 : ¬ p 0 3 := fun t => c7596 h t _x12 _x9 _x15 _x6 _x20
  have h5 : ¬ p 0 2 := fun t => c7606 h t _x12 _x9 _x15 _x6 _x20
  have h6 : p 2 5 := Classical.byContradiction (fun t => c7597 h t h5 h4 h3 h2 _x12 h1 _x9 _x15 _x20)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c7607 h t h5 h4 h3 h2 _x12 h1 _x9 _x15 _x20)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c7603 h t h7 _x12 _x9 _x15 _x6 _x20)
  have h9 : ¬ p 1 7 := fun t => c2250 h t h8 _x15 h6 _x20 h3
  have h10 : p 5 6 := Classical.byContradiction (fun t => c1395 h _x6 h4 _x9 h9 h0 t)
  have h11 : p 2 6 := Classical.byContradiction (fun t => c1019 h h2 h5 t _x12 h9 h0)
  exact c2608 h h11 _x15 h1 h3 _x20 h10
theorem c7609 (_x17 : p 2 6) (_x3 : ¬ p 0 3) (_x7 : p 0 7) (_x22 : p 3 7) (_x5 : ¬ p 0 5) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h3 : ¬ p 0 1 := fun t => c922 h _x7 t h1 _x17 _x15 h2
  have h4 : ¬ p 5 6 := fun t => c2608 h _x17 _x15 h2 _x22 _x20 t
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1395 h _x6 _x3 _x9 t h0 h4)
  have h6 : ¬ p 3 4 := fun t => c2344 h h5 h1 _x17 _x15 t _x22
  have h7 : ¬ p 0 4 := fun t => c962 h _x7 t _x15 _x17 h1 h5
  have h8 : ¬ p 2 5 := fun t => c2416 h h5 h1 _x17 t _x20 _x22
  have h9 : p 4 6 := Classical.byContradiction (fun t => c1059 h _x5 h3 _x9 h6 t h4)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c1605 h _x6 h7 h6 t h8 h4)
  have h11 : p 1 5 := Classical.byContradiction (fun t => c1149 h _x6 h7 h6 _x9 t h4)
  exact c2154 h h1 h11 _x20 h10 _x15 h9
theorem c7610 (_x26 : ¬ p 5 6) (_x3 : ¬ p 0 3) (_x7 : p 0 7) (_x22 : p 3 7) (_x5 : ¬ p 0 5) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 6 := fun t => c7609 h t _x3 _x7 _x22 _x5 _x9 _x15 _x6 _x20
  have h2 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1395 h _x6 _x3 _x9 t h0 _x26)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c447 h _x5 _x3 _x9 t h1 _x26)
  have h6 : ¬ p 1 5 := fun t => c2182 h t h5 _x15 h3 _x22 _x20
  have h7 : ¬ p 4 5 := fun t => c2178 h h4 h5 _x15 t _x20 _x22
  have h8 : p 4 6 := Classical.byContradiction (fun t => c1109 h _x6 _x3 _x9 h6 h7 t)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c443 h _x3 t h1 _x26 h6 _x9)
  exact c938 h _x7 h9 h5 h2 h8 h3
theorem c7611 (_x13 : p 1 7) (_x10 : ¬ p 1 4) (_x1 : ¬ p 0 1) (_x26 : p 5 6) (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x5 : ¬ p 0 5) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h1 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h2 : ¬ p 3 4 := fun t => c2566 h _x13 h0 _x26 _x20 t h1
  have h3 : ¬ p 2 5 := fun t => c2494 h _x13 h0 _x26 t _x15 h1
  have h4 : p 2 3 := Classical.byContradiction (fun t => c29 h _x5 _x1 _x10 h2 t h3)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c1577 h _x6 _x3 h2 t h3 _x17)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c449 h _x6 _x3 _x9 t h3 _x17)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c381 h _x5 _x1 _x9 t _x17 h3)
  exact c2158 h h0 h6 h5 _x15 h4 h7
theorem c7612 (_x3 : ¬ p 0 3) (_x7 : p 0 7) (_x22 : p 3 7) (_x5 : ¬ p 0 5) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h3 : ¬ p 2 6 := fun t => c7609 h t _x3 _x7 _x22 _x5 _x9 _x15 _x6 _x20
  have h4 : p 5 6 := Classical.byContradiction (fun t => c7610 h t _x3 _x7 _x22 _x5 _x9 _x15 _x6 _x20)
  have h5 : ¬ p 0 1 := fun t => c1382 h _x7 t h1 h4 _x20 _x22
  have h6 : ¬ p 1 4 := fun t => c2536 h h1 t h2 _x22 _x20 h4
  have h7 : ¬ p 1 7 := fun t => c7611 h t h6 h5 h4 h3 _x3 _x5 _x9 _x15 _x6 _x20
  have h8 : p 1 2 := Classical.byContradiction (fun t => c1041 h _x6 _x5 h0 h7 t h3)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c647 h _x6 _x3 _x9 h7 t h3)
  exact c2370 h h1 h8 h9 _x22 _x20 h4
theorem c7613 (_x26 : p 5 6) (_x17 : ¬ p 2 6) (_x16 : ¬ p 2 5) (_x3 : p 0 3) (_x7 : p 0 7) (_x22 : p 3 7) (_x12 : p 1 6) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 1 := fun t => c1382 h _x7 t _x12 _x26 _x20 _x22
  have h2 : ¬ p 1 7 := fun t => c1398 h _x7 _x3 _x20 _x26 _x12 t
  exact c1005 h _x6 h1 h2 h0 _x16 _x17
theorem c7614 (_x13 : ¬ p 1 7) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x22 : p 3 7) (_x5 : ¬ p 0 5) (_x25 : p 4 7) (_x15 : p 2 4) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 1 2 := Classical.byContradiction (fun t => c1041 h _x6 _x5 h0 _x13 t _x17)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c1007 h h1 t _x13 h0 _x26 _x17)
  exact c248 h _x3 h3 h2 _x15 _x25 _x22
theorem c7615 (_x1 : p 0 1) (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x22 : p 3 7) (_x5 : ¬ p 0 5) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h4 : ¬ p 4 6 := fun t => c1312 h _x3 _x1 h2 t h3 _x22
  have h5 : ¬ p 1 2 := fun t => c248 h _x3 _x1 t _x15 h3 _x22
  have h6 : ¬ p 4 5 := fun t => c1220 h _x3 _x1 _x13 h3 t _x20
  have h7 : p 2 7 := Classical.byContradiction (fun t => c1917 h _x6 h1 t h0 h6 h4)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c725 h _x6 h1 h5 t h6 h4)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c723 h _x5 h1 h5 t h4 _x26)
  exact c2252 h h8 h9 _x15 h7 _x22 _x20
theorem c7616 (_x17 : ¬ p 2 6) (_x7 : p 0 7) (_x22 : p 3 7) (_x5 : ¬ p 0 5) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c7612 h t _x7 _x22 _x5 _x9 _x15 _x6 _x20)
  have h2 : ¬ p 2 5 := fun t => c1702 h _x7 h1 _x20 t _x15 h0
  have h3 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h4 : ¬ p 5 6 := fun t => c7613 h t _x17 h2 h1 _x7 _x22 h3 _x6 _x20
  have h5 : p 1 7 := Classical.byContradiction (fun t => c7614 h t h4 _x17 h1 _x22 _x5 h0 _x15 _x6)
  have h6 : ¬ p 0 1 := fun t => c7615 h t h5 h4 h1 _x22 _x5 _x9 _x15 _x6 _x20
  have h7 : p 2 3 := Classical.byContradiction (fun t => c375 h _x5 h6 _x9 t _x17 h4)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c381 h _x5 h6 _x9 t _x17 h2)
  exact c2346 h h5 h3 h8 h7 _x15 h0
theorem c7617 (_x7 : p 0 7) (_x22 : p 3 7) (_x5 : ¬ p 0 5) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h1 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c7612 h t _x7 _x22 _x5 _x9 _x15 _x6 _x20)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 2 5 := fun t => c1702 h _x7 h2 _x20 t _x15 h1
  have h5 : p 2 6 := Classical.byContradiction (fun t => c7616 h t _x7 _x22 _x5 _x9 _x15 _x6 _x20)
  have h6 : ¬ p 0 1 := fun t => c922 h _x7 t h0 h5 _x15 h1
  have h7 : ¬ p 5 6 := fun t => c2608 h h5 _x15 h1 _x22 _x20 t
  have h8 : ¬ p 3 6 := fun t => c1786 h _x7 h2 t h5 _x15 h1
  exact c383 h h3 h6 _x9 h8 h7 h4
theorem c7618 (_x1 : ¬ p 0 1) (_x17 : p 2 6) (_x3 : p 0 3) (_x7 : ¬ p 0 7) (_x22 : p 3 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h2 : ¬ p 5 6 := fun t => c2608 h _x17 _x15 h1 _x22 _x20 t
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c1369 h _x7 _x1 _x9 t h2 h0)
  have h6 : ¬ p 1 2 := fun t => c2288 h h4 t _x15 h1 _x22 h5
  have h7 : p 2 7 := Classical.byContradiction (fun t => c987 h _x6 _x1 h6 t h0 h2)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c1011 h _x6 h3 h6 t h0 h2)
  have h9 : ¬ p 1 5 := fun t => c2404 h h4 t _x20 _x22 h7 _x17
  have h10 : ¬ p 0 4 := fun t => c1788 h t _x3 h5 _x17 h7 h1
  have h11 : ¬ p 3 4 := fun t => c2348 h h8 h4 h5 t _x15 h7
  exact c1269 h _x7 h10 h11 _x9 h9 h0
theorem c7619 (_x17 : p 2 6) (_x3 : p 0 3) (_x22 : p 3 7) (_x5 : ¬ p 0 5) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 7 := fun t => c7617 h t _x22 _x5 _x9 _x15 _x6 _x20
  have h2 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h4 : ¬ p 5 6 := fun t => c2608 h _x17 _x15 h3 _x22 _x20 t
  have h5 : p 0 1 := Classical.byContradiction (fun t => c7618 h t _x17 _x3 h1 _x22 _x9 _x15 _x6 _x20)
  have h6 : ¬ p 4 6 := fun t => c1312 h _x3 h5 h2 t h3 _x22
  have h7 : ¬ p 3 4 := fun t => c160 h _x3 h5 h2 _x17 _x15 t
  have h8 : ¬ p 1 7 := fun t => c7615 h h5 t h4 _x3 _x22 _x5 _x9 _x15 _x6 _x20
  exact c2497 h h8 _x9 h7 h6 h4 h0
theorem c7620 (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x22 : p 3 7) (_x5 : ¬ p 0 5) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 6 := fun t => c7619 h t _x3 _x22 _x5 _x9 _x15 _x6 _x20
  have h2 : ¬ p 0 7 := fun t => c7617 h t _x22 _x5 _x9 _x15 _x6 _x20
  have h3 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c7614 h t _x26 h1 _x3 _x22 _x5 h4 _x15 _x6)
  have h6 : ¬ p 0 1 := fun t => c7615 h t h5 _x26 _x3 _x22 _x5 _x9 _x15 _x6 _x20
  have h7 : p 2 3 := Classical.byContradiction (fun t => c375 h _x5 h6 _x9 t h1 _x26)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1369 h h2 h6 _x9 t _x26 h0)
  exact c2346 h h5 h3 h8 h7 _x15 h4
theorem c7621 (_x13 : p 1 7) (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x17 : ¬ p 2 6) (_x2 : ¬ p 0 2) (_x7 : ¬ p 0 7) (_x12 : p 1 6) (_x25 : p 4 7) (_x9 : ¬ p 1 3) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 4 := fun t => c2566 h _x13 _x12 _x26 _x20 t _x25
  have h2 : p 4 5 := Classical.byContradiction (fun t => c1177 h _x7 _x1 _x9 h1 t h0)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c151 h _x2 _x1 _x10 h1 t _x17)
  exact c2560 h _x13 _x12 h3 _x20 h2 _x25
theorem c7622 (_x13 : ¬ p 1 7) (_x17 : ¬ p 2 6) (_x2 : ¬ p 0 2) (_x7 : ¬ p 0 7) (_x22 : p 3 7) (_x5 : ¬ p 0 5) (_x12 : p 1 6) (_x25 : p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 2 := Classical.byContradiction (fun t => c1041 h _x6 _x5 h0 _x13 t _x17)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c637 h _x7 _x2 _x17 t _x9 _x13)
  exact c2288 h _x12 h1 _x15 _x25 _x22 h2
theorem c7623 (_x3 : p 0 3) (_x22 : p 3 7) (_x5 : ¬ p 0 5) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 7 := fun t => c7617 h t _x22 _x5 _x9 _x15 _x6 _x20
  have h2 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : ¬ p 2 6 := fun t => c7619 h t _x3 _x22 _x5 _x9 _x15 _x6 _x20
  have h6 : p 5 6 := Classical.byContradiction (fun t => c7620 h t _x3 _x22 _x5 _x9 _x15 _x6 _x20)
  have h7 : ¬ p 1 4 := fun t => c2536 h h2 t h3 _x22 _x20 h6
  have h8 : p 1 7 := Classical.byContradiction (fun t => c7622 h t h5 h4 h1 _x22 _x5 h2 h3 _x9 _x15 _x6)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c7621 h h8 t h7 h6 h5 h4 h1 h2 h3 _x9 _x20)
  have h10 : ¬ p 4 6 := fun t => c1312 h _x3 h9 h2 t h3 _x22
  have h11 : ¬ p 4 5 := fun t => c1220 h _x3 h9 h8 h3 t _x20
  exact c1905 h h1 h4 h5 h10 h11 h0
theorem c7624 (_x2 : ¬ p 0 2) (_x10 : ¬ p 1 4) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x5 : ¬ p 0 5) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 7 := fun t => c7617 h t _x22 _x5 _x9 _x15 _x6 _x20
  have h2 : ¬ p 0 3 := fun t => c7623 h t _x22 _x5 _x9 _x15 _x6 _x20
  have h3 : p 4 5 := Classical.byContradiction (fun t => c1225 h h1 h2 _x9 _x10 t h0)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h5 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c7622 h t _x17 _x2 h1 _x22 _x5 h4 h5 _x9 _x15 _x6)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c203 h h2 _x2 _x17 t _x10 _x9)
  exact c2564 h h6 h4 h7 h3 _x20 _x22
theorem c7625 (_x26 : p 5 6) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x5 : ¬ p 0 5) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c7623 h t _x22 _x5 _x9 _x15 _x6 _x20
  have h2 : ¬ p 0 7 := fun t => c7617 h t _x22 _x5 _x9 _x15 _x6 _x20
  have h3 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h5 : ¬ p 1 4 := fun t => c2536 h h3 t h4 _x22 _x20 _x26
  have h6 : p 4 5 := Classical.byContradiction (fun t => c1225 h h2 h1 _x9 h5 t h0)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c7624 h t h5 _x17 _x22 _x5 _x9 _x15 _x6 _x20)
  have h8 : ¬ p 0 1 := fun t => c720 h h7 t h3 _x26 h6 _x15
  have h9 : ¬ p 1 7 := fun t => c7611 h t h5 h8 _x26 _x17 h1 _x5 _x9 _x15 _x6 _x20
  have h10 : p 1 2 := Classical.byContradiction (fun t => c1041 h _x6 _x5 h0 h9 t _x17)
  have h11 : p 2 7 := Classical.byContradiction (fun t => c647 h _x6 h1 _x9 h9 t _x17)
  exact c2370 h h3 h10 h11 _x22 _x20 _x26
theorem c7626 (_x8 : p 1 2) (_x7 : ¬ p 0 7) (_x22 : p 3 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h3 : ¬ p 1 5 := fun t => c2182 h t _x8 _x15 h2 _x22 _x20
  have h4 : ¬ p 3 6 := fun t => c2288 h h1 _x8 _x15 h2 _x22 t
  exact c1433 h _x7 _x6 h4 _x9 h3 h0
theorem c7627 (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x5 : ¬ p 0 5) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 0 7 := fun t => c7617 h t _x22 _x5 _x9 _x15 _x6 _x20
  have h1 : ¬ p 1 2 := fun t => c7626 h t h0 _x22 _x9 _x15 _x6 _x20
  have h2 : ¬ p 0 3 := fun t => c7623 h t _x22 _x5 _x9 _x15 _x6 _x20
  have h3 : ¬ p 5 6 := fun t => c7625 h t _x17 _x22 _x5 _x9 _x15 _x6 _x20
  exact c447 h _x5 h2 _x9 h1 _x17 h3
theorem c7628 (_x22 : p 3 7) (_x5 : ¬ p 0 5) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h3 : ¬ p 0 7 := fun t => c7617 h t _x22 _x5 _x9 _x15 _x6 _x20
  have h4 : ¬ p 0 3 := fun t => c7623 h t _x22 _x5 _x9 _x15 _x6 _x20
  have h5 : ¬ p 1 2 := fun t => c7626 h t h3 _x22 _x9 _x15 _x6 _x20
  have h6 : p 2 5 := Classical.byContradiction (fun t => c565 h h3 h4 _x9 h5 t h0)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c7627 h t _x22 _x5 _x9 _x15 _x6 _x20)
  have h8 : ¬ p 5 6 := fun t => c2608 h h7 _x15 h2 _x22 _x20 t
  have h9 : ¬ p 1 7 := fun t => c2416 h t h1 h7 h6 _x20 _x22
  exact c1395 h _x6 h4 _x9 h9 h0 h8
theorem c7629 (_x26 : ¬ p 5 6) (_x17 : p 2 6) (_x3 : ¬ p 0 3) (_x5 : ¬ p 0 5) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 7 := fun t => c7628 h t _x5 _x9 _x15 _x6 _x20
  have h2 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c1371 h _x6 t _x9 h1 h0 _x26)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1395 h _x6 _x3 _x9 t h0 _x26)
  have h6 : ¬ p 0 7 := fun t => c922 h t h4 h2 _x17 _x15 h3
  have h7 : p 1 5 := Classical.byContradiction (fun t => c1437 h h6 _x6 _x26 t _x9 h1)
  have h8 : ¬ p 3 4 := fun t => c2156 h h2 h7 _x20 t _x15 _x17
  have h9 : ¬ p 2 3 := fun t => c2274 h h5 h7 _x20 t _x15 h3
  have h10 : p 4 6 := Classical.byContradiction (fun t => c2025 h _x6 _x5 h0 h1 h8 t)
  have h11 : p 0 4 := Classical.byContradiction (fun t => c1995 h _x6 t h8 h1 h0 _x26)
  have h12 : p 2 7 := Classical.byContradiction (fun t => c1851 h _x6 _x3 h9 t h0 _x26)
  have h13 : p 0 2 := Classical.byContradiction (fun t => c1827 h _x6 t h9 h1 h0 _x26)
  exact c954 h h11 h13 h12 h5 h2 h10
theorem c7630 (_x13 : p 1 7) (_x7 : ¬ p 0 7) (_x17 : p 2 6) (_x3 : ¬ p 0 3) (_x5 : ¬ p 0 5) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c7629 h t _x17 _x3 _x5 _x9 _x15 _x6 _x20)
  have h2 : ¬ p 3 7 := fun t => c7628 h t _x5 _x9 _x15 _x6 _x20
  have h3 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h5 : ¬ p 3 4 := fun t => c2566 h _x13 h3 h1 _x20 t h4
  have h6 : ¬ p 1 5 := fun t => c2478 h _x13 t h1 _x17 _x15 h4
  have h7 : ¬ p 2 5 := fun t => c2494 h _x13 h3 h1 t _x15 h4
  have h8 : p 4 6 := Classical.byContradiction (fun t => c2025 h _x6 _x5 h0 h2 h5 t)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c1269 h _x7 t h5 _x9 h6 h0)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c569 h _x7 _x3 _x9 h6 h7 t)
  have h11 : p 0 2 := Classical.byContradiction (fun t => c549 h _x7 t h7 h6 _x9 h2)
  exact c954 h h9 h11 h10 _x13 h3 h8
theorem c7631 (_x18 : p 2 7) (_x21 : p 3 6) (_x13 : ¬ p 1 7) (_x7 : ¬ p 0 7) (_x26 : p 5 6) (_x17 : p 2 6) (_x5 : ¬ p 0 5) (_x25 : p 4 7) (_x9 : ¬ p 1 3) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 3 4 := fun t => c2638 h _x18 _x17 _x26 _x20 t _x25
  have h1 : ¬ p 4 5 := fun t => c2632 h _x18 _x17 _x21 _x20 t _x25
  exact c1295 h _x7 _x5 h1 h0 _x9 _x13
theorem c7632 (_x7 : ¬ p 0 7) (_x17 : p 2 6) (_x3 : ¬ p 0 3) (_x5 : ¬ p 0 5) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c7629 h t _x17 _x3 _x5 _x9 _x15 _x6 _x20)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h4 : ¬ p 1 7 := fun t => c7630 h t _x7 _x17 _x3 _x5 _x9 _x15 _x6 _x20
  have h5 : p 3 6 := Classical.byContradiction (fun t => c1425 h _x6 _x5 h0 h4 _x9 t)
  have h6 : ¬ p 2 7 := fun t => c7631 h t h5 h4 _x7 h1 _x17 _x5 h3 _x9 _x20
  have h7 : p 1 2 := Classical.byContradiction (fun t => c567 h _x5 _x3 _x9 t h6 h0)
  have h8 : ¬ p 3 4 := fun t => c2054 h h2 h7 _x15 t _x20 h1
  have h9 : ¬ p 4 5 := fun t => c2058 h h2 h7 _x15 t _x20 h5
  exact c1295 h _x7 _x5 h9 h8 _x9 h4
theorem c7633 (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x13 : ¬ p 1 7) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x5 : ¬ p 0 5) (_x12 : p 1 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 2 := Classical.byContradiction (fun t => c567 h _x5 _x3 _x9 t _x18 h0)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c571 h _x5 _x3 _x9 _x13 _x18 t)
  have h3 : ¬ p 3 4 := fun t => c2054 h _x12 h1 _x15 t _x20 _x26
  have h4 : ¬ p 1 4 := fun t => c2130 h _x12 t _x15 h2 _x20 _x21
  exact c1239 h _x5 _x3 h3 h4 _x13 h0
theorem c7634 (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x3 : ¬ p 0 3) (_x5 : ¬ p 0 5) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c7632 h t _x17 _x3 _x5 _x9 _x15 _x6 _x20)
  have h4 : ¬ p 0 1 := fun t => c922 h h3 t h1 _x17 _x15 h2
  have h5 : p 5 6 := Classical.byContradiction (fun t => c7629 h t _x17 _x3 _x5 _x9 _x15 _x6 _x20)
  have h6 : ¬ p 3 7 := fun t => c7628 h t _x5 _x9 _x15 _x6 _x20
  have h7 : p 3 6 := Classical.byContradiction (fun t => c1425 h _x6 _x5 h0 _x13 _x9 t)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c7633 h t h7 _x13 h5 _x3 _x5 h1 _x9 _x15 _x20)
  have h9 : ¬ p 3 4 := fun t => c2638 h h8 _x17 h5 _x20 t h2
  have h10 : ¬ p 4 5 := fun t => c2632 h h8 _x17 h7 _x20 t h2
  exact c1213 h _x5 h4 _x13 h6 h9 h10
theorem c7635 (_x17 : p 2 6) (_x3 : ¬ p 0 3) (_x5 : ¬ p 0 5) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 7 := fun t => c7628 h t _x5 _x9 _x15 _x6 _x20
  have h2 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c7629 h t _x17 _x3 _x5 _x9 _x15 _x6 _x20)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c7632 h t _x17 _x3 _x5 _x9 _x15 _x6 _x20)
  have h6 : ¬ p 0 1 := fun t => c922 h h5 t h2 _x17 _x15 h3
  have h7 : p 1 7 := Classical.byContradiction (fun t => c7634 h t _x17 _x3 _x5 _x9 _x15 _x6 _x20)
  have h8 : ¬ p 0 4 := fun t => c962 h h5 t _x15 _x17 h2 h7
  have h9 : ¬ p 3 4 := fun t => c2566 h h7 h2 h4 _x20 t h3
  have h10 : ¬ p 1 5 := fun t => c2478 h h7 t h4 _x17 _x15 h3
  exact c1209 h h8 h6 h10 h0 h1 h9
theorem c7636 (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x5 : ¬ p 0 5) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 7 := fun t => c7628 h t _x5 _x9 _x15 _x6 _x20
  have h2 : ¬ p 2 6 := fun t => c7635 h t _x3 _x5 _x9 _x15 _x6 _x20
  have h3 : p 2 5 := Classical.byContradiction (fun t => c1867 h _x6 _x3 h1 h0 t h2)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c1883 h _x6 _x5 h0 h1 t h2)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h6 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h7 : ¬ p 1 4 := fun t => c2126 h h5 t _x15 h4 _x20 _x26
  have h8 : ¬ p 1 7 := fun t => c2494 h t h5 _x26 h3 _x15 h6
  have h9 : p 4 5 := Classical.byContradiction (fun t => c1253 h _x5 _x3 h1 h8 h7 t)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c1041 h _x6 _x5 h0 h8 t h2)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c1425 h _x6 _x5 h0 h8 _x9 t)
  exact c2058 h h5 h10 _x15 h9 _x20 h11
theorem c7637 (_x3 : ¬ p 0 3) (_x5 : ¬ p 0 5) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 7 := fun t => c7628 h t _x5 _x9 _x15 _x6 _x20
  have h2 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h4 : ¬ p 2 6 := fun t => c7635 h t _x3 _x5 _x9 _x15 _x6 _x20
  have h5 : p 2 5 := Classical.byContradiction (fun t => c1867 h _x6 _x3 h1 h0 t h4)
  have h6 : ¬ p 5 6 := fun t => c7636 h t _x3 _x5 _x9 _x15 _x6 _x20
  have h7 : p 0 1 := Classical.byContradiction (fun t => c1371 h _x6 t _x9 h1 h0 h6)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c1395 h _x6 _x3 _x9 t h0 h6)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c1839 h _x3 t h4 h6 h0 h1)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c1865 h _x5 _x3 h1 t h4 h6)
  have h11 : ¬ p 4 5 := fun t => c836 h h9 h7 h8 h3 t h5
  have h12 : ¬ p 4 6 := fun t => c928 h h9 h7 h2 t h3 h10
  exact c1989 h _x6 _x3 h1 h0 h11 h12
theorem c7638 (_x17 : ¬ p 2 6) (_x5 : ¬ p 0 5) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 7 := fun t => c7628 h t _x5 _x9 _x15 _x6 _x20
  have h2 : p 0 3 := Classical.byContradiction (fun t => c7637 h t _x5 _x9 _x15 _x6 _x20)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 1 2 := Classical.byContradiction (fun t => c531 h _x5 h3 t _x9 h1 h0)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h6 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c1883 h _x6 _x5 h0 h1 t _x17)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1835 h _x5 h3 _x17 t h1 h0)
  have h9 : ¬ p 4 5 := fun t => c2058 h h5 h4 _x15 t _x20 h8
  have h10 : ¬ p 0 4 := fun t => c226 h t h2 h8 h5 h4 _x15
  have h11 : p 2 7 := Classical.byContradiction (fun t => c1927 h _x6 h10 h9 h0 t _x17)
  have h12 : p 1 4 := Classical.byContradiction (fun t => c1263 h _x5 h10 t _x9 h1 h0)
  exact c2338 h h5 h12 h6 h11 h7 h8
theorem c7639 (_x21 : p 3 6) (_x18 : p 2 7) (_x23 : ¬ p 4 5) (_x5 : ¬ p 0 5) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7638 h t _x5 _x9 _x15 _x6 _x20)
  have h2 : ¬ p 3 7 := fun t => c7628 h t _x5 _x9 _x15 _x6 _x20
  have h3 : p 0 3 := Classical.byContradiction (fun t => c7637 h t _x5 _x9 _x15 _x6 _x20)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : p 1 2 := Classical.byContradiction (fun t => c531 h _x5 h4 t _x9 h2 h0)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h8 : ¬ p 0 7 := fun t => c1786 h t h3 _x21 h1 _x15 h7
  have h9 : ¬ p 0 4 := fun t => c226 h t h3 _x21 h6 h5 _x15
  have h10 : ¬ p 3 4 := fun t => c2302 h h6 h5 _x18 h7 t _x21
  have h11 : p 1 4 := Classical.byContradiction (fun t => c1293 h h8 _x5 _x23 t _x9 h2)
  have h12 : p 2 3 := Classical.byContradiction (fun t => c1643 h h9 h4 t h2 h0 _x23)
  have h13 : p 5 6 := Classical.byContradiction (fun t => c2039 h h8 _x6 t _x23 h10 h2)
  exact c2126 h h6 h11 _x15 h12 _x20 h13
theorem c7640 (_x18 : p 2 7) (_x23 : ¬ p 4 5) (_x5 : ¬ p 0 5) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c7637 h t _x5 _x9 _x15 _x6 _x20)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 3 7 := fun t => c7628 h t _x5 _x9 _x15 _x6 _x20
  have h4 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h5 : ¬ p 3 6 := fun t => c7639 h t _x18 _x23 _x5 _x9 _x15 _x6 _x20
  have h6 : p 2 5 := Classical.byContradiction (fun t => c1831 h _x6 h2 t h0 h3 h5)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c1999 h _x6 t _x23 h0 h3 h5)
  exact c1704 h h7 h1 _x20 h6 _x18 h4
theorem c7641 (_x23 : ¬ p 4 5) (_x5 : ¬ p 0 5) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c7638 h t _x5 _x9 _x15 _x6 _x20)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c7637 h t _x5 _x9 _x15 _x6 _x20)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 3 7 := fun t => c7628 h t _x5 _x9 _x15 _x6 _x20
  have h4 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h5 : ¬ p 2 7 := fun t => c7640 h t _x23 _x5 _x9 _x15 _x6 _x20
  have h6 : p 1 5 := Classical.byContradiction (fun t => c561 h _x5 h2 h5 h3 _x9 t)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c1669 h _x5 h2 h5 h3 t _x23)
  exact c2156 h h4 h6 _x20 h7 _x15 h0
theorem c7642 (_x5 : ¬ p 0 5) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h3 : ¬ p 3 7 := fun t => c7628 h t _x5 _x9 _x15 _x6 _x20
  have h4 : p 0 3 := Classical.byContradiction (fun t => c7637 h t _x5 _x9 _x15 _x6 _x20)
  have h5 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h6 : p 1 2 := Classical.byContradiction (fun t => c531 h _x5 h5 t _x9 h3 h0)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c7638 h t _x5 _x9 _x15 _x6 _x20)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c7641 h t _x5 _x9 _x15 _x6 _x20)
  have h9 : ¬ p 3 6 := fun t => c2058 h h1 h6 _x15 h8 _x20 t
  have h10 : p 2 5 := Classical.byContradiction (fun t => c1831 h _x6 h5 t h0 h3 h9)
  have h11 : p 1 7 := Classical.byContradiction (fun t => c1425 h _x6 _x5 h0 t _x9 h9)
  exact c2488 h h11 h1 h7 h10 h8 h2
theorem c7643 (_x21 : ¬ p 3 6) (_x13 : ¬ p 1 7) (_x7 : ¬ p 0 7) (_x26 : p 5 6) (_x17 : p 2 6) (_x2 : ¬ p 0 2) (_x23 : p 4 5) (_x22 : ¬ p 3 7) (_x12 : p 1 6) (_x25 : p 4 7) (_x9 : ¬ p 1 3) (_x6 : ¬ p 0 6) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c627 h _x6 _x2 t _x13 _x22 _x21)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c3185 h t _x23 _x6 _x7 _x17 _x2 _x21 _x9 _x25 _x26)
  exact c2442 h _x12 h0 h1 _x25 _x23 _x26
theorem c7644 (_x17 : p 2 6) (_x2 : ¬ p 0 2) (_x23 : p 4 5) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 5 := Classical.byContradiction (fun t => c7642 h t _x9 _x15 _x6 _x20)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h4 : ¬ p 0 1 := fun t => c710 h h1 t h2 _x17 _x15 _x23
  have h5 : p 5 6 := Classical.byContradiction (fun t => c1371 h _x6 h4 _x9 _x22 h0 t)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c503 h _x2 h4 _x9 _x22 h0 t)
  have h7 : ¬ p 0 7 := fun t => c1950 h t h1 h5 _x17 _x15 h3
  have h8 : ¬ p 1 7 := fun t => c2494 h t h2 h5 h6 _x15 h3
  have h9 : p 3 6 := Classical.byContradiction (fun t => c7643 h t h8 h7 h5 _x17 _x2 _x23 _x22 h2 h3 _x9 _x6)
  have h10 : ¬ p 0 4 := fun t => c1604 h h1 t _x15 _x17 h9 _x20
  have h11 : ¬ p 0 3 := fun t => c1590 h h1 t h9 _x17 _x15 _x23
  have h12 : ¬ p 1 4 := fun t => c7501 h h9 h2 _x23 t h11 h7 _x9 _x15 _x20
  have h13 : ¬ p 2 7 := fun t => c2632 h t _x17 h9 _x20 _x23 h3
  exact c321 h h10 _x2 h13 _x22 _x9 h12
theorem c7645 (_x3 : ¬ p 0 3) (_x17 : ¬ p 2 6) (_x2 : ¬ p 0 2) (_x23 : p 4 5) (_x22 : ¬ p 3 7) (_x12 : p 1 6) (_x25 : p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 5 := Classical.byContradiction (fun t => c1867 h _x6 _x3 _x22 h0 t _x17)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c1839 h _x3 _x2 _x17 t h0 _x22)
  have h3 : ¬ p 1 7 := fun t => c2494 h t _x12 h2 h1 _x15 _x25
  have h4 : p 1 2 := Classical.byContradiction (fun t => c657 h _x6 _x3 _x22 h3 t _x17)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c647 h _x6 _x3 _x9 h3 t _x17)
  exact c2442 h _x12 h4 h5 _x25 _x23 h2
theorem c7646 (_x16 : p 2 5) (_x2 : ¬ p 0 2) (_x23 : p 4 5) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h3 : ¬ p 2 6 := fun t => c7644 h t _x2 _x23 _x22 _x9 _x15 _x6 _x20
  have h4 : p 0 3 := Classical.byContradiction (fun t => c7645 h t h3 _x2 _x23 _x22 h2 h1 _x9 _x15 _x6)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c7642 h t _x9 _x15 _x6 _x20)
  have h6 : ¬ p 0 7 := fun t => c1702 h t h4 _x20 _x16 _x15 h1
  have h7 : p 1 2 := Classical.byContradiction (fun t => c665 h h6 _x6 h3 t _x9 _x22)
  have h8 : ¬ p 3 6 := fun t => c466 h h5 h4 t h2 h7 _x16
  have h9 : ¬ p 0 1 := fun t => c8 h h4 t h7 _x15 _x23 _x20
  have h10 : p 1 7 := Classical.byContradiction (fun t => c637 h h6 _x2 h3 h8 _x9 t)
  have h11 : p 5 6 := Classical.byContradiction (fun t => c1371 h _x6 h9 _x9 _x22 h0 t)
  exact c2494 h h10 h2 h11 _x16 _x15 h1
theorem c7647 (_x2 : ¬ p 0 2) (_x23 : p 4 5) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 5 := Classical.byContradiction (fun t => c7642 h t _x9 _x15 _x6 _x20)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h4 : ¬ p 2 6 := fun t => c7644 h t _x2 _x23 _x22 _x9 _x15 _x6 _x20
  have h5 : p 0 3 := Classical.byContradiction (fun t => c7645 h t h4 _x2 _x23 _x22 h2 h3 _x9 _x15 _x6)
  have h6 : ¬ p 2 5 := fun t => c7646 h t _x2 _x23 _x22 _x9 _x15 _x6 _x20
  have h7 : p 3 6 := Classical.byContradiction (fun t => c1831 h _x6 _x2 h6 h0 _x22 t)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c503 h _x2 t _x9 _x22 h0 h6)
  have h9 : ¬ p 1 4 := fun t => c1134 h h1 h5 h7 h2 t _x23
  have h10 : ¬ p 1 7 := fun t => c2560 h t h2 h7 _x20 _x23 h3
  have h11 : ¬ p 4 6 := fun t => c1100 h h5 h8 h2 t _x23 _x20
  exact c2457 h h10 h9 h11 h4 h6 h0
theorem c7648 (_x13 : ¬ p 1 7) (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x23 : p 4 5) (_x22 : ¬ p 3 7) (_x12 : p 1 6) (_x25 : p 4 7) (_x9 : ¬ p 1 3) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c1395 h _x6 _x3 _x9 _x13 h0 t)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c657 h _x6 _x3 _x22 _x13 t _x17)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c647 h _x6 _x3 _x9 _x13 t _x17)
  exact c2442 h _x12 h2 h3 _x25 _x23 h1
theorem c7649 (_x17 : ¬ p 2 6) (_x2 : p 0 2) (_x23 : p 4 5) (_x22 : ¬ p 3 7) (_x5 : p 0 5) (_x12 : p 1 6) (_x25 : p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : p 2 5 := Classical.byContradiction (fun t => c1867 h _x6 h1 _x22 h0 t _x17)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c7648 h t _x17 h1 _x23 _x22 _x12 _x25 _x9 _x6)
  have h4 : ¬ p 1 2 := fun t => c850 h _x5 _x2 t h3 _x25 _x23
  have h5 : ¬ p 5 6 := fun t => c2494 h h3 _x12 t h2 _x15 _x25
  exact c2367 h _x9 h4 _x17 h5 h0 _x22
theorem c7650 (_x23 : p 4 5) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 5 := Classical.byContradiction (fun t => c7642 h t _x9 _x15 _x6 _x20)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c7647 h t _x23 _x22 _x9 _x15 _x6 _x20)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c7649 h t h4 _x23 _x22 h1 h2 h3 _x9 _x15 _x6)
  have h6 : ¬ p 0 1 := fun t => c710 h h1 t h2 h5 _x15 _x23
  have h7 : ¬ p 1 4 := fun t => c750 h h1 h4 h5 h2 t _x23
  have h8 : p 5 6 := Classical.byContradiction (fun t => c1371 h _x6 h6 _x9 _x22 h0 t)
  have h9 : ¬ p 0 7 := fun t => c1950 h t h1 h8 h5 _x15 h3
  have h10 : p 4 6 := Classical.byContradiction (fun t => c1365 h h9 _x6 t h7 _x9 _x22)
  have h11 : ¬ p 1 5 := fun t => c740 h h1 h4 _x15 h10 h2 t
  have h12 : ¬ p 3 6 := fun t => c1534 h h1 h4 _x15 h10 t _x20
  exact c1375 h _x6 h6 h11 h0 _x22 h12
theorem c7651 (_x2 : p 0 2) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 5 := fun t => c7650 h t _x22 _x9 _x15 _x6 _x20
  have h2 : p 0 5 := Classical.byContradiction (fun t => c7642 h t _x9 _x15 _x6 _x20)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h5 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h6 : p 4 6 := Classical.byContradiction (fun t => c1989 h _x6 h5 _x22 h0 h1 t)
  have h7 : ¬ p 1 5 := fun t => c740 h h2 _x2 _x15 h6 h3 t
  have h8 : ¬ p 3 6 := fun t => c1534 h h2 _x2 _x15 h6 t _x20
  have h9 : p 0 1 := Classical.byContradiction (fun t => c1375 h _x6 t h7 h0 _x22 h8)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1433 h t _x6 h8 _x9 h7 h0)
  have h11 : ¬ p 2 7 := fun t => c928 h _x2 h9 h3 h6 h4 t
  have h12 : ¬ p 2 6 := fun t => c922 h h10 h9 h3 t _x15 h4
  exact c2387 h h7 _x9 h8 h12 h11 h0
theorem c7652 (_x1 : p 0 1) (_x16 : p 2 5) (_x21 : ¬ p 3 6) (_x23 : ¬ p 4 5) (_x5 : p 0 5) (_x12 : p 1 6) (_x25 : p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 6 := fun t => c714 h _x5 _x1 _x12 t _x15 _x16
  have h2 : ¬ p 1 7 := fun t => c834 h _x5 _x1 t _x25 _x15 _x16
  exact c2505 h h2 _x9 _x21 h1 _x23 h0
theorem c7653 (_x21 : ¬ p 3 6) (_x17 : ¬ p 2 6) (_x2 : ¬ p 0 2) (_x23 : ¬ p 4 5) (_x22 : ¬ p 3 7) (_x5 : p 0 5) (_x12 : p 1 6) (_x25 : p 4 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 5 := Classical.byContradiction (fun t => c1831 h _x6 _x2 t h0 _x22 _x21)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c1999 h _x6 t _x23 h0 _x22 _x21)
  have h3 : ¬ p 0 1 := fun t => c7652 h t h1 _x21 _x23 _x5 _x12 _x25 _x9 _x15
  have h4 : p 5 6 := Classical.byContradiction (fun t => c1371 h _x6 h3 _x9 _x22 h0 t)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c623 h _x2 h3 t _x22 _x21 _x17)
  exact c1482 h _x5 h2 _x25 h5 _x12 h4
theorem c7654 (_x1 : ¬ p 0 1) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c7651 h t _x22 _x9 _x15 _x6 _x20
  have h2 : ¬ p 4 5 := fun t => c7650 h t _x22 _x9 _x15 _x6 _x20
  have h3 : p 0 5 := Classical.byContradiction (fun t => c7642 h t _x9 _x15 _x6 _x20)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h5 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c1371 h _x6 _x1 _x9 _x22 h0 t)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c607 h _x6 _x1 _x9 _x22 t _x17)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c503 h h1 _x1 _x9 _x22 h0 t)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c1187 h t _x1 _x9 _x22 h0 h2)
  have h10 : ¬ p 1 7 := fun t => c1482 h h3 h9 h5 t h4 h6
  have h11 : ¬ p 1 2 := fun t => c768 h h3 h9 _x15 t h4 h6
  have h12 : ¬ p 0 3 := fun t => c1704 h h9 t _x20 h8 h7 h5
  exact c657 h _x6 h12 _x22 h10 h11 _x17
theorem c7655 (_x16 : p 2 5) (_x1 : p 0 1) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x23 : ¬ p 4 5) (_x22 : ¬ p 3 7) (_x5 : p 0 5) (_x12 : p 1 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 6 := fun t => c714 h _x5 _x1 _x12 t _x15 _x16
  have h2 : ¬ p 2 3 := fun t => c402 h _x5 _x1 _x12 _x21 t _x16
  exact c2589 h _x17 h2 _x22 h0 _x23 h1
theorem c7656 (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x2 : ¬ p 0 2) (_x23 : ¬ p 4 5) (_x22 : ¬ p 3 7) (_x5 : p 0 5) (_x25 : p 4 7) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2589 h _x17 t _x22 h0 _x23 _x24)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1905 h t _x2 _x17 _x24 _x23 h0)
  exact c1746 h h2 _x5 _x20 h1 _x15 _x25
theorem c7657 (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c7651 h t _x22 _x9 _x15 _x6 _x20
  have h2 : ¬ p 4 5 := fun t => c7650 h t _x22 _x9 _x15 _x6 _x20
  have h3 : p 0 5 := Classical.byContradiction (fun t => c7642 h t _x9 _x15 _x6 _x20)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h5 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c7653 h t _x17 h1 h2 _x22 h3 h4 h5 _x9 _x15 _x6)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c7654 h t _x17 _x22 _x9 _x15 _x6 _x20)
  have h8 : ¬ p 2 5 := fun t => c7655 h t h7 h6 _x17 h2 _x22 h3 h4 _x15
  have h9 : p 4 6 := Classical.byContradiction (fun t => c7656 h t _x17 h1 h2 _x22 h3 h5 _x15 _x20)
  have h10 : ¬ p 0 7 := fun t => c2014 h t h3 _x20 h6 h9 h5
  have h11 : p 1 2 := Classical.byContradiction (fun t => c665 h h10 _x6 _x17 t _x9 _x22)
  have h12 : p 0 3 := Classical.byContradiction (fun t => c1867 h _x6 t _x22 h0 h8 _x17)
  exact c128 h h12 h7 h11 _x15 h9 h6
theorem c7658 (_x1 : p 0 1) (_x7 : ¬ p 0 7) (_x24 : p 4 6) (_x17 : p 2 6) (_x2 : ¬ p 0 2) (_x23 : ¬ p 4 5) (_x5 : p 0 5) (_x12 : p 1 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 3 := fun t => c398 h _x5 _x1 _x12 _x17 t _x20
  have h2 : ¬ p 3 4 := fun t => c1098 h _x5 _x1 _x12 _x24 t _x20
  exact c1633 h _x7 _x2 h1 h2 _x23 h0
theorem c7659 (_x1 : ¬ p 0 1) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7657 h t _x22 _x9 _x15 _x6 _x20)
  have h2 : ¬ p 0 2 := fun t => c7651 h t _x22 _x9 _x15 _x6 _x20
  have h3 : ¬ p 4 5 := fun t => c7650 h t _x22 _x9 _x15 _x6 _x20
  have h4 : p 0 5 := Classical.byContradiction (fun t => c7642 h t _x9 _x15 _x6 _x20)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c1371 h _x6 _x1 _x9 _x22 h0 t)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c503 h h2 _x1 _x9 _x22 h0 t)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c1187 h t _x1 _x9 _x22 h0 h3)
  have h9 : ¬ p 0 3 := fun t => c1588 h h8 t _x20 h6 h1 _x15
  have h10 : ¬ p 1 4 := fun t => c764 h h4 h8 t h5 h1 h7
  exact c1195 h h9 _x1 h10 h3 h0 _x22
theorem c7660 (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 5 := Classical.byContradiction (fun t => c7642 h t _x9 _x15 _x6 _x20)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h4 : ¬ p 4 5 := fun t => c7650 h t _x22 _x9 _x15 _x6 _x20
  have h5 : ¬ p 0 2 := fun t => c7651 h t _x22 _x9 _x15 _x6 _x20
  have h6 : p 2 6 := Classical.byContradiction (fun t => c7657 h t _x22 _x9 _x15 _x6 _x20)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c7659 h t _x22 _x9 _x15 _x6 _x20)
  have h8 : ¬ p 0 7 := fun t => c922 h t h7 h2 h6 _x15 h3
  have h9 : ¬ p 2 3 := fun t => c398 h h1 h7 h2 h6 t _x20
  have h10 : p 1 5 := Classical.byContradiction (fun t => c541 h h8 h5 h9 _x9 t h0)
  have h11 : p 3 4 := Classical.byContradiction (fun t => c1633 h h8 h5 h9 t h4 h0)
  exact c2156 h h2 h10 _x20 h11 _x15 h6
theorem c7661 (_x7 : ¬ p 0 7) (_x17 : p 2 6) (_x23 : ¬ p 4 5) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c7660 h t _x9 _x15 _x6 _x20)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h3 : ¬ p 5 6 := fun t => c2608 h _x17 _x15 h2 h1 _x20 t
  have h4 : p 0 5 := Classical.byContradiction (fun t => c7642 h t _x9 _x15 _x6 _x20)
  have h5 : ¬ p 0 2 := fun t => c1654 h h4 t _x15 h2 h1 _x20
  have h6 : ¬ p 1 2 := fun t => c7626 h t _x7 h1 _x9 _x15 _x6 _x20
  have h7 : p 1 4 := Classical.byContradiction (fun t => c721 h _x6 h5 h6 t _x23 h3)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c1011 h _x6 h5 h6 t h0 h3)
  have h9 : ¬ p 0 1 := fun t => c1198 h h4 t h7 h2 h1 _x20
  have h10 : ¬ p 3 6 := fun t => c2326 h h8 h7 _x15 _x17 t h1
  exact c1369 h _x7 h9 _x9 h10 h3 h0
theorem c7662 (_x17 : p 2 6) (_x23 : ¬ p 4 5) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h1 : p 0 5 := Classical.byContradiction (fun t => c7642 h t _x9 _x15 _x6 _x20)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c7660 h t _x9 _x15 _x6 _x20)
  have h3 : ¬ p 0 2 := fun t => c1654 h h1 t _x15 h0 h2 _x20
  have h4 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h5 : ¬ p 5 6 := fun t => c2608 h _x17 _x15 h0 h2 _x20 t
  have h6 : p 0 7 := Classical.byContradiction (fun t => c7661 h t _x17 _x23 _x9 _x15 _x6 _x20)
  have h7 : ¬ p 2 3 := fun t => c1746 h h6 h1 _x20 t _x15 h0
  have h8 : ¬ p 0 1 := fun t => c922 h h6 t h4 _x17 _x15 h0
  have h9 : p 2 5 := Classical.byContradiction (fun t => c373 h _x6 h8 _x9 h7 t h5)
  have h10 : p 3 4 := Classical.byContradiction (fun t => c1513 h _x6 h3 h7 t _x23 h5)
  exact c1744 h h6 h1 h9 _x15 h10 h2
theorem c7663 (_x26 : ¬ p 5 6) (_x14 : ¬ p 2 3) (_x7 : p 0 7) (_x17 : ¬ p 2 6) (_x23 : ¬ p 4 5) (_x2 : ¬ p 0 2) (_x22 : p 3 7) (_x5 : p 0 5) (_x9 : ¬ p 1 3) (_x6 : ¬ p 0 6) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c421 h _x6 _x2 _x14 _x9 t _x26)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c2099 h t _x9 _x14 _x17 _x26 _x23)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c1513 h _x6 _x2 _x14 t _x23 _x26)
  exact c1288 h _x7 _x5 h0 h1 h2 _x22
theorem c7664 (_x7 : p 0 7) (_x23 : ¬ p 4 5) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 6 := fun t => c7662 h t _x23 _x9 _x15 _x6 _x20
  have h2 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c7642 h t _x9 _x15 _x6 _x20)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c7660 h t _x9 _x15 _x6 _x20)
  have h5 : ¬ p 0 2 := fun t => c1654 h h3 t _x15 h2 h4 _x20
  have h6 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h7 : ¬ p 2 3 := fun t => c1746 h _x7 h3 _x20 t _x15 h2
  have h8 : p 5 6 := Classical.byContradiction (fun t => c7663 h t h7 _x7 h1 _x23 h5 h4 h3 _x9 _x6)
  have h9 : ¬ p 1 4 := fun t => c2536 h h6 t h2 h4 _x20 h8
  have h10 : p 0 4 := Classical.byContradiction (fun t => c231 h _x6 t h9 _x9 h7 h1)
  have h11 : ¬ p 2 7 := fun t => c1724 h h3 h10 _x15 t h4 _x20
  have h12 : ¬ p 0 1 := fun t => c1382 h _x7 t h6 h8 _x20 h4
  exact c811 h h5 h12 h9 _x23 h0 h11
theorem c7665 (_x23 : ¬ p 4 5) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c7642 h t _x9 _x15 _x6 _x20)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c7660 h t _x9 _x15 _x6 _x20)
  have h4 : ¬ p 0 2 := fun t => c1654 h h2 t _x15 h1 h3 _x20
  have h5 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h6 : ¬ p 2 6 := fun t => c7662 h t _x23 _x9 _x15 _x6 _x20
  have h7 : ¬ p 0 7 := fun t => c7664 h t _x23 _x9 _x15 _x6 _x20
  have h8 : ¬ p 1 2 := fun t => c7626 h t h7 h3 _x9 _x15 _x6 _x20
  have h9 : p 4 6 := Classical.byContradiction (fun t => c1905 h h7 h4 h6 t _x23 h0)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c1049 h h7 _x6 h6 h8 t h0)
  exact c2544 h h5 h10 _x20 h3 h1 h9
theorem c7666 (_x7 : ¬ p 0 7) (_x17 : ¬ p 2 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 5 := Classical.byContradiction (fun t => c7665 h t _x9 _x15 _x6 _x20)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c7642 h t _x9 _x15 _x6 _x20)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c7660 h t _x9 _x15 _x6 _x20)
  have h5 : ¬ p 0 2 := fun t => c1654 h h3 t _x15 h2 h4 _x20
  have h6 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h7 : ¬ p 1 2 := fun t => c7626 h t _x7 h4 _x9 _x15 _x6 _x20
  have h8 : p 1 5 := Classical.byContradiction (fun t => c1049 h _x7 _x6 _x17 h7 t h0)
  have h9 : ¬ p 4 6 := fun t => c2544 h h6 h8 _x20 h4 h2 t
  have h10 : ¬ p 3 6 := fun t => c2548 h h6 h8 h1 h2 h4 t
  have h11 : p 3 4 := Classical.byContradiction (fun t => c169 h _x6 h5 h7 _x9 t h9)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c637 h _x7 h5 _x17 h10 _x9 t)
  have h13 : p 2 7 := Classical.byContradiction (fun t => c669 h _x7 _x6 h10 _x9 h7 t)
  exact c2276 h h12 h8 _x20 h11 _x15 h13
theorem c7667 (_x11 : p 1 5) (_x7 : p 0 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h1 : p 0 5 := Classical.byContradiction (fun t => c7642 h t _x9 _x15 _x6 _x20)
  have h2 : ¬ p 2 3 := fun t => c1746 h _x7 h1 _x20 t _x15 h0
  have h3 : p 3 7 := Classical.byContradiction (fun t => c7660 h t _x9 _x15 _x6 _x20)
  have h4 : ¬ p 0 2 := fun t => c1654 h h1 t _x15 h0 h3 _x20
  have h5 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h6 : ¬ p 1 2 := fun t => c2182 h _x11 t _x15 h0 h3 _x20
  have h7 : ¬ p 4 6 := fun t => c2544 h h5 _x11 _x20 h3 h0 t
  have h8 : p 3 4 := Classical.byContradiction (fun t => c169 h _x6 h4 h6 _x9 t h7)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c181 h _x6 h4 h2 _x9 t h7)
  exact c1288 h _x7 h1 _x11 h9 h8 h3
end A5.SixCert
