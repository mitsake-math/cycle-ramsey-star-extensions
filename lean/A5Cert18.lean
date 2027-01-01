import A5Cert17
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c3615 (_x17 : p 2 6) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x16 : p 2 5) (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c1596 h _x4 _x3 _x21 _x26 _x16 t
  have h1 : ¬ p 0 5 := fun t => c1612 h t _x4 _x19 _x21 _x17 _x16
  have h2 : p 3 7 := Classical.byContradiction (fun t => c3597 h _x16 t _x17 _x3 _x21 _x18 _x4 _x11 _x9 _x26)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c901 h _x7 h1 _x11 t h0 _x25)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c859 h h1 _x2 h0 _x25 t _x11)
  exact c2358 h h4 h3 _x16 _x26 _x21 h2
theorem c3616 (_x13 : p 1 7) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x15 : ¬ p 2 4) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3614 h t _x21 _x18 _x4 _x9 _x26 _x27)
  have h1 : ¬ p 0 2 := fun t => c3610 h t _x21 _x18 _x4 _x9 _x26 _x27
  have h2 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 0 1 := fun t => c1392 h h0 t _x13 _x27 _x26 _x21
  have h5 : ¬ p 1 4 := fun t => c2522 h _x13 t _x19 _x21 _x26 _x27
  have h6 : p 4 5 := Classical.byContradiction (fun t => c823 h h1 h4 h2 t h3 _x18)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c919 h t h4 h5 h3 _x18 _x17)
  have h8 : p 3 7 := Classical.byContradiction (fun t => c263 h h1 h4 _x9 t h3 _x15)
  exact c2000 h h7 _x4 h6 _x27 h8 _x21
theorem c3617 (_x22 : p 3 7) (_x23 : p 4 5) (_x13 : ¬ p 1 7) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x16 : p 2 5) (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x21 : p 3 6) (_x4 : p 0 4) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c1994 h t _x4 _x19 _x21 _x26 _x27
  have h1 : ¬ p 2 4 := fun t => c1596 h _x4 _x3 _x21 _x26 _x16 t
  have h2 : ¬ p 4 6 := fun t => c1992 h _x4 _x3 _x22 _x27 _x26 t
  have h3 : ¬ p 0 6 := fun t => c2000 h t _x4 _x23 _x27 _x22 _x21
  have h4 : p 1 4 := Classical.byContradiction (fun t => c949 h h0 _x2 _x17 h2 t _x13)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c983 h h0 h3 h2 h1 t _x13)
  exact c2074 h h4 h5 _x16 _x26 _x21 _x19
theorem c3618 (_x19 : p 3 4) (_x16 : p 2 5) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3614 h t _x21 _x18 _x4 _x9 _x26 _x27)
  have h1 : ¬ p 2 4 := fun t => c1596 h _x4 h0 _x21 _x26 _x16 t
  have h2 : ¬ p 0 2 := fun t => c3610 h t _x21 _x18 _x4 _x9 _x26 _x27
  have h3 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 0 7 := fun t => c1994 h t _x4 _x19 _x21 _x26 _x27
  have h6 : ¬ p 2 6 := fun t => c3615 h t h5 _x19 _x16 h0 h2 _x21 _x18 _x4 h3 _x9 h4 _x26
  have h7 : ¬ p 1 7 := fun t => c3616 h t h6 _x19 h1 _x21 _x18 _x4 _x9 _x26 _x27
  have h8 : p 4 5 := Classical.byContradiction (fun t => c857 h h5 h2 h1 t h3 h7)
  have h9 : ¬ p 3 7 := fun t => c3617 h t h8 h7 h6 _x19 _x16 h0 h2 _x21 _x4 _x26 _x27
  have h10 : p 0 1 := Classical.byContradiction (fun t => c263 h h2 t _x9 h9 h4 h1)
  have h11 : p 1 4 := Classical.byContradiction (fun t => c309 h h5 h2 h1 t _x9 h9)
  exact c1076 h h0 h10 h11 h8 _x26 _x21
theorem c3619 (_x16 : p 2 5) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c3614 h t _x21 _x18 _x4 _x9 _x26 _x27)
  have h1 : ¬ p 0 2 := fun t => c3610 h t _x21 _x18 _x4 _x9 _x26 _x27
  have h2 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 2 4 := fun t => c1596 h _x4 h0 _x21 _x26 _x16 t
  have h5 : ¬ p 3 4 := fun t => c3618 h t _x16 _x21 _x18 _x4 _x9 _x26 _x27
  have h6 : p 0 1 := Classical.byContradiction (fun t => c259 h h1 t _x9 h5 h3 _x18)
  have h7 : ¬ p 1 7 := fun t => c1392 h h0 h6 t _x27 _x26 _x21
  have h8 : p 0 7 := Classical.byContradiction (fun t => c313 h t h1 h4 h5 _x9 h7)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c2275 h h7 h2 t h5 h4 _x18)
  have h10 : ¬ p 2 6 := fun t => c1858 h h8 h0 _x21 t _x16 _x27
  have h11 : ¬ p 1 6 := fun t => c1378 h h8 h6 t _x21 h9 _x27
  exact c2311 h h11 _x9 h5 h3 _x18 h10
theorem c3620 (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : ¬ p 0 2 := fun t => c3610 h t _x21 _x18 _x4 _x9 _x26 _x27
  have h3 : p 0 3 := Classical.byContradiction (fun t => c3614 h t _x21 _x18 _x4 _x9 _x26 _x27)
  have h4 : ¬ p 2 5 := fun t => c3619 h t _x21 _x18 _x4 _x9 _x26 _x27
  have h5 : p 3 4 := Classical.byContradiction (fun t => c2227 h h0 _x9 t h1 _x18 h4)
  have h6 : ¬ p 0 7 := fun t => c1994 h t _x4 h5 _x21 _x26 _x27
  have h7 : p 3 7 := Classical.byContradiction (fun t => c549 h h6 h2 h4 h0 _x9 t)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c861 h h6 h2 h4 h0 t h1)
  have h9 : ¬ p 4 6 := fun t => c1992 h _x4 h3 h7 _x27 _x26 t
  have h10 : ¬ p 1 6 := fun t => c2524 h t h8 h5 h7 _x27 _x26
  exact c2471 h h10 h0 h4 _x18 h1 h9
theorem c3621 (_x16 : ¬ p 2 5) (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c3620 h t _x18 _x4 _x9 _x26 _x27
  have h1 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 0 6 := Classical.byContradiction (fun t => c429 h t _x2 _x16 h1 _x9 h0)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c2227 h h1 _x9 t h2 _x18 _x16)
  have h5 : ¬ p 3 7 := fun t => c1996 h h3 _x4 h4 t _x27 _x26
  have h6 : p 0 5 := Classical.byContradiction (fun t => c561 h t _x2 _x18 h5 _x9 h1)
  have h7 : p 2 4 := Classical.byContradiction (fun t => c2241 h h1 _x9 h5 h2 t _x16)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c549 h t _x2 _x16 h1 _x9 h5)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c2399 h t h1 _x16 _x18 h5 h0)
  have h10 : ¬ p 2 6 := fun t => c1576 h h6 _x3 h4 h7 t _x26
  have h11 : ¬ p 1 4 := fun t => c1466 h h8 _x4 t h9 _x26 _x27
  exact c2315 h h11 _x9 h0 h10 _x18 h2
theorem c3622 (_x7 : p 0 7) (_x19 : p 3 4) (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c3621 h t _x3 _x2 _x18 _x4 _x9 _x26 _x27)
  have h1 : ¬ p 3 6 := fun t => c3620 h t _x18 _x4 _x9 _x26 _x27
  have h2 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 4 6 := fun t => c1970 h _x7 _x3 _x19 t _x26 _x27
  have h5 : ¬ p 2 3 := fun t => c1726 h _x7 _x4 _x19 t h0 _x27
  have h6 : ¬ p 2 4 := fun t => c1694 h _x7 _x3 _x19 t h0 _x27
  have h7 : p 1 2 := Classical.byContradiction (fun t => c2303 h _x9 t _x18 h3 h4 h1)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c2217 h h2 _x9 h5 _x18 h3 t)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c143 h _x2 t _x9 h1 h4 h6)
  exact c12 h _x3 h9 h7 h0 h8 _x19
theorem c3623 (_x24 : ¬ p 4 6) (_x15 : ¬ p 2 4) (_x7 : ¬ p 0 7) (_x16 : p 2 5) (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c1297 h _x7 t _x9 _x21 _x24 _x25)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c1753 h _x7 _x2 t _x21 _x24 _x25)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c2317 h t _x9 _x21 _x24 _x15 _x18)
  exact c526 h _x3 h0 h2 _x27 _x16 h1
theorem c3624 (_x15 : ¬ p 2 4) (_x7 : ¬ p 0 7) (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c3621 h t _x3 _x2 _x18 _x4 _x9 _x26 _x27)
  have h1 : ¬ p 3 6 := fun t => c3620 h t _x18 _x4 _x9 _x26 _x27
  have h2 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 4 6 := Classical.byContradiction (fun t => c3623 h t _x15 _x7 h0 _x3 _x2 h1 _x18 _x9 h3 _x27)
  have h5 : ¬ p 3 7 := fun t => c1992 h _x4 _x3 t _x27 _x26 h4
  have h6 : p 0 5 := Classical.byContradiction (fun t => c561 h t _x2 _x18 h5 _x9 h2)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c309 h _x7 _x2 _x15 t _x9 h5)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1759 h t _x2 _x15 h3 h5 h1)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c263 h _x2 t _x9 h5 h3 _x15)
  have h10 : ¬ p 1 2 := fun t => c786 h h8 h6 h0 t h7 h4
  have h11 : ¬ p 3 5 := fun t => c1080 h _x3 h9 h7 h4 _x26 t
  exact c2181 h h2 h10 _x15 h3 h5 h11
theorem c3625 (_x19 : p 3 4) (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c3621 h t _x3 _x2 _x18 _x4 _x9 _x26 _x27)
  have h1 : ¬ p 3 6 := fun t => c3620 h t _x18 _x4 _x9 _x26 _x27
  have h2 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h3 : ¬ p 0 7 := fun t => c3622 h t _x19 _x3 _x2 _x18 _x4 _x9 _x26 _x27
  have h4 : p 2 4 := Classical.byContradiction (fun t => c3624 h t h3 _x3 _x2 _x18 _x4 _x9 _x26 _x27)
  have h5 : ¬ p 3 7 := fun t => c1716 h _x4 _x3 t _x27 h0 h4
  have h6 : ¬ p 0 6 := fun t => c1574 h t _x3 _x19 h4 h0 _x26
  have h7 : p 0 5 := Classical.byContradiction (fun t => c561 h t _x2 _x18 h5 _x9 h2)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c669 h h3 h6 h1 _x9 t _x18)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c643 h h6 _x2 _x18 h5 _x9 t)
  exact c768 h h7 _x4 h4 h8 h9 _x26
theorem c3626 (_x7 : ¬ p 0 7) (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c3620 h t _x18 _x4 _x9 _x26 _x27
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : ¬ p 3 4 := fun t => c3625 h t _x3 _x2 _x18 _x4 _x9 _x26 _x27
  have h3 : p 0 6 := Classical.byContradiction (fun t => c1773 h t _x2 _x18 h1 h2 h0)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c259 h _x2 t _x9 h2 h1 _x18)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c3621 h t _x3 _x2 _x18 _x4 _x9 _x26 _x27)
  have h6 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h7 : p 1 2 := Classical.byContradiction (fun t => c289 h _x7 _x2 t _x9 h2 h1)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1285 h _x7 t h6 _x9 h2 h1)
  have h9 : p 2 4 := Classical.byContradiction (fun t => c3624 h t _x7 _x3 _x2 _x18 _x4 _x9 _x26 _x27)
  have h10 : ¬ p 4 6 := fun t => c680 h _x4 h4 h7 h5 _x26 t
  have h11 : ¬ p 4 5 := fun t => c674 h h3 h4 h7 h9 t _x26
  have h12 : ¬ p 3 7 := fun t => c488 h _x3 h4 h7 h5 _x27 t
  have h13 : ¬ p 1 7 := fun t => c888 h h8 _x4 h9 h7 t _x27
  exact c2545 h h13 h6 h11 h10 h0 h12
theorem c3627 (_x15 : p 2 4) (_x7 : p 0 7) (_x1 : p 0 1) (_x19 : ¬ p 3 4) (_x16 : p 2 5) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 2 6 := fun t => c1922 h _x7 _x4 _x15 t _x26 _x27
  have h2 : ¬ p 1 6 := fun t => c718 h _x4 _x1 t _x26 _x16 _x15
  exact c2311 h h2 _x9 _x19 h0 _x18 h1
theorem c3628 (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x6 : p 0 6) (_x1 : p 0 1) (_x19 : ¬ p 3 4) (_x16 : p 2 5) (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c2311 h _x12 _x9 _x19 _x25 _x18 t)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c2347 h t _x12 _x21 _x19 _x15 _x18)
  exact c1006 h _x6 _x1 h1 _x27 _x16 h0
theorem c3629 (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c3620 h t _x18 _x4 _x9 _x26 _x27
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 2 5 := Classical.byContradiction (fun t => c3621 h t _x3 _x2 _x18 _x4 _x9 _x26 _x27)
  have h3 : ¬ p 3 4 := fun t => c3625 h t _x3 _x2 _x18 _x4 _x9 _x26 _x27
  have h4 : p 0 1 := Classical.byContradiction (fun t => c259 h _x2 t _x9 h3 h1 _x18)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c1773 h t _x2 _x18 h1 h3 h0)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c3626 h t _x3 _x2 _x18 _x4 _x9 _x26 _x27)
  have h7 : ¬ p 2 4 := fun t => c3627 h t h6 h4 h3 h2 _x18 _x4 _x9 _x26 _x27
  have h8 : p 1 6 := Classical.byContradiction (fun t => c3628 h t h7 h5 h4 h3 h2 h0 _x18 _x9 h1 _x27)
  have h9 : ¬ p 2 6 := fun t => c994 h h6 h4 h8 t h2 _x27
  have h10 : ¬ p 1 4 := fun t => c1466 h h6 _x4 t h8 _x26 _x27
  exact c2315 h h10 _x9 h0 h9 _x18 h1
theorem c3630 (_x7 : p 0 7) (_x19 : p 3 4) (_x16 : p 2 5) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : p 4 6 := Classical.byContradiction (fun t => c1775 h _x3 _x2 _x18 h0 t _x21)
  have h2 : ¬ p 2 3 := fun t => c1726 h _x7 _x4 _x19 t _x16 _x27
  have h3 : ¬ p 1 6 := fun t => c1466 h _x7 _x4 _x10 t _x26 _x27
  have h4 : ¬ p 2 6 := fun t => c1930 h _x7 _x4 h1 t _x16 _x27
  have h5 : p 0 5 := Classical.byContradiction (fun t => c459 h t _x3 h2 h4 h3 _x11)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c641 h _x3 _x2 _x18 t h3 _x21)
  exact c1496 h _x7 h5 _x26 h1 _x10 h6
theorem c3631 (_x12 : ¬ p 1 6) (_x7 : ¬ p 0 7) (_x16 : p 2 5) (_x24 : p 4 6) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x9 : ¬ p 1 3) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c645 h _x7 _x3 _x9 _x12 t _x18)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c641 h _x3 _x2 _x18 t _x12 _x21)
  exact c2458 h h1 _x10 _x24 h0 _x16 _x27
theorem c3632 (_x16 : p 2 5) (_x2 : ¬ p 0 2) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c3620 h t _x18 _x4 _x9 _x26 _x27
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : ¬ p 0 3 := fun t => c3629 h t _x2 _x18 _x4 _x9 _x26 _x27
  have h3 : p 4 6 := Classical.byContradiction (fun t => c1775 h h2 _x2 _x18 h1 t h0)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c323 h h2 _x2 _x18 h1 t _x9)
  have h5 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h6 : p 3 4 := Classical.byContradiction (fun t => c3613 h t _x16 h2 _x2 _x18 _x4 _x9 _x26 _x27)
  have h7 : ¬ p 0 7 := fun t => c3630 h t h6 _x16 h4 h2 _x2 h0 _x18 _x4 h5 _x26 _x27
  have h8 : p 1 6 := Classical.byContradiction (fun t => c3631 h t h7 _x16 h3 h4 h2 _x2 h0 _x18 _x9 _x27)
  have h9 : ¬ p 3 7 := fun t => c2524 h h8 h4 h6 t _x27 _x26
  have h10 : p 0 5 := Classical.byContradiction (fun t => c561 h t _x2 _x18 h9 _x9 h5)
  have h11 : ¬ p 2 6 := fun t => c764 h h10 _x4 h4 h8 t _x16
  have h12 : ¬ p 1 7 := fun t => c1476 h h10 _x4 h3 h8 t _x27
  exact c637 h h7 _x2 h11 h0 _x9 h12
theorem c3633 (_x2 : ¬ p 0 2) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c3620 h t _x18 _x4 _x9 _x26 _x27
  have h1 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : ¬ p 0 3 := fun t => c3629 h t _x2 _x18 _x4 _x9 _x26 _x27
  have h4 : p 1 4 := Classical.byContradiction (fun t => c323 h h3 _x2 _x18 h2 t _x9)
  have h5 : ¬ p 2 5 := fun t => c3632 h t _x2 _x18 _x4 _x9 _x26 _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c431 h h3 _x2 h5 h1 t h0)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c569 h t h3 _x9 h1 h5 _x18)
  exact c1466 h h7 _x4 h4 h6 _x26 _x27
theorem c3634 (_x10 : ¬ p 1 4) (_x19 : p 3 4) (_x16 : ¬ p 2 5) (_x2 : p 0 2) (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c2315 h _x10 _x9 _x21 t _x18 _x25)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2231 h _x10 _x9 t _x16 _x18 _x25)
  exact c1558 h _x4 _x2 h0 _x26 h1 _x19
theorem c3635 (_x16 : ¬ p 2 5) (_x3 : ¬ p 0 3) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c3633 h t _x18 _x4 _x9 _x26 _x27)
  have h1 : ¬ p 3 6 := fun t => c3620 h t _x18 _x4 _x9 _x26 _x27
  have h2 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 0 7 := Classical.byContradiction (fun t => c569 h t _x3 _x9 h2 _x16 _x18)
  have h5 : p 3 4 := Classical.byContradiction (fun t => c2227 h h2 _x9 t h3 _x18 _x16)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c3634 h t h5 _x16 h0 h1 _x18 _x4 _x9 h3 _x26)
  have h7 : ¬ p 1 6 := fun t => c1466 h h4 _x4 h6 t _x26 _x27
  have h8 : p 3 7 := Classical.byContradiction (fun t => c2399 h h7 h2 _x16 _x18 t h1)
  have h9 : p 4 6 := Classical.byContradiction (fun t => c2471 h h7 h2 _x16 _x18 h3 t)
  have h10 : ¬ p 2 6 := fun t => c1766 h h4 h0 t h9 h5 h8
  have h11 : ¬ p 1 2 := fun t => c294 h h4 h0 t h6 h5 h8
  have h12 : ¬ p 0 5 := fun t => c2024 h h4 t _x26 h9 h5 h8
  exact c467 h h12 _x3 h1 h10 h11 h2
theorem c3636 (_x10 : p 1 4) (_x12 : ¬ p 1 6) (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c3635 h t _x3 _x18 _x4 _x9 _x26 _x27)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c3633 h t _x18 _x4 _x9 _x26 _x27)
  have h2 : ¬ p 3 6 := fun t => c3620 h t _x18 _x4 _x9 _x26 _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 1 7 := fun t => c868 h _x4 h1 h0 _x27 t _x10
  have h5 : ¬ p 1 2 := fun t => c878 h _x7 _x4 _x10 t h0 _x27
  have h6 : p 4 6 := Classical.byContradiction (fun t => c2303 h _x9 h5 _x18 h3 t h2)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c2301 h _x12 h5 _x18 h3 t h2)
  have h8 : ¬ p 0 1 := fun t => c696 h h1 t _x10 h6 _x26 h0
  have h9 : ¬ p 2 4 := fun t => c1898 h _x7 h1 t h6 _x26 _x27
  have h10 : ¬ p 2 3 := fun t => c1726 h _x7 _x4 h7 t h0 _x27
  exact c285 h _x3 h8 h4 h3 h9 h10
theorem c3637 (_x12 : ¬ p 1 6) (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c3635 h t _x3 _x18 _x4 _x9 _x26 _x27)
  have h1 : ¬ p 3 6 := fun t => c3620 h t _x18 _x4 _x9 _x26 _x27
  have h2 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 1 4 := fun t => c3636 h t _x12 _x7 _x3 _x18 _x4 _x9 _x26 _x27
  have h5 : p 2 6 := Classical.byContradiction (fun t => c2315 h h4 _x9 h1 t _x18 h3)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c2337 h _x12 h4 h3 _x18 t h1)
  have h7 : ¬ p 4 6 := fun t => c1930 h _x7 _x4 t h5 h0 _x27
  have h8 : ¬ p 2 4 := fun t => c1922 h _x7 _x4 t h5 _x26 _x27
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1137 h t _x3 h1 h7 h4 h2)
  have h10 : p 3 7 := Classical.byContradiction (fun t => c2319 h _x12 _x9 t _x18 h8 h7)
  exact c1878 h _x7 h9 _x26 h5 h6 h10
theorem c3638 (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c3635 h t _x3 _x18 _x4 _x9 _x26 _x27)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c3633 h t _x18 _x4 _x9 _x26 _x27)
  have h2 : ¬ p 3 6 := fun t => c3620 h t _x18 _x4 _x9 _x26 _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c3637 h t _x7 _x3 _x18 _x4 _x9 _x26 _x27)
  have h5 : ¬ p 1 4 := fun t => c748 h _x4 h1 h0 _x26 h4 t
  have h6 : ¬ p 1 2 := fun t => c1010 h _x7 h1 t h4 _x26 _x27
  have h7 : p 2 6 := Classical.byContradiction (fun t => c2315 h h5 _x9 h2 t _x18 h3)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c2303 h _x9 h6 _x18 h3 t h2)
  exact c1930 h _x7 _x4 h8 h7 h0 _x27
theorem c3639 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c3638 h t _x3 _x18 _x4 _x9 _x26 _x27
  have h1 : p 2 5 := Classical.byContradiction (fun t => c3635 h t _x3 _x18 _x4 _x9 _x26 _x27)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c3633 h t _x18 _x4 _x9 _x26 _x27)
  have h3 : ¬ p 3 6 := fun t => c3620 h t _x18 _x4 _x9 _x26 _x27
  have h4 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h5 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h6 : p 3 4 := Classical.byContradiction (fun t => c1285 h h0 _x5 h4 _x9 t h5)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c591 h h0 _x5 h4 _x9 t _x18)
  have h8 : ¬ p 3 7 := fun t => c1666 h _x4 h2 h1 _x27 t h6
  have h9 : ¬ p 0 6 := fun t => c1606 h t _x4 h6 h7 h1 _x26
  have h10 : p 1 7 := Classical.byContradiction (fun t => c1415 h h9 _x5 h4 t h8 h3)
  have h11 : p 1 4 := Classical.byContradiction (fun t => c1257 h _x5 _x3 h8 h5 t h4)
  exact c868 h _x4 h2 h1 _x27 h10 h11
theorem c3640 (_x14 : p 2 3) (_x13 : p 1 7) (_x11 : p 1 5) (_x10 : p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c472 h _x6 _x5 _x11 _x9 _x14 t
  have h1 : ¬ p 5 7 := fun t => c544 h _x5 _x2 _x14 _x9 _x13 t
  have h2 : ¬ p 5 6 := fun t => c422 h _x6 _x2 _x14 _x9 _x11 t
  have h3 : ¬ p 2 4 := fun t => c356 h _x7 _x4 t _x14 _x9 _x13
  have h4 : ¬ p 3 4 := fun t => c66 h _x5 _x2 _x14 t _x10 _x11
  have h5 : ¬ p 3 7 := fun t => c308 h _x4 _x2 _x14 t _x13 _x10
  exact c2595 h h0 h3 h4 h5 h1 h2
theorem c3641 (_x15 : ¬ p 2 4) (_x27 : ¬ p 5 7) (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x14 : ¬ p 2 3) (_x10 : p 1 4) (_x9 : p 1 3) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c2591 h _x15 _x14 _x22 _x27 _x26 t)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c2595 h t _x15 _x19 _x22 _x27 _x26)
  exact c204 h _x3 _x2 h1 h0 _x10 _x9
theorem c3642 (_x15 : p 2 4) (_x26 : ¬ p 5 6) (_x19 : ¬ p 3 4) (_x13 : p 1 7) (_x11 : p 1 5) (_x10 : p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 5 := fun t => c92 h _x4 _x3 _x9 _x11 t _x15
  have h1 : ¬ p 2 7 := fun t => c904 h _x7 _x5 _x11 _x10 _x15 t
  have h2 : ¬ p 3 6 := fun t => c190 h _x6 _x2 _x15 _x10 _x9 t
  have h3 : ¬ p 4 7 := fun t => c316 h _x3 _x2 _x15 t _x13 _x9
  exact c2621 h h1 h0 _x26 h2 _x19 h3
theorem c3643 (_x27 : p 5 7) (_x13 : p 1 7) (_x11 : p 1 5) (_x10 : p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 6 := fun t => c1498 h _x6 _x5 _x27 _x13 _x10 t
  have h1 : ¬ p 4 7 := fun t => c1232 h _x4 _x3 _x9 _x11 _x27 t
  have h2 : ¬ p 2 7 := fun t => c564 h _x3 _x2 t _x27 _x11 _x9
  have h3 : ¬ p 3 6 := fun t => c1426 h _x6 _x5 _x27 _x13 _x9 t
  have h4 : ¬ p 3 5 := fun t => c1262 h _x7 _x4 _x10 _x9 t _x27
  have h5 : ¬ p 2 5 := fun t => c556 h _x3 _x2 t _x27 _x13 _x9
  exact c2613 h h2 h5 h4 h3 h0 h1
theorem c3644 (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x13 : p 1 7) (_x11 : p 1 5) (_x10 : p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c3643 h t _x13 _x11 _x10 _x9 _x7 _x6 _x5 _x4 _x3 _x2
  have h1 : ¬ p 2 3 := fun t => c3640 h t _x13 _x11 _x10 _x9 _x7 _x6 _x5 _x4 _x2
  have h2 : ¬ p 2 4 := fun t => c3642 h t _x26 _x19 _x13 _x11 _x10 _x9 _x7 _x6 _x5 _x4 _x3 _x2
  exact c3641 h h2 h0 _x26 _x22 _x19 h1 _x10 _x9 _x3 _x2
theorem c3645 (_x26 : p 5 6) (_x13 : p 1 7) (_x11 : p 1 5) (_x10 : p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 5 := fun t => c1440 h _x7 _x6 _x26 t _x9 _x13
  have h1 : ¬ p 3 6 := fun t => c1144 h _x5 _x4 _x10 _x9 t _x26
  have h2 : ¬ p 4 5 := fun t => c1106 h _x6 _x3 _x9 _x10 t _x26
  have h3 : ¬ p 2 6 := fun t => c1022 h _x7 _x2 t _x26 _x11 _x13
  have h4 : ¬ p 4 7 := fun t => c1510 h _x7 _x6 _x26 _x11 _x10 t
  have h5 : ¬ p 2 7 := fun t => c1024 h _x6 _x2 t _x13 _x11 _x26
  exact c2631 h h5 h3 h1 h0 h2 h4
theorem c3646 (_x19 : ¬ p 3 4) (_x13 : p 1 7) (_x11 : p 1 5) (_x10 : p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c3645 h t _x13 _x11 _x10 _x9 _x7 _x6 _x5 _x4 _x3 _x2
  have h1 : ¬ p 5 7 := fun t => c3643 h t _x13 _x11 _x10 _x9 _x7 _x6 _x5 _x4 _x3 _x2
  have h2 : ¬ p 2 3 := fun t => c3640 h t _x13 _x11 _x10 _x9 _x7 _x6 _x5 _x4 _x2
  have h3 : ¬ p 2 4 := fun t => c3642 h t h0 _x19 _x13 _x11 _x10 _x9 _x7 _x6 _x5 _x4 _x3 _x2
  have h4 : p 3 7 := Classical.byContradiction (fun t => c3644 h h0 t _x19 _x13 _x11 _x10 _x9 _x7 _x6 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 4 7 := fun t => c1258 h _x5 _x3 h4 t _x10 _x11
  have h6 : ¬ p 3 6 := fun t => c1344 h _x6 _x4 _x10 _x13 h4 t
  exact c2583 h h3 h2 h6 h0 h1 h5
theorem c3647 (_x13 : p 1 7) (_x11 : p 1 5) (_x2 : p 0 2) (_x10 : p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c3646 h t _x13 _x11 _x10 _x9 _x7 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 4 5 := fun t => c1296 h _x7 _x5 t h0 _x9 _x13
  have h2 : ¬ p 2 5 := fun t => c78 h _x4 _x2 t _x11 _x9 h0
  have h3 : ¬ p 2 7 := fun t => c320 h _x3 _x2 t _x13 _x10 h0
  have h4 : ¬ p 4 6 := fun t => c1368 h _x7 _x6 t h0 _x9 _x13
  have h5 : ¬ p 3 6 := fun t => c1168 h _x6 _x5 _x11 _x10 h0 t
  have h6 : ¬ p 3 7 := fun t => c1288 h _x7 _x5 _x11 _x10 h0 t
  exact c2617 h h3 h2 h1 h4 h5 h6
theorem c3648 (_x15 : p 2 4) (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x11 : p 1 5) (_x10 : p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c210 h _x6 _x3 _x9 _x10 _x15 t
  have h1 : ¬ p 2 7 := fun t => c904 h _x7 _x5 _x11 _x10 _x15 t
  have h2 : ¬ p 4 5 := fun t => c76 h _x3 _x2 _x15 t _x11 _x9
  exact c2639 h h1 h0 _x26 h2 _x19 _x22
theorem c3649 (_x14 : ¬ p 2 3) (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x11 : p 1 5) (_x10 : p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c3641 h _x15 t _x26 _x22 _x19 _x14 _x10 _x9 _x3 _x2)
  have h1 : ¬ p 4 7 := fun t => c1232 h _x4 _x3 _x9 _x11 h0 t
  have h2 : ¬ p 2 7 := fun t => c564 h _x3 _x2 t h0 _x11 _x9
  have h3 : ¬ p 3 5 := fun t => c1262 h _x7 _x4 _x10 _x9 t h0
  have h4 : ¬ p 4 6 := fun t => c1506 h _x7 _x6 t _x10 _x11 h0
  exact c2573 h h2 _x14 h3 _x26 h4 h1
theorem c3650 (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x11 : p 1 5) (_x10 : p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 4 := fun t => c3648 h t _x26 _x22 _x19 _x11 _x10 _x9 _x7 _x6 _x5 _x3 _x2
  have h1 : p 2 3 := Classical.byContradiction (fun t => c3649 h t h0 _x26 _x22 _x19 _x11 _x10 _x9 _x7 _x6 _x4 _x3 _x2)
  have h2 : ¬ p 2 6 := fun t => c472 h _x6 _x5 _x11 _x9 h1 t
  have h3 : ¬ p 5 7 := fun t => c542 h _x7 _x2 h1 _x9 _x11 t
  exact c2595 h h2 h0 _x19 _x22 h3 _x26
theorem c3651 (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x11 : p 1 5) (_x10 : p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c3647 h t _x11 _x2 _x10 _x9 _x7 _x6 _x5 _x4 _x3
  have h1 : p 5 6 := Classical.byContradiction (fun t => c3650 h t _x22 _x19 _x11 _x10 _x9 _x7 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 4 6 := fun t => c1112 h _x4 _x3 _x9 _x11 h1 t
  have h3 : ¬ p 4 5 := fun t => c1106 h _x6 _x3 _x9 _x10 t h1
  have h4 : ¬ p 2 6 := fun t => c444 h _x3 _x2 t h1 _x11 _x9
  have h5 : ¬ p 2 3 := fun t => c422 h _x6 _x2 t _x9 _x11 h1
  have h6 : ¬ p 2 4 := fun t => c734 h _x6 _x2 t _x10 _x11 h1
  have h7 : p 1 6 := Classical.byContradiction (fun t => c2349 h h0 t h2 h6 h5 _x22)
  have h8 : p 5 7 := Classical.byContradiction (fun t => c2589 h h4 h5 _x22 t h3 h2)
  exact c1394 h _x7 _x3 _x9 h7 h1 h8
theorem c3652 (_x19 : ¬ p 3 4) (_x11 : p 1 5) (_x10 : p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c3647 h t _x11 _x2 _x10 _x9 _x7 _x6 _x5 _x4 _x3
  have h1 : p 3 7 := Classical.byContradiction (fun t => c3651 h t _x19 _x11 _x10 _x9 _x7 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 7 := fun t => c1260 h _x4 _x3 h1 t _x11 _x10
  have h3 : ¬ p 2 7 := fun t => c562 h _x5 _x2 t h1 _x9 _x11
  have h4 : ¬ p 2 4 := fun t => c310 h _x7 _x2 t _x10 _x9 h1
  have h5 : ¬ p 4 6 := fun t => c1366 h _x7 _x6 t _x10 _x9 h1
  have h6 : ¬ p 3 5 := fun t => c1266 h _x7 _x4 _x10 _x11 t h1
  have h7 : p 1 2 := Classical.byContradiction (fun t => c2173 h h0 t h4 _x19 h6 h2)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c2633 h h3 t h5 _x19 h6 h2)
  exact c666 h _x7 _x6 h8 h7 _x9 h1
theorem c3653 (_x11 : p 1 5) (_x10 : p 1 4) (_x2 : p 0 2) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c3652 h t _x11 _x10 _x9 _x7 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 5 7 := fun t => c1270 h _x7 _x4 h0 _x9 _x11 t
  have h2 : ¬ p 2 4 := fun t => c74 h _x5 _x2 t h0 _x9 _x11
  have h3 : ¬ p 5 6 := fun t => c1118 h _x6 _x3 h0 _x10 _x11 t
  have h4 : ¬ p 4 6 := fun t => c1166 h _x6 _x5 _x11 _x9 h0 t
  have h5 : ¬ p 2 3 := fun t => c66 h _x5 _x2 t h0 _x10 _x11
  have h6 : ¬ p 3 7 := fun t => c1288 h _x7 _x5 _x11 _x10 h0 t
  exact c2591 h h2 h5 h6 h1 h3 h4
theorem c3654 (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x27 : ¬ p 5 7) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x10 : p 1 4) (_x9 : p 1 3) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c3641 h _x15 _x27 _x26 _x22 _x19 t _x10 _x9 _x3 _x2)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c2595 h t _x15 _x19 _x22 _x27 _x26)
  exact c232 h _x6 _x4 _x10 _x9 h0 h1
theorem c3655 (_x15 : p 2 4) (_x27 : ¬ p 5 7) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x11 : ¬ p 1 5) (_x10 : p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c210 h _x6 _x3 _x9 _x10 _x15 t
  have h1 : ¬ p 3 6 := fun t => c190 h _x6 _x2 _x15 _x10 _x9 t
  have h2 : ¬ p 3 5 := fun t => c70 h _x5 _x2 _x15 _x10 _x9 t
  have h3 : ¬ p 2 7 := fun t => c330 h _x7 _x3 _x9 _x10 _x15 t
  have h4 : p 1 2 := Classical.byContradiction (fun t => c2363 h _x11 t h0 h1 _x22 _x27)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c2633 h h3 h0 t _x19 h2 _x27)
  exact c206 h _x6 _x3 _x9 h4 _x15 h5
theorem c3656 (_x27 : ¬ p 5 7) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x10 : p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 5 := fun t => c3653 h t _x10 _x2 _x9 _x7 _x6 _x5 _x4 _x3
  have h1 : ¬ p 2 4 := fun t => c3655 h t _x27 _x22 _x19 h0 _x10 _x9 _x7 _x6 _x5 _x3 _x2
  have h2 : p 1 2 := Classical.byContradiction (fun t => c2175 h h0 t h1 _x19 _x22 _x27)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c3654 h h1 t _x27 _x22 _x19 _x10 _x9 _x6 _x4 _x3 _x2)
  have h4 : ¬ p 3 6 := fun t => c412 h _x5 _x2 h2 _x9 t h3
  have h5 : ¬ p 2 6 := fun t => c448 h _x5 _x3 _x9 h2 t h3
  have h6 : ¬ p 4 5 := fun t => c722 h _x6 _x2 h2 _x10 t h3
  exact c2599 h h5 h1 h6 _x27 _x22 h4
theorem c3657 (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x20 : ¬ p 3 5) (_x23 : ¬ p 4 5) (_x27 : p 5 7) (_x22 : ¬ p 3 7) (_x11 : ¬ p 1 5) (_x10 : p 1 4) (_x9 : p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 4 7 := fun t => c1228 h _x5 _x3 _x9 _x10 t _x27
  have h1 : p 2 6 := Classical.byContradiction (fun t => c2607 h t _x15 h0 _x22 _x20 _x26)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c2181 h _x11 t _x15 h0 _x22 _x20)
  have h3 : ¬ p 3 6 := fun t => c228 h _x4 _x3 t h1 h2 _x10
  have h4 : ¬ p 2 7 := fun t => c568 h _x5 _x3 _x9 h2 t _x27
  exact c2597 h h4 _x15 _x23 _x26 h3 _x22
theorem c3658 (_x26 : ¬ p 5 6) (_x27 : p 5 7) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x11 : ¬ p 1 5) (_x10 : p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 3 5 := fun t => c1262 h _x7 _x4 _x10 _x9 t _x27
  have h1 : ¬ p 4 5 := fun t => c1226 h _x7 _x3 _x9 _x10 t _x27
  have h2 : ¬ p 4 7 := fun t => c1228 h _x5 _x3 _x9 _x10 t _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c3657 h t _x26 h0 h1 _x27 _x22 _x11 _x10 _x9 _x5 _x4 _x3)
  have h4 : ¬ p 2 6 := fun t => c210 h _x6 _x3 _x9 _x10 h3 t
  have h5 : ¬ p 2 7 := fun t => c330 h _x7 _x3 _x9 _x10 h3 t
  exact c2637 h h5 h4 _x26 h0 _x19 h2
theorem c3659 (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x10 : p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 5 := fun t => c3653 h t _x10 _x2 _x9 _x7 _x6 _x5 _x4 _x3
  have h1 : p 5 7 := Classical.byContradiction (fun t => c3656 h t _x22 _x19 _x10 _x9 _x7 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 4 5 := fun t => c1226 h _x7 _x3 _x9 _x10 t h1
  have h3 : p 5 6 := Classical.byContradiction (fun t => c3658 h t h1 _x22 _x19 h0 _x10 _x9 _x7 _x6 _x5 _x4 _x3)
  have h4 : ¬ p 3 6 := fun t => c1144 h _x5 _x4 _x10 _x9 t h3
  have h5 : ¬ p 4 6 := fun t => c1108 h _x5 _x3 _x9 _x10 t h3
  have h6 : ¬ p 1 7 := fun t => c1396 h _x6 _x3 _x9 t h1 h3
  exact c2545 h h6 h0 h2 h5 h4 _x22
theorem c3660 (_x19 : ¬ p 3 4) (_x10 : p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 5 := fun t => c3653 h t _x10 _x2 _x9 _x7 _x6 _x5 _x4 _x3
  have h1 : p 3 7 := Classical.byContradiction (fun t => c3659 h t _x19 _x10 _x9 _x7 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 2 4 := fun t => c310 h _x7 _x2 t _x10 _x9 h1
  have h3 : ¬ p 4 6 := fun t => c1366 h _x7 _x6 t _x10 _x9 h1
  have h4 : ¬ p 2 7 := fun t => c322 h _x4 _x2 t h1 _x9 _x10
  have h5 : ¬ p 5 7 := fun t => c1264 h _x5 _x4 _x10 _x9 h1 t
  have h6 : p 1 6 := Classical.byContradiction (fun t => c2481 h t h0 h5 h4 h2 h3)
  have h7 : ¬ p 3 6 := fun t => c1342 h _x7 _x4 _x10 h6 t h1
  have h8 : ¬ p 5 6 := fun t => c1422 h _x7 _x5 t h6 _x9 h1
  exact c2593 h h4 h2 _x19 h7 h8 h5
theorem c3661 (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : ¬ p 4 5) (_x27 : p 5 7) (_x19 : p 3 4) (_x10 : p 1 4) (_x9 : p 1 3) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 7 := fun t => c1228 h _x5 _x3 _x9 _x10 t _x27
  have h1 : ¬ p 2 6 := fun t => c210 h _x6 _x3 _x9 _x10 _x15 t
  have h2 : ¬ p 2 7 := fun t => c1696 h _x5 _x3 _x19 _x15 t _x27
  have h3 : ¬ p 3 6 := fun t => c190 h _x6 _x2 _x15 _x10 _x9 t
  exact c2631 h h2 h1 h3 _x20 _x23 h0
theorem c3662 (_x27 : p 5 7) (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c3660 h t _x10 _x9 _x7 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 1 5 := fun t => c3653 h t _x10 _x2 _x9 _x7 _x6 _x5 _x4 _x3
  have h2 : ¬ p 1 7 := fun t => c1272 h _x5 _x4 h0 _x9 t _x27
  have h3 : ¬ p 4 7 := fun t => c1228 h _x5 _x3 _x9 _x10 t _x27
  have h4 : ¬ p 4 5 := fun t => c1226 h _x7 _x3 _x9 _x10 t _x27
  have h5 : ¬ p 3 5 := fun t => c1262 h _x7 _x4 _x10 _x9 t _x27
  have h6 : ¬ p 2 4 := fun t => c3661 h t h5 h4 _x27 h0 _x10 _x9 _x6 _x5 _x3 _x2
  have h7 : p 2 3 := Classical.byContradiction (fun t => c2273 h h2 h1 h5 t h6 h3)
  have h8 : p 5 6 := Classical.byContradiction (fun t => c3657 h h6 t h5 h4 _x27 _x22 h1 _x10 _x9 _x5 _x4 _x3)
  have h9 : ¬ p 4 6 := fun t => c182 h _x6 _x2 h7 _x9 _x10 t
  have h10 : ¬ p 3 6 := fun t => c1826 h _x7 _x2 h7 t h8 _x27
  exact c2541 h h2 h1 h5 h10 h9 h3
theorem c3663 (_x17 : p 2 6) (_x26 : ¬ p 5 6) (_x27 : ¬ p 5 7) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x10 : p 1 4) (_x9 : p 1 3) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 2 := fun t => c238 h _x6 _x4 _x19 _x9 t _x17
  have h1 : ¬ p 1 6 := fun t => c200 h _x3 _x2 _x17 t _x10 _x19
  have h2 : ¬ p 2 3 := fun t => c232 h _x6 _x4 _x10 _x9 t _x17
  exact c2355 h h1 h0 h2 _x22 _x27 _x26
theorem c3664 (_x21 : ¬ p 3 6) (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x11 : ¬ p 1 5) (_x9 : p 1 3) (_x5 : p 0 5) (_x2 : p 0 2) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c2599 h _x17 _x15 t _x27 _x22 _x21)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c2363 h _x11 t _x17 _x21 _x22 _x27)
  exact c50 h _x5 _x2 h1 _x9 _x19 h0
theorem c3665 (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x26 : ¬ p 5 6) (_x19 : p 3 4) (_x10 : p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 2 := fun t => c174 h _x6 _x2 t _x10 _x19 _x21
  have h1 : ¬ p 1 7 := fun t => c1364 h _x7 _x6 _x21 _x19 _x10 t
  have h2 : ¬ p 4 7 := fun t => c1362 h _x7 _x6 _x21 _x9 _x10 t
  have h3 : ¬ p 4 5 := fun t => c1174 h _x6 _x5 t _x10 _x9 _x21
  exact c2437 h h1 h0 _x17 _x26 h3 h2
theorem c3666 (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c3662 h t _x22 _x10 _x9 _x7 _x6 _x5 _x4 _x3 _x2
  have h1 : p 3 4 := Classical.byContradiction (fun t => c3660 h t _x10 _x9 _x7 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 1 5 := fun t => c3653 h t _x10 _x2 _x9 _x7 _x6 _x5 _x4 _x3
  have h3 : ¬ p 2 6 := fun t => c3663 h t _x26 h0 _x22 h1 _x10 _x9 _x6 _x4 _x3 _x2
  have h4 : ¬ p 3 6 := fun t => c3665 h t h3 _x26 h1 _x10 _x9 _x7 _x6 _x5 _x2
  have h5 : p 1 2 := Classical.byContradiction (fun t => c2363 h h2 t h3 h4 _x22 h0)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c3664 h h4 t h3 h0 _x22 h1 h2 _x9 _x5 _x2)
  have h7 : ¬ p 4 6 := fun t => c206 h _x6 _x3 _x9 h5 h6 t
  have h8 : ¬ p 3 5 := fun t => c114 h _x5 _x4 h6 h5 _x9 t
  have h9 : ¬ p 4 7 := fun t => c326 h _x7 _x3 _x9 h5 h6 t
  have h10 : ¬ p 1 7 := fun t => c314 h _x7 _x2 h6 h1 _x9 t
  exact c2541 h h10 h2 h8 h4 h7 h9
theorem c3667 (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c3660 h t _x10 _x9 _x7 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 1 5 := fun t => c3653 h t _x10 _x2 _x9 _x7 _x6 _x5 _x4 _x3
  have h2 : p 5 6 := Classical.byContradiction (fun t => c3666 h t _x22 _x10 _x9 _x7 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 3 6 := fun t => c1144 h _x5 _x4 _x10 _x9 t h2
  have h4 : ¬ p 4 5 := fun t => c1106 h _x6 _x3 _x9 _x10 t h2
  have h5 : ¬ p 3 5 := fun t => c1142 h _x6 _x4 _x10 _x9 t h2
  have h6 : ¬ p 4 6 := fun t => c1108 h _x5 _x3 _x9 _x10 t h2
  have h7 : ¬ p 1 6 := fun t => c1152 h _x5 _x4 h0 _x9 t h2
  have h8 : p 1 7 := Classical.byContradiction (fun t => c2545 h t h1 h4 h6 h3 _x22)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c2547 h h7 h1 h4 t _x22 h3)
  have h10 : ¬ p 2 4 := fun t => c314 h _x7 _x2 t h0 _x9 h8
  have h11 : ¬ p 1 2 := fun t => c300 h _x3 _x2 t h8 h9 h0
  exact c2057 h h7 h11 h10 h4 h5 h3
theorem c3668 (_x10 : p 1 4) (_x9 : p 1 3) (_x2 : p 0 2) (_x3 : p 0 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) : False := by
  have h0 : ¬ p 1 5 := fun t => c3653 h t _x10 _x2 _x9 _x7 _x6 _x5 _x4 _x3
  have h1 : p 3 4 := Classical.byContradiction (fun t => c3660 h t _x10 _x9 _x7 _x6 _x5 _x4 _x3 _x2)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c3667 h t _x10 _x9 _x7 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 2 4 := fun t => c310 h _x7 _x2 t _x10 _x9 h2
  have h4 : ¬ p 4 6 := fun t => c1366 h _x7 _x6 t _x10 _x9 h2
  have h5 : ¬ p 2 7 := fun t => c322 h _x4 _x2 t h2 _x9 _x10
  have h6 : ¬ p 1 6 := fun t => c1360 h _x7 _x6 t _x10 h1 h2
  have h7 : ¬ p 5 7 := fun t => c1264 h _x5 _x4 _x10 _x9 h2 t
  exact c2481 h h6 h0 h7 h5 h3 h4
theorem c3669 (_x21 : ¬ p 3 6) (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x27 : p 5 7) (_x11 : ¬ p 1 5) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c2055 h _x11 t _x15 _x19 _x21 _x26)
  have h1 : p 4 7 := Classical.byContradiction (fun t => c2537 h _x11 _x10 t _x22 _x21 _x26)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c2127 h _x11 _x10 _x15 t _x21 _x26)
  have h3 : ¬ p 2 5 := fun t => c566 h _x7 _x3 _x9 h0 t _x27
  have h4 : ¬ p 1 7 := fun t => c336 h _x4 _x3 h2 h0 t h1
  exact c2271 h h4 _x11 h3 _x15 _x19 _x22
theorem c3670 (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x27 : p 5 7) (_x11 : ¬ p 1 5) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c3668 h t _x9 _x2 _x3 _x7 _x6 _x5 _x4
  have h1 : p 3 6 := Classical.byContradiction (fun t => c3669 h t _x15 _x26 _x27 _x11 _x22 _x19 h0 _x9 _x7 _x4 _x3)
  have h2 : ¬ p 1 7 := fun t => c1426 h _x6 _x5 _x27 t _x9 h1
  have h3 : p 4 6 := Classical.byContradiction (fun t => c2551 h h2 _x11 _x26 t _x19 _x22)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c2271 h h2 _x11 t _x15 _x19 _x22)
  have h5 : ¬ p 4 5 := fun t => c1544 h _x3 _x2 h4 t h3 h1
  have h6 : ¬ p 2 3 := fun t => c1620 h _x5 _x4 h3 h1 t h4
  exact c2277 h h2 _x11 h5 _x15 h6 _x22
theorem c3671 (_x25 : p 4 7) (_x15 : p 2 4) (_x26 : ¬ p 5 6) (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 5 := fun t => c1656 h _x3 _x2 _x15 _x25 _x27 t
  have h1 : ¬ p 2 6 := fun t => c1956 h _x6 _x5 _x27 _x25 _x15 t
  have h2 : ¬ p 1 2 := fun t => c326 h _x7 _x3 _x9 t _x15 _x25
  exact c2085 h _x10 h2 h1 _x26 h0 _x19
theorem c3672 (_x26 : ¬ p 5 6) (_x27 : p 5 7) (_x11 : ¬ p 1 5) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c3668 h t _x9 _x2 _x3 _x7 _x6 _x5 _x4
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3670 h t _x26 _x27 _x11 _x22 _x19 _x9 _x7 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 4 7 := fun t => c3671 h t h1 _x26 _x27 _x19 h0 _x9 _x7 _x6 _x5 _x3 _x2
  have h3 : p 3 6 := Classical.byContradiction (fun t => c2537 h _x11 h0 h2 _x22 t _x26)
  have h4 : ¬ p 1 7 := fun t => c1426 h _x6 _x5 _x27 t _x9 h3
  have h5 : p 4 6 := Classical.byContradiction (fun t => c2551 h h4 _x11 _x26 t _x19 _x22)
  have h6 : ¬ p 1 6 := fun t => c196 h _x3 _x2 h1 h5 t _x9
  have h7 : ¬ p 2 7 := fun t => c1790 h _x7 _x3 h3 h5 h1 t
  have h8 : ¬ p 2 5 := fun t => c1594 h _x5 _x3 h3 h5 h1 t
  exact c2463 h h6 h0 h2 h7 h8 _x26
theorem c3673 (_x15 : ¬ p 2 4) (_x26 : p 5 6) (_x27 : p 5 7) (_x11 : ¬ p 1 5) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 1 6 := fun t => c1394 h _x7 _x3 _x9 t _x26 _x27
  have h1 : ¬ p 4 7 := fun t => c3383 h _x11 t _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c1396 h _x6 _x3 _x9 t _x27 _x26
  have h3 : p 2 5 := Classical.byContradiction (fun t => c2271 h h2 _x11 t _x15 _x19 _x22)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c2343 h h2 h0 t _x15 _x19 _x22)
  have h5 : ¬ p 1 2 := fun t => c446 h _x6 _x3 _x9 t h3 _x26
  have h6 : ¬ p 2 3 := fun t => c1850 h _x7 _x3 t h4 _x26 _x27
  have h7 : ¬ p 4 6 := fun t => c1930 h _x7 _x4 t h4 h3 _x27
  exact c2283 h h0 h5 h6 _x22 h1 h7
theorem c3674 (_x27 : p 5 7) (_x11 : ¬ p 1 5) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c3668 h t _x9 _x2 _x3 _x7 _x6 _x5 _x4
  have h1 : p 5 6 := Classical.byContradiction (fun t => c3672 h t _x27 _x11 _x22 _x19 _x9 _x7 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 1 6 := fun t => c1394 h _x7 _x3 _x9 t h1 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c3673 h t h1 _x27 _x11 _x22 _x19 _x9 _x7 _x6 _x4 _x3)
  have h4 : ¬ p 2 7 := fun t => c1924 h _x6 _x4 h3 t _x27 h1
  have h5 : ¬ p 2 6 := fun t => c1922 h _x7 _x4 h3 t h1 _x27
  exact c2331 h h2 h0 _x19 _x22 h4 h5
theorem c3675 (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x27 : ¬ p 5 7) (_x11 : ¬ p 1 5) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c2523 h t _x10 _x19 _x22 _x27 _x26)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c2175 h _x11 t _x15 _x19 _x22 _x27)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c2247 h _x11 _x10 _x15 t _x22 _x27)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c2595 h t _x15 _x19 _x22 _x27 _x26)
  have h4 : ¬ p 3 5 := fun t => c480 h _x6 _x5 t h2 h1 h0
  have h5 : ¬ p 2 5 := fun t => c476 h _x6 _x5 t h2 _x9 h0
  have h6 : ¬ p 1 7 := fun t => c650 h _x7 _x3 h2 h3 h0 t
  exact c2249 h h6 _x10 _x15 h5 h4 _x22
theorem c3676 (_x26 : ¬ p 5 6) (_x27 : ¬ p 5 7) (_x11 : ¬ p 1 5) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c2523 h t _x10 _x19 _x22 _x27 _x26)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3675 h t _x26 _x27 _x11 _x22 _x19 _x10 _x9 _x7 _x6 _x5 _x3)
  have h2 : ¬ p 2 6 := fun t => c212 h _x4 _x3 _x9 h0 t h1
  have h3 : ¬ p 2 3 := fun t => c236 h _x6 _x4 h1 t _x9 h0
  exact c2135 h _x11 _x10 _x19 h3 h2 _x26
theorem c3677 (_x15 : ¬ p 2 4) (_x26 : p 5 6) (_x27 : ¬ p 5 7) (_x11 : ¬ p 1 5) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c2175 h _x11 t _x15 _x19 _x22 _x27)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2247 h _x11 _x10 _x15 t _x22 _x27)
  have h2 : ¬ p 3 6 := fun t => c412 h _x5 _x2 h0 _x9 t _x26
  have h3 : ¬ p 2 5 := fun t => c446 h _x6 _x3 _x9 h0 t _x26
  have h4 : ¬ p 1 6 := fun t => c456 h _x5 _x3 h1 h0 t _x26
  exact c2151 h h4 _x11 h3 _x15 _x19 h2
theorem c3678 (_x17 : p 2 6) (_x15 : p 2 4) (_x26 : p 5 6) (_x27 : ¬ p 5 7) (_x11 : ¬ p 1 5) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 1 6 := fun t => c212 h _x4 _x3 _x9 t _x17 _x15
  have h1 : ¬ p 1 2 := fun t => c448 h _x5 _x3 _x9 t _x17 _x26
  have h2 : ¬ p 4 7 := fun t => c1950 h _x7 _x5 _x26 _x17 _x15 t
  have h3 : p 4 6 := Classical.byContradiction (fun t => c2553 h h0 _x11 _x27 _x22 _x19 t)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c2163 h _x11 h1 t _x19 h2 _x27)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c2193 h _x10 h1 t _x27 _x22 _x19)
  exact c1568 h _x4 _x3 h4 h5 _x26 h3
theorem c3679 (_x21 : ¬ p 3 6) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x27 : ¬ p 5 7) (_x11 : ¬ p 1 5) (_x22 : ¬ p 3 7) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x6 : p 0 6) (_x3 : p 0 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c2531 h _x11 _x10 t _x21 _x22 _x27)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c2363 h _x11 t _x17 _x21 _x22 _x27)
  exact c206 h _x6 _x3 _x9 h1 _x15 h0
theorem c3680 (_x11 : ¬ p 1 5) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c3668 h t _x9 _x2 _x3 _x7 _x6 _x5 _x4
  have h1 : ¬ p 5 7 := fun t => c3674 h t _x11 _x22 _x19 _x9 _x7 _x6 _x5 _x4 _x3 _x2
  have h2 : p 5 6 := Classical.byContradiction (fun t => c3676 h t h1 _x11 _x22 _x19 h0 _x9 _x7 _x6 _x5 _x4 _x3)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c3677 h t h2 h1 _x11 _x22 _x19 h0 _x9 _x6 _x5 _x3 _x2)
  have h4 : ¬ p 2 6 := fun t => c3678 h t h3 h2 h1 _x11 _x22 _x19 h0 _x9 _x7 _x5 _x4 _x3
  have h5 : p 3 6 := Classical.byContradiction (fun t => c3679 h t h4 h3 h1 _x11 _x22 h0 _x9 _x6 _x3)
  have h6 : ¬ p 2 3 := fun t => c1600 h _x5 _x4 h3 t h5 h2
  have h7 : ¬ p 4 5 := fun t => c1532 h _x3 _x2 h3 t h2 h5
  have h8 : ¬ p 1 2 := fun t => c234 h _x6 _x4 h3 t _x9 h5
  exact c2171 h h0 h8 h6 _x22 h1 h7
theorem c3681 (_x27 : p 5 7) (_x11 : p 1 5) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 7 := fun t => c1232 h _x4 _x3 _x9 _x11 _x27 t
  have h1 : ¬ p 2 7 := fun t => c564 h _x3 _x2 t _x27 _x11 _x9
  have h2 : ¬ p 3 6 := fun t => c1434 h _x7 _x6 t _x9 _x11 _x27
  have h3 : ¬ p 2 3 := fun t => c542 h _x7 _x2 t _x9 _x11 _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c2337 h t _x10 h0 h1 h3 h2)
  have h5 : ¬ p 5 6 := fun t => c1394 h _x7 _x3 _x9 h4 t _x27
  have h6 : ¬ p 2 6 := fun t => c1018 h _x7 _x2 t h4 _x11 _x27
  have h7 : ¬ p 3 5 := fun t => c1430 h _x7 _x6 h4 _x9 t _x27
  exact c2637 h h1 h6 h5 h7 _x19 h0
theorem c3682 (_x15 : ¬ p 2 4) (_x12 : p 1 6) (_x26 : ¬ p 5 6) (_x27 : ¬ p 5 7) (_x11 : p 1 5) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c2595 h t _x15 _x19 _x22 _x27 _x26)
  have h1 : ¬ p 3 6 := fun t => c442 h _x5 _x2 h0 t _x9 _x11
  have h2 : ¬ p 2 7 := fun t => c646 h _x7 _x3 _x9 _x12 h0 t
  exact c2593 h h2 _x15 _x19 h1 _x26 _x27
theorem c3683 (_x26 : ¬ p 5 6) (_x27 : ¬ p 5 7) (_x11 : p 1 5) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c2523 h t _x10 _x19 _x22 _x27 _x26)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3682 h t h0 _x26 _x27 _x11 _x22 _x19 _x9 _x7 _x5 _x3 _x2)
  have h2 : ¬ p 2 5 := fun t => c92 h _x4 _x3 _x9 _x11 t h1
  have h3 : ¬ p 2 6 := fun t => c772 h _x5 _x4 h1 t h0 _x11
  have h4 : ¬ p 4 6 := fun t => c740 h _x5 _x2 h1 t h0 _x11
  exact c2625 h h3 h2 _x27 _x22 _x19 h4
theorem c3684 (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c3668 h t _x9 _x2 _x3 _x7 _x6 _x5 _x4
  have h1 : p 1 5 := Classical.byContradiction (fun t => c3680 h t _x22 _x19 _x9 _x7 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 7 := fun t => c3681 h t h1 _x19 h0 _x9 _x7 _x6 _x4 _x3 _x2
  have h3 : p 5 6 := Classical.byContradiction (fun t => c3683 h t h2 h1 _x22 _x19 h0 _x9 _x7 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 4 6 := fun t => c1112 h _x4 _x3 _x9 h1 h3 t
  have h5 : ¬ p 2 6 := fun t => c444 h _x3 _x2 t h3 h1 _x9
  have h6 : ¬ p 2 3 := fun t => c422 h _x6 _x2 t _x9 h1 h3
  have h7 : p 2 5 := Classical.byContradiction (fun t => c2625 h h5 t h2 _x22 _x19 h4)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c2333 h t h0 h4 h5 h6 _x22)
  have h9 : ¬ p 4 7 := fun t => c864 h _x4 _x2 h7 h1 h8 t
  have h10 : ¬ p 1 2 := fun t => c446 h _x6 _x3 _x9 t h7 h3
  have h11 : ¬ p 3 5 := fun t => c554 h _x7 _x2 h7 t _x9 h8
  exact c2167 h h0 h10 h6 h11 h2 h9
theorem c3685 (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x8 : ¬ p 1 2) (_x12 : ¬ p 1 6) (_x27 : p 5 7) (_x11 : ¬ p 1 5) (_x22 : p 3 7) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c2053 h _x12 _x8 _x15 _x19 t _x26)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c2055 h _x11 _x8 _x15 _x19 t _x26)
  have h2 : ¬ p 4 7 := fun t => c2012 h _x6 _x4 t _x27 h0 h1
  have h3 : ¬ p 2 7 := fun t => c1846 h _x6 _x2 t _x27 h0 h1
  have h4 : ¬ p 2 5 := fun t => c1832 h _x6 _x2 t _x27 _x22 h1
  exact c2463 h _x12 _x10 h2 h3 h4 _x26
theorem c3686 (_x26 : ¬ p 5 6) (_x8 : ¬ p 1 2) (_x12 : ¬ p 1 6) (_x27 : p 5 7) (_x11 : ¬ p 1 5) (_x22 : p 3 7) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c3685 h t _x26 _x8 _x12 _x27 _x11 _x22 _x19 _x10 _x6 _x4 _x2)
  have h1 : ¬ p 2 5 := fun t => c1716 h _x4 _x3 _x22 _x27 t h0
  have h2 : ¬ p 2 3 := fun t => c1720 h _x5 _x4 h0 t _x22 _x27
  exact c2133 h _x12 _x10 _x19 h2 h1 _x26
theorem c3687 (_x27 : p 5 7) (_x11 : ¬ p 1 5) (_x22 : p 3 7) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 6 := fun t => c1428 h _x6 _x5 _x27 _x22 _x9 t
  have h1 : ¬ p 1 2 := fun t => c532 h _x5 _x2 t _x9 _x22 _x27
  have h2 : p 5 6 := Classical.byContradiction (fun t => c3686 h t h1 h0 _x27 _x11 _x22 _x19 _x10 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 1 7 := fun t => c1396 h _x6 _x3 _x9 t _x27 h2
  have h4 : ¬ p 2 6 := fun t => c1840 h _x3 _x2 t h2 _x27 _x22
  have h5 : ¬ p 4 7 := fun t => c3383 h _x11 t h2 _x27
  have h6 : ¬ p 2 3 := fun t => c1828 h _x6 _x2 t _x22 _x27 h2
  exact c2341 h h3 h0 h4 h6 _x19 h5
theorem c3688 (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x27 : ¬ p 5 7) (_x11 : ¬ p 1 5) (_x22 : p 3 7) (_x19 : ¬ p 3 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 6 := fun t => c634 h _x7 _x2 _x17 t _x9 _x22
  have h1 : ¬ p 1 2 := fun t => c666 h _x7 _x6 _x17 t _x9 _x22
  have h2 : p 4 7 := Classical.byContradiction (fun t => c2427 h h0 h1 _x15 t _x27 _x26)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c2055 h _x11 h1 _x15 _x19 t _x26)
  exact c1764 h _x4 _x2 _x17 h3 _x22 h2
theorem c3689 (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x27 : ¬ p 5 7) (_x11 : ¬ p 1 5) (_x22 : p 3 7) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c3688 h t _x15 _x26 _x27 _x11 _x22 _x19 _x9 _x7 _x6 _x4 _x2
  have h1 : p 1 7 := Classical.byContradiction (fun t => c2449 h t _x10 _x15 h0 _x26 _x27)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c2135 h _x11 _x10 _x19 t h0 _x26)
  have h3 : ¬ p 4 7 := fun t => c304 h _x4 _x2 h2 _x9 h1 t
  have h4 : ¬ p 1 6 := fun t => c632 h _x6 _x2 h2 _x22 h1 t
  exact c2483 h h4 _x11 _x27 h3 _x15 h0
theorem c3690 (_x17 : p 2 6) (_x15 : p 2 4) (_x27 : ¬ p 5 7) (_x11 : ¬ p 1 5) (_x22 : p 3 7) (_x19 : ¬ p 3 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 1 6 := fun t => c212 h _x4 _x3 _x9 t _x17 _x15
  have h1 : ¬ p 3 6 := fun t => c1798 h _x7 _x4 _x15 _x17 t _x22
  have h2 : ¬ p 4 7 := fun t => c1796 h _x6 _x3 _x22 t _x15 _x17
  exact c2555 h h0 _x11 _x27 h2 _x19 h1
theorem c3691 (_x26 : ¬ p 5 6) (_x11 : ¬ p 1 5) (_x19 : ¬ p 3 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c3668 h t _x9 _x2 _x3 _x7 _x6 _x5 _x4
  have h1 : p 3 7 := Classical.byContradiction (fun t => c3684 h t _x19 _x9 _x7 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 7 := fun t => c3687 h t _x11 h1 _x19 h0 _x9 _x6 _x5 _x4 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c3689 h t _x26 h2 _x11 h1 _x19 h0 _x9 _x7 _x6 _x4 _x2)
  have h4 : ¬ p 1 2 := fun t => c354 h _x7 _x4 h3 t _x9 h1
  have h5 : ¬ p 2 6 := fun t => c3690 h t h3 h2 _x11 h1 _x19 _x9 _x7 _x6 _x4 _x3
  have h6 : p 2 3 := Classical.byContradiction (fun t => c2135 h _x11 h0 _x19 t h5 _x26)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c2085 h h0 h4 h5 _x26 t _x19)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c2439 h h0 h4 h5 _x26 h2 t)
  exact c1746 h _x7 _x5 h7 h6 h3 h8
theorem c3692 (_x17 : p 2 6) (_x26 : p 5 6) (_x27 : ¬ p 5 7) (_x11 : ¬ p 1 5) (_x22 : p 3 7) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x7 : p 0 7) (_x5 : p 0 5) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 2 7 := fun t => c1866 h _x5 _x3 _x22 t _x17 _x26
  have h1 : ¬ p 2 3 := fun t => c1878 h _x7 _x5 _x26 _x17 t _x22
  exact c2255 h _x11 _x10 _x19 h1 h0 _x27
theorem c3693 (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x26 : p 5 6) (_x27 : ¬ p 5 7) (_x11 : ¬ p 1 5) (_x22 : p 3 7) (_x19 : ¬ p 3 4) (_x6 : p 0 6) (_x4 : p 0 4) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c2483 h _x12 _x11 _x27 t _x15 _x17)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2155 h _x12 _x11 t _x19 _x15 _x17)
  exact c2008 h _x6 _x4 h0 _x22 h1 _x26
theorem c3694 (_x25 : ¬ p 4 7) (_x8 : ¬ p 1 2) (_x15 : p 2 4) (_x12 : ¬ p 1 6) (_x26 : p 5 6) (_x27 : ¬ p 5 7) (_x11 : ¬ p 1 5) (_x19 : ¬ p 3 4) (_x5 : p 0 5) (_x4 : p 0 4) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c2555 h _x12 _x11 _x27 _x25 _x19 t)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2163 h _x11 _x8 t _x19 _x25 _x27)
  exact c1600 h _x5 _x4 _x15 h1 h0 _x26
theorem c3695 (_x11 : ¬ p 1 5) (_x19 : ¬ p 3 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c3684 h t _x19 _x9 _x7 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c3668 h t _x9 _x2 _x3 _x7 _x6 _x5 _x4
  have h2 : ¬ p 5 7 := fun t => c3687 h t _x11 h0 _x19 h1 _x9 _x6 _x5 _x4 _x3 _x2
  have h3 : p 5 6 := Classical.byContradiction (fun t => c3691 h t _x11 _x19 _x9 _x7 _x6 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 1 6 := fun t => c1422 h _x7 _x5 h3 t _x9 h0
  have h5 : ¬ p 2 6 := fun t => c3692 h t h3 h2 _x11 h0 _x19 h1 _x7 _x5 _x3
  have h6 : p 2 4 := Classical.byContradiction (fun t => c3693 h t h5 h4 h3 h2 _x11 h0 _x19 _x6 _x4)
  have h7 : ¬ p 1 2 := fun t => c354 h _x7 _x4 h6 t _x9 h0
  have h8 : p 4 7 := Classical.byContradiction (fun t => c3694 h t h7 h6 h4 h3 h2 _x11 _x19 _x5 _x4)
  have h9 : ¬ p 3 6 := fun t => c1760 h _x6 _x2 h6 h8 h0 t
  have h10 : ¬ p 4 5 := fun t => c1986 h _x6 _x3 h0 h8 t h3
  have h11 : ¬ p 1 7 := fun t => c316 h _x3 _x2 h6 h8 t _x9
  exact c2557 h h11 h4 h9 _x19 h10 h2
theorem c3696 (_x19 : ¬ p 3 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c3668 h t _x9 _x2 _x3 _x7 _x6 _x5 _x4
  have h1 : p 3 7 := Classical.byContradiction (fun t => c3684 h t _x19 _x9 _x7 _x6 _x5 _x4 _x3 _x2)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c3695 h t _x19 _x9 _x7 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 2 7 := fun t => c562 h _x5 _x2 t h1 _x9 h2
  have h4 : ¬ p 5 6 := fun t => c1438 h _x7 _x6 t h2 _x9 h1
  have h5 : ¬ p 4 7 := fun t => c1284 h _x5 _x4 t h1 _x9 h2
  have h6 : ¬ p 2 5 := fun t => c550 h _x7 _x2 t h2 _x9 h1
  have h7 : p 3 6 := Classical.byContradiction (fun t => c2621 h h3 h6 h4 t _x19 h5)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c2463 h t h0 h5 h3 h6 h4)
  exact c1414 h _x7 _x5 h2 h8 h7 h1
theorem c3697 (_x15 : p 2 4) (_x24 : ¬ p 4 6) (_x27 : ¬ p 5 7) (_x26 : p 5 6) (_x22 : p 3 7) (_x19 : p 3 4) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c314 h _x7 _x2 _x15 _x19 _x9 t
  have h1 : ¬ p 2 5 := fun t => c1574 h _x6 _x3 _x19 _x15 t _x26
  have h2 : ¬ p 2 6 := fun t => c1816 h _x7 _x6 t _x15 _x19 _x22
  exact c2457 h h0 _x10 _x24 h2 h1 _x27
theorem c3698 (_x26 : p 5 6) (_x11 : ¬ p 1 5) (_x22 : p 3 7) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c3696 h t _x9 _x7 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c3668 h t _x9 _x2 _x3 _x7 _x6 _x5 _x4
  have h2 : ¬ p 1 6 := fun t => c1422 h _x7 _x5 _x26 t _x9 _x22
  have h3 : ¬ p 5 7 := fun t => c1996 h _x6 _x4 h0 _x22 t _x26
  have h4 : ¬ p 4 6 := fun t => c2024 h _x7 _x5 _x26 t h0 _x22
  have h5 : ¬ p 2 4 := fun t => c3697 h t h4 h3 _x26 _x22 h0 h1 _x9 _x7 _x6 _x3 _x2
  have h6 : p 2 7 := Classical.byContradiction (fun t => c2481 h h2 _x11 h3 t h5 h4)
  have h7 : ¬ p 3 6 := fun t => c1844 h _x5 _x2 h6 _x22 t _x26
  have h8 : ¬ p 3 5 := fun t => c1842 h _x6 _x2 h6 _x22 t _x26
  have h9 : ¬ p 1 2 := fun t => c358 h _x7 _x4 h0 _x9 t h6
  exact c2061 h _x11 h9 h5 h4 h7 h8
theorem c3699 (_x15 : p 2 4) (_x27 : ¬ p 5 7) (_x26 : ¬ p 5 6) (_x22 : p 3 7) (_x19 : p 3 4) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c314 h _x7 _x2 _x15 _x19 _x9 t
  have h1 : ¬ p 2 5 := fun t => c1744 h _x7 _x5 t _x15 _x19 _x22
  have h2 : ¬ p 2 6 := fun t => c1816 h _x7 _x6 t _x15 _x19 _x22
  have h3 : ¬ p 1 6 := fun t => c194 h _x6 _x2 _x15 _x19 _x9 t
  have h4 : p 4 6 := Classical.byContradiction (fun t => c2457 h h0 _x10 t h2 h1 _x27)
  have h5 : p 4 7 := Classical.byContradiction (fun t => c2467 h h3 _x10 t _x27 h1 h2)
  have h6 : ¬ p 2 7 := fun t => c1770 h _x6 _x2 t _x22 _x19 h4
  have h7 : ¬ p 2 3 := fun t => c1822 h _x7 _x6 h4 _x15 t _x22
  have h8 : ¬ p 3 5 := fun t => c2016 h _x6 _x5 t _x22 h5 h4
  exact c2423 h h0 h3 _x26 h8 h7 h6
theorem c3700 (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x26 : ¬ p 5 6) (_x22 : p 3 7) (_x19 : p 3 4) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 4 := fun t => c3699 h t _x27 _x26 _x22 _x19 _x10 _x9 _x7 _x6 _x5 _x2
  have h1 : p 1 7 := Classical.byContradiction (fun t => c2449 h t _x10 h0 _x17 _x26 _x27)
  have h2 : ¬ p 4 5 := fun t => c1296 h _x7 _x5 t _x19 _x9 h1
  have h3 : ¬ p 2 7 := fun t => c318 h _x4 _x2 t h1 _x9 _x19
  have h4 : ¬ p 1 6 := fun t => c1348 h _x6 _x4 _x19 _x22 h1 t
  exact c2455 h h4 _x10 h2 _x27 h3 _x17
theorem c3701 (_x27 : ¬ p 5 7) (_x26 : ¬ p 5 6) (_x2 : p 0 2) (_x22 : p 3 7) (_x19 : p 3 4) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c3700 h t _x27 _x26 _x22 _x19 _x10 _x9 _x7 _x6 _x5 _x4 _x2)
  have h1 : ¬ p 1 2 := fun t => c238 h _x6 _x4 _x19 _x9 t h0
  have h2 : ¬ p 2 7 := fun t => c1804 h _x6 _x4 _x19 _x22 t h0
  have h3 : ¬ p 4 6 := fun t => c1766 h _x7 _x2 h0 t _x19 _x22
  exact c2447 h _x10 h1 h2 _x27 _x26 h3
theorem c3702 (_x26 : ¬ p 5 6) (_x22 : p 3 7) (_x2 : p 0 2) (_x4 : p 0 4) (_x19 : p 3 4) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c3701 h t _x26 _x2 _x22 _x19 _x10 _x9 _x7 _x6 _x5 _x4)
  have h1 : ¬ p 1 7 := fun t => c1272 h _x5 _x4 _x19 _x9 t h0
  have h2 : ¬ p 1 6 := fun t => c1428 h _x6 _x5 h0 _x22 _x9 t
  have h3 : ¬ p 1 2 := fun t => c532 h _x5 _x2 t _x9 _x22 h0
  have h4 : ¬ p 2 5 := fun t => c1666 h _x4 _x2 t h0 _x22 _x19
  have h5 : ¬ p 4 6 := fun t => c2026 h _x6 _x5 h0 _x22 _x19 t
  have h6 : ¬ p 2 4 := fun t => c1648 h _x5 _x2 t _x19 _x22 h0
  have h7 : p 4 7 := Classical.byContradiction (fun t => c2493 h h1 h2 _x26 h4 h6 t)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c2461 h h1 _x10 h5 _x26 h4 t)
  have h9 : ¬ p 3 6 := fun t => c2028 h _x6 _x5 h0 h7 _x19 t
  have h10 : ¬ p 0 1 := fun t => c260 h _x2 t _x9 _x19 h7 h8
  have h11 : ¬ p 3 5 := fun t => c1674 h _x5 _x2 h8 h7 _x19 t
  exact c3150 h h3 _x9 h9 h6 h10 h11 _x4 h5 h7 h0
theorem c3703 (_x22 : p 3 7) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c3696 h t _x9 _x7 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c3668 h t _x9 _x2 _x3 _x7 _x6 _x5 _x4
  have h2 : p 5 6 := Classical.byContradiction (fun t => c3702 h t _x22 _x2 _x4 h0 h1 _x9 _x7 _x6 _x5)
  have h3 : ¬ p 1 5 := fun t => c1150 h _x6 _x4 h0 _x9 t h2
  exact c3698 h h2 h3 _x22 _x9 _x7 _x6 _x5 _x4 _x3 _x2
theorem c3704 (_x15 : p 2 4) (_x27 : ¬ p 5 7) (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c1528 h _x5 _x2 _x15 _x19 t _x26
  have h1 : ¬ p 2 6 := fun t => c1576 h _x5 _x3 _x19 _x15 t _x26
  exact c3679 h h0 h1 _x15 _x27 _x11 _x22 _x10 _x9 _x6 _x3
theorem c3705 (_x27 : ¬ p 5 7) (_x26 : p 5 6) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c3696 h t _x9 _x7 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 1 6 := fun t => c1152 h _x5 _x4 h0 _x9 t _x26
  have h2 : ¬ p 1 5 := fun t => c1150 h _x6 _x4 h0 _x9 t _x26
  have h3 : ¬ p 3 7 := fun t => c3703 h t _x9 _x7 _x6 _x5 _x4 _x3 _x2
  have h4 : ¬ p 1 4 := fun t => c3668 h t _x9 _x2 _x3 _x7 _x6 _x5 _x4
  have h5 : ¬ p 2 4 := fun t => c3704 h t _x27 h2 _x26 h3 h0 h4 _x9 _x6 _x5 _x3 _x2
  have h6 : p 2 3 := Classical.byContradiction (fun t => c2247 h h2 h4 h5 t h3 _x27)
  have h7 : ¬ p 4 6 := fun t => c1516 h _x5 _x2 h6 h0 t _x26
  have h8 : ¬ p 2 5 := fun t => c1606 h _x6 _x4 h0 h6 t _x26
  have h9 : p 3 6 := Classical.byContradiction (fun t => c2531 h h2 h4 h7 t h3 _x27)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c2489 h t h1 h7 h5 h8 _x27)
  exact c1424 h _x7 _x5 _x26 h9 _x9 h10
theorem c3706 (_x26 : p 5 6) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c3703 h t _x9 _x7 _x6 _x5 _x4 _x3 _x2
  have h1 : p 3 4 := Classical.byContradiction (fun t => c3696 h t _x9 _x7 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 1 5 := fun t => c1150 h _x6 _x4 h1 _x9 t _x26
  have h3 : ¬ p 1 6 := fun t => c1152 h _x5 _x4 h1 _x9 t _x26
  have h4 : p 5 7 := Classical.byContradiction (fun t => c3705 h t _x26 _x9 _x7 _x6 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 1 7 := fun t => c1272 h _x5 _x4 h1 _x9 t h4
  have h6 : ¬ p 4 7 := fun t => c1972 h _x6 _x3 h1 t h4 _x26
  have h7 : ¬ p 3 6 := fun t => c1994 h _x7 _x4 h1 t _x26 h4
  have h8 : ¬ p 4 6 := fun t => c1970 h _x7 _x3 h1 t _x26 h4
  have h9 : p 3 5 := Classical.byContradiction (fun t => c2543 h h3 h2 t h0 h6 h8)
  have h10 : p 4 5 := Classical.byContradiction (fun t => c2545 h h5 h2 t h8 h7 h0)
  have h11 : ¬ p 2 4 := fun t => c1646 h _x7 _x2 t h1 h9 h4
  exact c3093 h _x9 h11 _x2 h7 _x3 h10 h0 h9 _x4 h8 h4
theorem c3707 (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x15 : p 2 4) (_x27 : ¬ p 5 7) (_x11 : ¬ p 1 5) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c3679 h t _x17 _x15 _x27 _x11 _x22 _x10 _x9 _x6 _x3)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2411 h _x12 _x11 _x27 _x22 t _x17)
  have h2 : ¬ p 2 5 := fun t => c1624 h _x6 _x5 t _x15 _x19 h0
  have h3 : ¬ p 4 7 := fun t => c1818 h _x7 _x6 h0 h1 _x15 t
  exact c2467 h _x12 _x10 h3 _x27 h2 _x17
theorem c3708 (_x15 : p 2 4) (_x27 : ¬ p 5 7) (_x11 : ¬ p 1 5) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c3706 h t _x9 _x7 _x6 _x5 _x4 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c3703 h t _x9 _x7 _x6 _x5 _x4 _x3 _x2
  have h2 : p 3 4 := Classical.byContradiction (fun t => c3696 h t _x9 _x7 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 1 4 := fun t => c3668 h t _x9 _x2 _x3 _x7 _x6 _x5 _x4
  have h4 : ¬ p 1 6 := fun t => c194 h _x6 _x2 _x15 h2 _x9 t
  have h5 : p 2 6 := Classical.byContradiction (fun t => c3707 h t h4 _x15 _x27 _x11 h1 h2 h3 _x9 _x7 _x6 _x5 _x3)
  have h6 : ¬ p 1 2 := fun t => c238 h _x6 _x4 h2 _x9 t h5
  have h7 : ¬ p 3 5 := fun t => c1628 h _x6 _x5 t h2 _x15 h5
  have h8 : p 2 3 := Classical.byContradiction (fun t => c2355 h h4 h6 t h1 _x27 h0)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c2535 h h4 h3 t h1 h7 h0)
  exact c1814 h _x7 _x6 h5 h8 h2 h9
theorem c3709 (_x18 : p 2 7) (_x14 : p 2 3) (_x15 : ¬ p 2 4) (_x27 : ¬ p 5 7) (_x26 : ¬ p 5 6) (_x19 : p 3 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c318 h _x4 _x2 _x18 t _x9 _x19
  have h1 : ¬ p 1 2 := fun t => c358 h _x7 _x4 _x19 _x9 t _x18
  have h2 : ¬ p 4 6 := fun t => c1824 h _x7 _x6 t _x19 _x14 _x18
  exact c2425 h h0 h1 _x15 h2 _x26 _x27
theorem c3710 (_x27 : ¬ p 5 7) (_x11 : ¬ p 1 5) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c3706 h t _x9 _x7 _x6 _x5 _x4 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c3703 h t _x9 _x7 _x6 _x5 _x4 _x3 _x2
  have h2 : p 3 4 := Classical.byContradiction (fun t => c3696 h t _x9 _x7 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 1 4 := fun t => c3668 h t _x9 _x2 _x3 _x7 _x6 _x5 _x4
  have h4 : ¬ p 2 4 := fun t => c3708 h t _x27 _x11 _x9 _x7 _x6 _x5 _x4 _x3 _x2
  have h5 : p 2 3 := Classical.byContradiction (fun t => c2247 h _x11 h3 h4 t h1 _x27)
  have h6 : ¬ p 2 7 := fun t => c3709 h t h5 h4 _x27 h0 h2 _x9 _x7 _x6 _x4 _x2
  have h7 : p 1 6 := Classical.byContradiction (fun t => c2451 h t h3 h4 h6 _x27 h0)
  have h8 : ¬ p 4 7 := fun t => c1358 h _x7 _x6 h7 _x9 h2 t
  have h9 : ¬ p 2 6 := fun t => c198 h _x4 _x2 t h7 _x9 h2
  have h10 : ¬ p 1 2 := fun t => c240 h _x6 _x4 h2 h5 t h7
  have h11 : ¬ p 4 6 := fun t => c184 h _x4 _x2 h5 _x9 h7 t
  exact c2435 h _x11 h10 h9 h11 h8 _x27
theorem c3711 (_x15 : p 2 4) (_x27 : p 5 7) (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 5 := fun t => c1694 h _x7 _x3 _x19 _x15 t _x27
  have h1 : ¬ p 2 7 := fun t => c1696 h _x5 _x3 _x19 _x15 t _x27
  have h2 : ¬ p 1 6 := fun t => c194 h _x6 _x2 _x15 _x19 _x9 t
  have h3 : p 3 6 := Classical.byContradiction (fun t => c2399 h h2 _x11 h0 h1 _x22 t)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c2463 h h2 _x10 t h1 h0 _x26)
  exact c2028 h _x6 _x5 _x27 h4 _x19 h3
theorem c3712 (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x13 : ¬ p 1 7) (_x27 : p 5 7) (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x5 : p 0 5) (_x2 : p 0 2) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c2477 h _x13 _x11 _x26 _x17 _x15 t)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2405 h _x13 _x11 _x26 _x17 t _x22)
  exact c1636 h _x5 _x2 h1 _x19 h0 _x27
theorem c3713 (_x25 : ¬ p 4 7) (_x12 : ¬ p 1 6) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x13 : ¬ p 1 7) (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x4 : p 0 4) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c2535 h _x12 _x10 _x25 _x22 t _x26)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2493 h _x13 _x12 _x26 t _x15 _x25)
  exact c1610 h _x6 _x4 _x19 h0 h1 _x17
theorem c3714 (_x25 : p 4 7) (_x17 : p 2 6) (_x13 : ¬ p 1 7) (_x27 : p 5 7) (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x19 : p 3 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 3 := fun t => c1636 h _x5 _x2 t _x19 _x25 _x27
  have h1 : ¬ p 3 6 := fun t => c2028 h _x6 _x5 _x27 _x25 _x19 t
  have h2 : ¬ p 2 7 := fun t => c1784 h _x6 _x3 _x19 _x25 t _x17
  exact c2407 h _x13 _x11 _x26 h1 h0 h2
theorem c3715 (_x11 : ¬ p 1 5) (_x9 : p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c3706 h t _x9 _x7 _x6 _x5 _x4 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c3703 h t _x9 _x7 _x6 _x5 _x4 _x3 _x2
  have h2 : p 3 4 := Classical.byContradiction (fun t => c3696 h t _x9 _x7 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 1 4 := fun t => c3668 h t _x9 _x2 _x3 _x7 _x6 _x5 _x4
  have h4 : p 5 7 := Classical.byContradiction (fun t => c3710 h t _x11 _x9 _x7 _x6 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 1 7 := fun t => c1272 h _x5 _x4 h2 _x9 t h4
  have h6 : ¬ p 2 4 := fun t => c3711 h t h4 _x11 h0 h1 h2 h3 _x9 _x7 _x6 _x5 _x3 _x2
  have h7 : p 2 6 := Classical.byContradiction (fun t => c3712 h t h6 h5 h4 _x11 h0 h1 h2 _x5 _x2)
  have h8 : ¬ p 4 7 := fun t => c3714 h t h7 h5 h4 _x11 h0 h2 _x6 _x5 _x3 _x2
  have h9 : ¬ p 1 6 := fun t => c198 h _x4 _x2 h7 t _x9 h2
  exact c3713 h h8 h9 h7 h6 h5 h0 h1 h2 h3 _x6 _x4
theorem c3716 (_x9 : p 1 3) (_x7 : p 0 7) (_x2 : p 0 2) (_x3 : p 0 3) (_x4 : p 0 4) (_x6 : p 0 6) (_x5 : p 0 5) : False := by
  have h0 : ¬ p 1 4 := fun t => c3668 h t _x9 _x2 _x3 _x7 _x6 _x5 _x4
  have h1 : p 3 4 := Classical.byContradiction (fun t => c3696 h t _x9 _x7 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 3 7 := fun t => c3703 h t _x9 _x7 _x6 _x5 _x4 _x3 _x2
  have h3 : ¬ p 5 6 := fun t => c3706 h t _x9 _x7 _x6 _x5 _x4 _x3 _x2
  have h4 : p 1 5 := Classical.byContradiction (fun t => c3715 h t _x9 _x7 _x6 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 5 7 := fun t => c1270 h _x7 _x4 h1 _x9 h4 t
  have h6 : ¬ p 2 4 := fun t => c74 h _x5 _x2 t h1 _x9 h4
  have h7 : ¬ p 4 7 := fun t => c1286 h _x7 _x5 h4 _x9 h1 t
  have h8 : ¬ p 2 5 := fun t => c78 h _x4 _x2 t h4 _x9 h1
  have h9 : ¬ p 4 6 := fun t => c1166 h _x6 _x5 h4 _x9 h1 t
  have h10 : p 2 3 := Classical.byContradiction (fun t => c2591 h h6 t h2 h5 h3 h9)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c2609 h h8 h6 h7 h2 t h3)
  have h12 : ¬ p 2 6 := fun t => c472 h _x6 _x5 h4 _x9 h10 t
  have h13 : ¬ p 1 6 := fun t => c428 h _x5 _x2 h10 h11 t h4
  exact c2467 h h13 h0 h7 h5 h8 h12
theorem c3717 (_x25 : ¬ p 4 7) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c2537 h _x11 _x10 _x25 _x22 t _x26)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2241 h _x11 _x9 _x22 _x25 _x15 t)
  exact c1612 h _x5 _x4 _x19 h0 _x17 h1
theorem c3718 (_x25 : p 4 7) (_x15 : ¬ p 2 4) (_x27 : p 5 7) (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x10 : ¬ p 1 4) (_x19 : p 3 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 3 := fun t => c1636 h _x5 _x2 t _x19 _x25 _x27
  have h1 : ¬ p 3 6 := fun t => c2028 h _x6 _x5 _x27 _x25 _x19 t
  exact c2127 h _x11 _x10 _x15 h0 h1 _x26
theorem c3719 (_x15 : ¬ p 2 4) (_x27 : p 5 7) (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 7 := fun t => c3718 h t _x15 _x27 _x11 _x26 _x10 _x19 _x6 _x5 _x2
  have h1 : p 3 6 := Classical.byContradiction (fun t => c2537 h _x11 _x10 h0 _x22 t _x26)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2241 h _x11 _x9 _x22 h0 _x15 t)
  have h3 : ¬ p 2 6 := fun t => c3717 h h0 t _x15 _x11 _x26 _x10 _x22 _x19 _x9 _x5 _x4
  have h4 : ¬ p 4 5 := fun t => c2030 h _x7 _x6 h1 _x19 t _x27
  have h5 : ¬ p 2 3 := fun t => c1726 h _x7 _x4 _x19 t h2 _x27
  exact c2099 h _x10 _x9 h5 h3 _x26 h4
theorem c3720 (_x27 : p 5 7) (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h1 : p 2 4 := Classical.byContradiction (fun t => c3719 h t _x27 _x11 _x26 _x10 _x22 _x19 h0 _x7 _x6 _x5 _x4 _x2)
  have h2 : ¬ p 2 5 := fun t => c1694 h _x7 _x3 _x19 h1 t _x27
  have h3 : ¬ p 2 7 := fun t => c1696 h _x5 _x3 _x19 h1 t _x27
  have h4 : p 4 5 := Classical.byContradiction (fun t => c2239 h _x10 h0 _x22 h3 h2 t)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c2393 h _x11 h0 _x22 h3 t _x26)
  exact c1958 h _x7 _x6 h5 h1 h4 _x27
theorem c3721 (_x15 : ¬ p 2 4) (_x24 : p 4 6) (_x27 : ¬ p 5 7) (_x11 : ¬ p 1 5) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x6 : p 0 6) (_x5 : p 0 5) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2247 h _x11 _x10 _x15 t _x22 _x27)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2243 h _x10 _x9 _x22 _x27 t _x15)
  exact c1622 h _x6 _x5 h1 h0 _x19 _x24
theorem c3722 (_x17 : p 2 6) (_x15 : p 2 4) (_x24 : p 4 6) (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 5 := fun t => c1628 h _x6 _x5 t _x19 _x15 _x17
  have h1 : ¬ p 2 5 := fun t => c1580 h _x5 _x3 _x19 _x24 _x17 t
  have h2 : ¬ p 2 7 := fun t => c1782 h _x7 _x3 _x19 _x24 _x17 t
  have h3 : p 4 7 := Classical.byContradiction (fun t => c2231 h _x10 _x9 h0 h1 h2 t)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c2391 h t _x9 _x22 h2 h1 _x26)
  have h5 : ¬ p 2 3 := fun t => c1814 h _x7 _x6 _x17 t _x19 h3
  have h6 : ¬ p 3 6 := fun t => c1786 h _x7 _x3 t _x17 _x15 h3
  have h7 : ¬ p 1 7 := fun t => c944 h _x6 _x2 _x15 h3 t h4
  exact c2407 h h7 _x11 _x26 h6 h5 h2
theorem c3723 (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h1 : ¬ p 5 7 := fun t => c3720 h t _x11 _x26 _x10 _x22 _x19 _x7 _x6 _x5 _x4 _x3 _x2
  have h2 : p 4 6 := Classical.byContradiction (fun t => c2519 h _x10 h0 _x22 h1 _x26 t)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c3721 h t h2 h1 _x11 _x10 _x22 _x19 h0 _x6 _x5)
  have h4 : ¬ p 2 6 := fun t => c3722 h t h3 h2 _x11 _x26 _x10 _x22 _x19 h0 _x7 _x6 _x5 _x3 _x2
  have h5 : p 1 2 := Classical.byContradiction (fun t => c2367 h h0 t h4 _x26 h1 _x22)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c2393 h _x11 h0 _x22 t h4 _x26)
  have h7 : ¬ p 1 6 := fun t => c224 h _x6 _x3 _x19 h3 h5 t
  have h8 : ¬ p 1 7 := fun t => c984 h _x7 _x6 h2 h3 h5 t
  have h9 : ¬ p 3 5 := fun t => c1748 h _x7 _x5 t _x19 h3 h6
  have h10 : ¬ p 2 3 := fun t => c1824 h _x7 _x6 h2 _x19 t h6
  exact c2413 h h8 h7 h4 h10 h9 h1
theorem c3724 (_x25 : ¬ p 4 7) (_x12 : ¬ p 1 6) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x11 : p 1 5) (_x26 : ¬ p 5 6) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x7 : p 0 7) (_x6 : p 0 6) (_x4 : p 0 4) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c3713 h _x25 _x12 _x17 _x15 t _x26 _x22 _x19 _x10 _x6 _x4)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2535 h _x12 _x10 _x25 _x22 t _x26)
  exact c1274 h _x7 _x4 _x19 h1 _x11 h0
theorem c3725 (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x27 : p 5 7) (_x26 : ¬ p 5 6) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c3723 h t _x26 _x10 _x22 _x19 _x7 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 1 6 := fun t => c1018 h _x7 _x2 _x17 t h0 _x27
  have h2 : p 4 7 := Classical.byContradiction (fun t => c3724 h t h1 _x17 _x15 h0 _x26 _x10 _x22 _x19 _x7 _x6 _x4)
  have h3 : ¬ p 2 3 := fun t => c1636 h _x5 _x2 t _x19 h2 _x27
  have h4 : ¬ p 1 7 := fun t => c1244 h _x5 _x3 _x19 h2 t h0
  have h5 : ¬ p 2 5 := fun t => c1668 h _x3 _x2 t _x27 h2 _x19
  exact c2421 h h4 h1 _x26 h5 h3 _x22
theorem c3726 (_x15 : ¬ p 2 4) (_x27 : p 5 7) (_x26 : ¬ p 5 6) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c3723 h t _x26 _x10 _x22 _x19 _x7 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h2 : ¬ p 2 6 := fun t => c3725 h t _x15 _x27 _x26 _x10 _x22 _x19 _x7 _x6 _x5 _x4 _x3 _x2
  have h3 : p 3 5 := Classical.byContradiction (fun t => c2115 h _x10 h1 t _x26 h2 _x15)
  have h4 : ¬ p 2 7 := fun t => c1678 h _x4 _x2 t _x27 h3 _x19
  have h5 : ¬ p 4 6 := fun t => c2034 h _x7 _x6 t _x19 h3 _x27
  have h6 : ¬ p 1 6 := fun t => c1154 h _x6 _x4 _x19 h3 h0 t
  exact c2319 h h6 h1 _x22 h4 _x15 h5
theorem c3727 (_x27 : p 5 7) (_x26 : ¬ p 5 6) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c3723 h t _x26 _x10 _x22 _x19 _x7 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h2 : p 2 4 := Classical.byContradiction (fun t => c3726 h t _x27 _x26 _x10 _x22 _x19 _x7 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 2 5 := fun t => c1694 h _x7 _x3 _x19 h2 t _x27
  have h4 : ¬ p 2 7 := fun t => c1696 h _x5 _x3 _x19 h2 t _x27
  have h5 : p 4 5 := Classical.byContradiction (fun t => c2239 h _x10 h1 _x22 h4 h3 t)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c2391 h t h1 _x22 h4 h3 _x26)
  exact c738 h _x6 _x2 h2 h5 h0 h6
theorem c3728 (_x15 : ¬ p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x26 : ¬ p 5 6) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c2519 h _x10 _x9 _x22 _x27 _x26 t)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2243 h _x10 _x9 _x22 _x27 t _x15)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c2451 h _x12 _x10 _x15 t _x27 _x26)
  have h3 : ¬ p 4 7 := fun t => c1944 h _x6 _x5 h1 h2 t h0
  have h4 : ¬ p 3 5 := fun t => c1730 h _x7 _x4 _x19 t h1 h2
  exact c2535 h _x12 _x10 h3 _x22 h4 _x26
theorem c3729 (_x26 : ¬ p 5 6) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h1 : p 1 5 := Classical.byContradiction (fun t => c3723 h t _x26 _x10 _x22 _x19 _x7 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 7 := fun t => c3727 h t _x26 _x10 _x22 _x19 _x7 _x6 _x5 _x4 _x3 _x2
  have h3 : p 4 6 := Classical.byContradiction (fun t => c2519 h _x10 h0 _x22 h2 _x26 t)
  have h4 : ¬ p 1 6 := fun t => c1124 h _x5 _x3 _x19 h3 t h1
  have h5 : p 2 4 := Classical.byContradiction (fun t => c3728 h t h4 h2 _x26 _x10 _x22 _x19 h0 _x7 _x6 _x5 _x4)
  have h6 : ¬ p 1 2 := fun t => c104 h _x5 _x3 _x19 h5 t h1
  have h7 : p 2 3 := Classical.byContradiction (fun t => c2355 h h4 h6 t _x22 h2 _x26)
  have h8 : ¬ p 2 5 := fun t => c1622 h _x6 _x5 t h7 _x19 h3
  have h9 : ¬ p 2 7 := fun t => c1824 h _x7 _x6 h3 _x19 h7 t
  exact c2391 h h4 h0 _x22 h9 h8 _x26
theorem c3730 (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x21 : ¬ p 3 6) (_x25 : ¬ p 4 7) (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c2323 h _x12 _x9 _x22 _x25 _x15 t)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c2547 h _x12 _x11 t _x25 _x22 _x21)
  exact c1560 h _x3 _x2 h0 _x26 h1 _x19
theorem c3731 (_x15 : ¬ p 2 4) (_x21 : ¬ p 3 6) (_x25 : ¬ p 4 7) (_x27 : p 5 7) (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 6 := fun t => c1970 h _x7 _x3 _x19 t _x26 _x27
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2241 h _x11 _x9 _x22 _x25 _x15 t)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c3730 h t _x15 _x21 _x25 _x11 _x26 _x22 _x19 _x9 _x3 _x2)
  have h3 : ¬ p 1 2 := fun t => c1010 h _x7 _x2 t h2 _x26 _x27
  have h4 : ¬ p 1 7 := fun t => c1014 h _x7 _x2 h1 _x26 h2 t
  exact c2285 h h4 h3 _x15 h0 _x21 _x22
theorem c3732 (_x27 : p 5 7) (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 7 := fun t => c1972 h _x6 _x3 _x19 t _x27 _x26
  have h1 : ¬ p 3 6 := fun t => c1994 h _x7 _x4 _x19 t _x26 _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c3731 h t h1 h0 _x27 _x11 _x26 _x22 _x19 _x9 _x7 _x3 _x2)
  have h3 : ¬ p 2 7 := fun t => c1924 h _x6 _x4 h2 t _x27 _x26
  have h4 : ¬ p 2 6 := fun t => c1922 h _x7 _x4 h2 t _x26 _x27
  exact c2315 h _x10 _x9 h1 h4 h3 h0
theorem c3733 (_x15 : ¬ p 2 4) (_x27 : ¬ p 5 7) (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x6 : p 0 6) (_x4 : p 0 4) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2247 h _x11 _x10 _x15 t _x22 _x27)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2243 h _x10 _x9 _x22 _x27 t _x15)
  exact c1606 h _x6 _x4 _x19 h0 h1 _x26
theorem c3734 (_x11 : ¬ p 1 5) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c3729 h t _x10 _x22 _x19 _x7 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h2 : ¬ p 5 7 := fun t => c3732 h t _x11 h0 _x10 _x22 _x19 h1 _x7 _x6 _x4 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c3733 h t h2 _x11 h0 _x10 _x22 _x19 h1 _x6 _x4)
  have h4 : ¬ p 3 6 := fun t => c1528 h _x5 _x2 h3 _x19 t h0
  have h5 : ¬ p 2 6 := fun t => c1576 h _x5 _x3 _x19 h3 t h0
  have h6 : p 4 6 := Classical.byContradiction (fun t => c2531 h _x11 _x10 t h4 _x22 h2)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c2387 h _x11 h1 h4 h5 t h2)
  exact c1952 h _x7 _x5 h0 h6 h3 h7
theorem c3735 (_x17 : p 2 6) (_x24 : ¬ p 4 6) (_x21 : ¬ p 3 6) (_x27 : ¬ p 5 7) (_x11 : p 1 5) (_x26 : p 5 6) (_x10 : ¬ p 1 4) (_x19 : p 3 4) (_x7 : p 0 7) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c1022 h _x7 _x2 _x17 _x26 _x11 t
  have h1 : ¬ p 3 5 := fun t => c1558 h _x4 _x2 _x17 _x26 t _x19
  exact c2529 h h0 _x10 _x24 _x21 h1 _x27
theorem c3736 (_x15 : ¬ p 2 4) (_x11 : p 1 5) (_x26 : p 5 6) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c3592 h _x11 _x9 _x26 t
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2243 h _x10 _x9 _x22 h0 t _x15)
  have h2 : ¬ p 3 6 := fun t => c1546 h _x4 _x2 h1 _x26 t _x19
  have h3 : ¬ p 4 6 := fun t => c1548 h _x3 _x2 h1 _x26 t _x19
  have h4 : ¬ p 2 6 := fun t => c3735 h t h3 h2 h0 _x11 _x26 _x10 _x19 _x7 _x4 _x2
  have h5 : p 2 7 := Classical.byContradiction (fun t => c2321 h _x10 _x9 _x22 t h4 h3)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c2325 h t _x10 _x15 h4 h2 _x22)
  exact c1024 h _x6 _x2 h5 h6 _x11 _x26
theorem c3737 (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h1 : p 5 6 := Classical.byContradiction (fun t => c3729 h t _x10 _x22 _x19 _x7 _x6 _x5 _x4 _x3 _x2)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c3734 h t _x10 _x22 _x19 _x7 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 5 7 := fun t => c3592 h h2 h0 h1 t
  have h4 : p 2 4 := Classical.byContradiction (fun t => c3736 h t h2 h1 _x10 _x22 _x19 h0 _x7 _x6 _x4 _x3 _x2)
  have h5 : ¬ p 1 2 := fun t => c766 h _x6 _x4 h4 t h2 h1
  have h6 : ¬ p 3 5 := fun t => c1526 h _x6 _x2 h4 _x19 t h1
  have h7 : ¬ p 3 6 := fun t => c1528 h _x5 _x2 h4 _x19 t h1
  have h8 : ¬ p 2 5 := fun t => c1574 h _x6 _x3 _x19 h4 t h1
  have h9 : ¬ p 2 6 := fun t => c1576 h _x5 _x3 _x19 h4 t h1
  have h10 : p 4 7 := Classical.byContradiction (fun t => c2187 h _x10 h5 h8 h6 _x22 t)
  have h11 : p 1 7 := Classical.byContradiction (fun t => c2361 h t h5 h9 h7 h6 h3)
  exact c860 h _x5 _x2 h4 h10 h11 h2
theorem c3738 (_x27 : p 5 7) (_x26 : p 5 6) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c3737 h t _x22 _x19 _x7 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 1 5 := fun t => c1118 h _x6 _x3 _x19 h0 t _x26
  have h2 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h3 : ¬ p 1 7 := fun t => c1240 h _x5 _x3 _x19 h0 t _x27
  have h4 : ¬ p 4 7 := fun t => c1972 h _x6 _x3 _x19 t _x27 _x26
  have h5 : ¬ p 3 6 := fun t => c1994 h _x7 _x4 _x19 t _x26 _x27
  have h6 : ¬ p 4 6 := fun t => c1970 h _x7 _x3 _x19 t _x26 _x27
  have h7 : p 3 5 := Classical.byContradiction (fun t => c2541 h h3 h1 t h5 h6 h4)
  have h8 : p 2 4 := Classical.byContradiction (fun t => c3731 h t h5 h4 _x27 h1 _x26 _x22 _x19 h2 _x7 _x3 _x2)
  exact c1646 h _x7 _x2 h8 _x19 h7 _x27
theorem c3739 (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x27 : ¬ p 5 7) (_x26 : p 5 6) (_x10 : p 1 4) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x6 : p 0 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 5 := fun t => c1560 h _x3 _x2 _x17 _x26 t _x19
  have h1 : ¬ p 1 2 := fun t => c222 h _x6 _x3 _x19 _x10 t _x17
  exact c2179 h _x9 h1 _x15 h0 _x27 _x22
theorem c3740 (_x15 : ¬ p 2 4) (_x26 : p 5 6) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c3738 h t _x26 _x22 _x19 _x7 _x6 _x5 _x4 _x3 _x2
  have h1 : p 1 4 := Classical.byContradiction (fun t => c3737 h t _x22 _x19 _x7 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 1 6 := fun t => c1120 h _x5 _x3 _x19 h1 t _x26
  have h3 : ¬ p 1 5 := fun t => c1118 h _x6 _x3 _x19 h1 t _x26
  have h4 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h5 : ¬ p 2 6 := fun t => c3739 h t _x15 h0 _x26 h1 _x22 _x19 h4 _x6 _x3 _x2
  have h6 : p 4 7 := Classical.byContradiction (fun t => c3601 h _x22 _x15 h5 h1 _x2 _x4 h3 h4 t _x26)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c2395 h h2 h4 _x22 h0 t h5)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c2411 h h2 h3 h0 _x22 t h5)
  exact c1742 h _x7 _x5 h7 h8 _x19 h6
theorem c3741 (_x26 : p 5 6) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c3737 h t _x22 _x19 _x7 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h2 : ¬ p 1 6 := fun t => c1120 h _x5 _x3 _x19 h0 t _x26
  have h3 : ¬ p 5 7 := fun t => c3738 h t _x26 _x22 _x19 _x7 _x6 _x5 _x4 _x3 _x2
  have h4 : p 2 4 := Classical.byContradiction (fun t => c3740 h t _x26 _x22 _x19 _x7 _x6 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 2 5 := fun t => c1574 h _x6 _x3 _x19 h4 t _x26
  have h6 : ¬ p 2 6 := fun t => c1576 h _x5 _x3 _x19 h4 t _x26
  exact c2395 h h2 h1 _x22 h3 h5 h6
theorem c3742 (_x15 : ¬ p 2 4) (_x11 : ¬ p 1 5) (_x27 : p 5 7) (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c1240 h _x5 _x3 _x19 _x10 t _x27
  have h1 : p 2 6 := Classical.byContradiction (fun t => c3712 h t _x15 h0 _x27 _x11 _x26 _x22 _x19 _x5 _x2)
  have h2 : ¬ p 1 6 := fun t => c200 h _x3 _x2 h1 t _x10 _x19
  have h3 : ¬ p 1 2 := fun t => c222 h _x6 _x3 _x19 _x10 t h1
  have h4 : ¬ p 4 7 := fun t => c3714 h t h1 h0 _x27 _x11 _x26 _x19 _x6 _x5 _x3 _x2
  have h5 : p 4 5 := Classical.byContradiction (fun t => c2513 h h2 _x9 _x22 h4 t _x26)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c2241 h _x11 _x9 _x22 h4 _x15 t)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c2287 h h2 h3 _x15 h4 _x22 t)
  exact c1592 h _x4 _x3 h7 h1 h6 h5
theorem c3743 (_x27 : p 5 7) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c3741 h t _x22 _x19 _x7 _x6 _x5 _x4 _x3 _x2
  have h1 : p 1 4 := Classical.byContradiction (fun t => c3737 h t _x22 _x19 _x7 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h3 : ¬ p 1 5 := fun t => c1238 h _x7 _x3 _x19 h1 t _x27
  have h4 : p 2 4 := Classical.byContradiction (fun t => c3742 h t h3 _x27 h0 h1 _x22 _x19 h2 _x6 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 2 5 := fun t => c1694 h _x7 _x3 _x19 h4 t _x27
  have h6 : ¬ p 2 7 := fun t => c1696 h _x5 _x3 _x19 h4 t _x27
  have h7 : p 2 6 := Classical.byContradiction (fun t => c2393 h h3 h2 _x22 h6 t h0)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c2391 h t h2 _x22 h6 h5 h0)
  exact c200 h _x3 _x2 h7 h8 h1 _x19
theorem c3744 (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x27 : ¬ p 5 7) (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x7 : p 0 7) (_x6 : p 0 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 6 := fun t => c200 h _x3 _x2 _x17 t _x10 _x19
  have h1 : ¬ p 1 2 := fun t => c222 h _x6 _x3 _x19 _x10 t _x17
  have h2 : p 4 7 := Classical.byContradiction (fun t => c2427 h h0 h1 _x15 t _x27 _x26)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2355 h h0 h1 t _x22 _x27 _x26)
  exact c1814 h _x7 _x6 _x17 h3 _x19 h2
theorem c3745 (_x15 : ¬ p 2 4) (_x27 : ¬ p 5 7) (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c3744 h t _x15 _x27 _x26 _x10 _x22 _x19 _x7 _x6 _x3 _x2
  have h1 : p 1 2 := Classical.byContradiction (fun t => c2367 h _x9 t h0 _x26 _x27 _x22)
  have h2 : ¬ p 2 7 := fun t => c342 h _x7 _x3 _x19 _x10 h1 t
  have h3 : ¬ p 3 6 := fun t => c174 h _x6 _x2 h1 _x10 _x19 t
  have h4 : p 1 5 := Classical.byContradiction (fun t => c2393 h t _x9 _x22 h2 h0 _x26)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c2597 h h2 _x15 t _x26 h3 _x22)
  exact c60 h _x3 _x2 h1 h4 h5 _x19
theorem c3746 (_x17 : p 2 6) (_x27 : ¬ p 5 7) (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 6 := fun t => c200 h _x3 _x2 _x17 t _x10 _x19
  have h1 : ¬ p 1 2 := fun t => c222 h _x6 _x3 _x19 _x10 t _x17
  have h2 : p 2 3 := Classical.byContradiction (fun t => c2355 h h0 h1 t _x22 _x27 _x26)
  have h3 : ¬ p 4 5 := fun t => c1632 h _x6 _x5 t _x19 h2 _x17
  have h4 : ¬ p 4 7 := fun t => c1814 h _x7 _x6 _x17 h2 _x19 t
  exact c2513 h h0 _x9 _x22 h4 h3 _x26
theorem c3747 (_x22 : ¬ p 3 7) (_x19 : p 3 4) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h1 : p 1 4 := Classical.byContradiction (fun t => c3737 h t _x22 _x19 _x7 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c3741 h t _x22 _x19 _x7 _x6 _x5 _x4 _x3 _x2
  have h3 : ¬ p 5 7 := fun t => c3743 h t _x22 _x19 _x7 _x6 _x5 _x4 _x3 _x2
  have h4 : p 2 4 := Classical.byContradiction (fun t => c3745 h t h3 h2 h1 _x22 _x19 h0 _x7 _x6 _x3 _x2)
  have h5 : ¬ p 2 6 := fun t => c3746 h t h3 h2 h1 _x22 _x19 h0 _x7 _x6 _x5 _x3 _x2
  have h6 : p 1 2 := Classical.byContradiction (fun t => c2367 h h0 t h5 h2 h3 _x22)
  have h7 : ¬ p 2 7 := fun t => c342 h _x7 _x3 _x19 h1 h6 t
  have h8 : ¬ p 1 5 := fun t => c104 h _x5 _x3 _x19 h4 h6 t
  exact c2393 h h8 h0 _x22 h7 h5 h2
theorem c3748 (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x26 : p 5 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x6 : p 0 6) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c1996 h _x6 _x4 _x19 _x22 t _x26
  have h1 : ¬ p 2 7 := fun t => c1804 h _x6 _x4 _x19 _x22 t _x17
  have h2 : ¬ p 3 5 := fun t => c1558 h _x4 _x2 _x17 _x26 t _x19
  exact c2235 h _x10 _x9 h2 h0 h1 _x15
theorem c3749 (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x27 : ¬ p 5 7) (_x23 : ¬ p 4 5) (_x26 : p 5 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x2 : p 0 2) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c2117 h _x11 _x9 t _x17 _x15 _x23)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c2459 h _x11 _x10 _x24 _x17 t _x27)
  exact c1844 h _x5 _x2 h1 _x22 h0 _x26
theorem c3750 (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x23 : ¬ p 4 5) (_x26 : p 5 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c1996 h _x6 _x4 _x19 _x22 t _x26
  have h1 : ¬ p 2 6 := fun t => c3748 h t _x15 _x26 _x10 _x22 _x19 _x9 _x6 _x4 _x2
  have h2 : p 1 5 := Classical.byContradiction (fun t => c3749 h t h1 _x15 _x24 h0 _x23 _x26 _x10 _x22 _x9 _x5 _x2)
  have h3 : ¬ p 1 7 := fun t => c1276 h _x5 _x4 _x19 _x22 t h2
  have h4 : p 1 6 := Classical.byContradiction (fun t => c2485 h h3 t h1 _x15 _x23 h0)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c2505 h h3 _x9 t _x24 _x23 h0)
  exact c1156 h _x5 _x4 _x19 h5 h4 h2
theorem c3751 (_x26 : p 5 6) (_x10 : ¬ p 1 4) (_x19 : p 3 4) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c3747 h t _x19 _x7 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h2 : ¬ p 4 5 := fun t => c2040 h _x7 _x6 _x26 t _x19 h0
  have h3 : ¬ p 4 6 := fun t => c2024 h _x7 _x5 _x26 t _x19 h0
  have h4 : p 2 4 := Classical.byContradiction (fun t => c3750 h t h3 h2 _x26 _x10 h0 _x19 h1 _x6 _x5 _x4 _x2)
  have h5 : ¬ p 3 5 := fun t => c1526 h _x6 _x2 h4 _x19 t _x26
  have h6 : ¬ p 2 5 := fun t => c1574 h _x6 _x3 _x19 h4 t _x26
  have h7 : ¬ p 2 6 := fun t => c1816 h _x7 _x6 t h4 _x19 h0
  exact c2111 h _x10 h1 h5 h6 h7 h3
theorem c3752 (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 5 := fun t => c1666 h _x4 _x2 t _x27 _x22 _x19
  have h1 : ¬ p 4 6 := fun t => c2026 h _x6 _x5 _x27 _x22 _x19 t
  have h2 : p 3 6 := Classical.byContradiction (fun t => c2123 h _x10 _x9 t _x26 h0 _x15)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2095 h _x10 _x9 t h0 _x26 h1)
  have h4 : ¬ p 2 6 := fun t => c1836 h _x5 _x2 t h2 _x22 _x27
  have h5 : ¬ p 4 7 := fun t => c2028 h _x6 _x5 _x27 t _x19 h2
  have h6 : ¬ p 2 7 := fun t => c1882 h _x6 _x5 _x27 t h3 h2
  have h7 : p 3 5 := Classical.byContradiction (fun t => c2115 h _x10 _x9 t _x26 h4 _x15)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c2465 h t _x10 h5 h6 h4 _x26)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c2461 h t _x10 h1 _x26 h0 h6)
  exact c1274 h _x7 _x4 _x19 h7 h8 h9
theorem c3753 (_x17 : p 2 6) (_x27 : ¬ p 5 7) (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 7 := fun t => c1804 h _x6 _x4 _x19 _x22 t _x17
  have h1 : ¬ p 4 6 := fun t => c1766 h _x7 _x2 _x17 t _x19 _x22
  have h2 : p 1 6 := Classical.byContradiction (fun t => c2451 h t _x10 _x15 h0 _x27 _x26)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c2235 h _x10 _x9 t _x27 h0 _x15)
  have h4 : ¬ p 1 7 := fun t => c1348 h _x6 _x4 _x19 _x22 t h2
  have h5 : ¬ p 1 5 := fun t => c440 h _x3 _x2 _x17 h2 t h3
  exact c2479 h h4 h5 _x26 h1 _x15 h0
theorem c3754 (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x19 : p 3 4) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c3751 h t _x10 _x19 _x7 _x6 _x5 _x4 _x3 _x2
  have h1 : p 3 7 := Classical.byContradiction (fun t => c3747 h t _x19 _x7 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h3 : ¬ p 5 7 := fun t => c3752 h t _x15 h0 _x10 h1 _x19 h2 _x7 _x6 _x5 _x4 _x2
  have h4 : ¬ p 2 6 := fun t => c3753 h t h3 _x15 h0 _x10 h1 _x19 h2 _x7 _x6 _x4 _x3 _x2
  have h5 : p 1 7 := Classical.byContradiction (fun t => c2449 h t _x10 _x15 h4 h0 h3)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c2115 h _x10 h2 t h0 h4 _x15)
  have h7 : ¬ p 1 2 := fun t => c298 h _x4 _x2 t h5 h1 _x19
  have h8 : ¬ p 1 6 := fun t => c1348 h _x6 _x4 _x19 h1 h5 t
  have h9 : p 4 7 := Classical.byContradiction (fun t => c2427 h h8 h7 _x15 t h3 h0)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c2451 h h8 _x10 _x15 t h3 h0)
  exact c1674 h _x5 _x2 h10 h9 _x19 h6
theorem c3755 (_x21 : ¬ p 3 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x16 : ¬ p 2 5) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c2387 h _x11 _x9 _x21 _x17 t _x27)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c2119 h _x10 _x9 _x21 _x17 _x16 t)
  exact c1670 h _x5 _x2 h0 _x22 _x19 h1
theorem c3756 (_x11 : ¬ p 1 5) (_x15 : p 2 4) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c1816 h _x7 _x6 t _x15 _x19 _x22
  have h1 : ¬ p 5 7 := fun t => c1648 h _x5 _x2 _x15 _x19 _x22 t
  have h2 : ¬ p 2 5 := fun t => c1744 h _x7 _x5 t _x15 _x19 _x22
  have h3 : p 3 6 := Classical.byContradiction (fun t => c3755 h t _x11 h0 h1 h2 _x10 _x22 _x19 _x9 _x5 _x2)
  have h4 : ¬ p 2 7 := fun t => c1820 h _x7 _x6 h3 _x19 _x15 t
  have h5 : ¬ p 4 6 := fun t => c1758 h _x7 _x2 _x15 t h3 _x22
  exact c2459 h _x11 _x10 h5 h0 h4 h1
theorem c3757 (_x10 : ¬ p 1 4) (_x19 : p 3 4) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c3747 h t _x19 _x7 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h2 : ¬ p 5 6 := fun t => c3751 h t _x10 _x19 _x7 _x6 _x5 _x4 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c3754 h t _x10 _x19 _x7 _x6 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 2 5 := fun t => c1744 h _x7 _x5 t h3 _x19 h0
  have h5 : ¬ p 5 7 := fun t => c1648 h _x5 _x2 h3 _x19 h0 t
  have h6 : ¬ p 2 6 := fun t => c1816 h _x7 _x6 t h3 _x19 h0
  have h7 : p 1 5 := Classical.byContradiction (fun t => c3756 h t h3 _x10 h0 _x19 h1 _x7 _x6 _x5 _x2)
  have h8 : ¬ p 1 7 := fun t => c1276 h _x5 _x4 _x19 h0 t h7
  have h9 : p 2 3 := Classical.byContradiction (fun t => c2377 h h8 h1 t h6 h2 h5)
  have h10 : p 4 6 := Classical.byContradiction (fun t => c2457 h h8 _x10 t h6 h4 h5)
  exact c1822 h _x7 _x6 h10 h3 h9 h0
theorem c3758 (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x11 : ¬ p 1 5) (_x10 : p 1 4) (_x22 : p 3 7) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 1 7 := fun t => c1240 h _x5 _x3 _x19 _x10 t _x27
  have h1 : ¬ p 5 6 := fun t => c1996 h _x6 _x4 _x19 _x22 _x27 t
  have h2 : ¬ p 4 6 := fun t => c2026 h _x6 _x5 _x27 _x22 _x19 t
  have h3 : p 2 7 := Classical.byContradiction (fun t => c2479 h h0 _x11 h1 h2 _x15 t)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c2091 h _x11 _x9 t _x15 h2 h1)
  exact c1728 h _x5 _x4 _x19 h4 h3 _x27
theorem c3759 (_x26 : p 5 6) (_x27 : ¬ p 5 7) (_x15 : ¬ p 2 4) (_x11 : ¬ p 1 5) (_x8 : ¬ p 1 2) (_x12 : ¬ p 1 6) (_x22 : p 3 7) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 5 := fun t => c2040 h _x7 _x6 _x26 t _x19 _x22
  have h1 : ¬ p 4 6 := fun t => c2024 h _x7 _x5 _x26 t _x19 _x22
  have h2 : p 2 7 := Classical.byContradiction (fun t => c2445 h _x12 _x8 t _x27 h0 h1)
  have h3 : ¬ p 3 6 := fun t => c1844 h _x5 _x2 h2 _x22 t _x26
  have h4 : ¬ p 2 6 := fun t => c1804 h _x6 _x4 _x19 _x22 h2 t
  exact c2117 h _x11 _x9 h3 h4 _x15 h0
theorem c3760 (_x17 : p 2 6) (_x25 : p 4 7) (_x26 : ¬ p 5 6) (_x27 : ¬ p 5 7) (_x8 : ¬ p 1 2) (_x22 : p 3 7) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 7 := fun t => c1804 h _x6 _x4 _x19 _x22 t _x17
  have h1 : ¬ p 3 6 := fun t => c1762 h _x7 _x2 _x17 t _x19 _x25
  exact c2375 h _x9 _x8 h0 _x27 _x26 h1
theorem c3761 (_x18 : p 2 7) (_x25 : p 4 7) (_x8 : ¬ p 1 2) (_x22 : p 3 7) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 5 := fun t => c1732 h _x5 _x4 _x19 _x22 _x18 t
  have h1 : ¬ p 4 5 := fun t => c1670 h _x5 _x2 _x18 _x22 _x19 t
  have h2 : ¬ p 4 6 := fun t => c1770 h _x6 _x2 _x18 _x22 _x19 t
  have h3 : ¬ p 3 6 := fun t => c1774 h _x6 _x2 _x18 _x25 _x19 t
  exact c2071 h _x9 _x8 h0 h1 h2 h3
theorem c3762 (_x27 : ¬ p 5 7) (_x15 : ¬ p 2 4) (_x2 : p 0 2) (_x11 : ¬ p 1 5) (_x8 : ¬ p 1 2) (_x12 : ¬ p 1 6) (_x22 : p 3 7) (_x19 : p 3 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) : False := by
  have h0 : ¬ p 5 6 := fun t => c3759 h t _x27 _x15 _x11 _x8 _x12 _x22 _x19 _x9 _x7 _x6 _x5 _x4 _x2
  have h1 : p 4 7 := Classical.byContradiction (fun t => c2427 h _x12 _x8 _x15 t _x27 h0)
  have h2 : ¬ p 2 6 := fun t => c3760 h t h1 h0 _x27 _x8 _x22 _x19 _x9 _x7 _x6 _x4 _x2
  have h3 : ¬ p 2 7 := fun t => c3761 h t h1 _x8 _x22 _x19 _x9 _x6 _x5 _x4 _x2
  have h4 : p 3 6 := Classical.byContradiction (fun t => c2375 h _x9 _x8 h3 _x27 h0 t)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c2481 h _x12 _x11 _x27 h3 _x15 t)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c2383 h _x12 _x9 t _x27 h3 h2)
  exact c2014 h _x7 _x5 h6 h4 h5 h1
theorem c3763 (_x15 : ¬ p 2 4) (_x19 : p 3 4) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c3747 h t _x19 _x7 _x6 _x5 _x4 _x3 _x2)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c3757 h t _x19 _x7 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 1 5 := fun t => c1288 h _x7 _x5 t h1 _x19 h0
  have h3 : ¬ p 1 2 := fun t => c294 h _x7 _x2 t h1 _x19 h0
  have h4 : ¬ p 1 6 := fun t => c1360 h _x7 _x6 t h1 _x19 h0
  have h5 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h6 : ¬ p 5 7 := fun t => c3758 h t _x15 h2 h1 h0 _x19 h5 _x6 _x5 _x4 _x3
  exact c3762 h h6 _x15 _x2 h2 h3 h4 h0 _x19 h5 _x7 _x6 _x5 _x4
theorem c3764 (_x19 : p 3 4) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h1 : p 3 7 := Classical.byContradiction (fun t => c3747 h t _x19 _x7 _x6 _x5 _x4 _x3 _x2)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c3757 h t _x19 _x7 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 1 2 := fun t => c294 h _x7 _x2 t h2 _x19 h1
  have h4 : ¬ p 1 5 := fun t => c1288 h _x7 _x5 t h2 _x19 h1
  have h5 : p 2 4 := Classical.byContradiction (fun t => c3763 h t _x19 _x7 _x6 _x5 _x4 _x3 _x2)
  have h6 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h5 h2 t h1
  have h7 : ¬ p 2 5 := fun t => c1744 h _x7 _x5 t h5 _x19 h1
  have h8 : ¬ p 5 7 := fun t => c1648 h _x5 _x2 h5 _x19 h1 t
  have h9 : ¬ p 2 6 := fun t => c1816 h _x7 _x6 t h5 _x19 h1
  have h10 : p 3 6 := Classical.byContradiction (fun t => c2385 h h6 h0 t h9 h7 h8)
  have h11 : ¬ p 5 6 := fun t => c1528 h _x5 _x2 h5 _x19 h10 t
  have h12 : ¬ p 2 7 := fun t => c1820 h _x7 _x6 h10 _x19 h5 t
  have h13 : ¬ p 4 6 := fun t => c1758 h _x7 _x2 h5 t h10 h1
  have h14 : ¬ p 4 7 := fun t => c1760 h _x6 _x2 h5 t h1 h10
  exact c2443 h h4 h3 h12 h14 h13 h11
theorem c3765 (_x23 : ¬ p 4 5) (_x21 : ¬ p 3 6) (_x14 : ¬ p 2 3) (_x11 : ¬ p 1 5) (_x25 : ¬ p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) (_x22 : ¬ p 3 7) (_x7 : p 0 7) (_x2 : p 0 2) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c2169 h _x11 t _x14 _x22 _x25 _x23)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c2547 h t _x11 _x23 _x25 _x22 _x21)
  exact c1010 h _x7 _x2 h0 h1 _x26 _x27
theorem c3766 (_x17 : p 2 6) (_x16 : p 2 5) (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x7 : p 0 7) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 7 := fun t => c3344 h _x15 t _x26 _x27
  have h1 : ¬ p 2 3 := fun t => c1850 h _x7 _x3 t _x17 _x26 _x27
  have h2 : ¬ p 3 6 := fun t => c1858 h _x7 _x3 t _x17 _x16 _x27
  have h3 : ¬ p 4 6 := fun t => c1930 h _x7 _x4 t _x17 _x16 _x27
  have h4 : p 4 5 := Classical.byContradiction (fun t => c3765 h t h2 h1 _x11 h0 _x26 _x27 _x22 _x7 _x2)
  have h5 : ¬ p 2 7 := fun t => c1928 h _x6 _x4 h4 _x27 t _x17
  have h6 : p 3 5 := Classical.byContradiction (fun t => c2251 h _x11 _x10 _x15 h5 _x22 t)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c2299 h _x10 t h5 _x22 h2 h3)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c2335 h t _x10 h3 h2 h1 h5)
  exact c584 h _x7 _x3 h6 _x16 h7 h8
theorem c3767 (_x26 : p 5 6) (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 7 := fun t => c3344 h _x15 t _x26 _x27
  have h1 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2241 h h1 _x9 _x22 h0 _x15 t)
  have h3 : ¬ p 2 6 := fun t => c3766 h t h2 h1 _x26 _x27 _x15 _x10 _x22 _x7 _x6 _x4 _x3 _x2
  have h4 : p 1 6 := Classical.byContradiction (fun t => c2323 h t _x9 _x22 h0 _x15 h3)
  have h5 : ¬ p 1 2 := fun t => c1010 h _x7 _x2 t h4 _x26 _x27
  have h6 : p 4 6 := Classical.byContradiction (fun t => c2295 h _x9 h5 h3 t h0 _x22)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c2181 h h1 h5 _x15 h0 _x22 t)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c2291 h _x10 h5 h3 t _x22 h0)
  exact c2002 h _x7 _x4 h6 h8 h7 _x27
theorem c3768 (_x18 : p 2 7) (_x17 : p 2 6) (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 4 5 := fun t => c1928 h _x6 _x4 t _x27 _x18 _x17
  have h1 : ¬ p 4 6 := fun t => c1932 h _x5 _x4 t _x17 _x18 _x27
  have h2 : ¬ p 3 6 := fun t => c1860 h _x5 _x3 t _x17 _x18 _x27
  have h3 : p 1 7 := Classical.byContradiction (fun t => c2545 h t _x11 h0 h1 h2 _x22)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c2055 h _x11 t _x15 _x19 h2 _x26)
  exact c1042 h _x6 _x5 _x27 h3 h4 _x17
theorem c3769 (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c2103 h _x11 _x9 _x19 _x15 t _x26)
  have h1 : ¬ p 2 7 := fun t => c3768 h t h0 _x11 _x26 _x27 _x15 _x22 _x19 _x6 _x5 _x4 _x3
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2259 h _x11 _x10 _x19 _x22 h1 t)
  have h3 : ¬ p 4 7 := fun t => c1940 h _x6 _x4 t _x27 h2 h0
  have h4 : ¬ p 3 6 := fun t => c1858 h _x7 _x3 t h0 h2 _x27
  exact c2537 h _x11 _x10 h3 _x22 h4 _x26
theorem c3770 (_x17 : p 2 6) (_x11 : p 1 5) (_x26 : ¬ p 5 6) (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 2 := fun t => c1050 h _x7 _x6 _x17 t _x11 _x27
  have h1 : ¬ p 1 6 := fun t => c1018 h _x7 _x2 _x17 t _x11 _x27
  have h2 : p 3 5 := Classical.byContradiction (fun t => c2053 h h1 h0 _x15 _x19 t _x26)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c2101 h h1 _x9 _x19 _x15 t _x26)
  have h4 : ¬ p 4 6 := fun t => c1584 h _x4 _x3 h2 h3 _x17 t
  have h5 : ¬ p 2 7 := fun t => c1856 h _x6 _x3 h2 _x27 t _x17
  exact c2319 h h1 _x9 _x22 h5 _x15 h4
theorem c3771 (_x18 : p 2 7) (_x20 : p 3 5) (_x17 : ¬ p 2 6) (_x11 : p 1 5) (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x6 : p 0 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 6 := fun t => c1028 h _x6 _x2 _x18 _x27 _x11 t
  have h1 : ¬ p 1 7 := fun t => c560 h _x3 _x2 _x18 t _x11 _x20
  exact c2343 h h1 h0 _x17 _x15 _x19 _x22
theorem c3772 (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 4 := fun t => c3764 h t _x7 _x6 _x5 _x4 _x3 _x2
  have h1 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h2 : ¬ p 5 6 := fun t => c3767 h t _x27 _x15 _x10 _x22 h1 _x7 _x6 _x4 _x3 _x2
  have h3 : p 1 5 := Classical.byContradiction (fun t => c3769 h t h2 _x27 _x15 _x10 _x22 h0 h1 _x7 _x6 _x5 _x4 _x3)
  have h4 : ¬ p 2 6 := fun t => c3770 h t h3 h2 _x27 _x15 _x22 h0 h1 _x7 _x6 _x4 _x3 _x2
  have h5 : p 3 5 := Classical.byContradiction (fun t => c2115 h _x10 h1 t h2 h4 _x15)
  have h6 : ¬ p 2 7 := fun t => c3771 h t h5 h4 h3 _x27 _x15 _x22 h0 _x6 _x3 _x2
  have h7 : p 1 6 := Classical.byContradiction (fun t => c2331 h t _x10 h0 _x22 h6 h4)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c2321 h _x10 h1 _x22 h6 h4 t)
  exact c1474 h _x7 _x4 h8 h7 h3 _x27
theorem c3773 (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x27 : ¬ p 5 7) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2243 h _x10 _x9 _x22 _x27 t _x15)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c2175 h _x11 t _x15 _x19 _x22 _x27)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c2247 h _x11 _x10 _x15 t _x22 _x27)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c2223 h _x11 _x9 _x19 _x15 t _x27)
  have h4 : ¬ p 1 7 := fun t => c1056 h _x7 _x6 _x26 h0 h1 t
  have h5 : ¬ p 4 6 := fun t => c1568 h _x4 _x3 h2 h0 _x26 t
  have h6 : ¬ p 3 5 := fun t => c1896 h _x7 _x6 _x26 t h2 h3
  have h7 : ¬ p 3 6 := fun t => c1880 h _x7 _x5 _x26 t h2 h3
  exact c2529 h h4 _x10 h5 h7 h6 _x27
theorem c3774 (_x18 : p 2 7) (_x17 : p 2 6) (_x11 : p 1 5) (_x26 : p 5 6) (_x27 : ¬ p 5 7) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x4 : p 0 4) : False := by
  have h0 : ¬ p 1 2 := fun t => c1054 h _x7 _x6 _x26 _x11 t _x18
  have h1 : ¬ p 4 5 := fun t => c1926 h _x7 _x4 t _x26 _x17 _x18
  exact c2179 h _x9 h0 _x15 h1 _x27 _x22
theorem c3775 (_x17 : p 2 6) (_x11 : p 1 5) (_x26 : p 5 6) (_x27 : ¬ p 5 7) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2243 h _x10 _x9 _x22 _x27 t _x15)
  have h1 : ¬ p 2 7 := fun t => c3774 h t _x17 _x11 _x26 _x27 _x15 _x22 _x9 _x7 _x6 _x4
  have h2 : p 3 5 := Classical.byContradiction (fun t => c2235 h _x10 _x9 t _x27 h1 _x15)
  have h3 : ¬ p 1 6 := fun t => c440 h _x3 _x2 _x17 t _x11 h2
  have h4 : ¬ p 4 6 := fun t => c1584 h _x4 _x3 h2 h0 _x17 t
  have h5 : ¬ p 1 2 := fun t => c462 h _x6 _x3 h2 _x11 t _x17
  exact c2297 h h3 h5 h1 _x22 _x19 h4
theorem c3776 (_x18 : p 2 7) (_x17 : ¬ p 2 6) (_x11 : p 1 5) (_x26 : p 5 6) (_x16 : p 2 5) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c1024 h _x6 _x2 _x18 t _x11 _x26
  have h1 : ¬ p 4 7 := fun t => c1936 h _x6 _x4 t _x18 _x16 _x26
  have h2 : ¬ p 3 6 := fun t => c1862 h _x7 _x3 t _x26 _x16 _x18
  exact c2313 h h0 _x9 h2 _x17 _x15 h1
theorem c3777 (_x26 : p 5 6) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h1 : ¬ p 5 7 := fun t => c3772 h t _x15 _x10 _x22 _x7 _x6 _x5 _x4 _x3 _x2
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2243 h _x10 h0 _x22 h1 t _x15)
  have h3 : ¬ p 3 4 := fun t => c3764 h t _x7 _x6 _x5 _x4 _x3 _x2
  have h4 : p 1 5 := Classical.byContradiction (fun t => c3773 h t _x26 h1 _x15 _x10 _x22 h3 h0 _x7 _x6 _x5 _x4 _x3)
  have h5 : ¬ p 2 6 := fun t => c3775 h t h4 _x26 h1 _x15 _x10 _x22 h3 h0 _x7 _x6 _x4 _x3 _x2
  have h6 : ¬ p 2 7 := fun t => c3776 h t h5 h4 _x26 h2 _x15 h0 _x7 _x6 _x4 _x3 _x2
  have h7 : p 1 6 := Classical.byContradiction (fun t => c2331 h t _x10 h3 _x22 h6 h5)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c2321 h _x10 h0 _x22 h6 h5 t)
  exact c744 h _x4 _x2 h2 h4 h7 h8
theorem c3778 (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 4 := fun t => c3764 h t _x7 _x6 _x5 _x4 _x3 _x2
  have h1 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h2 : ¬ p 5 7 := fun t => c3772 h t _x15 _x10 _x22 _x7 _x6 _x5 _x4 _x3 _x2
  have h3 : p 2 5 := Classical.byContradiction (fun t => c2243 h _x10 h1 _x22 h2 t _x15)
  have h4 : ¬ p 5 6 := fun t => c3777 h t _x15 _x10 _x22 _x7 _x6 _x5 _x4 _x3 _x2
  have h5 : p 1 6 := Classical.byContradiction (fun t => c2523 h t _x10 h0 _x22 h2 h4)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c2519 h _x10 h1 _x22 h2 h4 t)
  have h7 : ¬ p 1 5 := fun t => c744 h _x4 _x2 h3 t h5 h6
  have h8 : ¬ p 1 2 := fun t => c778 h _x5 _x4 h6 h5 t h3
  exact c2175 h h7 h8 _x15 h0 _x22 h2
theorem c3779 (_x26 : p 5 6) (_x27 : p 5 7) (_x15 : p 2 4) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 6 := fun t => c1898 h _x7 _x2 _x15 t _x26 _x27
  have h1 : ¬ p 2 7 := fun t => c1924 h _x6 _x4 _x15 t _x27 _x26
  have h2 : ¬ p 2 6 := fun t => c1922 h _x7 _x4 _x15 t _x26 _x27
  exact c2321 h _x10 _x9 _x22 h1 h2 h0
theorem c3780 (_x17 : p 2 6) (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x27 : p 5 7) (_x15 : p 2 4) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 4 7 := fun t => c1956 h _x6 _x5 _x27 t _x15 _x17
  have h1 : p 3 6 := Classical.byContradiction (fun t => c2537 h _x11 _x10 h0 _x22 t _x26)
  have h2 : ¬ p 2 5 := fun t => c1858 h _x7 _x3 h1 _x17 t _x27
  have h3 : ¬ p 2 7 := fun t => c1860 h _x5 _x3 h1 _x17 t _x27
  exact c2259 h _x11 _x10 _x19 _x22 h3 h2
theorem c3781 (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x27 : p 5 7) (_x15 : p 2 4) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 2 6 := fun t => c3780 h t _x11 _x26 _x27 _x15 _x10 _x22 _x19 _x7 _x6 _x5 _x3
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2135 h _x11 _x10 _x19 t h0 _x26)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c2393 h _x11 _x9 _x22 t h0 _x26)
  have h3 : ¬ p 4 7 := fun t => c1684 h _x5 _x3 h1 _x15 t _x27
  have h4 : ¬ p 3 6 := fun t => c1882 h _x6 _x5 _x27 h2 h1 t
  exact c2537 h _x11 _x10 h3 _x22 h4 _x26
theorem c3782 (_x17 : p 2 6) (_x11 : p 1 5) (_x26 : ¬ p 5 6) (_x27 : p 5 7) (_x15 : p 2 4) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 7 := fun t => c1956 h _x6 _x5 _x27 t _x15 _x17
  have h1 : ¬ p 4 5 := fun t => c1958 h _x7 _x6 _x17 _x15 t _x27
  have h2 : ¬ p 1 6 := fun t => c1018 h _x7 _x2 _x17 t _x11 _x27
  exact c2513 h h2 _x9 _x22 h0 h1 _x26
theorem c3783 (_x27 : p 5 7) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c3778 h t _x10 _x22 _x7 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 3 4 := fun t => c3764 h t _x7 _x6 _x5 _x4 _x3 _x2
  have h2 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h3 : ¬ p 5 6 := fun t => c3779 h t _x27 h0 _x10 _x22 h2 _x7 _x6 _x4 _x2
  have h4 : p 1 5 := Classical.byContradiction (fun t => c3781 h t h3 _x27 h0 _x10 _x22 h1 h2 _x7 _x6 _x5 _x3)
  have h5 : ¬ p 1 2 := fun t => c886 h _x7 _x4 h0 t h4 _x27
  have h6 : ¬ p 2 6 := fun t => c3782 h t h4 h3 _x27 h0 _x22 h2 _x7 _x6 _x5 _x2
  have h7 : p 3 5 := Classical.byContradiction (fun t => c2085 h _x10 h5 h6 h3 t h1)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c2087 h h2 h5 h6 h3 t h1)
  have h9 : ¬ p 4 7 := fun t => c1656 h _x3 _x2 h0 t _x27 h7
  have h10 : ¬ p 3 6 := fun t => c1530 h _x6 _x2 h0 h8 h7 t
  exact c2291 h _x10 h5 h6 h10 _x22 h9
theorem c3784 (_x24 : ¬ p 4 6) (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x27 : ¬ p 5 7) (_x15 : p 2 4) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c2553 h t _x11 _x27 _x22 _x19 _x24)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c2531 h _x11 _x10 _x24 t _x22 _x27)
  have h2 : ¬ p 1 2 := fun t => c768 h _x5 _x4 _x15 t h0 _x26
  have h3 : ¬ p 2 5 := fun t => c1596 h _x4 _x3 h1 _x26 t _x15
  exact c2193 h _x10 h2 h3 _x27 _x22 _x19
theorem c3785 (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x27 : ¬ p 5 7) (_x15 : p 2 4) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x7 : p 0 7) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c3784 h t _x11 _x26 _x27 _x15 _x10 _x22 _x19 _x5 _x4 _x3)
  have h1 : ¬ p 2 7 := fun t => c1952 h _x7 _x5 _x26 h0 _x15 t
  have h2 : ¬ p 2 3 := fun t => c1564 h _x5 _x3 t _x15 h0 _x26
  exact c2255 h _x11 _x10 _x19 h2 h1 _x27
theorem c3786 (_x26 : p 5 6) (_x27 : ¬ p 5 7) (_x15 : p 2 4) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c3785 h t _x26 _x27 _x15 _x10 _x22 _x19 _x7 _x5 _x4 _x3)
  have h1 : ¬ p 1 2 := fun t => c766 h _x6 _x4 _x15 t h0 _x26
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2193 h _x10 h1 t _x27 _x22 _x19)
  have h3 : ¬ p 4 7 := fun t => c1966 h _x7 _x6 _x26 h2 _x15 t
  have h4 : ¬ p 3 6 := fun t => c1596 h _x4 _x3 t _x26 h2 _x15
  have h5 : ¬ p 1 6 := fun t => c770 h _x6 _x4 _x15 h2 h0 t
  have h6 : p 2 6 := Classical.byContradiction (fun t => c2291 h _x10 h1 t h4 _x22 h3)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c2539 h h5 _x10 h3 _x27 t h4)
  exact c1588 h _x4 _x3 h7 _x26 h6 _x15
theorem c3787 (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 4 := fun t => c3764 h t _x7 _x6 _x5 _x4 _x3 _x2
  have h1 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h2 : p 2 4 := Classical.byContradiction (fun t => c3778 h t _x10 _x22 _x7 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 5 7 := fun t => c3783 h t _x10 _x22 _x7 _x6 _x5 _x4 _x3 _x2
  have h4 : ¬ p 5 6 := fun t => c3786 h t h3 h2 _x10 _x22 h0 _x7 _x6 _x5 _x4 _x3
  have h5 : p 1 6 := Classical.byContradiction (fun t => c2523 h t _x10 h0 _x22 h3 h4)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c2519 h _x10 h1 _x22 h3 h4 t)
  have h7 : ¬ p 1 7 := fun t => c942 h _x7 _x2 h2 h6 h5 t
  have h8 : p 3 6 := Classical.byContradiction (fun t => c2521 h h7 _x10 h0 t h4 h3)
  have h9 : ¬ p 3 5 := fun t => c1534 h _x5 _x2 h2 h6 h8 t
  have h10 : ¬ p 2 7 := fun t => c1790 h _x7 _x3 h8 h6 h2 t
  have h11 : ¬ p 1 2 := fun t => c226 h _x4 _x3 h8 h5 t h2
  exact c2205 h _x10 h11 h10 h3 h9 h0
theorem c3788 (_x26 : p 5 6) (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x10 : p 1 4) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 7 := fun t => c3344 h _x15 t _x26 _x27
  have h1 : ¬ p 1 6 := fun t => c1466 h _x7 _x4 _x10 t _x26 _x27
  have h2 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h3 : ¬ p 1 7 := fun t => c1468 h _x6 _x4 _x10 t _x27 _x26
  have h4 : p 2 6 := Classical.byContradiction (fun t => c3601 h _x22 _x15 t _x10 _x2 _x4 h2 _x9 h0 _x26)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c2241 h h2 _x9 _x22 h0 _x15 t)
  have h6 : ¬ p 2 3 := fun t => c1850 h _x7 _x3 t h4 _x26 _x27
  have h7 : ¬ p 3 6 := fun t => c1858 h _x7 _x3 t h4 h5 _x27
  exact c2345 h h3 h1 h7 h6 _x15 h0
theorem c3789 (_x11 : ¬ p 1 5) (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h1 : p 1 4 := Classical.byContradiction (fun t => c3787 h t _x22 _x7 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c3788 h t _x27 _x15 h1 _x22 h0 _x7 _x6 _x4 _x3 _x2
  have h3 : ¬ p 3 4 := fun t => c3764 h t _x7 _x6 _x5 _x4 _x3 _x2
  have h4 : p 2 6 := Classical.byContradiction (fun t => c2103 h _x11 h0 h3 _x15 t h2)
  have h5 : ¬ p 2 7 := fun t => c3768 h t h4 _x11 h2 _x27 _x15 _x22 h3 _x6 _x5 _x4 _x3
  have h6 : p 4 5 := Classical.byContradiction (fun t => c2237 h _x11 h0 _x22 h5 _x15 t)
  have h7 : ¬ p 1 6 := fun t => c1502 h _x7 _x6 t h1 h6 _x27
  have h8 : ¬ p 1 2 := fun t => c790 h _x6 _x5 h6 h1 t h4
  have h9 : ¬ p 4 6 := fun t => c1906 h _x7 _x2 h4 t h6 _x27
  exact c2297 h h7 h8 h5 _x22 h3 h9
theorem c3790 (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c3787 h t _x22 _x7 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 3 4 := fun t => c3764 h t _x7 _x6 _x5 _x4 _x3 _x2
  have h2 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h3 : ¬ p 5 6 := fun t => c3788 h t _x27 _x15 h0 _x22 h2 _x7 _x6 _x4 _x3 _x2
  have h4 : p 1 5 := Classical.byContradiction (fun t => c3789 h t _x27 _x15 _x22 _x7 _x6 _x5 _x4 _x3 _x2)
  have h5 : ¬ p 2 7 := fun t => c876 h _x4 _x2 t _x27 h4 h0
  have h6 : ¬ p 4 6 := fun t => c1506 h _x7 _x6 t h0 h4 _x27
  have h7 : ¬ p 2 6 := fun t => c3770 h t h4 h3 _x27 _x15 _x22 h1 h2 _x7 _x6 _x4 _x3 _x2
  have h8 : p 4 5 := Classical.byContradiction (fun t => c2639 h h5 h7 h3 t h1 _x22)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c2319 h t h2 _x22 h5 _x15 h6)
  exact c1502 h _x7 _x6 h9 h0 h8 _x27
theorem c3791 (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x27 : ¬ p 5 7) (_x15 : ¬ p 2 4) (_x10 : p 1 4) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c2175 h _x11 t _x15 _x19 _x22 _x27)
  have h1 : ¬ p 2 5 := fun t => c758 h _x6 _x4 _x10 h0 t _x26
  have h2 : ¬ p 4 6 := fun t => c724 h _x5 _x2 h0 _x10 t _x26
  have h3 : ¬ p 2 6 := fun t => c760 h _x5 _x4 _x10 h0 t _x26
  exact c2107 h _x11 _x9 _x19 h2 h3 h1
theorem c3792 (_x26 : p 5 6) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c3790 h t _x15 _x22 _x7 _x6 _x5 _x4 _x3 _x2
  have h1 : p 1 4 := Classical.byContradiction (fun t => c3787 h t _x22 _x7 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 3 4 := fun t => c3764 h t _x7 _x6 _x5 _x4 _x3 _x2
  have h3 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h4 : p 1 5 := Classical.byContradiction (fun t => c3791 h t _x26 h0 _x15 h1 _x22 h2 h3 _x6 _x5 _x4 _x2)
  have h5 : ¬ p 2 6 := fun t => c756 h _x4 _x2 t _x26 h4 h1
  have h6 : ¬ p 4 7 := fun t => c1510 h _x7 _x6 _x26 h4 h1 t
  have h7 : ¬ p 3 6 := fun t => c1140 h _x4 _x3 t _x26 h4 h1
  have h8 : p 4 5 := Classical.byContradiction (fun t => c2599 h h5 _x15 t h0 _x22 h7)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c2313 h t h3 h7 h5 _x15 h6)
  exact c1512 h _x7 _x6 _x26 h8 h1 h9
theorem c3793 (_x11 : ¬ p 1 5) (_x17 : p 2 6) (_x27 : ¬ p 5 7) (_x15 : ¬ p 2 4) (_x10 : p 1 4) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c2175 h _x11 t _x15 _x19 _x22 _x27)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c2223 h _x11 _x9 _x19 _x15 t _x27)
  have h2 : ¬ p 4 5 := fun t => c910 h _x7 _x5 t _x10 h0 h1
  have h3 : ¬ p 3 6 := fun t => c228 h _x4 _x3 t _x17 h0 _x10
  have h4 : ¬ p 1 6 := fun t => c958 h _x7 _x4 _x10 t _x17 h1
  have h5 : ¬ p 1 7 := fun t => c960 h _x6 _x4 _x10 t h1 _x17
  exact c2557 h h5 h4 h3 _x19 h2 _x27
theorem c3794 (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c3787 h t _x22 _x7 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 3 4 := fun t => c3764 h t _x7 _x6 _x5 _x4 _x3 _x2
  have h2 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h3 : ¬ p 5 7 := fun t => c3790 h t _x15 _x22 _x7 _x6 _x5 _x4 _x3 _x2
  have h4 : ¬ p 5 6 := fun t => c3792 h t _x15 _x22 _x7 _x6 _x5 _x4 _x3 _x2
  have h5 : p 2 6 := Classical.byContradiction (fun t => c2595 h t _x15 h1 _x22 h3 h4)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c3793 h t h5 h3 _x15 h0 _x22 h1 h2 _x7 _x6 _x5 _x4 _x3)
  have h7 : ¬ p 4 6 := fun t => c754 h _x5 _x2 h5 t h0 h6
  have h8 : ¬ p 2 5 := fun t => c762 h _x6 _x4 h0 h6 t h5
  have h9 : p 1 7 := Classical.byContradiction (fun t => c2497 h t h2 h1 h7 h4 h3)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c2591 h _x15 t _x22 h3 h4 h7)
  have h11 : p 2 7 := Classical.byContradiction (fun t => c2623 h t h8 h4 h7 h1 _x22)
  exact c580 h _x5 _x3 h10 h11 h9 h6
theorem c3795 (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x27 : p 5 7) (_x15 : p 2 4) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 6 := fun t => c1898 h _x7 _x2 _x15 t _x26 _x27
  have h1 : ¬ p 2 7 := fun t => c1924 h _x6 _x4 _x15 t _x27 _x26
  have h2 : ¬ p 2 6 := fun t => c1922 h _x7 _x4 _x15 t _x26 _x27
  exact c2309 h _x13 _x9 _x19 h0 h2 h1
theorem c3796 (_x27 : p 5 7) (_x22 : ¬ p 3 7) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c3794 h t _x22 _x7 _x6 _x5 _x4 _x3 _x2)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c3787 h t _x22 _x7 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 3 4 := fun t => c3764 h t _x7 _x6 _x5 _x4 _x3 _x2
  have h3 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h4 : ¬ p 1 7 := fun t => c856 h _x5 _x2 h0 h1 t _x27
  have h5 : ¬ p 1 5 := fun t => c854 h _x7 _x2 h0 h1 t _x27
  have h6 : ¬ p 5 6 := fun t => c3795 h t h4 _x27 h0 h2 h3 _x7 _x6 _x4 _x2
  have h7 : p 4 6 := Classical.byContradiction (fun t => c2551 h h4 h5 h6 t h2 _x22)
  have h8 : ¬ p 2 5 := fun t => c1962 h _x7 _x6 h7 h0 t _x27
  have h9 : ¬ p 2 7 := fun t => c1954 h _x6 _x5 _x27 t h0 h7
  have h10 : p 1 6 := Classical.byContradiction (fun t => c2391 h t h3 _x22 h9 h8 h6)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c2389 h h4 h3 t h6 h8 h9)
  exact c192 h _x3 _x2 h0 h1 h10 h11
theorem c3797 (_x26 : p 5 6) (_x27 : ¬ p 5 7) (_x15 : p 2 4) (_x10 : p 1 4) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 5 := fun t => c734 h _x6 _x2 _x15 _x10 t _x26
  have h1 : ¬ p 1 6 := fun t => c736 h _x5 _x2 _x15 _x10 t _x26
  have h2 : p 4 6 := Classical.byContradiction (fun t => c2553 h h1 h0 _x27 _x22 _x19 t)
  have h3 : ¬ p 3 5 := fun t => c1536 h _x3 _x2 _x15 h2 _x26 t
  have h4 : ¬ p 2 7 := fun t => c1952 h _x7 _x5 _x26 h2 _x15 t
  have h5 : ¬ p 2 3 := fun t => c1564 h _x5 _x3 t _x15 h2 _x26
  have h6 : ¬ p 1 7 := fun t => c1496 h _x7 _x5 _x26 h2 _x10 t
  have h7 : ¬ p 1 2 := fun t => c724 h _x5 _x2 t _x10 h2 _x26
  have h8 : p 3 6 := Classical.byContradiction (fun t => c2373 h h1 h7 h4 _x27 h3 t)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2279 h h6 h0 t _x19 h5 h4)
  exact c1532 h _x3 _x2 _x15 h9 _x26 h8
theorem c3798 (_x18 : p 2 7) (_x24 : p 4 6) (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x7 : p 0 7) (_x5 : p 0 5) (_x4 : p 0 4) : False := by
  have h0 : ¬ p 1 6 := fun t => c958 h _x7 _x4 _x10 t _x17 _x18
  have h1 : ¬ p 4 5 := fun t => c1946 h _x7 _x5 t _x24 _x17 _x18
  exact c2567 h _x13 h0 _x26 h1 _x19 _x22
theorem c3799 (_x12 : p 1 6) (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x15 : p 2 4) (_x10 : p 1 4) (_x19 : ¬ p 3 4) (_x7 : p 0 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c192 h _x3 _x2 _x15 _x10 _x12 t
  have h1 : ¬ p 4 7 := fun t => c946 h _x7 _x2 _x17 _x12 _x10 t
  exact c2549 h _x13 _x11 _x26 h0 _x19 h1
theorem c3800 (_x17 : p 2 6) (_x11 : ¬ p 1 5) (_x22 : ¬ p 3 7) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 4 := fun t => c3764 h t _x7 _x6 _x5 _x4 _x3 _x2
  have h1 : p 1 4 := Classical.byContradiction (fun t => c3787 h t _x22 _x7 _x6 _x5 _x4 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c3794 h t _x22 _x7 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 5 7 := fun t => c3796 h t _x22 _x7 _x6 _x5 _x4 _x3 _x2
  have h4 : ¬ p 5 6 := fun t => c3797 h t h3 h2 h1 _x22 h0 _x7 _x6 _x5 _x3 _x2
  have h5 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h6 : ¬ p 1 7 := fun t => c980 h _x7 _x6 _x17 h2 h1 t
  have h7 : p 4 6 := Classical.byContradiction (fun t => c2497 h h6 h5 h0 t h4 h3)
  have h8 : ¬ p 2 7 := fun t => c3798 h t h7 h6 _x17 h4 h1 _x22 h0 _x7 _x5 _x4
  have h9 : ¬ p 1 6 := fun t => c3799 h t h6 _x17 _x11 h4 h2 h1 h0 _x7 _x3 _x2
  have h10 : p 4 7 := Classical.byContradiction (fun t => c2499 h h9 h5 h0 t h3 h4)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c2391 h h9 h5 _x22 h8 t h4)
  exact c1942 h _x7 _x5 h11 _x17 h7 h10
theorem c3801 (_x11 : ¬ p 1 5) (_x22 : ¬ p 3 7) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 4 := fun t => c3764 h t _x7 _x6 _x5 _x4 _x3 _x2
  have h1 : p 1 4 := Classical.byContradiction (fun t => c3787 h t _x22 _x7 _x6 _x5 _x4 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c3794 h t _x22 _x7 _x6 _x5 _x4 _x3 _x2)
  have h3 : ¬ p 5 7 := fun t => c3796 h t _x22 _x7 _x6 _x5 _x4 _x3 _x2
  have h4 : ¬ p 5 6 := fun t => c3797 h t h3 h2 h1 _x22 h0 _x7 _x6 _x5 _x3 _x2
  have h5 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h6 : ¬ p 2 6 := fun t => c3800 h t _x11 _x22 _x7 _x6 _x5 _x4 _x3 _x2
  have h7 : p 1 2 := Classical.byContradiction (fun t => c2367 h h5 t h6 h4 h3 _x22)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c2393 h _x11 h5 _x22 t h6 h4)
  have h9 : ¬ p 4 5 := fun t => c910 h _x7 _x5 t h1 h7 h8
  have h10 : ¬ p 1 6 := fun t => c976 h _x7 _x6 t h1 h2 h8
  have h11 : ¬ p 4 6 := fun t => c982 h _x7 _x6 t h1 h7 h8
  exact c2517 h h10 h5 _x22 h3 h9 h11
theorem c3802 (_x22 : ¬ p 3 7) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 4 := fun t => c3764 h t _x7 _x6 _x5 _x4 _x3 _x2
  have h1 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h2 : p 1 4 := Classical.byContradiction (fun t => c3787 h t _x22 _x7 _x6 _x5 _x4 _x3 _x2)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c3794 h t _x22 _x7 _x6 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 5 7 := fun t => c3796 h t _x22 _x7 _x6 _x5 _x4 _x3 _x2
  have h5 : ¬ p 5 6 := fun t => c3797 h t h4 h3 h2 _x22 h0 _x7 _x6 _x5 _x3 _x2
  have h6 : p 1 5 := Classical.byContradiction (fun t => c3801 h t _x22 _x7 _x6 _x5 _x4 _x3 _x2)
  have h7 : ¬ p 3 5 := fun t => c72 h _x3 _x2 h3 h2 h6 t
  have h8 : ¬ p 2 7 := fun t => c904 h _x7 _x5 h6 h2 h3 t
  have h9 : ¬ p 2 6 := fun t => c784 h _x6 _x5 h6 h2 h3 t
  have h10 : p 4 5 := Classical.byContradiction (fun t => c2639 h h8 h9 h5 t h0 _x22)
  have h11 : p 1 6 := Classical.byContradiction (fun t => c2383 h t h1 h7 h4 h8 h9)
  exact c738 h _x6 _x2 h3 h10 h6 h11
theorem c3803 (_x26 : p 5 6) (_x10 : ¬ p 1 4) (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c1840 h _x3 _x2 t _x26 _x27 _x22
  have h1 : ¬ p 4 7 := fun t => c3344 h _x15 t _x26 _x27
  have h2 : ¬ p 2 3 := fun t => c1828 h _x6 _x2 t _x22 _x27 _x26
  have h3 : ¬ p 4 6 := fun t => c1992 h _x4 _x3 _x22 _x27 _x26 t
  have h4 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h5 : p 3 5 := Classical.byContradiction (fun t => c2145 h h4 _x10 h3 h0 h2 t)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c2305 h t _x9 h2 h0 h3 h1)
  have h7 : ¬ p 2 7 := fun t => c1842 h _x6 _x2 t _x22 h5 _x26
  have h8 : ¬ p 1 6 := fun t => c1400 h _x6 _x3 h5 _x27 h6 t
  exact c2311 h h8 _x9 _x19 h1 h7 h0
theorem c3804 (_x17 : p 2 6) (_x26 : ¬ p 5 6) (_x10 : ¬ p 1 4) (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x9 : ¬ p 1 3) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c1836 h _x5 _x2 _x17 t _x22 _x27
  have h1 : ¬ p 2 5 := fun t => c1868 h _x6 _x3 _x22 _x27 t _x17
  exact c2123 h _x10 _x9 h0 _x26 h1 _x15
theorem c3805 (_x10 : ¬ p 1 4) (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c3802 h t _x7 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 3 4 := fun t => c3764 h t _x7 _x6 _x5 _x4 _x3 _x2
  have h2 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h3 : ¬ p 5 6 := fun t => c3803 h t _x10 _x27 _x15 h0 h1 h2 _x6 _x4 _x3 _x2
  have h4 : ¬ p 2 6 := fun t => c3804 h t h3 _x10 _x27 _x15 h0 h2 _x6 _x5 _x3 _x2
  have h5 : p 3 5 := Classical.byContradiction (fun t => c2115 h _x10 h2 t h3 h4 _x15)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c2103 h t h2 h1 _x15 h4 h3)
  have h7 : ¬ p 1 2 := fun t => c534 h _x7 _x2 t h6 h5 h0
  have h8 : ¬ p 1 6 := fun t => c1432 h _x7 _x6 t h6 h5 h0
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2087 h h2 h7 h4 h3 t h1)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c2101 h h8 h2 h1 _x15 t h3)
  have h11 : ¬ p 1 7 := fun t => c1256 h _x4 _x3 h0 t h6 h9
  have h12 : ¬ p 3 6 := fun t => c2000 h _x6 _x4 h9 _x27 h0 t
  have h13 : ¬ p 4 7 := fun t => c1660 h _x4 _x2 h10 h5 h0 t
  exact c2313 h h11 h2 h12 h4 _x15 h13
theorem c3806 (_x26 : p 5 6) (_x10 : p 1 4) (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x19 : ¬ p 3 4) (_x7 : p 0 7) (_x6 : p 0 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c1840 h _x3 _x2 t _x26 _x27 _x22
  have h1 : ¬ p 4 7 := fun t => c3344 h _x15 t _x26 _x27
  have h2 : ¬ p 2 3 := fun t => c1828 h _x6 _x2 t _x22 _x27 _x26
  have h3 : ¬ p 1 6 := fun t => c1466 h _x7 _x4 _x10 t _x26 _x27
  have h4 : ¬ p 1 7 := fun t => c1468 h _x6 _x4 _x10 t _x27 _x26
  exact c2341 h h4 h3 h0 h2 _x19 h1
theorem c3807 (_x27 : p 5 7) (_x15 : ¬ p 2 4) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c3802 h t _x7 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p 3 4 := fun t => c3764 h t _x7 _x6 _x5 _x4 _x3 _x2
  have h2 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h3 : p 1 4 := Classical.byContradiction (fun t => c3805 h t _x27 _x15 _x7 _x6 _x5 _x4 _x3 _x2)
  have h4 : ¬ p 1 5 := fun t => c1260 h _x4 _x3 h0 _x27 t h3
  have h5 : ¬ p 5 6 := fun t => c3806 h t h3 _x27 _x15 h0 h1 _x7 _x6 _x4 _x3 _x2
  have h6 : p 2 6 := Classical.byContradiction (fun t => c2103 h h4 h2 h1 _x15 t h5)
  have h7 : ¬ p 3 6 := fun t => c1836 h _x5 _x2 h6 t h0 _x27
  have h8 : ¬ p 2 5 := fun t => c1868 h _x6 _x3 h0 _x27 t h6
  have h9 : p 1 2 := Classical.byContradiction (fun t => c2055 h h4 t _x15 h1 h7 h5)
  have h10 : ¬ p 2 7 := fun t => c348 h _x4 _x3 h0 t h9 h3
  have h11 : ¬ p 4 7 := fun t => c844 h _x5 _x2 h9 h3 t _x27
  exact c2227 h h4 h2 h1 h11 h10 h8
theorem c3808 (_x17 : p 2 6) (_x26 : p 5 6) (_x10 : ¬ p 1 4) (_x27 : ¬ p 5 7) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 7 := fun t => c1866 h _x5 _x3 _x22 t _x17 _x26
  have h1 : ¬ p 3 5 := fun t => c1838 h _x7 _x2 _x17 _x26 t _x22
  exact c2235 h _x10 _x9 h1 _x27 h0 _x15
theorem c3809 (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x26 : p 5 6) (_x10 : ¬ p 1 4) (_x27 : ¬ p 5 7) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c2223 h _x11 _x9 _x19 _x15 t _x27)
  have h1 : ¬ p 3 6 := fun t => c1844 h _x5 _x2 h0 _x22 t _x26
  have h2 : ¬ p 2 5 := fun t => c1864 h _x6 _x3 _x22 h0 t _x26
  exact c2139 h _x11 _x10 _x19 h1 _x17 h2
theorem c3810 (_x26 : p 5 6) (_x10 : ¬ p 1 4) (_x27 : ¬ p 5 7) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 6 := fun t => c3808 h t _x26 _x10 _x27 _x15 _x22 _x9 _x7 _x5 _x3 _x2
  have h1 : p 1 5 := Classical.byContradiction (fun t => c3809 h t h0 _x26 _x10 _x27 _x15 _x22 _x19 _x9 _x6 _x5 _x3 _x2)
  have h2 : ¬ p 1 7 := fun t => c1408 h _x6 _x3 _x22 t h1 _x26
  have h3 : p 2 5 := Classical.byContradiction (fun t => c2221 h h2 _x9 _x19 _x15 t _x27)
  have h4 : ¬ p 2 7 := fun t => c1864 h _x6 _x3 _x22 t h3 _x26
  have h5 : ¬ p 3 6 := fun t => c1830 h _x7 _x2 h3 _x26 t _x22
  exact c2329 h h2 _x10 _x19 h5 h0 h4
theorem c3811 (_x18 : p 2 7) (_x17 : p 2 6) (_x26 : ¬ p 5 6) (_x27 : ¬ p 5 7) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 4 6 := fun t => c1794 h _x4 _x3 _x22 _x18 _x17 t
  have h1 : ¬ p 3 5 := fun t => c1876 h _x6 _x5 t _x22 _x18 _x17
  have h2 : p 1 7 := Classical.byContradiction (fun t => c2497 h t _x9 _x19 h0 _x26 _x27)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c2063 h _x9 t _x15 h0 _x26 h1)
  exact c658 h _x6 _x3 _x22 h2 h3 _x17
theorem c3812 (_x18 : ¬ p 2 7) (_x26 : ¬ p 5 6) (_x10 : ¬ p 1 4) (_x27 : ¬ p 5 7) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x6 : p 0 6) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c2223 h t _x9 _x19 _x15 _x18 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c2451 h t _x10 _x15 _x18 _x27 _x26)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c2235 h _x10 _x9 t _x27 _x18 _x15)
  exact c1432 h _x7 _x6 h1 h0 h2 _x22
theorem c3813 (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x7 : p 0 7) (_x6 : p 0 6) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c3807 h t _x15 _x7 _x6 _x5 _x4 _x3 _x2
  have h1 : p 3 7 := Classical.byContradiction (fun t => c3802 h t _x7 _x6 _x5 _x4 _x3 _x2)
  have h2 : ¬ p 3 4 := fun t => c3764 h t _x7 _x6 _x5 _x4 _x3 _x2
  have h3 : ¬ p 1 3 := fun t => c3716 h t _x7 _x2 _x3 _x4 _x6 _x5
  have h4 : ¬ p 5 6 := fun t => c3810 h t _x10 h0 _x15 h1 h2 h3 _x7 _x6 _x5 _x3 _x2
  have h5 : p 2 7 := Classical.byContradiction (fun t => c3812 h t h4 _x10 h0 _x15 h1 h2 h3 _x7 _x6)
  have h6 : ¬ p 2 6 := fun t => c3811 h h5 t h4 h0 _x15 h1 h2 h3 _x6 _x5 _x4 _x3
  have h7 : p 1 7 := Classical.byContradiction (fun t => c2449 h t _x10 _x15 h6 h4 h0)
  have h8 : p 3 5 := Classical.byContradiction (fun t => c2115 h _x10 h3 t h4 h6 _x15)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c2103 h t h3 h2 _x15 h6 h4)
  exact c560 h _x3 _x2 h5 h7 h9 h8
theorem c3814 (_x17 : p 2 6) (_x26 : p 5 6) (_x10 : p 1 4) (_x27 : ¬ p 5 7) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x19 : ¬ p 3 4) (_x9 : ¬ p 1 3) (_x5 : p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 5 := fun t => c756 h _x4 _x2 _x17 _x26 t _x10
  have h1 : ¬ p 2 7 := fun t => c1866 h _x5 _x3 _x22 t _x17 _x26
  exact c2223 h h0 _x9 _x19 _x15 h1 _x27
end A5.SixCert
