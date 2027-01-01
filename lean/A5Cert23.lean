import A5Cert22
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c4622 (_x12 : ¬ p 1 6) (_x16 : p 2 5) (_x9 : ¬ p 1 3) (_x18 : p 2 7) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x21 : ¬ p 3 6) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c4490 h t _x21 _x10 _x9 _x18 _x27 _x17 _x22 _x5 _x4 _x3)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c1379 h _x5 t _x12 _x21 _x22 _x27)
  have h2 : ¬ p 5 6 := fun t => c686 h h0 h1 _x10 _x15 _x16 t
  have h3 : p 1 2 := Classical.byContradiction (fun t => c2367 h _x9 t _x17 h2 _x27 _x22)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c1421 h t _x5 h2 _x12 _x9 _x22)
  have h5 : ¬ p 3 4 := fun t => c342 h h4 _x3 t _x10 h3 _x18
  have h6 : ¬ p 4 6 := fun t => c982 h h4 h0 t _x10 h3 _x18
  have h7 : ¬ p 1 5 := fun t => c882 h h4 _x4 _x10 t _x16 _x18
  exact c2553 h _x12 h7 _x27 _x22 h5 h6
theorem c4623 (_x16 : p 2 5) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h1 : ¬ p 3 7 := fun t => c4616 h t _x27 _x10 _x4 _x3 _x2
  have h2 : ¬ p 3 6 := fun t => c4607 h t _x27 _x10 _x4 _x3 _x2
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4620 h t _x17 _x27 _x10 _x4 _x3 _x2)
  have h4 : ¬ p 1 3 := fun t => c4621 h t _x17 _x27 _x10 _x4 _x3 _x2
  have h5 : p 0 6 := Classical.byContradiction (fun t => c4490 h t h2 _x10 h4 h3 _x27 _x17 h1 h0 _x4 _x3)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c4622 h t _x16 h4 h3 _x17 h1 h2 _x27 _x10 h6 h0 _x4 _x3)
  have h8 : ¬ p 2 3 := fun t => c218 h h5 _x3 t h6 _x10 h7
  have h9 : ¬ p 0 7 := fun t => c976 h t h5 h7 _x10 h6 h3
  have h10 : ¬ p 5 6 := fun t => c748 h _x4 _x2 _x16 t h7 _x10
  exact c1877 h h9 h0 h10 _x17 h8 h1
theorem c4624 (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4616 h t _x27 _x10 _x4 _x3 _x2
  have h1 : ¬ p 3 6 := fun t => c4607 h t _x27 _x10 _x4 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : p 2 7 := Classical.byContradiction (fun t => c4620 h t _x17 _x27 _x10 _x4 _x3 _x2)
  have h5 : ¬ p 1 3 := fun t => c4621 h t _x17 _x27 _x10 _x4 _x3 _x2
  have h6 : p 0 6 := Classical.byContradiction (fun t => c4490 h t h1 _x10 h5 h4 _x27 _x17 h0 h3 _x4 _x3)
  have h7 : ¬ p 2 5 := fun t => c4623 h t _x17 _x27 _x10 _x4 _x3 _x2
  have h8 : p 1 6 := Classical.byContradiction (fun t => c2395 h t h5 h0 _x27 h7 _x17)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1869 h t h3 h7 _x17 h1 h0)
  exact c976 h h9 h6 h8 _x10 h2 h4
theorem c4625 (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4624 h t _x27 _x10 _x4 _x3 _x2)
  have h1 : ¬ p 3 7 := fun t => c4616 h t _x27 _x10 _x4 _x3 _x2
  have h2 : ¬ p 3 6 := fun t => c4607 h t _x27 _x10 _x4 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 4 6 := fun t => c204 h _x3 _x2 h0 t _x10 _x9
  have h6 : ¬ p 1 6 := fun t => c212 h _x4 _x3 _x9 t h0 h3
  have h7 : ¬ p 0 6 := fun t => c210 h t _x3 _x9 _x10 h3 h0
  have h8 : p 3 4 := Classical.byContradiction (fun t => c2025 h h7 h4 _x27 h1 t h5)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c1881 h h7 h4 _x27 _x18 t h2)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c1871 h h7 h4 t _x18 h1 h2)
  have h11 : ¬ p 1 5 := fun t => c78 h _x4 _x2 h10 t _x9 h8
  have h12 : p 1 7 := Classical.byContradiction (fun t => c1415 h h7 h4 h11 t h1 h2)
  have h13 : p 0 7 := Classical.byContradiction (fun t => c1413 h t h4 h11 h6 h2 h1)
  exact c338 h h13 _x3 h9 h3 _x10 h12
theorem c4626 (_x6 : ¬ p 0 6) (_x9 : ¬ p 1 3) (_x18 : ¬ p 2 7) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x21 : ¬ p 3 6) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c1427 h _x6 _x5 _x27 _x22 _x9 t)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c1881 h _x6 _x5 _x27 _x18 t _x21)
  exact c220 h _x4 _x3 h1 _x17 h0 _x10
theorem c4627 (_x16 : p 2 5) (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x18 : ¬ p 2 7) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x21 : ¬ p 3 6) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c1379 h _x5 t _x12 _x21 _x22 _x27)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c4626 h t _x9 _x18 _x17 _x22 _x21 _x27 _x10 _x5 _x4 _x3)
  have h2 : ¬ p 1 5 := fun t => c762 h h1 _x4 _x10 t _x16 _x17
  have h3 : ¬ p 5 6 := fun t => c686 h h1 h0 _x10 _x15 _x16 t
  have h4 : ¬ p 4 5 := fun t => c690 h h1 h0 _x10 t _x16 _x17
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1413 h t _x5 h2 _x12 _x21 _x22)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c2409 h _x12 h2 _x27 _x18 t _x21)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c2375 h _x9 t _x18 _x27 h3 _x21)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c2513 h _x12 _x9 _x22 t h4 h3)
  exact c334 h h5 _x3 h6 h7 _x10 h8
theorem c4628 (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x18 : ¬ p 2 7) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x21 : ¬ p 3 6) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c4626 h t _x9 _x18 _x17 _x22 _x21 _x27 _x10 _x5 _x4 _x3)
  have h1 : ¬ p 2 5 := fun t => c4627 h t _x12 _x9 _x18 _x17 _x22 _x21 _x27 _x10 _x15 _x5 _x4 _x3
  have h2 : p 1 2 := Classical.byContradiction (fun t => c2359 h _x12 t h1 _x27 _x22 _x21)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c2391 h _x12 _x9 _x22 _x18 h1 t)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c2399 h _x12 t h1 _x18 _x22 _x21)
  exact c766 h h0 _x4 _x15 h2 h4 h3
theorem c4629 (_x16 : p 2 5) (_x1 : p 0 1) (_x12 : p 1 6) (_x6 : p 0 6) (_x9 : ¬ p 1 3) (_x18 : ¬ p 2 7) (_x17 : p 2 6) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h1 : ¬ p 2 3 := fun t => c218 h _x6 _x3 t h0 _x10 _x12
  have h2 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h3 : ¬ p 1 5 := fun t => c762 h _x6 _x4 _x10 t _x16 _x17
  have h4 : ¬ p 5 6 := fun t => c686 h _x6 _x1 _x10 h0 _x16 t
  have h5 : p 0 7 := Classical.byContradiction (fun t => c591 h t h2 h3 _x9 h1 _x18)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c4008 h _x12 t _x18 h3 h0 _x10 h4 _x6 _x3 _x2)
  exact c980 h h5 _x6 _x17 h0 _x10 h6
theorem c4630 (_x11 : ¬ p 1 5) (_x16 : ¬ p 2 5) (_x14 : ¬ p 2 3) (_x19 : ¬ p 3 4) (_x12 : p 1 6) (_x9 : ¬ p 1 3) (_x18 : ¬ p 2 7) (_x17 : p 2 6) (_x10 : p 1 4) (_x5 : ¬ p 0 5) (_x2 : p 0 2) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c2227 h _x11 _x9 _x19 t _x18 _x16)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c591 h t _x5 _x11 _x9 _x14 _x18)
  exact c946 h h1 _x2 _x17 _x12 _x10 h0
theorem c4631 (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4624 h t _x27 _x10 _x4 _x3 _x2)
  have h1 : ¬ p 3 7 := fun t => c4616 h t _x27 _x10 _x4 _x3 _x2
  have h2 : ¬ p 3 6 := fun t => c4607 h t _x27 _x10 _x4 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 1 3 := fun t => c4625 h t _x18 _x27 _x10 _x4 _x3 _x2
  have h6 : p 0 6 := Classical.byContradiction (fun t => c4626 h t h5 _x18 h0 h1 h2 _x27 _x10 h4 _x4 _x3)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c4628 h t h5 _x18 h0 h1 h2 _x27 _x10 h3 h4 _x4 _x3)
  have h8 : ¬ p 3 4 := fun t => c200 h _x3 _x2 h0 h7 _x10 t
  have h9 : ¬ p 2 3 := fun t => c218 h h6 _x3 t h3 _x10 h7
  have h10 : p 0 1 := Classical.byContradiction (fun t => c495 h h4 t h5 h9 _x18 _x27)
  have h11 : ¬ p 2 5 := fun t => c4629 h t h10 h7 h6 h5 _x18 h0 _x10 _x4 _x3 _x2
  have h12 : p 1 5 := Classical.byContradiction (fun t => c4630 h t h11 h9 h8 h7 h5 _x18 h0 _x10 h4 _x2)
  have h13 : ¬ p 5 6 := fun t => c756 h _x4 _x2 h0 t h12 _x10
  have h14 : p 1 2 := Classical.byContradiction (fun t => c2375 h h5 t _x18 _x27 h13 h2)
  have h15 : p 0 7 := Classical.byContradiction (fun t => c1879 h t h4 h13 h2 h9 _x18)
  have h16 : p 4 7 := Classical.byContradiction (fun t => c2621 h _x18 h11 h13 h2 h8 t)
  exact c974 h h15 h6 h7 h14 h3 h16
theorem c4632 (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c4631 h t _x27 _x10 _x4 _x3 _x2)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c4624 h t _x27 _x10 _x4 _x3 _x2)
  have h2 : ¬ p 3 7 := fun t => c4616 h t _x27 _x10 _x4 _x3 _x2
  have h3 : ¬ p 3 6 := fun t => c4607 h t _x27 _x10 _x4 _x3 _x2
  have h4 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h5 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h6 : ¬ p 0 7 := fun t => c330 h t _x3 _x9 _x10 h4 h0
  have h7 : ¬ p 1 7 := fun t => c332 h _x4 _x3 _x9 t h0 h4
  have h8 : ¬ p 1 6 := fun t => c212 h _x4 _x3 _x9 t h1 h4
  have h9 : p 1 5 := Classical.byContradiction (fun t => c1413 h h6 h5 t h8 h3 h2)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c1417 h h6 h5 t h3 h8 h7)
  exact c72 h _x3 _x2 h4 _x10 h9 h10
theorem c4633 (_x16 : p 2 5) (_x25 : ¬ p 4 7) (_x6 : p 0 6) (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x21 : ¬ p 3 6) (_x10 : p 1 4) (_x4 : p 0 4) : False := by
  have h0 : ¬ p 1 5 := fun t => c762 h _x6 _x4 _x10 t _x16 _x17
  have h1 : ¬ p 4 5 := fun t => c690 h _x6 _x1 _x10 t _x16 _x17
  exact c2547 h _x12 h0 h1 _x25 _x22 _x21
theorem c4634 (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x18 : p 2 7) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x21 : ¬ p 3 6) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c1379 h _x5 t _x12 _x21 _x22 _x27)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c1427 h t _x5 _x27 _x22 _x9 _x12)
  have h2 : ¬ p 4 7 := fun t => c4562 h h0 t _x18 _x27 _x10 _x9 _x17 _x22 _x5 _x4
  have h3 : ¬ p 1 7 := fun t => c960 h h1 _x4 _x10 t _x18 _x17
  have h4 : ¬ p 2 5 := fun t => c4633 h t h2 h1 h0 _x12 _x17 _x22 _x21 _x10 _x4
  have h5 : p 1 2 := Classical.byContradiction (fun t => c2359 h _x12 t h4 _x27 _x22 _x21)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c2417 h h3 _x12 _x21 t h4 _x27)
  have h7 : ¬ p 3 4 := fun t => c222 h h1 _x3 t _x10 h5 _x17
  have h8 : ¬ p 4 6 := fun t => c214 h h1 _x3 h6 h5 _x10 t
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2557 h h3 _x12 _x21 h7 t _x27)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c2561 h h3 _x12 h8 h7 t _x27)
  exact c1586 h h1 _x3 h10 h9 _x15 _x17
theorem c4635 (_x6 : ¬ p 0 6) (_x19 : ¬ p 3 4) (_x12 : p 1 6) (_x9 : ¬ p 1 3) (_x17 : p 2 6) (_x21 : ¬ p 3 6) (_x27 : ¬ p 5 7) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c1425 h _x6 _x5 _x27 t _x9 _x21)
  have h1 : p 4 7 := Classical.byContradiction (fun t => c2027 h _x6 _x5 _x27 t _x19 _x21)
  exact c948 h _x4 _x2 _x17 _x12 h0 h1
theorem c4636 (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h2 : ¬ p 3 6 := fun t => c4607 h t _x27 _x10 _x4 _x3 _x2
  have h3 : ¬ p 3 7 := fun t => c4616 h t _x27 _x10 _x4 _x3 _x2
  have h4 : p 2 6 := Classical.byContradiction (fun t => c4624 h t _x27 _x10 _x4 _x3 _x2)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c4631 h t _x27 _x10 _x4 _x3 _x2)
  have h6 : ¬ p 1 3 := fun t => c4632 h t _x27 _x10 _x4 _x3 _x2
  have h7 : p 1 6 := Classical.byContradiction (fun t => c4634 h t h6 h5 h4 h3 h2 _x27 _x10 h0 h1 _x4 _x3)
  have h8 : ¬ p 0 7 := fun t => c958 h t _x4 _x10 h7 h4 h5
  have h9 : ¬ p 3 4 := fun t => c200 h _x3 _x2 h4 h7 _x10 t
  have h10 : p 0 6 := Classical.byContradiction (fun t => c4635 h t h9 h7 h6 h4 h2 _x27 h1 _x4 _x2)
  have h11 : ¬ p 1 7 := fun t => c960 h h10 _x4 _x10 t h5 h4
  have h12 : ¬ p 4 7 := fun t => c956 h h10 _x2 h5 t _x10 h7
  have h13 : p 5 6 := Classical.byContradiction (fun t => c1423 h h8 h1 t h2 h6 h11)
  have h14 : p 1 5 := Classical.byContradiction (fun t => c1285 h h8 h1 t h6 h9 h12)
  exact c756 h _x4 _x2 h4 h13 h14 _x10
theorem c4637 (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c4636 h t _x10 _x4 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h2 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h1 t h0 _x22
  have h3 : ¬ p 2 5 := fun t => c1716 h _x4 _x3 _x22 h0 t h1
  have h4 : ¬ p 1 5 := fun t => c1260 h _x4 _x3 _x22 h0 t _x10
  have h5 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h1 _x10 t _x22
  have h6 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h7 : p 4 6 := Classical.byContradiction (fun t => c2473 h h5 h4 h2 t _x17 _x18)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1031 h t h6 h4 h5 _x18 _x17)
  have h9 : ¬ p 5 6 := fun t => c1992 h _x4 _x3 _x22 h0 t h7
  have h10 : ¬ p 1 6 := fun t => c4008 h t h5 _x18 h4 h1 _x10 h9 h8 _x3 _x2
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1033 h t h6 h3 _x17 h10 h5)
  have h12 : ¬ p 1 3 := fun t => c310 h h11 _x2 h1 _x10 t _x22
  have h13 : ¬ p 3 6 := fun t => c1758 h h11 _x2 h1 h7 t _x22
  exact c2389 h h5 h12 h13 h9 h3 _x18
theorem c4638 (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c4636 h t _x10 _x4 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h2 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h1 t h0 _x22
  have h3 : ¬ p 2 5 := fun t => c1716 h _x4 _x3 _x22 h0 t h1
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : p 2 7 := Classical.byContradiction (fun t => c4637 h t _x17 _x22 _x10 _x4 _x3 _x2)
  have h6 : ¬ p 0 1 := fun t => c268 h _x3 t _x10 h1 h5 _x22
  have h7 : ¬ p 1 3 := fun t => c322 h _x4 _x2 h5 _x22 t _x10
  have h8 : ¬ p 1 2 := fun t => c348 h _x4 _x3 _x22 h5 t _x10
  have h9 : p 4 6 := Classical.byContradiction (fun t => c681 h h4 h6 h8 _x17 t h2)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c381 h h4 h6 h7 t _x17 h3)
  exact c1772 h _x4 _x2 h5 _x22 h10 h9
theorem c4639 (_x18 : ¬ p 2 7) (_x22 : p 3 7) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c4636 h t _x10 _x4 _x3 _x2)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c4638 h t _x22 _x10 _x4 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c1840 h _x3 _x2 h1 t h0 _x22
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h4 : ¬ p 2 5 := fun t => c1716 h _x4 _x3 _x22 h0 t h3
  have h5 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h3 _x10 t _x22
  have h6 : ¬ p 1 3 := fun t => c4611 h t _x18 h1 _x22 _x10 _x4 _x3 _x2
  have h7 : p 3 6 := Classical.byContradiction (fun t => c2389 h h5 h6 t h2 h4 _x18)
  have h8 : ¬ p 1 6 := fun t => c192 h _x3 _x2 h3 _x10 t h7
  have h9 : ¬ p 0 1 := fun t => c148 h _x3 t _x10 h3 h1 h7
  have h10 : ¬ p 0 7 := fun t => c1798 h t _x4 h3 h1 h7 _x22
  exact c997 h h10 h9 h8 h2 h4 _x18
theorem c4640 (_x22 : p 3 7) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c4636 h t _x10 _x4 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h2 : ¬ p 2 5 := fun t => c1716 h _x4 _x3 _x22 h0 t h1
  have h3 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h1 t h0 _x22
  have h4 : p 2 6 := Classical.byContradiction (fun t => c4638 h t _x22 _x10 _x4 _x3 _x2)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c4639 h t _x22 _x10 _x4 _x3 _x2)
  have h6 : ¬ p 0 1 := fun t => c268 h _x3 t _x10 h1 h5 _x22
  have h7 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t h0 h5 h1
  have h8 : ¬ p 4 6 := fun t => c1794 h _x4 _x3 _x22 h5 h4 t
  have h9 : ¬ p 1 3 := fun t => c322 h _x4 _x2 h5 _x22 t _x10
  have h10 : ¬ p 1 2 := fun t => c348 h _x4 _x3 _x22 h5 t _x10
  have h11 : p 0 6 := Classical.byContradiction (fun t => c1061 h t h6 h9 h7 h3 h8)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c2071 h h9 h10 h2 h3 h8 t)
  exact c1800 h h11 _x4 h1 h5 _x22 h12
theorem c4641 (_x6 : ¬ p 0 6) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4640 h t _x10 _x4 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c4636 h t _x10 _x4 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : p 3 5 := Classical.byContradiction (fun t => c1875 h _x6 h3 t h0 _x18 _x17)
  have h5 : ¬ p 1 5 := fun t => c72 h _x3 _x2 h2 _x10 t h4
  have h6 : ¬ p 1 7 := fun t => c1252 h _x4 _x3 h4 h1 t _x10
  exact c1031 h _x6 h3 h5 h6 _x18 _x17
theorem c4642 (_x16 : p 2 5) (_x12 : ¬ p 1 6) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4640 h t _x10 _x4 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h2 : ¬ p 1 5 := fun t => c92 h _x4 _x3 _x9 t _x16 h1
  have h3 : ¬ p 3 5 := fun t => c82 h _x4 _x2 _x16 t _x9 _x10
  exact c2403 h _x12 h2 h3 h0 _x18 _x17
theorem c4643 (_x12 : ¬ p 1 6) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c4641 h t _x18 _x17 _x10 _x4 _x3 _x2)
  have h2 : ¬ p 3 6 := fun t => c190 h h1 _x2 h0 _x10 _x9 t
  have h3 : ¬ p 3 7 := fun t => c4640 h t _x10 _x4 _x3 _x2
  have h4 : p 5 7 := Classical.byContradiction (fun t => c4636 h t _x10 _x4 _x3 _x2)
  have h5 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h6 : ¬ p 2 5 := fun t => c4642 h t _x12 _x9 _x18 _x17 _x10 _x4 _x3 _x2
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1869 h t h5 h6 _x17 h2 h3)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c2399 h _x12 t h6 _x18 h3 h2)
  exact c854 h h7 _x2 h0 _x10 h8 h4
theorem c4644 (_x16 : p 2 5) (_x24 : ¬ p 4 6) (_x21 : ¬ p 3 6) (_x9 : p 1 3) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4640 h t _x10 _x4 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c4636 h t _x10 _x4 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h3 : ¬ p 1 5 := fun t => c92 h _x4 _x3 _x9 t _x16 h2
  have h4 : ¬ p 1 7 := fun t => c868 h _x4 _x2 _x16 h1 t _x10
  have h5 : ¬ p 4 5 := fun t => c84 h _x3 _x2 _x16 t _x10 _x9
  exact c2545 h h4 h3 h5 _x24 _x21 h0
theorem c4645 (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c4641 h t _x18 _x17 _x10 _x4 _x3 _x2)
  have h1 : ¬ p 3 7 := fun t => c4640 h t _x10 _x4 _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c4636 h t _x10 _x4 _x3 _x2)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 3 6 := fun t => c190 h h0 _x2 h3 _x10 _x9 t
  have h6 : p 1 6 := Classical.byContradiction (fun t => c4643 h t _x9 _x18 _x17 _x10 _x4 _x3 _x2)
  have h7 : ¬ p 4 6 := fun t => c196 h _x3 _x2 h3 t h6 _x9
  have h8 : ¬ p 2 5 := fun t => c4644 h t h7 h5 _x9 _x10 _x4 _x3 _x2
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1869 h t h4 h8 _x17 h5 h1)
  have h10 : p 4 5 := Classical.byContradiction (fun t => c2617 h _x18 h8 t h7 h5 h1)
  exact c1226 h h9 _x3 _x9 _x10 h10 h2
theorem c4646 (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4645 h t _x18 _x17 _x10 _x4 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c4640 h t _x10 _x4 _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c4636 h t _x10 _x4 _x3 _x2)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h4 : ¬ p 1 6 := fun t => c192 h _x3 _x2 h3 _x10 t _x21
  have h5 : ¬ p 5 6 := fun t => c3620 h _x21 _x18 _x4 h0 t h2
  have h6 : p 1 7 := Classical.byContradiction (fun t => c4002 h h0 _x18 _x17 t h3 h1 _x10 h5 _x3 _x2)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c2391 h h4 h0 h1 _x18 t h5)
  exact c868 h _x4 _x2 h7 h2 h6 _x10
theorem c4647 (_x16 : p 2 5) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c4646 h t _x18 _x17 _x10 _x4 _x3 _x2
  have h1 : ¬ p 1 3 := fun t => c4645 h t _x18 _x17 _x10 _x4 _x3 _x2
  have h2 : p 0 6 := Classical.byContradiction (fun t => c4641 h t _x18 _x17 _x10 _x4 _x3 _x2)
  have h3 : ¬ p 3 7 := fun t => c4640 h t _x10 _x4 _x3 _x2
  have h4 : p 5 7 := Classical.byContradiction (fun t => c4636 h t _x10 _x4 _x3 _x2)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h6 : ¬ p 1 7 := fun t => c868 h _x4 _x2 _x16 h4 t _x10
  have h7 : p 0 7 := Classical.byContradiction (fun t => c4608 h t _x18 _x17 h6 h0 _x10 _x4 _x3 _x2)
  have h8 : p 5 6 := Classical.byContradiction (fun t => c4002 h h1 _x18 _x17 h6 h5 h3 _x10 t _x3 _x2)
  have h9 : ¬ p 3 4 := fun t => c1694 h h7 _x3 t h5 _x16 h4
  exact c3795 h h8 h6 h4 h5 h9 h1 h7 h2 _x4 _x2
theorem c4648 (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4640 h t _x10 _x4 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c4636 h t _x10 _x4 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : p 0 6 := Classical.byContradiction (fun t => c4641 h t _x18 _x17 _x10 _x4 _x3 _x2)
  have h5 : ¬ p 1 3 := fun t => c4645 h t _x18 _x17 _x10 _x4 _x3 _x2
  have h6 : ¬ p 3 6 := fun t => c4646 h t _x18 _x17 _x10 _x4 _x3 _x2
  have h7 : ¬ p 2 5 := fun t => c4647 h t _x18 _x17 _x10 _x4 _x3 _x2
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1869 h t h3 h7 _x17 h6 h0)
  have h9 : ¬ p 1 5 := fun t => c854 h h8 _x2 h2 _x10 t h1
  have h10 : p 1 7 := Classical.byContradiction (fun t => c2397 h t h9 h7 _x17 h6 h0)
  have h11 : p 5 6 := Classical.byContradiction (fun t => c2393 h h9 h5 h0 _x18 _x17 t)
  exact c1468 h h4 _x4 _x10 h10 h1 h11
theorem c4649 (_x21 : p 3 6) (_x7 : ¬ p 0 7) (_x9 : p 1 3) (_x11 : ¬ p 1 5) (_x20 : ¬ p 3 5) (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x15 : p 2 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 6 := fun t => c192 h _x3 _x2 _x15 _x10 t _x21
  have h1 : ¬ p 0 6 := fun t => c190 h t _x2 _x15 _x10 _x9 _x21
  exact c1431 h _x7 h1 h0 _x11 _x20 _x22
theorem c4650 (_x9 : p 1 3) (_x18 : p 2 7) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c4636 h t _x10 _x4 _x3 _x2)
  have h1 : ¬ p 1 5 := fun t => c876 h _x4 _x2 _x18 h0 t _x10
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h3 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t h0 _x18 h2
  have h4 : ¬ p 3 7 := fun t => c4640 h t _x10 _x4 _x3 _x2
  have h5 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h6 : ¬ p 0 7 := fun t => c330 h t _x3 _x9 _x10 h2 _x18
  have h7 : ¬ p 1 7 := fun t => c332 h _x4 _x3 _x9 t _x18 h2
  have h8 : ¬ p 4 7 := fun t => c324 h _x3 _x2 _x18 t _x10 _x9
  have h9 : ¬ p 3 6 := fun t => c4649 h t h6 _x9 h1 h3 h4 _x10 h2 _x3 _x2
  have h10 : p 4 6 := Classical.byContradiction (fun t => c2541 h h7 h1 h3 h9 t h8)
  have h11 : p 1 6 := Classical.byContradiction (fun t => c1413 h h6 h5 h1 t h9 h4)
  exact c196 h _x3 _x2 h2 h10 h11 _x9
theorem c4651 (_x16 : p 2 5) (_x24 : ¬ p 4 6) (_x7 : p 0 7) (_x26 : ¬ p 5 6) (_x11 : ¬ p 1 5) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4640 h t _x10 _x4 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c4636 h t _x10 _x4 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h3 : ¬ p 1 7 := fun t => c868 h _x4 _x2 _x16 h1 t _x10
  have h4 : ¬ p 3 4 := fun t => c1694 h _x7 _x3 t h2 _x16 h1
  exact c2551 h h3 _x11 _x26 _x24 h4 h0
theorem c4652 (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c4648 h t _x17 _x10 _x4 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c4650 h t h0 _x10 _x4 _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c4636 h t _x10 _x4 _x3 _x2)
  have h3 : ¬ p 1 5 := fun t => c876 h _x4 _x2 h0 h2 t _x10
  have h4 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h5 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t h2 h0 h4
  have h6 : ¬ p 3 7 := fun t => c4640 h t _x10 _x4 _x3 _x2
  have h7 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h8 : ¬ p 1 6 := fun t => c192 h _x3 _x2 h4 _x10 t _x21
  have h9 : ¬ p 5 6 := fun t => c1848 h _x3 _x2 h0 h2 t _x21
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1421 h t h7 h9 h8 h1 h6)
  have h11 : ¬ p 4 6 := fun t => c1790 h h10 _x3 _x21 t h4 h0
  have h12 : ¬ p 2 5 := fun t => c4651 h t h11 h10 h9 h3 _x10 _x4 _x3 _x2
  have h13 : p 1 7 := Classical.byContradiction (fun t => c2415 h t h8 _x17 h12 h5 h6)
  have h14 : p 3 4 := Classical.byContradiction (fun t => c2107 h h3 h1 t h11 _x17 h12)
  exact c320 h _x3 _x2 h0 h13 _x10 h14
theorem c4653 (_x16 : p 2 5) (_x7 : p 0 7) (_x21 : ¬ p 3 6) (_x20 : ¬ p 3 5) (_x17 : ¬ p 2 6) (_x27 : p 5 7) (_x10 : p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) : False := by
  have h0 : ¬ p 1 2 := fun t => c878 h _x7 _x4 _x10 t _x16 _x27
  have h1 : ¬ p 0 1 := fun t => c806 h _x7 t _x10 _x15 _x16 _x27
  exact c369 h _x5 h1 h0 _x17 _x21 _x20
theorem c4654 (_x12 : ¬ p 1 6) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c4652 h t _x17 _x10 _x4 _x3 _x2
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4648 h t _x17 _x10 _x4 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c4650 h t h1 _x10 _x4 _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c4636 h t _x10 _x4 _x3 _x2)
  have h4 : ¬ p 1 5 := fun t => c876 h _x4 _x2 h1 h3 t _x10
  have h5 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h6 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t h3 h1 h5
  have h7 : ¬ p 3 7 := fun t => c4640 h t _x10 _x4 _x3 _x2
  have h8 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1413 h t h8 h4 _x12 h0 h7)
  have h10 : ¬ p 2 5 := fun t => c4653 h t h9 h0 h6 _x17 h3 _x10 h5 h8 _x4
  have h11 : p 0 1 := Classical.byContradiction (fun t => c381 h h8 t h2 h0 _x17 h10)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c2415 h t _x12 _x17 h10 h6 h7)
  have h13 : ¬ p 4 5 := fun t => c812 h _x2 h11 _x10 t h3 h1
  have h14 : ¬ p 3 4 := fun t => c280 h _x3 h11 h12 h1 h5 t
  exact c2105 h _x12 h2 h14 h13 h10 _x17
theorem c4655 (_x16 : p 2 5) (_x26 : ¬ p 5 6) (_x21 : ¬ p 3 6) (_x9 : ¬ p 1 3) (_x20 : ¬ p 3 5) (_x17 : ¬ p 2 6) (_x27 : p 5 7) (_x10 : p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c868 h _x4 _x2 _x16 _x27 t _x10
  have h1 : ¬ p 0 7 := fun t => c4653 h _x16 t _x21 _x20 _x17 _x27 _x10 _x15 _x5 _x4
  exact c1423 h h1 _x5 _x26 _x21 _x9 h0
theorem c4656 (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4640 h t _x10 _x4 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c4636 h t _x10 _x4 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : p 2 7 := Classical.byContradiction (fun t => c4648 h t _x17 _x10 _x4 _x3 _x2)
  have h5 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t h1 h4 h2
  have h6 : ¬ p 1 5 := fun t => c876 h _x4 _x2 h4 h1 t _x10
  have h7 : ¬ p 1 3 := fun t => c4650 h t h4 _x10 _x4 _x3 _x2
  have h8 : ¬ p 3 6 := fun t => c4652 h t _x17 _x10 _x4 _x3 _x2
  have h9 : p 1 6 := Classical.byContradiction (fun t => c4654 h t _x17 _x10 _x4 _x3 _x2)
  have h10 : ¬ p 5 6 := fun t => c2452 h h9 _x10 h2 h4 h1 t
  have h11 : ¬ p 2 5 := fun t => c4655 h t h10 h8 h7 h5 _x17 h1 _x10 h2 h3 _x4 _x2
  have h12 : p 0 7 := Classical.byContradiction (fun t => c1869 h t h3 h11 _x17 h8 h0)
  have h13 : p 1 7 := Classical.byContradiction (fun t => c2397 h t h6 h11 _x17 h8 h0)
  have h14 : ¬ p 0 6 := fun t => c976 h h12 t h9 _x10 h2 h4
  have h15 : ¬ p 2 3 := fun t => c338 h h12 _x3 t h2 _x10 h13
  exact c471 h h14 h3 h6 h7 h15 _x17
theorem c4657 (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4656 h t _x10 _x4 _x3 _x2)
  have h1 : ¬ p 3 7 := fun t => c4640 h t _x10 _x4 _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c4636 h t _x10 _x4 _x3 _x2)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 1 6 := fun t => c192 h _x3 _x2 h3 _x10 t _x21
  have h6 : ¬ p 1 3 := fun t => c202 h _x4 _x2 h0 _x21 t _x10
  have h7 : ¬ p 1 2 := fun t => c228 h _x4 _x3 _x21 h0 t _x10
  have h8 : ¬ p 5 6 := fun t => c3620 h _x21 _x18 _x4 h6 t h2
  have h9 : p 3 5 := Classical.byContradiction (fun t => c2369 h h5 h7 _x18 h1 t h8)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1037 h t h4 h8 h5 h7 _x18)
  exact c1834 h h10 _x2 h0 _x21 h9 h2
theorem c4658 (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c4657 h t _x18 _x10 _x4 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c4656 h t _x10 _x4 _x3 _x2)
  have h2 : ¬ p 3 7 := fun t => c4640 h t _x10 _x4 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 4 6 := fun t => c204 h _x3 _x2 h1 t _x10 _x9
  have h6 : ¬ p 0 6 := fun t => c210 h t _x3 _x9 _x10 h3 h1
  have h7 : ¬ p 2 5 := fun t => c4644 h t h5 h0 _x9 _x10 _x4 _x3 _x2
  exact c1871 h h6 h4 h7 _x18 h2 h0
theorem c4659 (_x7 : p 0 7) (_x16 : p 2 5) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4656 h t _x10 _x4 _x3 _x2)
  have h1 : p 5 7 := Classical.byContradiction (fun t => c4636 h t _x10 _x4 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h3 : ¬ p 5 6 := fun t => c1922 h _x7 _x4 h2 h0 t h1
  have h4 : ¬ p 1 5 := fun t => c854 h _x7 _x2 h2 _x10 t h1
  have h5 : ¬ p 4 6 := fun t => c1930 h _x7 _x4 t h0 _x16 h1
  exact c4651 h _x16 h5 _x7 h3 h4 _x10 _x4 _x3 _x2
theorem c4660 (_x7 : ¬ p 0 7) (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x21 : ¬ p 3 6) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c1421 h _x7 _x5 t _x12 _x9 _x22)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c1413 h _x7 _x5 t _x12 _x21 _x22)
  exact c756 h _x4 _x2 _x17 h0 h1 _x10
theorem c4661 (_x12 : ¬ p 1 6) (_x18 : ¬ p 2 7) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4658 h t _x18 _x10 _x4 _x3 _x2
  have h1 : ¬ p 3 6 := fun t => c4657 h t _x18 _x10 _x4 _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c4656 h t _x10 _x4 _x3 _x2)
  have h3 : ¬ p 3 7 := fun t => c4640 h t _x10 _x4 _x3 _x2
  have h4 : p 5 7 := Classical.byContradiction (fun t => c4636 h t _x10 _x4 _x3 _x2)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h6 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h7 : p 0 7 := Classical.byContradiction (fun t => c4660 h t _x12 h0 h1 h2 h3 _x10 h6 _x4 _x2)
  have h8 : ¬ p 5 6 := fun t => c1922 h h7 _x4 h5 h2 t h4
  have h9 : ¬ p 2 5 := fun t => c4659 h h7 t _x10 _x4 _x3 _x2
  exact c2391 h _x12 h0 h3 _x18 h9 h8
theorem c4662 (_x16 : p 2 5) (_x18 : ¬ p 2 7) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c4661 h t _x18 _x10 _x4 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c4658 h t _x18 _x10 _x4 _x3 _x2
  have h2 : ¬ p 3 6 := fun t => c4657 h t _x18 _x10 _x4 _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c4636 h t _x10 _x4 _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 1 7 := fun t => c868 h _x4 _x2 _x16 h3 t _x10
  have h6 : ¬ p 5 6 := fun t => c748 h _x4 _x2 _x16 t h0 _x10
  have h7 : ¬ p 0 7 := fun t => c4659 h t _x16 _x10 _x4 _x3 _x2
  exact c1423 h h7 h4 h6 h2 h1 h5
theorem c4663 (_x18 : ¬ p 2 7) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4656 h t _x10 _x4 _x3 _x2)
  have h1 : p 5 7 := Classical.byContradiction (fun t => c4636 h t _x10 _x4 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : ¬ p 3 6 := fun t => c4657 h t _x18 _x10 _x4 _x3 _x2
  have h5 : ¬ p 1 3 := fun t => c4658 h t _x18 _x10 _x4 _x3 _x2
  have h6 : p 1 6 := Classical.byContradiction (fun t => c4661 h t _x18 _x10 _x4 _x3 _x2)
  have h7 : ¬ p 3 4 := fun t => c200 h _x3 _x2 h0 h6 _x10 t
  have h8 : ¬ p 2 3 := fun t => c220 h _x4 _x3 t h0 h6 _x10
  have h9 : ¬ p 2 5 := fun t => c4662 h t _x18 _x10 _x4 _x3 _x2
  have h10 : p 1 5 := Classical.byContradiction (fun t => c4630 h t h9 h8 h7 h6 h5 _x18 h0 _x10 h3 _x2)
  have h11 : ¬ p 5 6 := fun t => c3592 h h10 h5 t h1
  have h12 : ¬ p 4 7 := fun t => c2484 h h6 h10 h1 t h2 h0
  exact c2621 h _x18 h9 h11 h4 h7 h12
theorem c4664 (_x21 : p 3 6) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c4663 h t _x10 _x4 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c4650 h t h0 _x10 _x4 _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c4636 h t _x10 _x4 _x3 _x2)
  have h3 : ¬ p 1 5 := fun t => c876 h _x4 _x2 h0 h2 t _x10
  have h4 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h5 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t h2 h0 h4
  have h6 : p 2 6 := Classical.byContradiction (fun t => c4656 h t _x10 _x4 _x3 _x2)
  have h7 : ¬ p 3 7 := fun t => c4640 h t _x10 _x4 _x3 _x2
  have h8 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h9 : ¬ p 1 6 := fun t => c192 h _x3 _x2 h4 _x10 t _x21
  have h10 : ¬ p 4 7 := fun t => c1788 h _x4 _x3 _x21 h6 h0 t
  have h11 : ¬ p 5 6 := fun t => c1848 h _x3 _x2 h0 h2 t _x21
  have h12 : ¬ p 0 1 := fun t => c148 h _x3 t _x10 h4 h6 _x21
  have h13 : p 4 5 := Classical.byContradiction (fun t => c1185 h h8 h12 h1 h7 h10 t)
  have h14 : p 4 6 := Classical.byContradiction (fun t => c2543 h h9 h3 h5 h7 h10 t)
  have h15 : p 0 7 := Classical.byContradiction (fun t => c1421 h t h8 h11 h9 h1 h7)
  exact c1906 h h15 _x2 h6 h14 h13 h2
theorem c4665 (_x13 : p 1 7) (_x7 : p 0 7) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c4663 h t _x10 _x4 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c4650 h t h0 _x10 _x4 _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c4636 h t _x10 _x4 _x3 _x2)
  have h3 : ¬ p 1 5 := fun t => c876 h _x4 _x2 h0 h2 t _x10
  have h4 : p 2 6 := Classical.byContradiction (fun t => c4656 h t _x10 _x4 _x3 _x2)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h6 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h7 : ¬ p 0 6 := fun t => c980 h _x7 t h4 h5 _x10 _x13
  have h8 : ¬ p 3 4 := fun t => c320 h _x3 _x2 h0 _x13 _x10 t
  have h9 : ¬ p 4 6 := fun t => c950 h _x7 _x2 h4 t _x10 _x13
  exact c1165 h h7 h6 h3 h1 h8 h9
theorem c4666 (_x12 : ¬ p 1 6) (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c4664 h t _x10 _x4 _x3 _x2
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4663 h t _x10 _x4 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c4650 h t h1 _x10 _x4 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h4 : p 5 7 := Classical.byContradiction (fun t => c4636 h t _x10 _x4 _x3 _x2)
  have h5 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t h4 h1 h3
  have h6 : p 2 6 := Classical.byContradiction (fun t => c4656 h t _x10 _x4 _x3 _x2)
  have h7 : ¬ p 3 7 := fun t => c4640 h t _x10 _x4 _x3 _x2
  have h8 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h9 : p 0 7 := Classical.byContradiction (fun t => c4660 h t _x12 h2 h0 h6 h7 _x10 h8 _x4 _x2)
  have h10 : ¬ p 5 6 := fun t => c1922 h h9 _x4 h3 h6 t h4
  have h11 : ¬ p 2 5 := fun t => c4659 h h9 t _x10 _x4 _x3 _x2
  have h12 : ¬ p 1 7 := fun t => c4665 h t h9 _x10 _x4 _x3 _x2
  have h13 : p 1 2 := Classical.byContradiction (fun t => c2357 h h12 t h11 h10 h0 h7)
  have h14 : p 0 6 := Classical.byContradiction (fun t => c1419 h t h8 h5 h7 h12 _x12)
  have h15 : ¬ p 4 5 := fun t => c842 h h9 _x2 h13 _x10 t h4
  have h16 : ¬ p 4 6 := fun t => c982 h h9 h14 t _x10 h13 h1
  exact c2563 h h12 _x12 h16 h15 h5 h7
theorem c4667 (_x10 : p 1 4) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h2 : p 5 7 := Classical.byContradiction (fun t => c4636 h t _x10 _x4 _x3 _x2)
  have h3 : ¬ p 3 7 := fun t => c4640 h t _x10 _x4 _x3 _x2
  have h4 : p 2 6 := Classical.byContradiction (fun t => c4656 h t _x10 _x4 _x3 _x2)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c4663 h t _x10 _x4 _x3 _x2)
  have h6 : ¬ p 1 5 := fun t => c876 h _x4 _x2 h5 h2 t _x10
  have h7 : ¬ p 1 3 := fun t => c4650 h t h5 _x10 _x4 _x3 _x2
  have h8 : ¬ p 3 6 := fun t => c4664 h t _x10 _x4 _x3 _x2
  have h9 : p 1 6 := Classical.byContradiction (fun t => c4666 h t _x10 _x4 _x3 _x2)
  have h10 : ¬ p 0 7 := fun t => c958 h t _x4 _x10 h9 h4 h5
  have h11 : ¬ p 3 4 := fun t => c200 h _x3 _x2 h4 h9 _x10 t
  have h12 : ¬ p 5 6 := fun t => c2452 h h9 _x10 h0 h5 h2 t
  have h13 : p 0 1 := Classical.byContradiction (fun t => c1373 h h10 t h6 h12 h8 h3)
  have h14 : p 4 7 := Classical.byContradiction (fun t => c1285 h h10 h1 h6 h7 h11 t)
  exact c924 h _x4 h13 h9 h4 h5 h14
theorem c4668 (_x27 : ¬ p 5 7) (_x12 : ¬ p 1 6) (_x9 : p 1 3) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h2 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h3 : p 0 1 := Classical.byContradiction (fun t => c995 h h2 t _x12 _x17 _x18 _x27)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c2455 h _x12 h0 t _x27 _x18 _x17)
  have h5 : ¬ p 4 6 := fun t => c144 h _x2 h3 _x9 _x21 t h1
  have h6 : ¬ p 1 5 := fun t => c76 h _x3 _x2 h1 h4 t _x9
  exact c2459 h h6 h0 h5 _x17 _x18 _x27
theorem c4669 (_x7 : p 0 7) (_x12 : ¬ p 1 6) (_x22 : p 3 7) (_x9 : p 1 3) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h1 : p 5 7 := Classical.byContradiction (fun t => c4668 h t _x12 _x9 _x21 _x17 _x18 _x4 _x3 _x2)
  have h2 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h0 t h1 _x22
  have h3 : ¬ p 2 5 := fun t => c1716 h _x4 _x3 _x22 h1 t h0
  have h4 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h5 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h6 : ¬ p 4 6 := fun t => c1758 h _x7 _x2 h0 t _x21 _x22
  have h7 : ¬ p 1 2 := fun t => c354 h _x7 _x4 h0 t _x9 _x22
  have h8 : p 1 7 := Classical.byContradiction (fun t => c2491 h t _x12 h6 h2 h3 _x18)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c693 h h5 t h4 h6 _x17 h3)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c785 h t h5 h3 h7 h4 h6)
  have h11 : ¬ p 1 5 := fun t => c1376 h h10 h9 t h1 _x22 _x21
  exact c4409 h h8 h10 h11 _x9 _x21 _x18 h1 _x17 h4 _x4 _x3
theorem c4670 (_x12 : ¬ p 1 6) (_x22 : p 3 7) (_x9 : p 1 3) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h2 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h3 : p 5 7 := Classical.byContradiction (fun t => c4668 h t _x12 _x9 _x21 _x17 _x18 _x4 _x3 _x2)
  have h4 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h1 t h3 _x22
  have h5 : ¬ p 0 7 := fun t => c4669 h t _x12 _x22 _x9 _x21 _x17 _x18 _x4 _x3 _x2
  have h6 : p 1 2 := Classical.byContradiction (fun t => c909 h h5 h2 h4 h0 t _x18)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c1029 h h5 h2 t _x12 _x17 _x18)
  exact c536 h _x3 _x2 h6 h7 h3 _x22
theorem c4671 (_x27 : ¬ p 5 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c4670 h t _x22 _x9 _x21 _x17 _x18 _x4 _x3 _x2)
  have h2 : ¬ p 1 2 := fun t => c226 h _x4 _x3 _x21 h1 t h0
  have h3 : ¬ p 4 6 := fun t => c196 h _x3 _x2 h0 t h1 _x9
  have h4 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h5 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h6 : p 1 5 := Classical.byContradiction (fun t => c2459 h t h4 h3 _x17 _x18 _x27)
  have h7 : ¬ p 2 5 := fun t => c92 h _x4 _x3 _x9 h6 t h0
  have h8 : p 1 7 := Classical.byContradiction (fun t => c2457 h t h4 h3 _x17 h7 _x27)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c785 h t h5 h7 h2 h4 h3)
  exact c4389 h h8 h1 h6 _x18 _x21 h9 _x27 h4 _x22 _x4 _x3 _x2
theorem c4672 (_x22 : p 3 7) (_x9 : p 1 3) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h2 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h3 : p 1 6 := Classical.byContradiction (fun t => c4670 h t _x22 _x9 _x21 _x17 _x18 _x4 _x3 _x2)
  have h4 : ¬ p 4 6 := fun t => c196 h _x3 _x2 h1 t h3 _x9
  have h5 : ¬ p 1 2 := fun t => c226 h _x4 _x3 _x21 h3 t h1
  have h6 : p 5 7 := Classical.byContradiction (fun t => c4671 h t _x22 _x9 _x21 _x17 _x18 _x4 _x3 _x2)
  have h7 : ¬ p 2 5 := fun t => c1716 h _x4 _x3 _x22 h6 t h1
  have h8 : p 0 1 := Classical.byContradiction (fun t => c693 h h2 t h0 h4 _x17 h7)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c785 h t h2 h7 h5 h0 h4)
  have h10 : ¬ p 4 7 := fun t => c264 h _x2 h8 _x9 _x22 t h1
  have h11 : ¬ p 5 6 := fun t => c1384 h _x3 h8 h3 t h6 _x22
  have h12 : ¬ p 1 5 := fun t => c1376 h h9 h8 t h6 _x22 _x21
  exact c2465 h h12 h0 h10 _x18 _x17 h11
theorem c4673 (_x11 : ¬ p 1 5) (_x27 : p 5 7) (_x19 : p 3 4) (_x12 : ¬ p 1 6) (_x22 : ¬ p 3 7) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x2 : p 0 2) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1029 h t _x5 _x11 _x12 _x17 _x18)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2403 h _x12 _x11 t _x22 _x18 _x17)
  exact c1646 h h0 _x2 _x15 _x19 h1 _x27
theorem c4674 (_x12 : ¬ p 1 6) (_x9 : p 1 3) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4672 h t _x9 _x21 _x17 _x18 _x4 _x3 _x2
  have h1 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : p 3 4 := Classical.byContradiction (fun t => c2331 h _x12 h1 t h0 _x18 _x17)
  have h5 : p 5 7 := Classical.byContradiction (fun t => c4668 h t _x12 _x9 _x21 _x17 _x18 _x4 _x3 _x2)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c4673 h t h5 h4 _x12 h0 _x17 _x18 h2 h3 _x2)
  have h7 : ¬ p 2 5 := fun t => c92 h _x4 _x3 _x9 h6 t h2
  have h8 : ¬ p 4 5 := fun t => c76 h _x3 _x2 h2 t h6 _x9
  have h9 : ¬ p 4 7 := fun t => c1232 h _x4 _x3 _x9 h6 h5 t
  have h10 : ¬ p 0 7 := fun t => c1270 h t _x4 h4 _x9 h6 h5
  have h11 : p 2 3 := Classical.byContradiction (fun t => c2339 h _x12 h1 h9 h0 t _x17)
  have h12 : p 0 6 := Classical.byContradiction (fun t => c1959 h h10 t _x17 h7 h8 h9)
  have h13 : p 0 1 := Classical.byContradiction (fun t => c813 h h3 t h1 h9 _x18 h7)
  have h14 : p 4 6 := Classical.byContradiction (fun t => c1945 h h10 h3 h8 t _x17 _x18)
  exact c134 h h12 h13 _x9 h11 h2 h14
theorem c4675 (_x27 : ¬ p 5 7) (_x8 : ¬ p 1 2) (_x12 : p 1 6) (_x22 : ¬ p 3 7) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h1 : ¬ p 4 6 := fun t => c196 h _x3 _x2 h0 t _x12 _x9
  have h2 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : p 1 5 := Classical.byContradiction (fun t => c2459 h t h2 h1 _x17 _x18 _x27)
  have h5 : ¬ p 2 5 := fun t => c92 h _x4 _x3 _x9 h4 t h0
  have h6 : ¬ p 4 5 := fun t => c76 h _x3 _x2 h0 t h4 _x9
  have h7 : p 3 4 := Classical.byContradiction (fun t => c2193 h h2 _x8 h5 _x27 _x22 t)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c785 h t h3 h5 _x8 h2 h1)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c2635 h _x18 _x17 h1 h6 t _x22)
  exact c1154 h h8 _x4 h7 h9 h4 _x12
theorem c4676 (_x13 : ¬ p 1 7) (_x11 : ¬ p 1 5) (_x24 : ¬ p 4 6) (_x12 : p 1 6) (_x22 : ¬ p 3 7) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2333 h _x13 _x10 _x24 _x17 t _x22)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c1031 h t _x5 _x11 _x13 _x18 _x17)
  exact c236 h h1 _x4 _x15 h0 _x9 _x12
theorem c4677 (_x11 : ¬ p 1 5) (_x9 : p 1 3) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4672 h t _x9 _x21 _x17 _x18 _x4 _x3 _x2
  have h1 : p 1 6 := Classical.byContradiction (fun t => c4674 h t _x9 _x21 _x17 _x18 _x4 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h3 : ¬ p 1 2 := fun t => c226 h _x4 _x3 _x21 h1 t h2
  have h4 : p 5 7 := Classical.byContradiction (fun t => c4675 h t h3 h1 h0 _x9 _x17 _x18 _x4 _x3 _x2)
  have h5 : ¬ p 4 6 := fun t => c196 h _x3 _x2 h2 t h1 _x9
  have h6 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h7 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h8 : p 1 7 := Classical.byContradiction (fun t => c4676 h t _x11 h5 h1 h0 _x9 _x17 _x18 h6 h2 h7 _x4)
  have h9 : ¬ p 4 7 := fun t => c316 h _x3 _x2 h2 t h8 _x9
  have h10 : ¬ p 4 5 := fun t => c1236 h _x4 _x3 _x9 h8 h4 t
  have h11 : ¬ p 0 6 := fun t => c4409 h h8 t _x11 _x9 _x21 _x18 h4 _x17 h6 _x4 _x3
  exact c1947 h h11 h7 h10 h9 _x18 _x17
theorem c4678 (_x9 : p 1 3) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h2 : ¬ p 3 7 := fun t => c4672 h t _x9 _x21 _x17 _x18 _x4 _x3 _x2
  have h3 : p 1 6 := Classical.byContradiction (fun t => c4674 h t _x9 _x21 _x17 _x18 _x4 _x3 _x2)
  have h4 : ¬ p 4 6 := fun t => c196 h _x3 _x2 h0 t h3 _x9
  have h5 : ¬ p 1 2 := fun t => c226 h _x4 _x3 _x21 h3 t h0
  have h6 : p 5 7 := Classical.byContradiction (fun t => c4675 h t h5 h3 h2 _x9 _x17 _x18 _x4 _x3 _x2)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c4677 h t _x9 _x21 _x17 _x18 _x4 _x3 _x2)
  have h8 : ¬ p 4 5 := fun t => c76 h _x3 _x2 h0 t h7 _x9
  have h9 : ¬ p 0 7 := fun t => c1402 h t _x3 _x21 h3 h7 h6
  exact c1945 h h9 h1 h8 h4 _x17 _x18
theorem c4679 (_x27 : ¬ p 5 7) (_x12 : ¬ p 1 6) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4678 h t _x21 _x17 _x18 _x4 _x3 _x2
  have h1 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : p 0 1 := Classical.byContradiction (fun t => c995 h h3 t _x12 _x17 _x18 _x27)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c2455 h _x12 h1 t _x27 _x18 _x17)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c2383 h _x12 h0 t _x27 _x18 _x17)
  have h7 : ¬ p 1 2 := fun t => c8 h _x3 h4 t h2 h5 h6
  have h8 : ¬ p 0 6 := fun t => c1530 h t _x2 h2 h5 h6 _x21
  exact c1043 h h8 h3 _x27 _x18 h7 _x12
theorem c4680 (_x22 : p 3 7) (_x12 : ¬ p 1 6) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4678 h t _x21 _x17 _x18 _x4 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c4679 h t _x12 _x21 _x17 _x18 _x4 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c3620 h _x21 _x18 _x4 h0 t h1
  have h3 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h4 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h5 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h6 : ¬ p 2 5 := fun t => c1716 h _x4 _x3 _x22 h1 t h4
  have h7 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h4 t h1 _x22
  have h8 : p 4 7 := Classical.byContradiction (fun t => c2463 h _x12 h3 t _x18 h6 h2)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c2453 h t h3 h7 h2 _x17 _x18)
  have h10 : ¬ p 0 6 := fun t => c1760 h t _x2 h4 h8 _x22 _x21
  have h11 : ¬ p 1 2 := fun t => c346 h _x4 _x3 _x22 h9 t h4
  exact c789 h h10 h5 h7 h3 h11 _x17
theorem c4681 (_x12 : ¬ p 1 6) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4678 h t _x21 _x17 _x18 _x4 _x3 _x2
  have h1 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : p 5 7 := Classical.byContradiction (fun t => c4679 h t _x12 _x21 _x17 _x18 _x4 _x3 _x2)
  have h5 : ¬ p 5 6 := fun t => c3620 h _x21 _x18 _x4 h0 t h4
  have h6 : ¬ p 3 7 := fun t => c4680 h t _x12 _x21 _x17 _x18 _x4 _x3 _x2
  have h7 : p 3 4 := Classical.byContradiction (fun t => c2331 h _x12 h1 t h6 _x18 _x17)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c2391 h _x12 h0 h6 _x18 t h5)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1421 h t h3 h5 _x12 h0 h6)
  exact c1694 h h9 _x3 h7 h2 h8 h4
theorem c4682 (_x24 : p 4 6) (_x22 : p 3 7) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c4681 h t _x21 _x17 _x18 _x4 _x3 _x2)
  have h2 : ¬ p 1 2 := fun t => c226 h _x4 _x3 _x21 h1 t h0
  have h3 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 0 7 := fun t => c1758 h t _x2 h0 _x24 _x21 _x22
  have h6 : ¬ p 1 7 := fun t => c1338 h _x4 _x3 _x22 t h1 _x24
  have h7 : p 4 5 := Classical.byContradiction (fun t => c909 h h5 h4 t h3 h2 _x18)
  have h8 : p 5 6 := Classical.byContradiction (fun t => c1039 h h5 h4 t _x17 h2 h6)
  exact c1532 h _x3 _x2 h0 h7 h8 _x21
theorem c4683 (_x22 : p 3 7) (_x27 : ¬ p 5 7) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c4681 h t _x21 _x17 _x18 _x4 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c4678 h t _x21 _x17 _x18 _x4 _x3 _x2
  have h2 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 4 6 := fun t => c4682 h t _x22 _x21 _x17 _x18 _x4 _x3 _x2
  have h6 : p 1 5 := Classical.byContradiction (fun t => c2459 h t h2 h5 _x17 _x18 _x27)
  have h7 : ¬ p 2 5 := fun t => c432 h _x3 _x2 t h6 h0 _x21
  have h8 : ¬ p 4 5 := fun t => c1136 h _x4 _x3 _x21 h0 h6 t
  have h9 : p 1 7 := Classical.byContradiction (fun t => c2457 h t h2 h5 _x17 h7 _x27)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c693 h h4 t h2 h5 _x17 h7)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c2219 h h2 h1 t _x18 _x27 h8)
  exact c282 h _x4 h10 h9 _x22 h11 h3
theorem c4684 (_x27 : ¬ p 5 7) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c4681 h t _x21 _x17 _x18 _x4 _x3 _x2)
  have h2 : ¬ p 1 2 := fun t => c226 h _x4 _x3 _x21 h1 t h0
  have h3 : ¬ p 1 3 := fun t => c4678 h t _x21 _x17 _x18 _x4 _x3 _x2
  have h4 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h5 : ¬ p 3 7 := fun t => c4683 h t _x27 _x21 _x17 _x18 _x4 _x3 _x2
  have h6 : p 5 6 := Classical.byContradiction (fun t => c2367 h h3 h2 _x17 t _x27 h5)
  have h7 : ¬ p 2 5 := fun t => c1596 h _x4 _x3 _x21 h6 t h0
  have h8 : ¬ p 4 5 := fun t => c1532 h _x3 _x2 h0 t h6 _x21
  exact c2239 h h4 h3 h5 _x18 h7 h8
theorem c4685 (_x22 : p 3 7) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c4684 h t _x21 _x17 _x18 _x4 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c4681 h t _x21 _x17 _x18 _x4 _x3 _x2)
  have h3 : ¬ p 1 2 := fun t => c226 h _x4 _x3 _x21 h2 t h1
  have h4 : ¬ p 1 3 := fun t => c4678 h t _x21 _x17 _x18 _x4 _x3 _x2
  have h5 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h6 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h7 : ¬ p 2 5 := fun t => c1716 h _x4 _x3 _x22 h0 t h1
  have h8 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h1 t h0 _x22
  have h9 : ¬ p 4 6 := fun t => c4682 h t _x22 _x21 _x17 _x18 _x4 _x3 _x2
  have h10 : p 3 5 := Classical.byContradiction (fun t => c2111 h h5 h4 t h7 _x17 h9)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c693 h h6 t h5 h9 _x17 h7)
  have h12 : p 0 7 := Classical.byContradiction (fun t => c909 h t h6 h8 h5 h3 _x18)
  exact c1378 h h12 h11 h2 _x21 h10 h0
theorem c4686 (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h1 : ¬ p 1 3 := fun t => c4678 h t _x21 _x17 _x18 _x4 _x3 _x2
  have h2 : p 1 6 := Classical.byContradiction (fun t => c4681 h t _x21 _x17 _x18 _x4 _x3 _x2)
  have h3 : p 5 7 := Classical.byContradiction (fun t => c4684 h t _x21 _x17 _x18 _x4 _x3 _x2)
  have h4 : ¬ p 5 6 := fun t => c3620 h _x21 _x18 _x4 h1 t h3
  have h5 : ¬ p 3 7 := fun t => c4685 h t _x21 _x17 _x18 _x4 _x3 _x2
  have h6 : p 1 5 := Classical.byContradiction (fun t => c2393 h t h1 h5 _x18 _x17 h4)
  have h7 : ¬ p 2 5 := fun t => c432 h _x3 _x2 t h6 h2 _x21
  have h8 : ¬ p 4 5 := fun t => c1136 h _x4 _x3 _x21 h2 h6 t
  exact c2239 h h0 h1 h5 _x18 h7 h8
theorem c4687 (_x12 : ¬ p 1 6) (_x22 : p 3 7) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x21 : ¬ p 3 6) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x2 : p 0 2) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c995 h _x5 t _x12 _x17 _x18 _x27)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c2455 h _x12 _x10 t _x27 _x18 _x17)
  have h2 : ¬ p 4 7 := fun t => c264 h _x2 h0 _x9 _x22 t _x15
  have h3 : ¬ p 3 5 := fun t => c24 h _x2 h0 _x9 t h1 _x15
  exact c2539 h _x12 _x10 h2 _x27 h3 _x21
theorem c4688 (_x22 : p 3 7) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c4686 h t _x17 _x18 _x4 _x3 _x2
  have h1 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : p 1 6 := Classical.byContradiction (fun t => c4687 h t _x22 _x9 _x27 h0 _x17 _x18 h1 h2 h3 _x2)
  have h5 : ¬ p 4 6 := fun t => c196 h _x3 _x2 h2 t h4 _x9
  have h6 : p 1 5 := Classical.byContradiction (fun t => c2459 h t h1 h5 _x17 _x18 _x27)
  have h7 : ¬ p 2 5 := fun t => c92 h _x4 _x3 _x9 h6 t h2
  have h8 : ¬ p 4 5 := fun t => c76 h _x3 _x2 h2 t h6 _x9
  have h9 : p 1 7 := Classical.byContradiction (fun t => c2457 h t h1 h5 _x17 h7 _x27)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c693 h h3 t h1 h5 _x17 h7)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c2577 h _x18 t h0 h5 h8 _x27)
  exact c282 h _x4 h10 h9 _x22 h11 h2
theorem c4689 (_x12 : ¬ p 1 6) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4688 h t _x9 _x27 _x17 _x18 _x4 _x3 _x2
  have h1 : ¬ p 3 6 := fun t => c4686 h t _x17 _x18 _x4 _x3 _x2
  have h2 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : p 4 5 := Classical.byContradiction (fun t => c2527 h _x12 h2 t _x27 h0 h1)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c995 h h4 t _x12 _x17 _x18 _x27)
  have h7 : ¬ p 1 5 := fun t => c76 h _x3 _x2 h3 h5 t _x9
  have h8 : ¬ p 3 5 := fun t => c24 h _x2 h6 _x9 t h5 h3
  exact c2403 h _x12 h7 h8 h0 _x18 _x17
theorem c4690 (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c4686 h t _x17 _x18 _x4 _x3 _x2
  have h1 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h3 : ¬ p 3 7 := fun t => c4688 h t _x9 _x27 _x17 _x18 _x4 _x3 _x2
  have h4 : p 1 6 := Classical.byContradiction (fun t => c4689 h t _x9 _x27 _x17 _x18 _x4 _x3 _x2)
  have h5 : ¬ p 4 6 := fun t => c196 h _x3 _x2 h2 t h4 _x9
  have h6 : p 1 2 := Classical.byContradiction (fun t => c4675 h _x27 t h4 h3 _x9 _x17 _x18 _x4 _x3 _x2)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c2531 h t h1 h5 h0 h3 _x27)
  have h8 : ¬ p 3 5 := fun t => c106 h _x4 _x3 t h7 h6 h2
  have h9 : ¬ p 4 5 := fun t => c76 h _x3 _x2 h2 t h7 _x9
  exact c2635 h _x18 _x17 h5 h9 h8 h3
theorem c4691 (_x12 : ¬ p 1 6) (_x22 : p 3 7) (_x25 : p 4 7) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x5 : ¬ p 0 5) (_x4 : p 0 4) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c995 h _x5 t _x12 _x17 _x18 _x27)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2383 h _x12 _x9 t _x27 _x18 _x17)
  exact c1204 h _x4 h0 _x11 h1 _x22 _x25
theorem c4692 (_x23 : ¬ p 4 5) (_x12 : p 1 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x21 : ¬ p 3 6) (_x17 : ¬ p 2 6) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c1173 h t _x5 _x23 _x10 _x9 _x21)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2119 h _x10 _x9 _x21 _x17 t _x23)
  exact c770 h h0 _x4 _x15 h1 _x11 _x12
theorem c4693 (_x22 : p 3 7) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h1 : ¬ p 3 6 := fun t => c4686 h t _x17 _x18 _x4 _x3 _x2
  have h2 : ¬ p 1 3 := fun t => c4690 h t _x27 _x17 _x18 _x4 _x3 _x2
  have h3 : p 4 7 := Classical.byContradiction (fun t => c2315 h h0 h2 h1 _x17 _x18 t)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c2387 h t h2 h1 _x17 _x18 _x27)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h6 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h7 : p 1 6 := Classical.byContradiction (fun t => c4691 h t _x22 h3 h4 h2 _x27 _x17 _x18 h6 _x4)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c4692 h t h7 h4 h2 h1 _x17 h0 h5 h6 _x4)
  have h9 : ¬ p 0 6 := fun t => c738 h t _x2 h5 h8 h4 h7
  have h10 : ¬ p 1 7 := fun t => c1256 h _x4 _x3 _x22 t h4 h8
  exact c1425 h h9 h6 _x27 h10 h2 h1
theorem c4694 (_x12 : ¬ p 1 6) (_x24 : p 4 6) (_x22 : ¬ p 3 7) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x15 : p 2 4) (_x5 : ¬ p 0 5) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c995 h _x5 t _x12 _x17 _x18 _x27)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c1427 h t _x5 _x27 _x22 _x9 _x12)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2395 h _x12 _x9 _x22 _x27 t _x17)
  exact c698 h h1 h0 _x11 h2 _x15 _x24
theorem c4695 (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c4686 h t _x17 _x18 _x4 _x3 _x2
  have h1 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : ¬ p 1 3 := fun t => c4690 h t _x27 _x17 _x18 _x4 _x3 _x2
  have h5 : p 1 5 := Classical.byContradiction (fun t => c2387 h t h4 h0 _x17 _x18 _x27)
  have h6 : ¬ p 3 7 := fun t => c4693 h t _x27 _x17 _x18 _x4 _x3 _x2
  have h7 : p 4 6 := Classical.byContradiction (fun t => c2321 h h1 h4 h6 _x18 _x17 t)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c4694 h t h7 h6 h5 h4 _x27 _x17 _x18 h2 h3)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c4692 h t h8 h5 h4 h0 _x17 h1 h2 h3 _x4)
  have h10 : ¬ p 2 5 := fun t => c744 h _x4 _x2 t h5 h8 h7
  have h11 : ¬ p 0 6 := fun t => c738 h t _x2 h2 h9 h5 h8
  exact c1871 h h11 h3 h10 _x18 h6 h0
theorem c4696 (_x7 : p 0 7) (_x14 : p 2 3) (_x23 : ¬ p 4 5) (_x22 : p 3 7) (_x9 : p 1 3) (_x27 : p 5 7) (_x21 : ¬ p 3 6) (_x17 : ¬ p 2 6) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x4 : p 0 4) : False := by
  have h0 : ¬ p 1 2 := fun t => c354 h _x7 _x4 _x15 t _x9 _x22
  have h1 : ¬ p 3 5 := fun t => c1718 h _x7 _x4 _x15 _x14 t _x27
  exact c2079 h _x10 h0 _x17 _x21 h1 _x23
theorem c4697 (_x12 : ¬ p 1 6) (_x23 : ¬ p 4 5) (_x22 : p 3 7) (_x9 : p 1 3) (_x27 : p 5 7) (_x21 : ¬ p 3 6) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 2 5 := fun t => c1716 h _x4 _x3 _x22 _x27 t _x15
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2141 h _x12 _x10 _x23 h0 t _x21)
  have h2 : ¬ p 0 7 := fun t => c4696 h t h1 _x23 _x22 _x9 _x27 _x21 _x17 _x10 _x15 _x4
  have h3 : p 3 5 := Classical.byContradiction (fun t => c1873 h h2 _x5 t _x21 _x17 _x18)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c909 h h2 _x5 _x23 _x10 t _x18)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c1029 h h2 _x5 t _x12 _x17 _x18)
  exact c106 h _x4 _x3 h3 h5 h4 _x15
theorem c4698 (_x22 : p 3 7) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c4695 h t _x17 _x18 _x4 _x3 _x2)
  have h1 : ¬ p 3 6 := fun t => c4686 h t _x17 _x18 _x4 _x3 _x2
  have h2 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h3 t h0 _x22
  have h6 : p 1 6 := Classical.byContradiction (fun t => c4697 h t h5 _x22 _x9 h0 h1 _x17 _x18 h2 h3 h4 _x4 _x3)
  have h7 : ¬ p 4 6 := fun t => c196 h _x3 _x2 h3 t h6 _x9
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1945 h t h4 h5 h7 _x17 _x18)
  have h9 : ¬ p 1 2 := fun t => c354 h h8 _x4 h3 t _x9 _x22
  have h10 : ¬ p 5 6 := fun t => c1394 h h8 _x3 _x9 h6 t h0
  have h11 : ¬ p 2 3 := fun t => c4696 h h8 t h5 _x22 _x9 h0 h1 _x17 h2 h3 _x4
  exact c2051 h h2 h9 h11 h1 h10 h5
theorem c4699 (_x12 : ¬ p 1 6) (_x22 : ¬ p 3 7) (_x9 : p 1 3) (_x27 : p 5 7) (_x21 : ¬ p 3 6) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c2331 h _x12 _x10 t _x22 _x18 _x17)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c4673 h t _x27 h0 _x12 _x22 _x17 _x18 _x15 _x5 _x2)
  have h2 : ¬ p 2 5 := fun t => c78 h _x4 _x2 t h1 _x9 h0
  have h3 : ¬ p 0 7 := fun t => c1270 h t _x4 h0 _x9 h1 _x27
  exact c1869 h h3 _x5 h2 _x17 _x21 _x22
theorem c4700 (_x13 : p 1 7) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c4686 h t _x17 _x18 _x4 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c4698 h t _x9 _x17 _x18 _x4 _x3 _x2
  have h2 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : p 5 7 := Classical.byContradiction (fun t => c4695 h t _x17 _x18 _x4 _x3 _x2)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c4699 h t h1 _x9 h5 h0 _x17 _x18 h2 h3 h4 _x4 _x2)
  have h7 : ¬ p 4 6 := fun t => c196 h _x3 _x2 h3 t h6 _x9
  have h8 : p 1 2 := Classical.byContradiction (fun t => c2299 h h2 t _x18 h1 h0 h7)
  have h9 : ¬ p 4 7 := fun t => c316 h _x3 _x2 h3 t _x13 _x9
  have h10 : ¬ p 4 5 := fun t => c1236 h _x4 _x3 _x9 _x13 h5 t
  have h11 : ¬ p 3 5 := fun t => c540 h _x3 _x2 h8 _x13 h5 t
  exact c2631 h _x18 _x17 h0 h11 h10 h9
theorem c4701 (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c4695 h t _x17 _x18 _x4 _x3 _x2)
  have h1 : ¬ p 3 6 := fun t => c4686 h t _x17 _x18 _x4 _x3 _x2
  have h2 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 3 7 := fun t => c4698 h t _x9 _x17 _x18 _x4 _x3 _x2
  have h6 : p 1 6 := Classical.byContradiction (fun t => c4699 h t h5 _x9 h0 h1 _x17 _x18 h2 h3 h4 _x4 _x2)
  have h7 : ¬ p 4 6 := fun t => c196 h _x3 _x2 h3 t h6 _x9
  have h8 : ¬ p 1 7 := fun t => c4700 h t _x9 _x17 _x18 _x4 _x3 _x2
  have h9 : p 2 3 := Classical.byContradiction (fun t => c2333 h h8 h2 h7 _x17 t h5)
  have h10 : p 3 4 := Classical.byContradiction (fun t => c2329 h h8 h2 t h1 _x17 _x18)
  have h11 : p 1 5 := Classical.byContradiction (fun t => c4676 h h8 t h7 h6 h5 _x9 _x17 _x18 h2 h3 h4 _x4)
  have h12 : ¬ p 0 6 := fun t => c236 h t _x4 h3 h9 _x9 h6
  have h13 : ¬ p 2 5 := fun t => c78 h _x4 _x2 t h11 _x9 h10
  exact c1871 h h12 h4 h13 _x18 h5 h1
theorem c4702 (_x22 : p 3 7) (_x9 : ¬ p 1 3) (_x27 : p 5 7) (_x21 : ¬ p 3 6) (_x17 : ¬ p 2 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h2 : ¬ p 2 5 := fun t => c1716 h _x4 _x3 _x22 _x27 t h1
  have h3 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h1 t _x27 _x22
  exact c2119 h h0 _x9 _x21 _x17 h2 h3
theorem c4703 (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h2 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h3 : ¬ p 3 6 := fun t => c4686 h t _x17 _x18 _x4 _x3 _x2
  have h4 : p 5 7 := Classical.byContradiction (fun t => c4695 h t _x17 _x18 _x4 _x3 _x2)
  have h5 : ¬ p 1 3 := fun t => c4701 h t _x17 _x18 _x4 _x3 _x2
  have h6 : p 4 7 := Classical.byContradiction (fun t => c2315 h h0 h5 h3 _x17 _x18 t)
  have h7 : ¬ p 5 6 := fun t => c3393 h h6 t h4
  have h8 : ¬ p 3 5 := fun t => c1656 h _x3 _x2 h1 h6 h4 t
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1873 h t h2 h8 h3 _x17 _x18)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c2381 h t h5 h8 h7 _x17 _x18)
  have h11 : ¬ p 3 7 := fun t => c4702 h t h5 h4 h3 _x17 _x4 _x3 _x2
  have h12 : p 4 6 := Classical.byContradiction (fun t => c2321 h h0 h5 h11 _x18 _x17 t)
  have h13 : p 1 5 := Classical.byContradiction (fun t => c2393 h t h5 h11 _x18 _x17 h7)
  have h14 : ¬ p 1 6 := fun t => c1474 h h9 _x4 h12 t h13 h4
  have h15 : ¬ p 2 5 := fun t => c890 h h9 _x4 h1 t h13 h10
  exact c2391 h h14 h5 h11 _x18 h15 h7
theorem c4704 (_x22 : p 3 7) (_x9 : p 1 3) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c4703 h t _x18 _x4 _x3 _x2)
  have h2 : ¬ p 0 1 := fun t => c142 h _x4 t _x9 _x21 h1 h0
  have h3 : ¬ p 1 6 := fun t => c212 h _x4 _x3 _x9 t h1 h0
  have h4 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h5 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h6 : ¬ p 0 7 := fun t => c1798 h t _x4 h0 h1 _x21 _x22
  have h7 : ¬ p 4 7 := fun t => c1764 h _x4 _x2 h1 _x21 _x22 t
  have h8 : p 2 5 := Classical.byContradiction (fun t => c813 h h5 h2 h4 h7 _x18 t)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c1493 h h6 h5 t h3 h4 h7)
  exact c1596 h _x4 _x3 _x21 h9 h8 h0
theorem c4705 (_x24 : ¬ p 4 6) (_x26 : ¬ p 5 6) (_x23 : ¬ p 4 5) (_x1 : ¬ p 0 1) (_x12 : ¬ p 1 6) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x18 : ¬ p 2 7) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x3 : p 0 3) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c2445 h _x12 t _x18 _x27 _x23 _x24)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1441 h t _x1 _x10 _x24 _x26 _x27)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c1451 h _x5 _x1 _x12 _x24 t _x27)
  exact c326 h h1 _x3 _x9 h0 _x15 h2
theorem c4706 (_x16 : p 2 5) (_x22 : ¬ p 3 7) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x21 : p 3 6) (_x17 : p 2 6) (_x18 : ¬ p 2 7) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 0 1 := fun t => c142 h _x4 t _x9 _x21 _x17 _x15
  have h1 : ¬ p 1 6 := fun t => c212 h _x4 _x3 _x9 t _x17 _x15
  have h2 : ¬ p 4 5 := fun t => c1592 h _x4 _x3 _x21 _x17 _x16 t
  have h3 : ¬ p 5 6 := fun t => c1596 h _x4 _x3 _x21 t _x16 _x15
  have h4 : p 4 6 := Classical.byContradiction (fun t => c4705 h t h3 h2 h0 h1 _x9 _x27 _x18 _x10 _x15 _x5 _x3)
  have h5 : ¬ p 1 2 := fun t => c208 h _x4 _x3 _x9 t _x17 h4
  have h6 : ¬ p 3 5 := fun t => c1584 h _x4 _x3 t _x16 _x17 h4
  exact c2369 h h1 h5 _x18 _x22 h6 h3
theorem c4707 (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4703 h t _x18 _x4 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : ¬ p 1 6 := fun t => c212 h _x4 _x3 _x9 t h0 h2
  have h5 : ¬ p 0 1 := fun t => c142 h _x4 t _x9 _x21 h0 h2
  have h6 : ¬ p 3 7 := fun t => c4704 h t _x9 _x21 _x18 _x4 _x3 _x2
  have h7 : p 3 4 := Classical.byContradiction (fun t => c1191 h h3 h5 h1 t h6 _x27)
  have h8 : ¬ p 2 5 := fun t => c4706 h t h6 _x9 _x27 _x21 h0 _x18 h1 h2 h3 _x4 _x3
  have h9 : p 4 7 := Classical.byContradiction (fun t => c813 h h3 h5 h1 t _x18 h8)
  have h10 : ¬ p 1 7 := fun t => c316 h _x3 _x2 h2 h9 t _x9
  have h11 : ¬ p 0 7 := fun t => c1786 h t _x3 _x21 h0 h2 h9
  have h12 : p 0 6 := Classical.byContradiction (fun t => c1035 h t h3 h8 _x18 h10 h4)
  have h13 : p 2 3 := Classical.byContradiction (fun t => c521 h h3 h5 h10 h6 t h8)
  have h14 : p 4 5 := Classical.byContradiction (fun t => c809 h h11 h5 h1 t h8 _x18)
  have h15 : p 5 6 := Classical.byContradiction (fun t => c997 h h11 h5 h4 t h8 _x18)
  exact c1514 h h12 _x2 h13 h7 h14 h15
theorem c4708 (_x22 : p 3 7) (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x21 : p 3 6) (_x17 : p 2 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h2 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h3 : ¬ p 0 7 := fun t => c1798 h t _x4 h1 _x17 _x21 _x22
  have h4 : ¬ p 4 7 := fun t => c1764 h _x4 _x2 _x17 _x21 _x22 t
  have h5 : p 3 5 := Classical.byContradiction (fun t => c1289 h h3 h2 t _x9 h0 h4)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c1493 h h3 h2 t _x12 h0 h4)
  exact c1588 h _x4 _x3 h5 h6 _x17 h1
theorem c4709 (_x16 : p 2 5) (_x22 : ¬ p 3 7) (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x21 : p 3 6) (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 4 5 := fun t => c1592 h _x4 _x3 _x21 _x17 _x16 t
  have h1 : ¬ p 5 6 := fun t => c1596 h _x4 _x3 _x21 t _x16 _x15
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1293 h t _x5 h0 _x10 _x9 _x22)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c2513 h _x12 _x9 _x22 t h0 h1)
  exact c1786 h h2 _x3 _x21 _x17 _x15 h3
theorem c4710 (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4703 h t _x18 _x4 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : ¬ p 3 7 := fun t => c4708 h t _x12 _x9 _x21 h0 _x4 _x3 _x2
  have h5 : ¬ p 2 5 := fun t => c4709 h t h4 _x12 _x9 _x21 h0 h1 h2 h3 _x4 _x3
  have h6 : p 4 5 := Classical.byContradiction (fun t => c2239 h h1 _x9 h4 _x18 h5 t)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c2391 h _x12 _x9 h4 _x18 h5 t)
  exact c1532 h _x3 _x2 h2 h6 h7 _x21
theorem c4711 (_x22 : p 3 7) (_x8 : ¬ p 1 2) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4703 h t _x18 _x4 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : ¬ p 0 7 := fun t => c1798 h t _x4 h2 h0 _x21 _x22
  have h5 : ¬ p 4 7 := fun t => c1764 h _x4 _x2 h0 _x21 _x22 t
  have h6 : p 4 5 := Classical.byContradiction (fun t => c909 h h4 h3 t h1 _x8 _x18)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c905 h h4 h3 t _x8 h1 h5)
  exact c1592 h _x4 _x3 _x21 h0 h7 h6
theorem c4712 (_x16 : p 2 5) (_x27 : ¬ p 5 7) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c4707 h t _x27 _x21 _x18 _x4 _x3 _x2
  have h2 : p 1 6 := Classical.byContradiction (fun t => c4710 h t h1 _x21 _x18 _x4 _x3 _x2)
  have h3 : ¬ p 1 2 := fun t => c226 h _x4 _x3 _x21 h2 t h0
  have h4 : ¬ p 3 7 := fun t => c4711 h t h3 _x21 _x18 _x4 _x3 _x2
  have h5 : p 2 6 := Classical.byContradiction (fun t => c4703 h t _x18 _x4 _x3 _x2)
  have h6 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h7 : ¬ p 4 5 := fun t => c1592 h _x4 _x3 _x21 h5 _x16 t
  have h8 : ¬ p 5 6 := fun t => c1596 h _x4 _x3 _x21 t _x16 h0
  have h9 : p 3 5 := Classical.byContradiction (fun t => c2199 h h6 h3 _x18 h4 t h7)
  have h10 : p 4 6 := Classical.byContradiction (fun t => c2519 h h6 h1 h4 _x27 h8 t)
  exact c1540 h _x4 _x2 _x16 h9 _x21 h10
theorem c4713 (_x27 : ¬ p 5 7) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4703 h t _x18 _x4 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : ¬ p 1 3 := fun t => c4707 h t _x27 _x21 _x18 _x4 _x3 _x2
  have h5 : p 1 6 := Classical.byContradiction (fun t => c4710 h t h4 _x21 _x18 _x4 _x3 _x2)
  have h6 : ¬ p 1 2 := fun t => c226 h _x4 _x3 _x21 h5 t h2
  have h7 : ¬ p 3 7 := fun t => c4711 h t h6 _x21 _x18 _x4 _x3 _x2
  have h8 : ¬ p 2 5 := fun t => c4712 h t _x27 _x21 _x18 _x4 _x3 _x2
  have h9 : p 0 1 := Classical.byContradiction (fun t => c501 h h3 t h4 h7 _x18 h8)
  have h10 : p 3 4 := Classical.byContradiction (fun t => c2193 h h1 h6 h8 _x27 h7 t)
  exact c160 h _x3 h9 h5 h0 h2 h10
theorem c4714 (_x16 : p 2 5) (_x22 : ¬ p 3 7) (_x9 : p 1 3) (_x27 : p 5 7) (_x21 : p 3 6) (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 0 1 := fun t => c142 h _x4 t _x9 _x21 _x17 _x15
  have h1 : ¬ p 1 6 := fun t => c212 h _x4 _x3 _x9 t _x17 _x15
  have h2 : ¬ p 1 5 := fun t => c92 h _x4 _x3 _x9 t _x16 _x15
  have h3 : ¬ p 4 5 := fun t => c1592 h _x4 _x3 _x21 _x17 _x16 t
  have h4 : ¬ p 0 7 := fun t => c1858 h t _x3 _x21 _x17 _x16 _x27
  have h5 : ¬ p 5 6 := fun t => c1596 h _x4 _x3 _x21 t _x16 _x15
  have h6 : p 3 4 := Classical.byContradiction (fun t => c1205 h h4 h0 h2 h3 t _x22)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c1493 h h4 _x5 h5 h1 _x10 t)
  exact c2628 h _x17 _x16 _x27 h7 h6 _x21
theorem c4715 (_x9 : p 1 3) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c4713 h t _x21 _x18 _x4 _x3 _x2)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c4703 h t _x18 _x4 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 1 6 := fun t => c212 h _x4 _x3 _x9 t h1 h3
  have h6 : ¬ p 0 1 := fun t => c142 h _x4 t _x9 _x21 h1 h3
  have h7 : ¬ p 3 7 := fun t => c4704 h t _x9 _x21 _x18 _x4 _x3 _x2
  have h8 : ¬ p 2 5 := fun t => c4714 h t h7 _x9 h0 _x21 h1 h2 h3 h4 _x4 _x3
  have h9 : p 4 7 := Classical.byContradiction (fun t => c813 h h4 h6 h2 t _x18 h8)
  have h10 : ¬ p 5 6 := fun t => c3393 h h9 t h0
  have h11 : ¬ p 0 7 := fun t => c1786 h t _x3 _x21 h1 h3 h9
  exact c997 h h11 h6 h5 h10 h8 _x18
theorem c4716 (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4703 h t _x18 _x4 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : p 5 7 := Classical.byContradiction (fun t => c4713 h t _x21 _x18 _x4 _x3 _x2)
  have h5 : ¬ p 1 3 := fun t => c4715 h t _x21 _x18 _x4 _x3 _x2
  have h6 : p 1 6 := Classical.byContradiction (fun t => c4710 h t h5 _x21 _x18 _x4 _x3 _x2)
  have h7 : ¬ p 1 2 := fun t => c226 h _x4 _x3 _x21 h6 t h2
  have h8 : ¬ p 3 7 := fun t => c4711 h t h7 _x21 _x18 _x4 _x3 _x2
  have h9 : ¬ p 2 5 := fun t => c4588 h t _x21 h4 h1 h5 h0 h8 h3 _x4 _x3
  have h10 : p 0 7 := Classical.byContradiction (fun t => c593 h t h3 h9 h7 h5 h8)
  have h11 : ¬ p 4 7 := fun t => c1786 h h10 _x3 _x21 h0 h2 t
  exact c4451 h h10 h11 _x21 h5 _x18 h4 h0 h1 _x3 _x2
theorem c4717 (_x7 : p 0 7) (_x14 : p 2 3) (_x16 : p 2 5) (_x27 : ¬ p 5 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x21 : ¬ p 3 6) (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x4 : p 0 4) : False := by
  have h0 : ¬ p 3 5 := fun t => c1722 h _x7 _x4 _x15 _x16 t _x22
  have h1 : ¬ p 4 6 := fun t => c1806 h _x7 _x4 t _x17 _x14 _x22
  have h2 : ¬ p 1 7 := fun t => c356 h _x7 _x4 _x15 _x14 _x9 t
  exact c2529 h h2 _x10 h1 _x21 h0 _x27
theorem c4718 (_x23 : ¬ p 4 5) (_x7 : ¬ p 0 7) (_x11 : ¬ p 1 5) (_x27 : ¬ p 5 7) (_x22 : p 3 7) (_x12 : ¬ p 1 6) (_x9 : p 1 3) (_x21 : ¬ p 3 6) (_x17 : p 2 6) (_x18 : ¬ p 2 7) (_x10 : ¬ p 1 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c909 h _x7 _x5 _x23 _x10 t _x18)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c1501 h _x7 t _x12 _x10 _x23 _x27)
  have h2 : ¬ p 4 7 := fun t => c292 h _x4 _x2 h0 _x9 _x22 t
  have h3 : ¬ p 3 4 := fun t => c238 h h1 _x4 t _x9 h0 _x17
  exact c2555 h _x12 _x11 _x27 h2 h3 _x21
theorem c4719 (_x16 : p 2 5) (_x27 : ¬ p 5 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4703 h t _x18 _x4 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h2 : ¬ p 1 6 := fun t => c212 h _x4 _x3 _x9 t h0 h1
  have h3 : ¬ p 3 6 := fun t => c4716 h t _x18 _x4 _x3 _x2
  have h4 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h5 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h6 : ¬ p 1 5 := fun t => c92 h _x4 _x3 _x9 t _x16 h1
  have h7 : p 2 3 := Classical.byContradiction (fun t => c2409 h h2 h6 _x27 _x18 t h3)
  have h8 : ¬ p 0 7 := fun t => c4717 h t h7 _x16 _x27 _x22 _x9 h3 h0 h4 h1 _x4
  have h9 : p 4 5 := Classical.byContradiction (fun t => c4718 h t h8 h6 _x27 _x22 h2 _x9 h3 h0 _x18 h4 h5 _x4 _x2)
  have h10 : ¬ p 4 7 := fun t => c1664 h _x3 _x2 _x16 h9 t _x22
  have h11 : ¬ p 5 6 := fun t => c1572 h _x4 _x3 h7 h0 t h9
  exact c1493 h h8 h5 h11 h2 h4 h10
theorem c4720 (_x7 : p 0 7) (_x27 : ¬ p 5 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4703 h t _x18 _x4 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h2 : ¬ p 1 6 := fun t => c212 h _x4 _x3 _x9 t h0 h1
  have h3 : ¬ p 3 6 := fun t => c4716 h t _x18 _x4 _x3 _x2
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 1 2 := fun t => c354 h _x7 _x4 h1 t _x9 _x22
  have h6 : p 3 5 := Classical.byContradiction (fun t => c2373 h h2 h5 _x18 _x27 t h3)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c1043 h t h4 _x27 _x18 h5 h2)
  have h8 : ¬ p 5 6 := fun t => c1588 h _x4 _x3 h6 t h0 h1
  have h9 : ¬ p 4 5 := fun t => c1650 h _x7 _x2 h1 t h6 _x22
  have h10 : ¬ p 4 7 := fun t => c1796 h h7 _x3 _x22 t h1 h0
  exact c2441 h h2 h5 _x18 h10 h9 h8
theorem c4721 (_x23 : ¬ p 4 5) (_x7 : ¬ p 0 7) (_x16 : ¬ p 2 5) (_x27 : ¬ p 5 7) (_x22 : p 3 7) (_x12 : ¬ p 1 6) (_x9 : p 1 3) (_x21 : ¬ p 3 6) (_x17 : p 2 6) (_x18 : ¬ p 2 7) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c809 h _x7 t _x10 _x23 _x16 _x18)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2141 h _x12 _x10 _x23 _x16 t _x21)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c4718 h _x23 _x7 t _x27 _x22 _x12 _x9 _x21 _x17 _x18 _x10 _x5 _x4 _x2)
  have h3 : ¬ p 4 7 := fun t => c264 h _x2 h0 _x9 _x22 t _x15
  have h4 : ¬ p 3 5 := fun t => c42 h _x4 h0 h2 t h1 _x15
  exact c2539 h _x12 _x10 h3 _x27 h4 _x21
theorem c4722 (_x27 : ¬ p 5 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4703 h t _x18 _x4 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h2 : ¬ p 1 6 := fun t => c212 h _x4 _x3 _x9 t h0 h1
  have h3 : ¬ p 3 6 := fun t => c4716 h t _x18 _x4 _x3 _x2
  have h4 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h5 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h6 : ¬ p 2 5 := fun t => c4719 h t _x27 _x22 _x9 _x18 _x4 _x3 _x2
  have h7 : ¬ p 0 7 := fun t => c4720 h t _x27 _x22 _x9 _x18 _x4 _x3 _x2
  have h8 : p 4 5 := Classical.byContradiction (fun t => c4721 h t h7 h6 _x27 _x22 h2 _x9 h3 h0 _x18 h4 h1 h5 _x4 _x2)
  have h9 : ¬ p 1 5 := fun t => c76 h _x3 _x2 h1 h8 t _x9
  have h10 : p 2 3 := Classical.byContradiction (fun t => c2409 h h2 h9 _x27 _x18 t h3)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c1047 h h7 t h2 h9 h6 _x18)
  have h12 : ¬ p 5 6 := fun t => c1572 h _x4 _x3 h10 h0 t h8
  have h13 : ¬ p 4 7 := fun t => c1796 h h11 _x3 _x22 t h1 h0
  exact c1493 h h7 h5 h12 h2 h4 h13
theorem c4723 (_x22 : p 3 7) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4703 h t _x18 _x4 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h2 : ¬ p 1 6 := fun t => c212 h _x4 _x3 _x9 t h0 h1
  have h3 : ¬ p 3 6 := fun t => c4716 h t _x18 _x4 _x3 _x2
  have h4 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h5 : p 5 7 := Classical.byContradiction (fun t => c4722 h t _x22 _x9 _x18 _x4 _x3 _x2)
  have h6 : ¬ p 2 5 := fun t => c1716 h _x4 _x3 _x22 h5 t h1
  have h7 : ¬ p 5 6 := fun t => c1840 h _x3 _x2 h0 t h5 _x22
  have h8 : p 4 7 := Classical.byContradiction (fun t => c2463 h h2 h4 t _x18 h6 h7)
  have h9 : ¬ p 3 5 := fun t => c1656 h _x3 _x2 h1 h8 h5 t
  have h10 : ¬ p 1 7 := fun t => c316 h _x3 _x2 h1 h8 t _x9
  exact c2419 h h10 h2 h3 h9 h6 _x18
theorem c4724 (_x27 : ¬ p 5 7) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4723 h t _x9 _x18 _x4 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c4703 h t _x18 _x4 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h3 : ¬ p 1 6 := fun t => c212 h _x4 _x3 _x9 t h1 h2
  have h4 : ¬ p 3 6 := fun t => c4716 h t _x18 _x4 _x3 _x2
  have h5 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h6 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h7 : p 0 1 := Classical.byContradiction (fun t => c4546 h t h4 _x27 h5 _x9 h1 h0 h6 _x4 _x2)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c2527 h h3 h5 t _x27 h0 h4)
  have h9 : ¬ p 3 5 := fun t => c24 h _x2 h7 _x9 t h8 h2
  have h10 : ¬ p 1 5 := fun t => c76 h _x3 _x2 h2 h8 t _x9
  have h11 : p 4 7 := Classical.byContradiction (fun t => c2539 h h3 h5 t _x27 h9 h4)
  have h12 : p 4 6 := Classical.byContradiction (fun t => c2531 h h10 h5 t h4 h0 _x27)
  have h13 : p 2 3 := Classical.byContradiction (fun t => c2409 h h3 h10 _x27 _x18 t h4)
  have h14 : p 0 7 := Classical.byContradiction (fun t => c1413 h t h6 h10 h3 h4 h0)
  exact c1778 h h14 _x3 h13 h1 h12 h11
theorem c4725 (_x16 : p 2 5) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c4724 h t _x9 _x18 _x4 _x3 _x2)
  have h1 : ¬ p 3 7 := fun t => c4723 h t _x9 _x18 _x4 _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c4703 h t _x18 _x4 _x3 _x2)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h4 : ¬ p 1 6 := fun t => c212 h _x4 _x3 _x9 t h2 h3
  have h5 : ¬ p 3 6 := fun t => c4716 h t _x18 _x4 _x3 _x2
  have h6 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h7 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h8 : ¬ p 1 5 := fun t => c92 h _x4 _x3 _x9 t _x16 h3
  have h9 : ¬ p 1 7 := fun t => c556 h _x3 _x2 _x16 h0 t _x9
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1413 h t h7 h8 h4 h5 h1)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c1415 h t h7 h8 h9 h1 h5)
  have h12 : ¬ p 5 6 := fun t => c1922 h h10 _x4 h3 h2 t h0
  have h13 : ¬ p 4 7 := fun t => c1940 h h11 _x4 t h0 _x16 h2
  exact c2537 h h8 h6 h13 h1 h5 h12
theorem c4726 (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c4716 h t _x18 _x4 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c4703 h t _x18 _x4 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 1 6 := fun t => c212 h _x4 _x3 _x9 t h1 h3
  have h6 : ¬ p 3 7 := fun t => c4723 h t _x9 _x18 _x4 _x3 _x2
  have h7 : p 5 7 := Classical.byContradiction (fun t => c4724 h t _x9 _x18 _x4 _x3 _x2)
  have h8 : ¬ p 2 5 := fun t => c4725 h t _x9 _x18 _x4 _x3 _x2
  have h9 : p 0 6 := Classical.byContradiction (fun t => c1871 h t h4 h8 _x18 h6 h0)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c2399 h h5 t h8 _x18 h6 h0)
  have h11 : ¬ p 5 6 := fun t => c3841 h h10 h7 h6 h2 t h9 _x4 _x3 _x2
  have h12 : ¬ p 4 7 := fun t => c1232 h _x4 _x3 _x9 h10 h7 t
  exact c2463 h h5 h2 h12 _x18 h8 h11
theorem c4728 (_x25 : ¬ p 4 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x9 : ¬ p 1 3) (_x21 : ¬ p 3 6) (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c2511 h _x10 _x9 _x21 t _x27 _x25)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2539 h _x12 _x10 _x25 _x27 t _x21)
  exact c1588 h _x4 _x3 h1 h0 _x17 _x15
theorem c4729 (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x22 : p 3 7) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4726 h t _x18 _x4 _x3 _x2
  have h1 : ¬ p 3 6 := fun t => c4716 h t _x18 _x4 _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c4703 h t _x18 _x4 _x3 _x2)
  have h3 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h4 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h5 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h6 : p 4 7 := Classical.byContradiction (fun t => c4728 h t _x12 _x27 h0 h1 h2 h3 h4 _x4 _x3)
  have h7 : ¬ p 0 6 := fun t => c1796 h t _x3 _x22 h6 h4 h2
  have h8 : ¬ p 4 6 := fun t => c1768 h _x3 _x2 h2 t h6 _x22
  have h9 : p 1 7 := Classical.byContradiction (fun t => c1425 h h7 h5 _x27 t h0 h1)
  have h10 : p 4 5 := Classical.byContradiction (fun t => c1173 h h7 h5 t h3 h0 h1)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c1043 h h7 h5 _x27 _x18 t _x12)
  have h12 : p 3 5 := Classical.byContradiction (fun t => c1169 h h7 h5 t h0 h3 h8)
  exact c2178 h h9 h11 h4 h10 h12 _x22
theorem c4730 (_x27 : ¬ p 5 7) (_x22 : p 3 7) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4726 h t _x18 _x4 _x3 _x2
  have h1 : ¬ p 3 6 := fun t => c4716 h t _x18 _x4 _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c4703 h t _x18 _x4 _x3 _x2)
  have h3 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h4 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h5 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h6 : p 1 6 := Classical.byContradiction (fun t => c4729 h t _x27 _x22 _x18 _x4 _x3 _x2)
  have h7 : ¬ p 1 7 := fun t => c636 h _x3 _x2 h2 h6 t _x22
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1425 h t h5 _x27 h7 h0 h1)
  have h9 : ¬ p 4 7 := fun t => c1796 h h8 _x3 _x22 t h4 h2
  have h10 : p 5 6 := Classical.byContradiction (fun t => c2511 h h3 h0 h1 t _x27 h9)
  have h11 : ¬ p 3 5 := fun t => c1588 h _x4 _x3 t h10 h2 h4
  have h12 : p 2 5 := Classical.byContradiction (fun t => c2231 h h3 h0 h11 t _x18 h9)
  have h13 : p 0 7 := Classical.byContradiction (fun t => c1289 h t h5 h11 h0 h3 h9)
  have h14 : ¬ p 1 5 := fun t => c770 h h8 _x4 h4 h12 t h6
  have h15 : ¬ p 2 3 := fun t => c1894 h h13 h8 h10 h12 t _x22
  exact c2265 h h14 h3 h9 _x18 h15 h11
theorem c4731 (_x22 : p 3 7) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4726 h t _x18 _x4 _x3 _x2
  have h1 : ¬ p 3 6 := fun t => c4716 h t _x18 _x4 _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c4703 h t _x18 _x4 _x3 _x2)
  have h3 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h4 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h5 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h6 : p 5 7 := Classical.byContradiction (fun t => c4730 h t _x22 _x18 _x4 _x3 _x2)
  have h7 : ¬ p 2 5 := fun t => c1716 h _x4 _x3 _x22 h6 t h4
  have h8 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h4 t h6 _x22
  have h9 : ¬ p 5 6 := fun t => c1840 h _x3 _x2 h2 t h6 _x22
  have h10 : p 0 6 := Classical.byContradiction (fun t => c1173 h t h5 h8 h3 h0 h1)
  have h11 : p 1 7 := Classical.byContradiction (fun t => c2389 h t h0 h1 h9 h7 _x18)
  have h12 : ¬ p 4 7 := fun t => c1796 h h10 _x3 _x22 t h4 h2
  have h13 : ¬ p 1 6 := fun t => c636 h _x3 _x2 h2 t h11 _x22
  have h14 : ¬ p 1 2 := fun t => c346 h _x4 _x3 _x22 h11 t h4
  exact c2441 h h13 h14 _x18 h12 h8 h9
theorem c4732 (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x21 : ¬ p 3 6) (_x17 : p 2 6) (_x18 : ¬ p 2 7) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c4728 h t _x12 _x27 _x9 _x21 _x17 _x10 _x15 _x4 _x3)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c2527 h _x12 _x10 t _x27 _x22 _x21)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c1379 h _x5 t _x12 _x21 _x22 _x27)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c1427 h t _x5 _x27 _x22 _x9 _x12)
  have h4 : ¬ p 3 5 := fun t => c1586 h h3 _x3 t h1 _x15 _x17
  have h5 : ¬ p 1 5 := fun t => c702 h h3 h2 t h1 _x15 _x17
  have h6 : ¬ p 1 7 := fun t => c934 h h3 h2 t h0 _x15 _x17
  have h7 : p 1 2 := Classical.byContradiction (fun t => c2373 h _x12 t _x18 _x27 h4 _x21)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c2529 h h6 _x10 t _x21 h4 _x27)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c2399 h _x12 h5 t _x18 _x22 _x21)
  exact c678 h h3 h2 h7 h9 h1 h8
theorem c4733 (_x23 : ¬ p 4 5) (_x20 : ¬ p 3 5) (_x6 : p 0 6) (_x25 : p 4 7) (_x12 : p 1 6) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x18 : ¬ p 2 7) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1293 h t _x5 _x23 _x10 _x9 _x22)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c2199 h _x10 t _x18 _x22 _x20 _x23)
  exact c974 h h0 _x6 _x12 h1 _x15 _x25
theorem c4734 (_x25 : p 4 7) (_x16 : p 2 5) (_x27 : ¬ p 5 7) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h3 : p 2 6 := Classical.byContradiction (fun t => c4703 h t _x18 _x4 _x3 _x2)
  have h4 : ¬ p 3 6 := fun t => c4716 h t _x18 _x4 _x3 _x2
  have h5 : ¬ p 1 3 := fun t => c4726 h t _x18 _x4 _x3 _x2
  have h6 : ¬ p 3 7 := fun t => c4731 h t _x18 _x4 _x3 _x2
  have h7 : p 1 6 := Classical.byContradiction (fun t => c4732 h t _x27 h6 h5 h4 h3 _x18 h2 h1 h0 _x4 _x3)
  have h8 : ¬ p 1 7 := fun t => c948 h _x4 _x2 h3 h7 t _x25
  have h9 : p 0 6 := Classical.byContradiction (fun t => c1425 h t h0 _x27 h8 h5 h4)
  have h10 : ¬ p 1 5 := fun t => c770 h h9 _x4 h1 _x16 t h7
  have h11 : p 4 6 := Classical.byContradiction (fun t => c2531 h h10 h2 t h4 h6 _x27)
  have h12 : ¬ p 3 5 := fun t => c1584 h _x4 _x3 t _x16 h3 h11
  have h13 : p 4 5 := Classical.byContradiction (fun t => c4733 h t h12 h9 _x25 h7 h6 h5 _x18 h2 h1 h0)
  have h14 : ¬ p 0 1 := fun t => c712 h _x4 t h7 h3 _x16 h13
  have h15 : ¬ p 2 3 := fun t => c1566 h h9 _x3 t _x16 h13 h11
  exact c495 h h0 h14 h5 h15 _x18 _x27
theorem c4735 (_x16 : p 2 5) (_x27 : ¬ p 5 7) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h3 : p 2 6 := Classical.byContradiction (fun t => c4703 h t _x18 _x4 _x3 _x2)
  have h4 : ¬ p 3 6 := fun t => c4716 h t _x18 _x4 _x3 _x2
  have h5 : ¬ p 1 3 := fun t => c4726 h t _x18 _x4 _x3 _x2
  have h6 : ¬ p 3 7 := fun t => c4731 h t _x18 _x4 _x3 _x2
  have h7 : p 1 6 := Classical.byContradiction (fun t => c4732 h t _x27 h6 h5 h4 h3 _x18 h2 h1 h0 _x4 _x3)
  have h8 : ¬ p 4 7 := fun t => c4734 h t _x16 _x27 _x18 _x4 _x3 _x2
  have h9 : p 5 6 := Classical.byContradiction (fun t => c2511 h h2 h5 h4 t _x27 h8)
  have h10 : ¬ p 3 5 := fun t => c1588 h _x4 _x3 t h9 h3 h1
  have h11 : ¬ p 0 1 := fun t => c718 h _x4 t h7 h9 _x16 h1
  exact c1197 h h0 h11 h2 h8 h6 h10
theorem c4736 (_x27 : ¬ p 5 7) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4731 h t _x18 _x4 _x3 _x2
  have h1 : ¬ p 1 3 := fun t => c4726 h t _x18 _x4 _x3 _x2
  have h2 : ¬ p 3 6 := fun t => c4716 h t _x18 _x4 _x3 _x2
  have h3 : p 2 6 := Classical.byContradiction (fun t => c4703 h t _x18 _x4 _x3 _x2)
  have h4 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h5 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h6 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h7 : p 1 6 := Classical.byContradiction (fun t => c4732 h t _x27 h0 h1 h2 h3 _x18 h4 h5 h6 _x4 _x3)
  have h8 : ¬ p 2 5 := fun t => c4735 h t _x27 _x18 _x4 _x3 _x2
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2239 h h4 h1 h0 _x18 h8 t)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c501 h h6 t h1 h0 _x18 h8)
  have h11 : ¬ p 1 5 := fun t => c752 h _x4 _x2 h3 h7 t h9
  have h12 : ¬ p 3 4 := fun t => c160 h _x3 h10 h7 h3 h5 t
  exact c2259 h h11 h4 h12 h0 _x18 h8
theorem c4737 (_x25 : p 4 7) (_x16 : p 2 5) (_x12 : ¬ p 1 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c4736 h t _x18 _x4 _x3 _x2)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c4703 h t _x18 _x4 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 3 5 := fun t => c1656 h _x3 _x2 h3 _x25 h0 t
  have h6 : ¬ p 0 6 := fun t => c1940 h t _x4 _x25 h0 _x16 h1
  have h7 : ¬ p 3 4 := fun t => c1668 h _x3 _x2 _x16 h0 _x25 t
  exact c1171 h h6 h4 h5 h7 h2 _x12
theorem c4738 (_x23 : ¬ p 4 5) (_x25 : ¬ p 4 7) (_x12 : ¬ p 1 6) (_x27 : p 5 7) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x21 : ¬ p 3 6) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1293 h t _x5 _x23 _x10 _x9 _x22)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c1173 h t _x5 _x23 _x10 _x9 _x21)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c2513 h _x12 _x9 _x22 _x25 _x23 t)
  exact c3779 h h2 _x27 _x15 _x10 _x22 _x9 h0 h1 _x4 _x2
theorem c4739 (_x25 : ¬ p 4 7) (_x12 : ¬ p 1 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c4736 h t _x18 _x4 _x3 _x2)
  have h1 : ¬ p 3 7 := fun t => c4731 h t _x18 _x4 _x3 _x2
  have h2 : ¬ p 1 3 := fun t => c4726 h t _x18 _x4 _x3 _x2
  have h3 : ¬ p 3 6 := fun t => c4716 h t _x18 _x4 _x3 _x2
  have h4 : p 2 6 := Classical.byContradiction (fun t => c4703 h t _x18 _x4 _x3 _x2)
  have h5 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h6 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h7 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h8 : p 2 3 := Classical.byContradiction (fun t => c2337 h _x12 h5 _x25 _x18 t h3)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c4738 h t _x25 _x12 h0 h1 h2 h3 h5 h6 h7 _x4 _x2)
  have h10 : ¬ p 0 7 := fun t => c1682 h t _x3 h8 h6 h9 h0
  have h11 : ¬ p 5 6 := fun t => c1572 h _x4 _x3 h8 h4 t h9
  exact c1421 h h10 h7 h11 _x12 h2 h1
theorem c4740 (_x12 : ¬ p 1 6) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c4736 h t _x18 _x4 _x3 _x2)
  have h1 : ¬ p 3 7 := fun t => c4731 h t _x18 _x4 _x3 _x2
  have h2 : ¬ p 1 3 := fun t => c4726 h t _x18 _x4 _x3 _x2
  have h3 : p 4 7 := Classical.byContradiction (fun t => c4739 h t _x12 _x18 _x4 _x3 _x2)
  have h4 : ¬ p 5 6 := fun t => c3393 h h3 t h0
  have h5 : ¬ p 2 5 := fun t => c4737 h h3 t _x12 _x18 _x4 _x3 _x2
  exact c2391 h _x12 h2 h1 _x18 h5 h4
theorem c4741 (_x25 : p 4 7) (_x16 : p 2 5) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c4740 h t _x18 _x4 _x3 _x2)
  have h1 : p 5 7 := Classical.byContradiction (fun t => c4736 h t _x18 _x4 _x3 _x2)
  have h2 : ¬ p 3 6 := fun t => c4716 h t _x18 _x4 _x3 _x2
  have h3 : p 2 6 := Classical.byContradiction (fun t => c4703 h t _x18 _x4 _x3 _x2)
  have h4 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h5 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h6 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h7 : ¬ p 1 5 := fun t => c2484 h h0 t h1 _x25 h5 h3
  have h8 : ¬ p 0 6 := fun t => c1940 h t _x4 _x25 h1 _x16 h3
  have h9 : ¬ p 3 4 := fun t => c1668 h _x3 _x2 _x16 h1 _x25 t
  exact c1167 h h8 h6 h7 h4 h9 h2
theorem c4742 (_x23 : ¬ p 4 5) (_x25 : ¬ p 4 7) (_x16 : p 2 5) (_x12 : p 1 6) (_x27 : p 5 7) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x5 : ¬ p 0 5) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1293 h t _x5 _x23 _x10 _x9 _x22)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c1185 h _x5 t _x9 _x22 _x25 _x23)
  exact c994 h h0 h1 _x12 _x17 _x16 _x27
theorem c4743 (_x16 : p 2 5) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c4740 h t _x18 _x4 _x3 _x2)
  have h1 : p 5 7 := Classical.byContradiction (fun t => c4736 h t _x18 _x4 _x3 _x2)
  have h2 : ¬ p 3 7 := fun t => c4731 h t _x18 _x4 _x3 _x2
  have h3 : ¬ p 1 3 := fun t => c4726 h t _x18 _x4 _x3 _x2
  have h4 : ¬ p 3 6 := fun t => c4716 h t _x18 _x4 _x3 _x2
  have h5 : p 2 6 := Classical.byContradiction (fun t => c4703 h t _x18 _x4 _x3 _x2)
  have h6 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h7 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h8 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h9 : ¬ p 4 7 := fun t => c4741 h t _x16 _x18 _x4 _x3 _x2
  have h10 : p 4 5 := Classical.byContradiction (fun t => c4742 h t h9 _x16 h0 h1 h2 h3 h5 h6 h8)
  have h11 : ¬ p 0 1 := fun t => c712 h _x4 t h0 h5 _x16 h10
  have h12 : p 0 6 := Classical.byContradiction (fun t => c1303 h t h11 h6 h9 h2 h4)
  have h13 : p 3 5 := Classical.byContradiction (fun t => c1197 h h8 h11 h6 h9 h2 t)
  exact c1586 h h12 _x3 h13 h10 h7 h5
theorem c4744 (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h2 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h3 : p 2 6 := Classical.byContradiction (fun t => c4703 h t _x18 _x4 _x3 _x2)
  have h4 : ¬ p 1 3 := fun t => c4726 h t _x18 _x4 _x3 _x2
  have h5 : ¬ p 3 7 := fun t => c4731 h t _x18 _x4 _x3 _x2
  have h6 : p 1 6 := Classical.byContradiction (fun t => c4740 h t _x18 _x4 _x3 _x2)
  have h7 : ¬ p 2 5 := fun t => c4743 h t _x18 _x4 _x3 _x2
  have h8 : p 4 5 := Classical.byContradiction (fun t => c2239 h h0 h4 h5 _x18 h7 t)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c501 h h2 t h4 h5 _x18 h7)
  have h10 : ¬ p 1 5 := fun t => c752 h _x4 _x2 h3 h6 t h8
  have h11 : ¬ p 3 4 := fun t => c160 h _x3 h9 h6 h3 h1 t
  exact c2259 h h10 h0 h11 h5 _x18 h7
theorem c4745 (_x21 : p 3 6) (_x22 : p 3 7) (_x27 : ¬ p 5 7) (_x13 : ¬ p 1 7) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 6 := fun t => c1800 h t _x4 _x15 _x18 _x22 _x21
  have h1 : ¬ p 4 6 := fun t => c1772 h _x4 _x2 _x18 _x22 _x21 t
  exact c1497 h h0 _x5 _x27 _x13 _x10 h1
theorem c4746 (_x25 : p 4 7) (_x16 : p 2 5) (_x21 : ¬ p 3 6) (_x22 : p 3 7) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h1 : ¬ p 4 5 := fun t => c1712 h _x4 _x3 _x22 h0 _x16 t
  have h2 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h3 : ¬ p 1 2 := fun t => c292 h _x4 _x2 t _x9 _x22 _x25
  have h4 : ¬ p 3 5 := fun t => c1704 h _x4 _x3 t _x16 h0 _x25
  exact c2079 h h2 h3 _x17 _x21 h4 h1
theorem c4747 (_x25 : ¬ p 4 7) (_x1 : ¬ p 0 1) (_x22 : p 3 7) (_x27 : ¬ p 5 7) (_x12 : ¬ p 1 6) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x3 : p 0 3) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c1499 h t _x5 _x27 _x25 _x10 _x12)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c1451 h _x5 _x1 _x12 t _x25 _x27)
  exact c1792 h h0 _x3 _x22 _x18 _x15 h1
theorem c4748 (_x22 : p 3 7) (_x27 : ¬ p 5 7) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h2 : ¬ p 1 7 := fun t => c332 h _x4 _x3 _x9 t h0 h1
  have h3 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 0 1 := fun t => c262 h _x4 t _x9 _x22 h0 h1
  have h6 : ¬ p 3 6 := fun t => c4745 h t _x22 _x27 h2 h0 h3 h1 h4 _x4 _x2
  have h7 : p 4 7 := Classical.byContradiction (fun t => c4747 h t h5 _x22 _x27 _x12 h0 h3 h1 h4 _x3)
  have h8 : ¬ p 1 2 := fun t => c292 h _x4 _x2 t _x9 _x22 h7
  have h9 : ¬ p 2 5 := fun t => c4746 h h7 t h6 _x22 _x9 _x17 _x4 _x3 _x2
  have h10 : p 0 6 := Classical.byContradiction (fun t => c1041 h t h4 _x27 h2 h8 _x17)
  have h11 : p 4 6 := Classical.byContradiction (fun t => c2457 h h2 h3 t _x17 h9 _x27)
  exact c1792 h h10 _x3 _x22 h0 h1 h11
theorem c4749 (_x25 : p 4 7) (_x26 : ¬ p 5 6) (_x16 : p 2 5) (_x22 : ¬ p 3 7) (_x13 : ¬ p 1 7) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x18 : p 2 7) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c328 h _x4 _x3 _x9 t _x18 _x25
  have h1 : ¬ p 3 5 := fun t => c1704 h _x4 _x3 t _x16 _x18 _x25
  exact c2365 h _x13 h0 _x17 _x26 h1 _x22
theorem c4750 (_x21 : p 3 6) (_x16 : p 2 5) (_x22 : ¬ p 3 7) (_x27 : ¬ p 5 7) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 1 7 := fun t => c332 h _x4 _x3 _x9 t _x18 _x15
  have h1 : ¬ p 5 6 := fun t => c1596 h _x4 _x3 _x21 t _x16 _x15
  have h2 : ¬ p 4 7 := fun t => c4749 h t h1 _x16 _x22 h0 _x9 _x17 _x18 _x4 _x3
  have h3 : p 0 6 := Classical.byContradiction (fun t => c1499 h t _x5 _x27 h2 _x10 _x12)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c2439 h _x10 t _x17 h1 _x27 h2)
  exact c234 h h3 _x4 _x15 h4 _x9 _x21
theorem c4751 (_x16 : p 2 5) (_x22 : ¬ p 3 7) (_x27 : ¬ p 5 7) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 1 7 := fun t => c332 h _x4 _x3 _x9 t _x18 _x15
  have h1 : ¬ p 1 5 := fun t => c92 h _x4 _x3 _x9 t _x16 _x15
  have h2 : ¬ p 3 6 := fun t => c4750 h t _x16 _x22 _x27 _x9 _x17 _x12 _x18 _x10 _x15 _x5 _x4 _x3
  have h3 : ¬ p 0 6 := fun t => c3679 h h2 _x17 _x15 _x27 h1 _x22 _x10 _x9 t _x3
  exact c1415 h h3 _x5 h1 h0 _x22 h2
theorem c4752 (_x27 : ¬ p 5 7) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h2 : ¬ p 1 7 := fun t => c332 h _x4 _x3 _x9 t h0 h1
  have h3 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 3 7 := fun t => c4748 h t _x27 _x9 _x17 _x12 _x4 _x3 _x2
  have h6 : ¬ p 2 5 := fun t => c4751 h t h5 _x27 _x9 _x17 _x12 h0 h3 h1 h4 _x4 _x3
  have h7 : p 4 6 := Classical.byContradiction (fun t => c2457 h h2 h3 t _x17 h6 _x27)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c2467 h _x12 h3 t _x27 h6 _x17)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c2415 h h2 _x12 _x17 h6 t h5)
  have h10 : ¬ p 1 2 := fun t => c328 h _x4 _x3 _x9 t h0 h8
  have h11 : ¬ p 3 6 := fun t => c1776 h _x3 _x2 h0 h8 h7 t
  have h12 : ¬ p 5 6 := fun t => c1536 h _x3 _x2 h1 h7 t h9
  exact c2357 h h2 h10 h6 h12 h11 h5
theorem c4753 (_x22 : p 3 7) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h2 : p 5 7 := Classical.byContradiction (fun t => c4752 h t _x9 _x17 _x12 _x4 _x3 _x2)
  have h3 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t h2 h1 h0
  have h4 : ¬ p 1 7 := fun t => c332 h _x4 _x3 _x9 t h1 h0
  have h5 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h6 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h7 : ¬ p 0 1 := fun t => c262 h _x4 t _x9 _x22 h1 h0
  have h8 : ¬ p 2 5 := fun t => c1716 h _x4 _x3 _x22 h2 t h0
  have h9 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h0 t h2 _x22
  have h10 : p 2 3 := Classical.byContradiction (fun t => c397 h h6 h7 _x12 _x17 t h3)
  have h11 : p 4 6 := Classical.byContradiction (fun t => c693 h h6 h7 h5 t _x17 h8)
  have h12 : p 4 7 := Classical.byContradiction (fun t => c2487 h h4 _x12 _x17 h8 h9 t)
  have h13 : p 0 6 := Classical.byContradiction (fun t => c689 h t h7 h5 h9 h8 _x17)
  exact c1756 h h13 _x2 h10 _x22 h12 h11
theorem c4754 (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : ¬ p 1 7 := fun t => c332 h _x4 _x3 _x9 t h0 h2
  have h5 : p 5 7 := Classical.byContradiction (fun t => c4752 h t _x9 _x17 _x12 _x4 _x3 _x2)
  have h6 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t h5 h0 h2
  have h7 : ¬ p 3 7 := fun t => c4753 h t _x9 _x17 _x12 _x4 _x3 _x2
  have h8 : p 2 5 := Classical.byContradiction (fun t => c2415 h h4 _x12 _x17 t h6 h7)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c1419 h t h3 h6 h7 h4 _x12)
  have h10 : ¬ p 5 6 := fun t => c1924 h h9 _x4 h2 h0 h5 t
  have h11 : ¬ p 4 7 := fun t => c4749 h t h10 h8 h7 h4 _x9 _x17 h0 _x4 _x3
  exact c2535 h _x12 h1 h11 h7 h6 h10
theorem c4755 (_x21 : p 3 6) (_x16 : p 2 5) (_x22 : p 3 7) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h1 : ¬ p 4 5 := fun t => c1712 h _x4 _x3 _x22 h0 _x16 t
  have h2 : ¬ p 1 3 := fun t => c4754 h t _x17 _x12 _x4 _x3 _x2
  have h3 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h4 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h5 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h6 : ¬ p 0 6 := fun t => c1800 h t _x4 h4 h0 _x22 _x21
  have h7 : ¬ p 4 6 := fun t => c1772 h _x4 _x2 h0 _x22 _x21 t
  have h8 : p 1 7 := Classical.byContradiction (fun t => c4745 h _x21 _x22 _x27 t h0 h3 h4 h5 _x4 _x2)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c789 h h6 h5 h1 h3 t _x17)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1501 h t h6 _x12 h3 h1 _x27)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c1169 h h6 h5 t h2 h3 h7)
  exact c584 h h10 _x3 h11 _x16 h9 h8
theorem c4756 (_x16 : p 2 5) (_x22 : p 3 7) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4754 h t _x17 _x12 _x4 _x3 _x2
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 4 5 := fun t => c1712 h _x4 _x3 _x22 h1 _x16 t
  have h6 : ¬ p 3 6 := fun t => c4755 h t _x16 _x22 _x27 _x17 _x12 _x4 _x3 _x2
  have h7 : p 0 6 := Classical.byContradiction (fun t => c1173 h t h4 h5 h2 h0 h6)
  have h8 : ¬ p 4 6 := fun t => c1792 h h7 _x3 _x22 h1 h3 t
  have h9 : ¬ p 5 6 := fun t => c1864 h h7 _x3 _x22 h1 _x16 t
  have h10 : p 1 7 := Classical.byContradiction (fun t => c2505 h t h0 h6 h8 h5 _x27)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c1065 h h4 t h0 h6 h8 h5)
  have h12 : p 4 7 := Classical.byContradiction (fun t => c2511 h h2 h0 h6 h9 _x27 t)
  have h13 : p 2 3 := Classical.byContradiction (fun t => c2099 h h2 h0 t _x17 h9 h5)
  exact c286 h _x3 h11 h10 h12 h3 h13
theorem c4757 (_x21 : p 3 6) (_x16 : ¬ p 2 5) (_x22 : p 3 7) (_x27 : ¬ p 5 7) (_x9 : ¬ p 1 3) (_x17 : ¬ p 2 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : ¬ p 0 6 := fun t => c1800 h t _x4 h2 h0 _x22 _x21
  have h5 : ¬ p 4 6 := fun t => c1772 h _x4 _x2 h0 _x22 _x21 t
  have h6 : p 1 7 := Classical.byContradiction (fun t => c4745 h _x21 _x22 _x27 t h0 h1 h2 h3 _x4 _x2)
  have h7 : ¬ p 1 5 := fun t => c4398 h h5 h0 t h4 _x9 _x27 h1 h3 _x3 _x2
  have h8 : p 3 4 := Classical.byContradiction (fun t => c1165 h h4 h3 h7 _x9 t h5)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c693 h h3 t h1 h5 _x17 _x16)
  exact c280 h _x3 h9 h6 h0 h2 h8
theorem c4758 (_x22 : p 3 7) (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4754 h t _x17 _x12 _x4 _x3 _x2
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 2 5 := fun t => c4756 h t _x22 _x27 _x17 _x12 _x4 _x3 _x2
  have h6 : ¬ p 3 6 := fun t => c4757 h t h5 _x22 _x27 h0 _x17 _x4 _x3 _x2
  have h7 : p 1 7 := Classical.byContradiction (fun t => c2385 h t h0 h6 _x17 h5 _x27)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c381 h h4 t h0 h6 _x17 h5)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2119 h h2 h0 h6 _x17 h5 t)
  have h10 : ¬ p 3 4 := fun t => c280 h _x3 h8 h7 h1 h3 t
  have h11 : ¬ p 1 5 := fun t => c1256 h _x4 _x3 _x22 h7 t h9
  exact c2139 h h11 h2 h10 h6 _x17 h5
theorem c4759 (_x21 : p 3 6) (_x6 : p 0 6) (_x16 : p 2 5) (_x22 : ¬ p 3 7) (_x27 : ¬ p 5 7) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h3 : ¬ p 5 6 := fun t => c1596 h _x4 _x3 _x21 t _x16 h2
  have h4 : ¬ p 3 5 := fun t => c1602 h _x6 _x4 h2 _x16 t _x21
  have h5 : p 3 4 := Classical.byContradiction (fun t => c2523 h _x12 h1 t _x22 _x27 h3)
  have h6 : p 4 7 := Classical.byContradiction (fun t => c2535 h _x12 h1 t _x22 h4 h3)
  exact c1774 h _x6 _x2 h0 h6 h5 _x21
theorem c4760 (_x11 : ¬ p 1 5) (_x21 : ¬ p 3 6) (_x6 : p 0 6) (_x16 : p 2 5) (_x22 : ¬ p 3 7) (_x27 : ¬ p 5 7) (_x12 : ¬ p 1 6) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x5 : ¬ p 0 5) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c2527 h _x12 _x10 t _x27 _x22 _x21)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1413 h t _x5 _x11 _x12 _x21 _x22)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c2531 h _x11 _x10 t _x21 _x22 _x27)
  exact c1964 h h1 _x6 h2 h0 _x16 _x18
theorem c4761 (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4754 h t _x17 _x12 _x4 _x3 _x2
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 3 7 := fun t => c4758 h t _x27 _x17 _x12 _x4 _x3 _x2
  have h6 : p 2 5 := Classical.byContradiction (fun t => c2395 h _x12 h0 h5 _x27 t _x17)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c1427 h t h4 _x27 h5 h0 _x12)
  have h8 : ¬ p 3 6 := fun t => c4759 h t h7 h6 h5 _x27 _x12 _x4 _x3 _x2
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2527 h _x12 h2 t _x27 h5 h8)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c1379 h h4 t _x12 h8 h5 _x27)
  have h11 : ¬ p 1 7 := fun t => c832 h _x4 h10 t h1 h6 h9
  have h12 : p 1 5 := Classical.byContradiction (fun t => c4760 h t h8 h7 h6 h5 _x27 _x12 h1 h2 h4)
  have h13 : ¬ p 3 4 := fun t => c40 h _x3 h10 h12 h6 h3 t
  have h14 : ¬ p 2 3 := fun t => c46 h _x3 h10 h12 h9 h3 t
  have h15 : ¬ p 4 7 := fun t => c824 h _x2 h10 h12 h9 t h1
  exact c2341 h h11 _x12 _x17 h14 h13 h15
theorem c4762 (_x22 : p 3 7) (_x27 : p 5 7) (_x9 : ¬ p 1 3) (_x17 : ¬ p 2 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h2 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t _x27 h1 h0
  have h3 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h4 : p 3 6 := Classical.byContradiction (fun t => c4702 h _x22 _x9 _x27 t _x17 _x4 _x3 _x2)
  have h5 : ¬ p 2 5 := fun t => c1716 h _x4 _x3 _x22 _x27 t h0
  have h6 : ¬ p 4 6 := fun t => c1772 h _x4 _x2 h1 _x22 h4 t
  exact c2111 h h3 _x9 h2 h5 _x17 h6
theorem c4763 (_x21 : p 3 6) (_x16 : p 2 5) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4754 h t _x17 _x12 _x4 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c4761 h t _x17 _x12 _x4 _x3 _x2)
  have h2 : ¬ p 3 7 := fun t => c4762 h t h1 h0 _x17 _x4 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h5 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t h1 h4 h3
  have h6 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h7 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h8 : ¬ p 5 6 := fun t => c1848 h _x3 _x2 h4 h1 t _x21
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1421 h t h7 h8 _x12 h0 h2)
  have h10 : ¬ p 4 6 := fun t => c1790 h h9 _x3 _x21 t h3 h4
  have h11 : ¬ p 3 4 := fun t => c1694 h h9 _x3 t h3 _x16 h1
  have h12 : p 1 7 := Classical.byContradiction (fun t => c2533 h t h6 h10 h8 h5 h2)
  have h13 : p 0 1 := Classical.byContradiction (fun t => c1097 h h7 t _x12 h10 h11 h5)
  exact c838 h _x4 h13 h12 h1 _x16 h3
theorem c4764 (_x25 : p 4 7) (_x16 : p 2 5) (_x27 : p 5 7) (_x17 : ¬ p 2 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h2 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t _x27 h1 h0
  have h3 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h4 : ¬ p 5 6 := fun t => c3393 h _x25 t _x27
  have h5 : ¬ p 3 4 := fun t => c1668 h _x3 _x2 _x16 _x27 _x25 t
  have h6 : ¬ p 2 3 := fun t => c1688 h _x4 _x3 t _x16 _x27 _x25
  have h7 : p 1 2 := Classical.byContradiction (fun t => c2085 h h3 t _x17 h4 h2 h5)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c2135 h t h3 h5 h6 _x17 h4)
  exact c848 h _x4 _x2 h7 h8 _x27 _x25
theorem c4765 (_x16 : p 2 5) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4754 h t _x17 _x12 _x4 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c4761 h t _x17 _x12 _x4 _x3 _x2)
  have h2 : ¬ p 3 7 := fun t => c4762 h t h1 h0 _x17 _x4 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h5 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t h1 h4 h3
  have h6 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h7 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h8 : ¬ p 3 6 := fun t => c4763 h t _x16 _x17 _x12 _x4 _x3 _x2
  have h9 : ¬ p 4 7 := fun t => c4764 h t _x16 h1 _x17 _x4 _x3 _x2
  have h10 : p 1 2 := Classical.byContradiction (fun t => c2291 h h6 t _x17 h8 h2 h9)
  have h11 : p 4 5 := Classical.byContradiction (fun t => c4738 h t h9 _x12 h1 h2 h0 h8 h6 h3 h7 _x4 _x2)
  have h12 : p 0 1 := Classical.byContradiction (fun t => c1197 h h7 t h6 h9 h2 h5)
  exact c804 h _x4 h12 h10 h4 h1 h11
theorem c4766 (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : ¬ p 1 3 := fun t => c4754 h t _x17 _x12 _x4 _x3 _x2
  have h5 : p 5 7 := Classical.byContradiction (fun t => c4761 h t _x17 _x12 _x4 _x3 _x2)
  have h6 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t h5 h0 h2
  have h7 : ¬ p 3 7 := fun t => c4762 h t h5 h4 _x17 _x4 _x3 _x2
  have h8 : ¬ p 2 5 := fun t => c4765 h t _x17 _x12 _x4 _x3 _x2
  have h9 : p 4 6 := Classical.byContradiction (fun t => c2111 h h1 h4 h6 h8 _x17 t)
  have h10 : p 3 4 := Classical.byContradiction (fun t => c2137 h _x12 h1 t h6 h8 _x17)
  have h11 : ¬ p 5 6 := fun t => c1920 h _x4 _x2 h0 h5 t h9
  have h12 : ¬ p 4 5 := fun t => c1680 h _x3 _x2 h0 h5 t h10
  have h13 : p 0 7 := Classical.byContradiction (fun t => c1421 h t h3 h11 _x12 h4 h7)
  have h14 : p 3 6 := Classical.byContradiction (fun t => c2119 h h1 h4 t _x17 h8 h12)
  exact c1790 h h13 _x3 h14 h9 h2 h0
theorem c4767 (_x22 : p 3 7) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 1 7 := fun t => c332 h _x4 _x3 _x9 t _x18 _x15
  have h1 : ¬ p 4 6 := fun t => c1794 h _x4 _x3 _x22 _x18 _x17 t
  have h2 : ¬ p 0 1 := fun t => c262 h _x4 t _x9 _x22 _x18 _x15
  have h3 : p 4 7 := Classical.byContradiction (fun t => c1451 h _x5 h2 _x12 h1 t _x27)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c1497 h t _x5 _x27 h0 _x10 h1)
  exact c1796 h h4 _x3 _x22 h3 _x15 _x17
theorem c4768 (_x21 : p 3 6) (_x22 : ¬ p 3 7) (_x16 : p 2 5) (_x27 : ¬ p 5 7) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4766 h t _x12 _x4 _x3 _x2)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : ¬ p 4 7 := fun t => c1788 h _x4 _x3 _x21 h0 h1 t
  have h5 : ¬ p 0 6 := fun t => c4759 h _x21 t _x16 _x22 _x27 _x12 _x4 _x3 _x2
  exact c1499 h h5 h3 _x27 h4 h2 _x12
theorem c4769 (_x9 : p 1 3) (_x16 : p 2 5) (_x27 : ¬ p 5 7) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4766 h t _x12 _x4 _x3 _x2)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 1 7 := fun t => c332 h _x4 _x3 _x9 t h1 h3
  have h6 : ¬ p 1 5 := fun t => c92 h _x4 _x3 _x9 t _x16 h3
  have h7 : ¬ p 3 7 := fun t => c4767 h t _x9 _x27 h0 _x12 h1 h2 h3 h4 _x4 _x3
  have h8 : ¬ p 3 6 := fun t => c4768 h t h7 _x16 _x27 _x12 _x4 _x3 _x2
  have h9 : p 0 6 := Classical.byContradiction (fun t => c1415 h t h4 h6 h5 h7 h8)
  exact c4760 h h6 h8 h9 _x16 h7 _x27 _x12 h1 h2 h4
theorem c4770 (_x22 : p 3 7) (_x16 : p 2 5) (_x27 : ¬ p 5 7) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4769 h t _x16 _x27 _x12 _x4 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c4766 h t _x12 _x4 _x3 _x2)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h3 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h4 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h5 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h6 : ¬ p 3 6 := fun t => c4441 h t h0 h2 _x27 h1 h3 _x22 _x4 _x3 _x2
  have h7 : ¬ p 4 5 := fun t => c1712 h _x4 _x3 _x22 h2 _x16 t
  have h8 : p 4 7 := Classical.byContradiction (fun t => c4728 h t _x12 _x27 h0 h6 h1 h3 h4 _x4 _x3)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c1173 h t h5 h7 h3 h0 h6)
  exact c1796 h h9 _x3 _x22 h8 h4 h1
theorem c4771 (_x16 : p 2 5) (_x27 : ¬ p 5 7) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4766 h t _x12 _x4 _x3 _x2)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 1 3 := fun t => c4769 h t _x16 _x27 _x12 _x4 _x3 _x2
  have h6 : ¬ p 3 7 := fun t => c4770 h t _x16 _x27 _x12 _x4 _x3 _x2
  have h7 : p 0 6 := Classical.byContradiction (fun t => c1427 h t h4 _x27 h6 h5 _x12)
  have h8 : ¬ p 3 6 := fun t => c4768 h t h6 _x16 _x27 _x12 _x4 _x3 _x2
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2527 h _x12 h2 t _x27 h6 h8)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c1379 h h4 t _x12 h8 h6 _x27)
  have h11 : p 1 5 := Classical.byContradiction (fun t => c4760 h t h8 h7 _x16 h6 _x27 _x12 h1 h2 h4)
  exact c702 h h7 h10 h11 h9 h3 h0
theorem c4772 (_x21 : p 3 6) (_x9 : p 1 3) (_x16 : ¬ p 2 5) (_x27 : ¬ p 5 7) (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c4767 h t _x9 _x27 _x17 _x12 _x18 _x10 _x15 _x5 _x4 _x3
  have h1 : ¬ p 4 7 := fun t => c1788 h _x4 _x3 _x21 _x17 _x18 t
  have h2 : ¬ p 0 1 := fun t => c142 h _x4 t _x9 _x21 _x17 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c1499 h t _x5 _x27 h1 _x10 _x12)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c1451 h _x5 h2 _x12 t h1 _x27)
  have h5 : p 3 4 := Classical.byContradiction (fun t => c1191 h _x5 h2 _x10 t h0 _x27)
  have h6 : ¬ p 1 2 := fun t => c234 h h3 _x4 _x15 t _x9 _x21
  have h7 : ¬ p 0 7 := fun t => c1782 h t _x3 h5 h4 _x17 _x18
  exact c905 h h7 _x5 _x16 h6 _x10 h1
theorem c4773 (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 5 := fun t => c4771 h t _x27 _x12 _x4 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c4766 h t _x12 _x4 _x3 _x2)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h3 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h4 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h5 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h6 : ¬ p 3 7 := fun t => c4767 h t _x9 _x27 h1 _x12 h2 h3 h4 h5 _x4 _x3
  have h7 : ¬ p 3 6 := fun t => c4772 h t _x9 h0 _x27 h1 _x12 h2 h3 h4 h5 _x4 _x3
  have h8 : p 4 5 := Classical.byContradiction (fun t => c2527 h _x12 h3 t _x27 h6 h7)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c2359 h _x12 t h0 _x27 h6 h7)
  have h10 : ¬ p 1 5 := fun t => c76 h _x3 _x2 h4 h8 t _x9
  have h11 : ¬ p 4 6 := fun t => c208 h _x4 _x3 _x9 h9 h1 t
  exact c2531 h h10 h3 h11 h7 h6 _x27
theorem c4774 (_x22 : p 3 7) (_x27 : ¬ p 5 7) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4773 h t _x27 _x12 _x4 _x3 _x2
  have h1 : ¬ p 2 5 := fun t => c4771 h t _x27 _x12 _x4 _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c4766 h t _x12 _x4 _x3 _x2)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h4 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h5 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h6 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h7 : ¬ p 3 6 := fun t => c4441 h t h0 h3 _x27 h2 h4 _x22 _x4 _x3 _x2
  have h8 : p 4 7 := Classical.byContradiction (fun t => c4728 h t _x12 _x27 h0 h7 h2 h4 h5 _x4 _x3)
  have h9 : ¬ p 0 6 := fun t => c1796 h t _x3 _x22 h8 h5 h2
  have h10 : p 1 7 := Classical.byContradiction (fun t => c1425 h h9 h6 _x27 t h0 h7)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c473 h h9 h6 h1 t h0 h7)
  exact c346 h _x4 _x3 _x22 h10 h11 h5
theorem c4775 (_x23 : ¬ p 4 5) (_x21 : p 3 6) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x27 : ¬ p 5 7) (_x12 : ¬ p 1 6) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x3 : p 0 3) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1293 h t _x5 _x23 _x10 _x9 _x22)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c2517 h _x12 _x9 _x22 _x27 _x23 t)
  exact c1790 h h0 _x3 _x21 h1 _x15 _x18
theorem c4776 (_x21 : p 3 6) (_x27 : ¬ p 5 7) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4774 h t _x27 _x12 _x4 _x3 _x2
  have h1 : ¬ p 1 3 := fun t => c4773 h t _x27 _x12 _x4 _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c4766 h t _x12 _x4 _x3 _x2)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h4 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h5 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h6 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h7 : ¬ p 4 7 := fun t => c1788 h _x4 _x3 _x21 h2 h3 t
  have h8 : p 4 5 := Classical.byContradiction (fun t => c4775 h t _x21 h0 h1 _x27 _x12 h3 h4 h5 h6 _x3)
  have h9 : ¬ p 5 6 := fun t => c1532 h _x3 _x2 h5 h8 t _x21
  have h10 : ¬ p 3 5 := fun t => c1552 h _x4 _x2 h2 _x21 t h8
  exact c2535 h _x12 h4 h7 h0 h10 h9
theorem c4777 (_x27 : ¬ p 5 7) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c4766 h t _x12 _x4 _x3 _x2)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 2 5 := fun t => c4771 h t _x27 _x12 _x4 _x3 _x2
  have h6 : ¬ p 1 3 := fun t => c4773 h t _x27 _x12 _x4 _x3 _x2
  have h7 : ¬ p 3 7 := fun t => c4774 h t _x27 _x12 _x4 _x3 _x2
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1427 h t h4 _x27 h7 h6 _x12)
  have h9 : ¬ p 3 6 := fun t => c4776 h t _x27 _x12 _x4 _x3 _x2
  have h10 : p 4 5 := Classical.byContradiction (fun t => c2527 h _x12 h2 t _x27 h7 h9)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c1379 h h4 t _x12 h9 h7 _x27)
  have h12 : p 1 2 := Classical.byContradiction (fun t => c2359 h _x12 t h5 _x27 h7 h9)
  have h13 : p 4 7 := Classical.byContradiction (fun t => c4728 h t _x12 _x27 h6 h9 h0 h2 h3 _x4 _x3)
  have h14 : ¬ p 3 5 := fun t => c1676 h _x3 _x2 h1 h13 h10 t
  have h15 : ¬ p 1 7 := fun t => c934 h h8 h11 t h13 h3 h0
  have h16 : ¬ p 4 6 := fun t => c916 h h8 h11 h12 h1 h13 t
  exact c2529 h h15 h2 h16 h9 h14 _x27
theorem c4778 (_x22 : p 3 7) (_x9 : p 1 3) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h2 : ¬ p 1 7 := fun t => c332 h _x4 _x3 _x9 t h0 h1
  have h3 : p 5 7 := Classical.byContradiction (fun t => c4777 h t _x12 _x4 _x3 _x2)
  have h4 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t h3 h0 h1
  have h5 : p 2 6 := Classical.byContradiction (fun t => c4766 h t _x12 _x4 _x3 _x2)
  have h6 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h7 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h8 : ¬ p 4 6 := fun t => c1794 h _x4 _x3 _x22 h0 h5 t
  have h9 : ¬ p 0 1 := fun t => c262 h _x4 t _x9 _x22 h0 h1
  have h10 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h1 t h3 _x22
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1489 h t h7 h10 h8 _x12 h2)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c1077 h h7 h9 h6 h8 t h4)
  exact c1798 h h11 _x4 h1 h5 h12 _x22
theorem c4779 (_x9 : p 1 3) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h2 : p 5 7 := Classical.byContradiction (fun t => c4777 h t _x12 _x4 _x3 _x2)
  have h3 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t h2 h1 h0
  have h4 : p 2 6 := Classical.byContradiction (fun t => c4766 h t _x12 _x4 _x3 _x2)
  have h5 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h6 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h7 : ¬ p 1 7 := fun t => c332 h _x4 _x3 _x9 t h1 h0
  have h8 : ¬ p 3 7 := fun t => c4778 h t _x9 _x12 _x4 _x3 _x2
  have h9 : p 0 6 := Classical.byContradiction (fun t => c1419 h t h6 h3 h8 h7 _x12)
  have h10 : ¬ p 4 5 := fun t => c1928 h h9 _x4 t h2 h1 h4
  have h11 : ¬ p 5 6 := fun t => c1924 h h9 _x4 h0 h1 h2 t
  have h12 : p 3 4 := Classical.byContradiction (fun t => c2567 h h7 _x12 h11 h10 t h8)
  have h13 : p 4 7 := Classical.byContradiction (fun t => c2535 h _x12 h5 t h8 h3 h11)
  exact c1784 h h9 _x3 h12 h13 h1 h4
theorem c4780 (_x22 : p 3 7) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4779 h t _x12 _x4 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h3 : p 5 7 := Classical.byContradiction (fun t => c4777 h t _x12 _x4 _x3 _x2)
  have h4 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t h3 h2 h1
  have h5 : p 2 6 := Classical.byContradiction (fun t => c4766 h t _x12 _x4 _x3 _x2)
  have h6 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h7 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h8 : ¬ p 3 6 := fun t => c4708 h _x22 _x12 h0 t h5 _x4 _x3 _x2
  have h9 : ¬ p 4 6 := fun t => c1794 h _x4 _x3 _x22 h2 h5 t
  have h10 : ¬ p 2 5 := fun t => c1716 h _x4 _x3 _x22 h3 t h1
  have h11 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h1 t h3 _x22
  have h12 : p 0 1 := Classical.byContradiction (fun t => c1077 h h7 t h6 h9 h8 h4)
  have h13 : p 1 2 := Classical.byContradiction (fun t => c2067 h h6 t h10 h4 h8 h9)
  have h14 : p 2 3 := Classical.byContradiction (fun t => c2141 h _x12 h6 h11 h10 t h8)
  have h15 : ¬ p 1 5 := fun t => c826 h _x4 h12 t h3 h2 h1
  have h16 : ¬ p 1 7 := fun t => c282 h _x4 h12 t _x22 h14 h1
  have h17 : ¬ p 4 7 := fun t => c248 h _x3 h12 h13 h1 t _x22
  exact c2541 h h16 h15 h4 h8 h9 h17
theorem c4781 (_x21 : p 3 6) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4780 h t _x12 _x4 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h3 : p 5 7 := Classical.byContradiction (fun t => c4777 h t _x12 _x4 _x3 _x2)
  have h4 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t h3 h2 h1
  have h5 : p 2 6 := Classical.byContradiction (fun t => c4766 h t _x12 _x4 _x3 _x2)
  have h6 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h7 : ¬ p 4 7 := fun t => c1788 h _x4 _x3 _x21 h5 h2 t
  have h8 : ¬ p 5 6 := fun t => c1848 h _x3 _x2 h2 h3 t _x21
  exact c2535 h _x12 h6 h7 h0 h4 h8
theorem c4782 (_x25 : p 4 7) (_x16 : p 2 5) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h2 : p 5 7 := Classical.byContradiction (fun t => c4777 h t _x12 _x4 _x3 _x2)
  have h3 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t h2 h1 h0
  have h4 : p 2 6 := Classical.byContradiction (fun t => c4766 h t _x12 _x4 _x3 _x2)
  have h5 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h6 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h7 : ¬ p 0 6 := fun t => c1940 h t _x4 _x25 h2 _x16 h4
  have h8 : ¬ p 3 4 := fun t => c1668 h _x3 _x2 _x16 h2 _x25 t
  exact c1171 h h7 h6 h3 h8 h5 _x12
theorem c4783 (_x25 : ¬ p 4 7) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x20 : ¬ p 3 5) (_x27 : p 5 7) (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c2535 h _x12 _x10 _x25 _x22 _x20 t)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1289 h t _x5 _x20 _x9 _x10 _x25)
  exact c1922 h h1 _x4 _x15 _x17 h0 _x27
theorem c4784 (_x23 : ¬ p 4 5) (_x26 : ¬ p 5 6) (_x25 : p 4 7) (_x21 : ¬ p 3 6) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x17 : p 2 6) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x3 : p 0 3) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c1173 h t _x5 _x23 _x10 _x9 _x21)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c2525 h t _x10 _x23 _x26 _x21 _x22)
  have h2 : ¬ p 3 4 := fun t => c1784 h h0 _x3 t _x25 _x18 _x17
  have h3 : ¬ p 0 1 := fun t => c934 h h0 t h1 _x25 _x15 _x17
  exact c1071 h _x5 h3 _x10 h2 _x21 _x26
theorem c4785 (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h3 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h4 : p 2 6 := Classical.byContradiction (fun t => c4766 h t _x12 _x4 _x3 _x2)
  have h5 : p 5 7 := Classical.byContradiction (fun t => c4777 h t _x12 _x4 _x3 _x2)
  have h6 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t h5 h0 h2
  have h7 : ¬ p 1 3 := fun t => c4779 h t _x12 _x4 _x3 _x2
  have h8 : ¬ p 3 7 := fun t => c4780 h t _x12 _x4 _x3 _x2
  have h9 : ¬ p 3 6 := fun t => c4781 h t _x12 _x4 _x3 _x2
  have h10 : p 4 7 := Classical.byContradiction (fun t => c4783 h t h8 h7 h6 h5 h4 _x12 h1 h2 h3 _x4)
  have h11 : ¬ p 5 6 := fun t => c3393 h h10 t h5
  have h12 : ¬ p 2 5 := fun t => c4782 h h10 t _x12 _x4 _x3 _x2
  have h13 : p 4 5 := Classical.byContradiction (fun t => c4784 h t h11 h10 h9 h8 h7 h4 h0 h1 h2 h3 _x3)
  have h14 : ¬ p 0 6 := fun t => c1928 h t _x4 h13 h5 h0 h4
  have h15 : ¬ p 2 3 := fun t => c1692 h _x4 _x3 t h0 h5 h13
  exact c475 h h14 h3 h12 h15 h7 _x12
theorem c4786 (_x9 : p 1 3) (_x22 : p 3 7) (_x27 : ¬ p 5 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c4785 h t _x4 _x3 _x2)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 1 7 := fun t => c332 h _x4 _x3 _x9 t h1 h3
  have h6 : ¬ p 4 6 := fun t => c196 h _x3 _x2 h3 t h0 _x9
  have h7 : ¬ p 0 6 := fun t => c644 h t _x2 h1 _x22 _x9 h0
  exact c1497 h h7 h4 _x27 h5 h2 h6
theorem c4787 (_x21 : p 3 6) (_x22 : p 3 7) (_x27 : ¬ p 5 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c4785 h t _x4 _x3 _x2)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : p 1 7 := Classical.byContradiction (fun t => c4745 h _x21 _x22 _x27 t h1 h2 h3 h4 _x4 _x2)
  exact c642 h _x3 _x2 h1 h5 h0 _x21
theorem c4788 (_x23 : ¬ p 4 5) (_x21 : ¬ p 3 6) (_x9 : ¬ p 1 3) (_x22 : p 3 7) (_x27 : ¬ p 5 7) (_x12 : p 1 6) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c1173 h t _x5 _x23 _x10 _x9 _x21)
  have h1 : ¬ p 4 6 := fun t => c1792 h h0 _x3 _x22 _x18 _x15 t
  have h2 : ¬ p 1 7 := fun t => c964 h h0 _x4 _x15 _x18 t _x12
  exact c2505 h h2 _x9 _x21 h1 _x23 _x27
theorem c4789 (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c4785 h t _x4 _x3 _x2)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 1 3 := fun t => c4786 h t _x22 _x27 _x4 _x3 _x2
  have h6 : ¬ p 3 6 := fun t => c4787 h t _x22 _x27 _x4 _x3 _x2
  have h7 : p 4 5 := Classical.byContradiction (fun t => c4788 h t h6 h5 _x22 _x27 h0 h1 h2 h3 h4 _x4 _x3)
  have h8 : ¬ p 2 5 := fun t => c1712 h _x4 _x3 _x22 h1 t h7
  have h9 : ¬ p 3 5 := fun t => c1672 h _x4 _x2 h1 _x22 t h7
  have h10 : p 1 7 := Classical.byContradiction (fun t => c2385 h t h5 h6 _x17 h8 _x27)
  have h11 : p 4 6 := Classical.byContradiction (fun t => c2111 h h2 h5 h9 h8 _x17 t)
  exact c954 h _x4 _x2 h1 h10 h0 h11
theorem c4790 (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4789 h t _x17 _x27 _x4 _x3 _x2
  have h1 : p 1 6 := Classical.byContradiction (fun t => c4785 h t _x4 _x3 _x2)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h3 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h4 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h5 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h6 : ¬ p 1 7 := fun t => c332 h _x4 _x3 _x9 t h2 h4
  have h7 : ¬ p 4 6 := fun t => c196 h _x3 _x2 h4 t h1 _x9
  have h8 : p 2 3 := Classical.byContradiction (fun t => c2333 h h6 h3 h7 _x17 t h0)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c1497 h t h5 _x27 h6 h3 h7)
  exact c236 h h9 _x4 h4 h8 _x9 h1
theorem c4791 (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4790 h t _x17 _x27 _x4 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c4789 h t _x17 _x27 _x4 _x3 _x2
  have h2 : p 1 6 := Classical.byContradiction (fun t => c4785 h t _x4 _x3 _x2)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h4 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h5 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h6 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h7 : ¬ p 1 7 := fun t => c642 h _x3 _x2 h3 t h2 _x21
  have h8 : ¬ p 1 2 := fun t => c226 h _x4 _x3 _x21 h2 t h5
  have h9 : p 5 6 := Classical.byContradiction (fun t => c2367 h h0 h8 _x17 t _x27 h1)
  have h10 : ¬ p 2 5 := fun t => c1596 h _x4 _x3 _x21 h9 t h5
  have h11 : p 4 6 := Classical.byContradiction (fun t => c2457 h h7 h4 t _x17 h10 _x27)
  have h12 : p 0 7 := Classical.byContradiction (fun t => c593 h t h6 h10 h8 h0 h1)
  exact c1790 h h12 _x3 _x21 h11 h5 h3
theorem c4792 (_x13 : p 1 7) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c4791 h t _x17 _x27 _x4 _x3 _x2
  have h1 : ¬ p 1 3 := fun t => c4790 h t _x17 _x27 _x4 _x3 _x2
  have h2 : ¬ p 3 7 := fun t => c4789 h t _x17 _x27 _x4 _x3 _x2
  have h3 : p 1 6 := Classical.byContradiction (fun t => c4785 h t _x4 _x3 _x2)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h5 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h6 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h7 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h8 : ¬ p 0 6 := fun t => c964 h t _x4 h6 h4 _x13 h3
  have h9 : ¬ p 4 6 := fun t => c954 h _x4 _x2 h4 _x13 h3 t
  have h10 : ¬ p 1 5 := fun t => c4398 h h9 h4 t h8 h1 _x27 h5 h7 _x3 _x2
  exact c2531 h h10 h5 h9 h0 h2 _x27
theorem c4793 (_x16 : p 2 5) (_x6 : p 0 6) (_x21 : ¬ p 3 6) (_x9 : ¬ p 1 3) (_x22 : ¬ p 3 7) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x12 : p 1 6) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) : False := by
  have h0 : ¬ p 1 5 := fun t => c770 h _x6 _x4 _x15 _x16 t _x12
  have h1 : p 1 2 := Classical.byContradiction (fun t => c2363 h h0 t _x17 _x21 _x22 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c2531 h h0 _x10 t _x21 _x22 _x27)
  have h3 : ¬ p 0 7 := fun t => c966 h t _x4 h2 _x12 h1 _x18
  have h4 : ¬ p 4 5 := fun t => c776 h _x6 _x4 t _x16 h1 _x12
  exact c1293 h h3 _x5 h4 _x10 _x9 _x22
theorem c4794 (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c4785 h t _x4 _x3 _x2)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : ¬ p 3 7 := fun t => c4789 h t _x17 _x27 _x4 _x3 _x2
  have h6 : ¬ p 1 3 := fun t => c4790 h t _x17 _x27 _x4 _x3 _x2
  have h7 : ¬ p 3 6 := fun t => c4791 h t _x17 _x27 _x4 _x3 _x2
  have h8 : ¬ p 1 7 := fun t => c4792 h t _x17 _x27 _x4 _x3 _x2
  have h9 : p 0 6 := Classical.byContradiction (fun t => c1425 h t h4 _x27 h8 h6 h7)
  have h10 : ¬ p 2 5 := fun t => c4793 h t h9 h7 h6 h5 _x17 _x27 h0 h1 h2 h3 h4 _x4
  exact c2385 h h8 h6 h7 _x17 h10 _x27
theorem c4795 (_x22 : p 3 7) (_x27 : ¬ p 5 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c4785 h t _x4 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c4794 h t _x27 _x4 _x3 _x2)
  have h3 : ¬ p 1 3 := fun t => c212 h _x4 _x3 t h0 h2 h1
  have h4 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h5 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h6 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h7 : ¬ p 3 6 := fun t => c4441 h t h3 h4 _x27 h2 h5 _x22 _x4 _x3 _x2
  have h8 : ¬ p 4 6 := fun t => c1794 h _x4 _x3 _x22 h4 h2 t
  have h9 : ¬ p 1 7 := fun t => c636 h _x3 _x2 h2 h0 t _x22
  have h10 : p 4 5 := Classical.byContradiction (fun t => c4788 h t h7 h3 _x22 _x27 h0 h4 h5 h1 h6 _x4 _x3)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c2529 h h9 h5 h8 h7 t _x27)
  exact c1672 h _x4 _x2 h4 _x22 h11 h10
theorem c4796 (_x16 : p 2 5) (_x21 : p 3 6) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x17 : p 2 6) (_x27 : ¬ p 5 7) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c1596 h _x4 _x3 _x21 t _x16 _x15
  have h1 : ¬ p 4 5 := fun t => c1592 h _x4 _x3 _x21 _x17 _x16 t
  have h2 : p 4 6 := Classical.byContradiction (fun t => c2519 h _x10 _x9 _x22 _x27 h0 t)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1293 h t _x5 h1 _x10 _x9 _x22)
  exact c1790 h h3 _x3 _x21 h2 _x15 _x18
theorem c4797 (_x21 : p 3 6) (_x22 : ¬ p 3 7) (_x17 : p 2 6) (_x27 : ¬ p 5 7) (_x12 : p 1 6) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 1 3 := fun t => c212 h _x4 _x3 t _x12 _x17 _x15
  have h1 : ¬ p 1 2 := fun t => c226 h _x4 _x3 _x21 _x12 t _x15
  have h2 : ¬ p 2 5 := fun t => c4796 h t _x21 _x22 h0 _x17 _x27 _x18 _x10 _x15 _x5 _x4 _x3
  have h3 : p 3 4 := Classical.byContradiction (fun t => c2193 h _x10 h1 h2 _x27 _x22 t)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c593 h t _x5 h2 h1 h0 _x22)
  exact c1802 h h4 _x4 h3 _x21 _x17 _x18
theorem c4798 (_x13 : p 1 7) (_x27 : ¬ p 5 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c4785 h t _x4 _x3 _x2)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c4794 h t _x27 _x4 _x3 _x2)
  have h6 : ¬ p 3 7 := fun t => c4795 h t _x27 _x4 _x3 _x2
  have h7 : ¬ p 3 6 := fun t => c4797 h t h6 h5 _x27 h4 h3 h2 h1 h0 _x4 _x3
  have h8 : ¬ p 1 3 := fun t => c212 h _x4 _x3 t h4 h5 h1
  have h9 : ¬ p 0 6 := fun t => c964 h t _x4 h1 h3 _x13 h4
  have h10 : ¬ p 0 7 := fun t => c962 h t _x4 h1 h5 h4 _x13
  have h11 : ¬ p 4 6 := fun t => c954 h _x4 _x2 h3 _x13 h4 t
  have h12 : ¬ p 1 5 := fun t => c4398 h h11 h3 t h9 h8 _x27 h2 h0 _x3 _x2
  exact c1433 h h10 h9 h7 h8 h12 _x27
theorem c4799 (_x23 : ¬ p 4 5) (_x24 : p 4 6) (_x16 : p 2 5) (_x13 : ¬ p 1 7) (_x21 : ¬ p 3 6) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1293 h t _x5 _x23 _x10 _x9 _x22)
  have h1 : p 5 6 := Classical.byContradiction (fun t => c2525 h _x13 _x10 _x23 t _x21 _x22)
  exact c1934 h h0 _x4 _x24 h1 _x16 _x18
theorem c4800 (_x16 : p 2 5) (_x13 : ¬ p 1 7) (_x22 : ¬ p 3 7) (_x17 : p 2 6) (_x27 : ¬ p 5 7) (_x12 : p 1 6) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 3 6 := fun t => c4797 h t _x22 _x17 _x27 _x12 _x18 _x10 _x15 _x5 _x4 _x3
  have h1 : ¬ p 1 3 := fun t => c212 h _x4 _x3 t _x12 _x17 _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c1425 h t _x5 _x27 _x13 h1 h0)
  have h3 : ¬ p 1 5 := fun t => c770 h h2 _x4 _x15 _x16 t _x12
  have h4 : p 4 6 := Classical.byContradiction (fun t => c2531 h h3 _x10 t h0 _x22 _x27)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c4799 h t h4 _x16 _x13 h0 _x22 h1 _x18 _x10 _x5 _x4)
  have h6 : ¬ p 0 1 := fun t => c712 h _x4 t _x12 _x17 _x16 h5
  have h7 : ¬ p 3 4 := fun t => c1578 h h2 _x3 t h5 _x16 _x17
  exact c1191 h _x5 h6 _x10 h7 _x22 _x27
theorem c4801 (_x24 : ¬ p 4 6) (_x13 : ¬ p 1 7) (_x21 : ¬ p 3 6) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x17 : p 2 6) (_x27 : ¬ p 5 7) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c2519 h _x10 _x9 _x22 _x27 t _x24)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2529 h _x13 _x10 _x24 _x21 t _x27)
  exact c1588 h _x4 _x3 h1 h0 _x17 _x15
theorem c4802 (_x7 : p 0 7) (_x24 : p 4 6) (_x22 : ¬ p 3 7) (_x17 : p 2 6) (_x27 : ¬ p 5 7) (_x12 : p 1 6) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 0 1 := fun t => c926 h _x7 t _x12 _x24 _x15 _x18
  have h1 : ¬ p 3 4 := fun t => c1782 h _x7 _x3 t _x24 _x17 _x18
  exact c1191 h _x5 h0 _x10 h1 _x22 _x27
theorem c4803 (_x27 : ¬ p 5 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c4785 h t _x4 _x3 _x2)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h5 : p 2 6 := Classical.byContradiction (fun t => c4794 h t _x27 _x4 _x3 _x2)
  have h6 : ¬ p 1 3 := fun t => c212 h _x4 _x3 t h0 h5 h3
  have h7 : ¬ p 3 7 := fun t => c4795 h t _x27 _x4 _x3 _x2
  have h8 : ¬ p 3 6 := fun t => c4797 h t h7 h5 _x27 h0 h1 h2 h3 h4 _x4 _x3
  have h9 : ¬ p 1 7 := fun t => c4798 h t _x27 _x4 _x3 _x2
  have h10 : ¬ p 2 5 := fun t => c4800 h t h9 h7 h5 _x27 h0 h1 h2 h3 h4 _x4 _x3
  have h11 : p 4 6 := Classical.byContradiction (fun t => c4801 h t h9 h8 h7 h6 h5 _x27 h2 h3 _x4 _x3)
  have h12 : ¬ p 0 7 := fun t => c4802 h t h11 h7 h5 _x27 h0 h1 h2 h3 h4 _x3
  have h13 : p 4 5 := Classical.byContradiction (fun t => c1293 h h12 h4 t h2 h6 h7)
  have h14 : p 1 2 := Classical.byContradiction (fun t => c593 h h12 h4 h10 t h6 h7)
  have h15 : p 5 6 := Classical.byContradiction (fun t => c1423 h h12 h4 t h8 h6 h9)
  exact c732 h _x4 _x2 h14 h0 h15 h13
theorem c4804 (_x9 : p 1 3) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h2 : p 5 7 := Classical.byContradiction (fun t => c4803 h t _x4 _x3 _x2)
  have h3 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t h2 h1 h0
  have h4 : p 1 6 := Classical.byContradiction (fun t => c4785 h t _x4 _x3 _x2)
  have h5 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h6 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h7 : ¬ p 1 7 := fun t => c332 h _x4 _x3 _x9 t h1 h0
  have h8 : ¬ p 2 6 := fun t => c212 h _x4 _x3 _x9 h4 t h0
  have h9 : ¬ p 1 5 := fun t => c564 h _x3 _x2 h1 h2 t _x9
  have h10 : ¬ p 4 6 := fun t => c196 h _x3 _x2 h0 t h4 _x9
  have h11 : p 2 3 := Classical.byContradiction (fun t => c2145 h h9 h5 h10 h8 t h3)
  have h12 : ¬ p 0 6 := fun t => c236 h t _x4 h0 h11 _x9 h4
  have h13 : ¬ p 4 5 := fun t => c1692 h _x4 _x3 h11 h1 h2 t
  have h14 : ¬ p 5 6 := fun t => c2380 h h4 _x9 h11 h1 h2 t
  have h15 : p 4 7 := Classical.byContradiction (fun t => c1487 h h12 h6 h9 h7 t h10)
  have h16 : p 1 2 := Classical.byContradiction (fun t => c789 h h12 h6 h13 h5 t h8)
  have h17 : p 3 7 := Classical.byContradiction (fun t => c2533 h h7 h5 h10 h14 h3 t)
  exact c292 h _x4 _x2 h16 _x9 h17 h15
theorem c4805 (_x22 : p 3 7) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4804 h t _x4 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h3 : p 5 7 := Classical.byContradiction (fun t => c4803 h t _x4 _x3 _x2)
  have h4 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t h3 h2 h1
  have h5 : p 1 6 := Classical.byContradiction (fun t => c4785 h t _x4 _x3 _x2)
  have h6 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h7 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h1 t h3 _x22
  have h8 : p 2 6 := Classical.byContradiction (fun t => c4762 h _x22 h3 h0 t _x4 _x3 _x2)
  have h9 : ¬ p 0 1 := fun t => c612 h _x3 t h5 h8 h2 _x22
  have h10 : ¬ p 1 7 := fun t => c636 h _x3 _x2 h8 h5 t _x22
  have h11 : ¬ p 4 6 := fun t => c1794 h _x4 _x3 _x22 h2 h8 t
  have h12 : ¬ p 5 6 := fun t => c1840 h _x3 _x2 h8 t h3 _x22
  have h13 : p 3 6 := Classical.byContradiction (fun t => c1065 h h6 h9 h0 t h11 h7)
  have h14 : p 4 7 := Classical.byContradiction (fun t => c2501 h h10 h0 h4 h12 h11 t)
  exact c1788 h _x4 _x3 h13 h8 h2 h14
theorem c4806 (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4805 h t _x4 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h3 : p 5 7 := Classical.byContradiction (fun t => c4803 h t _x4 _x3 _x2)
  have h4 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t h3 h2 h1
  have h5 : p 1 6 := Classical.byContradiction (fun t => c4785 h t _x4 _x3 _x2)
  have h6 : ¬ p 5 6 := fun t => c1848 h _x3 _x2 h2 h3 t _x21
  have h7 : ¬ p 1 7 := fun t => c642 h _x3 _x2 h2 t h5 _x21
  have h8 : ¬ p 1 2 := fun t => c226 h _x4 _x3 _x21 h5 t h1
  exact c2365 h h7 h8 _x17 h6 h4 h0
theorem c4807 (_x13 : p 1 7) (_x9 : ¬ p 1 3) (_x20 : ¬ p 3 5) (_x12 : p 1 6) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 6 := fun t => c964 h t _x4 _x15 _x18 _x13 _x12
  have h1 : ¬ p 4 6 := fun t => c954 h _x4 _x2 _x18 _x13 _x12 t
  exact c1169 h h0 _x5 _x20 _x9 _x10 h1
theorem c4808 (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x13 : ¬ p 1 7) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x20 : ¬ p 3 5) (_x27 : p 5 7) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x5 : ¬ p 0 5) (_x3 : p 0 3) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2333 h _x13 _x10 _x24 _x17 t _x22)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c1169 h t _x5 _x20 _x9 _x10 _x24)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c2533 h _x13 _x10 _x24 t _x20 _x22)
  exact c1852 h h1 _x3 h0 _x18 _x27 h2
theorem c4809 (_x17 : ¬ p 2 6) (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c4785 h t _x4 _x3 _x2)
  have h5 : p 5 7 := Classical.byContradiction (fun t => c4803 h t _x4 _x3 _x2)
  have h6 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t h5 h3 h1
  have h7 : ¬ p 1 3 := fun t => c4804 h t _x4 _x3 _x2
  have h8 : ¬ p 1 7 := fun t => c4807 h t h7 h6 h4 h3 h2 h1 h0 _x4 _x2
  have h9 : ¬ p 3 7 := fun t => c4805 h t _x4 _x3 _x2
  have h10 : ¬ p 3 6 := fun t => c4806 h t _x17 _x4 _x3 _x2
  have h11 : p 4 6 := Classical.byContradiction (fun t => c4808 h t _x17 h8 h9 h7 h6 h5 h3 h2 h0 _x3)
  have h12 : ¬ p 5 6 := fun t => c1920 h _x4 _x2 h3 h5 t h11
  have h13 : p 1 2 := Classical.byContradiction (fun t => c2365 h h8 t _x17 h12 h6 h9)
  have h14 : p 0 7 := Classical.byContradiction (fun t => c1423 h t h0 h12 h10 h7 h8)
  exact c966 h h14 _x4 h11 h4 h13 h3
theorem c4810 (_x21 : p 3 6) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x27 : p 5 7) (_x12 : p 1 6) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t _x27 _x18 _x15
  have h1 : ¬ p 4 7 := fun t => c1788 h _x4 _x3 _x21 _x17 _x18 t
  have h2 : ¬ p 2 5 := fun t => c4588 h t _x21 _x27 _x10 _x9 _x17 _x22 _x5 _x4 _x3
  have h3 : ¬ p 1 2 := fun t => c226 h _x4 _x3 _x21 _x12 t _x15
  exact c2187 h _x10 h3 h2 h0 _x22 h1
theorem c4811 (_x24 : ¬ p 4 6) (_x13 : ¬ p 1 7) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x20 : ¬ p 3 5) (_x27 : p 5 7) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x4 : p 0 4) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c1169 h t _x5 _x20 _x9 _x10 _x24)
  have h1 : p 5 6 := Classical.byContradiction (fun t => c2533 h _x13 _x10 _x24 t _x20 _x22)
  exact c1924 h h0 _x4 _x15 _x18 _x27 h1
theorem c4812 (_x4 : p 0 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c4336 h t _x4 _x2 _x3
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4597 h t _x4 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c4667 h t _x4 _x3 _x2
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4744 h t _x4 _x3 _x2)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c4785 h t _x4 _x3 _x2)
  have h5 : p 5 7 := Classical.byContradiction (fun t => c4803 h t _x4 _x3 _x2)
  have h6 : ¬ p 3 5 := fun t => c1708 h _x4 _x3 t h5 h3 h1
  have h7 : ¬ p 1 3 := fun t => c4804 h t _x4 _x3 _x2
  have h8 : ¬ p 3 7 := fun t => c4805 h t _x4 _x3 _x2
  have h9 : ¬ p 1 7 := fun t => c4807 h t h7 h6 h4 h3 h2 h1 h0 _x4 _x2
  have h10 : p 2 6 := Classical.byContradiction (fun t => c4809 h t _x4 _x3 _x2)
  have h11 : ¬ p 3 6 := fun t => c4810 h t h10 h8 h7 h5 h4 h3 h2 h1 h0 _x4 _x3
  have h12 : p 4 6 := Classical.byContradiction (fun t => c4811 h t h9 h8 h7 h6 h5 h3 h2 h1 h0 _x4)
  have h13 : ¬ p 5 6 := fun t => c1920 h _x4 _x2 h3 h5 t h12
  have h14 : p 0 7 := Classical.byContradiction (fun t => c1423 h t h0 h13 h11 h7 h9)
  have h15 : p 0 1 := Classical.byContradiction (fun t => c1387 h h0 t h9 h8 h11 h13)
  exact c926 h h14 h15 h4 h12 h1 h3
theorem c4813 (_x13 : p 1 7) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : ¬ p 4 5 := fun t => c1254 h _x5 _x3 _x22 _x13 _x10 t
  have h2 : p 0 6 := Classical.byContradiction (fun t => c1927 h t h0 h1 _x27 _x18 _x17)
  have h3 : ¬ p 4 6 := fun t => c1336 h h2 _x3 _x22 _x13 _x10 t
  have h4 : p 1 5 := Classical.byContradiction (fun t => c2481 h _x12 t _x27 _x18 _x15 h3)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c2445 h _x12 t _x18 _x27 h1 h3)
  have h6 : ¬ p 4 7 := fun t => c1258 h _x5 _x3 _x22 t _x10 h4
  have h7 : ¬ p 3 6 := fun t => c1416 h h2 _x5 h4 _x13 _x22 t
  have h8 : ¬ p 3 5 := fun t => c538 h _x5 _x2 h5 _x13 _x22 t
  exact c2611 h _x17 _x15 h6 _x27 h8 h7
theorem c4814 (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x9 : p 1 3) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : ¬ p 1 7 := fun t => c4813 h t _x17 _x22 _x10 _x15 _x5 _x18 _x12 _x27 _x3 _x2
  have h2 : p 0 7 := Classical.byContradiction (fun t => c961 h t h0 _x15 _x17 _x12 h1)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c2485 h h1 _x12 _x17 _x15 t _x27)
  exact c1294 h h2 _x5 h3 _x10 _x9 _x22
theorem c4815 (_x22 : p 3 7) (_x9 : p 1 3) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c4814 h t _x22 _x9 _x10 _x15 _x5 _x18 _x12 _x27 _x3 _x2)
  have h2 : ¬ p 4 6 := fun t => c204 h _x3 _x2 h1 t _x10 _x9
  have h3 : p 1 5 := Classical.byContradiction (fun t => c2481 h _x12 t _x27 _x18 _x15 h2)
  have h4 : ¬ p 4 7 := fun t => c1258 h _x5 _x3 _x22 t _x10 h3
  have h5 : ¬ p 5 6 := fun t => c444 h _x3 _x2 h1 t h3 _x9
  have h6 : ¬ p 3 6 := fun t => c442 h _x5 _x2 h1 t _x9 h3
  have h7 : p 2 3 := Classical.byContradiction (fun t => c2583 h _x15 t h6 h5 _x27 h4)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1923 h t h0 _x15 _x18 _x27 h5)
  exact c472 h h8 _x5 h3 _x9 h7 h1
theorem c4817 (_x26 : ¬ p 5 6) (_x11 : p 1 5) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c2595 h _x17 _x15 t _x22 _x27 _x26)
  exact c4318 h _x11 _x21 h0 _x27 _x22 _x26 _x15 _x10 _x5 _x3 _x2
theorem c4818 (_x24 : ¬ p 4 6) (_x21 : p 3 6) (_x13 : p 1 7) (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4815 h t _x9 _x10 _x15 _x5 _x18 _x12 _x27 _x3 _x2
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : p 1 5 := Classical.byContradiction (fun t => c2481 h _x12 t _x27 _x18 _x15 _x24)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c4817 h t h2 _x21 _x17 h0 _x10 _x15 _x5 _x27 _x3 _x2)
  have h4 : ¬ p 1 2 := fun t => c412 h _x5 _x2 t _x9 _x21 h3
  have h5 : ¬ p 0 7 := fun t => c1424 h t _x5 h3 _x21 _x9 _x13
  exact c965 h h5 h1 _x24 _x12 h4 _x18
theorem c4819 (_x21 : p 3 6) (_x13 : p 1 7) (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : p 4 6 := Classical.byContradiction (fun t => c4818 h t _x21 _x13 _x17 _x9 _x10 _x15 _x5 _x18 _x12 _x27 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c1108 h _x5 _x3 _x9 _x10 h1 t
  have h3 : ¬ p 0 7 := fun t => c1334 h t _x3 _x21 h1 _x10 _x13
  exact c1921 h h3 h0 _x15 _x17 h2 _x27
theorem c4820 (_x13 : p 1 7) (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4815 h t _x9 _x10 _x15 _x5 _x18 _x12 _x27 _x3 _x2
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 3 6 := fun t => c4819 h t _x13 _x17 _x9 _x10 _x15 _x5 _x18 _x12 _x27 _x3 _x2
  have h3 : p 0 6 := Classical.byContradiction (fun t => c1799 h t h1 _x15 _x18 h0 h2)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c4308 h _x27 _x17 h0 t h2 _x15 _x9 _x10 _x3 _x2)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c2599 h _x17 _x15 t _x27 h0 h2)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1797 h t h1 _x15 _x17 h2 h0)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c3998 h t _x12 _x18 _x9 _x17 _x27 _x15 h0 _x10 h3 _x5)
  exact c1508 h h6 h3 h4 h5 h7 _x13
theorem c4821 (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c4815 h t _x9 _x10 _x15 _x5 _x18 _x12 _x27 _x3 _x2
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 1 7 := fun t => c4820 h t _x17 _x9 _x10 _x15 _x5 _x18 _x12 _x27 _x3 _x2
  have h3 : p 0 7 := Classical.byContradiction (fun t => c961 h t h1 _x15 _x17 _x12 h2)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c963 h t h1 _x15 _x18 h2 _x12)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c2485 h h2 _x12 _x17 _x15 t _x27)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c3998 h t _x12 _x18 _x9 _x17 _x27 _x15 h0 _x10 h4 _x5)
  have h7 : ¬ p 2 3 := fun t => c62 h _x5 _x2 t _x9 _x10 h5
  have h8 : ¬ p 3 6 := fun t => c1174 h h4 _x5 h5 _x10 _x9 t
  have h9 : ¬ p 5 6 := fun t => c1106 h h4 _x3 _x9 _x10 h5 t
  have h10 : ¬ p 4 7 := fun t => c1230 h h3 _x3 _x9 h6 h5 t
  exact c2583 h _x15 h7 h8 h9 _x27 h10
theorem c4822 (_x9 : p 1 3) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c4815 h t _x9 _x10 _x15 _x5 _x18 _x12 _x27 _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c4821 h t _x9 _x10 _x15 _x5 _x18 _x12 _x27 _x3 _x2)
  have h3 : ¬ p 4 6 := fun t => c204 h _x3 _x2 h2 t _x10 _x9
  have h4 : p 1 5 := Classical.byContradiction (fun t => c2481 h _x12 t _x27 _x18 _x15 h3)
  have h5 : ¬ p 5 6 := fun t => c444 h _x3 _x2 h2 t h4 _x9
  have h6 : ¬ p 3 6 := fun t => c442 h _x5 _x2 h2 t _x9 h4
  have h7 : p 0 6 := Classical.byContradiction (fun t => c1923 h t h0 _x15 _x18 _x27 h5)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c2603 h t _x15 h3 h6 h1 _x27)
  exact c450 h h7 _x3 _x9 h4 h8 h2
theorem c4823 (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c4822 h t _x10 _x15 _x5 _x18 _x12 _x27 _x3 _x2
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2383 h _x12 h0 t _x27 _x18 _x17)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : ¬ p 1 7 := fun t => c4813 h t _x17 _x22 _x10 _x15 _x5 _x18 _x12 _x27 _x3 _x2
  have h4 : p 0 7 := Classical.byContradiction (fun t => c961 h t h2 _x15 _x17 _x12 h3)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c963 h t h2 _x15 _x18 h3 _x12)
  have h6 : p 4 5 := Classical.byContradiction (fun t => c2485 h h3 _x12 _x17 _x15 t _x27)
  have h7 : ¬ p 0 1 := fun t => c1194 h h4 t _x10 h6 h1 _x22
  have h8 : ¬ p 4 6 := fun t => c2036 h h4 h5 t h6 h1 _x22
  exact c931 h h2 h7 h3 _x18 _x17 h8
end A5.SixCert
