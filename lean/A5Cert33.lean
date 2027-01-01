import A5Cert32
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c6651 (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c6646 h t _x22 _x3 _x12 _x27)
  have h1 : ¬ p 0 4 := fun t => c6644 h t _x22 _x3 _x12 _x27
  have h2 : ¬ p 0 7 := fun t => c6629 h t _x3 _x12 _x27
  have h3 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 1 5 := fun t => c6649 h t _x17 h0 h1 _x22 h2 _x3 h3 h4 h5 _x12 h6
  have h8 : p 2 3 := Classical.byContradiction (fun t => c393 h _x3 h3 h7 h6 _x17 t)
  have h9 : ¬ p 3 6 := fun t => c6650 h t _x17 _x22 _x3 _x12 _x27
  have h10 : p 2 5 := Classical.byContradiction (fun t => c387 h _x3 h3 h7 t _x17 h9)
  have h11 : p 3 4 := Classical.byContradiction (fun t => c1089 h h1 h3 h7 h6 h9 t)
  have h12 : p 1 4 := Classical.byContradiction (fun t => c1139 h h1 _x3 h9 h6 h7 t)
  exact c2254 h h0 h12 h11 h8 h10 _x27
theorem c6652 (_x22 : p 3 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 0 4 := fun t => c6644 h t _x22 _x3 _x12 _x27
  have h4 : p 1 7 := Classical.byContradiction (fun t => c6646 h t _x22 _x3 _x12 _x27)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c6651 h t _x22 _x3 _x12 _x27)
  have h6 : ¬ p 3 5 := fun t => c6633 h h5 t _x22 _x3 _x12 _x27
  have h7 : p 3 4 := Classical.byContradiction (fun t => c1101 h h3 h0 _x12 h2 h6 t)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c1131 h h3 _x3 h6 h2 _x12 t)
  have h9 : ¬ p 2 5 := fun t => c2626 h h5 t _x27 _x22 h7 h1
  have h10 : ¬ p 2 3 := fun t => c2334 h h4 h8 h1 h5 t _x22
  exact c405 h _x3 h0 _x12 h2 h9 h10
theorem c6653 (_x16 : ¬ p 2 5) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h1 : ¬ p 0 7 := fun t => c6629 h t _x3 _x12 _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 3 7 := fun t => c6652 h t _x3 _x12 _x27
  have h4 : p 3 5 := Classical.byContradiction (fun t => c1381 h h1 h0 _x12 h2 t h3)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c405 h _x3 h0 _x12 h2 _x16 t)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c997 h h1 h0 _x12 h2 _x16 t)
  have h9 : ¬ p 4 7 := fun t => c2576 h _x17 h7 h4 _x27 t h6
  have h10 : ¬ p 3 6 := fun t => c2602 h h8 h5 h6 t h4 _x27
  exact c1307 h _x4 h0 _x12 h10 h3 h9
theorem c6654 (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x13 : p 1 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h1 : ¬ p 0 7 := fun t => c6629 h t _x3 _x12 _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 3 7 := fun t => c6652 h t _x3 _x12 _x27
  have h4 : p 3 5 := Classical.byContradiction (fun t => c1381 h h1 h0 _x12 h2 t h3)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c6653 h t _x4 _x17 _x3 _x12 _x27)
  have h8 : ¬ p 1 4 := fun t => c2458 h _x13 t h6 _x17 h7 _x27
  have h9 : p 3 6 := Classical.byContradiction (fun t => c1341 h h1 _x4 h8 _x12 t h3)
  have h10 : ¬ p 2 7 := fun t => c2602 h t h5 h6 h9 h4 _x27
  have h11 : ¬ p 1 2 := fun t => c2362 h _x13 t _x17 h9 h4 _x27
  exact c347 h _x4 _x3 h3 h10 h11 h8
theorem c6655 (_x21 : p 3 6) (_x10 : ¬ p 1 4) (_x16 : p 2 5) (_x4 : p 0 4) (_x17 : p 2 6) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h1 : ¬ p 0 7 := fun t => c6629 h t _x3 _x12 _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 3 7 := fun t => c6652 h t _x3 _x12 _x27
  have h4 : p 3 5 := Classical.byContradiction (fun t => c1381 h h1 h0 _x12 h2 t h3)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h6 : ¬ p 0 6 := fun t => c1602 h t _x4 h5 _x16 h4 _x21
  have h7 : ¬ p 4 7 := fun t => c2612 h _x17 h5 t _x27 h4 _x21
  exact c1339 h h6 _x3 h3 h7 _x10 _x12
theorem c6656 (_x16 : p 2 5) (_x17 : p 2 6) (_x13 : p 1 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c6654 h t _x17 _x13 _x3 _x12 _x27)
  have h1 : ¬ p 3 7 := fun t => c6652 h t _x3 _x12 _x27
  have h2 : ¬ p 0 7 := fun t => c6629 h t _x3 _x12 _x27
  have h3 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 1 4 := fun t => c2458 h _x13 t h4 _x17 _x16 _x27
  have h7 : ¬ p 3 6 := fun t => c6655 h t h6 _x16 h0 _x17 _x3 _x12 _x27
  have h8 : p 1 5 := Classical.byContradiction (fun t => c1373 h h2 h3 t h5 h7 h1)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c1329 h h2 _x3 h7 _x12 h6 t)
  exact c2470 h _x13 h8 _x16 _x17 h4 h9
theorem c6657 (_x17 : p 2 6) (_x13 : p 1 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h1 : ¬ p 0 7 := fun t => c6629 h t _x3 _x12 _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 3 7 := fun t => c6652 h t _x3 _x12 _x27
  have h4 : p 3 5 := Classical.byContradiction (fun t => c1381 h h1 h0 _x12 h2 t h3)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c6654 h t _x17 _x13 _x3 _x12 _x27)
  have h8 : ¬ p 2 5 := fun t => c6656 h t _x17 _x13 _x3 _x12 _x27
  have h9 : p 2 3 := Classical.byContradiction (fun t => c405 h _x3 h0 _x12 h2 h8 t)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c997 h h1 h0 _x12 h2 h8 t)
  have h11 : ¬ p 0 5 := fun t => c1618 h t h7 h6 _x17 h9 h4
  have h12 : ¬ p 1 4 := fun t => c2246 h _x13 t h5 h9 h4 _x27
  have h13 : ¬ p 3 4 := fun t => c2634 h h10 _x17 h6 t h4 _x27
  exact c1119 h h11 _x3 h13 h12 _x12 h2
theorem c6658 (_x13 : p 1 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h1 : ¬ p 0 7 := fun t => c6629 h t _x3 _x12 _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 3 7 := fun t => c6652 h t _x3 _x12 _x27
  have h4 : p 3 5 := Classical.byContradiction (fun t => c1381 h h1 h0 _x12 h2 t h3)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h7 : ¬ p 2 6 := fun t => c6657 h t _x13 _x3 _x12 _x27
  have h8 : p 2 3 := Classical.byContradiction (fun t => c609 h h1 h0 _x12 h7 t h3)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c611 h _x3 h0 _x12 h7 t h3)
  have h10 : ¬ p 1 4 := fun t => c2246 h _x13 t h5 h8 h4 _x27
  have h11 : ¬ p 3 6 := fun t => c2602 h h9 h5 h6 t h4 _x27
  have h12 : p 1 2 := Classical.byContradiction (fun t => c601 h h1 h0 t h7 h11 h3)
  have h13 : p 4 5 := Classical.byContradiction (fun t => c1075 h _x3 h0 h10 t h2 h11)
  have h14 : p 4 7 := Classical.byContradiction (fun t => c1329 h h1 _x3 h11 _x12 h10 t)
  exact c2166 h _x13 h12 h8 h4 h13 h14
theorem c6659 (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c6652 h t _x3 _x12 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 1 7 := fun t => c6658 h t _x3 _x12 _x27
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1409 h t _x3 h0 h2 _x12 h1)
  have h4 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h5 : ¬ p 0 7 := fun t => c6629 h t _x3 _x12 _x27
  have h6 : p 3 5 := Classical.byContradiction (fun t => c1381 h h5 h4 _x12 h1 t h0)
  have h7 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c649 h h5 _x3 t _x17 _x12 h2)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c6645 h t _x17 h2 _x3 _x12 _x27)
  have h11 : p 2 7 := Classical.byContradiction (fun t => c611 h _x3 h4 _x12 _x17 t h0)
  have h12 : p 0 2 := Classical.byContradiction (fun t => c635 h _x3 t _x17 _x12 h2 h0)
  have h13 : ¬ p 0 6 := fun t => c1626 h t h3 h6 h9 h7 h8
  have h14 : ¬ p 3 6 := fun t => c2602 h h11 h7 h8 t h6 _x27
  have h15 : p 1 2 := Classical.byContradiction (fun t => c657 h h13 _x3 h0 h2 t _x17)
  have h16 : p 0 4 := Classical.byContradiction (fun t => c6626 h h2 h6 h14 _x17 h0 t h13 _x3 h4 _x12 h1)
  have h17 : ¬ p 4 7 := fun t => c900 h h3 h16 t h11 h15 h10
  have h18 : ¬ p 3 4 := fun t => c58 h h16 h12 h15 h10 h6 t
  exact c1327 h h13 _x3 h18 h17 h2 _x12
theorem c6660 (_x18 : p 2 7) (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c6659 h t _x3 _x12 _x27)
  have h1 : ¬ p 3 7 := fun t => c6652 h t _x3 _x12 _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 1 7 := fun t => c6658 h t _x3 _x12 _x27
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1409 h t _x3 h1 h3 _x12 h2)
  have h5 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h6 : ¬ p 0 7 := fun t => c6629 h t _x3 _x12 _x27
  have h7 : p 3 5 := Classical.byContradiction (fun t => c1381 h h6 h5 _x12 h2 t h1)
  have h8 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h9 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h10 : ¬ p 3 6 := fun t => c2602 h _x18 h8 h9 t h7 _x27
  have h11 : ¬ p 3 4 := fun t => c2634 h _x18 h0 h9 t h7 _x27
  have h12 : ¬ p 0 4 := fun t => c1932 h h4 t h9 h0 _x18 _x27
  exact c1345 h h6 h12 h11 h10 _x12 h3
theorem c6661 (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x17 : p 2 6) (_x13 : ¬ p 1 7) (_x22 : ¬ p 3 7) (_x7 : ¬ p 0 7) (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x15 : p 2 4) (_x24 : p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c1409 h t _x3 _x22 _x13 _x12 _x26)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c1405 h _x7 _x3 _x21 _x26 t _x13)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c653 h _x7 _x3 _x21 _x12 t _x18)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c615 h t _x1 _x12 _x21 _x22 _x18)
  have h4 : ¬ p 1 4 := fun t => c754 h h0 h3 _x17 _x24 t h1
  have h5 : ¬ p 0 6 := fun t => c782 h t h0 h1 h2 _x15 _x24
  have h6 : ¬ p 0 4 := fun t => c780 h h0 t _x24 _x17 h2 h1
  exact c1343 h h5 h6 h4 _x13 _x22 _x21
theorem c6662 (_x8 : p 1 2) (_x23 : p 4 5) (_x2 : ¬ p 0 2) (_x4 : ¬ p 0 4) (_x21 : p 3 6) (_x16 : p 2 5) (_x18 : ¬ p 2 7) (_x20 : p 3 5) (_x22 : ¬ p 3 7) (_x24 : p 4 6) : False := by
  have h0 : ¬ p 1 4 := fun t => c2068 h t _x8 _x16 _x20 _x21 _x24
  have h1 : ¬ p 1 3 := fun t => c2072 h t _x8 _x16 _x23 _x24 _x21
  exact c321 h _x4 _x2 _x18 _x22 h1 h0
theorem c6663 (_x3 : ¬ p 0 3) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 0 7 := fun t => c6629 h t _x3 _x12 _x27
  have h5 : ¬ p 3 7 := fun t => c6652 h t _x3 _x12 _x27
  have h6 : p 3 5 := Classical.byContradiction (fun t => c1381 h h4 h0 _x12 h3 t h5)
  have h7 : ¬ p 1 7 := fun t => c6658 h t _x3 _x12 _x27
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1409 h t _x3 h5 h7 _x12 h3)
  have h9 : p 2 6 := Classical.byContradiction (fun t => c6659 h t _x3 _x12 _x27)
  have h10 : ¬ p 2 7 := fun t => c6660 h t _x3 _x12 _x27
  have h11 : p 2 5 := Classical.byContradiction (fun t => c997 h h4 h0 _x12 h3 t h10)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c6661 h t h10 h9 h7 h5 h4 _x3 h0 h1 h2 _x12 h3)
  have h13 : ¬ p 0 4 := fun t => c1604 h h8 t h1 h9 h12 h6
  have h14 : ¬ p 4 7 := fun t => c2612 h h9 h1 t _x27 h6 h12
  have h15 : ¬ p 0 2 := fun t => c1534 h h8 t h1 h2 h12 h6
  have h16 : p 4 5 := Classical.byContradiction (fun t => c1469 h h4 h13 t h3 _x12 h7)
  have h17 : ¬ p 1 2 := fun t => c6662 h t h16 h15 h13 h12 h11 h10 h6 h5 h2
  have h18 : p 0 6 := Classical.byContradiction (fun t => c659 h t _x3 h5 h10 h17 _x12)
  have h19 : p 3 4 := Classical.byContradiction (fun t => c249 h h13 h0 h17 h10 h5 t)
  have h20 : p 2 3 := Classical.byContradiction (fun t => c243 h h13 h0 h17 t h5 h14)
  exact c1632 h h18 h8 h16 h19 h20 h9
theorem c6664 (_x18 : ¬ p 2 7) (_x7 : ¬ p 0 7) (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : p 2 5 := Classical.byContradiction (fun t => c1013 h _x7 h2 t h0 _x12 _x13)
  have h4 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h5 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c1025 h t h2 _x18 _x13 _x12 h0)
  have h8 : ¬ p 3 4 := fun t => c1580 h h7 h1 t h6 _x17 h3
  have h9 : ¬ p 3 6 := fun t => c1594 h h7 h1 t h6 h5 h3
  have h10 : p 0 4 := Classical.byContradiction (fun t => c1345 h _x7 t h8 h9 _x12 _x13)
  have h11 : p 3 7 := Classical.byContradiction (fun t => c615 h h2 h4 _x12 h9 t _x18)
  exact c1716 h h10 h1 h11 _x27 h3 h5
theorem c6665 (_x4 : p 0 4) (_x18 : p 2 7) (_x16 : p 2 5) (_x7 : ¬ p 0 7) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h1 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 3 5 := fun t => c1708 h _x4 h0 t _x27 _x18 h2
  have h5 : ¬ p 3 7 := fun t => c1716 h _x4 h0 t _x27 _x16 h2
  exact c1381 h _x7 h1 _x12 h3 h4 h5
theorem c6666 (_x21 : ¬ p 3 6) (_x7 : ¬ p 0 7) (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : p 2 5 := Classical.byContradiction (fun t => c1013 h _x7 h2 t h0 _x12 _x13)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c6664 h t _x7 _x13 _x17 _x12 _x27)
  have h5 : ¬ p 0 4 := fun t => c6665 h t h4 h3 _x7 _x12 _x27
  have h6 : p 4 5 := Classical.byContradiction (fun t => c1469 h _x7 h5 t h0 _x12 _x13)
  have h7 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h8 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c629 h _x7 h2 t _x21 _x12 _x13)
  have h10 : p 3 4 := Classical.byContradiction (fun t => c1345 h _x7 h5 t _x21 _x12 _x13)
  have h11 : ¬ p 3 7 := fun t => c2590 h _x17 h9 t _x27 h6 h8
  have h12 : ¬ p 3 5 := fun t => c2634 h h4 _x17 h8 h10 t _x27
  exact c1381 h _x7 h7 _x12 h0 h12 h11
theorem c6667 (_x7 : ¬ p 0 7) (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 2 5 := Classical.byContradiction (fun t => c1013 h _x7 h1 t h5 _x12 _x13)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c6664 h t _x7 _x13 _x17 _x12 _x27)
  have h8 : ¬ p 0 4 := fun t => c6665 h t h7 h6 _x7 _x12 _x27
  have h9 : p 4 5 := Classical.byContradiction (fun t => c1469 h _x7 h8 t h5 _x12 _x13)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c6666 h t _x7 _x13 _x17 _x12 _x27)
  have h11 : ¬ p 3 4 := fun t => c2630 h h7 _x17 h10 t h9 _x27
  have h12 : ¬ p 3 5 := fun t => c2602 h h7 h3 h4 h10 t _x27
  exact c1101 h h8 h2 _x12 h5 h12 h11
theorem c6668 (_x4 : ¬ p 0 4) (_x21 : ¬ p 3 6) (_x19 : ¬ p 3 4) (_x18 : p 2 7) (_x7 : p 0 7) (_x3 : p 0 3) (_x1 : ¬ p 0 1) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c1089 h _x4 _x1 t _x26 _x21 _x19)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c1101 h _x4 _x1 _x12 _x26 t _x19)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c177 h _x4 h0 t _x12 _x21 _x19)
  exact c582 h _x7 _x3 h2 h1 h3 _x18
theorem c6669 (_x18 : p 2 7) (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c6667 h t _x13 _x17 _x12 _x27)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 3 4 := fun t => c1782 h h0 h1 t h5 _x17 _x18
  have h8 : ¬ p 3 6 := fun t => c1790 h h0 h1 t h5 h4 _x18
  have h9 : p 0 4 := Classical.byContradiction (fun t => c6668 h t h8 h7 _x18 h0 h1 h3 _x12 h6)
  have h10 : ¬ p 3 5 := fun t => c1708 h h9 h1 t _x27 _x18 h4
  have h11 : ¬ p 3 7 := fun t => c1794 h h9 h1 t _x18 _x17 h5
  have h12 : ¬ p 2 5 := fun t => c1930 h h0 h9 h5 _x17 t _x27
  exact c523 h h2 h3 _x13 h11 h10 h12
theorem c6670 (_x16 : ¬ p 2 5) (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 2 7 := fun t => c6669 h t _x13 _x17 _x12 _x27
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1025 h t h2 h3 _x13 _x12 h0)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c6667 h t _x13 _x17 _x12 _x27)
  have h6 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h7 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1001 h t h6 _x13 h3 _x16 h0)
  have h9 : ¬ p 4 5 := fun t => c1958 h h5 h8 _x17 h7 t _x27
  have h10 : ¬ p 4 7 := fun t => c1956 h h8 h4 _x27 t h7 _x17
  exact c835 h h2 h6 _x13 h10 h9 _x16
theorem c6671 (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 0 7 := Classical.byContradiction (fun t => c6667 h t _x13 _x17 _x12 _x27)
  have h7 : ¬ p 2 7 := fun t => c6669 h t _x13 _x17 _x12 _x27
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1025 h t h1 h7 _x13 _x12 h5)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c6670 h t _x13 _x17 _x12 _x27)
  have h10 : ¬ p 3 4 := fun t => c1694 h h6 h0 t h3 h9 _x27
  have h11 : ¬ p 3 6 := fun t => c1858 h h6 h0 t _x17 h9 _x27
  have h12 : ¬ p 0 6 := fun t => c1962 h h6 t h4 h3 h9 _x27
  have h13 : ¬ p 4 7 := fun t => c1942 h h6 h8 h9 _x17 h4 t
  exact c1317 h h12 h2 _x13 h13 h10 h11
theorem c6672 (_x16 : p 2 5) (_x18 : ¬ p 2 7) (_x7 : p 0 7) (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 3 4 := fun t => c1694 h _x7 h0 t h3 _x16 _x27
  have h7 : ¬ p 3 6 := fun t => c1858 h _x7 h0 t _x17 _x16 _x27
  have h8 : ¬ p 0 6 := fun t => c1962 h _x7 t h4 h3 _x16 _x27
  have h9 : ¬ p 0 4 := fun t => c1930 h _x7 t h4 _x17 _x16 _x27
  have h10 : p 3 7 := Classical.byContradiction (fun t => c615 h h1 h2 _x12 h7 t _x18)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c1773 h h8 h1 _x18 t h6 h7)
  have h12 : p 3 5 := Classical.byContradiction (fun t => c1101 h h9 h2 _x12 h5 t h6)
  exact c2616 h _x17 _x16 h12 h10 h11 h4
theorem c6673 (_x25 : p 4 7) (_x6 : ¬ p 0 6) (_x16 : ¬ p 2 5) (_x7 : p 0 7) (_x13 : p 1 7) (_x17 : p 2 6) (_x3 : p 0 3) (_x1 : ¬ p 0 1) (_x15 : p 2 4) (_x24 : p 4 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 2 3 := fun t => c1778 h _x7 _x3 t _x17 _x24 _x25
  have h2 : ¬ p 3 6 := fun t => c1786 h _x7 _x3 t _x17 _x15 _x25
  have h3 : p 1 3 := Classical.byContradiction (fun t => c373 h _x6 _x1 t h1 _x16 _x26)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c395 h h0 _x1 t _x26 h2 h1)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c407 h h0 _x1 _x12 _x26 t h1)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c401 h t _x1 _x12 h2 h1 _x16)
  have h7 : ¬ p 1 4 := fun t => c1290 h _x7 h6 h5 h3 t _x25
  have h8 : ¬ p 3 4 := fun t => c1244 h h6 _x3 t _x25 _x13 h4
  exact c2133 h _x12 h7 h8 h1 _x16 _x26
theorem c6674 (_x6 : ¬ p 0 6) (_x18 : ¬ p 2 7) (_x7 : p 0 7) (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 5 := fun t => c6672 h t _x18 _x7 _x17 _x12 _x27
  have h1 : p 1 7 := Classical.byContradiction (fun t => c6671 h t _x17 _x12 _x27)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h5 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : ¬ p 4 7 := fun t => c6673 h t _x6 h0 _x7 h1 _x17 h2 h4 h5 h6 _x12 h7
  have h9 : p 4 5 := Classical.byContradiction (fun t => c1913 h _x6 h3 _x18 h8 t h7)
  have h10 : p 0 4 := Classical.byContradiction (fun t => c1935 h _x6 t h8 _x18 h0 h7)
  have h11 : p 1 4 := Classical.byContradiction (fun t => c2463 h _x12 t h8 _x18 h0 h7)
  have h12 : ¬ p 1 2 := fun t => c2434 h h1 t _x17 h6 h9 _x27
  have h13 : ¬ p 1 3 := fun t => c1236 h h10 h2 t h1 _x27 h9
  have h14 : ¬ p 3 5 := fun t => c1250 h _x7 h2 t h9 h11 h1
  exact c409 h _x6 h3 h12 h13 h14 h7
theorem c6675 (_x18 : ¬ p 2 7) (_x7 : p 0 7) (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c6671 h t _x17 _x12 _x27)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 2 5 := fun t => c6672 h t _x18 _x7 _x17 _x12 _x27
  have h8 : p 0 6 := Classical.byContradiction (fun t => c6674 h t _x18 _x7 _x17 _x12 _x27)
  have h9 : ¬ p 4 5 := fun t => c1958 h _x7 h8 _x17 h4 t _x27
  have h10 : ¬ p 1 2 := fun t => c984 h _x7 h8 h5 h4 t h0
  have h11 : ¬ p 1 3 := fun t => c6518 h t _x18 h8 h0 h9 h1 h4 h5 _x12 h6
  have h12 : p 4 7 := Classical.byContradiction (fun t => c2441 h _x12 h10 _x18 t h9 h6)
  have h13 : p 3 6 := Classical.byContradiction (fun t => c383 h h2 h3 h11 t h6 h7)
  exact c1786 h _x7 h1 h13 _x17 h4 h12
theorem c6676 (_x7 : p 0 7) (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c6671 h t _x17 _x12 _x27)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 2 7 := Classical.byContradiction (fun t => c6675 h t _x7 _x17 _x12 _x27)
  have h8 : ¬ p 3 4 := fun t => c1782 h _x7 h1 t h5 _x17 h7
  have h9 : ¬ p 3 6 := fun t => c1790 h _x7 h1 t h5 h4 h7
  have h10 : p 0 4 := Classical.byContradiction (fun t => c6668 h t h9 h8 h7 _x7 h1 h3 _x12 h6)
  have h11 : ¬ p 3 5 := fun t => c1708 h h10 h1 t _x27 h7 h4
  have h12 : ¬ p 0 5 := fun t => c1932 h t h10 h5 _x17 h7 _x27
  have h13 : ¬ p 1 2 := fun t => c968 h _x7 h10 h5 _x17 t h0
  exact c417 h h12 h2 h13 _x12 h9 h11
theorem c6677 (_x21 : ¬ p 3 6) (_x8 : ¬ p 1 2) (_x18 : p 2 7) (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6676 h t _x17 _x12 _x27
  have h1 : p 1 7 := Classical.byContradiction (fun t => c6671 h t _x17 _x12 _x27)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 3 7 := Classical.byContradiction (fun t => c625 h h0 h3 _x8 _x12 _x21 t)
  have h8 : ¬ p 0 6 := fun t => c1792 h t h2 h7 _x18 h4 h5
  have h9 : ¬ p 0 4 := fun t => c1794 h t h2 h7 _x18 _x17 h5
  have h10 : p 3 4 := Classical.byContradiction (fun t => c177 h h9 h3 _x8 _x12 _x21 t)
  have h11 : p 4 5 := Classical.byContradiction (fun t => c731 h h9 h3 _x8 _x12 h6 t)
  have h12 : ¬ p 0 5 := fun t => c1696 h t h2 h10 h4 _x18 _x27
  have h13 : ¬ p 2 5 := fun t => c2626 h _x17 t _x27 h7 h10 h5
  have h14 : ¬ p 1 3 := fun t => c2310 h h1 t h10 h5 _x17 _x18
  have h15 : ¬ p 2 3 := fun t => c2590 h _x17 t h7 _x27 h11 h5
  exact c475 h h8 h12 h13 h15 h14 _x12
theorem c6678 (_x8 : ¬ p 1 2) (_x18 : p 2 7) (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6676 h t _x17 _x12 _x27
  have h1 : p 1 7 := Classical.byContradiction (fun t => c6671 h t _x17 _x12 _x27)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 3 6 := Classical.byContradiction (fun t => c6677 h t _x8 _x18 _x17 _x12 _x27)
  have h8 : ¬ p 0 5 := fun t => c1860 h t h2 h7 _x17 _x18 _x27
  have h9 : ¬ p 1 3 := fun t => c2318 h h1 t h7 h5 h4 _x18
  have h10 : ¬ p 3 5 := fun t => c2602 h _x18 h4 h5 h7 t _x27
  have h11 : p 3 7 := Classical.byContradiction (fun t => c1421 h h0 h8 h6 _x12 h9 t)
  have h12 : p 0 6 := Classical.byContradiction (fun t => c409 h t h3 _x8 h9 h10 h6)
  exact c1792 h h12 h2 h11 _x18 h4 h5
theorem c6679 (_x21 : p 3 6) (_x18 : p 2 7) (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h2 : ¬ p 0 7 := fun t => c6676 h t _x17 _x12 _x27
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c6671 h t _x17 _x12 _x27)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c6678 h t _x18 _x17 _x12 _x27)
  have h6 : ¬ p 4 5 := fun t => c2434 h h4 h5 _x17 h3 t _x27
  have h7 : p 4 7 := Classical.byContradiction (fun t => c1453 h h2 h1 _x12 h0 h6 t)
  have h8 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h9 : ¬ p 0 2 := fun t => c5541 h h8 t
  have h10 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h11 : ¬ p 0 5 := fun t => c1860 h t h8 _x21 _x17 _x18 _x27
  have h12 : ¬ p 1 3 := fun t => c2318 h h4 t _x21 h3 h10 _x18
  have h13 : ¬ p 2 3 := fun t => c2282 h h4 h5 t _x21 h3 h7
  exact c423 h h11 h9 h13 h12 _x12 h0
theorem c6680 (_x18 : p 2 7) (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6676 h t _x17 _x12 _x27
  have h1 : p 1 7 := Classical.byContradiction (fun t => c6671 h t _x17 _x12 _x27)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h5 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : p 1 2 := Classical.byContradiction (fun t => c6678 h t _x18 _x17 _x12 _x27)
  have h9 : ¬ p 4 5 := fun t => c2434 h h1 h8 _x17 h6 t _x27
  have h10 : p 4 7 := Classical.byContradiction (fun t => c1453 h h0 h4 _x12 h7 h9 t)
  have h11 : ¬ p 1 5 := fun t => c2436 h t h8 _x17 h6 h10 _x27
  have h12 : ¬ p 3 6 := fun t => c6679 h t _x18 _x17 _x12 _x27
  have h13 : p 3 7 := Classical.byContradiction (fun t => c1373 h h0 h4 h11 h7 h12 t)
  have h14 : p 2 3 := Classical.byContradiction (fun t => c395 h h3 h4 h11 h7 h12 t)
  have h15 : ¬ p 0 6 := fun t => c1792 h t h2 h13 _x18 h5 h6
  have h16 : ¬ p 3 4 := fun t => c2294 h h1 h8 _x17 h6 t h13
  have h17 : ¬ p 0 5 := fun t => c1684 h t h2 h14 h5 h10 _x27
  have h18 : ¬ p 1 4 := fun t => c2334 h h1 t h6 _x17 h14 h13
  have h19 : ¬ p 3 5 := fun t => c2576 h _x17 h14 t _x27 h10 h6
  exact c1171 h h15 h17 h19 h16 h18 _x12
theorem c6682 (_x22 : ¬ p 3 7) (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c6671 h t _x17 _x12 _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 0 7 := fun t => c6676 h t _x17 _x12 _x27
  have h4 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h5 : ¬ p 2 7 := fun t => c6680 h t _x17 _x12 _x27
  have h6 : p 2 5 := Classical.byContradiction (fun t => c997 h h3 h4 _x12 h2 t h5)
  have h7 : ¬ p 1 4 := fun t => c2458 h h1 t h0 _x17 h6 _x27
  have h8 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h9 : ¬ p 0 2 := fun t => c5541 h h8 t
  have h10 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c1381 h h3 h4 _x12 h2 t _x22)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c615 h h9 h4 _x12 t _x22 h5)
  have h13 : p 0 4 := Classical.byContradiction (fun t => c6093 h h5 h10 _x27 h7 h1 h12 h9 _x22 t _x12)
  exact c1584 h h13 h8 h11 h6 _x17 h0
theorem c6683 (_x17 : p 2 6) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 0 7 := fun t => c6676 h t _x17 _x12 _x27
  have h7 : ¬ p 2 7 := fun t => c6680 h t _x17 _x12 _x27
  have h8 : p 2 5 := Classical.byContradiction (fun t => c997 h h6 h2 _x12 h5 t h7)
  have h9 : p 3 7 := Classical.byContradiction (fun t => c6682 h t _x17 _x12 _x27)
  have h10 : ¬ p 0 6 := fun t => c1868 h t h0 h9 _x27 h8 _x17
  have h11 : ¬ p 3 6 := fun t => c2604 h h8 h3 h4 t h9 _x27
  have h12 : ¬ p 0 4 := fun t => c1716 h t h0 h9 _x27 h8 h3
  have h13 : ¬ p 3 4 := fun t => c2626 h _x17 h8 _x27 h9 t h4
  have h14 : p 4 7 := Classical.byContradiction (fun t => c1773 h h10 h1 h7 t h13 h11)
  have h15 : p 1 2 := Classical.byContradiction (fun t => c177 h h12 h1 t _x12 h11 h13)
  have h16 : p 1 5 := Classical.byContradiction (fun t => c1089 h h12 h2 t h5 h11 h13)
  exact c2436 h h16 h15 _x17 h4 h14 _x27
theorem c6684 (_x7 : ¬ p 0 7) (_x25 : p 4 7) (_x22 : p 3 7) (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x1 : ¬ p 0 1) (_x15 : p 2 4) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c997 h _x7 _x1 _x12 _x26 t _x18)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c989 h _x7 _x1 t _x26 _x17 _x18)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c605 h _x7 _x1 t _x21 _x17 _x18)
  exact c2242 h h1 h2 _x22 _x25 _x15 h0
theorem c6685 (_x25 : p 4 7) (_x21 : ¬ p 3 6) (_x8 : p 1 2) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x1 : ¬ p 0 1) (_x15 : p 2 4) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c615 h h0 _x1 _x12 _x21 t _x18)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c6684 h t _x25 h1 _x21 _x18 _x17 _x1 _x15 _x12 _x26)
  have h3 : ¬ p 1 3 := fun t => c326 h h2 _x3 t _x8 _x15 _x25
  have h4 : p 3 5 := Classical.byContradiction (fun t => c379 h h0 _x1 h3 t _x26 _x17)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c383 h h0 _x1 h3 _x21 _x26 t)
  exact c1702 h h2 _x3 h4 h5 _x15 _x25
theorem c6686 (_x21 : ¬ p 3 6) (_x8 : p 1 2) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c6683 h t _x12 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 3 7 := Classical.byContradiction (fun t => c615 h h2 h3 _x12 _x21 t _x18)
  have h7 : ¬ p 4 7 := fun t => c6685 h t _x21 _x8 _x18 h0 h1 h3 h4 _x12 h5
  have h8 : p 0 4 := Classical.byContradiction (fun t => c923 h t h3 _x12 h0 _x18 h7)
  have h9 : ¬ p 2 5 := fun t => c1716 h h8 h1 h6 _x27 t h4
  have h10 : ¬ p 1 7 := fun t => c346 h h8 h1 h6 t _x8 h4
  have h11 : p 0 7 := Classical.byContradiction (fun t => c997 h t h3 _x12 h5 h9 _x18)
  have h12 : p 1 3 := Classical.byContradiction (fun t => c2389 h h10 t _x21 h5 h9 _x18)
  exact c354 h h11 h8 h4 _x8 h12 h6
theorem c6687 (_x7 : p 0 7) (_x25 : ¬ p 4 7) (_x8 : p 1 2) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c6683 h t _x12 _x27
  have h1 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h2 : p 0 4 := Classical.byContradiction (fun t => c923 h t h1 _x12 h0 _x18 _x25)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c6686 h t _x8 _x18 _x12 _x27)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h5 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h6 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h8 : ¬ p 1 5 := fun t => c886 h _x7 h2 h6 _x8 t _x27
  have h9 : ¬ p 4 5 := fun t => c1978 h _x7 h4 h3 h7 t _x27
  exact c823 h h5 h1 h8 h9 _x25 _x18
theorem c6688 (_x25 : ¬ p 4 7) (_x8 : p 1 2) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c6683 h t _x12 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h2 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 0 4 := Classical.byContradiction (fun t => c923 h t h2 _x12 h0 _x18 _x25)
  have h6 : ¬ p 0 7 := fun t => c6687 h t _x25 _x8 _x18 _x12 _x27
  have h7 : p 2 5 := Classical.byContradiction (fun t => c997 h h6 h2 _x12 h4 t _x18)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c989 h h6 h2 t h4 h0 _x18)
  have h9 : ¬ p 3 7 := fun t => c1716 h h5 h1 t _x27 h7 h3
  have h10 : ¬ p 3 5 := fun t => c106 h h5 h1 t h8 _x8 h3
  exact c1381 h h6 h2 _x12 h4 h10 h9
theorem c6689 (_x8 : p 1 2) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c6683 h t _x12 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h2 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 3 6 := Classical.byContradiction (fun t => c6686 h t _x8 _x18 _x12 _x27)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c6688 h t _x8 _x18 _x12 _x27)
  have h8 : ¬ p 0 5 := fun t => c1980 h t h1 h6 h4 h7 _x27
  have h9 : p 1 7 := Classical.byContradiction (fun t => c1003 h h8 h2 t _x18 h0 h5)
  have h10 : ¬ p 3 7 := fun t => c2286 h h9 _x8 h3 h4 h6 t
  have h11 : ¬ p 2 3 := fun t => c2282 h h9 _x8 t h6 h4 h7
  have h12 : p 0 7 := Classical.byContradiction (fun t => c609 h t h2 _x12 h0 h11 h10)
  have h13 : p 1 3 := Classical.byContradiction (fun t => c375 h h8 h2 t h11 h0 h5)
  exact c326 h h12 h1 h13 _x8 h3 h7
theorem c6690 (_x22 : ¬ p 3 7) (_x7 : p 0 7) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c6689 h t _x18 _x12 _x27
  have h1 : ¬ p 2 6 := fun t => c6683 h t _x12 _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 3 6 := Classical.byContradiction (fun t => c615 h h3 h4 _x12 t _x22 _x18)
  have h8 : p 3 5 := Classical.byContradiction (fun t => c2369 h _x12 h0 _x18 _x22 t h6)
  have h9 : ¬ p 4 5 := fun t => c1978 h _x7 h2 h7 h5 t _x27
  have h10 : ¬ p 0 4 := fun t => c2002 h _x7 t h5 h7 h8 _x27
  exact c683 h h10 h4 h0 h1 h6 h9
theorem c6691 (_x21 : p 3 6) (_x7 : p 0 7) (_x25 : p 4 7) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c6683 h t _x12 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 0 5 := fun t => c1980 h t h1 _x21 h4 _x25 _x27
  have h7 : ¬ p 4 5 := fun t => c1978 h _x7 h1 _x21 h4 t _x27
  have h8 : p 1 7 := Classical.byContradiction (fun t => c1003 h h6 h3 t _x18 h0 h5)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c749 h h6 h2 h0 _x12 t h7)
  exact c1334 h _x7 h1 _x21 h4 h9 h8
theorem c6692 (_x23 : ¬ p 4 5) (_x21 : ¬ p 3 6) (_x22 : p 3 7) (_x7 : p 0 7) (_x8 : ¬ p 1 2) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c6683 h t _x12 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 0 4 := Classical.byContradiction (fun t => c683 h t h3 _x8 h0 h5 _x23)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c691 h h2 h3 t _x23 h5 h0)
  have h8 : ¬ p 2 5 := fun t => c1716 h h6 h1 _x22 _x27 t h4
  have h9 : ¬ p 1 5 := fun t => c1260 h h6 h1 _x22 _x27 t h7
  have h10 : p 3 5 := Classical.byContradiction (fun t => c403 h h2 h3 _x12 _x21 t h8)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c395 h h2 h3 h9 h5 _x21 t)
  exact c1718 h _x7 h6 h4 h11 h10 _x27
theorem c6693 (_x7 : p 0 7) (_x25 : p 4 7) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c6689 h t _x18 _x12 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 3 7 := Classical.byContradiction (fun t => c6690 h t _x7 _x18 _x12 _x27)
  have h7 : ¬ p 3 6 := fun t => c6691 h t _x7 _x25 _x18 _x12 _x27
  have h8 : p 4 5 := Classical.byContradiction (fun t => c6692 h t h7 h6 _x7 h0 _x12 _x27)
  have h9 : ¬ p 2 3 := fun t => c1682 h _x7 h1 t h4 h8 _x27
  have h10 : p 1 5 := Classical.byContradiction (fun t => c395 h h2 h3 t h5 h7 h9)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c407 h h2 h3 _x12 h5 t h9)
  have h12 : ¬ p 1 3 := fun t => c1230 h _x7 h1 t h10 h8 _x25
  have h13 : ¬ p 2 5 := fun t => c1702 h _x7 h1 h11 t h4 _x25
  exact c383 h h2 h3 h12 h7 h5 h13
theorem c6694 (_x25 : p 4 7) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c6689 h t _x18 _x12 _x27
  have h1 : ¬ p 2 6 := fun t => c6683 h t _x12 _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h3 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 0 7 := fun t => c6693 h t _x25 _x18 _x12 _x27
  have h8 : p 2 5 := Classical.byContradiction (fun t => c997 h h7 h3 _x12 h6 t _x18)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1037 h h7 t h6 _x12 h0 _x18)
  have h10 : ¬ p 3 6 := fun t => c1980 h h9 h2 t h5 _x25 _x27
  have h11 : ¬ p 3 7 := fun t => c1714 h h9 h2 t _x25 h4 h8
  exact c601 h h7 h3 h0 h1 h10 h11
theorem c6695 (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c6683 h t _x12 _x27
  have h1 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h2 : ¬ p 4 7 := fun t => c6694 h t _x18 _x12 _x27
  have h3 : p 0 4 := Classical.byContradiction (fun t => c923 h t h1 _x12 h0 _x18 h2)
  have h4 : ¬ p 1 2 := fun t => c6689 h t _x18 _x12 _x27
  have h5 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h6 : ¬ p 0 2 := fun t => c5541 h h5 t
  have h7 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h9 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h10 : p 2 5 := Classical.byContradiction (fun t => c997 h _x7 h1 _x12 h9 t _x18)
  have h11 : p 0 5 := Classical.byContradiction (fun t => c1037 h _x7 t h9 _x12 h4 _x18)
  have h12 : ¬ p 3 7 := fun t => c1716 h h3 h5 t _x27 h10 h7
  have h13 : ¬ p 3 6 := fun t => c1594 h h11 h5 t h8 h7 h10
  exact c615 h h6 h1 _x12 h13 h12 _x18
theorem c6696 (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 1 2 := fun t => c6689 h t _x18 _x12 _x27
  have h7 : ¬ p 4 7 := fun t => c6694 h t _x18 _x12 _x27
  have h8 : p 4 5 := Classical.byContradiction (fun t => c2441 h _x12 h6 _x18 h7 t h5)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c6695 h t _x18 _x12 _x27)
  have h10 : p 3 7 := Classical.byContradiction (fun t => c6690 h t h9 _x18 _x12 _x27)
  have h11 : ¬ p 3 6 := fun t => c1978 h h9 h0 t h4 h8 _x27
  have h12 : ¬ p 2 3 := fun t => c1682 h h9 h0 t h3 h8 _x27
  have h13 : ¬ p 0 6 := fun t => c1990 h t h0 h10 _x27 h8 h4
  have h14 : p 3 4 := Classical.byContradiction (fun t => c2301 h _x12 h6 _x18 h7 t h11)
  have h15 : p 1 5 := Classical.byContradiction (fun t => c395 h h1 h2 t h5 h11 h12)
  have h16 : p 1 7 := Classical.byContradiction (fun t => c617 h h13 h2 t _x18 h12 h11)
  exact c1242 h h9 h0 h14 h8 h15 h16
theorem c6697 (_x22 : p 3 7) (_x8 : ¬ p 1 2) (_x7 : p 0 7) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c6696 h t _x12 _x27)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h4 : ¬ p 3 6 := fun t => c1790 h _x7 h1 t h3 h2 h0
  have h5 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h6 : p 4 5 := Classical.byContradiction (fun t => c6692 h t h4 _x22 _x7 _x8 _x12 _x27)
  have h7 : ¬ p 3 5 := fun t => c1706 h _x7 h1 t h6 h2 h0
  have h8 : ¬ p 0 5 := fun t => c1710 h t h1 _x22 h0 h2 h6
  exact c417 h h8 h5 _x8 _x12 h4 h7
theorem c6698 (_x23 : p 4 5) (_x7 : p 0 7) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c6696 h t _x12 _x27)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h4 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 3 5 := fun t => c1706 h _x7 h1 t _x23 h4 h0
  have h7 : ¬ p 2 3 := fun t => c1682 h _x7 h1 t h4 _x23 _x27
  exact c407 h h2 h3 _x12 h5 h6 h7
theorem c6699 (_x8 : ¬ p 1 2) (_x7 : p 0 7) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c6698 h t _x7 _x12 _x27
  have h1 : p 2 7 := Classical.byContradiction (fun t => c6696 h t _x12 _x27)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h5 : ¬ p 3 6 := fun t => c1790 h _x7 h2 t h4 h3 h1
  have h6 : ¬ p 2 6 := fun t => c6683 h t _x12 _x27
  have h7 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h8 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h9 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h10 : ¬ p 3 7 := fun t => c6697 h t _x8 _x7 _x12 _x27
  have h11 : p 1 7 := Classical.byContradiction (fun t => c623 h h7 h8 t h10 h5 h6)
  have h12 : p 0 4 := Classical.byContradiction (fun t => c683 h t h8 _x8 h6 h9 h0)
  have h13 : ¬ p 3 5 := fun t => c1708 h h12 h2 t _x27 h1 h3
  have h14 : ¬ p 1 3 := fun t => c332 h h12 h2 t h11 h1 h3
  exact c379 h h7 h8 h14 h13 h9 h6
theorem c6700 (_x7 : p 0 7) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c6696 h t _x12 _x27)
  have h1 : ¬ p 2 6 := fun t => c6683 h t _x12 _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h5 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : ¬ p 4 5 := fun t => c6698 h t _x7 _x12 _x27
  have h9 : p 1 4 := Classical.byContradiction (fun t => c691 h h3 h4 t h8 h7 h1)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c6699 h t _x7 _x12 _x27)
  have h11 : ¬ p 1 3 := fun t => c330 h _x7 h2 t h9 h5 h0
  have h12 : ¬ p 0 6 := fun t => c982 h _x7 t h6 h9 h10 h0
  have h13 : ¬ p 3 4 := fun t => c342 h _x7 h2 t h9 h10 h0
  exact c1057 h h12 h4 h11 h13 h8 h7
theorem c6701 (_x20 : p 3 5) (_x8 : p 1 2) (_x23 : ¬ p 4 5) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h2 : ¬ p 2 6 := fun t => c6683 h t _x12 _x27
  have h3 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : p 1 4 := Classical.byContradiction (fun t => c691 h h4 h1 t _x23 h0 h2)
  have h6 : ¬ p 0 7 := fun t => c6700 h t _x12 _x27
  have h7 : p 4 7 := Classical.byContradiction (fun t => c1453 h h6 h1 _x12 h0 _x23 t)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c6696 h t _x12 _x27)
  have h9 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h10 : ¬ p 0 4 := fun t => c1708 h t h3 _x20 _x27 h8 h9
  have h11 : ¬ p 2 3 := fun t => c2168 h h5 _x8 t _x20 _x27 h7
  have h12 : ¬ p 3 4 := fun t => c2206 h h5 _x8 h8 _x27 _x20 t
  exact c157 h h10 h1 _x12 h2 h11 h12
theorem c6702 (_x8 : p 1 2) (_x23 : ¬ p 4 5) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h2 : ¬ p 2 6 := fun t => c6683 h t _x12 _x27
  have h3 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : p 1 4 := Classical.byContradiction (fun t => c691 h h4 h1 t _x23 h0 h2)
  have h6 : ¬ p 0 7 := fun t => c6700 h t _x12 _x27
  have h7 : p 2 7 := Classical.byContradiction (fun t => c6696 h t _x12 _x27)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h9 : ¬ p 3 5 := fun t => c6701 h t _x8 _x23 _x12 _x27
  have h10 : p 3 7 := Classical.byContradiction (fun t => c1381 h h6 h1 _x12 h0 h9 t)
  have h11 : ¬ p 0 4 := fun t => c348 h t h3 h10 h7 _x8 h5
  have h12 : ¬ p 3 6 := fun t => c2300 h h5 _x8 h7 h10 t h8
  exact c1095 h h11 h1 _x12 h12 h9 _x23
theorem c6703 (_x4 : p 0 4) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6700 h t _x12 _x27
  have h1 : p 2 7 := Classical.byContradiction (fun t => c6696 h t _x12 _x27)
  have h2 : ¬ p 2 6 := fun t => c6683 h t _x12 _x27
  have h3 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h6 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : ¬ p 3 5 := fun t => c1708 h _x4 h3 t _x27 h1 h6
  have h9 : ¬ p 2 5 := fun t => c6665 h _x4 h1 t h0 _x12 _x27
  have h10 : p 1 3 := Classical.byContradiction (fun t => c379 h h4 h5 t h8 h7 h2)
  have h11 : p 1 7 := Classical.byContradiction (fun t => c1013 h h0 h4 h9 h7 _x12 t)
  exact c332 h _x4 h3 h10 h11 h1 h6
theorem c6704 (_x23 : ¬ p 4 5) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c6703 h t _x12 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 1 2 := fun t => c6702 h t _x23 _x12 _x27
  exact c731 h h0 h2 h4 _x12 h3 _x23
theorem c6705 (_x20 : ¬ p 3 5) (_x8 : ¬ p 1 2) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c6704 h t _x12 _x27)
  have h1 : ¬ p 0 7 := fun t => c6700 h t _x12 _x27
  have h2 : p 2 7 := Classical.byContradiction (fun t => c6696 h t _x12 _x27)
  have h3 : ¬ p 2 6 := fun t => c6683 h t _x12 _x27
  have h4 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h5 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h6 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h7 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h9 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h10 : p 3 7 := Classical.byContradiction (fun t => c1381 h h1 h6 _x12 h9 _x20 t)
  have h11 : p 1 3 := Classical.byContradiction (fun t => c379 h h5 h6 t _x20 h9 h3)
  have h12 : p 2 3 := Classical.byContradiction (fun t => c407 h h5 h6 _x12 h9 _x20 t)
  have h13 : ¬ p 0 6 := fun t => c1792 h t h4 h10 h2 h7 h8
  have h14 : ¬ p 1 5 := fun t => c2238 h t h11 h10 h2 h7 h0
  have h15 : ¬ p 3 6 := fun t => c2578 h h2 h12 t h8 h0 _x27
  exact c413 h h13 h5 _x8 h14 _x20 h15
theorem c6706 (_x8 : ¬ p 1 2) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c6704 h t _x12 _x27)
  have h1 : ¬ p 0 4 := fun t => c6703 h t _x12 _x27
  have h2 : ¬ p 0 7 := fun t => c6700 h t _x12 _x27
  have h3 : p 2 7 := Classical.byContradiction (fun t => c6696 h t _x12 _x27)
  have h4 : ¬ p 2 6 := fun t => c6683 h t _x12 _x27
  have h5 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h6 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h7 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h9 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h10 : p 3 5 := Classical.byContradiction (fun t => c6705 h t _x8 _x12 _x27)
  have h11 : ¬ p 3 6 := fun t => c2602 h h3 h7 h8 t h10 _x27
  have h12 : p 3 7 := Classical.byContradiction (fun t => c601 h h2 h6 _x8 h4 h11 t)
  have h13 : ¬ p 0 5 := fun t => c1710 h t h5 h12 h3 h7 h0
  have h14 : p 1 7 := Classical.byContradiction (fun t => c1039 h h2 h13 h9 h4 _x8 t)
  have h15 : p 2 3 := Classical.byContradiction (fun t => c363 h h13 h6 _x8 t h11 h9)
  have h16 : p 1 4 := Classical.byContradiction (fun t => c759 h h13 h1 t _x8 h4 h9)
  exact c2246 h h14 h16 h7 h15 h10 _x27
theorem c6707 (_x22 : p 3 7) (_x20 : p 3 5) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c6696 h t _x12 _x27)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h3 : ¬ p 3 6 := fun t => c2602 h h1 h2 h0 t _x20 _x27
  have h4 : p 1 2 := Classical.byContradiction (fun t => c6706 h t _x12 _x27)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c6704 h t _x12 _x27)
  have h6 : ¬ p 0 4 := fun t => c6703 h t _x12 _x27
  have h7 : ¬ p 2 6 := fun t => c6683 h t _x12 _x27
  have h8 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h9 : ¬ p 0 2 := fun t => c5541 h h8 t
  have h10 : ¬ p 1 4 := fun t => c2200 h t h4 h1 _x22 _x20 h5
  have h11 : ¬ p 1 3 := fun t => c2180 h t h4 h2 h5 _x27 _x22
  exact c201 h h6 h9 h7 h3 h11 h10
theorem c6708 (_x20 : p 3 5) (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c6704 h t _x12 _x27)
  have h1 : ¬ p 0 4 := fun t => c6703 h t _x12 _x27
  have h2 : ¬ p 0 7 := fun t => c6700 h t _x12 _x27
  have h3 : p 2 7 := Classical.byContradiction (fun t => c6696 h t _x12 _x27)
  have h4 : ¬ p 2 6 := fun t => c6683 h t _x12 _x27
  have h5 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h6 : ¬ p 0 2 := fun t => c5541 h h5 t
  have h7 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h8 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h9 : p 4 6 := Classical.byContradiction (fun t => c6301 h t _x12 _x27)
  have h10 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h11 : ¬ p 3 6 := fun t => c2602 h h3 h8 h9 t _x20 _x27
  have h12 : ¬ p 3 7 := fun t => c6707 h t _x20 _x12 _x27
  have h13 : p 1 5 := Classical.byContradiction (fun t => c1373 h h2 h7 t h10 h11 h12)
  have h14 : p 2 3 := Classical.byContradiction (fun t => c609 h h2 h7 _x12 h4 t h12)
  have h15 : p 1 3 := Classical.byContradiction (fun t => c633 h h2 h6 h4 _x12 t h12)
  have h16 : p 4 7 := Classical.byContradiction (fun t => c1763 h h1 h6 h4 h11 h12 t)
  exact c2218 h h13 h15 h14 h3 h16 h0
theorem c6709 (_x12 : ¬ p 1 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6494 h t _x12 _x27)
  have h2 : ¬ p 0 1 := fun t => c6595 h t _x12 _x27
  have h3 : p 0 3 := Classical.byContradiction (fun t => c6663 h t _x12 _x27)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : ¬ p 2 6 := fun t => c6683 h t _x12 _x27
  have h6 : ¬ p 0 7 := fun t => c6700 h t _x12 _x27
  have h7 : p 4 5 := Classical.byContradiction (fun t => c6704 h t _x12 _x27)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c6706 h t _x12 _x27)
  have h9 : ¬ p 3 5 := fun t => c6708 h t _x12 _x27
  have h10 : p 3 7 := Classical.byContradiction (fun t => c1381 h h6 h2 _x12 h0 h9 t)
  have h11 : p 1 3 := Classical.byContradiction (fun t => c379 h h4 h2 t h9 h0 h5)
  exact c2180 h h11 h8 h1 h7 _x27 h10
theorem c6710 (_x18 : p 2 7) (_x1 : ¬ p 0 1) (_x9 : p 1 3) (_x2 : ¬ p 0 2) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 1 2 := fun t => c2180 h _x9 t _x15 _x23 _x27 _x22
  have h2 : p 0 3 := Classical.byContradiction (fun t => c371 h t _x1 h1 _x17 h0 _x20)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 4 6 := fun t => c2518 h h3 _x9 _x22 _x27 _x23 t
  have h5 : ¬ p 0 5 := fun t => c1710 h t h2 _x22 _x18 _x15 _x23
  have h6 : p 1 4 := Classical.byContradiction (fun t => c723 h h5 _x2 h1 t h4 h0)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c369 h h5 _x1 h1 _x17 t _x20)
  exact c2328 h h3 h6 _x15 _x18 _x22 h7
theorem c6711 (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x3 : p 0 3) (_x1 : ¬ p 0 1) (_x24 : ¬ p 4 6) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 1 4 := Classical.byContradiction (fun t => c917 h _x7 _x1 t _x24 _x17 _x18)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c989 h _x7 _x1 t h1 _x17 _x18)
  have h4 : ¬ p 3 6 := fun t => c2528 h h0 h2 _x23 _x27 _x22 t
  have h5 : ¬ p 0 4 := fun t => c1260 h t _x3 _x22 _x27 h3 h2
  have h6 : ¬ p 2 3 := fun t => c2248 h h3 h2 _x15 t _x22 _x27
  exact c1807 h _x7 h5 _x24 h4 h6 _x18
theorem c6712 (_x1 : ¬ p 0 1) (_x9 : p 1 3) (_x2 : ¬ p 0 2) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 4 6 := fun t => c2518 h h0 _x9 _x22 _x27 _x23 t
  have h2 : ¬ p 1 2 := fun t => c2180 h _x9 t _x15 _x23 _x27 _x22
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 0 3 := Classical.byContradiction (fun t => c371 h t _x1 h2 _x17 h3 _x20)
  have h5 : ¬ p 2 7 := fun t => c6710 h t _x1 _x9 _x2 _x22 _x17 _x15 _x20 _x23 _x27
  have h6 : p 0 7 := Classical.byContradiction (fun t => c6711 h t h5 h4 _x1 h1 _x22 _x17 _x15 _x23 _x27)
  have h7 : ¬ p 2 3 := fun t => c1682 h h6 h4 t _x15 _x23 _x27
  have h8 : ¬ p 1 4 := fun t => c1226 h h6 h4 _x9 t _x23 _x27
  exact c2047 h h8 h2 h7 _x20 h3 h1
theorem c6713 (_x9 : p 1 3) (_x2 : ¬ p 0 2) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 1 2 := fun t => c2180 h _x9 t _x15 _x23 _x27 _x22
  have h3 : ¬ p 4 6 := fun t => c2518 h h0 _x9 _x22 _x27 _x23 t
  have h4 : p 0 1 := Classical.byContradiction (fun t => c6712 h t _x9 _x2 _x22 _x17 _x15 _x20 _x23 _x27)
  have h5 : ¬ p 0 4 := fun t => c1188 h t h4 _x9 _x22 _x27 _x23
  have h6 : p 3 4 := Classical.byContradiction (fun t => c1557 h h5 _x2 _x17 h1 _x20 t)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c727 h h5 _x2 h2 t h1 h3)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c1519 h h5 _x2 t _x20 h1 h3)
  have h9 : ¬ p 0 7 := fun t => c1178 h t h4 _x9 h6 _x23 _x27
  have h10 : ¬ p 2 7 := fun t => c2238 h h7 _x9 _x22 t _x15 _x23
  have h11 : ¬ p 0 3 := fun t => c46 h t h4 h7 _x23 _x15 h8
  exact c1853 h h9 h11 _x20 h1 _x17 h10
theorem c6714 (_x18 : ¬ p 2 7) (_x11 : p 1 5) (_x5 : p 0 5) (_x6 : p 0 6) (_x2 : ¬ p 0 2) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 1 3 := fun t => c6713 h t _x2 _x22 _x17 _x15 _x20 _x23 _x27
  have h2 : p 0 1 := Classical.byContradiction (fun t => c379 h _x2 t h1 _x20 h0 _x17)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c2381 h t h1 _x20 h0 _x17 _x18)
  have h5 : ¬ p 4 7 := fun t => c1492 h _x6 _x5 _x23 t h4 h3
  have h6 : ¬ p 2 3 := fun t => c2278 h h4 _x11 _x23 _x15 t _x22
  have h7 : ¬ p 4 6 := fun t => c1462 h _x6 h2 h4 _x27 _x23 t
  exact c2573 h _x18 h6 _x20 h0 h7 h5
theorem c6715 (_x3 : ¬ p 0 3) (_x8 : ¬ p 1 2) (_x2 : ¬ p 0 2) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c6713 h t _x2 _x22 _x17 _x15 _x20 _x23 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 0 6 := Classical.byContradiction (fun t => c409 h t _x2 _x8 h0 _x20 h1)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c379 h _x2 t h0 _x20 h1 _x17)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c447 h t _x3 h0 _x8 _x17 h1)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c443 h _x3 _x2 _x17 h1 t h0)
  have h7 : ¬ p 3 6 := fun t => c1380 h h5 h3 h4 t _x22 _x27
  have h8 : p 2 7 := Classical.byContradiction (fun t => c6714 h t h6 h5 h2 _x2 _x22 _x17 _x15 _x20 _x23 _x27)
  have h9 : ¬ p 4 6 := fun t => c2482 h h4 h6 _x27 h8 _x15 t
  have h10 : ¬ p 0 7 := fun t => c822 h t h3 h6 _x23 _x15 h8
  have h11 : ¬ p 1 7 := fun t => c830 h h5 h3 t h8 _x15 _x23
  have h12 : ¬ p 0 4 := fun t => c826 h t h3 h6 _x27 h8 _x15
  exact c1351 h h10 h12 h9 h7 h0 h11
theorem c6716 (_x8 : ¬ p 1 2) (_x2 : ¬ p 0 2) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 1 3 := fun t => c6713 h t _x2 _x22 _x17 _x15 _x20 _x23 _x27
  have h2 : p 0 1 := Classical.byContradiction (fun t => c379 h _x2 t h1 _x20 h0 _x17)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c409 h t _x2 _x8 h1 _x20 h0)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c6715 h t _x8 _x2 _x22 _x17 _x15 _x20 _x23 _x27)
  have h6 : ¬ p 4 6 := fun t => c1990 h h4 h5 _x22 _x27 _x23 t
  have h7 : ¬ p 1 4 := fun t => c1196 h h5 h2 t _x23 _x27 _x22
  have h8 : ¬ p 1 5 := fun t => c1412 h h4 h5 _x22 _x27 t h3
  have h9 : p 2 5 := Classical.byContradiction (fun t => c2111 h h7 h1 _x20 t _x17 h6)
  have h10 : p 0 4 := Classical.byContradiction (fun t => c727 h t _x2 _x8 h8 h0 h6)
  exact c1716 h h10 h5 _x22 _x27 h9 _x15
theorem c6717 (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 1 3 := fun t => c6713 h t _x2 _x22 _x17 _x15 _x20 _x23 _x27
  have h2 : p 0 1 := Classical.byContradiction (fun t => c379 h _x2 t h1 _x20 h0 _x17)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c6716 h t _x2 _x22 _x17 _x15 _x20 _x23 _x27)
  have h4 : ¬ p 0 7 := fun t => c794 h t h2 h3 _x15 _x23 _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 1 4 := fun t => c1196 h _x3 h2 t _x23 _x27 _x22
  have h7 : ¬ p 2 5 := fun t => c488 h _x3 h2 h3 t _x27 _x22
  have h8 : ¬ p 4 7 := fun t => c248 h _x3 h2 h3 _x15 t _x22
  have h9 : p 2 3 := Classical.byContradiction (fun t => c301 h h4 _x2 t h1 h6 h8)
  have h10 : p 0 4 := Classical.byContradiction (fun t => c81 h t _x2 h7 _x20 h1 h6)
  have h11 : p 4 6 := Classical.byContradiction (fun t => c2111 h h6 h1 _x20 h7 _x17 t)
  exact c216 h h10 _x3 h9 h3 h5 h11
theorem c6718 (_x2 : ¬ p 0 2) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 1 3 := fun t => c6713 h t _x2 _x22 _x17 _x15 _x20 _x23 _x27
  have h2 : p 0 1 := Classical.byContradiction (fun t => c379 h _x2 t h1 _x20 h0 _x17)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c6716 h t _x2 _x22 _x17 _x15 _x20 _x23 _x27)
  have h4 : ¬ p 0 7 := fun t => c794 h t h2 h3 _x15 _x23 _x27
  have h5 : ¬ p 0 3 := fun t => c6717 h t _x2 _x22 _x17 _x15 _x20 _x23 _x27
  have h6 : p 1 5 := Classical.byContradiction (fun t => c443 h h5 _x2 _x17 h0 t h1)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c1853 h h4 h5 _x20 h0 _x17 t)
  have h8 : ¬ p 3 4 := fun t => c2176 h h6 h3 _x15 t _x22 _x27
  have h9 : ¬ p 0 4 := fun t => c804 h t h2 h3 h7 _x27 _x23
  exact c1557 h h9 _x2 _x17 h0 _x20 h8
theorem c6719 (_x8 : p 1 2) (_x10 : ¬ p 1 4) (_x21 : ¬ p 3 6) (_x18 : p 2 7) (_x13 : ¬ p 1 7) (_x1 : p 0 1) (_x3 : ¬ p 0 3) (_x15 : p 2 4) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 0 7 := fun t => c794 h t _x1 _x8 _x15 _x23 _x27
  have h2 : ¬ p 4 6 := fun t => c2446 h h0 _x8 _x18 _x27 _x23 t
  exact c1333 h h1 _x3 _x21 h2 _x10 _x13
theorem c6720 (_x1 : p 0 1) (_x9 : ¬ p 1 3) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c6718 h t _x22 _x17 _x15 _x20 _x23 _x27)
  have h1 : ¬ p 0 3 := fun t => c5541 h t h0
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 1 7 := fun t => c840 h h0 _x1 t _x27 _x23 _x15
  have h5 : p 2 7 := Classical.byContradiction (fun t => c2381 h h4 _x9 _x20 h3 _x17 t)
  have h6 : ¬ p 3 6 := fun t => c616 h h0 _x1 h2 t _x22 h5
  have h7 : ¬ p 1 4 := fun t => c812 h h0 _x1 t _x23 _x27 h5
  have h8 : ¬ p 1 2 := fun t => c6719 h t h7 h6 h5 h4 _x1 h1 _x15 _x23 _x27
  have h9 : p 0 5 := Classical.byContradiction (fun t => c447 h t h1 _x9 h8 _x17 h3)
  have h10 : p 3 4 := Classical.byContradiction (fun t => c2085 h h7 h8 _x17 h3 _x20 t)
  exact c1648 h h9 h0 _x15 h10 _x22 _x27
theorem c6721 (_x18 : p 2 7) (_x8 : p 1 2) (_x1 : ¬ p 0 1) (_x9 : ¬ p 1 3) (_x2 : p 0 2) (_x22 : p 3 7) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 4 6 := fun t => c2446 h h1 _x8 _x18 _x27 _x23 t
  have h4 : p 0 4 := Classical.byContradiction (fun t => c1063 h t _x1 _x9 _x20 h2 h3)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c1079 h h0 _x1 t h3 h2 _x20)
  have h6 : ¬ p 1 7 := fun t => c852 h h4 _x2 _x8 t _x27 _x23
  have h7 : ¬ p 0 5 := fun t => c880 h t h4 h5 _x8 _x18 _x27
  have h8 : ¬ p 3 6 := fun t => c2328 h h1 h5 _x15 _x18 _x22 t
  have h9 : ¬ p 0 7 := fun t => c842 h t _x2 _x8 h5 _x23 _x27
  exact c1423 h h9 h7 h2 h8 _x9 h6
theorem c6722 (_x9 : ¬ p 1 3) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c6718 h t _x22 _x17 _x15 _x20 _x23 _x27)
  have h1 : ¬ p 0 3 := fun t => c5541 h t h0
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 0 1 := fun t => c6720 h t _x9 _x22 _x17 _x15 _x20 _x23 _x27
  have h5 : p 1 2 := Classical.byContradiction (fun t => c371 h h1 h4 t _x17 h3 _x20)
  have h6 : ¬ p 2 7 := fun t => c6721 h t h5 h4 _x9 h0 _x22 _x15 _x20 _x23 _x27
  have h7 : p 1 7 := Classical.byContradiction (fun t => c2381 h t _x9 _x20 h3 _x17 h6)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1853 h t h1 _x20 h3 _x17 h6)
  have h9 : ¬ p 0 5 := fun t => c912 h h8 t _x23 _x15 h5 h7
  have h10 : ¬ p 4 6 := fun t => c942 h h8 h0 _x15 t h2 h7
  have h11 : ¬ p 1 4 := fun t => c842 h h8 h0 h5 t _x23 _x27
  exact c1107 h h9 h1 _x9 h11 h10 h3
theorem c6723 (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 0 2 := Classical.byContradiction (fun t => c6718 h t _x22 _x17 _x15 _x20 _x23 _x27)
  have h3 : ¬ p 0 3 := fun t => c5541 h t h2
  have h4 : p 1 3 := Classical.byContradiction (fun t => c6722 h t _x22 _x17 _x15 _x20 _x23 _x27)
  have h5 : ¬ p 4 7 := fun t => c5619 h t _x22 h4 h1 h2
  have h6 : ¬ p 1 2 := fun t => c2180 h h4 t _x15 _x23 _x27 _x22
  have h7 : ¬ p 4 6 := fun t => c2518 h h0 h4 _x22 _x27 _x23 t
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1973 h t h3 _x20 h1 h7 h5)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c371 h h3 t h6 _x17 h1 _x20)
  have h10 : ¬ p 3 4 := fun t => c1178 h h8 h9 h4 t _x23 _x27
  have h11 : ¬ p 1 4 := fun t => c310 h h8 h2 _x15 t h4 _x22
  exact c2085 h h11 h6 _x17 h1 _x20 h10
theorem c6724 (_x1 : p 0 1) (_x2 : p 0 2) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : ¬ p 3 7 := fun t => c6723 h t _x17 _x15 _x20 _x23 _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 1 7 := fun t => c840 h _x2 _x1 t _x27 _x23 _x15
  have h5 : p 1 2 := Classical.byContradiction (fun t => c2365 h h4 t _x17 h3 _x20 h1)
  have h6 : ¬ p 0 7 := fun t => c794 h t _x1 h5 _x15 _x23 _x27
  have h7 : p 2 7 := Classical.byContradiction (fun t => c1853 h h6 h0 _x20 h3 _x17 t)
  have h8 : ¬ p 1 4 := fun t => c812 h _x2 _x1 t _x23 _x27 h7
  have h9 : ¬ p 4 6 := fun t => c2446 h h2 h5 h7 _x27 _x23 t
  exact c2533 h h4 h8 h9 h3 _x20 h1
theorem c6725 (_x24 : p 4 6) (_x8 : p 1 2) (_x2 : p 0 2) (_x22 : ¬ p 3 7) (_x17 : ¬ p 2 6) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 2 7 := fun t => c2446 h h1 _x8 t _x27 _x23 _x24
  have h4 : ¬ p 0 5 := fun t => c730 h t _x2 _x8 h1 _x24 _x23
  exact c1865 h h4 h0 _x22 h3 _x17 h2
theorem c6726 (_x2 : p 0 2) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c6723 h t _x17 _x15 _x20 _x23 _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h4 : ¬ p 0 1 := fun t => c6724 h t _x2 _x17 _x15 _x20 _x23 _x27
  have h5 : p 1 2 := Classical.byContradiction (fun t => c371 h h3 h4 t _x17 h2 _x20)
  have h6 : ¬ p 4 6 := fun t => c6725 h t h5 _x2 h0 _x17 _x23 _x27
  have h7 : p 1 4 := Classical.byContradiction (fun t => c1079 h h3 h4 t h6 h2 _x20)
  have h8 : ¬ p 0 7 := fun t => c842 h t _x2 h5 h7 _x23 _x27
  have h9 : p 2 7 := Classical.byContradiction (fun t => c1853 h h8 h3 _x20 h2 _x17 t)
  have h10 : p 0 4 := Classical.byContradiction (fun t => c2005 h h8 t h6 h2 _x20 h0)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c1973 h h8 h3 _x20 h2 h6 t)
  have h12 : ¬ p 1 7 := fun t => c852 h h10 _x2 h5 t _x27 _x23
  have h13 : ¬ p 0 6 := fun t => c972 h t h10 h11 h9 h5 h1
  exact c1385 h h13 h4 h12 h0 _x20 h2
theorem c6727 (_x10 : p 1 4) (_x8 : p 1 2) (_x9 : p 1 3) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1837 h t _x2 _x17 h0 _x20 _x22)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 0 6 := fun t => c1502 h h1 t h2 _x10 _x23 _x27
  have h4 : p 2 7 := Classical.byContradiction (fun t => c1841 h h3 _x2 t _x22 _x20 h0)
  have h5 : ¬ p 4 6 := fun t => c2446 h h2 _x8 h4 _x27 _x23 t
  have h6 : ¬ p 0 5 := fun t => c910 h h1 t _x23 _x10 _x8 h4
  have h7 : ¬ p 3 4 := fun t => c2208 h _x9 _x8 h4 _x27 _x23 t
  exact c1553 h h6 _x2 _x17 h5 h7 _x20
theorem c6728 (_x3 : ¬ p 0 3) (_x8 : p 1 2) (_x1 : ¬ p 0 1) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c6723 h t _x17 _x15 _x20 _x23 _x27
  have h1 : ¬ p 0 2 := fun t => c6726 h t _x17 _x15 _x20 _x23 _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c379 h h1 _x1 t _x20 h2 _x17)
  have h4 : ¬ p 1 4 := fun t => c6727 h t _x8 h3 h1 h0 _x17 _x20 _x23 _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c1079 h _x3 _x1 h4 t h2 _x20)
  have h7 : ¬ p 2 7 := fun t => c2446 h h5 _x8 t _x27 _x23 h6
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1841 h t h1 h7 h0 _x20 h2)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1865 h t _x3 h0 h7 _x17 h2)
  exact c792 h h8 h9 _x23 _x15 _x8 h5
theorem c6729 (_x8 : p 1 2) (_x1 : ¬ p 0 1) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 0 2 := fun t => c6726 h t _x17 _x15 _x20 _x23 _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c379 h h1 _x1 t _x20 h0 _x17)
  have h3 : ¬ p 3 7 := fun t => c6723 h t _x17 _x15 _x20 _x23 _x27
  have h4 : p 0 7 := Classical.byContradiction (fun t => c1837 h t h1 _x17 h0 _x20 h3)
  have h5 : ¬ p 1 4 := fun t => c6727 h t _x8 h2 h1 h3 _x17 _x20 _x23 _x27
  have h6 : p 0 3 := Classical.byContradiction (fun t => c6728 h t _x8 _x1 _x17 _x15 _x20 _x23 _x27)
  have h7 : ¬ p 0 5 := fun t => c86 h t h6 h2 _x8 _x15 _x23
  have h8 : ¬ p 4 7 := fun t => c326 h h4 h6 h2 _x8 _x15 t
  exact c1197 h h7 _x1 h5 h8 h3 _x20
theorem c6730 (_x1 : ¬ p 0 1) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 3 7 := fun t => c6723 h t _x17 _x15 _x20 _x23 _x27
  have h2 : ¬ p 0 2 := fun t => c6726 h t _x17 _x15 _x20 _x23 _x27
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1837 h t h2 _x17 h0 _x20 h1)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c379 h h2 _x1 t _x20 h0 _x17)
  have h6 : ¬ p 1 2 := fun t => c6729 h t _x1 _x17 _x15 _x20 _x23 _x27
  have h7 : p 0 3 := Classical.byContradiction (fun t => c371 h t _x1 h6 _x17 h0 _x20)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c2365 h t h6 _x17 h0 _x20 h1)
  have h9 : ¬ p 2 3 := fun t => c1682 h h3 h7 t _x15 _x23 _x27
  have h10 : ¬ p 1 4 := fun t => c1226 h h3 h7 h5 t _x23 _x27
  have h11 : ¬ p 0 4 := fun t => c1236 h t h7 h5 h8 _x27 _x23
  have h12 : p 4 6 := Classical.byContradiction (fun t => c2047 h h10 h6 h9 _x20 h0 t)
  have h13 : p 3 4 := Classical.byContradiction (fun t => c2085 h h10 h6 _x17 h0 _x20 t)
  have h14 : p 1 5 := Classical.byContradiction (fun t => c755 h h11 h2 _x17 h0 t h10)
  have h15 : p 0 5 := Classical.byContradiction (fun t => c759 h t h11 h10 h6 _x17 h0)
  exact c1124 h h15 h7 h13 h12 h4 h14
theorem c6731 (_x10 : ¬ p 1 4) (_x13 : p 1 7) (_x8 : ¬ p 1 2) (_x1 : p 0 1) (_x7 : p 0 7) (_x2 : ¬ p 0 2) (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 4 6 := fun t => c1450 h _x7 _x1 h0 t _x23 _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 3 4 := Classical.byContradiction (fun t => c2085 h _x10 _x8 _x17 h2 _x20 t)
  have h4 : ¬ p 1 3 := fun t => c1178 h _x7 _x1 t h3 _x23 _x27
  have h5 : ¬ p 0 3 := fun t => c1224 h t _x1 _x13 _x27 _x23 h3
  exact c203 h h5 _x2 _x17 h1 _x10 h4
theorem c6732 (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 3 7 := fun t => c6723 h t _x17 _x15 _x20 _x23 _x27
  have h3 : ¬ p 0 2 := fun t => c6726 h t _x17 _x15 _x20 _x23 _x27
  have h4 : p 0 7 := Classical.byContradiction (fun t => c1837 h t h3 _x17 h1 _x20 h2)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c6730 h t _x17 _x15 _x20 _x23 _x27)
  have h6 : ¬ p 4 6 := fun t => c1450 h h4 h5 h0 t _x23 _x27
  have h7 : ¬ p 1 2 := fun t => c794 h h4 h5 t _x15 _x23 _x27
  have h8 : p 1 7 := Classical.byContradiction (fun t => c2365 h t h7 _x17 h1 _x20 h2)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c6731 h t h8 h7 h5 h4 h3 _x17 _x20 _x23 _x27)
  have h10 : ¬ p 2 5 := fun t => c806 h h4 h5 h9 _x15 t _x27
  have h11 : ¬ p 0 6 := fun t => c1502 h h4 t h0 h9 _x23 _x27
  have h12 : p 3 4 := Classical.byContradiction (fun t => c1537 h h11 h3 h10 _x20 t h6)
  have h13 : p 1 3 := Classical.byContradiction (fun t => c409 h h11 h3 h7 t _x20 h1)
  exact c1178 h h4 h5 h13 h12 _x23 _x27
theorem c6733 (_x18 : ¬ p 2 7) (_x7 : ¬ p 0 7) (_x5 : ¬ p 0 5) (_x1 : p 0 1) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c1841 h t _x2 _x18 _x22 _x20 _x26)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c1843 h _x5 _x2 _x18 _x22 t _x26)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c557 h _x5 _x2 _x18 _x13 t _x20)
  have h3 : ¬ p 1 5 := fun t => c702 h h0 _x1 t _x23 _x15 _x17
  have h4 : ¬ p 3 4 := fun t => c138 h h0 _x1 h2 t _x15 _x17
  have h5 : ¬ p 0 4 := fun t => c142 h t _x1 h2 h1 _x17 _x15
  exact c1273 h _x7 h5 h4 _x20 h3 _x13
theorem c6734 (_x1 : p 0 1) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c6732 h t _x15 _x20 _x23 _x27)
  have h2 : ¬ p 1 7 := fun t => c2486 h t h0 h1 _x15 _x23 _x27
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 0 5 := fun t => c710 h t _x1 h0 h1 _x15 _x23
  have h5 : p 1 2 := Classical.byContradiction (fun t => c537 h h4 _x2 t h2 _x22 _x20)
  have h6 : ¬ p 0 7 := fun t => c794 h t _x1 h5 _x15 _x23 _x27
  have h7 : p 2 7 := Classical.byContradiction (fun t => c6733 h t h6 h4 _x1 _x2 _x22 h2 h1 _x15 _x20 _x23 h3)
  have h8 : ¬ p 1 4 := fun t => c2456 h h0 t _x23 _x27 h7 h1
  have h9 : ¬ p 4 6 := fun t => c2446 h h0 h5 h7 _x27 _x23 t
  exact c2533 h h2 h8 h9 h3 _x20 _x22
theorem c6735 (_x8 : p 1 2) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c6732 h t _x15 _x20 _x23 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 1 7 := fun t => c2486 h t h2 h0 _x15 _x23 _x27
  have h4 : ¬ p 0 1 := fun t => c6734 h t _x2 _x22 _x15 _x20 _x23 _x27
  have h5 : p 0 6 := Classical.byContradiction (fun t => c1385 h t h4 h3 _x22 _x20 h1)
  have h6 : ¬ p 0 7 := fun t => c1958 h t h5 h0 _x15 _x23 _x27
  have h7 : p 2 5 := Classical.byContradiction (fun t => c523 h _x2 h4 h3 _x22 _x20 t)
  have h8 : ¬ p 0 5 := fun t => c792 h h5 t _x23 _x15 _x8 h2
  have h9 : ¬ p 0 4 := fun t => c776 h h5 t _x23 h7 _x8 h2
  have h10 : p 3 6 := Classical.byContradiction (fun t => c1387 h h8 h4 h3 _x22 t h1)
  have h11 : p 4 6 := Classical.byContradiction (fun t => c2005 h h6 h9 t h1 _x20 _x22)
  have h12 : ¬ p 1 3 := fun t => c2072 h t _x8 h7 _x23 h11 h10
  have h13 : ¬ p 2 7 := fun t => c2446 h h2 _x8 t _x27 _x23 h11
  exact c557 h h8 _x2 h13 h3 h12 _x20
theorem c6736 (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c6732 h t _x15 _x20 _x23 _x27)
  have h2 : ¬ p 1 7 := fun t => c2486 h t h0 h1 _x15 _x23 _x27
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 0 1 := fun t => c6734 h t _x2 _x22 _x15 _x20 _x23 _x27
  have h5 : p 0 6 := Classical.byContradiction (fun t => c1385 h t h4 h2 _x22 _x20 h3)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c523 h _x2 h4 h2 _x22 _x20 t)
  have h7 : ¬ p 0 7 := fun t => c1958 h t h5 h1 _x15 _x23 _x27
  have h8 : ¬ p 1 2 := fun t => c6735 h t _x2 _x22 _x15 _x20 _x23 _x27
  have h9 : p 0 5 := Classical.byContradiction (fun t => c537 h t _x2 h8 h2 _x22 _x20)
  have h10 : ¬ p 4 7 := fun t => c1956 h h5 h9 _x27 t _x15 h1
  have h11 : ¬ p 1 4 := fun t => c788 h h5 h9 h6 _x15 t h0
  have h12 : p 0 3 := Classical.byContradiction (fun t => c295 h t _x2 h8 h11 h10 _x22)
  have h13 : p 3 4 := Classical.byContradiction (fun t => c293 h h7 _x2 h8 h11 t _x22)
  exact c1578 h h5 h12 h13 _x23 h6 h1
theorem c6737 (_x8 : ¬ p 1 2) (_x11 : ¬ p 1 5) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x1 : ¬ p 0 1) (_x2 : p 0 2) (_x22 : ¬ p 3 7) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 2 5 := Classical.byContradiction (fun t => c485 h _x7 _x1 _x8 t _x20 _x22)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c581 h _x7 h0 _x20 _x11 _x8 t)
  have h5 : ¬ p 1 4 := fun t => c746 h _x6 _x2 h3 _x23 t h1
  have h6 : ¬ p 4 6 := fun t => c1918 h _x6 _x2 h4 _x27 _x23 t
  exact c1079 h h0 _x1 h5 h6 h2 _x20
theorem c6738 (_x16 : p 2 5) (_x5 : ¬ p 0 5) (_x21 : p 3 6) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x2 : p 0 2) (_x13 : ¬ p 1 7) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x12 : p 1 6) : False := by
  have h0 : ¬ p 1 4 := fun t => c746 h _x6 _x2 _x16 _x23 t _x12
  have h1 : ¬ p 3 4 := fun t => c1542 h _x6 _x2 _x16 _x23 t _x21
  exact c1291 h _x7 _x5 _x20 h1 h0 _x13
theorem c6739 (_x1 : ¬ p 0 1) (_x22 : ¬ p 3 7) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c6736 h t _x22 _x15 _x20 _x23 _x27)
  have h1 : ¬ p 0 3 := fun t => c5541 h t h0
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c6732 h t _x15 _x20 _x23 _x27)
  have h4 : ¬ p 1 7 := fun t => c2486 h t h2 h3 _x15 _x23 _x27
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 0 6 := Classical.byContradiction (fun t => c1385 h t _x1 h4 _x22 _x20 h5)
  have h7 : ¬ p 0 7 := fun t => c1958 h t h6 h3 _x15 _x23 _x27
  have h8 : ¬ p 1 5 := fun t => c738 h h6 h0 _x15 _x23 t h2
  have h9 : p 3 6 := Classical.byContradiction (fun t => c1405 h h7 h1 t h5 h8 h4)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c6737 h t h8 h7 h6 _x1 h0 _x22 _x20 _x23 _x27)
  have h11 : ¬ p 0 5 := fun t => c792 h h6 t _x23 _x15 h10 h2
  have h12 : ¬ p 2 5 := fun t => c6738 h t h11 h9 h7 h6 h0 h4 _x20 _x23 h2
  have h13 : p 2 3 := Classical.byContradiction (fun t => c577 h h7 h1 t h12 h8 h4)
  have h14 : p 2 7 := Classical.byContradiction (fun t => c507 h h1 _x1 h8 h12 t _x22)
  have h15 : ¬ p 4 6 := fun t => c2578 h h14 h13 h9 t _x23 _x27
  have h16 : ¬ p 1 4 := fun t => c2456 h h2 t _x23 _x27 h14 h3
  exact c2533 h h4 h16 h15 h5 _x20 _x22
theorem c6740 (_x6 : p 0 6) (_x8 : p 1 2) (_x22 : ¬ p 3 7) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c6739 h t _x22 _x15 _x20 _x23 _x27)
  have h1 : ¬ p 0 7 := fun t => c794 h t h0 _x8 _x15 _x23 _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c6732 h t _x15 _x20 _x23 _x27)
  have h4 : ¬ p 0 5 := fun t => c710 h t h0 h2 h3 _x15 _x23
  have h5 : p 0 2 := Classical.byContradiction (fun t => c6736 h t _x22 _x15 _x20 _x23 _x27)
  have h6 : ¬ p 0 3 := fun t => c5541 h t h5
  have h7 : ¬ p 1 7 := fun t => c2486 h t h2 h3 _x15 _x23 _x27
  have h8 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h9 : ¬ p 1 5 := fun t => c702 h _x6 h0 t _x23 _x15 h3
  have h10 : p 3 6 := Classical.byContradiction (fun t => c1405 h h1 h6 t h8 h9 h7)
  have h11 : ¬ p 3 4 := fun t => c126 h _x6 h0 _x8 _x15 t h10
  have h12 : ¬ p 2 5 := fun t => c6738 h t h4 h10 h1 _x6 h5 h7 _x20 _x23 h2
  have h13 : p 1 4 := Classical.byContradiction (fun t => c1287 h h1 h4 h9 t h11 _x22)
  have h14 : p 2 3 := Classical.byContradiction (fun t => c577 h h1 h6 t h12 h9 h7)
  exact c146 h _x6 h0 h13 _x15 h14 h10
theorem c6741 (_x8 : p 1 2) (_x22 : ¬ p 3 7) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c6732 h t _x15 _x20 _x23 _x27)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c6739 h t _x22 _x15 _x20 _x23 _x27)
  have h3 : ¬ p 0 5 := fun t => c710 h t h2 h0 h1 _x15 _x23
  have h4 : p 0 2 := Classical.byContradiction (fun t => c6736 h t _x22 _x15 _x20 _x23 _x27)
  have h5 : ¬ p 0 3 := fun t => c5541 h t h4
  have h6 : ¬ p 1 7 := fun t => c2486 h t h0 h1 _x15 _x23 _x27
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : ¬ p 0 7 := fun t => c794 h t h2 _x8 _x15 _x23 _x27
  have h9 : ¬ p 0 6 := fun t => c6740 h t _x8 _x22 _x15 _x20 _x23 _x27
  have h10 : p 1 3 := Classical.byContradiction (fun t => c1439 h h8 h9 h7 _x20 t h6)
  have h11 : p 1 5 := Classical.byContradiction (fun t => c1407 h h9 h5 _x22 h6 t h7)
  have h12 : ¬ p 3 6 := fun t => c2118 h h11 h10 t h1 _x15 _x23
  have h13 : ¬ p 4 6 := fun t => c704 h h4 h2 h11 _x23 t h1
  have h14 : ¬ p 4 7 := fun t => c828 h h4 h2 h11 _x27 t _x15
  exact c2013 h h8 h3 _x20 h12 h13 h14
theorem c6742 (_x22 : ¬ p 3 7) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c6732 h t _x15 _x20 _x23 _x27)
  have h2 : ¬ p 1 7 := fun t => c2486 h t h0 h1 _x15 _x23 _x27
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 0 2 := Classical.byContradiction (fun t => c6736 h t _x22 _x15 _x20 _x23 _x27)
  have h5 : ¬ p 0 3 := fun t => c5541 h t h4
  have h6 : p 0 1 := Classical.byContradiction (fun t => c6739 h t _x22 _x15 _x20 _x23 _x27)
  have h7 : ¬ p 0 5 := fun t => c710 h t h6 h0 h1 _x15 _x23
  have h8 : ¬ p 1 2 := fun t => c6741 h t _x22 _x15 _x20 _x23 _x27
  have h9 : p 2 5 := Classical.byContradiction (fun t => c585 h h7 h5 _x22 h2 h8 t)
  have h10 : ¬ p 4 6 := fun t => c716 h h4 h6 h0 t _x23 h9
  have h11 : ¬ p 0 4 := fun t => c712 h t h6 h0 h1 h9 _x23
  have h12 : ¬ p 0 7 := fun t => c994 h t h6 h0 h1 h9 _x27
  exact c2005 h h12 h11 h10 h3 _x20 _x22
theorem c6743 (_x7 : ¬ p 0 7) (_x8 : ¬ p 1 2) (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x21 : ¬ p 3 6) (_x22 : p 3 7) (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 2 5 := Classical.byContradiction (fun t => c583 h _x7 _x3 _x20 t _x8 _x13)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c1423 h _x7 _x5 h1 _x21 t _x13)
  exact c2396 h h0 h3 _x22 _x27 h2 _x17
theorem c6744 (_x8 : ¬ p 1 2) (_x1 : p 0 1) (_x2 : p 0 2) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c6732 h t _x15 _x20 _x23 _x27)
  have h2 : ¬ p 0 5 := fun t => c710 h t _x1 h0 h1 _x15 _x23
  have h3 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h4 : p 3 7 := Classical.byContradiction (fun t => c6742 h t _x15 _x20 _x23 _x27)
  have h5 : ¬ p 3 6 := fun t => c2600 h h1 _x15 _x23 _x27 h4 t
  have h6 : ¬ p 1 7 := fun t => c2486 h t h0 h1 _x15 _x23 _x27
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : p 0 7 := Classical.byContradiction (fun t => c6743 h t _x8 h2 h3 h5 h4 h6 h1 _x20 _x27)
  have h9 : ¬ p 1 3 := fun t => c634 h h8 _x2 h1 h0 t h4
  have h10 : ¬ p 2 5 := fun t => c994 h h8 _x1 h0 h1 t _x27
  have h11 : ¬ p 0 6 := fun t => c1958 h h8 t h1 _x15 _x23 _x27
  exact c445 h h11 h3 h9 _x8 h10 h7
theorem c6745 (_x1 : p 0 1) (_x2 : p 0 2) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c6732 h t _x15 _x20 _x23 _x27)
  have h1 : p 3 7 := Classical.byContradiction (fun t => c6742 h t _x15 _x20 _x23 _x27)
  have h2 : ¬ p 3 6 := fun t => c2600 h h0 _x15 _x23 _x27 h1 t
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 1 7 := fun t => c2486 h t h3 h0 _x15 _x23 _x27
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 0 5 := fun t => c710 h t _x1 h3 h0 _x15 _x23
  have h7 : p 1 2 := Classical.byContradiction (fun t => c6744 h t _x1 _x2 _x15 _x20 _x23 _x27)
  have h8 : ¬ p 0 7 := fun t => c794 h t _x1 h7 _x15 _x23 _x27
  have h9 : ¬ p 1 3 := fun t => c2180 h t h7 _x15 _x23 _x27 h1
  exact c1423 h h8 h6 h5 h2 h9 h4
theorem c6746 (_x7 : ¬ p 0 7) (_x9 : ¬ p 1 3) (_x2 : p 0 2) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c6732 h t _x15 _x20 _x23 _x27)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c6742 h t _x15 _x20 _x23 _x27)
  have h3 : ¬ p 3 6 := fun t => c2600 h h1 _x15 _x23 _x27 h2 t
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 1 7 := fun t => c2486 h t h4 h1 _x15 _x23 _x27
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 1 5 := Classical.byContradiction (fun t => c1405 h _x7 h0 h3 h6 t h5)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1439 h _x7 t h6 _x20 _x9 h5)
  exact c738 h h8 _x2 _x15 _x23 h7 h4
theorem c6747 (_x8 : p 1 2) (_x2 : p 0 2) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c6745 h t _x2 _x15 _x20 _x23 _x27
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c6732 h t _x15 _x20 _x23 _x27)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c6742 h t _x15 _x20 _x23 _x27)
  have h4 : ¬ p 3 6 := fun t => c2600 h h2 _x15 _x23 _x27 h3 t
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 1 7 := fun t => c2486 h t h5 h2 _x15 _x23 _x27
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : ¬ p 1 3 := fun t => c2180 h t _x8 _x15 _x23 _x27 h3
  have h9 : ¬ p 2 7 := fun t => c6721 h t _x8 h0 h8 _x2 h3 _x15 _x20 _x23 _x27
  have h10 : p 2 5 := Classical.byContradiction (fun t => c2389 h h6 h8 h4 h7 t h9)
  have h11 : p 0 7 := Classical.byContradiction (fun t => c6746 h t h8 _x2 _x15 _x20 _x23 _x27)
  have h12 : ¬ p 4 6 := fun t => c1906 h h11 _x2 h2 t _x23 _x27
  have h13 : ¬ p 1 5 := fun t => c1018 h h11 _x2 h2 h5 t _x27
  have h14 : ¬ p 3 4 := fun t => c1662 h h11 _x2 h10 _x23 t h3
  exact c1091 h h1 h0 h13 h7 h12 h14
theorem c6748 (_x2 : p 0 2) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c6732 h t _x15 _x20 _x23 _x27)
  have h1 : p 3 7 := Classical.byContradiction (fun t => c6742 h t _x15 _x20 _x23 _x27)
  have h2 : ¬ p 3 6 := fun t => c2600 h h0 _x15 _x23 _x27 h1 t
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h6 : ¬ p 0 1 := fun t => c6745 h t _x2 _x15 _x20 _x23 _x27
  have h7 : ¬ p 1 2 := fun t => c6747 h t _x2 _x15 _x20 _x23 _x27
  have h8 : p 2 5 := Classical.byContradiction (fun t => c367 h h5 h6 h7 t h4 h2)
  have h9 : ¬ p 1 3 := fun t => c2396 h h3 t h1 _x27 h8 h0
  have h10 : p 0 7 := Classical.byContradiction (fun t => c6746 h t h9 _x2 _x15 _x20 _x23 _x27)
  have h11 : ¬ p 4 6 := fun t => c1906 h h10 _x2 h0 t _x23 _x27
  have h12 : ¬ p 1 5 := fun t => c1018 h h10 _x2 h0 h3 t _x27
  have h13 : ¬ p 3 4 := fun t => c1662 h h10 _x2 h8 _x23 t h1
  exact c1091 h h5 h6 h12 h4 h11 h13
theorem c6749 (_x6 : ¬ p 0 6) (_x8 : ¬ p 1 2) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c6748 h t _x15 _x20 _x23 _x27
  have h1 : p 3 7 := Classical.byContradiction (fun t => c6742 h t _x15 _x20 _x23 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c6732 h t _x15 _x20 _x23 _x27)
  have h4 : ¬ p 1 7 := fun t => c2486 h t h2 h3 _x15 _x23 _x27
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 1 3 := Classical.byContradiction (fun t => c409 h _x6 h0 _x8 t _x20 h5)
  have h7 : ¬ p 4 6 := fun t => c2518 h h2 h6 h1 _x27 _x23 t
  have h8 : ¬ p 4 7 := fun t => c2324 h h2 h6 h1 t _x15 h3
  exact c939 h _x6 h0 _x8 h4 h8 h7
theorem c6750 (_x9 : p 1 3) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x22 : p 3 7) (_x17 : p 2 6) (_x15 : p 2 4) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 4 6 := fun t => c2518 h h0 _x9 _x22 _x27 _x23 t
  have h3 : ¬ p 4 7 := fun t => c2324 h h0 _x9 _x22 t _x15 _x17
  have h4 : ¬ p 2 5 := fun t => c2396 h h0 _x9 _x22 _x27 t _x17
  exact c1901 h _x7 _x2 h4 h1 h2 h3
theorem c6751 (_x8 : ¬ p 1 2) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c6748 h t _x15 _x20 _x23 _x27
  have h1 : p 2 6 := Classical.byContradiction (fun t => c6732 h t _x15 _x20 _x23 _x27)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c6742 h t _x15 _x20 _x23 _x27)
  have h3 : ¬ p 3 6 := fun t => c2600 h h1 _x15 _x23 _x27 h2 t
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 1 7 := fun t => c2486 h t h4 h1 _x15 _x23 _x27
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 0 6 := Classical.byContradiction (fun t => c6749 h t _x8 _x15 _x20 _x23 _x27)
  have h8 : ¬ p 0 7 := fun t => c1958 h t h7 h1 _x15 _x23 _x27
  have h9 : ¬ p 1 3 := fun t => c6750 h t h8 h0 h2 h1 _x15 _x23 _x27
  have h10 : p 2 5 := Classical.byContradiction (fun t => c553 h h8 h0 t _x20 h9 h5)
  have h11 : p 0 5 := Classical.byContradiction (fun t => c411 h t h0 _x8 h9 h3 h6)
  have h12 : ¬ p 4 7 := fun t => c1956 h h7 h11 _x27 t _x15 h1
  have h13 : ¬ p 2 3 := fun t => c1884 h h7 h11 _x27 h2 t h1
  have h14 : ¬ p 1 4 := fun t => c788 h h7 h11 h10 _x15 t h4
  exact c301 h h8 h0 h13 h9 h14 h12
theorem c6752 (_x7 : ¬ p 0 7) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c6742 h t _x15 _x20 _x23 _x27)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c6751 h t _x15 _x20 _x23 _x27)
  have h2 : ¬ p 1 3 := fun t => c2180 h t h1 _x15 _x23 _x27 h0
  have h3 : p 2 6 := Classical.byContradiction (fun t => c6732 h t _x15 _x20 _x23 _x27)
  have h4 : ¬ p 3 6 := fun t => c2600 h h3 _x15 _x23 _x27 h0 t
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 1 7 := fun t => c2486 h t h5 h3 _x15 _x23 _x27
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1439 h _x7 t h7 _x20 h2 h6)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1423 h _x7 t h7 h4 h2 h6)
  exact c792 h h8 h9 _x23 _x15 h1 h5
theorem c6753 (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 2 6 := Classical.byContradiction (fun t => c6732 h t _x15 _x20 _x23 _x27)
  have h3 : ¬ p 1 7 := fun t => c2486 h t h0 h2 _x15 _x23 _x27
  have h4 : p 3 7 := Classical.byContradiction (fun t => c6742 h t _x15 _x20 _x23 _x27)
  have h5 : ¬ p 3 6 := fun t => c2600 h h2 _x15 _x23 _x27 h4 t
  have h6 : ¬ p 0 2 := fun t => c6748 h t _x15 _x20 _x23 _x27
  have h7 : p 1 2 := Classical.byContradiction (fun t => c6751 h t _x15 _x20 _x23 _x27)
  have h8 : ¬ p 1 3 := fun t => c2180 h t h7 _x15 _x23 _x27 h4
  have h9 : p 0 7 := Classical.byContradiction (fun t => c6752 h t _x15 _x20 _x23 _x27)
  have h10 : ¬ p 0 6 := fun t => c1958 h h9 t h2 _x15 _x23 _x27
  have h11 : ¬ p 0 1 := fun t => c794 h h9 t h7 _x15 _x23 _x27
  have h12 : p 2 7 := Classical.byContradiction (fun t => c639 h h10 h6 t h3 h8 h5)
  have h13 : ¬ p 1 4 := fun t => c2456 h h0 t _x23 _x27 h12 h2
  have h14 : ¬ p 4 6 := fun t => c2446 h h0 h7 h12 _x27 _x23 t
  have h15 : p 2 3 := Classical.byContradiction (fun t => c181 h h10 h6 t h8 h13 h14)
  have h16 : p 0 3 := Classical.byContradiction (fun t => c1079 h t h11 h13 h14 h1 _x20)
  exact c1682 h h9 h16 h15 _x15 _x23 _x27
theorem c6754 (_x2 : ¬ p 0 2) (_x22 : p 3 7) (_x21 : ¬ p 3 6) (_x13 : ¬ p 1 7) (_x8 : p 1 2) (_x6 : ¬ p 0 6) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 3 4 := Classical.byContradiction (fun t => c1525 h _x6 _x2 h0 t _x20 h2)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c639 h _x6 _x2 t _x13 _x9 _x21)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c189 h _x6 _x2 h0 t _x9 _x21)
  have h6 : ¬ p 1 5 := fun t => c2198 h t _x8 h4 _x22 h3 _x23
  have h7 : ¬ p 0 3 := fun t => c342 h _x7 t h3 h5 _x8 h4
  have h8 : ¬ p 2 6 := fun t => c2332 h h1 h5 h3 _x22 h4 t
  exact c443 h h7 _x2 h8 h2 h6 _x9
theorem c6755 (_x22 : p 3 7) (_x21 : ¬ p 3 6) (_x13 : ¬ p 1 7) (_x8 : p 1 2) (_x6 : ¬ p 0 6) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 0 2 := Classical.byContradiction (fun t => c6754 h t _x22 _x21 _x13 _x8 _x6 _x9 _x7 _x20 _x23 _x27)
  have h4 : ¬ p 0 3 := fun t => c5541 h t h3
  have h5 : ¬ p 1 4 := fun t => c842 h _x7 h3 _x8 t _x23 _x27
  have h6 : p 2 5 := Classical.byContradiction (fun t => c2123 h h5 _x9 _x21 h2 t h0)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c209 h _x6 h4 _x9 h5 h0 t)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c1141 h _x6 t h5 _x9 _x20 h2)
  have h9 : ¬ p 0 1 := fun t => c994 h _x7 t h1 h7 h6 _x27
  have h10 : ¬ p 4 6 := fun t => c1906 h _x7 h3 h7 t _x23 _x27
  have h11 : ¬ p 2 3 := fun t => c1644 h h8 h3 t _x22 _x27 _x23
  exact c133 h _x6 h9 _x9 h11 h0 h10
theorem c6756 (_x21 : ¬ p 3 6) (_x13 : ¬ p 1 7) (_x8 : p 1 2) (_x6 : ¬ p 0 6) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 3 7 := fun t => c6755 h t _x21 _x13 _x8 _x6 _x9 _x7 _x20 _x23 _x27
  have h4 : p 0 1 := Classical.byContradiction (fun t => c1385 h _x6 t _x13 h3 _x20 h2)
  have h5 : ¬ p 4 6 := fun t => c1450 h _x7 h4 h1 t _x23 _x27
  have h6 : p 2 7 := Classical.byContradiction (fun t => c2605 h t h0 h5 h2 _x20 h3)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c2533 h _x13 t h5 h2 _x20 h3)
  have h8 : ¬ p 0 5 := fun t => c910 h _x7 t _x23 h7 _x8 h6
  have h9 : ¬ p 0 2 := fun t => c812 h t h4 h7 _x23 _x27 h6
  exact c1533 h h8 h9 h0 h5 _x21 _x20
theorem c6757 (_x22 : ¬ p 3 7) (_x13 : ¬ p 1 7) (_x8 : p 1 2) (_x6 : ¬ p 0 6) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c6756 h t _x13 _x8 _x6 _x9 _x7 _x20 _x23 _x27)
  have h1 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 0 1 := Classical.byContradiction (fun t => c1385 h _x6 t _x13 _x22 _x20 h3)
  have h5 : ¬ p 4 6 := fun t => c1450 h _x7 h4 h2 t _x23 _x27
  have h6 : p 2 7 := Classical.byContradiction (fun t => c2605 h t h1 h5 h3 _x20 _x22)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c2533 h _x13 t h5 h3 _x20 _x22)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c2501 h _x13 _x9 _x20 h3 h5 t)
  have h9 : ¬ p 0 5 := fun t => c910 h _x7 t _x23 h7 _x8 h6
  have h10 : ¬ p 2 6 := fun t => c2456 h h2 h7 _x23 _x27 h6 t
  have h11 : ¬ p 3 4 := fun t => c2302 h h2 _x8 h6 h8 t h0
  exact c1627 h _x6 h9 _x20 h11 h1 h10
theorem c6758 (_x13 : ¬ p 1 7) (_x8 : p 1 2) (_x6 : ¬ p 0 6) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 3 6 := Classical.byContradiction (fun t => c6756 h t _x13 _x8 _x6 _x9 _x7 _x20 _x23 _x27)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c6757 h t _x13 _x8 _x6 _x9 _x7 _x20 _x23 _x27)
  have h5 : ¬ p 0 2 := fun t => c626 h _x7 t _x8 h1 h3 h4
  have h6 : ¬ p 2 5 := fun t => c2360 h h1 _x8 t _x27 h4 h3
  have h7 : ¬ p 1 4 := fun t => c2528 h h1 t _x23 _x27 h4 h3
  have h8 : p 3 4 := Classical.byContradiction (fun t => c1525 h _x6 h5 h0 t _x20 h2)
  have h9 : p 2 6 := Classical.byContradiction (fun t => c2115 h h7 _x9 _x20 h2 t h0)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c685 h _x6 t h7 h0 h6 h2)
  have h11 : p 0 4 := Classical.byContradiction (fun t => c81 h t h5 h6 _x20 _x9 h7)
  exact c130 h h11 h10 _x8 h9 h3 h8
theorem c6759 (_x2 : p 0 2) (_x8 : p 1 2) (_x6 : ¬ p 0 6) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c6758 h t _x8 _x6 _x9 _x7 _x20 _x23 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 1 4 := fun t => c842 h _x7 _x2 _x8 t _x23 _x27
  have h3 : ¬ p 0 4 := fun t => c852 h t _x2 _x8 h0 _x27 _x23
  exact c1141 h _x6 h3 h2 _x9 _x20 h1
theorem c6760 (_x8 : p 1 2) (_x6 : ¬ p 0 6) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 1 7 := Classical.byContradiction (fun t => c6758 h t _x8 _x6 _x9 _x7 _x20 _x23 _x27)
  have h4 : ¬ p 0 2 := fun t => c6759 h t _x8 _x6 _x9 _x7 _x20 _x23 _x27
  have h5 : p 3 4 := Classical.byContradiction (fun t => c1525 h _x6 h4 h0 t _x20 h2)
  have h6 : ¬ p 2 3 := fun t => c2162 h h3 _x8 t h5 _x23 _x27
  have h7 : p 0 4 := Classical.byContradiction (fun t => c1597 h _x6 t h0 h6 _x20 h2)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c421 h _x6 h4 h6 _x9 t h2)
  have h9 : ¬ p 2 5 := fun t => c896 h _x7 h7 _x23 t _x8 h3
  have h10 : ¬ p 4 6 := fun t => c1474 h _x7 h7 t h1 h8 _x27
  have h11 : ¬ p 0 3 := fun t => c1242 h _x7 t h5 _x23 h8 h3
  exact c1581 h _x6 h11 _x20 h9 h0 h10
theorem c6761 (_x6 : ¬ p 0 6) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 1 2 := fun t => c6760 h t _x6 _x9 _x7 _x20 _x23 _x27
  have h4 : p 4 6 := Classical.byContradiction (fun t => c2063 h _x9 h3 h0 t h2 _x20)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c409 h _x6 t h3 _x9 _x20 h2)
  have h6 : ¬ p 0 1 := fun t => c1450 h _x7 t h1 h4 _x23 _x27
  have h7 : ¬ p 2 6 := fun t => c1906 h _x7 h5 t h4 _x23 _x27
  have h8 : ¬ p 0 3 := fun t => c5541 h t h5
  exact c371 h h8 h6 h3 h7 h2 _x20
theorem c6762 (_x3 : ¬ p 0 3) (_x13 : ¬ p 1 7) (_x2 : ¬ p 0 2) (_x24 : p 4 6) (_x10 : ¬ p 1 4) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x15 : ¬ p 2 4) (_x20 : ¬ p 3 5) (_x12 : p 1 6) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c69 h t _x2 _x15 _x10 _x9 _x20)
  have h1 : p 4 7 := Classical.byContradiction (fun t => c315 h _x3 _x2 _x15 t _x13 _x9)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c71 h _x3 _x2 _x15 _x10 t _x20)
  exact c1486 h _x7 h0 h2 _x12 _x24 h1
theorem c6763 (_x24 : p 4 6) (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c6761 h t _x9 _x7 _x20 _x23 _x27)
  have h4 : ¬ p 1 4 := fun t => c1502 h _x7 h3 h2 t _x23 _x27
  have h5 : p 2 6 := Classical.byContradiction (fun t => c2115 h h4 _x9 _x20 h1 t h0)
  have h6 : ¬ p 0 1 := fun t => c1450 h _x7 t h2 _x24 _x23 _x27
  have h7 : ¬ p 0 2 := fun t => c1906 h _x7 t h5 _x24 _x23 _x27
  have h8 : p 0 5 := Classical.byContradiction (fun t => c69 h t h7 h0 h4 _x9 _x20)
  have h9 : ¬ p 1 7 := fun t => c1490 h _x7 h8 _x23 _x24 h2 t
  have h10 : ¬ p 2 7 := fun t => c1946 h _x7 h8 _x23 _x24 h5 t
  have h11 : p 0 3 := Classical.byContradiction (fun t => c6762 h t h9 h7 _x24 h4 _x9 _x7 h0 _x20 h2)
  have h12 : ¬ p 3 6 := fun t => c1978 h _x7 h11 t _x24 _x23 _x27
  have h13 : ¬ p 3 7 := fun t => c1990 h h3 h11 t _x27 _x23 _x24
  have h14 : ¬ p 2 3 := fun t => c1570 h h8 h11 t h5 _x24 _x23
  have h15 : ¬ p 0 4 := fun t => c4384 h h10 _x7 h9 h12 _x9 h1 _x27 h5 h0 t
  exact c281 h h15 h6 h9 h13 h14 h0
theorem c6764 (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 0 6 := Classical.byContradiction (fun t => c6761 h t _x9 _x7 _x20 _x23 _x27)
  have h4 : ¬ p 1 4 := fun t => c1502 h _x7 h3 h1 t _x23 _x27
  have h5 : p 2 6 := Classical.byContradiction (fun t => c2115 h h4 _x9 _x20 h2 t h0)
  have h6 : ¬ p 4 6 := fun t => c6763 h t _x9 _x7 _x20 _x23 _x27
  have h7 : p 1 2 := Classical.byContradiction (fun t => c2063 h _x9 t h0 h6 h2 _x20)
  have h8 : ¬ p 1 5 := fun t => c1050 h _x7 h3 h5 h7 t _x27
  have h9 : ¬ p 2 5 := fun t => c1046 h _x7 h3 h1 h7 t _x27
  have h10 : p 2 3 := Classical.byContradiction (fun t => c2091 h h8 _x9 t h0 h6 h2)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c2123 h h4 _x9 t h2 h9 h0)
  have h12 : ¬ p 3 7 := fun t => c662 h _x7 h3 h1 h7 h10 t
  have h13 : ¬ p 1 7 := fun t => c672 h _x7 h3 h11 h10 h7 t
  exact c2249 h h13 h4 h0 h9 _x20 h12
theorem c6765 (_x17 : p 2 6) (_x8 : p 1 2) (_x6 : p 0 6) (_x7 : p 0 7) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 2 5 := fun t => c1046 h _x7 _x6 h0 _x8 t _x27
  have h2 : ¬ p 1 4 := fun t => c1502 h _x7 _x6 h0 t _x23 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c6764 h t _x7 _x20 _x23 _x27)
  have h4 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h5 : ¬ p 3 7 := fun t => c666 h _x7 _x6 _x17 _x8 h3 t
  have h6 : ¬ p 1 5 := fun t => c1050 h _x7 _x6 _x17 _x8 t _x27
  have h7 : p 1 7 := Classical.byContradiction (fun t => c2249 h t h2 h4 h1 _x20 h5)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c2251 h h6 h2 h4 t h5 _x20)
  have h9 : ¬ p 2 3 := fun t => c668 h _x7 _x6 _x17 t h3 h7
  have h10 : ¬ p 0 4 := fun t => c1472 h _x6 t _x23 _x27 h7 h0
  have h11 : ¬ p 0 3 := fun t => c648 h _x6 t h3 h7 h8 _x17
  exact c99 h h10 h11 h9 h1 h6 h2
theorem c6766 (_x4 : ¬ p 0 4) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x16 : ¬ p 2 5) (_x10 : ¬ p 1 4) (_x7 : p 0 7) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c6764 h t _x7 _x20 _x23 _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c1583 h _x4 t _x20 _x16 _x17 _x24)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 0 1 := Classical.byContradiction (fun t => c695 h h3 t _x10 _x24 h1 _x16)
  have h5 : p 3 4 := Classical.byContradiction (fun t => c1557 h _x4 h3 _x17 h1 _x20 t)
  exact c1178 h _x7 h4 h0 h5 _x23 _x27
theorem c6767 (_x24 : ¬ p 4 6) (_x8 : p 1 2) (_x6 : p 0 6) (_x7 : p 0 7) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c6765 h t _x8 _x6 _x7 _x20 _x23 _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 2 5 := fun t => c1046 h _x7 _x6 h1 _x8 t _x27
  have h3 : ¬ p 1 4 := fun t => c1502 h _x7 _x6 h1 t _x23 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c6764 h t _x7 _x20 _x23 _x27)
  have h5 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 0 4 := Classical.byContradiction (fun t => c6766 h t _x24 h0 h2 h3 _x7 _x20 _x23 _x27)
  have h8 : ¬ p 1 7 := fun t => c1472 h _x6 h7 _x23 _x27 t h1
  have h9 : p 3 7 := Classical.byContradiction (fun t => c2533 h h8 h3 _x24 h6 _x20 t)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c2461 h h8 h3 _x24 h6 h2 t)
  have h11 : ¬ p 3 6 := fun t => c2000 h _x6 h7 _x23 _x27 h9 t
  have h12 : ¬ p 0 1 := fun t => c1188 h h7 t h4 h9 _x27 _x23
  have h13 : ¬ p 0 3 := fun t => c660 h _x6 t h9 h10 _x8 h1
  exact c147 h h13 h12 h3 h5 h0 h11
theorem c6768 (_x8 : p 1 2) (_x6 : p 0 6) (_x7 : p 0 7) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 1 4 := fun t => c1502 h _x7 _x6 h0 t _x23 _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c6764 h t _x7 _x20 _x23 _x27)
  have h3 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 2 6 := fun t => c6765 h t _x8 _x6 _x7 _x20 _x23 _x27
  have h6 : p 4 6 := Classical.byContradiction (fun t => c6767 h t _x8 _x6 _x7 _x20 _x23 _x27)
  have h7 : ¬ p 3 7 := fun t => c2518 h h0 h2 t _x27 _x23 h6
  have h8 : ¬ p 0 1 := fun t => c1450 h _x7 t h0 h6 _x23 _x27
  have h9 : ¬ p 2 7 := fun t => c2446 h h0 _x8 t _x27 _x23 h6
  have h10 : ¬ p 0 2 := fun t => c6725 h h6 _x8 t h7 h5 _x23 _x27
  have h11 : p 4 7 := Classical.byContradiction (fun t => c2607 h h5 h3 t h7 _x20 h4)
  have h12 : p 0 5 := Classical.byContradiction (fun t => c687 h t h8 h1 h3 h5 h4)
  have h13 : p 1 5 := Classical.byContradiction (fun t => c511 h h10 h8 t _x20 h7 h9)
  exact c1486 h _x7 h12 h13 h0 h6 h11
theorem c6769 (_x17 : ¬ p 2 6) (_x6 : p 0 6) (_x7 : p 0 7) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c6768 h t _x6 _x7 _x20 _x23 _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 1 4 := fun t => c1502 h _x7 _x6 h1 t _x23 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c6764 h t _x7 _x20 _x23 _x27)
  have h4 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 3 4 := Classical.byContradiction (fun t => c2085 h h2 h0 _x17 h5 _x20 t)
  have h7 : ¬ p 0 1 := fun t => c1178 h _x7 t h3 h6 _x23 _x27
  have h8 : ¬ p 0 5 := fun t => c1176 h _x6 t _x23 h6 h3 h1
  exact c687 h h8 h7 h2 h4 _x17 h5
theorem c6770 (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x6 : p 0 6) (_x7 : p 0 7) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c6769 h t _x6 _x7 _x20 _x23 _x27)
  have h1 : ¬ p 1 2 := fun t => c6768 h t _x6 _x7 _x20 _x23 _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 1 4 := fun t => c1502 h _x7 _x6 h2 t _x23 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c6764 h t _x7 _x20 _x23 _x27)
  have h5 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 3 4 := Classical.byContradiction (fun t => c5 h _x5 _x1 h1 h5 t _x20)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c675 h _x5 _x1 h1 h5 t h6)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c25 h _x5 _x1 h3 h5 t _x20)
  have h10 : ¬ p 3 6 := fun t => c2030 h _x7 _x6 t h7 _x23 _x27
  have h11 : ¬ p 3 7 := fun t => c2518 h h2 h4 t _x27 _x23 h8
  have h12 : ¬ p 2 7 := fun t => c664 h _x7 _x6 h2 h4 h9 t
  have h13 : ¬ p 1 5 := fun t => c2098 h t h4 h9 h0 h8 _x23
  exact c2371 h h13 h1 h12 h11 h10 h6
theorem c6771 (_x24 : p 4 6) (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x5 : p 0 5) (_x1 : ¬ p 0 1) (_x17 : p 2 6) (_x7 : p 0 7) (_x15 : ¬ p 2 4) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 0 2 := fun t => c1906 h _x7 t _x17 _x24 _x23 _x27
  have h2 : ¬ p 1 7 := fun t => c1490 h _x7 _x5 _x23 _x24 h0 t
  exact c283 h h1 _x1 h2 _x22 _x19 _x15
theorem c6772 (_x1 : ¬ p 0 1) (_x6 : p 0 6) (_x7 : p 0 7) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c6769 h t _x6 _x7 _x20 _x23 _x27)
  have h1 : ¬ p 1 2 := fun t => c6768 h t _x6 _x7 _x20 _x23 _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 1 4 := fun t => c1502 h _x7 _x6 h2 t _x23 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c6764 h t _x7 _x20 _x23 _x27)
  have h5 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 0 5 := Classical.byContradiction (fun t => c6770 h t _x1 _x6 _x7 _x20 _x23 _x27)
  have h8 : ¬ p 3 7 := fun t => c1428 h _x6 h7 _x27 t h4 h2
  have h9 : ¬ p 3 4 := fun t => c1176 h _x6 h7 _x23 t h4 h2
  have h10 : ¬ p 4 6 := fun t => c6771 h t h9 h8 h7 _x1 h0 _x7 h5 _x23 _x27
  have h11 : p 2 3 := Classical.byContradiction (fun t => c2047 h h3 h1 t _x20 h6 h10)
  have h12 : p 2 7 := Classical.byContradiction (fun t => c2605 h t h5 h10 h6 _x20 h8)
  exact c664 h _x7 _x6 h2 h4 h11 h12
theorem c6773 (_x6 : p 0 6) (_x7 : p 0 7) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c6764 h t _x7 _x20 _x23 _x27)
  have h1 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 1 4 := fun t => c1502 h _x7 _x6 h2 t _x23 _x27
  have h5 : ¬ p 1 2 := fun t => c6768 h t _x6 _x7 _x20 _x23 _x27
  have h6 : p 2 6 := Classical.byContradiction (fun t => c6769 h t _x6 _x7 _x20 _x23 _x27)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c6772 h t _x6 _x7 _x20 _x23 _x27)
  have h8 : ¬ p 4 6 := fun t => c1450 h _x7 h7 h2 t _x23 _x27
  have h9 : ¬ p 2 5 := fun t => c994 h _x7 h7 h2 h6 t _x27
  have h10 : p 2 3 := Classical.byContradiction (fun t => c2047 h h4 h5 t _x20 h3 h8)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c2067 h h4 h5 h9 _x20 t h8)
  have h12 : ¬ p 2 7 := fun t => c664 h _x7 _x6 h2 h0 h10 t
  have h13 : ¬ p 1 7 := fun t => c668 h _x7 _x6 h6 h10 h0 t
  have h14 : ¬ p 1 5 := fun t => c1434 h _x7 _x6 h11 h0 t _x27
  exact c2479 h h13 h14 h3 h8 h1 h12
theorem c6774 (_x1 : p 0 1) (_x17 : p 2 6) (_x7 : p 0 7) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c6773 h t _x7 _x20 _x23 _x27
  have h1 : p 1 3 := Classical.byContradiction (fun t => c6764 h t _x7 _x20 _x23 _x27)
  have h2 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 4 6 := fun t => c1450 h _x7 _x1 h3 t _x23 _x27
  have h6 : ¬ p 3 4 := fun t => c1178 h _x7 _x1 h1 t _x23 _x27
  have h7 : ¬ p 2 5 := fun t => c994 h _x7 _x1 h3 _x17 t _x27
  have h8 : p 0 2 := Classical.byContradiction (fun t => c1525 h h0 t h2 h6 _x20 h4)
  have h9 : p 0 3 := Classical.byContradiction (fun t => c1581 h h0 t _x20 h7 h2 h5)
  exact c5541 h h9 h8
theorem c6775 (_x16 : ¬ p 2 5) (_x24 : ¬ p 4 6) (_x1 : ¬ p 0 1) (_x7 : p 0 7) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c6773 h t _x7 _x20 _x23 _x27
  have h1 : p 1 3 := Classical.byContradiction (fun t => c6764 h t _x7 _x20 _x23 _x27)
  have h2 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 0 3 := Classical.byContradiction (fun t => c1581 h h0 t _x20 _x16 h2 _x24)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c685 h h0 _x1 t h2 _x16 h3)
  exact c1226 h _x7 h4 h1 h5 _x23 _x27
theorem c6776 (_x24 : ¬ p 4 6) (_x17 : p 2 6) (_x7 : p 0 7) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c6774 h t _x17 _x7 _x20 _x23 _x27
  have h1 : ¬ p 0 6 := fun t => c6773 h t _x7 _x20 _x23 _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c6764 h t _x7 _x20 _x23 _x27)
  have h3 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 2 5 := Classical.byContradiction (fun t => c6775 h t _x24 h0 _x7 _x20 _x23 _x27)
  have h7 : ¬ p 3 7 := fun t => c2396 h h4 h2 t _x27 h6 _x17
  have h8 : ¬ p 3 4 := fun t => c2106 h h4 h2 t _x23 h6 _x17
  have h9 : p 2 7 := Classical.byContradiction (fun t => c2605 h t h3 _x24 h5 _x20 h7)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c1069 h h1 h0 t h8 _x20 h5)
  exact c2456 h h4 h10 _x23 _x27 h9 _x17
theorem c6777 (_x17 : p 2 6) (_x7 : p 0 7) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c6773 h t _x7 _x20 _x23 _x27
  have h1 : p 1 3 := Classical.byContradiction (fun t => c6764 h t _x7 _x20 _x23 _x27)
  have h2 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 0 1 := fun t => c6774 h t _x17 _x7 _x20 _x23 _x27
  have h6 : p 4 6 := Classical.byContradiction (fun t => c6776 h t _x17 _x7 _x20 _x23 _x27)
  have h7 : ¬ p 3 7 := fun t => c2518 h h3 h1 t _x27 _x23 h6
  have h8 : ¬ p 0 2 := fun t => c1906 h _x7 t _x17 h6 _x23 _x27
  have h9 : p 1 7 := Classical.byContradiction (fun t => c1385 h h0 h5 t h7 _x20 h4)
  have h10 : p 3 4 := Classical.byContradiction (fun t => c1525 h h0 h8 h2 t _x20 h4)
  have h11 : p 2 7 := Classical.byContradiction (fun t => c1841 h h0 h8 t h7 _x20 h4)
  exact c2310 h h9 h1 h10 h6 _x17 h11
theorem c6778 (_x24 : p 4 6) (_x1 : ¬ p 0 1) (_x7 : p 0 7) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c6777 h t _x7 _x20 _x23 _x27
  have h1 : ¬ p 0 6 := fun t => c6773 h t _x7 _x20 _x23 _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c6764 h t _x7 _x20 _x23 _x27)
  have h3 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 3 7 := fun t => c2518 h h4 h2 t _x27 _x23 _x24
  have h7 : p 1 7 := Classical.byContradiction (fun t => c1385 h h1 _x1 t h6 _x20 h5)
  have h8 : ¬ p 0 5 := fun t => c1490 h _x7 t _x23 _x24 h4 h7
  have h9 : ¬ p 3 6 := fun t => c2506 h h7 h2 t _x24 _x23 _x27
  have h10 : p 1 4 := Classical.byContradiction (fun t => c687 h h8 _x1 t h3 h0 h5)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c369 h h8 _x1 t h0 h9 _x20)
  have h12 : ¬ p 0 2 := fun t => c842 h _x7 t h11 h10 _x23 _x27
  exact c6727 h h10 h11 h2 h12 h6 h0 _x20 _x23 _x27
theorem c6779 (_x22 : ¬ p 3 7) (_x16 : p 2 5) (_x1 : ¬ p 0 1) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x9 : p 1 3) (_x7 : p 0 7) (_x15 : ¬ p 2 4) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c1385 h _x6 _x1 t _x22 _x20 _x26)
  have h1 : p 4 7 := Classical.byContradiction (fun t => c2607 h _x17 _x15 t _x22 _x20 _x26)
  have h2 : ¬ p 2 3 := fun t => c2214 h h0 _x9 t _x16 _x23 h1
  have h3 : p 0 4 := Classical.byContradiction (fun t => c1597 h _x6 t _x15 h2 _x20 _x26)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c361 h _x6 _x1 t h2 _x20 _x26)
  exact c896 h _x7 h3 _x23 _x16 h4 h0
theorem c6780 (_x8 : p 1 2) (_x13 : p 1 7) (_x16 : p 2 5) (_x7 : p 0 7) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c6777 h t _x7 _x20 _x23 _x27
  have h1 : p 1 3 := Classical.byContradiction (fun t => c6764 h t _x7 _x20 _x23 _x27)
  have h2 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 0 3 := fun t => c566 h _x7 t h1 _x8 _x16 _x27
  have h5 : ¬ p 0 4 := fun t => c896 h _x7 t _x23 _x16 _x8 _x13
  exact c1587 h h5 h4 _x20 h3 h0 h2
theorem c6781 (_x13 : p 1 7) (_x1 : ¬ p 0 1) (_x7 : p 0 7) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c6778 h t _x1 _x7 _x20 _x23 _x27
  have h1 : p 2 5 := Classical.byContradiction (fun t => c6775 h t h0 _x1 _x7 _x20 _x23 _x27)
  have h2 : ¬ p 0 6 := fun t => c6773 h t _x7 _x20 _x23 _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c6764 h t _x7 _x20 _x23 _x27)
  have h4 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 1 2 := fun t => c6780 h t _x13 h1 _x7 _x20 _x23 _x27
  have h7 : p 2 3 := Classical.byContradiction (fun t => c361 h h2 _x1 h6 t _x20 h5)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c675 h t _x1 h6 h4 h0 h5)
  exact c596 h _x7 h8 h1 h7 h3 _x13
theorem c6782 (_x1 : ¬ p 0 1) (_x7 : p 0 7) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c6777 h t _x7 _x20 _x23 _x27
  have h1 : ¬ p 0 6 := fun t => c6773 h t _x7 _x20 _x23 _x27
  have h2 : p 1 3 := Classical.byContradiction (fun t => c6764 h t _x7 _x20 _x23 _x27)
  have h3 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 4 6 := fun t => c6778 h t _x1 _x7 _x20 _x23 _x27
  have h6 : p 2 5 := Classical.byContradiction (fun t => c6775 h t h5 _x1 _x7 _x20 _x23 _x27)
  have h7 : p 3 7 := Classical.byContradiction (fun t => c6779 h t h6 _x1 h0 h1 h2 _x7 h3 _x20 _x23 h4)
  have h8 : ¬ p 1 7 := fun t => c6781 h t _x1 _x7 _x20 _x23 _x27
  have h9 : p 4 7 := Classical.byContradiction (fun t => c933 h h1 _x1 h8 t h3 h0)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c929 h h1 _x1 h8 t h3 h5)
  have h11 : ¬ p 0 2 := fun t => c5619 h h9 h7 h2 h4 t
  have h12 : ¬ p 1 2 := fun t => c2192 h h2 t h6 _x23 h9 h7
  have h13 : ¬ p 1 4 := fun t => c2240 h t h2 h7 h10 h6 _x23
  have h14 : p 3 4 := Classical.byContradiction (fun t => c1525 h h1 h11 h3 t _x20 h4)
  have h15 : p 0 5 := Classical.byContradiction (fun t => c723 h t h11 h12 h13 h5 h4)
  have h16 : p 2 3 := Classical.byContradiction (fun t => c361 h h1 _x1 h12 t _x20 h4)
  exact c1752 h _x7 h15 _x23 h14 h16 h10
theorem c6783 (_x7 : p 0 7) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 1 3 := Classical.byContradiction (fun t => c6764 h t _x7 _x20 _x23 _x27)
  have h4 : ¬ p 0 6 := fun t => c6773 h t _x7 _x20 _x23 _x27
  have h5 : ¬ p 2 6 := fun t => c6777 h t _x7 _x20 _x23 _x27
  have h6 : p 0 1 := Classical.byContradiction (fun t => c6782 h t _x7 _x20 _x23 _x27)
  have h7 : ¬ p 4 6 := fun t => c1450 h _x7 h6 h1 t _x23 _x27
  have h8 : ¬ p 3 4 := fun t => c1178 h _x7 h6 h3 t _x23 _x27
  have h9 : p 0 2 := Classical.byContradiction (fun t => c1525 h h4 t h0 h8 _x20 h2)
  have h10 : ¬ p 0 3 := fun t => c5541 h t h9
  have h11 : p 2 5 := Classical.byContradiction (fun t => c1581 h h4 h10 _x20 t h0 h7)
  have h12 : p 0 4 := Classical.byContradiction (fun t => c1587 h t h10 _x20 h2 h5 h0)
  have h13 : ¬ p 3 7 := fun t => c504 h h9 h6 h3 t _x27 h11
  have h14 : p 4 7 := Classical.byContradiction (fun t => c2607 h h5 h0 t h13 _x20 h2)
  have h15 : ¬ p 1 2 := fun t => c800 h h12 h6 t h11 _x27 h14
  have h16 : ¬ p 1 7 := fun t => c836 h h9 h6 t h14 _x23 h11
  exact c2365 h h16 h15 h5 h2 _x20 h13
theorem c6784 (_x17 : ¬ p 2 6) (_x8 : ¬ p 1 2) (_x13 : ¬ p 1 7) (_x24 : ¬ p 4 6) (_x1 : p 0 1) (_x9 : p 1 3) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 0 4 := Classical.byContradiction (fun t => c967 h h0 t _x24 _x17 _x8 _x13)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c2365 h _x13 _x8 _x17 h1 _x20 t)
  exact c1188 h h2 _x1 _x9 h3 _x27 _x23
theorem c6785 (_x16 : p 2 5) (_x17 : p 2 6) (_x24 : ¬ p 4 6) (_x1 : p 0 1) (_x9 : p 1 3) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 3 7 := fun t => c2396 h h1 _x9 t _x27 _x16 _x17
  have h4 : ¬ p 0 4 := fun t => c712 h t _x1 h1 _x17 _x16 _x23
  exact c2005 h h0 h4 _x24 h2 _x20 h3
theorem c6786 (_x22 : ¬ p 3 7) (_x16 : ¬ p 2 5) (_x17 : p 2 6) (_x6 : p 0 6) (_x24 : ¬ p 4 6) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h1 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 0 4 := Classical.byContradiction (fun t => c1721 h h0 t h1 _x16 _x20 _x22)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c2605 h t h1 _x24 h2 _x20 _x22)
  exact c1928 h _x6 h3 _x23 _x27 h4 _x17
theorem c6787 (_x8 : ¬ p 1 2) (_x13 : ¬ p 1 7) (_x24 : ¬ p 4 6) (_x1 : p 0 1) (_x9 : p 1 3) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h1 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 0 6 := Classical.byContradiction (fun t => c983 h h0 t _x24 h1 _x8 _x13)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c6784 h t _x8 _x13 _x24 _x1 _x9 _x20 _x23 _x27)
  have h6 : ¬ p 2 5 := fun t => c6785 h t h5 _x24 _x1 _x9 _x20 _x23 _x27
  have h7 : p 3 7 := Classical.byContradiction (fun t => c6786 h t h6 h5 h4 _x24 _x20 _x23 _x27)
  have h8 : ¬ p 0 5 := fun t => c1428 h h4 t _x27 h7 _x9 h2
  have h9 : ¬ p 2 7 := fun t => c608 h h4 _x1 _x9 h7 t h5
  exact c1951 h h0 h8 h3 _x24 h1 h9
theorem c6788 (_x22 : p 3 7) (_x17 : p 2 6) (_x13 : ¬ p 1 7) (_x24 : ¬ p 4 6) (_x1 : p 0 1) (_x9 : p 1 3) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 5 := fun t => c6785 h t _x17 _x24 _x1 _x9 _x20 _x23 _x27
  have h1 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h2 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 0 4 := fun t => c1188 h t _x1 _x9 _x22 _x27 _x23
  have h6 : p 1 5 := Classical.byContradiction (fun t => c1477 h h1 h5 _x24 h4 t _x13)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c1933 h h1 h5 _x24 h4 h0 t)
  have h8 : ¬ p 2 3 := fun t => c2412 h h3 h6 _x27 _x22 t _x17
  have h9 : ¬ p 0 6 := fun t => c608 h t _x1 _x9 _x22 h7 _x17
  exact c1597 h h9 h5 h2 h8 _x20 h4
theorem c6789 (_x17 : p 2 6) (_x13 : ¬ p 1 7) (_x24 : ¬ p 4 6) (_x1 : p 0 1) (_x9 : p 1 3) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c6787 h t _x13 _x24 _x1 _x9 _x20 _x23 _x27)
  have h1 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h2 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 2 5 := fun t => c6785 h t _x17 _x24 _x1 _x9 _x20 _x23 _x27
  have h5 : ¬ p 3 7 := fun t => c6788 h t _x17 _x13 _x24 _x1 _x9 _x20 _x23 _x27
  have h6 : p 0 4 := Classical.byContradiction (fun t => c1721 h h1 t h2 h4 _x20 h5)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c2605 h t h2 _x24 h3 _x20 h5)
  exact c804 h h6 _x1 h0 h7 _x27 _x23
theorem c6790 (_x22 : ¬ p 3 7) (_x8 : p 1 2) (_x24 : ¬ p 4 6) (_x1 : p 0 1) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h1 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 2 7 := Classical.byContradiction (fun t => c2605 h t h1 _x24 h2 _x20 _x22)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c2005 h h0 t _x24 h2 _x20 _x22)
  exact c804 h h4 _x1 _x8 h3 _x27 _x23
theorem c6791 (_x13 : ¬ p 1 7) (_x24 : ¬ p 4 6) (_x1 : p 0 1) (_x9 : p 1 3) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h1 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 1 2 := Classical.byContradiction (fun t => c6787 h t _x13 _x24 _x1 _x9 _x20 _x23 _x27)
  have h4 : ¬ p 2 6 := fun t => c6789 h t _x13 _x24 _x1 _x9 _x20 _x23 _x27
  have h5 : p 3 7 := Classical.byContradiction (fun t => c6790 h t h3 _x24 _x1 _x20 _x23 _x27)
  have h6 : ¬ p 0 4 := fun t => c1188 h t _x1 _x9 h5 _x27 _x23
  have h7 : p 0 3 := Classical.byContradiction (fun t => c1587 h h6 t _x20 h2 h4 h1)
  have h8 : ¬ p 0 2 := fun t => c5541 h h7 t
  have h9 : ¬ p 1 4 := fun t => c1196 h h7 _x1 t _x23 _x27 h5
  exact c949 h h0 h8 h4 _x24 h9 _x13
theorem c6792 (_x17 : ¬ p 2 6) (_x4 : ¬ p 0 4) (_x13 : p 1 7) (_x1 : p 0 1) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c1587 h _x4 t _x20 h1 _x17 h0)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 3 4 := fun t => c1224 h h2 _x1 _x13 _x27 _x23 t
  exact c1557 h _x4 h3 _x17 h1 _x20 h4
theorem c6793 (_x22 : p 3 7) (_x24 : ¬ p 4 6) (_x1 : p 0 1) (_x9 : p 1 3) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c6791 h t _x24 _x1 _x9 _x20 _x23 _x27)
  have h1 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h2 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 0 4 := fun t => c1188 h t _x1 _x9 _x22 _x27 _x23
  have h6 : p 2 6 := Classical.byContradiction (fun t => c6792 h t h5 h0 _x1 _x20 _x23 _x27)
  have h7 : ¬ p 2 5 := fun t => c6785 h t h6 _x24 _x1 _x9 _x20 _x23 _x27
  have h8 : p 2 7 := Classical.byContradiction (fun t => c1933 h h1 h5 _x24 h4 h7 t)
  have h9 : ¬ p 0 6 := fun t => c608 h t _x1 _x9 _x22 h8 h6
  have h10 : ¬ p 0 3 := fun t => c612 h t _x1 h3 h6 h8 _x22
  exact c1581 h h9 h10 _x20 h7 h2 _x24
theorem c6794 (_x24 : ¬ p 4 6) (_x1 : p 0 1) (_x9 : p 1 3) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h1 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 1 7 := Classical.byContradiction (fun t => c6791 h t _x24 _x1 _x9 _x20 _x23 _x27)
  have h5 : ¬ p 3 7 := fun t => c6793 h t _x24 _x1 _x9 _x20 _x23 _x27
  have h6 : p 2 7 := Classical.byContradiction (fun t => c2605 h t h1 _x24 h3 _x20 h5)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c2005 h h0 t _x24 h3 _x20 h5)
  have h8 : ¬ p 0 6 := fun t => c1472 h t h7 _x23 _x27 h4 h2
  have h9 : ¬ p 0 3 := fun t => c1236 h h7 t _x9 h4 _x27 _x23
  have h10 : ¬ p 2 5 := fun t => c832 h h7 _x1 h4 h6 t _x23
  exact c1581 h h8 h9 _x20 h10 h1 _x24
theorem c6795 (_x18 : p 2 7) (_x4 : p 0 4) (_x13 : p 1 7) (_x22 : ¬ p 3 7) (_x24 : p 4 6) (_x1 : p 0 1) (_x7 : ¬ p 0 7) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 0 2 := fun t => c954 h _x4 t _x18 _x13 h0 _x24
  have h3 : ¬ p 2 6 := fun t => c932 h _x4 _x1 _x13 _x18 t _x24
  exact c1837 h _x7 h2 h3 h1 _x20 _x22
theorem c6796 (_x4 : p 0 4) (_x13 : p 1 7) (_x1 : p 0 1) (_x9 : p 1 3) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6794 h t _x1 _x9 _x20 _x23 _x27)
  have h1 : ¬ p 3 6 := fun t => c2506 h _x13 _x9 t h0 _x23 _x27
  have h2 : ¬ p 0 6 := fun t => c1462 h t _x1 _x13 _x27 _x23 h0
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 3 7 := fun t => c2518 h h3 _x9 t _x27 _x23 h0
  have h5 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h6 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : ¬ p 0 3 := fun t => c1236 h _x4 t _x9 _x13 _x27 _x23
  have h9 : ¬ p 2 7 := fun t => c6795 h t _x4 _x13 h4 h0 _x1 h5 _x20 _x27
  have h10 : p 3 4 := Classical.byContradiction (fun t => c1819 h h5 h2 h1 t h6 h9)
  have h11 : p 0 2 := Classical.byContradiction (fun t => c1841 h h2 t h9 h4 _x20 h7)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c1861 h h5 h8 h1 h7 t h9)
  exact c20 h h11 _x1 _x9 h10 _x23 h12
theorem c6797 (_x13 : p 1 7) (_x1 : p 0 1) (_x9 : p 1 3) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6794 h t _x1 _x9 _x20 _x23 _x27)
  have h2 : ¬ p 3 7 := fun t => c2518 h h0 _x9 t _x27 _x23 h1
  have h3 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h4 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h5 : ¬ p 0 6 := fun t => c1462 h t _x1 _x13 _x27 _x23 h1
  have h6 : ¬ p 3 6 := fun t => c2506 h _x13 _x9 t h1 _x23 _x27
  have h7 : ¬ p 0 4 := fun t => c6796 h t _x13 _x1 _x9 _x20 _x23 _x27
  have h8 : p 2 5 := Classical.byContradiction (fun t => c1721 h h3 h7 h4 t _x20 h2)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c1799 h h5 h7 h4 t h2 h6)
  exact c2492 h _x13 h0 h1 _x23 h8 h9
theorem c6798 (_x4 : ¬ p 0 4) (_x1 : p 0 1) (_x9 : p 1 3) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c6797 h t _x1 _x9 _x20 _x23 _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6794 h t _x1 _x9 _x20 _x23 _x27)
  have h3 : ¬ p 3 7 := fun t => c2518 h h1 _x9 t _x27 _x23 h2
  have h4 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h5 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 2 5 := Classical.byContradiction (fun t => c1721 h h4 _x4 h5 t _x20 h3)
  have h8 : ¬ p 2 3 := fun t => c2094 h h1 _x9 t h7 _x23 h2
  have h9 : ¬ p 0 2 := fun t => c716 h t _x1 h1 h2 _x23 h7
  have h10 : p 0 6 := Classical.byContradiction (fun t => c1597 h t _x4 h5 h8 _x20 h6)
  have h11 : p 2 6 := Classical.byContradiction (fun t => c1837 h h4 h9 t h6 _x20 h3)
  have h12 : p 1 4 := Classical.byContradiction (fun t => c307 h _x4 h9 h8 h3 h0 t)
  exact c690 h h10 _x1 h12 _x23 h7 h11
theorem c6799 (_x16 : p 2 5) (_x4 : p 0 4) (_x22 : ¬ p 3 7) (_x24 : p 4 6) (_x1 : p 0 1) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 0 2 := fun t => c716 h t _x1 h1 _x24 _x23 _x16
  have h4 : ¬ p 2 6 := fun t => c712 h _x4 _x1 h1 t _x16 _x23
  exact c1837 h h0 h3 h4 h2 _x20 _x22
theorem c6800 (_x2 : ¬ p 0 2) (_x1 : p 0 1) (_x9 : p 1 3) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c6797 h t _x1 _x9 _x20 _x23 _x27
  have h1 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c6794 h t _x1 _x9 _x20 _x23 _x27)
  have h4 : ¬ p 3 7 := fun t => c2518 h h2 _x9 t _x27 _x23 h3
  have h5 : p 0 4 := Classical.byContradiction (fun t => c6798 h t _x1 _x9 _x20 _x23 _x27)
  have h6 : ¬ p 2 5 := fun t => c6799 h t h5 h4 h3 _x1 _x20 _x23 _x27
  have h7 : p 1 4 := Classical.byContradiction (fun t => c2249 h h0 t h1 h6 _x20 h4)
  have h8 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h9 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h10 : p 2 6 := Classical.byContradiction (fun t => c1837 h h8 _x2 t h9 _x20 h4)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c1829 h h8 _x2 h6 h9 t h4)
  have h12 : ¬ p 2 7 := fun t => c2456 h h2 h7 _x23 _x27 t h10
  have h13 : ¬ p 0 5 := fun t => c1066 h t _x1 _x9 h11 h3 _x23
  have h14 : p 0 6 := Classical.byContradiction (fun t => c1841 h t _x2 h12 h4 _x20 h9)
  have h15 : p 3 4 := Classical.byContradiction (fun t => c1747 h h8 h13 _x20 t h1 h12)
  have h16 : p 1 2 := Classical.byContradiction (fun t => c537 h h13 _x2 t h0 h4 _x20)
  exact c238 h h14 h5 h15 _x9 h16 h10
theorem c6801 (_x1 : p 0 1) (_x9 : p 1 3) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h1 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6794 h t _x1 _x9 _x20 _x23 _x27)
  have h5 : ¬ p 3 7 := fun t => c2518 h h2 _x9 t _x27 _x23 h4
  have h6 : ¬ p 1 7 := fun t => c6797 h t _x1 _x9 _x20 _x23 _x27
  have h7 : p 0 4 := Classical.byContradiction (fun t => c6798 h t _x1 _x9 _x20 _x23 _x27)
  have h8 : ¬ p 2 5 := fun t => c6799 h t h7 h5 h4 _x1 _x20 _x23 _x27
  have h9 : p 1 4 := Classical.byContradiction (fun t => c2249 h h6 t h1 h8 _x20 h5)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c6800 h t _x1 _x9 _x20 _x23 _x27)
  have h11 : ¬ p 0 3 := fun t => c5541 h t h10
  have h12 : ¬ p 2 7 := fun t => c812 h h10 _x1 h9 _x23 _x27 t
  have h13 : ¬ p 2 3 := fun t => c184 h h7 h10 t _x9 h2 h4
  have h14 : p 1 2 := Classical.byContradiction (fun t => c583 h h0 h11 _x20 h8 t h6)
  have h15 : p 1 5 := Classical.byContradiction (fun t => c577 h h0 h11 h13 h8 t h6)
  have h16 : p 0 6 := Classical.byContradiction (fun t => c1863 h t h11 h5 h12 h8 h3)
  exact c726 h h16 h10 h14 h15 _x23 h4
theorem c6802 (_x2 : p 0 2) (_x18 : ¬ p 2 7) (_x8 : p 1 2) (_x16 : ¬ p 2 5) (_x4 : p 0 4) (_x1 : ¬ p 0 1) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : ¬ p 1 7 := fun t => c852 h _x4 _x2 _x8 t _x27 _x23
  exact c519 h h0 _x1 h1 _x18 _x16 _x20
theorem c6803 (_x16 : ¬ p 2 5) (_x4 : p 0 4) (_x22 : ¬ p 3 7) (_x24 : p 4 6) (_x1 : ¬ p 0 1) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 1 2 := Classical.byContradiction (fun t => c485 h h0 _x1 t _x16 _x20 _x22)
  have h4 : ¬ p 2 7 := fun t => c2446 h h1 h3 t _x27 _x23 _x24
  have h5 : ¬ p 0 2 := fun t => c6802 h t h4 h3 _x16 _x4 _x1 _x20 _x23 _x27
  have h6 : p 2 6 := Classical.byContradiction (fun t => c1837 h h0 h5 t h2 _x20 _x22)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c523 h h5 _x1 t _x22 _x20 _x16)
  exact c2434 h h7 h3 h6 _x24 _x23 _x27
theorem c6804 (_x17 : p 2 6) (_x10 : p 1 4) (_x14 : ¬ p 2 3) (_x16 : p 2 5) (_x4 : p 0 4) (_x24 : p 4 6) (_x1 : ¬ p 0 1) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 2 7 := fun t => c2456 h h0 _x10 _x23 _x27 t _x17
  have h2 : ¬ p 1 7 := fun t => c2458 h t _x10 _x24 _x17 _x16 _x27
  have h3 : ¬ p 0 5 := fun t => c764 h t _x4 _x10 h0 _x17 _x16
  exact c517 h h3 _x1 h2 h1 _x14 _x20
theorem c6805 (_x4 : p 0 4) (_x24 : p 4 6) (_x9 : p 1 3) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 3 7 := fun t => c2518 h h0 _x9 t _x27 _x23 _x24
  have h2 : ¬ p 0 1 := fun t => c6801 h t _x9 _x20 _x23 _x27
  have h3 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h4 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 2 5 := Classical.byContradiction (fun t => c6803 h t _x4 h1 _x24 h2 _x20 _x23 _x27)
  have h7 : ¬ p 2 3 := fun t => c2094 h h0 _x9 t h6 _x23 _x24
  have h8 : p 1 4 := Classical.byContradiction (fun t => c265 h h3 h2 t h4 h7 h1)
  have h9 : ¬ p 2 6 := fun t => c6804 h t h8 h7 h6 _x4 _x24 h2 _x20 _x23 _x27
  have h10 : p 4 7 := Classical.byContradiction (fun t => c2607 h h9 h4 t h1 _x20 h5)
  have h11 : p 0 2 := Classical.byContradiction (fun t => c1837 h h3 t h9 h5 _x20 h1)
  have h12 : ¬ p 1 2 := fun t => c2432 h h0 t h6 _x27 h10 _x24
  have h13 : ¬ p 0 6 := fun t => c1904 h t h11 h6 _x27 h10 _x24
  exact c361 h h13 h2 h12 h7 _x20 h5
theorem c6806 (_x24 : p 4 6) (_x9 : p 1 3) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c6801 h t _x9 _x20 _x23 _x27
  have h1 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h2 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 3 7 := fun t => c2518 h h3 _x9 t _x27 _x23 _x24
  have h6 : ¬ p 0 4 := fun t => c6805 h t _x24 _x9 _x20 _x23 _x27
  have h7 : p 2 5 := Classical.byContradiction (fun t => c1721 h h1 h6 h2 t _x20 h5)
  have h8 : ¬ p 2 3 := fun t => c2094 h h3 _x9 t h7 _x23 _x24
  have h9 : p 0 6 := Classical.byContradiction (fun t => c1597 h t h6 h2 h8 _x20 h4)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c265 h h1 h0 t h2 h8 h5)
  have h11 : p 1 7 := Classical.byContradiction (fun t => c281 h h6 h0 t h5 h8 h2)
  have h12 : ¬ p 0 2 := fun t => c746 h h9 t h7 _x23 h10 h3
  have h13 : ¬ p 2 6 := fun t => c2458 h h11 h10 _x24 t h7 _x27
  exact c1837 h h1 h12 h13 h4 _x20 h5
theorem c6807 (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x9 : p 1 3) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c6806 h t _x9 _x20 _x23 _x27
  have h1 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 0 4 := Classical.byContradiction (fun t => c2005 h h1 t h0 h2 _x20 _x22)
  have h4 : ¬ p 0 1 := fun t => c6801 h t _x9 _x20 _x23 _x27
  have h5 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c1535 h t _x2 h5 h0 h2 _x20)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c707 h _x2 h4 t h2 h0 h5)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c1757 h h1 _x2 h5 h0 t _x22)
  exact c1136 h h3 h7 h9 h6 h8 _x23
theorem c6808 (_x22 : ¬ p 3 7) (_x9 : p 1 3) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c6806 h t _x9 _x20 _x23 _x27
  have h1 : ¬ p 0 1 := fun t => c6801 h t _x9 _x20 _x23 _x27
  have h2 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h3 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 2 7 := Classical.byContradiction (fun t => c2605 h t h3 h0 h5 _x20 _x22)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c6807 h t _x22 _x9 _x20 _x23 _x27)
  have h8 : ¬ p 0 3 := fun t => c5541 h t h7
  have h9 : p 4 7 := Classical.byContradiction (fun t => c1973 h h2 h8 _x20 h5 h0 t)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c1079 h h8 h1 t h0 h5 _x20)
  have h11 : ¬ p 0 6 := fun t => c956 h t h7 h6 h9 h10 h4
  have h12 : p 2 3 := Classical.byContradiction (fun t => c1821 h h2 h11 h0 h3 t _x22)
  have h13 : p 2 5 := Classical.byContradiction (fun t => c1581 h h11 h8 _x20 t h3 h0)
  exact c2216 h h10 _x9 h12 h13 _x27 h9
theorem c6809 (_x2 : p 0 2) (_x22 : p 3 7) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x7 : ¬ p 0 7) (_x20 : ¬ p 3 5) (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : ¬ p 4 7 := fun t => c5619 h t _x22 _x9 _x26 _x2
  exact c1973 h _x7 h0 _x20 _x26 _x24 h1
theorem c6810 (_x25 : ¬ p 4 7) (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x22 : p 3 7) (_x24 : ¬ p 4 6) (_x1 : ¬ p 0 1) (_x9 : p 1 3) (_x7 : ¬ p 0 7) (_x15 : ¬ p 2 4) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 1 5 := Classical.byContradiction (fun t => c707 h _x2 _x1 t h1 _x24 _x15)
  have h3 : ¬ p 0 6 := fun t => c1412 h t _x3 _x22 _x27 h2 h0
  have h4 : p 2 5 := Classical.byContradiction (fun t => c1965 h _x7 h3 h1 t _x15 _x25)
  have h5 : ¬ p 2 6 := fun t => c2396 h h0 _x9 _x22 _x27 h4 t
  have h6 : p 0 5 := Classical.byContradiction (fun t => c1949 h _x7 t h1 h5 _x15 _x25)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c935 h _x2 _x1 t _x25 _x24 h5)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c913 h _x7 _x1 t h5 _x24 _x25)
  exact c586 h h6 _x3 _x22 h7 h8 h4
theorem c6811 (_x9 : p 1 3) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h1 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 0 1 := fun t => c6801 h t _x9 _x20 _x23 _x27
  have h5 : ¬ p 4 6 := fun t => c6806 h t _x9 _x20 _x23 _x27
  have h6 : p 3 7 := Classical.byContradiction (fun t => c6808 h t _x9 _x20 _x23 _x27)
  have h7 : ¬ p 0 2 := fun t => c6809 h t h6 h5 _x9 h0 _x20 h3
  have h8 : p 0 3 := Classical.byContradiction (fun t => c1535 h t h7 h1 h5 h3 _x20)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c707 h h7 h4 t h3 h5 h1)
  have h10 : ¬ p 0 6 := fun t => c1412 h t h8 h6 _x27 h9 h2
  have h11 : p 3 4 := Classical.byContradiction (fun t => c1525 h h10 h7 h1 t _x20 h3)
  have h12 : p 4 7 := Classical.byContradiction (fun t => c6810 h t h8 h7 h6 h5 h4 _x9 h0 h1 _x27)
  have h13 : ¬ p 0 4 := fun t => c1232 h t h8 _x9 h9 _x27 h12
  have h14 : ¬ p 3 6 := fun t => c2556 h h2 h9 _x27 h12 h11 t
  have h15 : p 2 5 := Classical.byContradiction (fun t => c1601 h h10 h13 h1 t _x20 h14)
  have h16 : p 2 3 := Classical.byContradiction (fun t => c1519 h h13 h7 t _x20 h3 h5)
  have h17 : ¬ p 1 2 := fun t => c2192 h _x9 t h15 _x23 h12 h6
  have h18 : ¬ p 1 7 := fun t => c2214 h t _x9 h16 h15 _x23 h12
  exact c983 h h0 h10 h5 h1 h17 h18
theorem c6812 (_x1 : ¬ p 0 1) (_x2 : ¬ p 0 2) (_x22 : p 3 7) (_x24 : ¬ p 4 6) (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : p 1 2 := Classical.byContradiction (fun t => c2063 h _x9 t _x15 _x24 h0 _x20)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c379 h _x2 _x1 _x9 _x20 h0 t)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c143 h _x2 _x1 _x9 t _x24 _x15)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c707 h _x2 _x1 t h0 _x24 _x15)
  exact c2364 h h4 h1 h2 h3 _x22 _x27
theorem c6813 (_x2 : ¬ p 0 2) (_x22 : p 3 7) (_x24 : ¬ p 4 6) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c6811 h t _x20 _x23 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h3 : p 1 2 := Classical.byContradiction (fun t => c2063 h h0 t h2 _x24 h1 _x20)
  have h4 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : p 0 3 := Classical.byContradiction (fun t => c1535 h t _x2 h2 _x24 h1 _x20)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c6812 h t _x2 _x22 _x24 h0 h2 _x20 _x27)
  have h8 : ¬ p 2 5 := fun t => c488 h h6 h7 h3 t _x27 _x22
  have h9 : ¬ p 1 4 := fun t => c1196 h h6 h7 t _x23 _x27 _x22
  have h10 : p 3 6 := Classical.byContradiction (fun t => c2123 h h9 h0 t h1 h8 h2)
  have h11 : p 1 7 := Classical.byContradiction (fun t => c553 h h4 _x2 h8 _x20 h0 t)
  have h12 : p 0 4 := Classical.byContradiction (fun t => c81 h t _x2 h8 _x20 h0 h9)
  have h13 : p 4 7 := Classical.byContradiction (fun t => c1901 h h4 _x2 h8 h1 _x24 t)
  exact c1332 h h12 h6 h10 h5 h11 h13
theorem c6814 (_x21 : p 3 6) (_x1 : p 0 1) (_x25 : p 4 7) (_x2 : p 0 2) (_x22 : p 3 7) (_x8 : p 1 2) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : ¬ p 1 3 := fun t => c6811 h t _x20 _x23 _x27
  have h2 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 2 5 := fun t => c2360 h h3 _x8 t _x27 _x22 _x21
  have h5 : ¬ p 2 7 := fun t => c616 h _x2 _x1 h3 _x21 _x22 t
  have h6 : ¬ p 1 5 := fun t => c2548 h h3 t _x23 _x25 _x22 _x21
  exact c569 h h2 h0 h1 h6 h4 h5
theorem c6815 (_x1 : p 0 1) (_x22 : p 3 7) (_x24 : ¬ p 4 6) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h2 : p 0 2 := Classical.byContradiction (fun t => c6813 h t _x22 _x24 _x20 _x23 _x27)
  have h3 : ¬ p 0 3 := fun t => c5541 h t h2
  have h4 : p 4 7 := Classical.byContradiction (fun t => c1973 h h1 h3 _x20 h0 _x24 t)
  have h5 : ¬ p 1 3 := fun t => c6811 h t _x20 _x23 _x27
  have h6 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h7 : p 1 2 := Classical.byContradiction (fun t => c2063 h h5 t h6 _x24 h0 _x20)
  have h8 : ¬ p 3 6 := fun t => c6814 h t _x1 h4 h2 _x22 h7 _x20 _x23 _x27
  have h9 : p 2 7 := Classical.byContradiction (fun t => c1789 h h1 h3 h8 _x24 h6 t)
  have h10 : ¬ p 0 4 := fun t => c804 h t _x1 h7 h9 _x27 _x23
  have h11 : ¬ p 1 4 := fun t => c812 h h2 _x1 t _x23 _x27 h9
  have h12 : ¬ p 0 5 := fun t => c802 h t _x1 h7 h9 h4 _x23
  exact c1143 h h12 h10 h11 h5 h8 h0
theorem c6816 (_x22 : p 3 7) (_x24 : ¬ p 4 6) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c6811 h t _x20 _x23 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h3 : p 1 2 := Classical.byContradiction (fun t => c2063 h h0 t h2 _x24 h1 _x20)
  have h4 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h5 : p 0 2 := Classical.byContradiction (fun t => c6813 h t _x22 _x24 _x20 _x23 _x27)
  have h6 : ¬ p 0 3 := fun t => c5541 h t h5
  have h7 : p 4 7 := Classical.byContradiction (fun t => c1973 h h4 h6 _x20 h1 _x24 t)
  have h8 : ¬ p 0 1 := fun t => c6815 h t _x22 _x24 _x20 _x23 _x27
  have h9 : p 0 4 := Classical.byContradiction (fun t => c1063 h t h8 h0 _x20 h1 _x24)
  have h10 : ¬ p 2 3 := fun t => c1644 h h9 h5 t _x22 _x27 _x23
  have h11 : ¬ p 1 5 := fun t => c848 h h9 h5 h3 t _x27 h7
  exact c2091 h h11 h0 h10 h2 _x24 h1
theorem c6817 (_x2 : p 0 2) (_x24 : ¬ p 4 6) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c6811 h t _x20 _x23 _x27
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h3 : p 1 2 := Classical.byContradiction (fun t => c2063 h h0 t h2 _x24 h1 _x20)
  have h4 : ¬ p 3 7 := fun t => c6816 h t _x24 _x20 _x23 _x27
  have h5 : ¬ p 0 1 := fun t => c6790 h h4 h3 _x24 t _x20 _x23 _x27
  have h6 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h7 : p 0 4 := Classical.byContradiction (fun t => c2005 h h6 t _x24 h1 _x20 h4)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c2605 h t h2 _x24 h1 _x20 h4)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h10 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h11 : ¬ p 1 7 := fun t => c852 h h7 _x2 h3 t _x27 _x23
  have h12 : p 4 7 := Classical.byContradiction (fun t => c1973 h h6 h10 _x20 h1 _x24 t)
  have h13 : p 0 6 := Classical.byContradiction (fun t => c1385 h t h5 h11 h4 _x20 h1)
  exact c972 h h13 h7 h12 h8 h3 h9
theorem c6818 (_x24 : ¬ p 4 6) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c6811 h t _x20 _x23 _x27
  have h1 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h2 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 1 2 := Classical.byContradiction (fun t => c2063 h h0 t h2 _x24 h4 _x20)
  have h6 : ¬ p 3 7 := fun t => c6816 h t _x24 _x20 _x23 _x27
  have h7 : p 2 7 := Classical.byContradiction (fun t => c2605 h t h2 _x24 h4 _x20 h6)
  have h8 : ¬ p 0 1 := fun t => c6790 h h6 h5 _x24 t _x20 _x23 _x27
  have h9 : ¬ p 0 2 := fun t => c6817 h t _x24 _x20 _x23 _x27
  have h10 : p 2 6 := Classical.byContradiction (fun t => c1837 h h1 h9 t h4 _x20 h6)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c263 h h9 h8 h0 h6 t h2)
  have h12 : p 1 5 := Classical.byContradiction (fun t => c707 h h9 h8 t h4 _x24 h2)
  exact c2476 h h3 h12 _x23 h11 h7 h10
theorem c6819 (_x1 : ¬ p 0 1) (_x18 : ¬ p 2 7) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x7 : ¬ p 0 7) (_x15 : ¬ p 2 4) (_x20 : ¬ p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c309 h _x7 _x2 _x15 t _x9 _x22)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 2 6 := Classical.byContradiction (fun t => c1837 h _x7 _x2 t h1 _x20 _x22)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c263 h _x2 _x1 _x9 _x22 t _x15)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c497 h _x7 _x1 _x9 _x20 t _x18)
  exact c2468 h h3 h0 h4 _x27 h5 h2
theorem c6820 (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6818 h t _x20 _x23 _x27)
  have h1 : ¬ p 1 3 := fun t => c6811 h t _x20 _x23 _x27
  have h2 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h3 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 2 6 := Classical.byContradiction (fun t => c1837 h h2 _x2 t h5 _x20 _x22)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c309 h h2 _x2 h3 t h1 _x22)
  have h8 : ¬ p 2 7 := fun t => c2456 h h4 h7 _x23 _x27 t h6
  have h9 : p 0 6 := Classical.byContradiction (fun t => c1841 h t _x2 h8 _x22 _x20 h5)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c6819 h t h8 _x2 _x22 h1 h2 h3 _x20 _x27)
  have h11 : ¬ p 2 5 := fun t => c690 h h9 h10 h7 _x23 t h6
  have h12 : ¬ p 1 7 := fun t => c1462 h h9 h10 t _x27 _x23 h0
  exact c553 h h2 _x2 h11 _x20 h1 h12
theorem c6821 (_x1 : p 0 1) (_x22 : ¬ p 3 7) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c6820 h t _x22 _x20 _x23 _x27)
  have h1 : ¬ p 0 3 := fun t => c5541 h t h0
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6818 h t _x20 _x23 _x27)
  have h3 : ¬ p 1 3 := fun t => c6811 h t _x20 _x23 _x27
  have h4 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h5 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : ¬ p 2 5 := fun t => c716 h h0 _x1 h6 h2 _x23 t
  have h9 : p 0 4 := Classical.byContradiction (fun t => c1721 h h4 t h5 h8 _x20 _x22)
  have h10 : p 4 7 := Classical.byContradiction (fun t => c1701 h h4 h1 _x20 h8 h5 t)
  have h11 : ¬ p 0 5 := fun t => c1452 h t _x1 h6 h2 h10 _x27
  have h12 : ¬ p 2 7 := fun t => c928 h h0 _x1 h6 h2 h10 t
  have h13 : p 1 4 := Classical.byContradiction (fun t => c89 h h11 h1 h3 t h5 h8)
  have h14 : p 0 6 := Classical.byContradiction (fun t => c1863 h t h1 _x22 h12 h8 h7)
  have h15 : p 1 5 := Classical.byContradiction (fun t => c569 h h4 h1 h3 t h8 h12)
  exact c4519 h h10 h14 h15 h12 h13 h3 _x27 _x22 h11 h9 h0
theorem c6822 (_x18 : ¬ p 2 7) (_x22 : ¬ p 3 7) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c6821 h t _x22 _x20 _x23 _x27
  have h1 : p 0 2 := Classical.byContradiction (fun t => c6820 h t _x22 _x20 _x23 _x27)
  have h2 : ¬ p 0 3 := fun t => c5541 h t h1
  have h3 : ¬ p 1 3 := fun t => c6811 h t _x20 _x23 _x27
  have h4 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h5 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : p 1 4 := Classical.byContradiction (fun t => c329 h h4 h2 h3 t h5 _x18)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c497 h h4 h0 h3 _x20 t _x18)
  have h10 : p 0 4 := Classical.byContradiction (fun t => c261 h t h0 h3 _x22 _x18 h5)
  have h11 : ¬ p 1 7 := fun t => c868 h h10 h1 h9 _x27 t h8
  have h12 : ¬ p 0 6 := fun t => c746 h t h1 h9 _x23 h8 h6
  exact c1385 h h12 h0 h11 _x22 _x20 h7
theorem c6823 (_x22 : ¬ p 3 7) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6818 h t _x20 _x23 _x27)
  have h1 : ¬ p 1 3 := fun t => c6811 h t _x20 _x23 _x27
  have h2 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h3 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : p 0 2 := Classical.byContradiction (fun t => c6820 h t _x22 _x20 _x23 _x27)
  have h7 : ¬ p 0 1 := fun t => c6821 h t _x22 _x20 _x23 _x27
  have h8 : p 2 7 := Classical.byContradiction (fun t => c6822 h t _x22 _x20 _x23 _x27)
  have h9 : ¬ p 1 2 := fun t => c2446 h h4 t h8 _x27 _x23 h0
  have h10 : ¬ p 0 6 := fun t => c1918 h t h6 h8 _x27 _x23 h0
  have h11 : p 2 3 := Classical.byContradiction (fun t => c361 h h10 h7 h9 t _x20 h5)
  have h12 : p 3 4 := Classical.byContradiction (fun t => c245 h h2 h7 h9 h3 t _x22)
  have h13 : p 1 7 := Classical.byContradiction (fun t => c1439 h h2 h10 h5 _x20 h1 t)
  have h14 : p 1 5 := Classical.byContradiction (fun t => c1437 h h2 h10 h5 t h1 _x22)
  exact c2280 h h13 h14 _x23 h12 h11 h8
theorem c6824 (_x18 : p 2 7) (_x1 : ¬ p 0 1) (_x2 : p 0 2) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 3 7 := Classical.byContradiction (fun t => c6823 h t _x20 _x23 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6818 h t _x20 _x23 _x27)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 1 2 := fun t => c2446 h h3 t _x18 _x27 _x23 h2
  have h6 : ¬ p 0 6 := fun t => c1918 h t _x2 _x18 _x27 _x23 h2
  have h7 : p 2 3 := Classical.byContradiction (fun t => c361 h h6 _x1 h5 t _x20 h4)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c371 h h0 _x1 h5 t h4 _x20)
  exact c2590 h h8 h7 h1 _x27 _x23 h2
theorem c6825 (_x1 : ¬ p 0 1) (_x2 : p 0 2) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 3 7 := Classical.byContradiction (fun t => c6823 h t _x20 _x23 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6818 h t _x20 _x23 _x27)
  have h3 : ¬ p 1 3 := fun t => c6811 h t _x20 _x23 _x27
  have h4 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h5 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 2 7 := fun t => c6824 h t _x1 _x2 _x20 _x23 _x27
  have h8 : p 2 6 := Classical.byContradiction (fun t => c1853 h h4 h0 _x20 h6 t h7)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c257 h h4 _x1 h3 t h5 h7)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c497 h h4 _x1 h3 _x20 t h7)
  exact c2626 h h8 h10 _x27 h1 h9 h2
theorem c6826 (_x2 : p 0 2) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c6818 h t _x20 _x23 _x27)
  have h1 : ¬ p 1 3 := fun t => c6811 h t _x20 _x23 _x27
  have h2 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h3 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h5 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h6 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h7 : p 0 1 := Classical.byContradiction (fun t => c6825 h t _x2 _x20 _x23 _x27)
  have h8 : ¬ p 2 5 := fun t => c716 h _x2 h7 h4 h0 _x23 t
  have h9 : p 4 7 := Classical.byContradiction (fun t => c1701 h h2 h6 _x20 h8 h3 t)
  have h10 : ¬ p 0 5 := fun t => c1452 h t h7 h4 h0 h9 _x27
  have h11 : ¬ p 2 7 := fun t => c928 h _x2 h7 h4 h0 h9 t
  have h12 : p 1 2 := Classical.byContradiction (fun t => c597 h h2 h10 _x20 h1 t h11)
  have h13 : p 2 6 := Classical.byContradiction (fun t => c1853 h h2 h6 _x20 h5 t h11)
  have h14 : p 1 7 := Classical.byContradiction (fun t => c571 h h10 h6 h1 t h11 h8)
  exact c2434 h h14 h12 h13 h0 _x23 _x27
theorem c6827 (_x3 : ¬ p 0 3) (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c6823 h t _x20 _x23 _x27)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c6818 h t _x20 _x23 _x27)
  have h2 : ¬ p 1 3 := fun t => c6811 h t _x20 _x23 _x27
  have h3 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h4 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 1 4 := Classical.byContradiction (fun t => c329 h h3 _x3 h2 t h4 _x18)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c1853 h h3 _x3 _x20 h6 t _x18)
  have h9 : ¬ p 3 6 := fun t => c2528 h h5 h7 _x23 _x27 h0 t
  have h10 : ¬ p 2 3 := fun t => c2590 h h8 t h0 _x27 _x23 h1
  have h11 : p 2 5 := Classical.byContradiction (fun t => c1861 h h3 _x3 h9 h6 t _x18)
  have h12 : p 0 6 := Classical.byContradiction (fun t => c1895 h h3 t h6 _x20 h10 _x18)
  exact c690 h h12 _x1 h7 _x23 h11 h8
theorem c6828 (_x3 : p 0 3) (_x1 : p 0 1) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c6826 h t _x20 _x23 _x27
  have h1 : p 3 7 := Classical.byContradiction (fun t => c6823 h t _x20 _x23 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6818 h t _x20 _x23 _x27)
  have h3 : ¬ p 1 3 := fun t => c6811 h t _x20 _x23 _x27
  have h4 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h5 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 0 6 := fun t => c1990 h t _x3 h1 _x27 _x23 h2
  have h8 : ¬ p 1 4 := fun t => c1196 h _x3 _x1 t _x23 _x27 h1
  have h9 : p 1 7 := Classical.byContradiction (fun t => c1439 h h4 h7 h6 _x20 h3 t)
  have h10 : p 0 4 := Classical.byContradiction (fun t => c1141 h h7 t h8 h3 _x20 h6)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c189 h h7 h0 h5 h8 h3 t)
  exact c1316 h h10 _x1 h9 h1 h11 h2
theorem c6829 (_x1 : p 0 1) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c6826 h t _x20 _x23 _x27
  have h1 : p 3 7 := Classical.byContradiction (fun t => c6823 h t _x20 _x23 _x27)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c6818 h t _x20 _x23 _x27)
  have h3 : ¬ p 1 3 := fun t => c6811 h t _x20 _x23 _x27
  have h4 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h5 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h7 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h8 : ¬ p 0 3 := fun t => c6828 h t _x1 _x20 _x23 _x27
  have h9 : p 2 7 := Classical.byContradiction (fun t => c6827 h h8 t _x1 _x20 _x23 _x27)
  have h10 : ¬ p 1 2 := fun t => c2446 h h6 t h9 _x27 _x23 h2
  have h11 : p 0 6 := Classical.byContradiction (fun t => c409 h t h0 h10 h3 _x20 h7)
  have h12 : p 4 7 := Classical.byContradiction (fun t => c325 h h4 h8 h3 h10 h5 t)
  have h13 : ¬ p 1 7 := fun t => c1462 h h11 _x1 t _x27 _x23 h2
  have h14 : ¬ p 1 5 := fun t => c1448 h h11 _x1 t _x27 h12 h2
  have h15 : ¬ p 0 5 := fun t => c1452 h t _x1 h6 h2 h12 _x27
  have h16 : p 2 6 := Classical.byContradiction (fun t => c1039 h h4 h15 h7 t h10 h13)
  have h17 : p 3 4 := Classical.byContradiction (fun t => c313 h h4 h0 h5 t h3 h13)
  have h18 : p 1 4 := Classical.byContradiction (fun t => c71 h h8 h0 h5 t h14 _x20)
  exact c2332 h h6 h18 h17 h1 h9 h16
theorem c6830 (_x18 : p 2 7) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c6829 h t _x20 _x23 _x27
  have h1 : ¬ p 1 3 := fun t => c6811 h t _x20 _x23 _x27
  have h2 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h3 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6818 h t _x20 _x23 _x27)
  have h5 : p 3 7 := Classical.byContradiction (fun t => c6823 h t _x20 _x23 _x27)
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : ¬ p 0 2 := fun t => c6826 h t _x20 _x23 _x27
  have h8 : p 2 6 := Classical.byContradiction (fun t => c379 h h7 h0 h1 _x20 h6 t)
  have h9 : ¬ p 2 3 := fun t => c2590 h h8 t h5 _x27 _x23 h4
  have h10 : p 4 7 := Classical.byContradiction (fun t => c253 h h3 h0 h1 h9 h2 t)
  have h11 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h12 : ¬ p 1 2 := fun t => c2446 h h11 t _x18 _x27 _x23 h4
  have h13 : ¬ p 1 5 := fun t => c2476 h h11 t _x23 h10 _x18 h8
  have h14 : p 0 6 := Classical.byContradiction (fun t => c409 h t h7 h12 h1 _x20 h6)
  have h15 : p 0 4 := Classical.byContradiction (fun t => c41 h t h0 h13 _x20 h9 h2)
  have h16 : p 1 7 := Classical.byContradiction (fun t => c545 h h3 h7 h9 _x20 h13 t)
  exact c1472 h h14 h15 _x23 _x27 h16 h11
theorem c6831 (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h1 : ¬ p 2 4 := fun t => c6753 h t _x20 _x23 _x27
  have h2 : ¬ p 0 7 := fun t => c6783 h t _x20 _x23 _x27
  have h3 : ¬ p 1 3 := fun t => c6811 h t _x20 _x23 _x27
  have h4 : p 4 6 := Classical.byContradiction (fun t => c6818 h t _x20 _x23 _x27)
  have h5 : p 3 7 := Classical.byContradiction (fun t => c6823 h t _x20 _x23 _x27)
  have h6 : ¬ p 0 2 := fun t => c6826 h t _x20 _x23 _x27
  have h7 : ¬ p 0 1 := fun t => c6829 h t _x20 _x23 _x27
  have h8 : p 2 6 := Classical.byContradiction (fun t => c379 h h6 h7 h3 _x20 h0 t)
  have h9 : ¬ p 2 7 := fun t => c6830 h t _x20 _x23 _x27
  have h10 : p 3 4 := Classical.byContradiction (fun t => c257 h h2 h7 h3 t h1 h9)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c497 h h2 h7 h3 _x20 t h9)
  exact c2626 h h8 h11 _x27 h5 h10 h4
theorem c6832 (_x22 : p 3 7) (_x17 : p 2 6) (_x2 : ¬ p 0 2) (_x19 : p 3 4) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x7 : ¬ p 0 7) (_x24 : p 4 6) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 1 7 := fun t => c2562 h t h1 _x24 _x19 h0 _x27
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 2 5 := fun t => c2626 h _x17 t _x27 _x22 _x19 _x24
  have h5 : ¬ p 1 5 := fun t => c2554 h h1 t _x27 _x22 _x19 _x24
  have h6 : ¬ p 2 3 := fun t => c2590 h _x17 t _x22 _x27 _x23 _x24
  have h7 : p 0 6 := Classical.byContradiction (fun t => c373 h t _x1 _x9 h6 h4 h3)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c383 h _x2 _x1 _x9 t h3 h4)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c817 h _x7 _x1 h5 h4 _x15 t)
  have h10 : p 0 4 := Classical.byContradiction (fun t => c889 h _x7 t _x15 h4 h5 h2)
  exact c2012 h h7 h10 h9 _x27 h0 h8
theorem c6833 (_x17 : p 2 6) (_x2 : ¬ p 0 2) (_x19 : p 3 4) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x7 : ¬ p 0 7) (_x24 : p 4 6) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 3 7 := fun t => c6832 h t _x17 _x2 _x19 _x15 _x9 _x7 _x24 _x1 _x23 _x27
  have h4 : p 4 7 := Classical.byContradiction (fun t => c263 h _x2 _x1 _x9 h3 t _x15)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c309 h _x7 _x2 _x15 t _x9 h3)
  have h6 : ¬ p 3 6 := fun t => c2540 h h1 h5 h4 _x27 h0 t
  have h7 : ¬ p 2 5 := fun t => c2138 h h1 h5 _x19 h0 t _x17
  exact c383 h _x2 _x1 _x9 h6 h2 h7
theorem c6834 (_x2 : ¬ p 0 2) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x7 : ¬ p 0 7) (_x24 : p 4 6) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c257 h _x7 _x1 _x9 t _x15 _x18)
  have h3 : ¬ p 1 7 := fun t => c2562 h t h1 _x24 h2 h0 _x27
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 2 6 := fun t => c6833 h t _x2 h2 _x15 _x9 _x7 _x24 _x1 _x23 _x27
  have h6 : p 3 6 := Classical.byContradiction (fun t => c637 h _x7 _x2 h5 t _x9 h3)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c1003 h t _x1 h3 _x18 h5 h4)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c1021 h _x7 _x2 h5 h4 t h3)
  have h9 : ¬ p 0 4 := fun t => c1156 h h7 t h2 h6 h1 h8
  have h10 : ¬ p 3 7 := fun t => c2554 h h1 h8 _x27 t h2 _x24
  exact c261 h h9 _x1 _x9 h10 _x18 _x15
theorem c6835 (_x17 : ¬ p 2 6) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x13 : ¬ p 1 7) (_x19 : p 3 4) (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 0 5 := Classical.byContradiction (fun t => c1003 h t _x1 _x13 _x18 _x17 h1)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c619 h _x3 _x1 _x13 _x18 _x17 t)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c989 h _x7 _x1 t h1 _x17 _x18)
  exact c1156 h h2 _x4 _x19 h3 h0 h4
theorem c6836 (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x7 : ¬ p 0 7) (_x24 : p 4 6) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 3 4 := Classical.byContradiction (fun t => c257 h _x7 _x1 _x9 t _x15 _x18)
  have h4 : ¬ p 1 7 := fun t => c2562 h t h1 _x24 h3 h0 _x27
  have h5 : p 0 2 := Classical.byContradiction (fun t => c6834 h t _x15 _x9 _x7 _x24 _x18 _x1 _x23 _x27)
  have h6 : ¬ p 0 3 := fun t => c5541 h t h5
  have h7 : p 1 4 := Classical.byContradiction (fun t => c329 h _x7 h6 _x9 t _x15 _x18)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c331 h t h6 _x9 h4 _x18 _x15)
  have h9 : p 2 6 := Classical.byContradiction (fun t => c6835 h t h8 h6 h4 h3 _x7 _x18 _x1 _x27)
  have h10 : ¬ p 0 5 := fun t => c750 h t h5 h9 h1 h7 _x23
  have h11 : ¬ p 3 6 := fun t => c1552 h h8 h5 h9 t h0 _x23
  exact c1423 h _x7 h10 h2 h11 _x9 h4
theorem c6837 (_x19 : p 3 4) (_x17 : p 2 6) (_x2 : p 0 2) (_x15 : p 2 4) (_x9 : ¬ p 1 3) (_x7 : ¬ p 0 7) (_x24 : p 4 6) (_x18 : ¬ p 2 7) (_x20 : p 3 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : ¬ p 1 5 := fun t => c2156 h h1 t _x20 _x19 _x15 _x17
  have h4 : p 2 5 := Classical.byContradiction (fun t => c569 h _x7 h0 _x9 h3 t _x18)
  have h5 : ¬ p 1 2 := fun t => c2066 h h1 t h4 _x20 _x19 _x24
  have h6 : ¬ p 0 6 := fun t => c1538 h t _x2 h4 _x20 _x19 _x24
  exact c1053 h _x7 h6 h2 h3 h5 _x18
theorem c6838 (_x11 : ¬ p 1 5) (_x19 : ¬ p 3 4) (_x13 : ¬ p 1 7) (_x17 : p 2 6) (_x2 : p 0 2) (_x15 : p 2 4) (_x7 : ¬ p 0 7) (_x24 : p 4 6) (_x20 : p 3 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h2 : p 3 6 := Classical.byContradiction (fun t => c1405 h _x7 h0 t h1 _x11 _x13)
  have h3 : ¬ p 0 5 := fun t => c1534 h t _x2 _x15 _x24 h2 _x20
  have h4 : ¬ p 4 7 := fun t => c2612 h _x17 _x15 t _x27 _x20 h2
  exact c1243 h h3 h0 _x19 h4 _x13 _x11
theorem c6839 (_x17 : p 2 6) (_x2 : p 0 2) (_x9 : ¬ p 1 3) (_x7 : ¬ p 0 7) (_x24 : p 4 6) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c6836 h t _x9 _x7 _x24 _x18 _x1 _x23 _x27)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 1 7 := fun t => c2486 h t h2 _x17 h0 _x23 _x27
  have h4 : ¬ p 3 4 := fun t => c6837 h t _x17 _x2 h0 _x9 _x7 _x24 _x18 h1 _x27
  have h5 : p 1 5 := Classical.byContradiction (fun t => c6838 h t h4 h3 _x17 _x2 h0 _x7 _x24 h1 _x27)
  have h6 : ¬ p 0 4 := fun t => c752 h t _x2 _x17 h2 h5 _x23
  have h7 : ¬ p 2 3 := fun t => c2154 h h2 h5 h1 t h0 _x24
  exact c277 h h6 _x1 h3 _x18 h7 h4
theorem c6840 (_x2 : p 0 2) (_x9 : ¬ p 1 3) (_x7 : ¬ p 0 7) (_x24 : p 4 6) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c6836 h t _x9 _x7 _x24 _x18 _x1 _x23 _x27)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h5 : ¬ p 2 6 := fun t => c6839 h t _x2 _x9 _x7 _x24 _x18 _x1 _x23 _x27
  have h6 : p 3 6 := Classical.byContradiction (fun t => c605 h _x7 _x1 _x9 t h5 _x18)
  have h7 : ¬ p 0 5 := fun t => c1534 h t _x2 h0 _x24 h6 h1
  have h8 : ¬ p 1 2 := fun t => c2058 h h2 t h0 _x23 h1 h6
  exact c447 h h7 h4 _x9 h8 h5 h3
theorem c6841 (_x19 : ¬ p 3 4) (_x14 : ¬ p 2 3) (_x8 : ¬ p 1 2) (_x21 : p 3 6) (_x2 : ¬ p 0 2) (_x9 : ¬ p 1 3) (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x20 : p 3 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : p 4 7 := Classical.byContradiction (fun t => c289 h _x7 _x2 _x8 _x9 _x19 t)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c269 h _x7 _x1 t _x19 _x14 _x18)
  exact c2540 h h0 h2 h1 _x27 _x20 _x21
theorem c6842 (_x17 : ¬ p 2 6) (_x9 : ¬ p 1 3) (_x7 : ¬ p 0 7) (_x24 : p 4 6) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c6840 h t _x9 _x7 _x24 _x18 _x1 _x23 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c6836 h t _x9 _x7 _x24 _x18 _x1 _x23 _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : p 3 6 := Classical.byContradiction (fun t => c605 h _x7 _x1 _x9 t _x17 _x18)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c989 h _x7 _x1 t h4 _x17 _x18)
  have h7 : ¬ p 1 2 := fun t => c2058 h h3 t h1 _x23 h2 h5
  have h8 : ¬ p 2 3 := fun t => c2158 h h3 h6 _x23 h1 t h5
  have h9 : p 0 5 := Classical.byContradiction (fun t => c375 h t _x1 _x9 h8 _x17 h4)
  have h10 : p 3 4 := Classical.byContradiction (fun t => c6841 h t h8 h7 h5 h0 _x9 _x7 _x18 _x1 h2 _x27)
  have h11 : ¬ p 1 7 := fun t => c2562 h t h3 _x24 h10 h2 _x27
  have h12 : ¬ p 4 7 := fun t => c2556 h h3 h6 _x27 t h10 h5
  have h13 : ¬ p 0 4 := fun t => c1156 h h9 t h10 h5 h3 h6
  have h14 : p 0 3 := Classical.byContradiction (fun t => c335 h h13 t h8 h7 h11 h12)
  exact c1124 h h9 h14 h10 _x24 h3 h6
theorem c6843 (_x21 : p 3 6) (_x17 : p 2 6) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x9 : ¬ p 1 3) (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 1 2 := fun t => c2058 h h1 t _x15 _x23 h0 _x21
  have h3 : ¬ p 4 7 := fun t => c2612 h _x17 _x15 t _x27 h0 _x21
  have h4 : ¬ p 3 7 := fun t => c2600 h _x17 _x15 _x23 _x27 t _x21
  have h5 : p 3 4 := Classical.byContradiction (fun t => c289 h _x7 _x2 h2 _x9 t h3)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c291 h t _x2 h2 _x9 h4 h3)
  have h7 : ¬ p 1 5 := fun t => c2156 h h1 t h0 h5 _x15 _x17
  have h8 : ¬ p 0 5 := fun t => c1604 h t h6 _x15 _x17 _x21 h0
  exact c561 h h8 _x2 _x18 h4 _x9 h7
theorem c6844 (_x9 : ¬ p 1 3) (_x7 : ¬ p 0 7) (_x24 : p 4 6) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c6836 h t _x9 _x7 _x24 _x18 _x1 _x23 _x27)
  have h4 : ¬ p 0 2 := fun t => c6840 h t _x9 _x7 _x24 _x18 _x1 _x23 _x27
  have h5 : p 2 6 := Classical.byContradiction (fun t => c6842 h t _x9 _x7 _x24 _x18 _x1 _x23 _x27)
  have h6 : ¬ p 1 7 := fun t => c2486 h t h1 h5 h3 _x23 _x27
  have h7 : ¬ p 3 6 := fun t => c6843 h t h5 h4 h3 _x9 _x7 _x18 _x23 _x27
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1423 h _x7 t h2 h7 _x9 h6)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c639 h t h4 _x18 h6 _x9 h7)
  have h10 : ¬ p 1 2 := fun t => c792 h h9 h8 _x23 h3 t h1
  have h11 : ¬ p 4 7 := fun t => c1956 h h9 h8 _x27 t h3 h5
  have h12 : ¬ p 3 4 := fun t => c1628 h h9 h8 h0 t h3 h5
  exact c289 h _x7 h4 h10 _x9 h12 h11
theorem c6845 (_x15 : p 2 4) (_x7 : ¬ p 0 7) (_x24 : p 4 6) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c6844 h t _x7 _x24 _x18 _x1 _x23 _x27)
  have h2 : ¬ p 3 7 := fun t => c2518 h h0 h1 t _x27 _x23 _x24
  have h3 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h4 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h5 : ¬ p 2 5 := fun t => c2110 h h0 h1 h3 t _x15 _x24
  have h6 : ¬ p 2 6 := fun t => c2114 h h0 h1 h3 _x23 _x15 t
  have h7 : p 1 5 := Classical.byContradiction (fun t => c989 h _x7 _x1 t h4 h6 _x18)
  have h8 : ¬ p 2 3 := fun t => c2154 h h0 h7 h3 t _x15 _x24
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1877 h _x7 t h4 h6 h8 h2)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c1893 h _x7 t h4 h5 h8 h2)
  have h11 : ¬ p 0 4 := fun t => c1162 h h9 t _x24 h0 h1 h3
  have h12 : ¬ p 1 2 := fun t => c792 h h10 h9 _x23 _x15 t h0
  have h13 : ¬ p 3 4 := fun t => c1176 h h10 h9 _x23 t h1 h0
  exact c249 h h11 _x1 h12 _x18 h2 h13
theorem c6846 (_x17 : ¬ p 2 6) (_x7 : ¬ p 0 7) (_x24 : p 4 6) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c6845 h t _x7 _x24 _x18 _x1 _x23 _x27
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c6844 h t _x7 _x24 _x18 _x1 _x23 _x27)
  have h3 : ¬ p 3 7 := fun t => c2518 h h1 h2 t _x27 _x23 _x24
  have h4 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h5 : ¬ p 4 7 := fun t => c2504 h h1 h2 h4 _x27 t _x24
  have h6 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h7 : p 0 5 := Classical.byContradiction (fun t => c1949 h _x7 t h6 _x17 h0 h5)
  have h8 : ¬ p 0 4 := fun t => c1162 h h7 t _x24 h1 h2 h4
  have h9 : ¬ p 0 3 := fun t => c1114 h h7 t h2 h1 _x24 _x23
  have h10 : p 3 6 := Classical.byContradiction (fun t => c1797 h _x7 h8 h0 _x17 t h3)
  have h11 : p 1 4 := Classical.byContradiction (fun t => c267 h h9 _x1 t h0 _x18 h3)
  have h12 : p 0 6 := Classical.byContradiction (fun t => c1795 h t h9 h3 h5 h0 _x17)
  exact c1174 h h12 h7 _x23 h11 h2 h10
theorem c6847 (_x7 : ¬ p 0 7) (_x24 : p 4 6) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c6844 h t _x7 _x24 _x18 _x1 _x23 _x27)
  have h3 : ¬ p 4 7 := fun t => c2504 h h1 h2 h0 _x27 t _x24
  have h4 : ¬ p 3 7 := fun t => c2518 h h1 h2 t _x27 _x23 _x24
  have h5 : ¬ p 2 4 := fun t => c6845 h t _x7 _x24 _x18 _x1 _x23 _x27
  have h6 : p 2 6 := Classical.byContradiction (fun t => c6846 h t _x7 _x24 _x18 _x1 _x23 _x27)
  have h7 : ¬ p 1 2 := fun t => c2084 h h2 t h6 _x24 _x23 h0
  have h8 : p 3 4 := Classical.byContradiction (fun t => c245 h _x7 _x1 h7 h5 t h4)
  have h9 : p 0 3 := Classical.byContradiction (fun t => c247 h t _x1 h7 h5 h3 h4)
  have h10 : ¬ p 2 5 := fun t => c2106 h h1 h2 h8 _x23 t h6
  have h11 : ¬ p 1 7 := fun t => c2562 h t h1 _x24 h8 h0 _x27
  have h12 : ¬ p 0 5 := fun t => c1114 h t h9 h2 h1 _x24 _x23
  exact c833 h h12 _x1 h11 h3 h5 h10
theorem c6848 (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x9 : p 1 3) (_x7 : p 0 7) (_x24 : p 4 6) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 3 7 := fun t => c2518 h h0 _x9 t _x27 _x23 _x24
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h3 : ¬ p 4 7 := fun t => c2504 h h0 _x9 h2 _x27 t _x24
  have h4 : ¬ p 0 6 := fun t => c1430 h _x7 t h0 _x9 h2 _x27
  have h5 : ¬ p 0 2 := fun t => c1906 h _x7 t _x17 _x24 _x23 _x27
  have h6 : ¬ p 1 2 := fun t => c2084 h _x9 t _x17 _x24 _x23 h2
  have h7 : p 3 6 := Classical.byContradiction (fun t => c1759 h h4 h5 _x15 h3 h1 t)
  have h8 : p 0 3 := Classical.byContradiction (fun t => c247 h t _x1 h6 _x15 h3 h1)
  exact c1978 h _x7 h8 h7 _x24 _x23 _x27
theorem c6849 (_x15 : ¬ p 2 4) (_x9 : p 1 3) (_x24 : p 4 6) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h1 : ¬ p 3 7 := fun t => c2518 h h0 _x9 t _x27 _x23 _x24
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h3 : ¬ p 4 7 := fun t => c2504 h h0 _x9 h2 _x27 t _x24
  have h4 : p 0 7 := Classical.byContradiction (fun t => c6847 h t _x24 _x18 _x1 _x23 _x27)
  have h5 : ¬ p 0 6 := fun t => c1430 h h4 t h0 _x9 h2 _x27
  have h6 : ¬ p 2 6 := fun t => c6848 h t _x15 _x9 h4 _x24 _x1 _x23 _x27
  have h7 : p 1 7 := Classical.byContradiction (fun t => c933 h h5 _x1 t h3 _x15 h6)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c919 h h5 _x1 t h3 _x18 h6)
  have h9 : p 0 3 := Classical.byContradiction (fun t => c1795 h h5 t h1 h3 _x15 h6)
  exact c1250 h h4 h9 h2 _x23 h8 h7
theorem c6850 (_x9 : p 1 3) (_x24 : p 4 6) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c6847 h t _x24 _x18 _x1 _x23 _x27)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c6709 h t _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 0 6 := fun t => c1430 h h0 t h2 _x9 h1 _x27
  have h5 : ¬ p 4 7 := fun t => c2504 h h2 _x9 h1 _x27 t _x24
  have h6 : ¬ p 3 7 := fun t => c2518 h h2 _x9 t _x27 _x23 _x24
  have h7 : p 2 4 := Classical.byContradiction (fun t => c6849 h t _x9 _x24 _x18 _x1 _x23 _x27)
  have h8 : ¬ p 2 5 := fun t => c2110 h h2 _x9 h1 t h7 _x24
  have h9 : p 0 4 := Classical.byContradiction (fun t => c1935 h h4 t h5 _x18 h8 h3)
  have h10 : p 0 3 := Classical.byContradiction (fun t => c1863 h h4 t h6 _x18 h8 h3)
  have h11 : p 1 7 := Classical.byContradiction (fun t => c1001 h h4 _x1 t _x18 h8 h3)
  exact c1236 h h9 h10 _x9 h11 _x27 _x23
theorem c6851 (_x3 : p 0 3) (_x25 : ¬ p 4 7) (_x15 : p 2 4) (_x24 : p 4 6) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c6850 h t _x24 _x18 _x1 _x23 _x27
  have h1 : p 0 7 := Classical.byContradiction (fun t => c6847 h t _x24 _x18 _x1 _x23 _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c6831 h t _x23 _x27)
  have h3 : ¬ p 5 6 := fun t => c6059 h t _x27
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : ¬ p 2 3 := fun t => c1682 h h1 _x3 t _x15 _x23 _x27
  have h6 : ¬ p 3 6 := fun t => c1978 h h1 _x3 t _x24 _x23 _x27
  have h7 : p 3 4 := Classical.byContradiction (fun t => c259 h h4 _x1 h0 t _x25 _x18)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c395 h h4 _x1 t h3 h6 h5)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c255 h t _x1 h0 h5 _x18 _x25)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c383 h h4 _x1 h0 h6 h3 t)
  exact c6336 h h1 h10 h8 h2 _x1 h7 h9 _x24 _x27
end A5.SixCert
