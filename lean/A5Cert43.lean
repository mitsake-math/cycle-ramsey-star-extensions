import A5Cert42
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c8685 (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 7 := fun t => c8682 h t _x9 _x3 _x15
  have h2 : p 1 4 := Classical.byContradiction (fun t => c8679 h t _x9 _x3 _x15)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c8664 h t _x3 _x15)
  have h4 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h5 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1393 h t _x3 _x9 _x12 h4 h0)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c8684 h t _x12 _x9 _x3 _x15)
  have h9 : ¬ p 3 6 := fun t => c1820 h h7 h6 t h8 _x15 h3
  have h10 : p 0 1 := Classical.byContradiction (fun t => c1391 h _x3 t h1 h0 h4 h9)
  have h11 : ¬ p 2 3 := fun t => c270 h h7 h10 h2 h8 t h3
  have h12 : p 2 6 := Classical.byContradiction (fun t => c2377 h h1 _x9 h11 t h4 h0)
  have h13 : ¬ p 3 7 := fun t => c1816 h h7 h6 h12 _x15 h8 t
  have h14 : ¬ p 4 7 := fun t => c920 h h6 h10 h2 t h3 h12
  have h15 : ¬ p 4 6 := fun t => c918 h h7 h10 h2 t h12 h3
  exact c2515 h h5 _x9 h13 h14 h15 h4
theorem c8686 (_x25 : p 4 7) (_x21 : p 3 6) (_x12 : p 1 6) (_x10 : p 1 4) (_x9 : ¬ p 1 3) (_x18 : p 2 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 0 7 := fun t => c976 h t h1 _x12 _x10 _x15 _x18
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : ¬ p 0 2 := fun t => c956 h h1 t _x18 _x25 _x10 _x12
  have h5 : ¬ p 2 3 := fun t => c2338 h _x12 _x10 _x25 _x18 t _x21
  exact c541 h h2 h4 h5 _x9 h3 h0
theorem c8688 (_x14 : p 2 3) (_x23 : p 4 5) (_x4 : p 0 4) (_x21 : p 3 6) (_x7 : ¬ p 0 7) (_x10 : p 1 4) (_x9 : ¬ p 1 3) (_x3 : ¬ p 0 3) (_x6 : p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 2 := fun t => c230 h _x6 _x4 _x10 t _x14 _x21
  have h2 : ¬ p 2 5 := fun t => c1614 h _x6 _x4 _x23 t _x14 _x21
  exact c565 h _x7 _x3 _x9 h1 h2 h0
theorem c8689 (_x9 : ¬ p 1 3) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 7 := Classical.byContradiction (fun t => c8664 h t _x3 _x15)
  have h2 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c8679 h t _x9 _x3 _x15)
  have h6 : ¬ p 1 7 := fun t => c8682 h t _x9 _x3 _x15
  have h7 : p 1 6 := Classical.byContradiction (fun t => c8685 h t _x9 _x3 _x15)
  have h8 : ¬ p 0 7 := fun t => c976 h t h4 h7 h5 _x15 h1
  have h9 : p 3 6 := Classical.byContradiction (fun t => c1405 h h8 _x3 t h2 h3 h6)
  have h10 : ¬ p 4 7 := fun t => c8686 h t h9 h7 h5 _x9 h1 _x15
  have h11 : p 0 4 := Classical.byContradiction (fun t => c1231 h t _x3 _x9 h3 h0 h10)
  have h12 : p 4 5 := Classical.byContradiction (fun t => c1229 h h8 _x3 _x9 h3 t h10)
  have h13 : ¬ p 2 3 := fun t => c8688 h t h12 h11 h9 h8 h5 _x9 _x3 h4
  have h14 : p 1 2 := Classical.byContradiction (fun t => c573 h h8 _x3 h13 t h3 h0)
  have h15 : p 2 5 := Classical.byContradiction (fun t => c577 h h8 _x3 h13 t h3 h6)
  exact c776 h h4 h11 h12 h15 h14 h7
theorem c8690 (_x14 : ¬ p 2 3) (_x21 : p 3 6) (_x10 : p 1 4) (_x7 : ¬ p 0 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c8689 h t _x3 _x15)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : ¬ p 0 2 := fun t => c190 h h2 t _x15 _x10 h1 _x21
  have h4 : p 2 7 := Classical.byContradiction (fun t => c8664 h t _x3 _x15)
  have h5 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h6 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h7 : p 1 2 := Classical.byContradiction (fun t => c573 h _x7 _x3 _x14 t h6 h0)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c1849 h _x7 _x3 _x14 t h5 h0)
  have h9 : ¬ p 0 4 := fun t => c234 h h2 t _x15 h7 h1 _x21
  have h10 : ¬ p 4 7 := fun t => c2316 h _x10 h1 _x21 h8 h4 t
  have h11 : p 2 5 := Classical.byContradiction (fun t => c1687 h h9 _x3 _x14 t h0 h10)
  have h12 : p 3 5 := Classical.byContradiction (fun t => c1639 h h9 h3 _x14 t h0 h10)
  have h13 : ¬ p 0 5 := fun t => c474 h h2 t h11 h7 h1 _x21
  have h14 : ¬ p 1 6 := fun t => c2130 h t _x10 _x15 h11 h12 _x21
  have h15 : ¬ p 4 6 := fun t => c2112 h _x10 h1 h12 h11 h8 t
  exact c1485 h _x7 h13 h6 h14 h15 h10
theorem c8691 (_x12 : ¬ p 1 6) (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x2 : ¬ p 0 2) (_x21 : p 3 6) (_x10 : p 1 4) (_x7 : ¬ p 0 7) (_x9 : p 1 3) (_x18 : p 2 7) (_x26 : ¬ p 5 6) (_x11 : ¬ p 1 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c1017 h _x7 _x2 t _x12 _x11 h0)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c1455 h _x4 _x1 _x12 _x26 h0 t)
  exact c2316 h _x10 _x9 _x21 h1 _x18 h2
theorem c8692 (_x4 : ¬ p 0 4) (_x21 : p 3 6) (_x10 : p 1 4) (_x7 : ¬ p 0 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c8690 h t _x21 _x10 _x7 _x3 _x15)
  have h3 : ¬ p 0 1 := fun t => c146 h h1 t _x10 _x15 h2 _x21
  have h4 : p 1 3 := Classical.byContradiction (fun t => c8689 h t _x3 _x15)
  have h5 : ¬ p 0 2 := fun t => c190 h h1 t _x15 _x10 h4 _x21
  have h6 : p 2 7 := Classical.byContradiction (fun t => c8664 h t _x3 _x15)
  have h7 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h8 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h9 : p 1 6 := Classical.byContradiction (fun t => c8691 h t _x4 h3 h5 _x21 _x10 _x7 h4 h6 h7 h8)
  have h10 : ¬ p 3 7 := fun t => c2328 h h9 _x10 _x15 h6 t _x21
  have h11 : ¬ p 4 7 := fun t => c2338 h h9 _x10 t h6 h2 _x21
  have h12 : p 2 6 := Classical.byContradiction (fun t => c1839 h _x3 h5 t h7 h0 h10)
  have h13 : p 4 5 := Classical.byContradiction (fun t => c1207 h _x3 h3 h8 t h11 h10)
  have h14 : p 3 5 := Classical.byContradiction (fun t => c1203 h _x4 h3 h8 t h10 h11)
  exact c2144 h h9 _x10 h13 h14 h2 h12
theorem c8693 (_x21 : p 3 6) (_x10 : p 1 4) (_x7 : ¬ p 0 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c8689 h t _x3 _x15)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c8664 h t _x3 _x15)
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 0 2 := fun t => c190 h h4 t _x15 _x10 h1 _x21
  have h6 : p 0 4 := Classical.byContradiction (fun t => c8692 h t _x21 _x10 _x7 _x3 _x15)
  have h7 : ¬ p 1 2 := fun t => c234 h h4 h6 _x15 t h1 _x21
  have h8 : ¬ p 3 7 := fun t => c1800 h h4 h6 _x15 h2 t _x21
  exact c535 h _x3 h5 h7 h3 h0 h8
theorem c8694 (_x10 : p 1 4) (_x7 : ¬ p 0 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c8689 h t _x3 _x15)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c8664 h t _x3 _x15)
  have h3 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h4 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 3 6 := fun t => c8693 h t _x10 _x7 _x3 _x15
  have h7 : p 1 7 := Classical.byContradiction (fun t => c1405 h _x7 _x3 h6 h3 h4 t)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c1401 h _x7 _x3 h6 t h4 h0)
  have h9 : ¬ p 0 4 := fun t => c964 h h5 t _x15 h2 h7 h8
  have h10 : p 4 7 := Classical.byContradiction (fun t => c1983 h h9 _x3 h6 h3 h0 t)
  have h11 : p 3 4 := Classical.byContradiction (fun t => c1993 h _x7 h9 t h6 h3 h0)
  have h12 : ¬ p 0 2 := fun t => c956 h h5 t h2 h10 _x10 h8
  have h13 : ¬ p 2 6 := fun t => c2312 h h8 h1 h11 h10 h2 t
  have h14 : p 1 2 := Classical.byContradiction (fun t => c415 h _x3 h12 t h4 h3 h6)
  have h15 : p 3 5 := Classical.byContradiction (fun t => c1833 h _x7 h12 h13 h6 t h0)
  have h16 : p 2 5 := Classical.byContradiction (fun t => c1857 h _x7 _x3 h6 h13 t h0)
  exact c2186 h h7 h14 h16 h15 h11 h10
theorem c8695 (_x21 : ¬ p 3 6) (_x7 : ¬ p 0 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 4 := fun t => c8694 h t _x7 _x3 _x15
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : ¬ p 1 6 := fun t => c8671 h _x21 t _x7 h1 _x3 _x15
  exact c1401 h _x7 _x3 _x21 h3 h2 h0
theorem c8696 (_x12 : ¬ p 1 6) (_x7 : ¬ p 0 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 6 := Classical.byContradiction (fun t => c8695 h t _x7 _x3 _x15)
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : ¬ p 1 4 := fun t => c8694 h t _x7 _x3 _x15
  have h4 : p 3 4 := Classical.byContradiction (fun t => c1237 h _x7 _x3 t h3 h2 h0)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c8689 h t _x3 _x15)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c8664 h t _x3 _x15)
  have h7 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h8 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c1465 h _x7 t h3 _x12 h7 h0)
  have h10 : ¬ p 1 2 := fun t => c234 h h8 h9 _x15 t h5 h1
  have h11 : ¬ p 3 7 := fun t => c1800 h h8 h9 _x15 h6 t h1
  have h12 : p 2 3 := Classical.byContradiction (fun t => c573 h _x7 _x3 t h10 h2 h0)
  have h13 : p 0 2 := Classical.byContradiction (fun t => c1009 h _x7 t h10 _x12 h7 h0)
  have h14 : p 0 1 := Classical.byContradiction (fun t => c1383 h _x3 t _x12 h7 h0 h11)
  have h15 : ¬ p 4 7 := fun t => c1810 h h8 h9 t h6 h12 h1
  have h16 : ¬ p 2 6 := fun t => c138 h h8 h14 h5 h4 _x15 t
  have h17 : ¬ p 4 6 := fun t => c144 h h13 h14 h5 h1 t _x15
  exact c2435 h h2 h10 h16 h17 h15 h0
theorem c8697 (_x7 : ¬ p 0 7) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c8689 h t _x3 _x15)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c8664 h t _x3 _x15)
  have h3 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h4 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 1 4 := fun t => c8694 h t _x7 _x3 _x15
  have h7 : p 3 4 := Classical.byContradiction (fun t => c1237 h _x7 _x3 t h6 h4 h0)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c8695 h t _x7 _x3 _x15)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c8696 h t _x7 _x3 _x15)
  have h10 : ¬ p 0 2 := fun t => c194 h h5 t _x15 h7 h1 h9
  have h11 : ¬ p 1 7 := fun t => c2348 h t h9 h8 h7 _x15 h2
  have h12 : p 2 6 := Classical.byContradiction (fun t => c1021 h _x7 h10 t h3 h4 h11)
  have h13 : ¬ p 4 7 := fun t => c2312 h h9 h1 h7 t h2 h12
  have h14 : ¬ p 0 1 := fun t => c138 h h5 t h1 h7 _x15 h12
  have h15 : p 3 5 := Classical.byContradiction (fun t => c1245 h _x7 _x3 t h4 h6 h13)
  have h16 : p 2 5 := Classical.byContradiction (fun t => c861 h _x7 h10 t h4 h6 h13)
  have h17 : p 4 6 := Classical.byContradiction (fun t => c1445 h _x7 h14 h4 h3 t h13)
  exact c2110 h h9 h1 h15 h16 _x15 h17
theorem c8698 (_x12 : p 1 6) (_x21 : p 3 6) (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c8689 h t _x3 _x15)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c8697 h t _x3 _x15)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c8664 h t _x3 _x15)
  have h5 : ¬ p 1 2 := fun t => c670 h h3 h2 _x21 h1 t h4
  have h6 : ¬ p 3 4 := fun t => c1820 h h3 h2 _x21 t _x15 h4
  have h7 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h8 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h9 : ¬ p 2 3 := fun t => c664 h h3 h2 _x12 h1 t h4
  have h10 : p 2 6 := Classical.byContradiction (fun t => c2135 h h8 _x10 h6 h9 t h7)
  have h11 : p 4 6 := Classical.byContradiction (fun t => c2043 h h8 h5 h9 h6 t h7)
  have h12 : p 4 7 := Classical.byContradiction (fun t => c2163 h h8 h5 h9 h6 t h0)
  have h13 : ¬ p 0 1 := fun t => c922 h h3 t _x12 h10 _x15 h12
  have h14 : ¬ p 1 7 := fun t => c2318 h t h1 _x21 h11 _x15 h4
  have h15 : p 2 5 := Classical.byContradiction (fun t => c525 h _x3 h13 h14 h0 t h9)
  have h16 : p 4 5 := Classical.byContradiction (fun t => c1223 h _x3 h13 h14 h0 t h6)
  exact c1960 h h3 h2 h10 h15 h16 h12
theorem c8699 (_x21 : p 3 6) (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c8697 h t _x3 _x15)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c8664 h t _x3 _x15)
  have h3 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 3 4 := fun t => c1820 h h1 h4 _x21 t _x15 h2
  have h6 : ¬ p 1 6 := fun t => c8698 h t _x21 _x10 _x3 _x15
  have h7 : p 3 7 := Classical.byContradiction (fun t => c2523 h h6 _x10 h5 t h0 h3)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1119 h t _x3 h5 _x10 h6 h3)
  have h9 : ¬ p 0 4 := fun t => c1800 h h4 t _x15 h2 h7 _x21
  have h10 : ¬ p 2 5 := fun t => c1872 h h4 h8 t h2 h7 _x21
  have h11 : ¬ p 2 6 := fun t => c5567 h h6 h2 h0 _x21 h9 _x10 t h8 h3 _x3
  have h12 : p 3 5 := Classical.byContradiction (fun t => c1131 h h9 _x3 t h3 h6 _x10)
  have h13 : p 0 2 := Classical.byContradiction (fun t => c747 h h9 t h10 h3 h6 _x10)
  have h14 : p 4 7 := Classical.byContradiction (fun t => c2467 h h6 _x10 t h0 h10 h11)
  exact c1654 h h8 h13 _x15 h14 h7 h12
theorem c8700 (_x19 : ¬ p 3 4) (_x17 : ¬ p 2 6) (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h3 : ¬ p 3 6 := fun t => c8699 h t _x10 _x3 _x15
  have h4 : p 0 4 := Classical.byContradiction (fun t => c1139 h t _x3 h3 h2 h1 _x10)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c8697 h t _x3 _x15)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c8689 h t _x3 _x15)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c2521 h t _x10 _x19 h3 h2 h0)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c2135 h h1 _x10 _x19 t _x17 h2)
  exact c356 h h5 h4 _x15 h8 h6 h7
theorem c8701 (_x17 : ¬ p 2 6) (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h3 : ¬ p 3 6 := fun t => c8699 h t _x10 _x3 _x15
  have h4 : p 0 4 := Classical.byContradiction (fun t => c1139 h t _x3 h3 h2 h1 _x10)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c8697 h t _x3 _x15)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c8689 h t _x3 _x15)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c8664 h t _x3 _x15)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c8700 h t _x17 _x10 _x3 _x15)
  have h9 : ¬ p 0 1 := fun t => c258 h h5 t h6 h8 _x15 h7
  have h10 : p 1 7 := Classical.byContradiction (fun t => c1391 h _x3 h9 t h0 h2 h3)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c393 h _x3 h9 h1 h2 _x17 t)
  exact c356 h h5 h4 _x15 h11 h6 h10
theorem c8702 (_x19 : p 3 4) (_x12 : ¬ p 1 6) (_x17 : p 2 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c8697 h t _x3 _x15)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c8689 h t _x3 _x15)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c8664 h t _x3 _x15)
  have h4 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 0 1 := fun t => c258 h h1 t h2 _x19 _x15 h3
  have h7 : ¬ p 3 7 := fun t => c1816 h h1 h5 _x17 _x15 _x19 t
  exact c1383 h _x3 h6 _x12 h4 h0 h7
theorem c8703 (_x25 : p 4 7) (_x12 : ¬ p 1 6) (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c8689 h t _x3 _x15)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c8701 h t _x10 _x3 _x15)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c8697 h t _x3 _x15)
  have h5 : ¬ p 3 6 := fun t => c8699 h t _x10 _x3 _x15
  have h6 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h7 : ¬ p 3 4 := fun t => c8702 h t _x12 h3 _x3 _x15
  have h8 : p 1 7 := Classical.byContradiction (fun t => c2521 h t _x10 h7 h5 h6 h0)
  have h9 : ¬ p 2 3 := fun t => c668 h h4 h1 h3 t h2 h8
  have h10 : p 3 7 := Classical.byContradiction (fun t => c2523 h _x12 _x10 h7 t h0 h6)
  have h11 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h12 : ¬ p 0 1 := fun t => c934 h h1 t h8 _x25 _x15 h3
  have h13 : ¬ p 0 2 := fun t => c5619 h _x25 h10 h2 h6 t
  exact c395 h h13 h12 h11 h6 h5 h9
theorem c8704 (_x12 : ¬ p 1 6) (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c8701 h t _x10 _x3 _x15)
  have h2 : ¬ p 3 6 := fun t => c8699 h t _x10 _x3 _x15
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : ¬ p 3 4 := fun t => c8702 h t _x12 h1 _x3 _x15
  have h5 : ¬ p 4 7 := fun t => c8703 h t _x12 _x10 _x3 _x15
  exact c2555 h _x12 h3 h0 h5 h4 h2
theorem c8705 (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c8697 h t _x3 _x15)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c8689 h t _x3 _x15)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c8664 h t _x3 _x15)
  have h4 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h5 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h6 : ¬ p 3 6 := fun t => c8699 h t _x10 _x3 _x15
  have h7 : p 0 4 := Classical.byContradiction (fun t => c1139 h t _x3 h6 h4 h5 _x10)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c8701 h t _x10 _x3 _x15)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c8704 h t _x10 _x3 _x15)
  have h10 : ¬ p 1 7 := fun t => c962 h h1 h7 _x15 h8 h9 t
  have h11 : p 3 4 := Classical.byContradiction (fun t => c2521 h h10 _x10 t h6 h4 h0)
  have h12 : p 0 1 := Classical.byContradiction (fun t => c1391 h _x3 t h10 h0 h4 h6)
  exact c258 h h1 h12 h2 h11 _x15 h3
theorem c8706 (_x21 : ¬ p 3 6) (_x17 : p 2 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c8664 h t _x3 _x15)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c8697 h t _x3 _x15)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c8705 h t _x3 _x15)
  have h5 : ¬ p 1 6 := fun t => c976 h h3 h1 t h4 _x15 h2
  have h6 : ¬ p 3 4 := fun t => c8702 h t h5 _x17 _x3 _x15
  have h7 : ¬ p 1 7 := fun t => c980 h h3 h1 _x17 _x15 h4 t
  have h8 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h9 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h10 : p 0 1 := Classical.byContradiction (fun t => c1391 h _x3 t h7 h0 h8 _x21)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c2555 h h5 h9 h0 t h6 _x21)
  exact c920 h h1 h10 h4 h11 h2 _x17
theorem c8707 (_x17 : p 2 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c8664 h t _x3 _x15)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c8697 h t _x3 _x15)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c8705 h t _x3 _x15)
  have h4 : ¬ p 1 6 := fun t => c976 h h2 h0 t h3 _x15 h1
  have h5 : p 1 3 := Classical.byContradiction (fun t => c8689 h t _x3 _x15)
  have h6 : ¬ p 1 7 := fun t => c980 h h2 h0 _x17 _x15 h3 t
  have h7 : ¬ p 3 4 := fun t => c8702 h t h4 _x17 _x3 _x15
  have h8 : p 3 6 := Classical.byContradiction (fun t => c8706 h t _x17 _x3 _x15)
  have h9 : ¬ p 4 7 := fun t => c1362 h h2 h0 h8 h5 h3 t
  have h10 : ¬ p 1 2 := fun t => c670 h h2 h0 h8 h5 t h1
  have h11 : ¬ p 0 2 := fun t => c190 h h0 t _x15 h3 h5 h8
  exact c299 h _x3 h11 h10 h6 h9 h7
theorem c8708 (_x21 : p 3 6) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 6 := fun t => c8707 h t _x3 _x15
  have h2 : p 1 4 := Classical.byContradiction (fun t => c8705 h t _x3 _x15)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c8697 h t _x3 _x15)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c8689 h t _x3 _x15)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c8664 h t _x3 _x15)
  have h6 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h7 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h8 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h9 : ¬ p 3 4 := fun t => c1820 h h3 h8 _x21 t _x15 h5
  have h10 : ¬ p 4 7 := fun t => c1362 h h3 h8 _x21 h4 h2 t
  have h11 : p 2 5 := Classical.byContradiction (fun t => c8623 h h3 t _x21 h4 h5 h2 _x3 _x15)
  have h12 : ¬ p 0 2 := fun t => c190 h h8 t _x15 h2 h4 _x21
  have h13 : p 0 4 := Classical.byContradiction (fun t => c1911 h t h12 h1 h6 h0 h10)
  have h14 : p 0 1 := Classical.byContradiction (fun t => c1211 h _x3 t h7 h0 h10 h9)
  have h15 : p 2 3 := Classical.byContradiction (fun t => c2571 h h1 t h9 h10 h0 h6)
  have h16 : ¬ p 4 5 := fun t => c16 h h13 h14 h4 h15 h11 t
  exact c1559 h _x3 h12 h1 h6 h16 h9
theorem c8709 (_x2 : ¬ p 0 2) (_x19 : ¬ p 3 4) (_x21 : ¬ p 3 6) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x10 : p 1 4) (_x18 : p 2 7) (_x26 : ¬ p 5 6) (_x3 : ¬ p 0 3) (_x11 : ¬ p 1 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 2 := Classical.byContradiction (fun t => c415 h _x3 _x2 t _x11 _x26 _x21)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c1559 h _x3 _x2 _x17 _x26 t _x19)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c439 h _x3 _x2 _x17 _x12 _x11 t)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c1839 h _x3 _x2 _x17 _x26 h0 t)
  exact c2200 h _x10 h1 _x18 h4 h3 h2
theorem c8710 (_x19 : ¬ p 3 4) (_x21 : ¬ p 3 6) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x10 : p 1 4) (_x7 : p 0 7) (_x9 : p 1 3) (_x18 : p 2 7) (_x26 : ¬ p 5 6) (_x3 : ¬ p 0 3) (_x11 : ¬ p 1 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c2555 h _x12 _x11 h0 t _x19 _x21)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c8709 h t _x19 _x21 _x17 _x12 _x10 _x18 _x26 _x3 _x11)
  have h3 : ¬ p 3 7 := fun t => c5619 h h1 t _x9 _x26 h2
  have h4 : ¬ p 2 3 := fun t => c302 h _x7 h2 t _x9 _x10 h1
  exact c2411 h _x12 _x11 h0 h3 h4 _x17
theorem c8711 (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : ¬ p 5 6 := fun t => c8629 h t _x3 _x15
  have h4 : p 2 7 := Classical.byContradiction (fun t => c8664 h t _x3 _x15)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c8689 h t _x3 _x15)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c8697 h t _x3 _x15)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c8705 h t _x3 _x15)
  have h8 : ¬ p 1 6 := fun t => c976 h h6 h2 t h7 _x15 h4
  have h9 : ¬ p 2 6 := fun t => c8707 h t _x3 _x15
  have h10 : ¬ p 3 6 := fun t => c8708 h t _x3 _x15
  have h11 : p 3 4 := Classical.byContradiction (fun t => c8710 h t h10 h9 h8 h7 h6 h5 h4 h3 _x3 h1)
  have h12 : ¬ p 0 1 := fun t => c258 h h6 t h5 h11 _x15 h4
  have h13 : p 1 7 := Classical.byContradiction (fun t => c1391 h _x3 h12 t h0 h3 h10)
  have h14 : p 2 3 := Classical.byContradiction (fun t => c393 h _x3 h12 h1 h3 h9 t)
  have h15 : p 2 5 := Classical.byContradiction (fun t => c387 h _x3 h12 h1 t h9 h10)
  have h16 : ¬ p 4 6 := fun t => c1368 h h6 h2 t h11 h5 h13
  have h17 : ¬ p 0 4 := fun t => c352 h h6 t h7 h5 h14 h4
  have h18 : ¬ p 3 5 := fun t => c2258 h h13 h7 h11 t h15 h4
  exact c1127 h h17 _x3 h18 h1 h8 h16
theorem c8712 (_x7 : p 0 7) (_x18 : p 2 7) (_x19 : p 3 4) (_x21 : ¬ p 3 6) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 1 2 := fun t => c342 h _x7 h1 _x19 _x10 t _x18
  have h6 : ¬ p 1 3 := fun t => c330 h _x7 h1 t _x10 _x15 _x18
  have h7 : p 3 7 := Classical.byContradiction (fun t => c2363 h h3 h5 _x17 _x21 t h0)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c441 h t h2 _x17 _x21 h6 h3)
  have h9 : ¬ p 4 6 := fun t => c1792 h h4 h1 h7 _x18 _x15 t
  have h10 : ¬ p 0 1 := fun t => c268 h h1 t _x10 _x15 _x18 h7
  have h11 : ¬ p 4 5 := fun t => c1710 h h8 h1 h7 _x18 _x15 t
  exact c703 h h2 h10 h3 h11 h9 _x17
theorem c8713 (_x18 : p 2 7) (_x19 : p 3 4) (_x21 : ¬ p 3 6) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 0 7 := fun t => c8712 h t _x18 _x19 _x21 _x17 _x10 _x15
  have h6 : p 1 6 := Classical.byContradiction (fun t => c1017 h h5 h2 _x17 t h3 h0)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c1833 h h5 h2 _x17 _x21 t h0)
  have h8 : ¬ p 2 3 := fun t => c218 h h4 h1 t _x15 _x10 h6
  have h9 : ¬ p 1 2 := fun t => c224 h h4 h1 _x19 _x15 t h6
  have h10 : ¬ p 4 5 := fun t => c1130 h h4 h1 h7 t _x10 h6
  have h11 : p 5 6 := Classical.byContradiction (fun t => c1825 h h5 h2 h8 _x21 t h0)
  have h12 : p 4 6 := Classical.byContradiction (fun t => c2049 h h3 h9 h8 _x21 t h10)
  have h13 : p 3 7 := Classical.byContradiction (fun t => c2363 h h3 h9 _x17 _x21 t h0)
  exact c2606 h _x18 _x15 h12 h11 h7 h13
theorem c8714 (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x21 : ¬ p 3 6) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c1017 h _x7 h2 _x17 t h3 h0)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c1833 h _x7 h2 _x17 _x21 t h0)
  have h7 : ¬ p 2 3 := fun t => c218 h h4 h1 t _x15 _x10 h5
  have h8 : ¬ p 1 2 := fun t => c224 h h4 h1 _x19 _x15 t h5
  have h9 : ¬ p 4 5 := fun t => c1130 h h4 h1 h6 t _x10 h5
  have h10 : p 5 6 := Classical.byContradiction (fun t => c1825 h _x7 h2 h7 _x21 t h0)
  have h11 : p 3 7 := Classical.byContradiction (fun t => c2363 h h3 h8 _x17 _x21 t h0)
  have h12 : p 4 7 := Classical.byContradiction (fun t => c845 h _x7 h2 h8 h3 h9 t)
  exact c2536 h h5 _x10 h12 h11 h6 h10
theorem c8715 (_x22 : p 3 7) (_x19 : p 3 4) (_x21 : ¬ p 3 6) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c8714 h t _x19 _x21 _x17 _x10 _x15)
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : ¬ p 2 7 := fun t => c8713 h t _x19 _x21 _x17 _x10 _x15
  have h4 : p 1 3 := Classical.byContradiction (fun t => c2387 h h2 t _x21 _x17 h3 h0)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h6 : ¬ p 0 2 := fun t => c5541 h h5 t
  have h7 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h8 : ¬ p 1 6 := fun t => c1360 h h1 h7 t _x10 _x19 _x22
  have h9 : ¬ p 4 6 := fun t => c1366 h h1 h7 t _x10 h4 _x22
  have h10 : p 2 3 := Classical.byContradiction (fun t => c2409 h h8 h2 h0 h3 t _x21)
  have h11 : ¬ p 0 1 := fun t => c266 h h1 t _x10 _x15 h10 _x22
  have h12 : p 5 6 := Classical.byContradiction (fun t => c999 h h6 h11 h8 t h0 h3)
  have h13 : p 4 5 := Classical.byContradiction (fun t => c703 h h6 h11 h2 t h9 _x17)
  exact c1106 h h7 h5 h4 _x10 h13 h12
theorem c8716 (_x19 : p 3 4) (_x21 : ¬ p 3 6) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 2 7 := fun t => c8713 h t _x19 _x21 _x17 _x10 _x15
  have h6 : ¬ p 3 7 := fun t => c8715 h t _x19 _x21 _x17 _x10 _x15
  have h7 : p 1 2 := Classical.byContradiction (fun t => c2363 h h3 t _x17 _x21 h6 h0)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1835 h t h2 _x17 _x21 h6 h0)
  have h9 : ¬ p 1 6 := fun t => c224 h h4 h1 _x19 _x15 h7 t
  have h10 : ¬ p 2 5 := fun t => c102 h h8 h1 _x19 _x10 h7 t
  exact c2399 h h9 h3 h10 h5 h6 _x21
theorem c8717 (_x12 : ¬ p 1 6) (_x8 : p 1 2) (_x22 : ¬ p 3 7) (_x19 : ¬ p 3 4) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c2411 h _x12 h2 h0 _x22 t _x17)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c2553 h _x12 h2 h0 _x22 _x19 t)
  exact c214 h h3 h1 h4 _x8 _x10 h5
theorem c8718 (_x22 : ¬ p 3 7) (_x21 : ¬ p 3 6) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 4 := fun t => c8716 h t _x21 _x17 _x10 _x15
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c2363 h h4 t _x17 _x21 _x22 h0)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c1835 h t h3 _x17 _x21 _x22 h0)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c8717 h t h6 _x22 h1 _x17 _x10 _x15)
  have h9 : ¬ p 2 3 := fun t => c218 h h5 h2 t _x15 _x10 h8
  have h10 : ¬ p 2 5 := fun t => c788 h h5 h7 t _x15 _x10 h8
  have h11 : ¬ p 4 5 := fun t => c792 h h5 h7 t _x15 h6 h8
  have h12 : p 0 1 := Classical.byContradiction (fun t => c515 h h3 t h4 h0 _x22 h9)
  have h13 : p 4 6 := Classical.byContradiction (fun t => c2625 h _x17 h10 h0 _x22 h1 t)
  have h14 : p 1 7 := Classical.byContradiction (fun t => c2397 h t h4 h10 _x17 _x21 _x22)
  have h15 : p 2 7 := Classical.byContradiction (fun t => c2629 h t _x17 _x21 h1 h11 h0)
  exact c930 h h5 h12 h14 h15 _x15 h13
theorem c8719 (_x12 : p 1 6) (_x21 : ¬ p 3 6) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c8718 h t _x21 _x17 _x10 _x15)
  have h2 : ¬ p 3 4 := fun t => c8716 h t _x21 _x17 _x10 _x15
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 2 3 := fun t => c218 h h5 h3 t _x15 _x10 _x12
  have h7 : ¬ p 4 7 := fun t => c1340 h h5 h3 h1 t _x10 _x12
  have h8 : p 2 5 := Classical.byContradiction (fun t => c2627 h _x17 t h0 h7 h2 _x21)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1635 h t h4 h6 h2 h7 h0)
  exact c788 h h5 h9 h8 _x15 _x10 _x12
theorem c8720 (_x14 : ¬ p 2 3) (_x12 : ¬ p 1 6) (_x22 : p 3 7) (_x19 : ¬ p 3 4) (_x21 : ¬ p 3 6) (_x17 : ¬ p 2 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 2 7 := Classical.byContradiction (fun t => c2409 h _x12 h3 h0 t _x14 _x21)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c427 h t h2 _x14 _x21 _x12 h3)
  have h6 : p 4 5 := Classical.byContradiction (fun t => c2159 h _x12 h3 t _x19 _x14 _x17)
  exact c1710 h h5 h1 _x22 h4 _x15 h6
theorem c8721 (_x21 : ¬ p 3 6) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : ¬ p 3 4 := fun t => c8716 h t _x21 _x17 _x10 _x15
  have h5 : p 3 7 := Classical.byContradiction (fun t => c8718 h t _x21 _x17 _x10 _x15)
  have h6 : ¬ p 1 6 := fun t => c8719 h t _x21 _x17 _x10 _x15
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1017 h t h2 _x17 h6 h3 h0)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c2555 h h6 h3 h0 t h4 _x21)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c8720 h t h6 h5 h4 _x21 _x17 _x15)
  have h10 : ¬ p 0 1 := fun t => c266 h h7 t _x10 _x15 h9 h5
  have h11 : ¬ p 1 7 := fun t => c338 h h7 h1 h9 _x15 _x10 t
  have h12 : p 3 5 := Classical.byContradiction (fun t => c391 h h2 h10 h3 t _x21 _x17)
  have h13 : p 0 5 := Classical.byContradiction (fun t => c1019 h t h2 _x17 h6 h11 h0)
  exact c1746 h h7 h13 h12 h9 _x15 h8
theorem c8722 (_x14 : p 2 3) (_x7 : p 0 7) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x15 : p 2 4) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c8721 h t _x17 _x10 _x15)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 4 7 := fun t => c1818 h _x7 h3 h0 _x14 _x15 t
  have h5 : ¬ p 0 1 := fun t => c146 h h3 t _x10 _x15 _x14 h0
  have h6 : ¬ p 4 6 := fun t => c1822 h _x7 h3 t _x15 _x14 _x22
  have h7 : ¬ p 1 7 := fun t => c338 h _x7 h1 _x14 _x15 _x10 t
  exact c935 h h2 h5 h7 h4 h6 _x17
theorem c8723 (_x25 : ¬ p 4 7) (_x23 : p 4 5) (_x14 : ¬ p 2 3) (_x7 : p 0 7) (_x12 : ¬ p 1 6) (_x19 : ¬ p 3 4) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x6 : p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c2571 h _x17 _x14 _x19 _x25 h0 t)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c2341 h t _x12 _x17 _x14 _x19 _x25)
  exact c1512 h _x7 _x6 h1 _x23 _x10 h2
theorem c8724 (_x12 : ¬ p 1 6) (_x22 : p 3 7) (_x19 : ¬ p 3 4) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 6 := Classical.byContradiction (fun t => c8721 h t _x17 _x10 _x15)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1017 h t h3 _x17 _x12 h4 h0)
  have h7 : ¬ p 2 3 := fun t => c8722 h t h6 _x22 _x17 _x10 _x15
  have h8 : p 4 5 := Classical.byContradiction (fun t => c2159 h _x12 h4 t _x19 h7 _x17)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c8723 h t h8 h7 h6 _x12 _x19 _x17 _x10 h5)
  have h10 : ¬ p 1 3 := fun t => c1362 h h6 h5 h1 t _x10 h9
  have h11 : ¬ p 0 1 := fun t => c1304 h h5 t _x10 h9 _x22 h1
  have h12 : ¬ p 5 6 := fun t => c1986 h h5 h2 _x22 h9 h8 t
  have h13 : ¬ p 3 5 := fun t => c2032 h h6 h5 h1 t h8 h9
  exact c379 h h3 h11 h10 h13 h12 _x17
theorem c8725 (_x22 : p 3 7) (_x19 : ¬ p 3 4) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c8724 h t _x22 _x19 _x17 _x10 _x15)
  have h6 : ¬ p 2 3 := fun t => c218 h h4 h1 t _x15 _x10 h5
  have h7 : ¬ p 4 7 := fun t => c1340 h h4 h1 _x22 t _x10 h5
  have h8 : p 5 6 := Classical.byContradiction (fun t => c2571 h _x17 h6 _x19 h7 h0 t)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1635 h t h2 h6 _x19 h7 h0)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c2163 h h3 t h6 _x19 h7 h0)
  have h11 : ¬ p 0 4 := fun t => c768 h h9 t _x15 h10 h5 h8
  have h12 : ¬ p 1 7 := fun t => c1410 h h9 h1 _x22 t h5 h8
  have h13 : ¬ p 2 5 := fun t => c788 h h4 h9 t _x15 _x10 h5
  exact c863 h h11 h2 h13 h3 h12 h7
theorem c8726 (_x25 : ¬ p 4 7) (_x12 : p 1 6) (_x19 : ¬ p 3 4) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 3 7 := fun t => c8725 h t _x19 _x17 _x10 _x15
  have h4 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 2 3 := fun t => c218 h h5 h1 t _x15 _x10 _x12
  have h7 : p 0 1 := Classical.byContradiction (fun t => c515 h h2 t h4 h0 h3 h6)
  have h8 : p 5 6 := Classical.byContradiction (fun t => c2571 h _x17 h6 _x19 _x25 h0 t)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1635 h t h2 h6 _x19 _x25 h0)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c2163 h h4 t h6 _x19 _x25 h0)
  have h11 : ¬ p 0 4 := fun t => c768 h h9 t _x15 h10 _x12 h8
  have h12 : ¬ p 2 5 := fun t => c686 h h5 h7 _x10 _x15 t h8
  exact c1665 h h11 h2 h12 h0 h3 _x19
theorem c8727 (_x12 : p 1 6) (_x19 : ¬ p 3 4) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 7 := fun t => c8725 h t _x19 _x17 _x10 _x15
  have h2 : p 3 6 := Classical.byContradiction (fun t => c8721 h t _x17 _x10 _x15)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : ¬ p 2 3 := fun t => c218 h h6 h3 t _x15 _x10 _x12
  have h8 : p 4 7 := Classical.byContradiction (fun t => c8726 h t _x12 _x19 _x17 _x10 _x15)
  have h9 : ¬ p 0 7 := fun t => c1330 h t h3 h2 _x12 _x10 h8
  have h10 : p 4 6 := Classical.byContradiction (fun t => c1765 h h9 h4 _x17 t _x19 h1)
  have h11 : p 1 3 := Classical.byContradiction (fun t => c541 h h9 h4 h7 t h5 h0)
  have h12 : p 4 5 := Classical.byContradiction (fun t => c1633 h h9 h4 h7 _x19 t h0)
  have h13 : ¬ p 1 7 := fun t => c1324 h h6 h3 h11 t h8 h10
  have h14 : ¬ p 5 6 := fun t => c1106 h h6 h3 h11 _x10 h12 t
  exact c1021 h h9 h4 _x17 h14 h5 h13
theorem c8728 (_x19 : ¬ p 3 4) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 6 := Classical.byContradiction (fun t => c8721 h t _x17 _x10 _x15)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 3 7 := fun t => c8725 h t _x19 _x17 _x10 _x15
  have h7 : ¬ p 1 6 := fun t => c8727 h t _x19 _x17 _x10 _x15
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1017 h t h3 _x17 h7 h4 h0)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c2411 h h7 h4 h0 h6 t _x17)
  have h10 : p 4 6 := Classical.byContradiction (fun t => c2553 h h7 h4 h0 h6 _x19 t)
  have h11 : ¬ p 1 2 := fun t => c8717 h h7 t h6 _x19 _x17 _x10 _x15
  have h12 : ¬ p 4 7 := fun t => c1818 h h8 h5 h1 h9 _x15 t
  have h13 : ¬ p 0 1 := fun t => c146 h h5 t _x10 _x15 h9 h1
  have h14 : ¬ p 2 7 := fun t => c1790 h h8 h2 h1 h10 _x15 t
  have h15 : p 3 5 := Classical.byContradiction (fun t => c2201 h h4 h11 h14 h12 _x19 t)
  have h16 : p 0 5 := Classical.byContradiction (fun t => c995 h t h13 h7 _x17 h14 h0)
  exact c1626 h h5 h16 h15 h9 _x15 h10
theorem c8729 (_x12 : ¬ p 1 6) (_x22 : ¬ p 3 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 4 := Classical.byContradiction (fun t => c8728 h t _x17 _x10 _x15)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c8721 h t _x17 _x10 _x15)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1017 h t h4 _x17 _x12 h5 h0)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c2411 h _x12 h5 h0 _x22 t _x17)
  have h9 : ¬ p 2 7 := fun t => c1820 h h7 h6 h2 h1 _x15 t
  have h10 : ¬ p 1 7 := fun t => c1364 h h7 h6 h2 h1 _x10 t
  have h11 : ¬ p 4 7 := fun t => c1818 h h7 h6 h2 h8 _x15 t
  have h12 : ¬ p 0 1 := fun t => c146 h h6 t _x10 _x15 h8 h2
  have h13 : p 3 5 := Classical.byContradiction (fun t => c2403 h _x12 h5 t _x22 h9 _x17)
  have h14 : p 0 5 := Classical.byContradiction (fun t => c1019 h t h4 _x17 _x12 h10 h0)
  have h15 : p 4 6 := Classical.byContradiction (fun t => c935 h h4 h12 h10 h11 t _x17)
  exact c1626 h h6 h14 h13 h8 _x15 h15
theorem c8730 (_x5 : ¬ p 0 5) (_x22 : ¬ p 3 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x15 : p 2 4) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c8728 h t _x17 _x10 _x15)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c8729 h t _x22 _x17 _x10 _x15)
  have h4 : ¬ p 1 2 := fun t => c224 h h0 h2 h1 _x15 t h3
  have h5 : ¬ p 2 3 := fun t => c218 h h0 h2 t _x15 _x10 h3
  have h6 : p 3 6 := Classical.byContradiction (fun t => c8721 h t _x17 _x10 _x15)
  have h7 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h8 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h9 : p 0 7 := Classical.byContradiction (fun t => c589 h t _x5 h8 h4 h5 _x22)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c547 h _x5 h7 h5 _x22 t h8)
  exact c1364 h h9 h0 h6 h1 _x10 h10
theorem c8731 (_x22 : ¬ p 3 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x15 : p 2 4) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c8728 h t _x17 _x10 _x15)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c8721 h t _x17 _x10 _x15)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c8729 h t _x22 _x17 _x10 _x15)
  have h6 : ¬ p 2 3 := fun t => c218 h h4 h2 t _x15 _x10 h5
  have h7 : ¬ p 1 2 := fun t => c224 h h4 h2 h0 _x15 t h5
  have h8 : p 0 5 := Classical.byContradiction (fun t => c8730 h t _x22 _x17 _x10 _x15)
  have h9 : ¬ p 4 5 := fun t => c1134 h h8 h2 h1 h5 _x10 t
  have h10 : ¬ p 3 5 := fun t => c1172 h h4 h8 t h0 _x10 h5
  have h11 : ¬ p 5 6 := fun t => c1120 h h8 h2 h0 _x10 h5 t
  have h12 : p 4 7 := Classical.byContradiction (fun t => c2169 h h3 h7 h6 _x22 t h9)
  have h13 : p 1 7 := Classical.byContradiction (fun t => c2365 h t h7 _x17 h11 h10 _x22)
  exact c1328 h h4 h2 h0 h12 h13 h5
theorem c8732 (_x12 : p 1 6) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c8731 h t _x17 _x10 _x15)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c8728 h t _x17 _x10 _x15)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : ¬ p 2 3 := fun t => c218 h h6 h3 t _x15 _x10 _x12
  have h8 : ¬ p 1 2 := fun t => c224 h h6 h3 h2 _x15 t _x12
  have h9 : ¬ p 0 7 := fun t => c1360 h t h6 _x12 _x10 h2 h1
  have h10 : ¬ p 4 7 := fun t => c1340 h h6 h3 h1 t _x10 _x12
  have h11 : p 1 3 := Classical.byContradiction (fun t => c541 h h9 h4 h7 t h5 h0)
  have h12 : p 4 6 := Classical.byContradiction (fun t => c2435 h h5 h8 _x17 t h10 h0)
  have h13 : p 0 4 := Classical.byContradiction (fun t => c847 h t h4 h8 h5 h0 h10)
  have h14 : p 4 5 := Classical.byContradiction (fun t => c845 h h9 h4 h8 h5 t h10)
  have h15 : ¬ p 1 7 := fun t => c1338 h h13 h3 h1 t _x12 h12
  have h16 : ¬ p 5 6 := fun t => c1116 h h13 h3 h11 _x12 t h14
  exact c1021 h h9 h4 _x17 h16 h5 h15
theorem c8733 (_x23 : p 4 5) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c8731 h t _x17 _x10 _x15)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h5 : ¬ p 1 6 := fun t => c8732 h t _x17 _x10 _x15
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1017 h t h3 _x17 h5 h4 h0)
  have h7 : ¬ p 2 3 := fun t => c8722 h t h6 h1 _x17 _x10 _x15
  have h8 : p 3 6 := Classical.byContradiction (fun t => c8721 h t _x17 _x10 _x15)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h10 : p 3 4 := Classical.byContradiction (fun t => c8728 h t _x17 _x10 _x15)
  have h11 : ¬ p 1 7 := fun t => c1364 h h6 h9 h8 h10 _x10 t
  have h12 : p 3 5 := Classical.byContradiction (fun t => c2413 h h11 h5 _x17 h7 t h0)
  have h13 : ¬ p 2 7 := fun t => c1820 h h6 h9 h8 h10 _x15 t
  have h14 : ¬ p 5 6 := fun t => c2040 h h6 h9 t _x23 h10 h1
  have h15 : ¬ p 0 1 := fun t => c1194 h h6 t _x10 _x23 h12 h1
  exact c999 h h3 h15 h5 h14 h0 h13
theorem c8734 (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c8721 h t _x17 _x10 _x15)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c8728 h t _x17 _x10 _x15)
  have h7 : p 3 7 := Classical.byContradiction (fun t => c8731 h t _x17 _x10 _x15)
  have h8 : ¬ p 1 6 := fun t => c8732 h t _x17 _x10 _x15
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1017 h t h2 _x17 h8 h3 h0)
  have h10 : ¬ p 2 7 := fun t => c1820 h h9 h4 h5 h6 _x15 t
  have h11 : ¬ p 2 3 := fun t => c8722 h t h9 h7 _x17 _x10 _x15
  have h12 : ¬ p 1 7 := fun t => c1364 h h9 h4 h5 h6 _x10 t
  have h13 : p 0 5 := Classical.byContradiction (fun t => c1019 h t h2 _x17 h8 h12 h0)
  have h14 : p 3 5 := Classical.byContradiction (fun t => c2413 h h12 h8 _x17 h11 t h0)
  have h15 : ¬ p 4 5 := fun t => c8733 h t _x17 _x10 _x15
  have h16 : p 4 7 := Classical.byContradiction (fun t => c2475 h h8 h3 h15 t h10 _x17)
  have h17 : ¬ p 0 1 := fun t => c1304 h h4 t _x10 h16 h7 h5
  have h18 : ¬ p 4 6 := fun t => c2014 h h9 h13 h14 h5 t h16
  exact c703 h h2 h17 h3 h15 h18 _x17
theorem c8735 (_x19 : p 3 4) (_x12 : ¬ p 1 6) (_x22 : p 3 7) (_x10 : p 1 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c8734 h t _x10 _x15)
  have h4 : ¬ p 4 7 := fun t => c1796 h h1 h2 _x22 t _x15 h3
  have h5 : ¬ p 1 3 := fun t => c210 h h1 h2 t _x10 _x15 h3
  have h6 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h7 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h8 : ¬ p 0 7 := fun t => c1816 h t h1 h3 _x15 _x19 _x22
  have h9 : ¬ p 1 2 := fun t => c222 h h1 h2 _x19 _x10 t h3
  have h10 : p 2 3 := Classical.byContradiction (fun t => c541 h h8 h6 t h5 h7 h0)
  have h11 : p 4 5 := Classical.byContradiction (fun t => c845 h h8 h6 h9 h7 t h4)
  have h12 : p 5 6 := Classical.byContradiction (fun t => c1009 h h8 h6 h9 _x12 t h0)
  have h13 : p 0 4 := Classical.byContradiction (fun t => c847 h t h6 h9 h7 h0 h4)
  exact c1572 h h13 h2 h10 h3 h12 h11
theorem c8736 (_x12 : ¬ p 1 6) (_x22 : p 3 7) (_x10 : p 1 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c8734 h t _x10 _x15)
  have h4 : ¬ p 4 7 := fun t => c1796 h h1 h2 _x22 t _x15 h3
  have h5 : ¬ p 1 3 := fun t => c210 h h1 h2 t _x10 _x15 h3
  have h6 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h7 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h8 : ¬ p 3 4 := fun t => c8735 h t _x12 _x22 _x10 _x15
  have h9 : p 5 6 := Classical.byContradiction (fun t => c2499 h _x12 h5 h8 h4 h0 t)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c2555 h _x12 h7 h0 h4 h8 t)
  have h11 : ¬ p 0 1 := fun t => c148 h h2 t _x10 _x15 h3 h10
  have h12 : p 2 7 := Classical.byContradiction (fun t => c259 h h6 h11 h5 h8 h4 t)
  have h13 : p 0 5 := Classical.byContradiction (fun t => c1179 h t h11 h5 h8 h4 h0)
  exact c1866 h h13 h2 _x22 h12 h3 h9
theorem c8737 (_x22 : p 3 7) (_x10 : p 1 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c8734 h t _x10 _x15)
  have h4 : ¬ p 1 3 := fun t => c210 h h1 h2 t _x10 _x15 h3
  have h5 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h6 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h7 : ¬ p 4 7 := fun t => c1796 h h1 h2 _x22 t _x15 h3
  have h8 : p 1 6 := Classical.byContradiction (fun t => c8736 h t _x22 _x10 _x15)
  have h9 : ¬ p 2 3 := fun t => c218 h h1 h2 t _x15 _x10 h8
  have h10 : p 0 7 := Classical.byContradiction (fun t => c541 h t h5 h9 h4 h6 h0)
  have h11 : ¬ p 2 7 := fun t => c976 h h10 h1 h8 _x10 _x15 t
  have h12 : ¬ p 3 4 := fun t => c1360 h h10 h1 h8 _x10 t _x22
  have h13 : ¬ p 1 7 := fun t => c980 h h10 h1 h3 _x15 _x10 t
  have h14 : p 0 4 := Classical.byContradiction (fun t => c317 h t h5 h11 h13 h4 h12)
  have h15 : p 0 1 := Classical.byContradiction (fun t => c259 h h5 t h4 h12 h7 h11)
  have h16 : p 2 5 := Classical.byContradiction (fun t => c2227 h h6 h4 h12 h7 h11 t)
  have h17 : ¬ p 3 6 := fun t => c1342 h h10 h14 _x10 h8 t _x22
  exact c4614 h h16 h15 h12 h8 h7 h1 h3 h13 h17 _x10 _x15 h14
theorem c8738 (_x12 : p 1 6) (_x10 : p 1 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 7 := fun t => c8737 h t _x10 _x15
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c8734 h t _x10 _x15)
  have h5 : ¬ p 1 3 := fun t => c210 h h2 h3 t _x10 _x15 h4
  have h6 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h7 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h8 : ¬ p 2 3 := fun t => c218 h h2 h3 t _x15 _x10 _x12
  have h9 : p 0 1 := Classical.byContradiction (fun t => c515 h h6 t h7 h0 h1 h8)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c541 h t h6 h8 h5 h7 h0)
  have h11 : ¬ p 3 4 := fun t => c160 h h3 h9 _x12 h4 _x15 t
  have h12 : ¬ p 4 7 := fun t => c922 h h10 h9 _x12 h4 _x15 t
  have h13 : ¬ p 3 6 := fun t => c148 h h3 h9 _x10 _x15 h4 t
  have h14 : ¬ p 2 7 := fun t => c976 h h10 h2 _x12 _x10 _x15 t
  have h15 : ¬ p 1 7 := fun t => c980 h h10 h2 h4 _x15 _x10 t
  have h16 : p 0 5 := Classical.byContradiction (fun t => c1635 h t h6 h8 h11 h12 h0)
  have h17 : p 1 2 := Classical.byContradiction (fun t => c2163 h h7 t h8 h11 h12 h0)
  have h18 : p 5 6 := Classical.byContradiction (fun t => c2407 h h15 h7 t h13 h8 h14)
  have h19 : p 0 4 := Classical.byContradiction (fun t => c317 h t h6 h14 h15 h5 h11)
  exact c760 h h16 h19 _x10 h17 h4 h18
theorem c8739 (_x25 : ¬ p 4 7) (_x19 : ¬ p 3 4) (_x10 : p 1 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c8738 h t _x10 _x15
  have h2 : ¬ p 3 7 := fun t => c8737 h t _x10 _x15
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c8734 h t _x10 _x15)
  have h6 : ¬ p 1 3 := fun t => c210 h h3 h4 t _x10 _x15 h5
  have h7 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h8 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h9 : p 5 6 := Classical.byContradiction (fun t => c2499 h h1 h6 _x19 _x25 h0 t)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c2555 h h1 h8 h0 _x25 _x19 t)
  have h11 : ¬ p 0 1 := fun t => c148 h h4 t _x10 _x15 h5 h10
  have h12 : p 2 3 := Classical.byContradiction (fun t => c515 h h7 h11 h8 h0 h2 t)
  have h13 : p 0 4 := Classical.byContradiction (fun t => c1209 h t h11 h8 h0 h2 _x19)
  have h14 : p 0 5 := Classical.byContradiction (fun t => c1179 h t h11 h6 _x19 _x25 h0)
  exact c1600 h h14 h13 _x15 h12 h10 h9
theorem c8740 (_x1 : ¬ p 0 1) (_x19 : ¬ p 3 4) (_x10 : p 1 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c8739 h t _x19 _x10 _x15)
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : ¬ p 3 7 := fun t => c8737 h t _x10 _x15
  have h4 : ¬ p 1 6 := fun t => c8738 h t _x10 _x15
  have h5 : p 4 6 := Classical.byContradiction (fun t => c2553 h h4 h2 h0 h3 _x19 t)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c8734 h t _x10 _x15)
  have h9 : ¬ p 1 3 := fun t => c210 h h6 h7 t _x10 _x15 h8
  have h10 : ¬ p 0 2 := fun t => c5541 h h7 t
  have h11 : p 2 3 := Classical.byContradiction (fun t => c515 h h10 _x1 h2 h0 h3 t)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c503 h h10 _x1 h9 h3 h0 t)
  have h13 : ¬ p 1 2 := fun t => c214 h h6 h7 h11 t _x10 h5
  have h14 : ¬ p 2 7 := fun t => c1780 h h6 h7 h11 t h1 h5
  have h15 : ¬ p 4 5 := fun t => c1566 h h6 h7 h11 h12 t h5
  exact c2197 h h2 h13 h14 h3 _x19 h15
theorem c8741 (_x19 : ¬ p 3 4) (_x10 : p 1 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c8738 h t _x10 _x15
  have h2 : ¬ p 3 7 := fun t => c8737 h t _x10 _x15
  have h3 : p 2 6 := Classical.byContradiction (fun t => c8734 h t _x10 _x15)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h5 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c2553 h h1 h5 h0 h2 _x19 t)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c8739 h t _x19 _x10 _x15)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c8740 h t _x19 _x10 _x15)
  have h10 : ¬ p 2 3 := fun t => c154 h h4 h9 _x10 h7 h3 t
  have h11 : ¬ p 3 6 := fun t => c148 h h4 h9 _x10 _x15 h3 t
  have h12 : ¬ p 2 7 := fun t => c920 h h6 h9 _x10 h8 t h3
  exact c2409 h h1 h5 h0 h12 h10 h11
theorem c8742 (_x10 : p 1 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c8734 h t _x10 _x15)
  have h6 : ¬ p 1 3 := fun t => c210 h h4 h1 t _x10 _x15 h5
  have h7 : ¬ p 3 7 := fun t => c8737 h t _x10 _x15
  have h8 : ¬ p 1 6 := fun t => c8738 h t _x10 _x15
  have h9 : p 3 4 := Classical.byContradiction (fun t => c8741 h t _x10 _x15)
  have h10 : ¬ p 1 2 := fun t => c222 h h4 h1 h9 _x10 t h5
  have h11 : p 0 5 := Classical.byContradiction (fun t => c531 h t h2 h10 h6 h7 h0)
  have h12 : ¬ p 3 5 := fun t => c1628 h h4 h11 t h9 _x15 h5
  have h13 : ¬ p 5 6 := fun t => c1576 h h11 h1 h9 _x15 h5 t
  have h14 : p 2 7 := Classical.byContradiction (fun t => c2369 h h8 h10 t h7 h12 h13)
  have h15 : p 0 7 := Classical.byContradiction (fun t => c533 h t h2 h10 h3 h12 h7)
  have h16 : p 2 3 := Classical.byContradiction (fun t => c2355 h h8 h10 t h7 h0 h13)
  have h17 : ¬ p 4 6 := fun t => c1824 h h15 h4 t h9 h16 h14
  have h18 : ¬ p 4 7 := fun t => c1784 h h4 h1 h9 t h14 h5
  have h19 : ¬ p 3 6 := fun t => c1820 h h15 h4 t h9 _x15 h14
  exact c2507 h h3 h6 h19 h17 h18 h0
theorem c8743 (_x24 : ¬ p 4 6) (_x18 : p 2 7) (_x25 : ¬ p 4 7) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c2531 h h4 h1 _x24 t _x22 h0)
  have h7 : ¬ p 0 7 := fun t => c1820 h t h5 h6 _x19 _x15 _x18
  have h8 : p 2 5 := Classical.byContradiction (fun t => c861 h h7 h3 t h4 h1 _x25)
  have h9 : ¬ p 5 6 := fun t => c1574 h h5 h2 _x19 _x15 h8 t
  have h10 : ¬ p 0 5 := fun t => c1624 h h5 t h8 _x15 _x19 h6
  have h11 : p 1 6 := Classical.byContradiction (fun t => c1485 h h7 h10 h4 t _x24 _x25)
  have h12 : p 2 6 := Classical.byContradiction (fun t => c1907 h h10 h3 t _x24 _x25 h0)
  exact c5111 h h7 h9 _x15 _x24 h12 h1 h10 _x22 h11 h0 h2
theorem c8744 (_x18 : p 2 7) (_x14 : p 2 3) (_x25 : ¬ p 4 7) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c8743 h t _x18 _x25 _x19 _x22 _x15)
  have h7 : ¬ p 0 7 := fun t => c1824 h t h5 h6 _x19 _x14 _x18
  have h8 : p 2 5 := Classical.byContradiction (fun t => c861 h h7 h3 t h4 h1 _x25)
  have h9 : ¬ p 5 6 := fun t => c1574 h h5 h2 _x19 _x15 h8 t
  have h10 : ¬ p 4 5 := fun t => c1566 h h5 h2 _x14 h8 t h6
  have h11 : ¬ p 0 5 := fun t => c1622 h h5 t h8 _x14 _x19 h6
  have h12 : p 1 2 := Classical.byContradiction (fun t => c841 h h7 h3 t h1 h10 h0)
  have h13 : p 1 6 := Classical.byContradiction (fun t => c1493 h h7 h11 h9 t h1 _x25)
  exact c224 h h5 h2 _x19 _x15 h12 h13
theorem c8745 (_x24 : p 4 6) (_x14 : p 2 3) (_x25 : ¬ p 4 7) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : ¬ p 2 7 := fun t => c8744 h t _x14 _x25 _x19 _x22 _x15
  have h6 : p 0 5 := Classical.byContradiction (fun t => c873 h t h4 h5 _x25 h1 h2)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c875 h t h4 h5 h0 h2 h1)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h9 : ¬ p 3 5 := fun t => c1626 h h8 h6 t _x14 _x15 _x24
  have h10 : ¬ p 5 6 := fun t => c1564 h h6 h3 _x14 _x15 _x24 t
  have h11 : ¬ p 2 5 := fun t => c1622 h h8 h6 t _x14 _x19 _x24
  have h12 : p 1 6 := Classical.byContradiction (fun t => c2535 h t h1 _x25 _x22 h9 h10)
  have h13 : p 1 3 := Classical.byContradiction (fun t => c2231 h h1 t h9 h11 h5 _x25)
  exact c236 h h8 h7 _x15 _x14 h13 h12
theorem c8746 (_x14 : p 2 3) (_x25 : ¬ p 4 7) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 2 7 := fun t => c8744 h t _x14 _x25 _x19 _x22 _x15
  have h7 : p 0 4 := Classical.byContradiction (fun t => c875 h t h3 h6 h0 h4 h1)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c873 h t h3 h6 _x25 h1 h4)
  have h9 : ¬ p 4 6 := fun t => c8745 h t _x14 _x25 _x19 _x22 _x15
  have h10 : p 3 6 := Classical.byContradiction (fun t => c2531 h h4 h1 h9 t _x22 h0)
  have h11 : ¬ p 2 5 := fun t => c1624 h h5 h8 t _x15 _x19 h10
  have h12 : ¬ p 5 6 := fun t => c1600 h h8 h7 _x15 _x14 h10 t
  have h13 : p 0 7 := Classical.byContradiction (fun t => c861 h t h3 h11 h4 h1 _x25)
  exact c5093 h h12 h6 h13 h9 _x15 h11 h1 _x22 h0 h2
theorem c8747 (_x25 : ¬ p 4 7) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 2 3 := fun t => c8746 h t _x25 _x19 _x22 _x15
  have h7 : p 0 1 := Classical.byContradiction (fun t => c515 h h3 t h4 h0 _x22 h6)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c2267 h h4 h1 _x25 _x22 h6 t)
  have h9 : ¬ p 5 6 := fun t => c1574 h h5 h2 _x19 _x15 h8 t
  have h10 : p 3 6 := Classical.byContradiction (fun t => c2537 h h4 h1 _x25 _x22 t h9)
  have h11 : ¬ p 0 5 := fun t => c1624 h h5 t h8 _x15 _x19 h10
  have h12 : ¬ p 1 2 := fun t => c126 h h5 h7 t _x15 _x19 h10
  exact c843 h h11 h3 h12 h1 _x25 h0
theorem c8748 (_x14 : ¬ p 2 3) (_x5 : ¬ p 0 5) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c8747 h t _x19 _x22 _x15)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c515 h h3 t h4 h0 _x22 _x14)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c547 h _x5 h3 _x14 _x22 t h4)
  have h8 : ¬ p 2 6 := fun t => c934 h h5 h6 h7 h1 _x15 t
  have h9 : ¬ p 1 6 := fun t => c1328 h h5 h2 _x19 h1 h7 t
  exact c2411 h h9 h4 h0 _x22 _x14 h8
theorem c8749 (_x12 : ¬ p 1 6) (_x13 : ¬ p 1 7) (_x5 : ¬ p 0 5) (_x26 : ¬ p 5 6) (_x25 : p 4 7) (_x19 : p 3 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c1019 h _x5 h2 t _x12 _x13 h0)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c1025 h _x5 h2 t _x13 _x12 _x26)
  exact c1784 h h3 h1 _x19 _x25 h5 h4
theorem c8750 (_x1 : p 0 1) (_x14 : p 2 3) (_x5 : ¬ p 0 5) (_x26 : ¬ p 5 6) (_x25 : p 4 7) (_x19 : p 3 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : ¬ p 1 7 := fun t => c286 h h1 _x1 t _x25 _x15 _x14
  have h5 : p 1 6 := Classical.byContradiction (fun t => c8749 h t h4 _x5 _x26 _x25 _x19 _x15)
  have h6 : ¬ p 4 6 := fun t => c166 h h1 _x1 h5 t _x15 _x14
  have h7 : ¬ p 2 6 := fun t => c160 h h1 _x1 h5 t _x15 _x19
  exact c753 h _x5 h2 h7 h6 h0 h3
theorem c8751 (_x12 : p 1 6) (_x16 : p 2 5) (_x5 : ¬ p 0 5) (_x26 : ¬ p 5 6) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c8747 h t _x19 _x22 _x15)
  have h2 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 1 2 := fun t => c224 h h5 h3 _x19 _x15 t _x12
  have h7 : ¬ p 1 7 := fun t => c1328 h h5 h3 _x19 h1 t _x12
  have h8 : p 1 3 := Classical.byContradiction (fun t => c531 h _x5 h4 h6 t _x22 h0)
  have h9 : p 4 6 := Classical.byContradiction (fun t => c723 h _x5 h4 h6 h2 t _x26)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c537 h _x5 h4 h6 h7 _x22 t)
  exact c2110 h _x12 h8 h10 _x16 _x15 h9
theorem c8752 (_x12 : ¬ p 1 6) (_x5 : ¬ p 0 5) (_x26 : ¬ p 5 6) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c8747 h t _x19 _x22 _x15)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c8748 h t _x5 _x19 _x22 _x15)
  have h3 : ¬ p 0 1 := fun t => c8750 h t h2 _x5 _x26 h1 _x19 _x15
  have h4 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h5 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h6 : ¬ p 0 2 := fun t => c5541 h h5 t
  have h7 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c999 h h6 h3 _x12 _x26 h0 t)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c1379 h _x5 h3 _x12 t _x22 h0)
  have h10 : ¬ p 4 6 := fun t => c1780 h h7 h5 h2 h8 h1 t
  have h11 : ¬ p 0 7 := fun t => c1820 h t h7 h9 _x19 _x15 h8
  exact c1441 h h11 h3 h4 h10 _x26 h0
theorem c8753 (_x5 : ¬ p 0 5) (_x26 : ¬ p 5 6) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c8747 h t _x19 _x22 _x15)
  have h2 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c8748 h t _x5 _x19 _x22 _x15)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c8752 h t _x5 _x26 _x19 _x22 _x15)
  have h8 : ¬ p 1 2 := fun t => c224 h h5 h3 _x19 _x15 t h7
  have h9 : ¬ p 1 7 := fun t => c1328 h h5 h3 _x19 h1 t h7
  have h10 : ¬ p 2 5 := fun t => c8751 h h7 t _x5 _x26 _x19 _x22 _x15
  have h11 : p 1 3 := Classical.byContradiction (fun t => c531 h _x5 h4 h8 t _x22 h0)
  have h12 : p 0 4 := Classical.byContradiction (fun t => c867 h t h4 h10 h0 h9 h2)
  exact c236 h h5 h12 _x15 h6 h11 h7
theorem c8754 (_x14 : p 2 3) (_x21 : p 3 6) (_x8 : ¬ p 1 2) (_x5 : p 0 5) (_x25 : p 4 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 0 7 := fun t => c1818 h t h4 _x21 _x14 _x15 _x25
  have h6 : ¬ p 4 5 := fun t => c1630 h h4 _x5 t _x15 _x14 _x21
  exact c841 h h5 h3 _x8 h1 h6 h0
theorem c8755 (_x14 : ¬ p 2 3) (_x13 : ¬ p 1 7) (_x8 : ¬ p 1 2) (_x12 : p 1 6) (_x5 : p 0 5) (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h5 : p 0 1 := Classical.byContradiction (fun t => c515 h h3 t h4 h0 _x22 _x14)
  have h6 : p 4 5 := Classical.byContradiction (fun t => c2171 h h1 _x8 _x14 _x22 h0 t)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c2405 h _x13 h4 _x26 t _x14 _x22)
  exact c710 h _x5 h5 _x12 h7 _x15 h6
theorem c8756 (_x12 : p 1 6) (_x26 : ¬ p 5 6) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 5 := Classical.byContradiction (fun t => c8753 h t _x26 _x19 _x22 _x15)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c8747 h t _x19 _x22 _x15)
  have h3 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h4 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h5 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : ¬ p 1 2 := fun t => c224 h h6 h4 _x19 _x15 t _x12
  have h8 : ¬ p 1 7 := fun t => c1328 h h6 h4 _x19 h2 t _x12
  have h9 : p 2 3 := Classical.byContradiction (fun t => c8755 h t h8 h7 _x12 h1 _x26 _x22 _x15)
  have h10 : ¬ p 3 6 := fun t => c8754 h h9 t h7 h1 h2 _x15
  have h11 : p 2 6 := Classical.byContradiction (fun t => c2363 h h5 h7 t h10 _x22 h0)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c2357 h h8 h7 t _x26 h10 _x22)
  have h13 : p 4 5 := Classical.byContradiction (fun t => c2525 h h8 h3 t _x26 h10 _x22)
  exact c1578 h h6 h4 _x19 h13 h12 h11
theorem c8757 (_x8 : ¬ p 1 2) (_x14 : p 2 3) (_x26 : ¬ p 5 6) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c8756 h t _x26 _x19 _x22 _x15
  have h2 : p 0 5 := Classical.byContradiction (fun t => c8753 h t _x26 _x19 _x22 _x15)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c8747 h t _x19 _x22 _x15)
  have h4 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h5 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h6 : ¬ p 0 2 := fun t => c5541 h h5 t
  have h7 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h8 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1009 h t h6 _x8 h1 _x26 h0)
  have h10 : ¬ p 2 6 := fun t => c1814 h h9 h8 t _x14 _x19 h3
  have h11 : p 1 3 := Classical.byContradiction (fun t => c8395 h _x14 _x8 h3 _x26 h9 h6 t _x19 _x15)
  exact c3707 h h10 h1 _x15 h0 h7 _x22 _x19 h4 h11 h9 h8 h2 h5
theorem c8758 (_x17 : ¬ p 2 6) (_x13 : ¬ p 1 7) (_x8 : p 1 2) (_x14 : p 2 3) (_x26 : ¬ p 5 6) (_x25 : p 4 7) (_x19 : p 3 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : p 0 7 := Classical.byContradiction (fun t => c1021 h t h2 _x17 _x26 h3 _x13)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c1007 h h2 t _x13 h0 _x26 _x17)
  exact c242 h h4 h5 _x8 _x14 _x19 _x25
theorem c8759 (_x13 : ¬ p 1 7) (_x14 : p 2 3) (_x26 : ¬ p 5 6) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x15 : p 2 4) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c8757 h t _x14 _x26 _x19 _x22 _x15)
  have h1 : p 0 5 := Classical.byContradiction (fun t => c8753 h t _x26 _x19 _x22 _x15)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c8747 h t _x19 _x22 _x15)
  have h3 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h4 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h5 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c8758 h t _x13 h0 _x14 _x26 h2 _x19 _x15)
  have h8 : ¬ p 3 5 := fun t => c1628 h h6 h1 t _x19 _x15 h7
  have h9 : ¬ p 4 5 := fun t => c1632 h h6 h1 t _x19 _x14 h7
  have h10 : ¬ p 0 7 := fun t => c1814 h t h6 h7 _x14 _x19 h2
  have h11 : p 4 6 := Classical.byContradiction (fun t => c2533 h _x13 h3 t _x26 h8 _x22)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c865 h h10 h5 t h9 h3 _x13)
  exact c1622 h h6 h1 h12 _x14 _x19 h11
theorem c8760 (_x14 : p 2 3) (_x26 : ¬ p 5 6) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c8756 h t _x26 _x19 _x22 _x15
  have h2 : p 4 7 := Classical.byContradiction (fun t => c8747 h t _x19 _x22 _x15)
  have h3 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h4 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c8757 h t _x14 _x26 _x19 _x22 _x15)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c8759 h t _x14 _x26 _x19 _x22 _x15)
  have h7 : ¬ p 0 4 := fun t => c336 h t h4 _x14 h5 h6 h2
  have h8 : ¬ p 0 7 := fun t => c344 h t h4 _x19 _x15 h5 h6
  exact c1465 h h8 h7 h3 h1 _x26 h0
theorem c8761 (_x26 : ¬ p 5 6) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 1 6 := fun t => c8756 h t _x26 _x19 _x22 _x15
  have h7 : ¬ p 2 3 := fun t => c8760 h t _x26 _x19 _x22 _x15
  have h8 : p 0 1 := Classical.byContradiction (fun t => c515 h h3 t h4 h0 _x22 h7)
  have h9 : p 2 6 := Classical.byContradiction (fun t => c2411 h h6 h4 h0 _x22 h7 t)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c2355 h h6 t h7 _x22 h0 _x26)
  have h11 : ¬ p 4 6 := fun t => c132 h h2 h8 h10 h9 t _x19
  have h12 : ¬ p 3 6 := fun t => c126 h h5 h8 h10 _x15 _x19 t
  exact c2531 h h4 h1 h11 h12 _x22 h0
theorem c8762 (_x14 : ¬ p 2 3) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c8761 h t _x19 _x22 _x15)
  have h2 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c515 h h4 t h5 h0 _x22 _x14)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c8748 h _x14 t _x19 _x22 _x15)
  have h9 : ¬ p 2 6 := fun t => c1576 h h8 h3 _x19 _x15 t h1
  have h10 : p 1 6 := Classical.byContradiction (fun t => c2411 h t h5 h0 _x22 _x14 h9)
  have h11 : ¬ p 1 2 := fun t => c224 h h6 h3 _x19 _x15 t h10
  have h12 : ¬ p 4 5 := fun t => c1104 h h3 h7 h10 h1 t _x19
  exact c2171 h h2 h11 _x14 _x22 h0 h12
theorem c8763 (_x8 : ¬ p 1 2) (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c8761 h t _x19 _x22 _x15)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c8762 h t _x19 _x22 _x15)
  have h5 : ¬ p 4 5 := fun t => c1562 h h3 h2 h4 _x15 t h1
  have h6 : p 4 7 := Classical.byContradiction (fun t => c8747 h t _x19 _x22 _x15)
  have h7 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h8 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h9 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h10 : p 0 7 := Classical.byContradiction (fun t => c841 h t h8 _x8 h7 h5 h0)
  have h11 : ¬ p 2 6 := fun t => c1814 h h10 h3 t h4 _x19 h6
  have h12 : ¬ p 3 6 := fun t => c1818 h h10 h3 t h4 _x15 h6
  exact c2363 h h9 _x8 h11 h12 _x22 h0
theorem c8764 (_x19 : p 3 4) (_x22 : ¬ p 3 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c8761 h t _x19 _x22 _x15)
  have h6 : ¬ p 2 5 := fun t => c1574 h h4 h2 _x19 _x15 t h5
  have h7 : p 2 3 := Classical.byContradiction (fun t => c8762 h t _x19 _x22 _x15)
  have h8 : ¬ p 4 5 := fun t => c1562 h h4 h2 h7 _x15 t h5
  have h9 : p 1 2 := Classical.byContradiction (fun t => c8763 h t _x19 _x22 _x15)
  have h10 : ¬ p 1 6 := fun t => c224 h h4 h2 _x19 _x15 h9 t
  have h11 : p 3 6 := Classical.byContradiction (fun t => c2527 h h10 h1 h8 h0 _x22 t)
  have h12 : ¬ p 0 1 := fun t => c126 h h4 t h9 _x15 _x19 h11
  have h13 : p 1 3 := Classical.byContradiction (fun t => c503 h h3 h12 t _x22 h0 h6)
  have h14 : p 4 6 := Classical.byContradiction (fun t => c715 h h3 h12 h10 t h8 h6)
  exact c206 h h4 h2 h13 h9 _x15 h14
theorem c8765 (_x24 : p 4 6) (_x26 : p 5 6) (_x21 : p 3 6) (_x8 : p 1 2) (_x14 : p 2 3) (_x22 : ¬ p 3 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 4 := fun t => c8764 h t _x22 _x15
  have h2 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h4 : ¬ p 0 5 := fun t => c1564 h t h3 _x14 _x15 _x24 _x26
  have h5 : ¬ p 0 1 := fun t => c128 h h3 t _x8 _x15 _x24 _x21
  exact c1191 h h4 h5 h2 h1 _x22 h0
theorem c8766 (_x26 : p 5 6) (_x21 : p 3 6) (_x8 : p 1 2) (_x14 : p 2 3) (_x22 : ¬ p 3 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 4 := fun t => c8764 h t _x22 _x15
  have h2 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h6 : ¬ p 4 6 := fun t => c8765 h t _x26 _x21 _x8 _x14 _x22 _x15
  have h7 : p 1 6 := Classical.byContradiction (fun t => c2553 h t h5 h0 _x22 h1 h6)
  have h8 : ¬ p 0 5 := fun t => c456 h t h3 _x14 _x8 h7 _x26
  have h9 : ¬ p 0 4 := fun t => c226 h t h3 _x21 h7 _x8 _x15
  have h10 : p 0 1 := Classical.byContradiction (fun t => c1191 h h8 t h2 h1 _x22 h0)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c1665 h h9 h4 t h0 _x22 h1)
  exact c406 h h3 h10 h7 _x26 h11 _x14
theorem c8767 (_x21 : p 3 6) (_x8 : p 1 2) (_x14 : p 2 3) (_x22 : ¬ p 3 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 4 := fun t => c8764 h t _x22 _x15
  have h2 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h6 : ¬ p 5 6 := fun t => c8766 h t _x21 _x8 _x14 _x22 _x15
  have h7 : p 1 6 := Classical.byContradiction (fun t => c2523 h t h2 h1 _x22 h0 h6)
  have h8 : ¬ p 0 4 := fun t => c226 h t h3 _x21 h7 _x8 _x15
  have h9 : p 2 7 := Classical.byContradiction (fun t => c875 h h8 h4 t h0 h5 h2)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c1209 h h8 t h5 h0 _x22 h1)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c1665 h h8 h4 t h0 _x22 h1)
  have h12 : ¬ p 0 7 := fun t => c614 h t h10 h7 _x21 _x14 h9
  have h13 : ¬ p 0 5 := fun t => c466 h t h3 _x21 h7 _x8 h11
  exact c1287 h h12 h13 h5 h2 h1 _x22
theorem c8768 (_x12 : p 1 6) (_x8 : p 1 2) (_x14 : p 2 3) (_x22 : ¬ p 3 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : ¬ p 3 6 := fun t => c8767 h t _x8 _x14 _x22 _x15
  have h4 : p 4 6 := Classical.byContradiction (fun t => c2531 h h2 h1 t h3 _x22 h0)
  have h5 : ¬ p 3 4 := fun t => c8764 h t _x22 _x15
  have h6 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h7 : ¬ p 0 1 := fun t => c166 h h6 t _x12 h4 _x15 _x14
  have h8 : ¬ p 0 4 := fun t => c216 h t h6 _x14 _x8 _x12 h4
  exact c1209 h h8 h7 h2 h0 _x22 h5
theorem c8769 (_x8 : p 1 2) (_x14 : p 2 3) (_x22 : ¬ p 3 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 4 := fun t => c8764 h t _x22 _x15
  have h2 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 3 6 := fun t => c8767 h t _x8 _x14 _x22 _x15
  have h6 : ¬ p 1 6 := fun t => c8768 h t _x8 _x14 _x22 _x15
  have h7 : p 4 5 := Classical.byContradiction (fun t => c2527 h h6 h2 t h0 _x22 h5)
  have h8 : p 5 6 := Classical.byContradiction (fun t => c2523 h h6 h2 h1 _x22 h0 t)
  exact c1562 h h4 h3 _x14 _x15 h7 h8
theorem c8770 (_x21 : ¬ p 3 6) (_x14 : p 2 3) (_x22 : ¬ p 3 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 4 := fun t => c8764 h t _x22 _x15
  have h2 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : ¬ p 1 2 := fun t => c8769 h t _x14 _x22 _x15
  have h6 : p 0 7 := Classical.byContradiction (fun t => c293 h t h4 h5 h2 h1 _x22)
  have h7 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h8 : p 2 6 := Classical.byContradiction (fun t => c2363 h h7 h5 t _x21 _x22 h0)
  have h9 : p 4 6 := Classical.byContradiction (fun t => c2531 h h7 h2 t _x21 _x22 h0)
  have h10 : ¬ p 4 7 := fun t => c1778 h h6 h3 _x14 h8 h9 t
  have h11 : p 5 6 := Classical.byContradiction (fun t => c2537 h h7 h2 h10 _x22 _x21 t)
  have h12 : p 0 5 := Classical.byContradiction (fun t => c843 h t h4 h5 h2 h10 h0)
  exact c1564 h h12 h3 _x14 _x15 h9 h11
theorem c8771 (_x14 : p 2 3) (_x22 : ¬ p 3 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 4 := fun t => c8764 h t _x22 _x15
  have h2 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : ¬ p 1 2 := fun t => c8769 h t _x14 _x22 _x15
  have h8 : p 0 7 := Classical.byContradiction (fun t => c293 h t h4 h7 h2 h1 _x22)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c2193 h h2 h7 t h0 _x22 h1)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c8770 h t _x14 _x22 _x15)
  have h11 : ¬ p 4 7 := fun t => c1818 h h8 h6 h10 _x14 _x15 t
  have h12 : p 0 5 := Classical.byContradiction (fun t => c843 h t h4 h7 h2 h11 h0)
  have h13 : p 0 4 := Classical.byContradiction (fun t => c847 h t h4 h7 h5 h0 h11)
  have h14 : ¬ p 4 6 := fun t => c1594 h h12 h3 h10 t _x15 h9
  have h15 : ¬ p 5 6 := fun t => c1600 h h12 h13 _x15 _x14 h10 t
  have h16 : p 1 7 := Classical.byContradiction (fun t => c2551 h t h5 h15 h14 h1 _x22)
  have h17 : p 1 6 := Classical.byContradiction (fun t => c2553 h t h5 h0 _x22 h1 h14)
  have h18 : p 2 7 := Classical.byContradiction (fun t => c2447 h h2 h7 t h0 h15 h14)
  exact c652 h h6 h3 _x14 h18 h16 h17
theorem c8772 (_x8 : ¬ p 1 2) (_x22 : ¬ p 3 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h4 : ¬ p 2 3 := fun t => c8771 h t _x22 _x15
  have h5 : p 0 1 := Classical.byContradiction (fun t => c515 h h2 t h3 h0 _x22 h4)
  have h6 : ¬ p 3 4 := fun t => c8764 h t _x22 _x15
  have h7 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h8 : p 0 5 := Classical.byContradiction (fun t => c65 h t h2 h4 h6 h7 h3)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c2255 h h3 h7 h6 h4 t h0)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h11 : p 0 7 := Classical.byContradiction (fun t => c293 h t h2 _x8 h7 h6 _x22)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c2193 h h7 _x8 t h0 _x22 h6)
  have h13 : p 4 7 := Classical.byContradiction (fun t => c2163 h h3 _x8 h4 h6 t h0)
  have h14 : ¬ p 1 7 := fun t => c834 h h8 h5 t h13 _x15 h12
  have h15 : ¬ p 5 6 := fun t => c1966 h h11 h10 t h12 _x15 h13
  have h16 : ¬ p 4 6 := fun t => c1944 h h10 h8 h12 h9 h13 t
  exact c2551 h h14 h3 h15 h16 h6 _x22
theorem c8773 (_x12 : p 1 6) (_x22 : ¬ p 3 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 2 := Classical.byContradiction (fun t => c8772 h t _x22 _x15)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 3 4 := fun t => c8764 h t _x22 _x15
  have h5 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h6 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h7 : ¬ p 2 3 := fun t => c8771 h t _x22 _x15
  have h8 : p 0 5 := Classical.byContradiction (fun t => c65 h t h3 h7 h4 h5 h6)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c2255 h h6 h5 h4 h7 t h0)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h11 : ¬ p 4 5 := fun t => c792 h h10 h8 t _x15 h1 _x12
  have h12 : p 0 4 := Classical.byContradiction (fun t => c1643 h t h3 h7 _x22 h0 h11)
  have h13 : p 0 7 := Classical.byContradiction (fun t => c1633 h t h3 h7 h4 h11 h0)
  have h14 : ¬ p 3 6 := fun t => c226 h h12 h2 t _x12 h1 _x15
  have h15 : ¬ p 4 6 := fun t => c966 h h13 h12 t _x12 h1 h9
  exact c2531 h h6 h5 h15 h14 _x22 h0
theorem c8774 (_x22 : ¬ p 3 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h5 : ¬ p 3 4 := fun t => c8764 h t _x22 _x15
  have h6 : ¬ p 2 3 := fun t => c8771 h t _x22 _x15
  have h7 : p 0 5 := Classical.byContradiction (fun t => c65 h t h3 h6 h5 h1 h4)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c515 h h3 t h4 h0 _x22 h6)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c8772 h t _x22 _x15)
  have h10 : ¬ p 1 6 := fun t => c8773 h t _x22 _x15
  have h11 : p 5 6 := Classical.byContradiction (fun t => c2523 h h10 h1 h5 _x22 h0 t)
  have h12 : p 4 6 := Classical.byContradiction (fun t => c2553 h h10 h4 h0 _x22 h5 t)
  exact c676 h h7 h8 h9 _x15 h12 h11
theorem c8775 (_x24 : p 4 6) (_x26 : p 5 6) (_x8 : p 1 2) (_x14 : ¬ p 2 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h2 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : ¬ p 2 7 := fun t => c1792 h h6 h3 h1 t _x15 _x24
  have h8 : ¬ p 1 3 := fun t => c206 h h6 h3 t _x8 _x15 _x24
  have h9 : p 3 4 := Classical.byContradiction (fun t => c2255 h h5 h2 t _x14 h7 h0)
  have h10 : p 4 5 := Classical.byContradiction (fun t => c2219 h h2 h8 _x14 h7 h0 t)
  have h11 : p 0 7 := Classical.byContradiction (fun t => c541 h t h4 _x14 h8 h5 h0)
  exact c2040 h h11 h6 _x26 h10 h9 h1
theorem c8776 (_x19 : p 3 4) (_x26 : p 5 6) (_x8 : p 1 2) (_x14 : ¬ p 2 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 6 := fun t => c8775 h t _x26 _x8 _x14 _x15
  have h2 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h3 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h4 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h5 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h6 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h7 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h8 : ¬ p 1 6 := fun t => c224 h h7 h4 _x19 _x15 _x8 t
  have h9 : ¬ p 2 5 := fun t => c1574 h h7 h4 _x19 _x15 t _x26
  have h10 : p 0 4 := Classical.byContradiction (fun t => c743 h t h5 h9 h6 h8 h1)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c2147 h h6 h3 h1 t _x14 h9)
  have h12 : ¬ p 2 7 := fun t => c1800 h h7 h10 _x15 t h2 h11
  have h13 : ¬ p 1 7 := fun t => c346 h h10 h4 h2 t _x8 _x15
  have h14 : ¬ p 1 3 := fun t => c234 h h7 h10 _x15 _x8 t h11
  have h15 : p 2 6 := Classical.byContradiction (fun t => c2459 h h6 h3 h1 t h12 h0)
  have h16 : p 0 5 := Classical.byContradiction (fun t => c543 h t h5 _x14 h14 h13 h0)
  exact c1576 h h16 h4 _x19 _x15 h15 _x26
theorem c8777 (_x26 : p 5 6) (_x8 : p 1 2) (_x14 : ¬ p 2 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h2 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : ¬ p 3 4 := fun t => c8776 h t _x26 _x8 _x14 _x15
  have h8 : p 2 7 := Classical.byContradiction (fun t => c2255 h h5 h2 h7 _x14 t h0)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c65 h t h4 _x14 h7 h2 h5)
  have h10 : ¬ p 1 6 := fun t => c660 h h6 h3 h1 h8 _x8 t
  have h11 : ¬ p 4 5 := fun t => c1710 h h9 h3 h1 h8 _x15 t
  have h12 : ¬ p 2 6 := fun t => c1866 h h9 h3 h1 h8 t _x26
  exact c2159 h h10 h5 h11 h7 _x14 h12
theorem c8778 (_x19 : ¬ p 3 4) (_x8 : p 1 2) (_x14 : ¬ p 2 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c8777 h t _x8 _x14 _x15
  have h2 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h3 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h4 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h5 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h6 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h7 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c2255 h h6 h3 _x19 _x14 t h0)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c65 h t h5 _x14 _x19 h3 h6)
  have h10 : p 2 6 := Classical.byContradiction (fun t => c2135 h h6 h3 _x19 _x14 t h1)
  have h11 : ¬ p 4 6 := fun t => c1792 h h7 h4 h2 h8 _x15 t
  have h12 : ¬ p 1 6 := fun t => c660 h h7 h4 h2 h8 _x8 t
  have h13 : ¬ p 3 5 := fun t => c1876 h h7 h9 t h2 h8 h10
  have h14 : ¬ p 1 7 := fun t => c658 h h7 h4 h2 t _x8 h10
  exact c2561 h h14 h12 h11 _x19 h13 h0
theorem c8779 (_x17 : p 2 6) (_x5 : p 0 5) (_x18 : p 2 7) (_x19 : p 3 4) (_x14 : ¬ p 2 3) (_x15 : p 2 4) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h1 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 3 5 := fun t => c1628 h h5 _x5 t _x19 _x15 _x17
  have h7 : ¬ p 0 4 := fun t => c1804 h h5 t _x19 h0 _x18 _x17
  exact c67 h h7 h3 _x14 h6 h4 h1
theorem c8780 (_x5 : p 0 5) (_x18 : p 2 7) (_x8 : p 1 2) (_x14 : ¬ p 2 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h4 : ¬ p 4 6 := fun t => c1792 h h2 h1 h3 _x18 _x15 t
  have h5 : p 3 4 := Classical.byContradiction (fun t => c8778 h t _x8 _x14 _x15)
  have h6 : ¬ p 5 6 := fun t => c8777 h t _x8 _x14 _x15
  have h7 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h8 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h9 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h10 : ¬ p 2 6 := fun t => c8779 h t _x5 _x18 h5 _x14 _x15
  have h11 : p 0 4 := Classical.byContradiction (fun t => c755 h t h8 h10 h6 h9 h7)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c4181 h h4 h9 t h10 h0 h5 h3 h7 _x5 h11)
  exact c346 h h11 h1 h3 h12 _x8 _x15
theorem c8781 (_x18 : p 2 7) (_x8 : p 1 2) (_x14 : ¬ p 2 3) (_x15 : p 2 4) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c8778 h t _x8 _x14 _x15)
  have h3 : ¬ p 1 6 := fun t => c224 h h0 h1 h2 _x15 _x8 t
  have h4 : ¬ p 5 6 := fun t => c8777 h t _x8 _x14 _x15
  have h5 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h6 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h7 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h8 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h9 : ¬ p 4 6 := fun t => c1792 h h0 h1 h5 _x18 _x15 t
  have h10 : ¬ p 0 5 := fun t => c8780 h t _x18 _x8 _x14 _x15
  have h11 : p 2 6 := Classical.byContradiction (fun t => c753 h h10 h7 t h9 h6 h8)
  have h12 : ¬ p 4 7 := fun t => c1784 h h0 h1 h2 t _x18 h11
  have h13 : ¬ p 0 7 := fun t => c1816 h t h0 h11 _x15 h2 h5
  exact c1493 h h13 h10 h4 h3 h6 h12
theorem c8782 (_x8 : p 1 2) (_x14 : ¬ p 2 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 5 6 := fun t => c8777 h t _x8 _x14 _x15
  have h7 : p 3 4 := Classical.byContradiction (fun t => c8778 h t _x8 _x14 _x15)
  have h8 : ¬ p 1 6 := fun t => c224 h h5 h2 h7 _x15 _x8 t
  have h9 : ¬ p 2 7 := fun t => c8781 h t _x8 _x14 _x15
  have h10 : p 0 4 := Classical.byContradiction (fun t => c875 h t h3 h9 h0 h4 h1)
  have h11 : p 1 3 := Classical.byContradiction (fun t => c2379 h h8 t _x14 h9 h0 h6)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c2409 h h8 h4 h0 h9 _x14 t)
  exact c234 h h5 h10 _x15 _x8 h11 h12
theorem c8783 (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) (_x18 : ¬ p 2 7) (_x19 : p 3 4) (_x14 : ¬ p 2 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 2 := fun t => c8782 h t _x14 _x15
  have h2 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h3 : p 4 6 := Classical.byContradiction (fun t => c2447 h h2 h1 _x18 h0 _x26 t)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h6 : ¬ p 0 2 := fun t => c5541 h h5 t
  have h7 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1009 h t h6 h1 _x12 _x26 h0)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c2379 h _x12 t _x14 _x18 h0 _x26)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c999 h h6 t _x12 _x26 h0 _x18)
  have h11 : ¬ p 2 6 := fun t => c1816 h h8 h7 t _x15 _x19 h4
  have h12 : ¬ p 4 7 := fun t => c1300 h h7 h10 h9 h4 t h3
  exact c2439 h h2 h1 h11 _x26 h0 h12
theorem c8784 (_x9 : p 1 3) (_x12 : p 1 6) (_x26 : ¬ p 5 6) (_x4 : p 0 4) (_x8 : ¬ p 1 2) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h2 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h5 : ¬ p 4 7 := fun t => c1356 h h4 _x4 t h1 _x9 _x12
  have h6 : ¬ p 2 6 := fun t => c212 h _x4 h3 _x9 _x12 t _x15
  exact c2439 h h2 _x8 h6 _x26 h0 h5
theorem c8785 (_x26 : ¬ p 5 6) (_x18 : ¬ p 2 7) (_x19 : p 3 4) (_x14 : ¬ p 2 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h5 : p 0 4 := Classical.byContradiction (fun t => c875 h t h3 _x18 h0 h1 h4)
  have h6 : ¬ p 1 2 := fun t => c8782 h t _x14 _x15
  have h7 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h9 : p 4 6 := Classical.byContradiction (fun t => c2447 h h4 h6 _x18 h0 _x26 t)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c8783 h t _x26 _x18 _x19 _x14 _x15)
  have h11 : ¬ p 1 7 := fun t => c1348 h h8 h5 _x19 h7 t h10
  have h12 : p 3 6 := Classical.byContradiction (fun t => c2407 h h11 h1 _x26 t _x14 _x18)
  have h13 : ¬ p 1 3 := fun t => c8784 h t h10 _x26 h5 h6 _x15
  have h14 : p 4 5 := Classical.byContradiction (fun t => c2219 h h4 h13 _x14 _x18 h0 t)
  have h15 : p 0 7 := Classical.byContradiction (fun t => c541 h t h3 _x14 h13 h1 h0)
  have h16 : p 0 5 := Classical.byContradiction (fun t => c543 h t h3 _x14 h13 h11 h0)
  exact c2018 h h15 h16 h14 h9 h12 h7
theorem c8786 (_x9 : ¬ p 1 3) (_x18 : ¬ p 2 7) (_x19 : p 3 4) (_x14 : ¬ p 2 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c8785 h t _x18 _x19 _x14 _x15)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h3 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h4 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h5 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h6 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h7 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c2219 h h3 _x9 _x14 _x18 h0 t)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c541 h t h5 _x14 _x9 h6 h0)
  exact c2040 h h9 h7 h1 h8 _x19 h2
theorem c8787 (_x12 : p 1 6) (_x9 : p 1 3) (_x26 : p 5 6) (_x4 : p 0 4) (_x19 : p 3 4) (_x8 : ¬ p 1 2) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h2 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 4 7 := fun t => c1356 h h5 _x4 t h1 _x9 _x12
  have h7 : ¬ p 0 5 := fun t => c1152 h t _x4 _x19 _x9 _x12 _x26
  exact c843 h h7 h4 _x8 h2 h6 h0
theorem c8788 (_x5 : ¬ p 0 5) (_x12 : ¬ p 1 6) (_x26 : p 5 6) (_x8 : ¬ p 1 2) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h2 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : p 4 7 := Classical.byContradiction (fun t => c843 h _x5 h4 _x8 h2 t h0)
  have h7 : ¬ p 2 6 := fun t => c1796 h h5 h3 h1 h6 _x15 t
  have h8 : ¬ p 4 5 := fun t => c1986 h h5 h3 h1 h6 t _x26
  exact c749 h _x5 h4 h7 _x12 h2 h8
theorem c8789 (_x18 : ¬ p 2 7) (_x19 : p 3 4) (_x14 : ¬ p 2 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 2 := fun t => c8782 h t _x14 _x15
  have h2 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h3 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h4 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h5 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h6 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h7 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c875 h t h5 _x18 h0 h6 h3)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c8785 h t _x18 _x19 _x14 _x15)
  have h10 : ¬ p 2 5 := fun t => c1574 h h7 h4 _x19 _x15 t h9
  have h11 : p 1 3 := Classical.byContradiction (fun t => c8786 h t _x18 _x19 _x14 _x15)
  have h12 : ¬ p 1 6 := fun t => c8787 h t h11 h9 h8 _x19 h1 _x15
  have h13 : p 3 6 := Classical.byContradiction (fun t => c2409 h h12 h6 h0 _x18 _x14 t)
  have h14 : p 0 5 := Classical.byContradiction (fun t => c8788 h t h12 h9 h1 _x15)
  have h15 : ¬ p 2 6 := fun t => c1576 h h14 h4 _x19 _x15 t h9
  have h16 : ¬ p 4 7 := fun t => c2010 h h14 h8 t h2 h13 h9
  exact c2467 h h12 h3 h16 h0 h10 h15
theorem c8790 (_x16 : ¬ p 2 5) (_x19 : p 3 4) (_x14 : ¬ p 2 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c8789 h t _x19 _x14 _x15)
  have h5 : ¬ p 4 6 := fun t => c1792 h h2 h1 h3 h4 _x15 t
  have h6 : ¬ p 1 2 := fun t => c8782 h t _x14 _x15
  have h7 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h8 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h9 : p 3 6 := Classical.byContradiction (fun t => c2147 h h8 h7 h5 t _x14 _x16)
  have h10 : ¬ p 0 4 := fun t => c1800 h h2 t _x15 h4 h3 h9
  have h11 : ¬ p 0 7 := fun t => c1820 h t h2 h9 _x19 _x15 h4
  exact c877 h h11 h10 h7 h6 _x16 h0
theorem c8791 (_x19 : p 3 4) (_x14 : ¬ p 2 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 1 2 := fun t => c8782 h t _x14 _x15
  have h1 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h2 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c8789 h t _x19 _x14 _x15)
  have h8 : ¬ p 4 6 := fun t => c1792 h h6 h3 h1 h7 _x15 t
  have h9 : p 2 5 := Classical.byContradiction (fun t => c8790 h t _x19 _x14 _x15)
  have h10 : ¬ p 5 6 := fun t => c1574 h h6 h3 _x19 _x15 h9 t
  have h11 : p 3 5 := Classical.byContradiction (fun t => c2047 h h2 h0 _x14 t h10 h8)
  have h12 : p 0 5 := Classical.byContradiction (fun t => c723 h t h4 h0 h2 h8 h10)
  have h13 : p 0 4 := Classical.byContradiction (fun t => c727 h t h4 h0 h5 h10 h8)
  exact c1724 h h12 h13 _x15 h7 h1 h11
theorem c8792 (_x14 : ¬ p 2 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h2 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : ¬ p 1 2 := fun t => c8782 h t _x14 _x15
  have h8 : ¬ p 3 4 := fun t => c8791 h t _x14 _x15
  have h9 : p 2 7 := Classical.byContradiction (fun t => c2255 h h5 h2 h8 _x14 t h0)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c65 h t h4 _x14 h8 h2 h5)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c2163 h h5 h7 _x14 h8 t h0)
  have h12 : ¬ p 4 6 := fun t => c1792 h h6 h3 h1 h9 _x15 t
  have h13 : ¬ p 4 5 := fun t => c1710 h h10 h3 h1 h9 _x15 t
  have h14 : ¬ p 2 6 := fun t => c1796 h h6 h3 h1 h11 _x15 t
  have h15 : p 5 6 := Classical.byContradiction (fun t => c2043 h h5 h7 _x14 h8 h12 t)
  have h16 : p 0 7 := Classical.byContradiction (fun t => c1633 h t h4 _x14 h8 h13 h0)
  have h17 : p 1 6 := Classical.byContradiction (fun t => c2159 h t h5 h13 h8 _x14 h14)
  have h18 : p 1 3 := Classical.byContradiction (fun t => c2097 h h5 t _x14 h14 h12 h13)
  exact c1422 h h16 h10 h15 h17 h18 h1
theorem c8793 (_x8 : ¬ p 1 2) (_x26 : p 5 6) (_x18 : p 2 7) (_x19 : ¬ p 3 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : ¬ p 2 5 := fun t => c1864 h h3 h2 h1 _x18 t _x26
  have h5 : p 2 3 := Classical.byContradiction (fun t => c8792 h t _x15)
  have h6 : ¬ p 4 5 := fun t => c1562 h h3 h2 h5 _x15 t _x26
  have h7 : ¬ p 4 6 := fun t => c1792 h h3 h2 h1 _x18 _x15 t
  have h8 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h9 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h10 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h11 : p 0 7 := Classical.byContradiction (fun t => c841 h t h9 _x8 h8 h6 h0)
  have h12 : ¬ p 3 5 := fun t => c1896 h h11 h3 _x26 t h5 _x18
  have h13 : p 0 4 := Classical.byContradiction (fun t => c57 h t h9 _x8 h10 h12 _x19)
  have h14 : p 3 6 := Classical.byContradiction (fun t => c2067 h h8 _x8 h4 h12 t h7)
  exact c1800 h h3 h13 _x15 _x18 h1 h14
theorem c8794 (_x26 : p 5 6) (_x18 : p 2 7) (_x19 : ¬ p 3 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h4 : ¬ p 4 6 := fun t => c1792 h h2 h1 h3 _x18 _x15 t
  have h5 : p 2 3 := Classical.byContradiction (fun t => c8792 h t _x15)
  have h6 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h7 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h8 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h9 : ¬ p 2 5 := fun t => c1864 h h2 h1 h3 _x18 t _x26
  have h10 : p 1 2 := Classical.byContradiction (fun t => c8793 h t _x26 _x18 _x19 _x15)
  have h11 : ¬ p 1 6 := fun t => c660 h h2 h1 h3 _x18 h10 t
  have h12 : p 0 4 := Classical.byContradiction (fun t => c743 h t h7 h9 h8 h11 h4)
  have h13 : ¬ p 3 6 := fun t => c1800 h h2 h12 _x15 _x18 h3 t
  have h14 : ¬ p 1 7 := fun t => c346 h h12 h1 h3 t h10 _x15
  have h15 : ¬ p 3 5 := fun t => c1598 h h2 h12 _x15 h5 t _x26
  exact c2529 h h14 h6 h4 h13 h15 h0
theorem c8795 (_x4 : p 0 4) (_x8 : p 1 2) (_x18 : p 2 7) (_x19 : ¬ p 3 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c8794 h t _x18 _x19 _x15
  have h2 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h3 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h4 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h6 : ¬ p 3 6 := fun t => c1800 h h5 _x4 _x15 _x18 h2 t
  have h7 : ¬ p 1 7 := fun t => c346 h _x4 h4 h2 t _x8 _x15
  exact c2521 h h7 h3 _x19 h6 h1 h0
theorem c8796 (_x8 : p 1 2) (_x18 : p 2 7) (_x19 : ¬ p 3 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c8794 h t _x18 _x19 _x15
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h5 : ¬ p 4 6 := fun t => c1792 h h3 h2 h4 _x18 _x15 t
  have h6 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h7 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h8 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h9 : ¬ p 1 6 := fun t => c660 h h3 h2 h4 _x18 _x8 t
  have h10 : ¬ p 0 4 := fun t => c8795 h t _x8 _x18 _x19 _x15
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1465 h t h10 h6 h9 h1 h0)
  have h12 : p 2 6 := Classical.byContradiction (fun t => c755 h h10 h7 t h1 h8 h6)
  have h13 : ¬ p 1 3 := fun t => c666 h h11 h3 h12 _x8 t h4
  have h14 : ¬ p 1 7 := fun t => c658 h h3 h2 h4 t _x8 h12
  exact c2497 h h14 h13 _x19 h5 h1 h0
theorem c8797 (_x18 : p 2 7) (_x19 : ¬ p 3 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 3 := Classical.byContradiction (fun t => c8792 h t _x15)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h3 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h4 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h5 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h6 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h7 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h8 : ¬ p 4 6 := fun t => c1792 h h7 h4 h2 _x18 _x15 t
  have h9 : ¬ p 5 6 := fun t => c8794 h t _x18 _x19 _x15
  have h10 : ¬ p 1 2 := fun t => c8796 h t _x18 _x19 _x15
  have h11 : p 0 5 := Classical.byContradiction (fun t => c723 h t h5 h10 h3 h8 h9)
  have h12 : p 0 4 := Classical.byContradiction (fun t => c727 h t h5 h10 h6 h9 h8)
  have h13 : ¬ p 3 5 := fun t => c1724 h h11 h12 _x15 _x18 h2 t
  have h14 : ¬ p 3 6 := fun t => c1800 h h7 h12 _x15 _x18 h2 t
  have h15 : p 2 6 := Classical.byContradiction (fun t => c2081 h h6 h10 t h8 _x19 h13)
  have h16 : p 1 7 := Classical.byContradiction (fun t => c2529 h t h3 h8 h14 h13 h0)
  have h17 : ¬ p 4 7 := fun t => c1796 h h7 h4 h2 t _x15 h15
  have h18 : ¬ p 1 6 := fun t => c652 h h7 h4 h1 _x18 h16 t
  exact c2555 h h18 h6 h0 h17 _x19 h14
theorem c8798 (_x8 : ¬ p 1 2) (_x26 : ¬ p 5 6) (_x19 : ¬ p 3 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h5 : ¬ p 2 7 := fun t => c8797 h t _x19 _x15
  have h6 : p 0 4 := Classical.byContradiction (fun t => c875 h t h3 h5 h0 h1 h4)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c8792 h t _x15)
  have h8 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c2205 h h4 _x8 h5 h0 t _x19)
  have h11 : p 4 6 := Classical.byContradiction (fun t => c2447 h h4 _x8 h5 h0 _x26 t)
  have h12 : ¬ p 2 5 := fun t => c1582 h h9 h2 h10 t _x15 h11
  have h13 : ¬ p 0 7 := fun t => c1822 h t h9 h11 _x15 h7 h8
  have h14 : ¬ p 0 5 := fun t => c1626 h h9 t h10 h7 _x15 h11
  have h15 : p 4 7 := Classical.byContradiction (fun t => c861 h h13 h3 h12 h1 h4 t)
  have h16 : p 1 6 := Classical.byContradiction (fun t => c1009 h h13 h3 _x8 t _x26 h0)
  have h17 : ¬ p 2 6 := fun t => c1796 h h9 h2 h8 h15 _x15 t
  have h18 : ¬ p 1 7 := fun t => c1338 h h6 h2 h8 t h16 h11
  exact c1039 h h13 h14 _x26 h17 _x8 h18
theorem c8799 (_x26 : ¬ p 5 6) (_x19 : ¬ p 3 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h5 : ¬ p 2 7 := fun t => c8797 h t _x19 _x15
  have h6 : p 0 4 := Classical.byContradiction (fun t => c875 h t h3 h5 h0 h1 h4)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c8792 h t _x15)
  have h8 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c8798 h t _x26 _x19 _x15)
  have h11 : ¬ p 1 7 := fun t => c346 h h6 h2 h8 t h10 _x15
  have h12 : p 3 6 := Classical.byContradiction (fun t => c2521 h h11 h4 _x19 t _x26 h0)
  have h13 : ¬ p 1 6 := fun t => c226 h h6 h2 h12 t h10 _x15
  have h14 : ¬ p 1 3 := fun t => c234 h h9 h6 _x15 h10 t h12
  have h15 : p 0 1 := Classical.byContradiction (fun t => c999 h h3 t h13 _x26 h0 h5)
  have h16 : p 4 7 := Classical.byContradiction (fun t => c2499 h h13 h14 _x19 t h0 _x26)
  exact c244 h h6 h15 h10 h7 h8 h16
theorem c8800 (_x19 : ¬ p 3 4) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 3 := Classical.byContradiction (fun t => c8792 h t _x15)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h3 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h4 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h5 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h6 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h7 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h8 : ¬ p 2 7 := fun t => c8797 h t _x19 _x15
  have h9 : p 0 4 := Classical.byContradiction (fun t => c875 h t h5 h8 h0 h6 h3)
  have h10 : p 5 6 := Classical.byContradiction (fun t => c8799 h t _x19 _x15)
  have h11 : ¬ p 4 5 := fun t => c1562 h h7 h4 h1 _x15 t h10
  have h12 : ¬ p 3 5 := fun t => c1598 h h7 h9 _x15 h1 t h10
  have h13 : p 0 1 := Classical.byContradiction (fun t => c811 h h5 t h3 h11 h0 h8)
  have h14 : p 1 2 := Classical.byContradiction (fun t => c2205 h h3 t h8 h0 h12 _x19)
  have h15 : ¬ p 1 7 := fun t => c282 h h9 h13 t h2 h1 _x15
  have h16 : p 0 5 := Classical.byContradiction (fun t => c869 h t h5 h8 h15 h3 h11)
  have h17 : ¬ p 4 6 := fun t => c676 h h16 h13 h14 _x15 t h10
  have h18 : ¬ p 1 6 := fun t => c456 h h16 h4 h1 h14 t h10
  exact c2561 h h15 h18 h17 _x19 h12 h0
theorem c8801 (_x26 : p 5 6) (_x18 : ¬ p 2 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h5 : p 0 4 := Classical.byContradiction (fun t => c875 h t h3 _x18 h0 h1 h4)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c8792 h t _x15)
  have h7 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h9 : ¬ p 4 5 := fun t => c1562 h h8 h2 h6 _x15 t _x26
  have h10 : ¬ p 3 5 := fun t => c1598 h h8 h5 _x15 h6 t _x26
  have h11 : p 0 1 := Classical.byContradiction (fun t => c811 h h3 t h4 h9 h0 _x18)
  have h12 : ¬ p 1 7 := fun t => c282 h h5 h11 t h7 h6 _x15
  have h13 : p 0 5 := Classical.byContradiction (fun t => c869 h t h3 _x18 h12 h4 h9)
  have h14 : ¬ p 3 6 := fun t => c1600 h h13 h5 _x15 h6 t _x26
  have h15 : ¬ p 4 6 := fun t => c1564 h h13 h2 h6 _x15 t _x26
  exact c2529 h h12 h4 h15 h14 h10 h0
theorem c8802 (_x24 : ¬ p 4 6) (_x1 : p 0 1) (_x18 : ¬ p 2 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c8801 h t _x18 _x15
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h6 : p 0 4 := Classical.byContradiction (fun t => c875 h t h4 _x18 h0 h2 h5)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c8800 h t _x15)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c8792 h t _x15)
  have h9 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c2447 h h5 t _x18 h0 h1 _x24)
  have h12 : p 2 6 := Classical.byContradiction (fun t => c2459 h h2 h5 _x24 t _x18 h0)
  have h13 : ¬ p 1 6 := fun t => c224 h h10 h3 h7 _x15 h11 t
  have h14 : ¬ p 4 7 := fun t => c244 h h6 _x1 h11 h8 h9 t
  have h15 : ¬ p 3 6 := fun t => c126 h h10 _x1 h11 _x15 h7 t
  have h16 : ¬ p 1 3 := fun t => c238 h h10 h6 h7 t h11 h12
  exact c4728 h h14 h13 h0 h16 h15 h12 h5 _x15 h6 h3
theorem c8803 (_x1 : p 0 1) (_x18 : ¬ p 2 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c8801 h t _x18 _x15
  have h2 : p 3 4 := Classical.byContradiction (fun t => c8800 h t _x15)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c8792 h t _x15)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h6 : ¬ p 0 2 := fun t => c5541 h h5 t
  have h7 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c8802 h t _x1 _x18 _x15)
  have h9 : ¬ p 0 7 := fun t => c1822 h t h7 h8 _x15 h3 h4
  have h10 : ¬ p 1 6 := fun t => c166 h h5 _x1 t h8 _x15 h3
  have h11 : ¬ p 1 2 := fun t => c122 h h7 _x1 t h3 h2 h8
  exact c1009 h h9 h6 h11 h10 h1 h0
theorem c8804 (_x17 : p 2 6) (_x18 : ¬ p 2 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c8800 h t _x15)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h4 : ¬ p 5 6 := fun t => c8801 h t _x18 _x15
  have h5 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h6 : ¬ p 0 1 := fun t => c8803 h t _x18 _x15
  have h7 : p 1 6 := Classical.byContradiction (fun t => c999 h h5 h6 t h4 h0 _x18)
  have h8 : ¬ p 1 2 := fun t => c224 h h1 h3 h2 _x15 t h7
  have h9 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h10 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h11 : p 0 4 := Classical.byContradiction (fun t => c875 h t h5 _x18 h0 h9 h10)
  have h12 : ¬ p 1 3 := fun t => c8784 h t h7 h4 h11 h8 _x15
  have h13 : p 4 5 := Classical.byContradiction (fun t => c811 h h5 h6 h10 t h0 _x18)
  have h14 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h15 : ¬ p 3 5 := fun t => c1586 h h1 h3 t h13 _x15 _x17
  have h16 : ¬ p 4 7 := fun t => c1796 h h1 h3 h14 t _x15 _x17
  have h17 : ¬ p 2 5 := fun t => c1578 h h1 h3 h2 h13 t _x17
  exact c2231 h h10 h12 h15 h17 _x18 h16
theorem c8805 (_x18 : ¬ p 2 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 4 := Classical.byContradiction (fun t => c8800 h t _x15)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c8792 h t _x15)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h4 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h5 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h6 : ¬ p 0 2 := fun t => c5541 h h5 t
  have h7 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h8 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c875 h t h6 _x18 h0 h7 h4)
  have h10 : ¬ p 5 6 := fun t => c8801 h t _x18 _x15
  have h11 : ¬ p 0 1 := fun t => c8803 h t _x18 _x15
  have h12 : p 1 6 := Classical.byContradiction (fun t => c999 h h6 h11 t h10 h0 _x18)
  have h13 : p 4 5 := Classical.byContradiction (fun t => c811 h h6 h11 h4 t h0 _x18)
  have h14 : ¬ p 1 2 := fun t => c224 h h8 h5 h1 _x15 t h12
  have h15 : ¬ p 1 3 := fun t => c8784 h t h12 h10 h9 h14 _x15
  have h16 : p 4 6 := Classical.byContradiction (fun t => c2447 h h4 h14 _x18 h0 h10 t)
  have h17 : p 3 6 := Classical.byContradiction (fun t => c2375 h h15 h14 _x18 h0 h10 t)
  have h18 : ¬ p 2 6 := fun t => c8804 h t _x18 _x15
  have h19 : ¬ p 1 7 := fun t => c1348 h h8 h9 h1 h3 t h12
  have h20 : ¬ p 0 5 := fun t => c1630 h h8 t h13 _x15 h2 h17
  have h21 : ¬ p 0 7 := fun t => c1822 h t h8 h16 _x15 h2 h3
  exact c1039 h h21 h20 h10 h18 h14 h19
theorem c8806 (_x1 : ¬ p 0 1) (_x26 : ¬ p 5 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c8805 h t _x15)
  have h5 : ¬ p 4 6 := fun t => c1792 h h2 h1 h3 h4 _x15 t
  have h6 : p 3 4 := Classical.byContradiction (fun t => c8800 h t _x15)
  have h7 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h8 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h9 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h10 : p 2 5 := Classical.byContradiction (fun t => c695 h h8 _x1 h7 h5 _x26 t)
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1441 h t _x1 h7 h5 _x26 h0)
  have h12 : ¬ p 0 5 := fun t => c1744 h h11 t h10 _x15 h6 h3
  have h13 : ¬ p 2 6 := fun t => c1816 h h11 h2 t _x15 h6 h3
  exact c753 h h12 h8 h13 h5 h7 h9
theorem c8807 (_x17 : ¬ p 2 6) (_x26 : ¬ p 5 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 7 := Classical.byContradiction (fun t => c8805 h t _x15)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c8800 h t _x15)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c8806 h t _x26 _x15)
  have h5 : ¬ p 1 7 := fun t => c280 h h3 h4 t h1 _x15 h2
  have h6 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h7 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h8 : ¬ p 4 6 := fun t => c1792 h h6 h3 h7 h1 _x15 t
  have h9 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h10 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h11 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h12 : p 0 4 := Classical.byContradiction (fun t => c755 h t h10 _x17 _x26 h11 h9)
  have h13 : p 0 5 := Classical.byContradiction (fun t => c753 h t h10 _x17 h8 h9 h11)
  exact c4181 h h8 h11 h5 _x17 h0 h2 h7 h9 h13 h12
theorem c8808 (_x26 : ¬ p 5 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c8805 h t _x15)
  have h5 : ¬ p 4 6 := fun t => c1792 h h2 h1 h3 h4 _x15 t
  have h6 : p 3 4 := Classical.byContradiction (fun t => c8800 h t _x15)
  have h7 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h8 : p 0 1 := Classical.byContradiction (fun t => c8806 h t _x26 _x15)
  have h9 : p 2 6 := Classical.byContradiction (fun t => c8807 h t _x26 _x15)
  have h10 : ¬ p 0 7 := fun t => c1816 h t h2 h9 _x15 h6 h3
  have h11 : ¬ p 0 4 := fun t => c1804 h h2 t h6 h3 h4 h9
  have h12 : ¬ p 1 6 := fun t => c612 h h1 h8 t h9 h4 h3
  exact c1473 h h10 h11 h5 h12 h7 h0
theorem c8809 (_x17 : p 2 6) (_x15 : p 2 4) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c8800 h t _x15)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c8808 h t _x15)
  have h4 : ¬ p 2 5 := fun t => c1574 h h1 h0 h2 _x15 t h3
  have h5 : p 2 7 := Classical.byContradiction (fun t => c8805 h t _x15)
  have h6 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h7 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h8 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h9 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h10 : ¬ p 4 7 := fun t => c1784 h h1 h0 h2 t h5 _x17
  have h11 : ¬ p 0 7 := fun t => c1816 h t h1 _x17 _x15 h2 h6
  exact c861 h h11 h8 h4 h9 h7 h10
theorem c8810 (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c8170 h t _x15)
  have h2 : ¬ p 1 5 := fun t => c8514 h t _x15
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8711 h t _x15)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : ¬ p 1 4 := fun t => c8742 h t _x15
  have h6 : p 3 7 := Classical.byContradiction (fun t => c8774 h t _x15)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c8792 h t _x15)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c8800 h t _x15)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c8805 h t _x15)
  have h10 : ¬ p 4 6 := fun t => c1792 h h1 h3 h6 h9 _x15 t
  have h11 : p 5 6 := Classical.byContradiction (fun t => c8808 h t _x15)
  have h12 : ¬ p 4 5 := fun t => c1562 h h1 h3 h7 _x15 t h11
  have h13 : ¬ p 2 5 := fun t => c1574 h h1 h3 h8 _x15 t h11
  have h14 : ¬ p 2 6 := fun t => c8809 h t _x15
  have h15 : p 1 7 := Classical.byContradiction (fun t => c2457 h t h5 h10 h14 h13 h0)
  have h16 : p 0 1 := Classical.byContradiction (fun t => c703 h h4 t h2 h12 h10 h14)
  exact c280 h h3 h16 h15 h9 _x15 h8
theorem c8811 (_x25 : ¬ p 4 7) (_x16 : ¬ p 2 5) (_x10 : ¬ p 1 4) (_x3 : p 0 3) (_x18 : p 2 7) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 1 6 := Classical.byContradiction (fun t => c2467 h t _x10 _x25 h0 _x16 _x17)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c815 h h1 t _x10 _x25 h0 _x16)
  have h4 : ¬ p 1 2 := fun t => c660 h _x6 _x3 _x22 _x18 t h2
  have h5 : ¬ p 4 6 := fun t => c1310 h _x7 h3 h2 t _x19 _x22
  exact c2435 h _x11 h4 _x17 h5 _x25 h0
theorem c8812 (_x1 : p 0 1) (_x4 : p 0 4) (_x12 : ¬ p 1 6) (_x13 : p 1 7) (_x5 : p 0 5) (_x25 : p 4 7) (_x18 : p 2 7) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 3 6 := fun t => c1318 h _x6 _x1 _x13 _x25 _x19 t
  have h2 : ¬ p 4 5 := fun t => c1214 h _x5 _x1 _x13 _x22 _x19 t
  have h3 : ¬ p 2 3 := fun t => c278 h _x4 _x1 _x13 _x18 t _x19
  exact c2157 h _x12 _x11 h2 h0 h3 h1
theorem c8813 (_x24 : ¬ p 4 6) (_x16 : ¬ p 2 5) (_x10 : ¬ p 1 4) (_x3 : p 0 3) (_x18 : p 2 7) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c8811 h t _x16 _x10 _x3 _x18 _x7 _x6 _x11 _x17 _x19 _x22)
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : p 0 5 := Classical.byContradiction (fun t => c753 h t h2 _x17 _x24 _x10 _x11)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c2457 h t _x10 _x24 _x17 _x16 h0)
  have h5 : ¬ p 1 6 := fun t => c1328 h _x6 _x3 _x19 h1 h4 t
  have h6 : p 0 4 := Classical.byContradiction (fun t => c743 h t h2 _x16 _x11 h5 _x24)
  have h7 : ¬ p 0 1 := fun t => c8812 h t h6 h5 h4 h3 h1 _x18 _x6 _x11 _x19 _x22
  have h8 : p 5 6 := Classical.byContradiction (fun t => c695 h h2 h7 _x10 _x24 t _x16)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c715 h h2 h7 h5 _x24 t _x16)
  exact c2040 h _x7 _x6 h8 h9 _x19 _x22
theorem c8814 (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x14 : ¬ p 2 3) (_x24 : p 4 6) (_x25 : p 4 7) (_x10 : ¬ p 1 4) (_x3 : p 0 3) (_x6 : p 0 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 6 := fun t => c1988 h _x5 _x3 _x22 _x25 _x24 t
  have h2 : ¬ p 3 5 := fun t => c2016 h _x6 _x5 t _x22 _x25 _x24
  exact c2125 h _x12 _x10 h0 _x14 h2 h1
theorem c8815 (_x12 : ¬ p 1 6) (_x14 : ¬ p 2 3) (_x24 : p 4 6) (_x25 : p 4 7) (_x10 : ¬ p 1 4) (_x3 : p 0 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 0 5 := fun t => c8814 h t _x12 _x14 _x24 _x25 _x10 _x3 _x6 _x22
  have h3 : p 5 6 := Classical.byContradiction (fun t => c735 h h2 h1 h0 _x10 _x12 t)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c749 h h2 h1 _x17 _x12 _x10 t)
  exact c2040 h _x7 _x6 h3 h4 _x19 _x22
theorem c8816 (_x14 : ¬ p 2 3) (_x24 : p 4 6) (_x22 : p 3 7) (_x25 : p 4 7) (_x10 : ¬ p 1 4) (_x3 : p 0 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : p 1 6 := Classical.byContradiction (fun t => c8815 h t _x14 _x24 _x25 _x10 _x3 _x7 _x6 _x17 _x19 _x22)
  have h3 : ¬ p 1 7 := fun t => c1328 h _x6 _x3 _x19 _x25 t h2
  have h4 : ¬ p 1 3 := fun t => c1322 h _x7 _x3 t h2 _x24 _x25
  have h5 : p 5 6 := Classical.byContradiction (fun t => c2449 h h3 _x10 h1 _x17 t h0)
  have h6 : p 4 5 := Classical.byContradiction (fun t => c2209 h h3 h4 _x14 h1 t h0)
  exact c2040 h _x7 _x6 h5 h6 _x19 _x22
theorem c8817 (_x16 : ¬ p 2 5) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x3 : p 0 3) (_x18 : p 2 7) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c8811 h t _x16 _x10 _x3 _x18 _x7 _x6 _x11 _x17 _x19 _x22)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c8813 h t _x16 _x10 _x3 _x18 _x7 _x6 _x11 _x17 _x19 _x22)
  have h2 : ¬ p 2 3 := fun t => c1824 h _x7 _x6 h1 _x19 t _x18
  exact c8816 h h2 h1 _x22 h0 _x10 _x3 _x7 _x6 _x17 _x19
theorem c8818 (_x10 : ¬ p 1 4) (_x3 : p 0 3) (_x18 : p 2 7) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : p 2 5 := Classical.byContradiction (fun t => c8817 h t _x10 _x22 _x3 _x18 _x7 _x6 _x11 _x17 _x19)
  have h4 : ¬ p 5 6 := fun t => c1864 h _x6 _x3 _x22 _x18 h3 t
  have h5 : ¬ p 4 5 := fun t => c1698 h _x7 _x3 _x19 t h3 _x18
  have h6 : p 1 7 := Classical.byContradiction (fun t => c2449 h t _x10 h1 _x17 h4 h0)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c755 h t h2 _x17 h4 _x11 _x10)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c691 h h2 t _x10 h5 h4 _x17)
  have h9 : ¬ p 3 5 := fun t => c520 h _x3 h8 h6 _x18 h3 t
  have h10 : ¬ p 1 6 := fun t => c1348 h _x6 h7 _x19 _x22 h6 t
  have h11 : ¬ p 4 6 := fun t => c1314 h _x6 h8 h6 _x22 _x19 t
  have h12 : ¬ p 2 3 := fun t => c278 h h7 h8 h6 _x18 t _x19
  have h13 : ¬ p 1 2 := fun t => c250 h h7 h8 t _x18 _x22 _x19
  exact c2045 h h10 h13 h12 h9 h5 h11
theorem c8819 (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x12 : ¬ p 1 6) (_x10 : p 1 4) (_x3 : p 0 3) (_x18 : p 2 7) (_x7 : p 0 7) (_x11 : ¬ p 1 5) (_x19 : p 3 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : p 0 5 := Classical.byContradiction (fun t => c739 h t h2 h1 _x24 _x12 _x11)
  have h4 : ¬ p 2 5 := fun t => c1700 h h3 _x3 _x19 _x25 _x18 t
  have h5 : p 0 4 := Classical.byContradiction (fun t => c743 h t h2 h4 _x11 _x12 _x24)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c2489 h t _x12 _x24 h1 h4 h0)
  have h7 : ¬ p 2 3 := fun t => c340 h h5 _x3 t _x18 h6 _x10
  have h8 : ¬ p 3 5 := fun t => c1292 h _x7 h3 t _x19 _x10 h6
  exact c2153 h _x12 _x11 h8 h7 h1 _x24
theorem c8820 (_x3 : p 0 3) (_x18 : p 2 7) (_x22 : p 3 7) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : p 1 4 := Classical.byContradiction (fun t => c8818 h t _x3 _x18 _x7 _x6 _x11 _x17 _x19 _x22)
  have h3 : ¬ p 1 6 := fun t => c1360 h _x7 _x6 t h2 _x19 _x22
  have h4 : p 4 7 := Classical.byContradiction (fun t => c2483 h h3 _x11 h0 t h1 _x17)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c8819 h t h4 h3 h2 _x3 _x18 _x7 _x11 _x19)
  have h6 : ¬ p 1 7 := fun t => c1336 h _x6 _x3 _x22 t h2 h5
  have h7 : ¬ p 2 3 := fun t => c1824 h _x7 _x6 h5 _x19 t _x18
  have h8 : ¬ p 1 3 := fun t => c1366 h _x7 _x6 h5 h2 t _x22
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2485 h h6 h3 _x17 h1 t h0)
  have h10 : p 5 6 := Classical.byContradiction (fun t => c2377 h h6 h8 h7 _x17 t h0)
  exact c2040 h _x7 _x6 h10 h9 _x19 _x22
theorem c8821 (_x24 : p 4 6) (_x10 : p 1 4) (_x18 : p 2 7) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 6 := fun t => c1360 h _x7 _x6 t _x10 _x19 _x22
  have h1 : ¬ p 0 3 := fun t => c8820 h t _x18 _x22 _x7 _x6 _x11 _x17 _x19
  have h2 : ¬ p 2 3 := fun t => c1824 h _x7 _x6 _x24 _x19 t _x18
  have h3 : ¬ p 0 2 := fun t => c1770 h _x6 t _x18 _x22 _x19 _x24
  have h4 : ¬ p 1 3 := fun t => c1366 h _x7 _x6 _x24 _x10 t _x22
  have h5 : p 0 5 := Classical.byContradiction (fun t => c459 h t h1 h2 _x17 h0 _x11)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c443 h h1 h3 _x17 t _x11 h4)
  exact c2024 h _x7 h5 h6 _x24 _x19 _x22
theorem c8822 (_x14 : ¬ p 2 3) (_x24 : ¬ p 4 6) (_x12 : ¬ p 1 6) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : p 4 7 := Classical.byContradiction (fun t => c2483 h _x12 _x11 h0 t h1 _x17)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c165 h _x3 t _x12 _x24 h1 _x14)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c2153 h _x12 _x11 t _x14 h1 _x24)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c459 h t _x3 _x14 _x17 _x12 _x11)
  exact c1198 h h5 h3 _x10 h2 _x22 h4
theorem c8823 (_x5 : p 0 5) (_x10 : p 1 4) (_x18 : p 2 7) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  have h2 : ¬ p 0 3 := fun t => c8820 h t _x18 _x22 _x7 _x6 _x11 _x17 _x19
  have h3 : ¬ p 1 6 := fun t => c1360 h _x7 _x6 t _x10 _x19 _x22
  have h4 : ¬ p 4 6 := fun t => c8821 h t _x10 _x18 _x7 _x6 _x11 _x17 _x19 _x22
  have h5 : p 2 3 := Classical.byContradiction (fun t => c8822 h t h4 h3 _x10 h2 _x11 _x17 _x22)
  have h6 : ¬ p 0 1 := fun t => c270 h _x7 t _x10 _x19 h5 _x18
  have h7 : p 4 7 := Classical.byContradiction (fun t => c2483 h h3 _x11 h1 t h0 _x17)
  have h8 : ¬ p 4 5 := fun t => c1752 h _x7 _x5 t _x19 h5 _x18
  have h9 : ¬ p 2 5 := fun t => c1742 h _x7 _x5 t h5 _x19 h7
  have h10 : p 1 7 := Classical.byContradiction (fun t => c2485 h t h3 _x17 h0 h8 h1)
  have h11 : p 0 4 := Classical.byContradiction (fun t => c711 h t h6 h3 _x17 h9 h8)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c1087 h h2 h6 _x11 h8 h4 t)
  exact c1344 h _x6 h11 _x10 h10 _x22 h12
theorem c8824 (_x10 : p 1 4) (_x18 : p 2 7) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 0 3 := fun t => c8820 h t _x18 _x22 _x7 _x6 _x11 _x17 _x19
  have h2 : ¬ p 1 6 := fun t => c1360 h _x7 _x6 t _x10 _x19 _x22
  have h3 : ¬ p 4 6 := fun t => c8821 h t _x10 _x18 _x7 _x6 _x11 _x17 _x19 _x22
  have h4 : p 2 3 := Classical.byContradiction (fun t => c8822 h t h3 h2 _x10 h1 _x11 _x17 _x22)
  have h5 : ¬ p 0 1 := fun t => c270 h _x7 t _x10 _x19 h4 _x18
  have h6 : ¬ p 0 5 := fun t => c8823 h t _x10 _x18 _x7 _x6 _x11 _x17 _x19 _x22
  have h7 : p 0 2 := Classical.byContradiction (fun t => c739 h h6 t h0 h3 h2 _x11)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c709 h h6 h5 h2 _x17 h0 t)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c713 h h6 h5 h2 h3 h0 t)
  exact c1662 h _x7 h7 h9 h8 _x19 _x22
theorem c8825 (_x5 : ¬ p 0 5) (_x25 : p 4 7) (_x12 : ¬ p 1 6) (_x24 : ¬ p 4 6) (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x18 : p 2 7) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x19 : p 3 4) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : p 0 2 := Classical.byContradiction (fun t => c739 h _x5 t h0 _x24 _x12 _x11)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c1137 h _x5 _x3 t _x24 _x10 _x11)
  exact c1774 h _x6 h1 _x18 _x25 _x19 h2
theorem c8826 (_x2 : p 0 2) (_x13 : p 1 7) (_x25 : p 4 7) (_x14 : p 2 3) (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x18 : p 2 7) (_x6 : p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 3 6 := fun t => c1774 h _x6 _x2 _x18 _x25 _x19 t
  have h2 : ¬ p 0 1 := fun t => c288 h _x2 t _x13 _x25 _x19 _x14
  exact c147 h _x3 h2 _x10 h0 _x17 h1
theorem c8827 (_x12 : ¬ p 1 6) (_x14 : p 2 3) (_x24 : ¬ p 4 6) (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x18 : p 2 7) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : p 4 7 := Classical.byContradiction (fun t => c2483 h _x12 _x11 h0 t h1 _x17)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c8825 h t h2 _x12 _x24 _x10 _x3 _x18 _x6 _x11 _x19)
  have h4 : ¬ p 4 5 := fun t => c1752 h _x7 h3 t _x19 _x14 _x18
  have h5 : p 1 7 := Classical.byContradiction (fun t => c2485 h t _x12 _x17 h1 h4 h0)
  have h6 : ¬ p 0 2 := fun t => c8826 h t h5 h2 _x14 _x10 _x3 _x18 _x6 _x17 _x19
  have h7 : p 3 6 := Classical.byContradiction (fun t => c191 h _x3 h6 h1 _x10 _x12 t)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c751 h t h6 _x17 _x12 _x11 h4)
  exact c1810 h _x6 h8 h2 _x18 _x14 h7
theorem c8828 (_x14 : p 2 3) (_x24 : ¬ p 4 6) (_x18 : p 2 7) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 4 := fun t => c8824 h t _x18 _x7 _x6 _x11 _x17 _x19 _x22
  have h2 : ¬ p 0 3 := fun t => c8820 h t _x18 _x22 _x7 _x6 _x11 _x17 _x19
  have h3 : p 1 6 := Classical.byContradiction (fun t => c8827 h t _x14 _x24 h1 h2 _x18 _x7 _x6 _x11 _x17 _x19)
  have h4 : ¬ p 1 2 := fun t => c662 h _x7 _x6 h3 t _x14 _x22
  have h5 : ¬ p 1 3 := fun t => c664 h _x7 _x6 h3 t _x14 _x18
  have h6 : p 4 7 := Classical.byContradiction (fun t => c2435 h _x11 h4 _x17 _x24 t h0)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c203 h h2 t _x17 _x24 h1 h5)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c207 h t h2 h5 h4 _x17 _x24)
  have h9 : ¬ p 3 6 := fun t => c1774 h _x6 h7 _x18 h6 _x19 t
  have h10 : ¬ p 1 7 := fun t => c632 h _x6 h7 _x14 _x22 t h3
  have h11 : p 0 5 := Classical.byContradiction (fun t => c467 h t h2 h9 _x17 h4 _x11)
  exact c4181 h _x24 _x11 h10 _x17 h0 _x19 _x22 h1 h11 h8
theorem c8829 (_x24 : ¬ p 4 6) (_x18 : p 2 7) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : ¬ p 1 4 := fun t => c8824 h t _x18 _x7 _x6 _x11 _x17 _x19 _x22
  have h3 : ¬ p 0 3 := fun t => c8820 h t _x18 _x22 _x7 _x6 _x11 _x17 _x19
  have h4 : ¬ p 2 3 := fun t => c8828 h t _x24 _x18 _x7 _x6 _x11 _x17 _x19 _x22
  have h5 : p 0 5 := Classical.byContradiction (fun t => c97 h t h3 h4 h1 h2 _x11)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c2145 h _x11 h2 _x24 _x17 h4 t)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c153 h h3 t h2 _x24 _x17 h4)
  have h8 : ¬ p 1 2 := fun t => c490 h h5 h7 t _x18 _x22 h6
  have h9 : p 4 7 := Classical.byContradiction (fun t => c2435 h _x11 h8 _x17 _x24 t h0)
  have h10 : ¬ p 5 6 := fun t => c2038 h _x7 _x6 t h6 _x19 h9
  have h11 : ¬ p 1 7 := fun t => c1218 h h5 h7 t h9 _x19 h6
  exact c2449 h h11 h2 h1 _x17 h10 h0
theorem c8830 (_x18 : p 2 7) (_x7 : p 0 7) (_x22 : p 3 7) (_x19 : p 3 4) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : ¬ p 0 3 := fun t => c8820 h t _x18 _x22 _x7 _x6 _x11 _x17 _x19
  have h3 : ¬ p 1 4 := fun t => c8824 h t _x18 _x7 _x6 _x11 _x17 _x19 _x22
  have h4 : p 4 6 := Classical.byContradiction (fun t => c8829 h t _x18 _x7 _x6 _x11 _x17 _x19 _x22)
  have h5 : ¬ p 2 3 := fun t => c1824 h _x7 _x6 h4 _x19 t _x18
  have h6 : ¬ p 0 2 := fun t => c1770 h _x6 t _x18 _x22 _x19 h4
  have h7 : p 0 5 := Classical.byContradiction (fun t => c97 h t h2 h5 h1 h3 _x11)
  have h8 : p 3 5 := Classical.byContradiction (fun t => c71 h h2 h6 h1 h3 _x11 t)
  have h9 : ¬ p 5 6 := fun t => c2024 h _x7 h7 t h4 _x19 _x22
  have h10 : ¬ p 4 7 := fun t => c2016 h _x6 h7 h8 _x22 t h4
  have h11 : p 1 7 := Classical.byContradiction (fun t => c2449 h t h3 h1 _x17 h9 h0)
  have h12 : p 0 1 := Classical.byContradiction (fun t => c393 h h2 t _x11 h9 _x17 h5)
  have h13 : p 0 4 := Classical.byContradiction (fun t => c755 h t h6 _x17 h9 _x11 h3)
  have h14 : p 3 6 := Classical.byContradiction (fun t => c2583 h h1 h5 t h9 h0 h10)
  exact c1316 h h13 h12 h11 _x22 h14 h4
theorem c8831 (_x25 : ¬ p 4 7) (_x10 : ¬ p 1 4) (_x18 : ¬ p 2 7) (_x7 : p 0 7) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : p 4 6 := Classical.byContradiction (fun t => c2459 h _x11 _x10 t _x17 _x18 h0)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c2465 h _x11 _x10 _x25 _x18 _x17 t)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c2483 h t _x11 h0 _x25 h1 _x17)
  have h5 : ¬ p 0 5 := fun t => c2024 h _x7 t h3 h2 _x19 _x22
  have h6 : ¬ p 0 1 := fun t => c1310 h _x7 t h4 h2 _x19 _x22
  exact c807 h h5 h6 _x10 h1 _x18 h0
theorem c8832 (_x5 : ¬ p 0 5) (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  have h2 : ¬ p 2 7 := fun t => c8830 h t _x7 _x22 _x19 _x6 _x11 _x17
  have h3 : p 4 7 := Classical.byContradiction (fun t => c8831 h t _x10 h2 _x7 _x11 _x17 _x19 _x22)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c2459 h _x11 _x10 t _x17 h2 h1)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c807 h _x5 t _x10 h0 h2 h1)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c97 h _x5 _x3 t h0 _x10 _x11)
  have h7 : ¬ p 1 7 := fun t => c1314 h _x6 h5 t _x22 _x19 h4
  have h8 : ¬ p 1 6 := fun t => c1310 h _x7 h5 t h4 _x19 _x22
  have h9 : ¬ p 0 2 := fun t => c1756 h _x6 t h6 _x22 h3 h4
  exact c1019 h _x5 h9 _x17 h8 h7 h1
theorem c8833 (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : ¬ p 2 7 := fun t => c8830 h t _x7 _x22 _x19 _x6 _x11 _x17
  have h3 : p 4 6 := Classical.byContradiction (fun t => c2459 h _x11 _x10 t _x17 h2 h0)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c8831 h t _x10 h2 _x7 _x11 _x17 _x19 _x22)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c8832 h t _x10 _x3 _x7 _x6 _x11 _x17 _x19 _x22)
  have h6 : ¬ p 5 6 := fun t => c2024 h _x7 h5 t h3 _x19 _x22
  have h7 : ¬ p 3 5 := fun t => c2016 h _x6 h5 t _x22 h4 h3
  have h8 : p 1 7 := Classical.byContradiction (fun t => c2449 h t _x10 h1 _x17 h6 h0)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c2235 h _x10 t h7 h0 h2 h1)
  have h10 : p 0 4 := Classical.byContradiction (fun t => c1707 h t _x3 h7 h0 h2 h1)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c2131 h _x11 _x10 h1 _x17 t h7)
  exact c1352 h _x7 h10 h3 h11 h9 h8
theorem c8834 (_x3 : ¬ p 0 3) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  have h2 : ¬ p 2 7 := fun t => c8830 h t _x7 _x22 _x19 _x6 _x11 _x17
  have h3 : p 1 4 := Classical.byContradiction (fun t => c8833 h t _x3 _x7 _x6 _x11 _x17 _x19 _x22)
  have h4 : ¬ p 1 6 := fun t => c1360 h _x7 _x6 t h3 _x19 _x22
  have h5 : p 4 7 := Classical.byContradiction (fun t => c2483 h h4 _x11 h1 t h0 _x17)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c2481 h h4 _x11 h1 h2 h0 t)
  have h7 : ¬ p 1 3 := fun t => c1366 h _x7 _x6 h6 h3 t _x22
  have h8 : p 0 2 := Classical.byContradiction (fun t => c563 h _x3 t h2 h1 _x11 h7)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c2383 h h4 h7 t h1 h2 _x17)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c7604 h _x7 h6 _x19 h8 _x3 _x22 t h4 h5 h7 h9)
  exact c2016 h _x6 h10 h9 _x22 h5 h6
theorem c8835 (_x10 : p 1 4) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8834 h t _x7 _x6 _x11 _x17 _x19 _x22)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : ¬ p 2 7 := fun t => c8830 h t _x7 _x22 _x19 _x6 _x11 _x17
  have h5 : ¬ p 1 6 := fun t => c1360 h _x7 _x6 t _x10 _x19 _x22
  have h6 : p 4 7 := Classical.byContradiction (fun t => c2483 h h5 _x11 h1 t h0 _x17)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c2481 h h5 _x11 h1 h4 h0 t)
  have h8 : ¬ p 1 7 := fun t => c1336 h _x6 h2 _x22 t _x10 h7
  have h9 : ¬ p 1 3 := fun t => c1366 h _x7 _x6 h7 _x10 t _x22
  have h10 : p 4 5 := Classical.byContradiction (fun t => c2485 h h8 h5 _x17 h0 t h1)
  have h11 : p 0 5 := Classical.byContradiction (fun t => c1019 h t h3 _x17 h5 h8 h1)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c2387 h _x11 h9 t _x17 h4 h1)
  exact c2020 h _x6 h11 h10 h6 _x22 h12
theorem c8836 (_x5 : p 0 5) (_x25 : p 4 7) (_x10 : ¬ p 1 4) (_x3 : p 0 3) (_x18 : ¬ p 2 7) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : p 0 4 := Classical.byContradiction (fun t => c875 h t h2 _x18 h0 _x11 _x10)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c2459 h _x11 _x10 t _x17 _x18 h0)
  have h5 : ¬ p 5 6 := fun t => c1988 h _x5 _x3 _x22 _x25 h4 t
  have h6 : ¬ p 3 5 := fun t => c2016 h _x6 _x5 t _x22 _x25 h4
  have h7 : p 1 7 := Classical.byContradiction (fun t => c2449 h t _x10 h1 _x17 h5 h0)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c2235 h _x10 t h6 h0 _x18 h1)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c2131 h _x11 _x10 h1 _x17 t h6)
  exact c1352 h _x7 h3 h4 h9 h8 h7
theorem c8837 (_x7 : p 0 7) (_x6 : p 0 6) (_x22 : p 3 7) (_x19 : p 3 4) (_x17 : ¬ p 2 6) (_x11 : ¬ p 1 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : ¬ p 2 7 := fun t => c8830 h t _x7 _x22 _x19 _x6 _x11 _x17
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8834 h t _x7 _x6 _x11 _x17 _x19 _x22)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : ¬ p 1 4 := fun t => c8835 h t _x7 _x6 _x11 _x17 _x19 _x22
  have h6 : p 4 6 := Classical.byContradiction (fun t => c2459 h _x11 h5 t _x17 h2 h0)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c8831 h t h5 h2 _x7 _x11 _x17 _x19 _x22)
  have h8 : ¬ p 0 5 := fun t => c8836 h t h7 h5 h3 h2 _x7 _x6 _x11 _x17 _x22
  have h9 : p 0 1 := Classical.byContradiction (fun t => c807 h h8 t h5 h1 h2 h0)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c855 h h8 h4 h1 h5 t h0)
  exact c1314 h _x6 h9 h10 _x22 _x19 h6
theorem c8838 (_x18 : ¬ p 2 7) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : ¬ p 0 7 := fun t => c8837 h t _x6 _x22 _x19 _x17 _x11
  have h3 : p 0 2 := Classical.byContradiction (fun t => c853 h h2 t h1 _x10 _x11 h0)
  have h4 : ¬ p 0 3 := fun t => c5541 h t h3
  have h5 : p 1 3 := Classical.byContradiction (fun t => c329 h h2 h4 t _x10 h1 _x18)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c2459 h _x11 _x10 t _x17 _x18 h0)
  have h7 : ¬ p 1 2 := fun t => c170 h _x6 h3 t h5 _x19 h6
  have h8 : p 0 4 := Classical.byContradiction (fun t => c885 h h2 t h1 h7 _x11 h0)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c573 h h2 h4 t h7 _x11 h0)
  have h10 : ¬ p 1 6 := fun t => c184 h h8 h3 h9 h5 t h6
  have h11 : ¬ p 4 7 := fun t => c1756 h _x6 h3 h9 _x22 t h6
  exact c2483 h h10 _x11 h0 h11 h1 _x17
theorem c8839 (_x25 : ¬ p 4 7) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  have h2 : ¬ p 0 7 := fun t => c8837 h t _x6 _x22 _x19 _x17 _x11
  have h3 : p 0 2 := Classical.byContradiction (fun t => c853 h h2 t h0 _x10 _x11 h1)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c8838 h t _x10 _x6 _x11 _x17 _x19 _x22)
  have h5 : ¬ p 4 6 := fun t => c1770 h _x6 h3 h4 _x22 _x19 t
  have h6 : ¬ p 0 3 := fun t => c5541 h t h3
  have h7 : p 1 6 := Classical.byContradiction (fun t => c2483 h t _x11 h1 _x25 h0 _x17)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c2435 h _x11 t _x17 h5 _x25 h1)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c1785 h h2 h6 t _x17 h0 _x25)
  have h10 : ¬ p 1 3 := fun t => c644 h _x6 h3 h4 _x22 t h7
  have h11 : ¬ p 0 4 := fun t => c178 h t h3 h8 h7 h9 _x19
  exact c1231 h h11 h6 h10 _x11 h1 _x25
theorem c8840 (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : ¬ p 0 7 := fun t => c8837 h t _x6 _x22 _x19 _x17 _x11
  have h3 : p 0 2 := Classical.byContradiction (fun t => c853 h h2 t h1 _x10 _x11 h0)
  have h4 : ¬ p 0 3 := fun t => c5541 h t h3
  have h5 : p 2 7 := Classical.byContradiction (fun t => c8838 h t _x10 _x6 _x11 _x17 _x19 _x22)
  have h6 : ¬ p 4 6 := fun t => c1770 h _x6 h3 h5 _x22 _x19 t
  have h7 : p 4 7 := Classical.byContradiction (fun t => c8839 h t _x10 _x6 _x11 _x17 _x19 _x22)
  have h8 : ¬ p 3 6 := fun t => c1774 h _x6 h3 h5 h7 _x19 t
  have h9 : p 0 1 := Classical.byContradiction (fun t => c147 h h4 t _x10 h1 _x17 h8)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c1333 h h2 h4 h8 h6 _x10 t)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c2131 h _x11 _x10 h1 _x17 h8 t)
  have h12 : p 0 5 := Classical.byContradiction (fun t => c1137 h t h4 h8 h6 _x10 _x11)
  exact c1218 h h12 h9 h10 h7 _x19 h11
theorem c8841 (_x2 : p 0 2) (_x3 : ¬ p 0 3) (_x25 : p 4 7) (_x18 : p 2 7) (_x10 : p 1 4) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x19 : p 3 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c956 h _x6 _x2 _x18 _x25 _x10 t
  have h2 : ¬ p 3 6 := fun t => c1774 h _x6 _x2 _x18 _x25 _x19 t
  exact c1401 h _x7 _x3 h2 h1 _x11 h0
theorem c8842 (_x3 : ¬ p 0 3) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x18 : p 2 7) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  have h2 : p 1 4 := Classical.byContradiction (fun t => c8840 h t _x6 _x11 _x17 _x19 _x22)
  have h3 : ¬ p 0 7 := fun t => c8837 h t _x6 _x22 _x19 _x17 _x11
  have h4 : ¬ p 0 2 := fun t => c8841 h t _x3 _x25 _x18 h2 h3 _x6 _x11 _x19
  have h5 : p 1 6 := Classical.byContradiction (fun t => c1017 h h3 h4 _x17 t _x11 h1)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c1897 h h3 h4 h0 _x24 t h1)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c1905 h h3 h4 _x17 _x24 t h1)
  have h8 : ¬ p 3 5 := fun t => c2536 h h5 h2 _x25 _x22 t h6
  have h9 : ¬ p 1 7 := fun t => c2568 h t h5 h6 h7 _x19 _x22
  have h10 : ¬ p 1 2 := fun t => c2442 h h5 t _x18 _x25 h7 h6
  exact c539 h _x3 h4 h10 h9 h1 h8
theorem c8843 (_x3 : p 0 3) (_x25 : p 4 7) (_x10 : p 1 4) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 1 6 := fun t => c1340 h _x6 _x3 _x22 _x25 _x10 t
  exact c1017 h _x7 h1 _x17 h2 _x11 h0
theorem c8844 (_x25 : p 4 7) (_x18 : p 2 7) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  have h2 : p 1 4 := Classical.byContradiction (fun t => c8840 h t _x6 _x11 _x17 _x19 _x22)
  have h3 : ¬ p 0 7 := fun t => c8837 h t _x6 _x22 _x19 _x17 _x11
  have h4 : ¬ p 0 3 := fun t => c8843 h t _x25 h2 h3 _x6 _x11 _x17 _x22
  have h5 : ¬ p 0 2 := fun t => c8841 h t h4 _x25 _x18 h2 h3 _x6 _x11 _x19
  have h6 : p 4 6 := Classical.byContradiction (fun t => c8842 h h4 t _x25 _x18 _x6 _x11 _x17 _x19 _x22)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c1017 h h3 h5 _x17 t _x11 h1)
  have h8 : ¬ p 1 2 := fun t => c2298 h h7 t _x18 _x22 _x19 h6
  have h9 : p 0 4 := Classical.byContradiction (fun t => c885 h h3 t h0 h8 _x11 h1)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c573 h h3 h4 t h8 _x11 h1)
  have h11 : ¬ p 3 6 := fun t => c1810 h _x6 h9 _x25 _x18 h10 t
  have h12 : ¬ p 1 7 := fun t => c1348 h _x6 h9 _x19 _x22 t h7
  have h13 : ¬ p 1 3 := fun t => c1356 h _x6 h9 _x25 _x22 t h7
  exact c637 h h3 h5 _x17 h11 h13 h12
theorem c8845 (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x10 : p 1 4) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : p 1 6 := Classical.byContradiction (fun t => c2483 h t _x11 h0 _x25 h1 _x17)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c1655 h _x3 _x2 h1 _x25 h0 t)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c827 h _x2 t _x11 h0 _x25 h1)
  have h5 : ¬ p 0 5 := fun t => c1172 h _x6 t h3 _x19 _x10 h2
  have h6 : ¬ p 5 6 := fun t => c1070 h _x6 h4 _x10 _x19 h3 t
  exact c1949 h _x7 h5 h6 _x17 h1 _x25
theorem c8846 (_x3 : ¬ p 0 3) (_x18 : p 2 7) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  have h2 : ¬ p 4 7 := fun t => c8844 h t _x18 _x6 _x11 _x17 _x19 _x22
  have h3 : p 1 4 := Classical.byContradiction (fun t => c8840 h t _x6 _x11 _x17 _x19 _x22)
  have h4 : ¬ p 0 7 := fun t => c8837 h t _x6 _x22 _x19 _x17 _x11
  have h5 : p 3 6 := Classical.byContradiction (fun t => c1785 h h4 _x3 t _x17 h0 h2)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c8845 h t _x3 h2 h3 h4 _x6 _x11 _x17 _x19)
  have h7 : ¬ p 4 6 := fun t => c1770 h _x6 h6 _x18 _x22 _x19 t
  have h8 : ¬ p 1 2 := fun t => c174 h _x6 h6 t h3 _x19 h5
  exact c2435 h _x11 h8 _x17 h7 h2 h1
theorem c8847 (_x18 : p 2 7) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : p 1 4 := Classical.byContradiction (fun t => c8840 h t _x6 _x11 _x17 _x19 _x22)
  have h3 : ¬ p 0 7 := fun t => c8837 h t _x6 _x22 _x19 _x17 _x11
  have h4 : ¬ p 4 7 := fun t => c8844 h t _x18 _x6 _x11 _x17 _x19 _x22
  have h5 : p 1 6 := Classical.byContradiction (fun t => c2483 h t _x11 h0 h4 h1 _x17)
  have h6 : p 0 3 := Classical.byContradiction (fun t => c8846 h t _x18 _x6 _x11 _x17 _x19 _x22)
  have h7 : ¬ p 0 2 := fun t => c5541 h h6 t
  have h8 : ¬ p 1 2 := fun t => c660 h _x6 h6 _x22 _x18 t h5
  have h9 : p 0 4 := Classical.byContradiction (fun t => c885 h h3 t h1 h8 _x11 h0)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c901 h h3 t _x11 h8 h1 h4)
  have h11 : ¬ p 1 7 := fun t => c1348 h _x6 h9 _x19 _x22 t h5
  have h12 : ¬ p 5 6 := fun t => c1120 h h10 h6 _x19 h2 h5 t
  exact c1021 h h3 h7 _x17 h12 _x11 h11
theorem c8849 (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x25 : ¬ p 4 7) (_x10 : p 1 4) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : p 1 7 := Classical.byContradiction (fun t => c2477 h t _x11 _x26 _x17 h0 _x25)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c1897 h _x7 h2 h0 t _x26 h1)
  exact c1336 h _x6 _x3 _x22 h3 _x10 h4
theorem c8850 (_x3 : p 0 3) (_x25 : ¬ p 4 7) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  have h2 : p 1 6 := Classical.byContradiction (fun t => c2483 h t _x11 h1 _x25 h0 _x17)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c8840 h t _x6 _x11 _x17 _x19 _x22)
  have h4 : ¬ p 0 7 := fun t => c8837 h t _x6 _x22 _x19 _x17 _x11
  have h5 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h6 : p 5 6 := Classical.byContradiction (fun t => c8849 h t _x3 _x25 h3 h4 _x6 _x11 _x17 _x22)
  have h7 : ¬ p 0 5 := fun t => c1120 h t _x3 _x19 h3 h2 h6
  have h8 : p 1 7 := Classical.byContradiction (fun t => c859 h h7 h5 h0 _x25 t _x11)
  have h9 : p 4 6 := Classical.byContradiction (fun t => c1907 h h7 h5 _x17 t _x25 h1)
  exact c1336 h _x6 _x3 _x22 h8 h3 h9
theorem c8851 (_x25 : ¬ p 4 7) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  have h2 : p 1 4 := Classical.byContradiction (fun t => c8840 h t _x6 _x11 _x17 _x19 _x22)
  have h3 : ¬ p 0 7 := fun t => c8837 h t _x6 _x22 _x19 _x17 _x11
  have h4 : p 1 6 := Classical.byContradiction (fun t => c2483 h t _x11 h1 _x25 h0 _x17)
  have h5 : ¬ p 0 3 := fun t => c8850 h t _x25 _x6 _x11 _x17 _x19 _x22
  have h6 : p 3 6 := Classical.byContradiction (fun t => c1785 h h3 h5 t _x17 h0 _x25)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c8845 h t h5 _x25 h2 h3 _x6 _x11 _x17 _x19)
  have h8 : ¬ p 2 3 := fun t => c186 h _x6 h7 t _x19 h2 h4
  have h9 : ¬ p 1 2 := fun t => c174 h _x6 h7 t h2 _x19 h6
  exact c573 h h3 h5 h8 h9 _x11 h1
theorem c8852 (_x14 : ¬ p 2 3) (_x2 : p 0 2) (_x3 : ¬ p 0 3) (_x10 : p 1 4) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : p 1 2 := Classical.byContradiction (fun t => c573 h _x7 _x3 _x14 t _x11 h0)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c1849 h _x7 _x3 _x14 _x17 t h0)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c1681 h _x7 _x3 _x14 h1 t h0)
  exact c722 h _x6 _x2 h2 _x10 h4 h3
theorem c8853 (_x2 : p 0 2) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  have h2 : ¬ p 0 7 := fun t => c8837 h t _x6 _x22 _x19 _x17 _x11
  have h3 : p 1 4 := Classical.byContradiction (fun t => c8840 h t _x6 _x11 _x17 _x19 _x22)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c8851 h t _x6 _x11 _x17 _x19 _x22)
  have h5 : ¬ p 0 3 := fun t => c8843 h t h4 h3 h2 _x6 _x11 _x17 _x22
  have h6 : ¬ p 2 7 := fun t => c8847 h t _x6 _x11 _x17 _x19 _x22
  have h7 : p 2 3 := Classical.byContradiction (fun t => c8852 h t _x2 h5 h3 h2 _x6 _x11 _x17)
  have h8 : ¬ p 4 6 := fun t => c1756 h _x6 _x2 h7 _x22 h4 t
  have h9 : ¬ p 1 6 := fun t => c186 h _x6 _x2 h7 _x19 h3 t
  exact c2481 h h9 _x11 h1 h6 h0 h8
theorem c8854 (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x22 : p 3 7) (_x19 : p 3 4) (_x17 : ¬ p 2 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : ¬ p 0 7 := fun t => c8837 h t _x6 _x22 _x19 _x17 _x11
  have h3 : p 1 4 := Classical.byContradiction (fun t => c8840 h t _x6 _x11 _x17 _x19 _x22)
  have h4 : ¬ p 2 7 := fun t => c8847 h t _x6 _x11 _x17 _x19 _x22
  have h5 : p 4 7 := Classical.byContradiction (fun t => c8851 h t _x6 _x11 _x17 _x19 _x22)
  have h6 : ¬ p 0 3 := fun t => c8843 h t h5 h3 h2 _x6 _x11 _x17 _x22
  have h7 : ¬ p 0 2 := fun t => c8853 h t _x6 _x11 _x17 _x19 _x22
  have h8 : p 1 3 := Classical.byContradiction (fun t => c563 h h6 h7 h4 h0 _x11 t)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c1017 h h2 h7 _x17 t _x11 h0)
  have h10 : ¬ p 0 4 := fun t => c1356 h _x6 t h5 _x22 h8 h9
  have h11 : p 5 6 := Classical.byContradiction (fun t => c1921 h h2 h10 h1 _x17 t h0)
  have h12 : p 3 5 := Classical.byContradiction (fun t => c1707 h h10 h6 t h0 h4 h1)
  exact c2536 h h9 h3 h5 _x22 h12 h11
theorem c8855 (_x18 : ¬ p 2 7) (_x12 : p 1 6) (_x3 : ¬ p 0 3) (_x25 : p 4 7) (_x10 : p 1 4) (_x7 : ¬ p 0 7) (_x6 : ¬ p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  have h2 : p 1 2 := Classical.byContradiction (fun t => c1049 h _x7 _x6 _x17 t _x11 h1)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c1957 h _x7 _x6 _x17 h0 t h1)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c1855 h _x6 _x3 t h1 _x18 _x17)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c991 h _x6 t _x11 h1 _x18 _x17)
  have h6 : ¬ p 5 6 := fun t => c2536 h _x12 _x10 _x25 _x22 h4 t
  have h7 : ¬ p 0 5 := fun t => c1198 h t h5 _x10 _x25 _x22 h4
  have h8 : ¬ p 2 5 := fun t => c2188 h _x10 h2 t h4 _x22 _x25
  have h9 : p 3 6 := Classical.byContradiction (fun t => c7502 h h8 t _x12 h3 _x10 _x3 _x7 _x6 h4)
  have h10 : p 0 4 := Classical.byContradiction (fun t => c1923 h _x6 t h0 _x18 h1 h6)
  exact c4340 h _x6 _x11 h9 _x18 h1 _x17 _x22 h0 h7 h10
theorem c8856 (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x25 : p 4 7) (_x10 : p 1 4) (_x7 : ¬ p 0 7) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : ¬ p 0 6 := fun t => c8854 h t _x11 _x22 _x19 _x17
  have h3 : p 1 2 := Classical.byContradiction (fun t => c1049 h _x7 h2 _x17 t _x11 h0)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c1957 h _x7 h2 _x17 h1 t h0)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c1017 h _x7 _x2 _x17 t _x11 h0)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c8855 h t h5 _x3 _x25 _x10 _x7 h2 _x11 _x17 _x22)
  have h7 : ¬ p 3 5 := fun t => c2200 h _x10 h3 h6 _x22 t h4
  have h8 : ¬ p 4 6 := fun t => c2298 h h5 h3 h6 _x22 _x19 t
  have h9 : ¬ p 5 6 := fun t => c2442 h h5 h3 h6 _x25 h4 t
  exact c1535 h _x3 _x2 h1 h8 h9 h7
theorem c8857 (_x12 : p 1 6) (_x3 : ¬ p 0 3) (_x25 : p 4 7) (_x10 : p 1 4) (_x7 : ¬ p 0 7) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  have h2 : p 0 2 := Classical.byContradiction (fun t => c8856 h t _x3 _x25 _x10 _x7 _x11 _x17 _x19 _x22)
  have h3 : ¬ p 0 6 := fun t => c8854 h t _x11 _x22 _x19 _x17
  have h4 : p 1 2 := Classical.byContradiction (fun t => c1049 h _x7 h3 _x17 t _x11 h1)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c1957 h _x7 h3 _x17 h0 t h1)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c8855 h t _x12 _x3 _x25 _x10 _x7 h3 _x11 _x17 _x22)
  have h7 : ¬ p 3 5 := fun t => c2200 h _x10 h4 h6 _x22 t h5
  have h8 : ¬ p 4 6 := fun t => c2298 h _x12 h4 h6 _x22 _x19 t
  have h9 : ¬ p 5 6 := fun t => c2442 h _x12 h4 h6 _x25 h5 t
  have h10 : ¬ p 3 6 := fun t => c2302 h _x12 h4 h6 _x25 _x19 t
  have h11 : ¬ p 0 1 := fun t => c272 h h2 t _x10 _x19 _x22 h6
  have h12 : p 1 7 := Classical.byContradiction (fun t => c1389 h h3 h11 t h1 h7 h10)
  have h13 : p 1 3 := Classical.byContradiction (fun t => c7854 h h5 _x22 h8 h12 t h2 _x3 h7 h4 _x17 h3)
  exact c5619 h _x25 _x22 h13 h9 h2
theorem c8858 (_x18 : p 2 7) (_x21 : p 3 6) (_x12 : ¬ p 1 6) (_x3 : ¬ p 0 3) (_x10 : p 1 4) (_x8 : p 1 2) (_x23 : p 4 5) (_x6 : ¬ p 0 6) (_x11 : ¬ p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  have h2 : ¬ p 3 5 := fun t => c2200 h _x10 _x8 _x18 _x22 t _x23
  have h3 : ¬ p 4 6 := fun t => c2300 h _x10 _x8 _x18 _x22 _x21 t
  have h4 : p 2 3 := Classical.byContradiction (fun t => c2153 h _x12 _x11 h2 t h0 h3)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c1581 h _x6 _x3 h2 t h0 h3)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c1399 h _x6 _x3 h2 h1 t _x12)
  exact c2262 h h6 _x10 _x23 h5 h4 _x22
theorem c8859 (_x3 : ¬ p 0 3) (_x25 : p 4 7) (_x10 : p 1 4) (_x7 : ¬ p 0 7) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  have h2 : ¬ p 0 6 := fun t => c8854 h t _x11 _x22 _x19 _x17
  have h3 : p 1 2 := Classical.byContradiction (fun t => c1049 h _x7 h2 _x17 t _x11 h1)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c1957 h _x7 h2 _x17 h0 t h1)
  have h5 : ¬ p 1 6 := fun t => c8857 h t _x3 _x25 _x10 _x7 _x11 _x17 _x19 _x22
  have h6 : p 3 6 := Classical.byContradiction (fun t => c1401 h _x7 _x3 t h5 _x11 h1)
  have h7 : ¬ p 2 7 := fun t => c8858 h t h6 h5 _x3 _x10 h3 h4 h2 _x11 _x22
  have h8 : p 3 5 := Classical.byContradiction (fun t => c1855 h h2 _x3 t h1 h7 _x17)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c991 h h2 t _x11 h1 h7 _x17)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c1029 h _x7 t _x11 h5 _x17 h7)
  exact c1198 h h10 h9 _x10 _x25 _x22 h8
theorem c8860 (_x1 : p 0 1) (_x12 : p 1 6) (_x3 : p 0 3) (_x25 : p 4 7) (_x23 : p 4 5) (_x7 : ¬ p 0 7) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : ¬ p 4 6 := fun t => c1312 h _x3 _x1 _x12 t _x25 _x22
  have h4 : ¬ p 5 6 := fun t => c1104 h _x3 _x1 _x12 t _x23 _x19
  exact c1897 h _x7 h2 h0 h3 h4 h1
theorem c8861 (_x25 : p 4 7) (_x10 : p 1 4) (_x7 : ¬ p 0 7) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  have h2 : ¬ p 0 6 := fun t => c8854 h t _x11 _x22 _x19 _x17
  have h3 : p 1 2 := Classical.byContradiction (fun t => c1049 h _x7 h2 _x17 t _x11 h1)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c1957 h _x7 h2 _x17 h0 t h1)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c8859 h t _x25 _x10 _x7 _x11 _x17 _x19 _x22)
  have h6 : ¬ p 0 2 := fun t => c5541 h h5 t
  have h7 : p 1 6 := Classical.byContradiction (fun t => c1017 h _x7 h6 _x17 t _x11 h1)
  have h8 : ¬ p 0 1 := fun t => c8860 h t h7 h5 _x25 h4 _x7 _x19 _x22
  have h9 : p 2 7 := Classical.byContradiction (fun t => c991 h h2 h8 _x11 h1 t _x17)
  have h10 : ¬ p 3 5 := fun t => c2200 h _x10 h3 h9 _x22 t h4
  have h11 : ¬ p 3 6 := fun t => c2302 h h7 h3 h9 _x25 _x19 t
  exact c1833 h _x7 h6 _x17 h11 h10 h1
theorem c8862 (_x3 : p 0 3) (_x12 : p 1 6) (_x5 : p 0 5) (_x25 : ¬ p 4 7) (_x10 : p 1 4) (_x6 : ¬ p 0 6) (_x19 : p 3 4) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : ¬ p 5 6 := fun t => c1120 h _x5 _x3 _x19 _x10 _x12 t
  exact c1899 h _x6 h2 h0 _x25 h1 h3
theorem c8863 (_x10 : p 1 4) (_x7 : ¬ p 0 7) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : ¬ p 0 6 := fun t => c8854 h t _x11 _x22 _x19 _x17
  have h3 : p 1 2 := Classical.byContradiction (fun t => c1049 h _x7 h2 _x17 t _x11 h0)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c1957 h _x7 h2 _x17 h1 t h0)
  have h5 : ¬ p 4 7 := fun t => c8861 h t _x10 _x7 _x11 _x17 _x19 _x22
  have h6 : p 0 5 := Classical.byContradiction (fun t => c1955 h h2 t h0 h5 h1 _x17)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c2483 h t _x11 h0 h5 h1 _x17)
  have h8 : ¬ p 0 3 := fun t => c8862 h t h7 h6 h5 _x10 h2 _x19
  have h9 : p 3 6 := Classical.byContradiction (fun t => c1785 h _x7 h8 t _x17 h1 h5)
  have h10 : ¬ p 0 1 := fun t => c1094 h h6 t h7 h9 _x19 h4
  have h11 : ¬ p 2 5 := fun t => c2070 h h7 h3 t h4 _x19 h9
  exact c817 h _x7 h10 _x11 h11 h1 h5
theorem c8864 (_x7 : ¬ p 0 7) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : ¬ p 0 6 := fun t => c8854 h t _x11 _x22 _x19 _x17
  have h3 : p 4 5 := Classical.byContradiction (fun t => c1957 h _x7 h2 _x17 h1 t h0)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c1049 h _x7 h2 _x17 t _x11 h0)
  have h5 : ¬ p 1 4 := fun t => c8863 h t _x7 _x11 _x17 _x19 _x22
  have h6 : p 0 2 := Classical.byContradiction (fun t => c853 h _x7 t h1 h5 _x11 h0)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c783 h h2 t _x11 h5 h1 _x17)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c979 h _x7 h2 _x17 h1 h5 t)
  have h9 : ¬ p 0 3 := fun t => c5541 h t h6
  have h10 : ¬ p 3 5 := fun t => c538 h h7 h6 h4 h8 _x22 t
  have h11 : ¬ p 4 7 := fun t => c850 h h7 h6 h4 h8 t h3
  exact c1245 h _x7 h9 h10 _x11 h5 h11
theorem c8865 (_x9 : p 1 3) (_x18 : p 2 7) (_x25 : ¬ p 4 7) (_x10 : ¬ p 1 4) (_x7 : p 0 7) (_x6 : ¬ p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  have h2 : p 1 6 := Classical.byContradiction (fun t => c2483 h t _x11 h1 _x25 h0 _x17)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c783 h _x6 t _x11 _x10 h0 _x17)
  have h4 : ¬ p 5 6 := fun t => c1422 h _x7 h3 t h2 _x9 _x22
  have h5 : p 1 7 := Classical.byContradiction (fun t => c2449 h t _x10 h0 _x17 h4 h1)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c733 h _x6 t h0 _x10 _x11 h4)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c1443 h _x6 t _x10 _x25 h1 h4)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c7789 h _x25 h5 t _x18 h4 _x9 h6 _x6)
  exact c616 h h6 h7 h2 h8 _x22 _x18
theorem c8866 (_x25 : ¬ p 4 7) (_x10 : ¬ p 1 4) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : ¬ p 0 6 := fun t => c8854 h t _x11 _x22 _x19 _x17
  have h3 : p 0 5 := Classical.byContradiction (fun t => c783 h h2 t _x11 _x10 h1 _x17)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c8864 h t _x11 _x17 _x19 _x22)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c8831 h _x25 _x10 t h4 _x11 _x17 _x19 _x22)
  have h6 : ¬ p 1 3 := fun t => c8865 h t h5 _x25 _x10 h4 h2 _x11 _x17 _x22
  have h7 : p 0 3 := Classical.byContradiction (fun t => c209 h h2 t h6 _x10 h1 _x17)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c2211 h _x11 h6 t h1 _x25 h0)
  have h9 : ¬ p 0 2 := fun t => c5541 h h7 t
  have h10 : p 5 6 := Classical.byContradiction (fun t => c733 h h2 h9 h1 _x10 _x11 t)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c189 h h2 h9 h1 _x10 h6 t)
  exact c1880 h h4 h3 h10 h11 h8 h5
theorem c8867 (_x3 : p 0 3) (_x10 : ¬ p 1 4) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  have h2 : p 4 7 := Classical.byContradiction (fun t => c8866 h t _x10 _x11 _x17 _x19 _x22)
  have h3 : ¬ p 0 6 := fun t => c8854 h t _x11 _x22 _x19 _x17
  have h4 : p 0 5 := Classical.byContradiction (fun t => c783 h h3 t _x11 _x10 h0 _x17)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c8864 h t _x11 _x17 _x19 _x22)
  have h6 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h7 : p 5 6 := Classical.byContradiction (fun t => c733 h h3 h6 h0 _x10 _x11 t)
  have h8 : ¬ p 4 6 := fun t => c2024 h h5 h4 h7 t _x19 _x22
  have h9 : p 2 5 := Classical.byContradiction (fun t => c741 h h3 h6 t _x11 _x10 h8)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c2459 h _x11 _x10 h8 _x17 t h1)
  exact c1700 h h4 _x3 _x19 h2 h10 h9
theorem c8868 (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x3 : ¬ p 0 3) (_x25 : p 4 7) (_x5 : p 0 5) (_x10 : ¬ p 1 4) (_x7 : p 0 7) (_x6 : ¬ p 0 6) (_x11 : ¬ p 1 5) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c733 h _x6 _x2 h0 _x10 _x11 t)
  have h2 : ¬ p 3 6 := fun t => c2022 h _x7 _x5 h1 t _x19 _x25
  have h3 : ¬ p 1 6 := fun t => c1422 h _x7 _x5 h1 t _x9 _x22
  exact c191 h _x3 _x2 h0 _x10 h3 h2
theorem c8869 (_x10 : ¬ p 1 4) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  have h2 : p 0 7 := Classical.byContradiction (fun t => c8864 h t _x11 _x17 _x19 _x22)
  have h3 : ¬ p 0 6 := fun t => c8854 h t _x11 _x22 _x19 _x17
  have h4 : p 0 5 := Classical.byContradiction (fun t => c783 h h3 t _x11 _x10 h0 _x17)
  have h5 : p 4 7 := Classical.byContradiction (fun t => c8866 h t _x10 _x11 _x17 _x19 _x22)
  have h6 : ¬ p 0 3 := fun t => c8867 h t _x10 _x11 _x17 _x19 _x22
  have h7 : p 1 3 := Classical.byContradiction (fun t => c209 h h3 h6 t _x10 h0 _x17)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c8868 h t h7 h6 h5 h4 _x10 h2 h3 _x11 _x19 _x22)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c5619 h h5 _x22 h7 t h8)
  have h10 : ¬ p 1 2 := fun t => c290 h h2 h8 t h7 _x19 h5
  have h11 : ¬ p 4 6 := fun t => c2024 h h2 h4 h9 t _x19 _x22
  have h12 : p 3 5 := Classical.byContradiction (fun t => c461 h h3 h6 t _x11 h10 _x17)
  have h13 : p 2 7 := Classical.byContradiction (fun t => c2459 h _x11 _x10 h11 _x17 t h1)
  exact c1674 h h4 h8 h13 h5 _x19 h12
theorem c8870 (_x2 : p 0 2) (_x5 : p 0 5) (_x3 : ¬ p 0 3) (_x25 : p 4 7) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c8869 h t _x11 _x17 _x19 _x22)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c8864 h t _x11 _x17 _x19 _x22)
  have h2 : ¬ p 0 6 := fun t => c8854 h t _x11 _x22 _x19 _x17
  have h3 : ¬ p 1 2 := fun t => c294 h h1 _x2 t h0 _x19 _x22
  have h4 : p 3 5 := Classical.byContradiction (fun t => c461 h h2 _x3 t _x11 h3 _x17)
  have h5 : ¬ p 1 3 := fun t => c1290 h h1 _x5 h4 t h0 _x25
  have h6 : ¬ p 2 7 := fun t => c1674 h _x5 _x2 t _x25 _x19 h4
  have h7 : ¬ p 1 7 := fun t => c1292 h h1 _x5 h4 _x19 h0 t
  exact c647 h h2 _x3 h5 h7 h6 _x17
theorem c8871 (_x9 : ¬ p 1 3) (_x2 : ¬ p 0 2) (_x5 : p 0 5) (_x3 : ¬ p 0 3) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : p 1 4 := Classical.byContradiction (fun t => c8869 h t _x11 _x17 _x19 _x22)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c8864 h t _x11 _x17 _x19 _x22)
  have h4 : ¬ p 0 6 := fun t => c8854 h t _x11 _x22 _x19 _x17
  have h5 : p 2 7 := Classical.byContradiction (fun t => c563 h _x3 _x2 t h0 _x11 _x9)
  have h6 : p 4 5 := Classical.byContradiction (fun t => c75 h _x3 _x2 h1 t _x11 _x9)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c443 h _x3 _x2 _x17 t _x11 _x9)
  have h8 : ¬ p 1 2 := fun t => c910 h h3 _x5 h6 h2 t h5
  have h9 : ¬ p 4 6 := fun t => c2024 h h3 _x5 h7 t _x19 _x22
  exact c205 h h4 _x3 _x9 h8 h1 h9
theorem c8872 (_x5 : p 0 5) (_x3 : ¬ p 0 3) (_x25 : p 4 7) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c8869 h t _x11 _x17 _x19 _x22)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c8864 h t _x11 _x17 _x19 _x22)
  have h3 : ¬ p 0 6 := fun t => c8854 h t _x11 _x22 _x19 _x17
  have h4 : ¬ p 0 2 := fun t => c8870 h t _x5 _x3 _x25 _x11 _x17 _x19 _x22
  have h5 : p 1 3 := Classical.byContradiction (fun t => c8871 h t h4 _x5 _x3 _x11 _x17 _x19 _x22)
  have h6 : ¬ p 4 5 := fun t => c1294 h h2 _x5 t h1 h5 _x22
  have h7 : ¬ p 3 5 := fun t => c1290 h h2 _x5 t h5 h1 _x25
  exact c1585 h h3 _x3 h7 h6 h0 _x17
theorem c8873 (_x23 : ¬ p 4 5) (_x2 : ¬ p 0 2) (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x25 : p 4 7) (_x7 : p 0 7) (_x6 : ¬ p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : p 0 1 := Classical.byContradiction (fun t => c701 h _x6 t _x11 _x23 h0 _x17)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c1589 h _x5 _x3 t _x17 h0 _x23)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c737 h _x6 _x2 h0 _x23 _x11 t)
  exact c1306 h _x7 h1 h3 h2 _x19 _x25
theorem c8874 (_x12 : p 1 6) (_x21 : p 3 6) (_x9 : p 1 3) (_x23 : p 4 5) (_x25 : p 4 7) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c8869 h t _x11 _x17 _x19 _x22)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c8864 h t _x11 _x17 _x19 _x22)
  have h3 : ¬ p 5 6 := fun t => c2514 h _x12 _x9 _x22 _x25 _x23 t
  have h4 : ¬ p 0 4 := fun t => c1342 h h2 t h1 _x12 _x21 _x22
  have h5 : ¬ p 0 1 := fun t => c1306 h h2 t _x12 _x21 _x19 _x25
  exact c705 h h4 h5 _x11 h3 _x17 h0
theorem c8875 (_x12 : ¬ p 1 6) (_x23 : p 4 5) (_x2 : ¬ p 0 2) (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x7 : p 0 7) (_x6 : ¬ p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : p 2 7 := Classical.byContradiction (fun t => c1027 h _x6 _x2 t h0 _x11 _x12)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c439 h _x3 _x2 _x17 _x12 _x11 t)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c459 h _x5 _x3 t _x17 _x12 _x11)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c771 h _x5 t h1 _x17 _x12 _x11)
  exact c1736 h _x7 h5 _x23 h3 h4 h2
theorem c8876 (_x9 : p 1 3) (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x25 : p 4 7) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : ¬ p 0 6 := fun t => c8854 h t _x11 _x22 _x19 _x17
  have h3 : p 0 7 := Classical.byContradiction (fun t => c8864 h t _x11 _x17 _x19 _x22)
  have h4 : ¬ p 0 5 := fun t => c8872 h t _x3 _x25 _x11 _x17 _x19 _x22
  have h5 : p 4 5 := Classical.byContradiction (fun t => c8873 h t _x2 h4 _x3 _x25 h3 h2 _x11 _x17 _x19)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c8875 h t h5 _x2 h4 _x3 h3 h2 _x11 _x17)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c8869 h t _x11 _x17 _x19 _x22)
  have h8 : ¬ p 5 6 := fun t => c2514 h h6 _x9 _x22 _x25 h5 t
  have h9 : ¬ p 3 6 := fun t => c8874 h h6 t _x9 h5 _x25 _x11 _x17 _x19 _x22
  have h10 : p 2 7 := Classical.byContradiction (fun t => c1847 h _x3 _x2 t h0 h8 h9)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c415 h _x3 _x2 t _x11 h8 h9)
  have h12 : ¬ p 2 5 := fun t => c2240 h h7 _x9 _x22 h10 t h5
  have h13 : ¬ p 4 6 := fun t => c2298 h h6 h11 h10 _x22 _x19 t
  have h14 : ¬ p 3 5 := fun t => c2204 h _x9 h11 h10 _x25 h5 t
  exact c1581 h h2 _x3 h14 h12 h1 h13
theorem c8877 (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x25 : p 4 7) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 5 := fun t => c8872 h t _x3 _x25 _x11 _x17 _x19 _x22
  have h2 : ¬ p 0 6 := fun t => c8854 h t _x11 _x22 _x19 _x17
  have h3 : ¬ p 1 3 := fun t => c8876 h t _x2 _x3 _x25 _x11 _x17 _x19 _x22
  have h4 : p 2 7 := Classical.byContradiction (fun t => c563 h _x3 _x2 t h0 _x11 h3)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c443 h _x3 _x2 _x17 t _x11 h3)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c441 h h1 _x2 _x17 t h3 _x11)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c449 h h2 _x3 h3 _x11 t _x17)
  exact c2622 h h4 h7 h5 h6 _x19 _x25
theorem c8878 (_x3 : ¬ p 0 3) (_x25 : p 4 7) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  have h2 : p 1 4 := Classical.byContradiction (fun t => c8869 h t _x11 _x17 _x19 _x22)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c8864 h t _x11 _x17 _x19 _x22)
  have h4 : ¬ p 0 6 := fun t => c8854 h t _x11 _x22 _x19 _x17
  have h5 : ¬ p 0 5 := fun t => c8872 h t _x3 _x25 _x11 _x17 _x19 _x22
  have h6 : p 0 2 := Classical.byContradiction (fun t => c8877 h t _x3 _x25 _x11 _x17 _x19 _x22)
  have h7 : ¬ p 1 2 := fun t => c294 h h3 h6 t h2 _x19 _x22
  have h8 : p 3 5 := Classical.byContradiction (fun t => c461 h h4 _x3 t _x11 h7 _x17)
  have h9 : p 4 6 := Classical.byContradiction (fun t => c781 h h4 h5 _x11 h7 h0 t)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c1041 h h4 h5 h1 t h7 _x17)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c467 h h5 _x3 t _x17 h7 _x11)
  have h12 : ¬ p 2 3 := fun t => c1754 h h3 h6 t h11 h9 _x25
  have h13 : ¬ p 5 6 := fun t => c2534 h h10 h2 h9 t h8 _x22
  exact c453 h h4 _x3 h12 h7 _x11 h13
theorem c8879 (_x21 : p 3 6) (_x25 : p 4 7) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c8810 h t
  have h1 : ¬ p 5 7 := fun t => c7412 h t
  have h2 : p 0 3 := Classical.byContradiction (fun t => c8878 h t _x25 _x11 _x17 _x19 _x22)
  have h3 : ¬ p 0 2 := fun t => c5541 h h2 t
  have h4 : p 1 4 := Classical.byContradiction (fun t => c8869 h t _x11 _x17 _x19 _x22)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c8864 h t _x11 _x17 _x19 _x22)
  have h6 : ¬ p 0 6 := fun t => c8854 h t _x11 _x22 _x19 _x17
  have h7 : ¬ p 1 6 := fun t => c1330 h h5 h2 _x21 t h4 _x25
  have h8 : p 2 7 := Classical.byContradiction (fun t => c1027 h h6 h3 t h1 _x11 h7)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c737 h h6 h3 h0 t _x11 h7)
  have h10 : p 4 6 := Classical.byContradiction (fun t => c8819 h t _x25 h7 h4 h2 h8 h5 _x11 _x19)
  have h11 : ¬ p 1 2 := fun t => c342 h h5 h2 _x19 h4 t h8
  have h12 : ¬ p 0 5 := fun t => c2018 h h5 t h9 h10 _x21 _x22
  have h13 : ¬ p 1 7 := fun t => c1334 h h5 h2 _x21 h10 h4 t
  exact c1041 h h6 h12 h1 h13 h11 _x17
theorem c8880 (_x8 : ¬ p 1 2) (_x5 : ¬ p 0 5) (_x21 : ¬ p 3 6) (_x3 : p 0 3) (_x25 : p 4 7) (_x10 : p 1 4) (_x7 : p 0 7) (_x6 : ¬ p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : p 1 3 := Classical.byContradiction (fun t => c441 h _x5 h2 _x17 _x21 t _x11)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c413 h _x6 h2 _x8 _x11 t _x21)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c781 h _x6 _x5 _x11 _x8 h1 t)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c1041 h _x6 _x5 h0 t _x8 _x17)
  have h7 : ¬ p 1 6 := fun t => c1322 h _x7 _x3 h3 t h5 _x25
  have h8 : ¬ p 4 5 := fun t => c1250 h _x7 _x3 h4 t _x10 h6
  exact c737 h _x6 h2 h1 h8 _x11 h7
theorem c8881 (_x5 : ¬ p 0 5) (_x21 : ¬ p 3 6) (_x3 : p 0 3) (_x25 : p 4 7) (_x10 : p 1 4) (_x7 : p 0 7) (_x6 : ¬ p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 2 := Classical.byContradiction (fun t => c8880 h t _x5 _x21 _x3 _x25 _x10 _x7 _x6 _x11 _x17)
  have h2 : ¬ p 2 7 := fun t => c342 h _x7 _x3 _x19 _x10 h1 t
  have h3 : ¬ p 2 3 := fun t => c334 h _x7 _x3 t h1 _x10 _x25
  exact c1881 h _x6 _x5 h0 h2 h3 _x21
theorem c8882 (_x18 : ¬ p 2 7) (_x5 : p 0 5) (_x21 : ¬ p 3 6) (_x2 : ¬ p 0 2) (_x25 : p 4 7) (_x10 : p 1 4) (_x6 : ¬ p 0 6) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 1 := Classical.byContradiction (fun t => c991 h _x6 t _x11 h0 _x18 _x17)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c1845 h _x6 _x2 _x18 h0 t _x21)
  exact c1198 h _x5 h1 _x10 _x25 _x22 h2
theorem c8883 (_x25 : p 4 7) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c8869 h t _x11 _x17 _x19 _x22)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c8864 h t _x11 _x17 _x19 _x22)
  have h2 : ¬ p 0 6 := fun t => c8854 h t _x11 _x22 _x19 _x17
  have h3 : p 0 3 := Classical.byContradiction (fun t => c8878 h t _x25 _x11 _x17 _x19 _x22)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : ¬ p 3 6 := fun t => c8879 h t _x25 _x11 _x17 _x19 _x22
  have h6 : p 0 5 := Classical.byContradiction (fun t => c8881 h t h5 h3 _x25 h0 h1 h2 _x11 _x17 _x19)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c8882 h t h6 h5 h4 _x25 h0 h2 _x11 _x17 _x22)
  have h8 : ¬ p 1 2 := fun t => c342 h h1 h3 _x19 h0 t h7
  have h9 : ¬ p 2 5 := fun t => c1700 h h6 h3 _x19 _x25 h7 t
  have h10 : p 3 5 := Classical.byContradiction (fun t => c413 h h2 h4 h8 _x11 t h5)
  have h11 : p 1 3 := Classical.byContradiction (fun t => c429 h h2 h4 h9 _x11 t h5)
  exact c1290 h h1 h6 h10 h11 h0 _x25
theorem c8884 (_x20 : p 3 5) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : ¬ p 4 7 := fun t => c8883 h t _x11 _x17 _x19 _x22
  have h3 : p 1 6 := Classical.byContradiction (fun t => c2483 h t _x11 h0 h2 h1 _x17)
  have h4 : ¬ p 0 6 := fun t => c8854 h t _x11 _x22 _x19 _x17
  have h5 : p 0 5 := Classical.byContradiction (fun t => c1955 h h4 t h0 h2 h1 _x17)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c8869 h t _x11 _x17 _x19 _x22)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c8864 h t _x11 _x17 _x19 _x22)
  have h8 : ¬ p 1 7 := fun t => c1292 h h7 h5 _x20 _x19 h6 t
  have h9 : p 0 1 := Classical.byContradiction (fun t => c933 h h4 t h8 h2 h1 _x17)
  have h10 : p 5 6 := Classical.byContradiction (fun t => c2477 h h8 _x11 t _x17 h1 h2)
  exact c1382 h h7 h9 h3 h10 _x20 _x22
theorem c8885 (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x19 : p 3 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : ¬ p 0 6 := fun t => c8854 h t _x11 _x22 _x19 _x17
  have h3 : p 1 4 := Classical.byContradiction (fun t => c8869 h t _x11 _x17 _x19 _x22)
  have h4 : ¬ p 4 7 := fun t => c8883 h t _x11 _x17 _x19 _x22
  have h5 : p 0 5 := Classical.byContradiction (fun t => c1955 h h2 t h0 h4 h1 _x17)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c2483 h t _x11 h0 h4 h1 _x17)
  have h7 : ¬ p 0 3 := fun t => c8862 h t h6 h5 h4 h3 h2 _x19
  have h8 : ¬ p 3 5 := fun t => c8884 h t _x11 _x17 _x19 _x22
  have h9 : p 4 5 := Classical.byContradiction (fun t => c1585 h h2 h7 h8 t h1 _x17)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c1855 h h2 h7 h8 h0 t _x17)
  have h11 : p 0 2 := Classical.byContradiction (fun t => c1655 h h7 t h1 h4 h0 h8)
  exact c1670 h h5 h11 h10 _x22 _x19 h9
theorem c8886 (_x20 : ¬ p 3 5) (_x10 : p 1 4) (_x25 : ¬ p 4 7) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 4 := fun t => c8810 h t
  have h2 : p 0 5 := Classical.byContradiction (fun t => c1955 h _x6 t h0 _x25 h1 _x17)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c8885 h t _x17 _x22 _x19)
  have h4 : ¬ p 0 7 := fun t => c1288 h t h2 h3 _x10 _x19 _x22
  have h5 : p 4 5 := Classical.byContradiction (fun t => c1957 h h4 _x6 _x17 h1 t h0)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c1885 h h4 _x6 _x17 t _x20 h0)
  have h7 : ¬ p 0 2 := fun t => c66 h h2 t h6 _x19 _x10 h3
  have h8 : p 0 3 := Classical.byContradiction (fun t => c1655 h t h7 h1 _x25 h0 _x20)
  have h9 : ¬ p 1 6 := fun t => c8862 h h8 t h2 _x25 _x10 _x6 _x19
  have h10 : ¬ p 1 7 := fun t => c1254 h h2 h8 _x22 t _x10 h5
  exact c943 h _x6 h7 h1 _x25 h10 h9
end A5.SixCert
