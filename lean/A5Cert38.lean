import A5Cert37
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c7668 (_x17 : ¬ p 2 6) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h1 : p 0 5 := Classical.byContradiction (fun t => c7642 h t _x9 _x15 _x6 _x20)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c7660 h t _x9 _x15 _x6 _x20)
  have h3 : ¬ p 0 2 := fun t => c1654 h h1 t _x15 h0 h2 _x20
  have h4 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c7666 h t _x17 _x9 _x15 _x6 _x20)
  have h6 : ¬ p 2 3 := fun t => c1746 h h5 h1 _x20 t _x15 h0
  have h7 : ¬ p 1 5 := fun t => c7667 h t h5 _x9 _x15 _x6 _x20
  have h8 : p 5 6 := Classical.byContradiction (fun t => c421 h _x6 h3 h6 _x9 h7 t)
  have h9 : ¬ p 1 4 := fun t => c2536 h h4 t h0 h2 _x20 h8
  have h10 : p 0 4 := Classical.byContradiction (fun t => c231 h _x6 t h9 _x9 h6 _x17)
  have h11 : p 4 6 := Classical.byContradiction (fun t => c181 h _x6 h3 h6 _x9 h9 t)
  exact c2006 h h5 h10 h11 h8 _x20 h2
theorem c7669 (_x7 : p 0 7) (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c7660 h t _x9 _x15 _x6 _x20)
  have h1 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c7668 h t _x9 _x15 _x6 _x20)
  have h3 : ¬ p 5 6 := fun t => c2608 h h2 _x15 h1 h0 _x20 t
  have h4 : p 0 5 := Classical.byContradiction (fun t => c7642 h t _x9 _x15 _x6 _x20)
  have h5 : ¬ p 0 2 := fun t => c1654 h h4 t _x15 h1 h0 _x20
  have h6 : ¬ p 2 3 := fun t => c1746 h _x7 h4 _x20 t _x15 h1
  have h7 : ¬ p 1 5 := fun t => c7667 h t _x7 _x9 _x15 _x6 _x20
  exact c421 h _x6 h5 h6 _x9 h7 h3
theorem c7670 (_x9 : ¬ p 1 3) (_x15 : p 2 4) (_x20 : p 3 5) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c7570 h t _x9 _x20 _x6 _x15)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c7608 h t _x9 _x15 _x6 _x20)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c7642 h t _x9 _x15 _x6 _x20)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c7660 h t _x9 _x15 _x6 _x20)
  have h5 : ¬ p 0 2 := fun t => c1654 h h3 t _x15 h1 h4 _x20
  have h6 : p 4 5 := Classical.byContradiction (fun t => c7665 h t _x9 _x15 _x6 _x20)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c7668 h t _x9 _x15 _x6 _x20)
  have h8 : ¬ p 5 6 := fun t => c2608 h h7 _x15 h1 h4 _x20 t
  have h9 : ¬ p 0 1 := fun t => c710 h h3 t h2 h7 _x15 h6
  have h10 : ¬ p 0 7 := fun t => c7669 h t _x9 _x15 _x6 _x20
  have h11 : ¬ p 1 2 := fun t => c7626 h t h10 h4 _x9 _x15 _x6 _x20
  have h12 : p 3 6 := Classical.byContradiction (fun t => c1369 h h10 h9 _x9 t h8 h0)
  have h13 : p 1 7 := Classical.byContradiction (fun t => c1011 h _x6 h5 h11 t h0 h8)
  exact c2560 h h13 h2 h12 _x20 h6 h1
theorem c7671 (_x17 : p 2 6) (_x22 : p 3 7) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x25 : p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c2324 h t _x9 _x22 _x25 _x15 _x17
  have h2 : p 1 2 := Classical.byContradiction (fun t => c1009 h _x7 _x2 t h1 _x26 h0)
  have h3 : ¬ p 1 5 := fun t => c2182 h t h2 _x15 _x25 _x22 _x20
  have h4 : ¬ p 0 4 := fun t => c114 h _x5 t _x15 h2 _x9 _x20
  have h5 : ¬ p 4 6 := fun t => c2296 h _x9 h2 _x17 t _x25 _x22
  exact c1473 h _x7 h4 h5 h1 h3 h0
theorem c7672 (_x12 : ¬ p 1 6) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x26 : ¬ p 5 6) (_x25 : p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 2 := Classical.byContradiction (fun t => c1009 h _x7 _x2 t _x12 _x26 h0)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c1017 h _x7 _x2 _x17 _x12 t h0)
  exact c2182 h h2 h1 _x15 _x25 _x22 _x20
theorem c7673 (_x8 : p 1 2) (_x22 : p 3 7) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x25 : p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 6 := fun t => c7671 h t _x22 _x26 _x5 _x25 _x7 _x2 _x9 _x15 _x20
  have h2 : p 1 6 := Classical.byContradiction (fun t => c7672 h t h1 _x22 _x26 _x25 _x7 _x2 _x15 _x20)
  have h3 : ¬ p 1 5 := fun t => c2182 h t _x8 _x15 _x25 _x22 _x20
  have h4 : ¬ p 0 4 := fun t => c114 h _x5 t _x15 _x8 _x9 _x20
  have h5 : ¬ p 3 6 := fun t => c2288 h h2 _x8 _x15 _x25 _x22 t
  have h6 : p 1 7 := Classical.byContradiction (fun t => c1021 h _x7 _x2 h1 _x26 h3 t)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c1825 h _x7 _x2 t h5 _x26 h0)
  have h8 : ¬ p 2 5 := fun t => c2230 h h6 _x9 _x20 t _x15 _x25
  have h9 : ¬ p 4 6 := fun t => c2350 h h6 h2 t _x15 h7 _x22
  exact c1929 h _x7 h4 h9 h1 h8 h0
theorem c7674 (_x22 : p 3 7) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x25 : p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h2 : ¬ p 2 6 := fun t => c7671 h t _x22 _x26 _x5 _x25 _x7 _x2 h1 _x15 _x20
  have h3 : p 1 6 := Classical.byContradiction (fun t => c7672 h t h2 _x22 _x26 _x25 _x7 _x2 _x15 _x20)
  have h4 : ¬ p 1 2 := fun t => c7673 h t _x22 _x26 _x5 _x25 _x7 _x2 h1 _x15 _x20
  have h5 : p 1 5 := Classical.byContradiction (fun t => c1049 h _x7 _x6 h2 h4 t h0)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c985 h _x7 t h4 h2 _x26 h0)
  have h7 : ¬ p 4 6 := fun t => c2544 h h3 h5 _x20 _x22 _x25 t
  have h8 : ¬ p 4 5 := fun t => c1186 h _x5 h6 h1 _x22 _x25 t
  exact c1905 h _x7 _x2 h2 h7 h8 h0
theorem c7675 (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x26 : ¬ p 5 6) (_x25 : p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c1049 h _x7 _x6 _x17 _x8 t h0)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c1011 h _x6 _x2 _x8 t h0 _x26)
  exact c2274 h h2 h1 _x20 _x14 _x15 _x25
theorem c7676 (_x17 : ¬ p 2 6) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x25 : p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 7 := fun t => c7674 h t _x26 _x5 _x25 _x7 _x2 _x15 _x6 _x20
  have h2 : p 2 3 := Classical.byContradiction (fun t => c1827 h _x6 _x2 t h1 h0 _x26)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c1839 h t _x2 _x17 _x26 h0 h1)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c7675 h t _x17 h2 _x26 _x25 _x7 _x2 _x15 _x6 _x20)
  have h6 : ¬ p 0 4 := fun t => c114 h _x5 t _x15 h5 h3 _x20
  have h7 : ¬ p 4 5 := fun t => c86 h _x5 h4 h3 h5 _x15 t
  have h8 : p 3 4 := Classical.byContradiction (fun t => c1995 h _x6 h6 t h1 h0 _x26)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c1997 h _x7 h6 h7 _x26 t h1)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c1927 h _x6 h6 h7 h0 t _x17)
  have h11 : ¬ p 1 6 := fun t => c2302 h t h5 h10 _x25 h8 h9
  have h12 : p 1 5 := Classical.byContradiction (fun t => c751 h h6 _x2 _x17 h11 t h7)
  exact c2202 h h12 h5 h10 _x25 h8 _x20
theorem c7677 (_x11 : p 1 5) (_x19 : p 3 4) (_x8 : p 1 2) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 1 := fun t => c6 h _x5 t _x8 _x15 _x19 _x20
  have h2 : ¬ p 1 6 := fun t => c2156 h t _x11 _x20 _x19 _x15 _x17
  have h3 : ¬ p 0 3 := fun t => c104 h _x5 t _x19 _x15 _x8 _x11
  exact c1383 h h3 h1 h2 _x26 h0 _x22
theorem c7678 (_x8 : p 1 2) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x25 : p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7676 h t _x26 _x5 _x25 _x7 _x2 _x15 _x6 _x20)
  have h2 : ¬ p 3 7 := fun t => c7674 h t _x26 _x5 _x25 _x7 _x2 _x15 _x6 _x20
  have h3 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h4 : ¬ p 0 4 := fun t => c114 h _x5 t _x15 _x8 h3 _x20
  have h5 : p 3 4 := Classical.byContradiction (fun t => c1995 h _x6 h4 t h2 h0 _x26)
  have h6 : ¬ p 0 1 := fun t => c6 h _x5 t _x8 _x15 h5 _x20
  have h7 : ¬ p 1 5 := fun t => c7677 h t h5 _x8 h1 h2 _x26 _x5 _x15 _x20
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1373 h _x7 h6 h7 _x26 t h2)
  have h9 : ¬ p 1 7 := fun t => c2314 h t h3 h8 h1 _x15 _x25
  have h10 : p 4 6 := Classical.byContradiction (fun t => c1477 h _x7 h4 t _x26 h7 h9)
  have h11 : p 2 7 := Classical.byContradiction (fun t => c1023 h _x6 _x2 t h9 h7 _x26)
  exact c2304 h h3 _x8 h11 _x25 h10 h8
theorem c7679 (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x25 : p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h2 : ¬ p 3 7 := fun t => c7674 h t _x26 _x5 _x25 _x7 _x2 _x15 _x6 _x20
  have h3 : p 2 3 := Classical.byContradiction (fun t => c1827 h _x6 _x2 t h2 h0 _x26)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c7676 h t _x26 _x5 _x25 _x7 _x2 _x15 _x6 _x20)
  have h5 : ¬ p 1 2 := fun t => c7678 h t _x26 _x5 _x25 _x7 _x2 _x15 _x6 _x20
  have h6 : p 1 6 := Classical.byContradiction (fun t => c1009 h _x7 _x2 h5 t _x26 h0)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c1011 h _x6 _x2 h5 t h0 _x26)
  have h8 : ¬ p 4 5 := fun t => c2114 h h6 h1 _x20 t _x15 h4
  have h9 : ¬ p 3 6 := fun t => c2346 h h7 h6 t h3 _x15 _x25
  have h10 : ¬ p 0 4 := fun t => c1282 h _x5 t _x25 h7 h1 _x20
  exact c1997 h _x7 h10 h8 _x26 h9 h2
theorem c7680 (_x8 : ¬ p 1 2) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x26 : p 5 6) (_x25 : p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h2 : ¬ p 1 4 := fun t => c2116 h t h1 _x20 _x26 _x17 _x15
  have h3 : p 4 5 := Classical.byContradiction (fun t => c841 h _x7 _x2 _x8 h2 t h0)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c293 h _x7 _x2 _x8 h2 t _x22)
  have h5 : ¬ p 1 6 := fun t => c2114 h t h1 _x20 h3 _x15 _x17
  have h6 : ¬ p 2 7 := fun t => c2638 h t _x17 _x26 _x20 h4 _x25
  have h7 : ¬ p 1 5 := fun t => c2104 h t h1 h4 _x15 _x17 _x26
  exact c1027 h _x6 _x2 h6 h0 h7 h5
theorem c7681 (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x5 : p 0 5) (_x25 : p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c7679 h t _x5 _x25 _x7 _x2 _x15 _x6 _x20)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h3 : ¬ p 1 4 := fun t => c2116 h t h2 _x20 h1 _x17 _x15
  have h4 : p 1 2 := Classical.byContradiction (fun t => c7680 h t _x17 _x22 h1 _x25 _x7 _x2 _x15 _x6 _x20)
  have h5 : ¬ p 4 6 := fun t => c2064 h h2 h4 _x15 t h1 _x20
  have h6 : ¬ p 0 3 := fun t => c448 h _x5 t h2 h4 _x17 h1
  have h7 : p 1 5 := Classical.byContradiction (fun t => c1505 h _x7 _x6 h5 h3 t h0)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c1335 h _x6 h6 _x22 t h3 h5)
  exact c2478 h h8 h7 h1 _x17 _x15 _x25
theorem c7682 (_x8 : p 1 2) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x26 : p 5 6) (_x5 : p 0 5) (_x25 : p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 4 := fun t => c114 h _x5 t _x15 _x8 _x9 _x20
  have h2 : ¬ p 4 6 := fun t => c2064 h _x9 _x8 _x15 t _x26 _x20
  have h3 : p 4 5 := Classical.byContradiction (fun t => c1905 h _x7 _x2 _x17 h2 t h0)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c1765 h _x7 _x2 _x17 h2 t _x22)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c1805 h _x7 h1 h2 _x17 t _x22)
  have h6 : ¬ p 0 3 := fun t => c86 h _x5 t _x9 _x8 _x15 h3
  have h7 : ¬ p 1 6 := fun t => c2054 h t _x8 _x15 h4 _x20 _x26
  have h8 : ¬ p 1 7 := fun t => c2166 h t _x8 h5 _x20 h3 _x25
  exact c1337 h h1 h6 _x22 h8 h7 h2
theorem c7683 (_x24 : ¬ p 4 6) (_x21 : p 3 6) (_x13 : ¬ p 1 7) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x26 : p 5 6) (_x5 : p 0 5) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x9 : p 1 3) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c967 h _x7 t _x24 _x17 _x8 _x13)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c949 h _x7 _x2 _x17 _x24 t _x13)
  exact c1144 h _x5 h0 h1 _x9 _x21 _x26
theorem c7684 (_x13 : ¬ p 1 7) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x26 : p 5 6) (_x5 : p 0 5) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x15 : p 2 4) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c1049 h _x7 _x6 _x17 _x8 t h0)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c627 h _x6 _x2 _x8 _x13 _x22 t)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c657 h _x6 t _x22 _x13 _x8 _x17)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c7683 h t h2 _x13 _x8 _x17 _x26 _x5 _x7 _x2 _x9)
  have h5 : ¬ p 2 3 := fun t => c2092 h h1 _x9 t _x15 h4 _x26
  have h6 : ¬ p 0 4 := fun t => c1164 h _x5 t h4 h2 _x9 h1
  have h7 : ¬ p 1 4 := fun t => c1138 h _x5 h3 h2 h4 t h1
  exact c307 h h6 _x2 h5 _x22 _x13 h7
theorem c7685 (_x22 : ¬ p 3 7) (_x5 : p 0 5) (_x25 : p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c7679 h t _x5 _x25 _x7 _x2 _x15 _x6 _x20)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h3 : ¬ p 2 6 := fun t => c7681 h t _x22 _x5 _x25 _x7 _x2 _x15 _x6 _x20
  have h4 : ¬ p 1 2 := fun t => c7682 h t h3 _x22 h1 _x5 _x25 _x7 _x2 h2 _x15 _x20
  have h5 : p 1 7 := Classical.byContradiction (fun t => c7684 h t h4 h3 _x22 h1 _x5 _x7 _x2 h2 _x15 _x6)
  have h6 : ¬ p 2 5 := fun t => c2230 h h5 h2 _x20 t _x15 _x25
  have h7 : ¬ p 4 6 := fun t => c2502 h h5 h2 _x20 h1 t _x25
  have h8 : ¬ p 0 4 := fun t => c1282 h _x5 t _x25 h5 h2 _x20
  exact c1929 h _x7 h8 h7 h3 h6 h0
theorem c7686 (_x11 : p 1 5) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x26 : p 5 6) (_x5 : p 0 5) (_x25 : p 4 7) (_x7 : ¬ p 0 7) (_x9 : p 1 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 6 := fun t => c2516 h _x11 _x9 _x22 _x25 t _x26
  have h2 : ¬ p 0 4 := fun t => c1284 h _x5 t _x25 _x22 _x9 _x11
  have h3 : ¬ p 2 5 := fun t => c2242 h _x11 _x9 _x22 _x25 _x15 t
  exact c1929 h _x7 h2 h1 _x17 h3 h0
theorem c7687 (_x5 : p 0 5) (_x25 : p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c7679 h t _x5 _x25 _x7 _x2 _x15 _x6 _x20)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c7685 h t _x5 _x25 _x7 _x2 _x15 _x6 _x20)
  have h4 : ¬ p 2 6 := fun t => c2608 h t _x15 _x25 h3 _x20 h2
  have h5 : ¬ p 1 5 := fun t => c7686 h t h4 h3 h2 _x5 _x25 _x7 h1 _x15
  have h6 : p 1 6 := Classical.byContradiction (fun t => c1017 h _x7 _x2 h4 t h5 h0)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c1049 h _x7 _x6 h4 t h5 h0)
  have h8 : ¬ p 4 5 := fun t => c2514 h h6 h1 h3 _x25 t h2
  have h9 : ¬ p 4 6 := fun t => c2064 h h1 h7 _x15 t h2 _x20
  exact c1905 h _x7 _x2 h4 h9 h8 h0
theorem c7688 (_x8 : p 1 2) (_x22 : p 3 7) (_x26 : p 5 6) (_x25 : p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 6 := fun t => c2608 h t _x15 _x25 _x22 _x20 _x26
  have h2 : ¬ p 1 5 := fun t => c2182 h t _x8 _x15 _x25 _x22 _x20
  have h3 : ¬ p 4 6 := fun t => c2064 h _x9 _x8 _x15 t _x26 _x20
  have h4 : p 1 6 := Classical.byContradiction (fun t => c1017 h _x7 _x2 h1 t h2 h0)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c1905 h _x7 _x2 h1 h3 t h0)
  exact c2514 h h4 _x9 _x22 _x25 h5 _x26
theorem c7689 (_x22 : p 3 7) (_x26 : p 5 6) (_x25 : p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h2 : ¬ p 2 6 := fun t => c2608 h t _x15 _x25 _x22 _x20 _x26
  have h3 : ¬ p 1 2 := fun t => c7688 h t _x22 _x26 _x25 _x7 _x2 h1 _x15 _x20
  have h4 : p 1 5 := Classical.byContradiction (fun t => c1049 h _x7 _x6 h2 h3 t h0)
  have h5 : ¬ p 4 6 := fun t => c2516 h h4 h1 _x22 _x25 t _x26
  have h6 : ¬ p 2 5 := fun t => c2242 h h4 h1 _x22 _x25 _x15 t
  have h7 : p 4 5 := Classical.byContradiction (fun t => c1905 h _x7 _x2 h2 h5 t h0)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c1045 h _x7 _x6 t h3 h6 h0)
  exact c2514 h h8 h1 _x22 _x25 h7 _x26
theorem c7690 (_x8 : ¬ p 1 2) (_x14 : p 2 3) (_x17 : ¬ p 2 6) (_x5 : ¬ p 0 5) (_x25 : p 4 7) (_x7 : ¬ p 0 7) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c1049 h _x7 _x6 _x17 _x8 t h0)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c1041 h _x6 _x5 h0 t _x8 _x17)
  exact c2274 h h2 h1 _x20 _x14 _x15 _x25
theorem c7691 (_x17 : ¬ p 2 6) (_x26 : p 5 6) (_x25 : p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 7 := fun t => c7689 h t _x26 _x25 _x7 _x2 _x15 _x6 _x20
  have h2 : ¬ p 0 5 := fun t => c7687 h t _x25 _x7 _x2 _x15 _x6 _x20
  have h3 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c1883 h _x6 h2 h0 h1 t _x17)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c1835 h h2 _x2 _x17 t h1 h0)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c7690 h t h4 _x17 h2 _x25 _x7 _x15 _x6 _x20)
  have h7 : ¬ p 4 6 := fun t => c2064 h h3 h6 _x15 t _x26 _x20
  have h8 : ¬ p 4 5 := fun t => c2060 h h3 h6 _x15 t _x26 h5
  exact c1905 h _x7 _x2 _x17 h7 h8 h0
theorem c7692 (_x26 : p 5 6) (_x25 : p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 5 := fun t => c7687 h t _x25 _x7 _x2 _x15 _x6 _x20
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h3 : ¬ p 3 7 := fun t => c7689 h t _x26 _x25 _x7 _x2 _x15 _x6 _x20
  have h4 : p 2 6 := Classical.byContradiction (fun t => c7691 h t _x26 _x25 _x7 _x2 _x15 _x6 _x20)
  have h5 : ¬ p 1 4 := fun t => c2116 h t h2 _x20 _x26 h4 _x15
  have h6 : p 1 2 := Classical.byContradiction (fun t => c7680 h t h4 h3 _x26 _x25 _x7 _x2 _x15 _x6 _x20)
  have h7 : ¬ p 4 6 := fun t => c2064 h h2 h6 _x15 t _x26 _x20
  have h8 : p 3 4 := Classical.byContradiction (fun t => c2025 h _x6 h1 h0 h3 t h7)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c1505 h _x7 _x6 h7 h5 t h0)
  exact c2104 h h9 h2 h8 _x15 h4 _x26
theorem c7693 (_x11 : p 1 5) (_x19 : p 3 4) (_x8 : p 1 2) (_x17 : p 2 6) (_x14 : p 2 3) (_x26 : ¬ p 5 6) (_x5 : ¬ p 0 5) (_x25 : p 4 7) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 1 7 := fun t => c2274 h t _x11 _x20 _x14 _x15 _x25
  have h1 : ¬ p 1 6 := fun t => c2156 h t _x11 _x20 _x19 _x15 _x17
  have h2 : ¬ p 2 7 := fun t => c2202 h _x11 _x8 t _x25 _x19 _x20
  exact c1025 h _x5 _x2 h2 h0 h1 _x26
theorem c7694 (_x13 : ¬ p 1 7) (_x11 : ¬ p 1 5) (_x24 : ¬ p 4 6) (_x8 : p 1 2) (_x22 : ¬ p 3 7) (_x26 : ¬ p 5 6) (_x25 : p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x9 : p 1 3) (_x6 : ¬ p 0 6) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c1407 h _x6 t _x22 _x13 _x11 _x26)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c1477 h _x7 t _x24 _x26 _x11 _x13)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c1023 h _x6 _x2 t _x13 _x11 _x26)
  exact c328 h h1 h0 _x9 _x8 h2 _x25
theorem c7695 (_x13 : p 1 7) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x25 : p 4 7) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h2 : ¬ p 2 5 := fun t => c2230 h _x13 h1 _x20 t _x15 _x25
  have h3 : ¬ p 3 6 := fun t => c2314 h _x13 h1 t _x17 _x15 _x25
  exact c1831 h _x6 _x2 h2 h0 _x22 h3
theorem c7696 (_x24 : ¬ p 4 6) (_x8 : p 1 2) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x25 : p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 7 := fun t => c7695 h t _x17 _x22 _x25 _x2 _x15 _x6 _x20
  have h2 : ¬ p 5 6 := fun t => c7692 h t _x25 _x7 _x2 _x15 _x6 _x20
  have h3 : p 2 3 := Classical.byContradiction (fun t => c1827 h _x6 _x2 t _x22 h0 h2)
  have h4 : ¬ p 0 5 := fun t => c7687 h t _x25 _x7 _x2 _x15 _x6 _x20
  have h5 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c2025 h _x6 h4 h0 _x22 t _x24)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c7694 h h1 t _x24 _x8 _x22 h2 _x25 _x7 _x2 h5 _x6)
  exact c7693 h h7 h6 _x8 _x17 h3 h2 h4 _x25 _x2 _x15 _x20
theorem c7697 (_x8 : p 1 2) (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x25 : p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 7 := fun t => c7695 h t _x17 _x22 _x25 _x2 _x15 _x6 _x20
  have h2 : ¬ p 5 6 := fun t => c7692 h t _x25 _x7 _x2 _x15 _x6 _x20
  have h3 : p 2 3 := Classical.byContradiction (fun t => c1827 h _x6 _x2 t _x22 h0 h2)
  have h4 : ¬ p 0 5 := fun t => c7687 h t _x25 _x7 _x2 _x15 _x6 _x20
  have h5 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c7696 h t _x8 _x17 _x22 _x25 _x7 _x2 _x15 _x6 _x20)
  have h7 : ¬ p 4 5 := fun t => c2084 h h5 _x8 _x17 h6 t _x20
  have h8 : p 3 4 := Classical.byContradiction (fun t => c2039 h _x7 _x6 h2 h7 t _x22)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c1511 h _x7 _x6 h2 h7 t h1)
  have h10 : ¬ p 1 5 := fun t => c7693 h t h8 _x8 _x17 h3 h2 h4 _x25 _x2 _x15 _x20
  have h11 : p 2 7 := Classical.byContradiction (fun t => c1023 h _x6 _x2 t h1 h10 h2)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c1415 h _x6 h4 h10 h1 _x22 t)
  exact c2316 h h9 h5 h12 _x17 h11 _x25
theorem c7698 (_x17 : p 2 6) (_x22 : ¬ p 3 7) (_x25 : p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c7692 h t _x25 _x7 _x2 _x15 _x6 _x20
  have h2 : ¬ p 1 7 := fun t => c7695 h t _x17 _x22 _x25 _x2 _x15 _x6 _x20
  have h3 : ¬ p 1 2 := fun t => c7697 h t _x17 _x22 _x25 _x7 _x2 _x15 _x6 _x20
  exact c1011 h _x6 _x2 h3 h2 h0 h1
theorem c7699 (_x13 : ¬ p 1 7) (_x3 : p 0 3) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x14 : p 2 3) (_x26 : ¬ p 5 6) (_x5 : ¬ p 0 5) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 6 := Classical.byContradiction (fun t => c1019 h _x5 _x2 _x17 t _x13 h0)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c1007 h _x2 t _x13 h0 _x26 _x17)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c1021 h _x7 _x2 _x17 _x26 t _x13)
  have h4 : ¬ p 4 5 := fun t => c2158 h h1 h3 t _x15 _x14 _x21
  have h5 : ¬ p 4 6 := fun t => c166 h _x3 h2 h1 t _x15 _x14
  exact c1905 h _x7 _x2 _x17 h5 h4 h0
theorem c7700 (_x22 : ¬ p 3 7) (_x25 : p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c7692 h t _x25 _x7 _x2 _x15 _x6 _x20
  have h2 : ¬ p 0 5 := fun t => c7687 h t _x25 _x7 _x2 _x15 _x6 _x20
  have h3 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c1827 h _x6 _x2 t _x22 h0 h1)
  have h5 : ¬ p 2 6 := fun t => c7698 h t _x22 _x25 _x7 _x2 _x15 _x6 _x20
  have h6 : p 3 6 := Classical.byContradiction (fun t => c1835 h h2 _x2 h5 t _x22 h0)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c1839 h t _x2 h5 h1 h0 _x22)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c7675 h t h5 h4 h1 _x25 _x7 _x2 _x15 _x6 _x20)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c7699 h t h7 h6 h5 h4 h1 h2 _x7 _x2 _x15)
  have h10 : ¬ p 2 5 := fun t => c2230 h h9 h3 _x20 t _x15 _x25
  have h11 : ¬ p 4 6 := fun t => c2282 h h9 h8 h4 h6 t _x25
  have h12 : ¬ p 0 4 := fun t => c336 h t h7 h4 h8 h9 _x25
  exact c1929 h _x7 h12 h11 h5 h10 h0
theorem c7701 (_x24 : ¬ p 4 6) (_x16 : ¬ p 2 5) (_x13 : p 1 7) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x26 : ¬ p 5 6) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 5 := Classical.byContradiction (fun t => c1905 h _x7 _x2 _x17 _x24 t h0)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c1929 h _x7 t _x24 _x17 _x16 h0)
  have h3 : ¬ p 1 2 := fun t => c2178 h _x13 t _x15 h1 _x20 _x22
  have h4 : ¬ p 0 1 := fun t => c1216 h h2 t _x13 _x22 _x20 h1
  exact c985 h _x7 h4 h3 _x17 _x26 h0
theorem c7702 (_x13 : p 1 7) (_x17 : ¬ p 2 6) (_x25 : p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c7692 h t _x25 _x7 _x2 _x15 _x6 _x20
  have h2 : p 3 7 := Classical.byContradiction (fun t => c7700 h t _x25 _x7 _x2 _x15 _x6 _x20)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c7672 h t _x17 h2 h1 _x25 _x7 _x2 _x15 _x20)
  have h4 : ¬ p 0 5 := fun t => c7687 h t _x25 _x7 _x2 _x15 _x6 _x20
  have h5 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h6 : ¬ p 2 5 := fun t => c2230 h _x13 h5 _x20 t _x15 _x25
  have h7 : p 4 6 := Classical.byContradiction (fun t => c7701 h t h6 _x13 _x17 h2 h1 _x7 _x2 _x15 _x20)
  have h8 : ¬ p 1 5 := fun t => c2544 h h3 t _x20 h2 _x25 h7
  have h9 : ¬ p 2 7 := fun t => c2320 h h3 h5 h2 t _x15 h7
  have h10 : ¬ p 2 3 := fun t => c2350 h _x13 h3 h7 _x15 t h2
  have h11 : p 1 2 := Classical.byContradiction (fun t => c1049 h _x7 _x6 _x17 t h8 h0)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c1881 h _x6 h4 h0 h9 h10 t)
  exact c2288 h h3 h11 _x15 _x25 h2 h12
theorem c7703 (_x17 : ¬ p 2 6) (_x25 : p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c7700 h t _x25 _x7 _x2 _x15 _x6 _x20)
  have h2 : ¬ p 5 6 := fun t => c7692 h t _x25 _x7 _x2 _x15 _x6 _x20
  have h3 : ¬ p 0 5 := fun t => c7687 h t _x25 _x7 _x2 _x15 _x6 _x20
  have h4 : ¬ p 1 7 := fun t => c7702 h t _x17 _x25 _x7 _x2 _x15 _x6 _x20
  have h5 : p 1 2 := Classical.byContradiction (fun t => c1041 h _x6 h3 h0 h4 t _x17)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c1021 h _x7 _x2 _x17 h2 t h4)
  exact c2182 h h6 h5 _x15 _x25 h1 _x20
theorem c7704 (_x25 : p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h2 : ¬ p 5 6 := fun t => c7692 h t _x25 _x7 _x2 _x15 _x6 _x20
  have h3 : p 3 7 := Classical.byContradiction (fun t => c7700 h t _x25 _x7 _x2 _x15 _x6 _x20)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c7703 h t _x25 _x7 _x2 _x15 _x6 _x20)
  have h5 : ¬ p 1 6 := fun t => c2324 h t h1 h3 _x25 _x15 h4
  have h6 : p 1 2 := Classical.byContradiction (fun t => c1009 h _x7 _x2 t h5 h2 h0)
  have h7 : ¬ p 1 5 := fun t => c2182 h t h6 _x15 _x25 h3 _x20
  have h8 : ¬ p 4 6 := fun t => c2296 h h1 h6 h4 t _x25 h3
  have h9 : p 1 4 := Classical.byContradiction (fun t => c1505 h _x7 _x6 h8 t h7 h0)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c1027 h _x6 _x2 t h0 h7 h5)
  have h11 : p 0 4 := Classical.byContradiction (fun t => c1473 h _x7 t h8 h5 h7 h0)
  have h12 : ¬ p 2 5 := fun t => c2188 h h9 h6 t _x20 h3 _x25
  have h13 : ¬ p 3 6 := fun t => c2292 h h9 h6 h4 t h3 _x25
  have h14 : ¬ p 0 3 := fun t => c328 h h11 t h1 h6 h10 _x25
  exact c431 h h14 _x2 h12 h7 h5 h13
theorem c7705 (_x24 : ¬ p 4 6) (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x6 : ¬ p 0 6) (_x22 : p 3 7) (_x25 : ¬ p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c1509 h _x7 _x6 _x26 _x11 t _x25)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c1903 h _x6 _x2 t h0 _x25 _x24)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c1447 h _x6 t _x11 h0 _x25 _x24)
  have h5 : ¬ p 1 7 := fun t => c2250 h t h1 _x15 h3 _x20 _x22
  have h6 : ¬ p 0 4 := fun t => c22 h t h4 h2 _x20 h3 _x15
  exact c1477 h _x7 h6 _x24 _x26 _x11 h5
theorem c7706 (_x11 : ¬ p 1 5) (_x8 : p 1 2) (_x26 : ¬ p 5 6) (_x6 : ¬ p 0 6) (_x17 : p 2 6) (_x22 : p 3 7) (_x25 : ¬ p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c1509 h _x7 _x6 _x26 _x11 t _x25)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c7705 h t _x11 _x26 _x6 _x22 _x25 _x7 _x2 _x15 _x20)
  have h3 : ¬ p 4 5 := fun t => c2084 h h0 _x8 _x17 h2 t _x20
  have h4 : ¬ p 2 7 := fun t => c2322 h h1 h0 _x22 t _x17 h2
  exact c1913 h _x6 _x2 h4 _x25 h3 _x26
theorem c7707 (_x24 : p 4 6) (_x11 : p 1 5) (_x8 : p 1 2) (_x6 : ¬ p 0 6) (_x17 : p 2 6) (_x7 : ¬ p 0 7) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h2 : ¬ p 3 6 := fun t => c2062 h _x11 _x8 _x15 _x24 t _x20
  have h3 : ¬ p 4 5 := fun t => c2084 h h1 _x8 _x17 _x24 t _x20
  have h4 : ¬ p 3 4 := fun t => c2082 h _x11 _x8 _x17 _x24 t _x20
  exact c2029 h _x7 _x6 h2 h4 h3 h0
theorem c7708 (_x23 : ¬ p 4 5) (_x11 : p 1 5) (_x26 : ¬ p 5 6) (_x6 : ¬ p 0 6) (_x17 : p 2 6) (_x22 : p 3 7) (_x25 : ¬ p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 7 := Classical.byContradiction (fun t => c1913 h _x6 _x2 t _x25 _x23 _x26)
  have h2 : ¬ p 1 6 := fun t => c2404 h t _x11 _x20 _x22 h1 _x17
  have h3 : ¬ p 1 4 := fun t => c2252 h _x11 t _x15 h1 _x22 _x20
  exact c1501 h _x7 _x6 h2 h3 _x23 h0
theorem c7709 (_x8 : p 1 2) (_x26 : ¬ p 5 6) (_x6 : ¬ p 0 6) (_x17 : p 2 6) (_x22 : p 3 7) (_x25 : ¬ p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c7706 h t _x8 _x26 _x6 _x17 _x22 _x25 _x7 _x2 _x15 _x20)
  have h3 : ¬ p 4 6 := fun t => c7707 h t h2 _x8 _x6 _x17 _x7 _x15 _x20
  have h4 : p 2 5 := Classical.byContradiction (fun t => c1903 h _x6 _x2 t h0 _x25 h3)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c7708 h t h2 _x26 _x6 _x17 _x22 _x25 _x7 _x2 _x15 _x20)
  have h6 : ¬ p 1 6 := fun t => c2114 h t h1 _x20 h5 _x15 _x17
  have h7 : ¬ p 2 7 := fun t => c2238 h h2 h1 _x22 t _x15 h5
  have h8 : p 0 1 := Classical.byContradiction (fun t => c927 h _x2 t h6 h3 _x25 h7)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c1919 h t _x2 h7 h0 _x26 h3)
  exact c22 h h9 h8 h1 _x20 h4 _x15
theorem c7710 (_x26 : ¬ p 5 6) (_x6 : ¬ p 0 6) (_x17 : p 2 6) (_x22 : p 3 7) (_x25 : ¬ p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h2 : ¬ p 1 2 := fun t => c7709 h t _x26 _x6 _x17 _x22 _x25 _x7 _x2 _x15 _x20
  have h3 : p 1 6 := Classical.byContradiction (fun t => c1009 h _x7 _x2 h2 t _x26 h0)
  have h4 : ¬ p 4 5 := fun t => c2114 h h3 h1 _x20 t _x15 _x17
  have h5 : p 1 5 := Classical.byContradiction (fun t => c845 h _x7 _x2 h2 t h4 _x25)
  exact c7708 h h4 h5 _x26 _x6 _x17 _x22 _x25 _x7 _x2 _x15 _x20
theorem c7711 (_x17 : p 2 6) (_x11 : p 1 5) (_x26 : p 5 6) (_x6 : ¬ p 0 6) (_x22 : p 3 7) (_x25 : ¬ p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h2 : ¬ p 1 4 := fun t => c2116 h t h1 _x20 _x26 _x17 _x15
  have h3 : ¬ p 2 7 := fun t => c2394 h _x11 h1 _x22 t _x17 _x26
  have h4 : ¬ p 3 4 := fun t => c2104 h _x11 h1 t _x15 _x17 _x26
  have h5 : p 1 6 := Classical.byContradiction (fun t => c955 h _x6 _x2 h3 _x25 h2 t)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c1773 h _x6 _x2 h3 _x25 h4 t)
  have h7 : ¬ p 4 5 := fun t => c2114 h h5 h1 _x20 t _x15 _x17
  have h8 : ¬ p 1 2 := fun t => c7557 h h6 t _x11 h3 h5 _x2 _x15 _x6 _x20
  exact c841 h _x7 _x2 h8 h2 h7 h0
theorem c7712 (_x23 : ¬ p 4 5) (_x8 : ¬ p 1 2) (_x11 : p 1 5) (_x26 : p 5 6) (_x6 : ¬ p 0 6) (_x22 : p 3 7) (_x25 : ¬ p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 6 := fun t => c7711 h t _x11 _x26 _x6 _x22 _x25 _x7 _x2 _x15 _x20
  have h2 : p 1 4 := Classical.byContradiction (fun t => c977 h _x7 _x6 h1 _x8 t _x25)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c1959 h _x7 _x6 h1 t _x23 _x25)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c1905 h _x7 _x2 h1 t _x23 h0)
  have h6 : ¬ p 3 6 := fun t => c2124 h h2 h3 t _x26 h4 _x15
  have h7 : ¬ p 1 7 := fun t => c2250 h t h2 _x15 h4 _x20 _x22
  have h8 : ¬ p 2 3 := fun t => c2092 h _x11 h3 t _x15 h5 _x26
  exact c671 h _x7 _x6 h6 h8 _x8 h7
theorem c7713 (_x24 : p 4 6) (_x21 : ¬ p 3 6) (_x10 : p 1 4) (_x8 : ¬ p 1 2) (_x11 : p 1 5) (_x26 : p 5 6) (_x6 : ¬ p 0 6) (_x22 : p 3 7) (_x7 : ¬ p 0 7) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h1 : ¬ p 2 3 := fun t => c2092 h _x11 h0 t _x15 _x24 _x26
  have h2 : ¬ p 1 7 := fun t => c2534 h t _x10 _x24 _x26 _x20 _x22
  exact c671 h _x7 _x6 _x21 h1 _x8 h2
theorem c7714 (_x21 : ¬ p 3 6) (_x8 : ¬ p 1 2) (_x11 : p 1 5) (_x26 : p 5 6) (_x6 : ¬ p 0 6) (_x22 : p 3 7) (_x25 : ¬ p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 6 := fun t => c7711 h t _x11 _x26 _x6 _x22 _x25 _x7 _x2 _x15 _x20
  have h2 : p 1 4 := Classical.byContradiction (fun t => c977 h _x7 _x6 h1 _x8 t _x25)
  have h3 : ¬ p 2 7 := fun t => c2252 h _x11 h2 _x15 t _x22 _x20
  have h4 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h5 : ¬ p 4 6 := fun t => c7713 h t _x21 h2 _x8 _x11 _x26 _x6 _x22 _x7 _x15 _x20
  have h6 : p 0 5 := Classical.byContradiction (fun t => c1907 h t _x2 h1 h5 _x25 h0)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c1903 h _x6 _x2 t h0 _x25 h5)
  have h8 : p 0 3 := Classical.byContradiction (fun t => c1775 h t _x2 h3 _x25 h5 _x21)
  exact c90 h h6 h8 h4 h2 _x15 h7
theorem c7715 (_x8 : ¬ p 1 2) (_x11 : p 1 5) (_x26 : p 5 6) (_x6 : ¬ p 0 6) (_x22 : p 3 7) (_x25 : ¬ p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 6 := fun t => c7711 h t _x11 _x26 _x6 _x22 _x25 _x7 _x2 _x15 _x20
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c977 h _x7 _x6 h1 _x8 t _x25)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c7712 h t _x8 _x11 _x26 _x6 _x22 _x25 _x7 _x2 _x15 _x20)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c7714 h t _x8 _x11 _x26 _x6 _x22 _x25 _x7 _x2 _x15 _x20)
  have h6 : ¬ p 1 7 := fun t => c2526 h t h3 h4 _x26 h5 _x22
  have h7 : ¬ p 2 5 := fun t => c2124 h h3 h2 h5 _x26 t _x15
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1041 h _x6 t h0 h6 _x8 h1)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c969 h _x6 t _x25 h6 _x8 h1)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c1015 h _x6 _x2 h7 h0 h6 t)
  exact c1148 h h8 h9 h3 h10 h5 _x20
theorem c7716 (_x11 : p 1 5) (_x26 : p 5 6) (_x6 : ¬ p 0 6) (_x22 : p 3 7) (_x25 : ¬ p 4 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h2 : ¬ p 2 6 := fun t => c7711 h t _x11 _x26 _x6 _x22 _x25 _x7 _x2 _x15 _x20
  have h3 : p 1 2 := Classical.byContradiction (fun t => c7715 h t _x11 _x26 _x6 _x22 _x25 _x7 _x2 _x15 _x20)
  have h4 : ¬ p 4 6 := fun t => c2064 h h1 h3 _x15 t _x26 _x20
  have h5 : p 4 5 := Classical.byContradiction (fun t => c1905 h _x7 _x2 h2 h4 t h0)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c1907 h t _x2 h2 h4 _x25 h0)
  have h7 : ¬ p 3 6 := fun t => c2060 h h1 h3 _x15 h5 _x26 t
  have h8 : ¬ p 2 7 := fun t => c2238 h _x11 h1 _x22 t _x15 h5
  have h9 : ¬ p 0 3 := fun t => c86 h h6 t h1 h3 _x15 h5
  exact c1775 h h9 _x2 h8 _x25 h4 h7
theorem c7717 (_x2 : ¬ p 0 2) (_x21 : ¬ p 3 6) (_x8 : p 1 2) (_x17 : ¬ p 2 6) (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x25 : ¬ p 4 7) (_x7 : ¬ p 0 7) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 6 := Classical.byContradiction (fun t => c1017 h _x7 _x2 _x17 t _x11 h0)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c1761 h _x7 _x2 _x17 _x21 t _x25)
  exact c2054 h h1 _x8 _x15 h2 _x20 _x26
theorem c7718 (_x21 : ¬ p 3 6) (_x1 : p 0 1) (_x8 : p 1 2) (_x17 : ¬ p 2 6) (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x9 : p 1 3) (_x25 : ¬ p 4 7) (_x7 : ¬ p 0 7) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 6 := fun t => c2064 h _x9 _x8 _x15 t _x26 _x20
  have h2 : p 0 2 := Classical.byContradiction (fun t => c7717 h t _x21 _x8 _x17 _x11 _x26 _x25 _x7 _x15 _x20)
  have h3 : ¬ p 0 3 := fun t => c5541 h t h2
  have h4 : ¬ p 4 5 := fun t => c24 h h2 _x1 _x9 _x20 t _x15
  exact c1977 h _x7 h3 _x21 h1 h4 h0
theorem c7719 (_x17 : ¬ p 2 6) (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x6 : ¬ p 0 6) (_x25 : ¬ p 4 7) (_x7 : ¬ p 0 7) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c1049 h _x7 _x6 _x17 t _x11 h0)
  have h3 : ¬ p 4 6 := fun t => c2064 h h1 h2 _x15 t _x26 _x20
  have h4 : p 0 1 := Classical.byContradiction (fun t => c1447 h _x6 t _x11 h0 _x25 h3)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c1505 h _x7 _x6 h3 t _x11 h0)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c7718 h t h4 h2 _x17 _x11 _x26 h1 _x25 _x7 _x15 _x20)
  have h7 : ¬ p 4 5 := fun t => c2060 h h1 h2 _x15 t _x26 h6
  have h8 : ¬ p 2 5 := fun t => c2124 h h5 h1 h6 _x26 t _x15
  exact c1959 h _x7 _x6 _x17 h8 h7 _x25
theorem c7720 (_x23 : ¬ p 4 5) (_x8 : ¬ p 1 2) (_x10 : ¬ p 1 4) (_x17 : p 2 6) (_x11 : ¬ p 1 5) (_x6 : ¬ p 0 6) (_x25 : ¬ p 4 7) (_x7 : ¬ p 0 7) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c1505 h _x7 _x6 t _x10 _x11 h0)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c1503 h _x7 _x6 t _x11 _x23 _x25)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c845 h _x7 t _x8 _x11 _x23 _x25)
  have h5 : ¬ p 2 5 := fun t => c2110 h h3 h2 _x20 t _x15 h1
  have h6 : ¬ p 0 5 := fun t => c438 h t h4 _x17 h3 h2 _x20
  exact c905 h _x7 h6 h5 _x8 _x10 _x25
theorem c7721 (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x6 : ¬ p 0 6) (_x25 : ¬ p 4 7) (_x7 : ¬ p 0 7) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c7719 h t _x11 _x26 _x6 _x25 _x7 _x15 _x20)
  have h3 : ¬ p 1 4 := fun t => c2116 h t h1 _x20 _x26 h2 _x15
  have h4 : p 4 6 := Classical.byContradiction (fun t => c1505 h _x7 _x6 t h3 _x11 h0)
  have h5 : ¬ p 1 2 := fun t => c2064 h h1 t _x15 h4 _x26 _x20
  have h6 : p 4 5 := Classical.byContradiction (fun t => c7720 h t h5 h3 h2 _x11 _x6 _x25 _x7 _x15 _x20)
  have h7 : ¬ p 1 6 := fun t => c2114 h t h1 _x20 h6 _x15 h2
  have h8 : p 2 5 := Classical.byContradiction (fun t => c1045 h _x7 _x6 h7 h5 t h0)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c1483 h _x6 t _x25 h0 _x11 h7)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c1499 h _x6 t h0 _x25 h3 h7)
  have h11 : p 3 4 := Classical.byContradiction (fun t => c3694 h _x25 h5 _x15 h7 _x26 h0 _x11 t h10 h9)
  have h12 : ¬ p 3 6 := fun t => c1604 h h10 h9 _x15 h2 t _x20
  have h13 : p 0 3 := Classical.byContradiction (fun t => c1401 h _x7 t h12 h7 _x11 h0)
  exact c1580 h h10 h13 h11 h4 h2 h8
theorem c7722 (_x23 : p 4 5) (_x8 : ¬ p 1 2) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x17 : p 2 6) (_x11 : p 1 5) (_x6 : ¬ p 0 6) (_x25 : ¬ p 4 7) (_x7 : ¬ p 0 7) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h2 : ¬ p 1 6 := fun t => c2114 h t h1 _x20 _x23 _x15 _x17
  have h3 : ¬ p 3 6 := fun t => c2118 h _x11 h1 t _x17 _x15 _x23
  have h4 : p 2 5 := Classical.byContradiction (fun t => c1045 h _x7 _x6 h2 _x8 t h0)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c1499 h _x6 t h0 _x25 _x10 h2)
  have h6 : p 3 7 := Classical.byContradiction (fun t => c1359 h _x7 _x6 h2 _x10 _x19 t)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c1305 h _x7 t h2 h3 _x19 _x25)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c2301 h h2 _x8 t _x25 _x19 h3)
  exact c502 h h5 h7 h1 h6 h8 h4
theorem c7723 (_x8 : ¬ p 1 2) (_x17 : p 2 6) (_x26 : p 5 6) (_x6 : ¬ p 0 6) (_x25 : ¬ p 4 7) (_x7 : ¬ p 0 7) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c7721 h t _x26 _x6 _x25 _x7 _x15 _x20)
  have h3 : ¬ p 3 4 := fun t => c2104 h h2 h1 t _x15 _x17 _x26
  have h4 : ¬ p 1 4 := fun t => c2116 h t h1 _x20 _x26 _x17 _x15
  have h5 : ¬ p 4 5 := fun t => c7722 h t _x8 h3 h4 _x17 h2 _x6 _x25 _x7 _x15 _x20
  have h6 : p 0 2 := Classical.byContradiction (fun t => c841 h _x7 t _x8 h4 h5 h0)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c1501 h _x7 _x6 t h4 h5 h0)
  have h8 : ¬ p 0 3 := fun t => c5541 h t h6
  have h9 : ¬ p 0 1 := fun t => c380 h h6 t h1 _x20 _x26 _x17
  have h10 : ¬ p 0 5 := fun t => c438 h t h6 _x17 h7 h1 _x20
  have h11 : p 2 5 := Classical.byContradiction (fun t => c101 h h10 h8 h3 h4 _x8 t)
  have h12 : p 2 7 := Classical.byContradiction (fun t => c341 h _x7 h8 h3 h4 _x8 t)
  have h13 : p 3 7 := Classical.byContradiction (fun t => c1191 h h10 h9 h4 h3 t h0)
  exact c2392 h h7 h1 h13 h12 h11 _x26
theorem c7725 (_x5 : p 0 5) (_x23 : ¬ p 4 5) (_x17 : p 2 6) (_x26 : p 5 6) (_x6 : ¬ p 0 6) (_x25 : ¬ p 4 7) (_x7 : ¬ p 0 7) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c7721 h t _x26 _x6 _x25 _x7 _x15 _x20)
  have h3 : ¬ p 3 4 := fun t => c2104 h h2 h1 t _x15 _x17 _x26
  have h4 : p 3 6 := Classical.byContradiction (fun t => c2029 h _x7 _x6 t h3 _x23 h0)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c7723 h t _x17 _x26 _x6 _x25 _x7 _x15 _x20)
  have h6 : ¬ p 4 6 := fun t => c2064 h h1 h5 _x15 t _x26 _x20
  have h7 : ¬ p 0 3 := fun t => c448 h _x5 t h1 h5 _x17 _x26
  have h8 : ¬ p 0 2 := fun t => c412 h _x5 t h5 h1 h4 _x26
  have h9 : p 3 7 := Classical.byContradiction (fun t => c1989 h _x6 h7 t h0 _x23 h6)
  exact c7716 h h2 _x26 _x6 h9 _x25 _x7 h8 _x15 _x20
theorem c7726 (_x5 : ¬ p 0 5) (_x24 : ¬ p 4 6) (_x8 : p 1 2) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x17 : p 2 6) (_x26 : p 5 6) (_x6 : ¬ p 0 6) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 7 := Classical.byContradiction (fun t => c1497 h _x6 _x5 h0 t _x10 _x24)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c2025 h _x6 _x5 h0 t _x19 _x24)
  exact c2366 h h1 _x8 _x17 _x26 _x20 h2
theorem c7727 (_x17 : p 2 6) (_x26 : p 5 6) (_x6 : ¬ p 0 6) (_x25 : ¬ p 4 7) (_x7 : ¬ p 0 7) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c7721 h t _x26 _x6 _x25 _x7 _x15 _x20)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h2 : ¬ p 1 4 := fun t => c2116 h t h1 _x20 _x26 _x17 _x15
  have h3 : ¬ p 3 4 := fun t => c2104 h h0 h1 t _x15 _x17 _x26
  have h4 : p 1 2 := Classical.byContradiction (fun t => c7723 h t _x17 _x26 _x6 _x25 _x7 _x15 _x20)
  have h5 : ¬ p 4 6 := fun t => c2064 h h1 h4 _x15 t _x26 _x20
  have h6 : p 0 5 := Classical.byContradiction (fun t => c7726 h t h5 h4 h3 h2 _x17 _x26 _x6 _x20)
  have h7 : ¬ p 0 3 := fun t => c448 h h6 t h1 h4 _x17 _x26
  have h8 : p 4 5 := Classical.byContradiction (fun t => c7725 h h6 t _x17 _x26 _x6 _x25 _x7 _x15 _x20)
  have h9 : ¬ p 1 6 := fun t => c2114 h t h1 _x20 h8 _x15 _x17
  have h10 : ¬ p 3 6 := fun t => c2060 h h1 h4 _x15 h8 _x26 t
  exact c1329 h _x7 h7 h10 h9 h2 _x25
theorem c7735 (_x25 : ¬ p 4 7) (_x3 : ¬ p 0 3) (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x21 : p 3 6) (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x26 : p 5 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c1777 h _x7 _x3 t _x17 _x24 _x25)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c977 h _x7 _x6 _x17 _x8 t _x25)
  exact c2128 h _x11 h1 _x15 h0 _x21 _x26
theorem c7736 (_x7 : ¬ p 0 7) (_x22 : p 3 7) (_x11 : p 1 5) (_x21 : p 3 6) (_x24 : ¬ p 4 6) (_x23 : ¬ p 4 5) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x26 : p 5 6) (_x9 : p 1 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 7 := Classical.byContradiction (fun t => c2433 h t _x8 _x17 _x24 _x23 h0)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c1905 h _x7 t _x17 _x24 _x23 h0)
  have h3 : ¬ p 0 3 := fun t => c5541 h t h2
  have h4 : p 4 7 := Classical.byContradiction (fun t => c7735 h t h3 _x7 _x11 _x21 _x24 _x8 _x17 _x26 _x6 _x15)
  have h5 : ¬ p 2 5 := fun t => c2242 h _x11 _x9 _x22 h4 _x15 t
  have h6 : ¬ p 0 5 := fun t => c7686 h _x11 _x17 _x22 _x26 t h4 _x7 _x9 _x15
  have h7 : ¬ p 3 4 := fun t => c2550 h h1 _x11 _x26 _x21 t h4
  have h8 : ¬ p 1 4 := fun t => c2538 h _x11 t h4 _x22 _x21 _x26
  exact c101 h h6 h3 h7 h8 _x8 h5
theorem c7737 (_x22 : p 3 7) (_x11 : p 1 5) (_x21 : p 3 6) (_x24 : ¬ p 4 6) (_x23 : ¬ p 4 5) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x26 : p 5 6) (_x9 : p 1 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 7 := Classical.byContradiction (fun t => c2433 h t _x8 _x17 _x24 _x23 h0)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c7736 h t _x22 _x11 _x21 _x24 _x23 _x8 _x17 _x26 _x9 _x6 _x15)
  have h3 : ¬ p 0 5 := fun t => c1424 h h2 t _x26 _x21 _x9 h1
  have h4 : ¬ p 0 1 := fun t => c1374 h h2 t _x11 _x26 _x21 _x22
  exact c681 h h3 h4 _x8 _x17 _x24 _x23
theorem c7738 (_x11 : p 1 5) (_x21 : p 3 6) (_x24 : ¬ p 4 6) (_x23 : ¬ p 4 5) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x26 : p 5 6) (_x9 : p 1 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 7 := Classical.byContradiction (fun t => c2433 h t _x8 _x17 _x24 _x23 h0)
  have h2 : ¬ p 3 7 := fun t => c7737 h t _x11 _x21 _x24 _x23 _x8 _x17 _x26 _x9 _x6 _x15
  have h3 : p 0 3 := Classical.byContradiction (fun t => c1989 h _x6 t h2 h0 _x23 _x24)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : ¬ p 0 7 := fun t => c1406 h t h3 _x21 _x26 _x11 h1
  exact c1905 h h5 h4 _x17 _x24 _x23 h0
theorem c7739 (_x21 : p 3 6) (_x24 : ¬ p 4 6) (_x23 : ¬ p 4 5) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x26 : p 5 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) (_x20 : p 3 5) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 7 := Classical.byContradiction (fun t => c2433 h t _x8 _x17 _x24 _x23 h0)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h3 : ¬ p 1 5 := fun t => c7738 h t _x21 _x24 _x23 _x8 _x17 _x26 h2 _x6 _x15
  have h4 : p 0 7 := Classical.byContradiction (fun t => c1049 h t _x6 _x17 _x8 h3 h0)
  have h5 : p 4 7 := Classical.byContradiction (fun t => c2435 h h3 _x8 _x17 _x24 t h0)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c725 h _x6 t _x8 h3 _x23 _x24)
  have h7 : ¬ p 0 5 := fun t => c1424 h h4 t _x26 _x21 h2 h1
  have h8 : ¬ p 2 5 := fun t => c2230 h h1 h2 _x20 t _x15 h5
  have h9 : ¬ p 0 3 := fun t => c5541 h t h6
  have h10 : ¬ p 3 4 := fun t => c314 h h4 h6 _x15 t h2 h1
  exact c1579 h h7 h9 h10 _x24 _x17 h8
theorem c7740 (_x23 : ¬ p 4 5) (_x9 : p 1 3) (_x11 : ¬ p 1 5) (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1049 h t _x6 _x17 _x8 _x11 h0)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c2433 h t _x8 _x17 _x24 _x23 h0)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c725 h _x6 t _x8 _x11 _x23 _x24)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c2077 h _x11 _x8 _x17 _x21 t _x23)
  exact c314 h h1 h3 _x15 h4 _x9 h2
theorem c7741 (_x20 : p 3 5) (_x11 : ¬ p 1 5) (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c2363 h _x11 _x8 _x17 _x21 t h0)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c2435 h _x11 _x8 _x17 _x24 t h0)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1049 h t _x6 _x17 _x8 _x11 h0)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c7740 h t h4 _x11 _x21 _x24 _x8 _x17 _x6 _x15)
  have h6 : ¬ p 0 1 := fun t => c1182 h h3 t h4 _x20 h5 h2
  have h7 : ¬ p 0 2 := fun t => c1650 h h3 t _x15 h5 _x20 h1
  have h8 : p 2 7 := Classical.byContradiction (fun t => c991 h _x6 h6 _x11 h0 t _x17)
  have h9 : ¬ p 0 3 := fun t => c1706 h h3 t _x20 h5 _x15 h8
  have h10 : p 0 5 := Classical.byContradiction (fun t => c467 h t h9 _x21 _x17 _x8 _x11)
  have h11 : p 1 4 := Classical.byContradiction (fun t => c175 h h9 h7 _x8 t _x24 _x21)
  exact c1290 h h3 h10 _x20 h4 h11 h2
theorem c7742 (_x11 : ¬ p 1 5) (_x21 : ¬ p 3 6) (_x15 : p 2 4) (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 3 5 := fun t => c7741 h t _x11 _x21 _x24 _x8 _x17 _x6 _x15
  have h1 : p 0 3 := Classical.byContradiction (fun t => c461 h _x6 t h0 _x11 _x8 _x17)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c413 h _x6 t _x8 _x11 h0 _x21)
  exact c5541 h h1 h2
theorem c7743 (_x2 : p 0 2) (_x20 : ¬ p 3 5) (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 7 := Classical.byContradiction (fun t => c2361 h t _x8 _x17 _x21 _x20 h0)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c7742 h t _x21 _x15 _x24 _x8 _x17 _x6)
  have h3 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h4 : p 2 7 := Classical.byContradiction (fun t => c1855 h _x6 h3 _x20 h0 t _x17)
  have h5 : p 4 7 := Classical.byContradiction (fun t => c1975 h _x6 h3 _x20 h0 t _x24)
  have h6 : ¬ p 0 5 := fun t => c860 h t _x2 _x15 h5 h1 h2
  have h7 : p 1 3 := Classical.byContradiction (fun t => c477 h _x6 h6 _x20 t _x8 _x17)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c369 h h6 t _x8 _x17 _x21 _x20)
  have h9 : ¬ p 3 7 := fun t => c264 h _x2 h8 h7 t h5 _x15
  have h10 : ¬ p 4 5 := fun t => c824 h _x2 h8 h2 t h5 h4
  exact c1989 h _x6 h3 h9 h0 h10 _x24
theorem c7744 (_x3 : ¬ p 0 3) (_x18 : p 2 7) (_x2 : ¬ p 0 2) (_x20 : ¬ p 3 5) (_x11 : p 1 5) (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1833 h t _x2 _x17 _x21 _x20 h0)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c175 h _x3 _x2 _x8 t _x24 _x21)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c1555 h _x3 _x2 _x17 _x24 t _x20)
  have h4 : ¬ p 0 5 := fun t => c904 h h1 t _x11 h2 _x15 _x18
  have h5 : ¬ p 0 1 := fun t => c822 h h1 t _x11 h3 _x15 _x18
  exact c369 h h4 h5 _x8 _x17 _x21 _x20
theorem c7745 (_x23 : p 4 5) (_x20 : ¬ p 3 5) (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c7742 h t _x21 _x15 _x24 _x8 _x17 _x6)
  have h2 : ¬ p 0 2 := fun t => c7743 h t _x20 _x21 _x24 _x8 _x17 _x6 _x15
  have h3 : p 2 7 := Classical.byContradiction (fun t => c1845 h _x6 h2 t h0 _x20 _x21)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c7744 h t h3 h2 _x20 h1 _x21 _x24 _x8 _x17 _x15)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1833 h t h2 _x17 _x21 _x20 h0)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c2361 h t _x8 _x17 _x21 _x20 h0)
  have h7 : ¬ p 0 1 := fun t => c822 h h5 t h1 _x23 _x15 h3
  have h8 : ¬ p 3 4 := fun t => c1242 h h5 h4 t _x23 h1 h6
  have h9 : p 1 3 := Classical.byContradiction (fun t => c139 h h2 h7 t h8 _x24 _x17)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c365 h _x6 h7 _x8 t _x20 _x21)
  exact c570 h h5 h4 h9 h1 h10 h3
theorem c7746 (_x20 : ¬ p 3 5) (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c7742 h t _x21 _x15 _x24 _x8 _x17 _x6)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c2361 h t _x8 _x17 _x21 _x20 h0)
  have h3 : ¬ p 0 2 := fun t => c7743 h t _x20 _x21 _x24 _x8 _x17 _x6 _x15
  have h4 : p 2 7 := Classical.byContradiction (fun t => c1845 h _x6 h3 t h0 _x20 _x21)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1833 h t h3 _x17 _x21 _x20 h0)
  have h6 : p 0 3 := Classical.byContradiction (fun t => c7744 h t h4 h3 _x20 h1 _x21 _x24 _x8 _x17 _x15)
  have h7 : ¬ p 4 5 := fun t => c7745 h t _x20 _x21 _x24 _x8 _x17 _x6 _x15
  have h8 : p 2 3 := Classical.byContradiction (fun t => c1517 h _x6 h3 t _x20 h7 _x24)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c2079 h t _x8 _x17 _x21 _x20 h7)
  exact c338 h h5 h6 h8 _x15 h9 h2
theorem c7747 (_x23 : ¬ p 4 5) (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 5 := Classical.byContradiction (fun t => c7746 h t _x21 _x24 _x8 _x17 _x6 _x15)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h1 _x6)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c7742 h t _x21 _x15 _x24 _x8 _x17 _x6)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c2433 h t _x8 _x17 _x24 _x23 h0)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1905 h t _x2 _x17 _x24 _x23 h0)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c1917 h _x6 _x2 t h0 _x23 _x24)
  have h7 : ¬ p 2 5 := fun t => c570 h h5 _x3 h2 h3 t h6
  have h8 : ¬ p 1 4 := fun t => c330 h h5 _x3 h2 t _x15 h6
  have h9 : ¬ p 3 4 := fun t => c2276 h h4 h3 h1 t _x15 h6
  have h10 : p 3 7 := Classical.byContradiction (fun t => c1831 h _x6 _x2 h7 h0 t _x21)
  have h11 : p 1 6 := Classical.byContradiction (fun t => c2069 h t _x8 h7 _x23 h9 _x21)
  have h12 : ¬ p 5 6 := fun t => c7613 h t _x17 h7 _x3 h5 h10 h11 _x6 h1
  exact c2073 h h8 _x8 h7 h12 _x21 h9
theorem c7748 (_x18 : p 2 7) (_x23 : p 4 5) (_x2 : ¬ p 0 2) (_x20 : p 3 5) (_x11 : p 1 5) (_x21 : ¬ p 3 6) (_x8 : ¬ p 1 2) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h1 : ¬ p 1 7 := fun t => c2234 h t h0 _x20 _x23 _x15 _x18
  have h2 : ¬ p 3 7 := fun t => c2238 h _x11 h0 t _x18 _x15 _x23
  exact c627 h _x6 _x2 _x8 h1 h2 _x21
theorem c7749 (_x13 : ¬ p 1 7) (_x23 : p 4 5) (_x2 : ¬ p 0 2) (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c7742 h t _x21 _x15 _x24 _x8 _x17 _x6)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c7746 h t _x21 _x24 _x8 _x17 _x6 _x15)
  have h3 : ¬ p 2 7 := fun t => c7748 h t _x23 _x2 h2 h1 _x21 _x8 _x6 _x15
  have h4 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h2 _x6)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c1041 h _x6 t h0 _x13 _x8 _x17)
  have h6 : p 3 7 := Classical.byContradiction (fun t => c627 h _x6 _x2 _x8 _x13 t _x21)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c939 h _x6 _x2 _x8 _x13 t _x24)
  have h8 : p 5 6 := Classical.byContradiction (fun t => c1011 h _x6 _x2 _x8 _x13 h0 t)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c951 h _x6 _x2 h3 _x13 t _x24)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c7686 h h1 _x17 h6 h8 h5 h7 t h4 _x15)
  exact c1294 h h10 h5 _x23 h9 h4 h6
theorem c7750 (_x22 : p 3 7) (_x13 : p 1 7) (_x18 : ¬ p 2 7) (_x23 : p 4 5) (_x3 : p 0 3) (_x9 : p 1 3) (_x11 : p 1 5) (_x21 : ¬ p 3 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 3 := fun t => c2278 h _x13 _x11 _x23 _x15 t _x22
  have h2 : ¬ p 0 4 := fun t => c1256 h t _x3 _x22 _x13 _x11 _x23
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1881 h _x6 t h0 _x18 h1 _x21)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c1809 h _x6 h2 t _x18 h1 _x21)
  exact c1234 h h3 _x3 _x9 _x13 h4 _x23
theorem c7751 (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 5 := Classical.byContradiction (fun t => c7746 h t _x21 _x24 _x8 _x17 _x6 _x15)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h1 _x6)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c7742 h t _x21 _x15 _x24 _x8 _x17 _x6)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c7747 h t _x3 _x2 _x21 _x24 _x8 _x17 _x6 _x15)
  have h5 : ¬ p 2 7 := fun t => c7748 h t h4 _x2 h1 h3 _x21 _x8 _x6 _x15
  have h6 : p 1 7 := Classical.byContradiction (fun t => c7749 h t h4 _x2 _x21 _x24 _x8 _x17 _x6 _x15)
  have h7 : ¬ p 3 7 := fun t => c7750 h t h6 h5 h4 _x3 h2 h3 _x21 _x6 _x15
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1835 h t _x2 _x17 _x21 h7 h0)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c1769 h _x6 _x2 h5 h7 t _x24)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c1831 h _x6 _x2 t h0 h7 _x21)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c603 h _x6 t _x8 h5 h7 _x21)
  exact c18 h h8 h11 h2 h9 _x15 h10
theorem c7752 (_x18 : ¬ p 2 7) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x20 : p 3 5) (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c1859 h t _x3 _x21 _x17 _x18 h0)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c1775 h _x3 _x2 _x18 t _x24 _x21)
  have h4 : ¬ p 0 7 := fun t => c1290 h t h2 _x20 h1 _x10 h3
  exact c7704 h h3 h4 _x2 _x15 _x6 _x20
theorem c7753 (_x2 : ¬ p 0 2) (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 5 := Classical.byContradiction (fun t => c7746 h t _x21 _x24 _x8 _x17 _x6 _x15)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h1 _x6)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c7742 h t _x21 _x15 _x24 _x8 _x17 _x6)
  have h4 : ¬ p 0 3 := fun t => c7751 h t _x2 _x21 _x24 _x8 _x17 _x6 _x15
  have h5 : p 1 4 := Classical.byContradiction (fun t => c175 h h4 _x2 _x8 t _x24 _x21)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c7752 h t h5 h4 _x2 h1 _x21 _x24 _x17 _x6 _x15)
  have h7 : ¬ p 2 3 := fun t => c7439 h _x24 h2 h6 h1 _x6 h4 _x17 t
  have h8 : ¬ p 4 5 := fun t => c7748 h h6 t _x2 h1 h3 _x21 _x8 _x6 _x15
  have h9 : ¬ p 3 7 := fun t => c2252 h h3 h5 _x15 h6 t h1
  exact c2589 h _x17 h7 h9 h0 h8 _x24
theorem c7754 (_x23 : ¬ p 4 5) (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 2 := Classical.byContradiction (fun t => c7753 h t _x21 _x24 _x8 _x17 _x6 _x15)
  have h2 : ¬ p 0 3 := fun t => c5541 h t h1
  have h3 : p 3 5 := Classical.byContradiction (fun t => c7746 h t _x21 _x24 _x8 _x17 _x6 _x15)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h3 _x6)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c7742 h t _x21 _x15 _x24 _x8 _x17 _x6)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c2433 h t _x8 _x17 _x24 _x23 h0)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1977 h t h2 _x21 _x24 _x23 h0)
  have h8 : p 3 7 := Classical.byContradiction (fun t => c1989 h _x6 h2 t h0 _x23 _x24)
  have h9 : ¬ p 3 4 := fun t => c314 h h7 h1 _x15 t h4 h6
  have h10 : ¬ p 2 5 := fun t => c550 h h7 h1 t h5 h4 h8
  exact c1577 h _x6 h2 h9 _x23 h10 _x17
theorem c7755 (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c7742 h t _x21 _x15 _x24 _x8 _x17 _x6)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c7746 h t _x21 _x24 _x8 _x17 _x6 _x15)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h2 _x6)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c7753 h t _x21 _x24 _x8 _x17 _x6 _x15)
  have h5 : ¬ p 0 3 := fun t => c5541 h t h4
  have h6 : p 4 5 := Classical.byContradiction (fun t => c7754 h t _x21 _x24 _x8 _x17 _x6 _x15)
  have h7 : ¬ p 0 1 := fun t => c24 h h4 t h3 h2 h6 _x15
  have h8 : p 3 4 := Classical.byContradiction (fun t => c131 h h5 h7 _x8 _x17 _x24 t)
  have h9 : ¬ p 0 5 := fun t => c74 h t h4 _x15 h8 h3 h1
  have h10 : p 1 7 := Classical.byContradiction (fun t => c1041 h _x6 h9 h0 t _x8 _x17)
  have h11 : p 2 7 := Classical.byContradiction (fun t => c1859 h h9 h5 _x21 _x17 t h0)
  exact c2234 h h10 h3 h2 h6 _x15 h11
theorem c7756 (_x18 : p 2 7) (_x5 : ¬ p 0 5) (_x19 : p 3 4) (_x13 : p 1 7) (_x23 : p 4 5) (_x11 : p 1 5) (_x21 : p 3 6) (_x8 : ¬ p 1 2) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 1 6 := fun t => c2348 h _x13 t _x21 _x19 _x15 _x18
  have h1 : ¬ p 3 5 := fun t => c2276 h _x13 _x11 t _x19 _x15 _x18
  have h2 : ¬ p 2 3 := fun t => c2280 h _x13 _x11 _x23 _x19 t _x18
  exact c479 h _x6 _x5 h1 h2 _x8 h0
theorem c7757 (_x19 : p 3 4) (_x13 : p 1 7) (_x9 : p 1 3) (_x23 : p 4 5) (_x2 : p 0 2) (_x11 : p 1 5) (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 7 := fun t => c858 h t _x2 _x15 _x23 _x11 _x13
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : p 3 6 := Classical.byContradiction (fun t => c7755 h t _x24 _x15 _x6 _x8 _x17)
  have h4 : ¬ p 0 5 := fun t => c74 h t _x2 _x15 _x19 _x9 _x11
  have h5 : ¬ p 2 7 := fun t => c7756 h t h4 _x19 _x13 _x23 _x11 h3 _x8 _x6 _x15
  have h6 : p 3 5 := Classical.byContradiction (fun t => c1855 h _x6 h2 t h0 h5 _x17)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c1043 h _x6 h4 h0 h5 _x8 t)
  have h8 : ¬ p 0 1 := fun t => c24 h _x2 t _x9 h6 _x23 _x15
  have h9 : ¬ p 4 7 := fun t => c2560 h _x13 h7 h3 h6 _x23 t
  exact c913 h h1 h8 _x8 _x17 _x24 h9
theorem c7758 (_x13 : p 1 7) (_x9 : p 1 3) (_x23 : p 4 5) (_x2 : p 0 2) (_x11 : p 1 5) (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : ¬ p 0 7 := fun t => c858 h t _x2 _x15 _x23 _x11 _x13
  have h3 : ¬ p 3 4 := fun t => c7757 h t _x13 _x9 _x23 _x2 _x11 _x24 _x8 _x17 _x6 _x15
  have h4 : p 3 5 := Classical.byContradiction (fun t => c2033 h h2 _x6 _x24 h3 t h0)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c131 h h1 t _x8 _x17 _x24 h3)
  exact c24 h _x2 h5 _x9 h4 _x23 _x15
theorem c7759 (_x9 : p 1 3) (_x23 : p 4 5) (_x2 : p 0 2) (_x11 : p 1 5) (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : ¬ p 1 7 := fun t => c7758 h t _x9 _x23 _x2 _x11 _x24 _x8 _x17 _x6 _x15
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1041 h _x6 t h0 h2 _x8 _x17)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c657 h _x6 h1 t h2 _x8 _x17)
  have h5 : ¬ p 3 4 := fun t => c74 h h3 _x2 _x15 t _x9 _x11
  have h6 : ¬ p 2 7 := fun t => c562 h h3 _x2 t h4 _x9 _x11
  have h7 : p 1 4 := Classical.byContradiction (fun t => c221 h _x6 h1 h5 t _x8 _x17)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1781 h t h1 h5 _x24 _x17 h6)
  exact c310 h h8 _x2 _x15 h7 _x9 h4
theorem c7760 (_x23 : p 4 5) (_x2 : p 0 2) (_x11 : p 1 5) (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : p 3 6 := Classical.byContradiction (fun t => c7755 h t _x24 _x15 _x6 _x8 _x17)
  have h3 : ¬ p 1 3 := fun t => c7759 h t _x23 _x2 _x11 _x24 _x8 _x17 _x6 _x15
  have h4 : ¬ p 3 5 := fun t => c7670 h h3 _x15 t _x6
  have h5 : p 0 5 := Classical.byContradiction (fun t => c477 h _x6 t h4 h3 _x8 _x17)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c1855 h _x6 h1 h4 h0 t _x17)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c1975 h _x6 h1 h4 h0 t _x24)
  have h8 : ¬ p 1 4 := fun t => c874 h h5 _x2 h6 h7 t _x11
  have h9 : ¬ p 0 1 := fun t => c824 h _x2 t _x11 _x23 h7 h6
  have h10 : p 3 7 := Classical.byContradiction (fun t => c7582 h _x17 _x11 t _x2 h1 h5 h7 h3 _x15 _x6)
  have h11 : p 5 6 := Classical.byContradiction (fun t => c1079 h h1 h9 h8 _x24 t h4)
  exact c2598 h h6 _x15 _x23 h11 h2 h10
theorem c7761 (_x9 : ¬ p 1 3) (_x23 : ¬ p 4 5) (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c2083 h _x9 _x8 _x17 _x24 _x23 t)
  exact c7670 h _x9 _x15 h0 _x6
theorem c7762 (_x2 : p 0 2) (_x11 : p 1 5) (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 6 := Classical.byContradiction (fun t => c7755 h t _x24 _x15 _x6 _x8 _x17)
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : ¬ p 4 5 := fun t => c7760 h t _x2 _x11 _x24 _x8 _x17 _x6 _x15
  have h4 : p 3 7 := Classical.byContradiction (fun t => c1989 h _x6 h2 t h0 h3 _x24)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c7761 h t h3 _x24 _x8 _x17 _x6 _x15)
  have h6 : ¬ p 5 6 := fun t => c7738 h _x11 h1 _x24 h3 _x8 _x17 t h5 _x6 _x15
  have h7 : ¬ p 4 7 := fun t => c5619 h t h4 h5 h6 _x2
  have h8 : p 1 4 := Classical.byContradiction (fun t => c2439 h t _x8 _x17 h6 h0 h7)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c1975 h _x6 h2 t h0 h7 _x24)
  have h10 : p 3 4 := Classical.byContradiction (fun t => c1971 h _x6 h2 t h7 h0 h6)
  have h11 : ¬ p 0 7 := fun t => c310 h t _x2 _x15 h8 h5 h4
  have h12 : ¬ p 0 1 := fun t => c44 h _x2 t _x11 h9 h10 _x15
  exact c985 h h11 h12 _x8 _x17 h6 h0
theorem c7763 (_x23 : ¬ p 4 5) (_x11 : p 1 5) (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c7762 h t _x11 _x24 _x8 _x17 _x6 _x15
  have h2 : p 3 6 := Classical.byContradiction (fun t => c7755 h t _x24 _x15 _x6 _x8 _x17)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1905 h t h1 _x17 _x24 _x23 h0)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c1917 h _x6 h1 t h0 _x23 _x24)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c7761 h t _x23 _x24 _x8 _x17 _x6 _x15)
  have h6 : ¬ p 5 6 := fun t => c7738 h _x11 h2 _x24 _x23 _x8 _x17 t h5 _x6 _x15
  have h7 : p 1 4 := Classical.byContradiction (fun t => c721 h _x6 h1 _x8 t _x23 h6)
  have h8 : ¬ p 0 3 := fun t => c330 h h3 t h5 h7 _x15 h4
  have h9 : ¬ p 0 5 := fun t => c904 h h3 t _x11 h7 _x15 h4
  have h10 : p 3 5 := Classical.byContradiction (fun t => c1555 h h8 h1 _x17 _x24 _x23 t)
  have h11 : ¬ p 2 3 := fun t => c7435 h _x23 _x24 h5 h8 _x17 t _x6 h10 h4
  exact c1569 h h9 h8 h11 _x17 _x24 _x23
theorem c7764 (_x26 : ¬ p 5 6) (_x3 : ¬ p 0 3) (_x20 : p 3 5) (_x9 : p 1 3) (_x23 : p 4 5) (_x2 : ¬ p 0 2) (_x11 : p 1 5) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 7 := Classical.byContradiction (fun t => c1011 h _x6 _x2 _x8 t h0 _x26)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c1839 h _x3 _x2 _x17 _x26 h0 t)
  have h3 : ¬ p 2 7 := fun t => c2234 h h1 _x9 _x20 _x23 _x15 t
  have h4 : ¬ p 2 3 := fun t => c2278 h h1 _x11 _x23 _x15 t h2
  exact c1851 h _x6 _x3 h4 h3 h0 _x26
theorem c7765 (_x10 : p 1 4) (_x26 : p 5 6) (_x3 : ¬ p 0 3) (_x9 : p 1 3) (_x2 : ¬ p 0 2) (_x11 : p 1 5) (_x21 : p 3 6) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 5 := fun t => c2124 h _x10 _x9 _x21 _x26 t _x15
  have h2 : p 4 7 := Classical.byContradiction (fun t => c1903 h _x6 _x2 h1 h0 t _x24)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c1867 h _x6 _x3 t h0 h1 _x17)
  exact c2538 h _x11 _x10 h2 h3 _x21 _x26
theorem c7766 (_x3 : ¬ p 0 3) (_x20 : p 3 5) (_x9 : p 1 3) (_x11 : p 1 5) (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 5 := Classical.byContradiction (fun t => c7763 h t _x11 _x24 _x8 _x17 _x6 _x15)
  have h2 : ¬ p 0 2 := fun t => c7762 h t _x11 _x24 _x8 _x17 _x6 _x15
  have h3 : p 3 6 := Classical.byContradiction (fun t => c7755 h t _x24 _x15 _x6 _x8 _x17)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c7764 h t _x3 _x20 _x9 h1 h2 _x11 _x8 _x17 _x6 _x15)
  have h5 : ¬ p 1 4 := fun t => c7765 h t h4 _x3 _x9 h2 _x11 h3 _x24 _x17 _x6 _x15
  have h6 : p 2 3 := Classical.byContradiction (fun t => c213 h _x6 _x3 t _x8 h5 _x24)
  have h7 : ¬ p 1 6 := fun t => c2158 h t _x11 h1 _x15 h6 h3
  have h8 : ¬ p 2 7 := fun t => c7439 h _x24 _x9 t _x20 _x6 _x3 _x17 h6
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1043 h _x6 t h0 h8 _x8 h7)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c981 h t _x6 _x24 h5 _x8 h8)
  have h11 : p 1 7 := Classical.byContradiction (fun t => c951 h _x6 h2 h8 t h5 _x24)
  exact c1424 h h10 h9 h4 h3 _x9 h11
theorem c7767 (_x18 : ¬ p 2 7) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x11 : p 1 5) (_x21 : p 3 6) (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x6 : ¬ p 0 6) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c981 h t _x6 _x24 _x10 _x8 _x18)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c951 h _x6 _x2 _x18 t _x10 _x24)
  exact c1406 h h0 _x3 _x21 _x26 _x11 h1
theorem c7768 (_x18 : p 2 7) (_x26 : p 5 6) (_x3 : p 0 3) (_x20 : p 3 5) (_x9 : p 1 3) (_x23 : p 4 5) (_x2 : ¬ p 0 2) (_x11 : p 1 5) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 7 := fun t => c2234 h t _x9 _x20 _x23 _x15 _x18
  have h2 : ¬ p 3 7 := fun t => c2238 h _x11 _x9 t _x18 _x15 _x23
  have h3 : ¬ p 0 7 := fun t => c1706 h t _x3 _x20 _x23 _x15 _x18
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1041 h _x6 t h0 h1 _x8 _x17)
  exact c7684 h h1 _x8 _x17 h2 _x26 h4 h3 _x2 _x9 _x15 _x6
theorem c7769 (_x26 : p 5 6) (_x20 : p 3 5) (_x9 : p 1 3) (_x11 : p 1 5) (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c7766 h t _x20 _x9 _x11 _x24 _x8 _x17 _x6 _x15)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c7763 h t _x11 _x24 _x8 _x17 _x6 _x15)
  have h3 : ¬ p 0 2 := fun t => c7762 h t _x11 _x24 _x8 _x17 _x6 _x15
  have h4 : p 3 6 := Classical.byContradiction (fun t => c7755 h t _x24 _x15 _x6 _x8 _x17)
  have h5 : ¬ p 2 7 := fun t => c7768 h t _x26 h1 _x20 _x9 h2 h3 _x11 _x8 _x17 _x6 _x15
  have h6 : p 1 4 := Classical.byContradiction (fun t => c7767 h h5 t _x26 h1 h3 _x11 h4 _x24 _x8 _x6)
  have h7 : ¬ p 0 4 := fun t => c1140 h t h1 h4 _x26 _x11 h6
  have h8 : ¬ p 2 5 := fun t => c2124 h h6 _x9 h4 _x26 t _x15
  have h9 : ¬ p 0 1 := fun t => c1076 h h1 t h6 h2 _x26 h4
  have h10 : p 0 5 := Classical.byContradiction (fun t => c1931 h t h7 _x24 _x17 h5 h0)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c1903 h _x6 h3 h8 h0 t _x24)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c931 h h7 h9 t h5 _x17 _x24)
  exact c1234 h h10 h1 _x9 h12 h11 h2
theorem c7770 (_x20 : p 3 5) (_x9 : p 1 3) (_x11 : p 1 5) (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 5 := Classical.byContradiction (fun t => c7763 h t _x11 _x24 _x8 _x17 _x6 _x15)
  have h2 : ¬ p 0 2 := fun t => c7762 h t _x11 _x24 _x8 _x17 _x6 _x15
  have h3 : p 0 3 := Classical.byContradiction (fun t => c7766 h t _x20 _x9 _x11 _x24 _x8 _x17 _x6 _x15)
  have h4 : ¬ p 5 6 := fun t => c7769 h t _x20 _x9 _x11 _x24 _x8 _x17 _x6 _x15
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1011 h _x6 h2 _x8 t h0 h4)
  have h6 : ¬ p 2 7 := fun t => c2234 h h5 _x9 _x20 h1 _x15 t
  have h7 : p 0 1 := Classical.byContradiction (fun t => c987 h _x6 t _x8 h6 h0 h4)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c1919 h t h2 h6 h0 h4 _x24)
  have h9 : ¬ p 4 7 := fun t => c1220 h h3 h7 h5 t h1 _x20
  have h10 : ¬ p 2 3 := fun t => c46 h h3 h7 _x11 h1 _x15 t
  have h11 : ¬ p 3 7 := fun t => c1256 h h8 h3 t h5 _x11 h1
  exact c1755 h _x6 h2 h10 h11 h9 _x24
theorem c7771 (_x18 : ¬ p 2 7) (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x2 : ¬ p 0 2) (_x11 : p 1 5) (_x24 : ¬ p 4 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 4 := Classical.byContradiction (fun t => c1919 h t _x2 _x18 h0 _x26 _x24)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c1841 h _x6 _x2 _x18 t _x20 _x26)
  exact c1256 h h1 _x3 h2 _x13 _x11 _x23
theorem c7772 (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x9 : p 1 3) (_x11 : p 1 5) (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 5 := fun t => c7770 h t _x9 _x11 _x24 _x8 _x17 _x6 _x15
  have h2 : p 4 5 := Classical.byContradiction (fun t => c7763 h t _x11 _x24 _x8 _x17 _x6 _x15)
  have h3 : ¬ p 0 2 := fun t => c7762 h t _x11 _x24 _x8 _x17 _x6 _x15
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1011 h _x6 h3 _x8 t h0 _x26)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c7771 h t h4 _x26 _x3 h1 h2 h3 _x11 _x24 _x6)
  have h6 : ¬ p 3 7 := fun t => c2238 h _x11 _x9 t h5 _x15 h2
  have h7 : ¬ p 0 4 := fun t => c332 h t _x3 _x9 h4 h5 _x15
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1837 h t h3 _x17 _x26 h1 h6)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c2007 h _x6 h7 t h6 h1 _x26)
  exact c1230 h h8 _x3 _x9 _x11 h2 h9
theorem c7773 (_x13 : p 1 7) (_x22 : ¬ p 3 7) (_x18 : p 2 7) (_x26 : p 5 6) (_x9 : p 1 3) (_x23 : p 4 5) (_x2 : ¬ p 0 2) (_x11 : p 1 5) (_x21 : p 3 6) (_x24 : ¬ p 4 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 4 7 := fun t => c2510 h _x13 _x9 _x21 _x26 _x23 t
  have h1 : ¬ p 2 3 := fun t => c2408 h _x13 _x11 _x26 _x21 t _x18
  exact c1755 h _x6 _x2 h1 _x22 h0 _x24
theorem c7774 (_x18 : p 2 7) (_x26 : p 5 6) (_x9 : p 1 3) (_x11 : p 1 5) (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 5 := Classical.byContradiction (fun t => c7763 h t _x11 _x24 _x8 _x17 _x6 _x15)
  have h2 : ¬ p 0 2 := fun t => c7762 h t _x11 _x24 _x8 _x17 _x6 _x15
  have h3 : p 3 6 := Classical.byContradiction (fun t => c7755 h t _x24 _x15 _x6 _x8 _x17)
  have h4 : ¬ p 3 7 := fun t => c2238 h _x11 _x9 t _x18 _x15 h1
  have h5 : ¬ p 1 7 := fun t => c7773 h t h4 _x18 _x26 _x9 h1 h2 _x11 h3 _x24 _x6
  have h6 : p 0 5 := Classical.byContradiction (fun t => c1041 h _x6 t h0 h5 _x8 _x17)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c939 h _x6 h2 _x8 h5 t _x24)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c2293 h h5 _x8 _x17 _x24 t h4)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c7683 h _x24 h3 h5 _x8 _x17 _x26 h6 t h2 _x9)
  exact c2022 h h9 h6 _x26 h3 h8 h7
theorem c7775 (_x3 : p 0 3) (_x9 : p 1 3) (_x11 : p 1 5) (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 5 := fun t => c7770 h t _x9 _x11 _x24 _x8 _x17 _x6 _x15
  have h2 : p 4 5 := Classical.byContradiction (fun t => c7763 h t _x11 _x24 _x8 _x17 _x6 _x15)
  have h3 : ¬ p 0 2 := fun t => c7762 h t _x11 _x24 _x8 _x17 _x6 _x15
  have h4 : p 3 6 := Classical.byContradiction (fun t => c7755 h t _x24 _x15 _x6 _x8 _x17)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c7772 h t _x3 _x9 _x11 _x24 _x8 _x17 _x6 _x15)
  have h6 : ¬ p 2 7 := fun t => c7774 h t h5 _x9 _x11 _x24 _x8 _x17 _x6 _x15
  have h7 : p 1 4 := Classical.byContradiction (fun t => c7767 h h6 t h5 _x3 h3 _x11 h4 _x24 _x8 _x6)
  have h8 : ¬ p 0 4 := fun t => c1140 h t _x3 h4 h5 _x11 h7
  have h9 : ¬ p 2 5 := fun t => c2124 h h7 _x9 h4 h5 t _x15
  have h10 : ¬ p 2 3 := fun t => c2128 h _x11 h7 _x15 t h4 h5
  have h11 : ¬ p 0 1 := fun t => c1076 h _x3 t h7 h2 h5 h4
  have h12 : p 0 5 := Classical.byContradiction (fun t => c1617 h t h8 _x24 _x17 h10 h1)
  have h13 : p 4 7 := Classical.byContradiction (fun t => c1903 h _x6 h3 h9 h0 t _x24)
  have h14 : p 1 7 := Classical.byContradiction (fun t => c527 h h3 h11 t h0 h1 h10)
  exact c1234 h h12 _x3 _x9 h14 h13 h2
theorem c7776 (_x9 : p 1 3) (_x11 : p 1 5) (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 5 := Classical.byContradiction (fun t => c7763 h t _x11 _x24 _x8 _x17 _x6 _x15)
  have h2 : ¬ p 0 2 := fun t => c7762 h t _x11 _x24 _x8 _x17 _x6 _x15
  have h3 : ¬ p 3 5 := fun t => c7770 h t _x9 _x11 _x24 _x8 _x17 _x6 _x15
  have h4 : ¬ p 0 3 := fun t => c7775 h t _x9 _x11 _x24 _x8 _x17 _x6 _x15
  have h5 : p 2 7 := Classical.byContradiction (fun t => c1855 h _x6 h4 h3 h0 t _x17)
  have h6 : ¬ p 3 7 := fun t => c2238 h _x11 _x9 t h5 _x15 h1
  have h7 : ¬ p 5 6 := fun t => c7774 h h5 t _x9 _x11 _x24 _x8 _x17 _x6 _x15
  exact c1839 h h4 h2 _x17 h7 h0 h6
theorem c7777 (_x11 : p 1 5) (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 6 := Classical.byContradiction (fun t => c7755 h t _x24 _x15 _x6 _x8 _x17)
  have h2 : ¬ p 0 2 := fun t => c7762 h t _x11 _x24 _x8 _x17 _x6 _x15
  have h3 : ¬ p 1 3 := fun t => c7776 h t _x11 _x24 _x8 _x17 _x6 _x15
  have h4 : ¬ p 3 5 := fun t => c7670 h h3 _x15 t _x6
  have h5 : p 3 4 := Classical.byContradiction (fun t => c169 h _x6 h2 _x8 h3 t _x24)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c477 h _x6 t h4 h3 _x8 _x17)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c529 h t h2 _x8 h3 h4 h0)
  have h8 : p 5 6 := Classical.byContradiction (fun t => c409 h _x6 h2 _x8 h3 h4 t)
  have h9 : ¬ p 4 7 := fun t => c2022 h h7 h6 h8 h1 h5 t
  have h10 : p 2 5 := Classical.byContradiction (fun t => c1903 h _x6 h2 t h0 h9 _x24)
  have h11 : p 3 7 := Classical.byContradiction (fun t => c2295 h h3 _x8 _x17 _x24 h9 t)
  exact c1744 h h7 h6 h10 _x15 h5 h11
theorem c7778 (_x9 : ¬ p 1 3) (_x2 : ¬ p 0 2) (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c7777 h t _x24 _x8 _x17 _x6 _x15
  have h2 : p 4 7 := Classical.byContradiction (fun t => c2435 h h1 _x8 _x17 _x24 t h0)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1049 h t _x6 _x17 _x8 h1 h0)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c7755 h t _x24 _x15 _x6 _x8 _x17)
  have h5 : ¬ p 3 5 := fun t => c7670 h _x9 _x15 t _x6
  have h6 : p 3 4 := Classical.byContradiction (fun t => c169 h _x6 _x2 _x8 _x9 t _x24)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c477 h _x6 t h5 _x9 _x8 _x17)
  have h8 : p 5 6 := Classical.byContradiction (fun t => c409 h _x6 _x2 _x8 _x9 h5 t)
  exact c2022 h h3 h7 h8 h4 h6 h2
theorem c7779 (_x26 : p 5 6) (_x9 : p 1 3) (_x23 : p 4 5) (_x25 : p 4 7) (_x11 : ¬ p 1 5) (_x21 : p 3 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1049 h t _x6 _x17 _x8 _x11 h0)
  have h2 : ¬ p 1 7 := fun t => c2510 h t _x9 _x21 _x26 _x23 _x25
  have h3 : ¬ p 0 3 := fun t => c1982 h h1 t _x21 _x26 _x23 _x25
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1041 h _x6 t h0 h2 _x8 _x17)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c461 h _x6 h3 t _x11 _x8 _x17)
  have h6 : ¬ p 3 4 := fun t => c2022 h h1 h4 _x26 _x21 t _x25
  have h7 : ¬ p 1 4 := fun t => c1290 h h1 h4 h5 _x9 t _x25
  exact c221 h _x6 h3 h6 h7 _x8 _x17
theorem c7780 (_x2 : ¬ p 0 2) (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c7777 h t _x24 _x8 _x17 _x6 _x15
  have h2 : p 4 7 := Classical.byContradiction (fun t => c2435 h h1 _x8 _x17 _x24 t h0)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1049 h t _x6 _x17 _x8 h1 h0)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c7755 h t _x24 _x15 _x6 _x8 _x17)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c725 h _x6 _x2 _x8 h1 t _x24)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c7778 h t _x2 _x24 _x8 _x17 _x6 _x15)
  have h7 : ¬ p 5 6 := fun t => c7779 h t h6 h5 h2 h1 h4 _x8 _x17 _x6
  have h8 : p 1 7 := Classical.byContradiction (fun t => c1011 h _x6 _x2 _x8 t h0 h7)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c727 h t _x2 _x8 h1 h7 _x24)
  have h10 : ¬ p 3 5 := fun t => c1280 h h3 h9 h5 t h6 h8
  have h11 : ¬ p 2 3 := fun t => c356 h h3 h9 _x15 t h6 h8
  have h12 : p 0 3 := Classical.byContradiction (fun t => c461 h _x6 t h10 h1 _x8 _x17)
  have h13 : p 1 6 := Classical.byContradiction (fun t => c425 h _x6 _x2 h11 h10 h1 t)
  exact c1332 h h9 h12 h4 h13 h8 h2
theorem c7781 (_x26 : ¬ p 5 6) (_x9 : p 1 3) (_x2 : p 0 2) (_x25 : p 4 7) (_x11 : ¬ p 1 5) (_x21 : p 3 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1049 h t _x6 _x17 _x8 _x11 h0)
  have h3 : ¬ p 3 7 := fun t => c5619 h _x25 t _x9 _x26 _x2
  have h4 : p 2 3 := Classical.byContradiction (fun t => c453 h _x6 h1 t _x8 _x11 _x26)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c1411 h _x6 h1 h3 h0 _x11 t)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c657 h _x6 h1 h3 t _x8 _x17)
  exact c630 h h2 _x2 h4 _x21 h5 h6
theorem c7782 (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 6 := Classical.byContradiction (fun t => c7755 h t _x24 _x15 _x6 _x8 _x17)
  have h2 : ¬ p 1 5 := fun t => c7777 h t _x24 _x8 _x17 _x6 _x15
  have h3 : p 4 7 := Classical.byContradiction (fun t => c2435 h h2 _x8 _x17 _x24 t h0)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c7780 h t _x24 _x8 _x17 _x6 _x15)
  have h5 : ¬ p 0 3 := fun t => c5541 h t h4
  have h6 : p 3 5 := Classical.byContradiction (fun t => c461 h _x6 h5 t h2 _x8 _x17)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h6 _x6)
  have h8 : p 5 6 := Classical.byContradiction (fun t => c7781 h t h7 h4 h3 h2 h1 _x8 _x17 _x6)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c7739 h h1 _x24 t _x8 _x17 h8 _x6 _x15 h6)
  exact c7779 h h8 h7 h9 h3 h2 h1 _x8 _x17 _x6
theorem c7783 (_x25 : p 4 7) (_x20 : p 3 5) (_x26 : p 5 6) (_x9 : p 1 3) (_x2 : p 0 2) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : p 4 6 := Classical.byContradiction (fun t => c7782 h t _x8 _x15 _x6 _x17)
  have h3 : ¬ p 1 7 := fun t => c2502 h t _x9 _x20 _x26 h2 _x25
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1041 h _x6 t h0 h3 _x8 _x17)
  have h5 : p 3 7 := Classical.byContradiction (fun t => c657 h _x6 h1 t h3 _x8 _x17)
  exact c1654 h h4 _x2 _x15 _x25 h5 _x20
theorem c7784 (_x13 : ¬ p 1 7) (_x25 : ¬ p 4 7) (_x20 : p 3 5) (_x26 : p 5 6) (_x2 : p 0 2) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : p 4 6 := Classical.byContradiction (fun t => c7782 h t _x8 _x15 _x6 _x17)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1041 h _x6 t h0 _x13 _x8 _x17)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c657 h _x6 h1 t _x13 _x8 _x17)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c969 h _x6 t _x25 _x13 _x8 _x17)
  have h6 : ¬ p 3 6 := fun t => c1534 h h3 _x2 _x15 h2 t _x20
  have h7 : ¬ p 0 7 := fun t => c2006 h t h5 h2 _x26 _x20 h4
  exact c655 h h7 h1 h6 _x17 _x8 _x13
theorem c7785 (_x22 : p 3 7) (_x13 : p 1 7) (_x25 : ¬ p 4 7) (_x20 : p 3 5) (_x26 : p 5 6) (_x2 : p 0 2) (_x24 : p 4 6) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : ¬ p 2 7 := fun t => c2606 h t _x15 _x24 _x26 _x20 _x22
  have h2 : ¬ p 1 4 := fun t => c2534 h _x13 t _x24 _x26 _x20 _x22
  have h3 : p 3 4 := Classical.byContradiction (fun t => c1783 h _x6 h0 t _x25 h1 _x17)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c919 h _x6 t h2 _x25 h1 _x17)
  exact c284 h _x2 h4 _x13 _x22 h3 _x15
theorem c7786 (_x20 : p 3 5) (_x26 : p 5 6) (_x9 : p 1 3) (_x2 : p 0 2) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : p 4 6 := Classical.byContradiction (fun t => c7782 h t _x8 _x15 _x6 _x17)
  have h3 : ¬ p 4 7 := fun t => c7783 h t _x20 _x26 _x9 _x2 _x8 _x17 _x6 _x15
  have h4 : p 1 7 := Classical.byContradiction (fun t => c7784 h t h3 _x20 _x26 _x2 _x8 _x17 _x6 _x15)
  have h5 : ¬ p 3 7 := fun t => c7785 h t h4 h3 _x20 _x26 _x2 h2 _x17 _x6 _x15
  have h6 : p 2 5 := Classical.byContradiction (fun t => c1867 h _x6 h1 h5 h0 t _x17)
  have h7 : ¬ p 1 6 := fun t => c2110 h t _x9 _x20 h6 _x15 h2
  have h8 : p 2 7 := Classical.byContradiction (fun t => c659 h _x6 h1 h5 t _x8 h7)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c1411 h _x6 h1 h5 h0 t h7)
  exact c2480 h h4 h9 _x26 h2 _x15 h8
theorem c7787 (_x26 : p 5 6) (_x9 : p 1 3) (_x2 : p 0 2) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : p 4 6 := Classical.byContradiction (fun t => c7782 h t _x8 _x15 _x6 _x17)
  have h3 : ¬ p 3 5 := fun t => c7786 h t _x26 _x9 _x2 _x8 _x17 _x6 _x15
  have h4 : p 1 5 := Classical.byContradiction (fun t => c461 h _x6 h1 h3 t _x8 _x17)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c1855 h _x6 h1 h3 h0 t _x17)
  have h6 : ¬ p 2 3 := fun t => c2092 h h4 _x9 t _x15 h2 _x26
  have h7 : ¬ p 0 1 := fun t => c708 h _x2 t h4 _x26 h2 _x15
  have h8 : ¬ p 1 7 := fun t => c2480 h t h4 _x26 h2 _x15 h5
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1885 h t _x6 _x17 h6 h3 h0)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c1389 h _x6 h7 h8 h0 h3 t)
  have h11 : p 3 7 := Classical.byContradiction (fun t => c621 h _x6 h7 h8 t h6 _x17)
  exact c1758 h h9 _x2 _x15 h2 h10 h11
theorem c7788 (_x22 : p 3 7) (_x13 : p 1 7) (_x21 : ¬ p 3 6) (_x1 : p 0 1) (_x18 : p 2 7) (_x11 : p 1 5) (_x9 : p 1 3) (_x2 : p 0 2) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 5 := fun t => c562 h t _x2 _x18 _x22 _x9 _x11
  have h2 : ¬ p 4 7 := fun t => c264 h _x2 _x1 _x9 _x22 t _x15
  have h3 : ¬ p 3 4 := fun t => c284 h _x2 _x1 _x13 _x22 t _x15
  exact c2027 h _x6 h1 h0 h2 h3 _x21
theorem c7789 (_x25 : ¬ p 4 7) (_x13 : p 1 7) (_x21 : ¬ p 3 6) (_x18 : p 2 7) (_x26 : ¬ p 5 6) (_x9 : p 1 3) (_x2 : p 0 2) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : p 3 4 := Classical.byContradiction (fun t => c1971 h _x6 h1 t _x25 h0 _x26)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c1983 h t h1 _x21 _x26 h0 _x25)
  exact c318 h h3 _x2 _x18 _x13 _x9 h2
theorem c7790 (_x20 : ¬ p 3 5) (_x9 : p 1 3) (_x2 : p 0 2) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c7787 h t _x9 _x2 _x8 _x17 _x6 _x15
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : p 4 6 := Classical.byContradiction (fun t => c7782 h t _x8 _x15 _x6 _x17)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c461 h _x6 h2 _x20 t _x8 _x17)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c1855 h _x6 h2 _x20 h0 t _x17)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c371 h h2 t _x8 _x17 h1 _x20)
  have h7 : ¬ p 3 6 := fun t => c144 h _x2 h6 _x9 t h3 _x15
  have h8 : p 1 7 := Classical.byContradiction (fun t => c2361 h t _x8 _x17 h7 _x20 h0)
  have h9 : ¬ p 3 7 := fun t => c7788 h t h8 h7 h6 h5 h4 _x9 _x2 _x6 _x15
  have h10 : p 2 5 := Classical.byContradiction (fun t => c1867 h _x6 h2 h9 h0 t _x17)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c7789 h t h8 h7 h5 h1 _x9 _x2 _x6)
  have h12 : ¬ p 4 5 := fun t => c824 h _x2 h6 h4 t h11 h5
  have h13 : ¬ p 0 4 := fun t => c820 h t h6 h4 h10 h5 h11
  exact c1999 h _x6 h13 h12 h0 h9 h7
theorem c7791 (_x25 : p 4 7) (_x13 : p 1 7) (_x20 : p 3 5) (_x26 : ¬ p 5 6) (_x9 : p 1 3) (_x2 : p 0 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : ¬ p 3 7 := fun t => c5619 h _x25 t _x9 _x26 _x2
  have h3 : ¬ p 2 5 := fun t => c2230 h _x13 _x9 _x20 t _x15 _x25
  exact c1867 h _x6 h1 h2 h0 h3 _x17
theorem c7792 (_x13 : p 1 7) (_x9 : p 1 3) (_x2 : p 0 2) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 5 := Classical.byContradiction (fun t => c7790 h t _x9 _x2 _x8 _x17 _x6 _x15)
  have h2 : ¬ p 5 6 := fun t => c7787 h t _x9 _x2 _x8 _x17 _x6 _x15
  have h3 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h4 : ¬ p 4 7 := fun t => c7791 h t _x13 h1 h2 _x9 _x2 _x17 _x6 _x15
  have h5 : p 3 4 := Classical.byContradiction (fun t => c1971 h _x6 h3 t h4 h0 h2)
  have h6 : ¬ p 0 7 := fun t => c314 h t _x2 _x15 h5 _x9 _x13
  have h7 : p 1 5 := Classical.byContradiction (fun t => c1049 h h6 _x6 _x17 _x8 t h0)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c985 h h6 t _x8 _x17 h2 h0)
  exact c44 h _x2 h8 h7 h1 h5 _x15
theorem c7793 (_x9 : p 1 3) (_x2 : p 0 2) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : ¬ p 5 6 := fun t => c7787 h t _x9 _x2 _x8 _x17 _x6 _x15
  have h3 : p 3 5 := Classical.byContradiction (fun t => c7790 h t _x9 _x2 _x8 _x17 _x6 _x15)
  have h4 : ¬ p 1 7 := fun t => c7792 h t _x9 _x2 _x8 _x17 _x6 _x15
  have h5 : p 0 5 := Classical.byContradiction (fun t => c1041 h _x6 t h0 h4 _x8 _x17)
  have h6 : p 3 7 := Classical.byContradiction (fun t => c657 h _x6 h1 t h4 _x8 _x17)
  have h7 : ¬ p 1 4 := fun t => c70 h h5 _x2 _x15 t _x9 h3
  have h8 : ¬ p 4 7 := fun t => c5619 h t h6 _x9 h2 _x2
  exact c2439 h h7 _x8 _x17 h2 h0 h8
theorem c7794 (_x2 : p 0 2) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c7782 h t _x8 _x15 _x6 _x17)
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : ¬ p 1 3 := fun t => c7793 h t _x2 _x8 _x17 _x6 _x15
  have h4 : ¬ p 3 5 := fun t => c7670 h h3 _x15 t _x6
  have h5 : p 0 5 := Classical.byContradiction (fun t => c477 h _x6 t h4 h3 _x8 _x17)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c461 h _x6 h2 h4 t _x8 _x17)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c1855 h _x6 h2 h4 h0 t _x17)
  have h8 : ¬ p 1 6 := fun t => c740 h h5 _x2 _x15 h1 t h6
  have h9 : p 2 5 := Classical.byContradiction (fun t => c463 h _x6 h2 h4 t _x8 h8)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c1399 h _x6 h2 h4 h0 t h8)
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1429 h t _x6 h8 h3 h4 h0)
  have h12 : ¬ p 1 4 := fun t => c908 h h11 h5 h9 _x15 t h10
  have h13 : ¬ p 5 6 := fun t => c2480 h h10 h6 t h1 _x15 h7
  have h14 : ¬ p 4 7 := fun t => c860 h h5 _x2 _x15 t h10 h6
  exact c2439 h h12 _x8 _x17 h13 h0 h14
theorem c7795 (_x13 : p 1 7) (_x1 : p 0 1) (_x21 : p 3 6) (_x3 : p 0 3) (_x12 : p 1 6) (_x18 : ¬ p 2 7) (_x26 : p 5 6) (_x7 : p 0 7) (_x5 : p 0 5) (_x20 : ¬ p 3 5) (_x24 : p 4 6) (_x8 : ¬ p 1 2) : False := by
  have h0 : ¬ p 1 5 := fun t => c1406 h _x7 _x3 _x21 _x26 t _x13
  have h1 : ¬ p 4 7 := fun t => c1460 h _x5 _x1 _x13 t _x24 _x26
  have h2 : ¬ p 3 4 := fun t => c1326 h _x7 _x3 t _x24 _x12 _x13
  exact c2201 h h0 _x8 _x18 h1 h2 _x20
theorem c7796 (_x25 : ¬ p 4 7) (_x13 : ¬ p 1 7) (_x14 : ¬ p 2 3) (_x16 : ¬ p 2 5) (_x3 : p 0 3) (_x12 : p 1 6) (_x26 : p 5 6) (_x5 : p 0 5) (_x20 : ¬ p 3 5) (_x8 : ¬ p 1 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2185 h _x13 _x8 _x16 _x20 t _x25)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c2167 h t _x8 _x14 _x20 h0 _x25)
  exact c1120 h _x5 _x3 h1 h2 _x12 _x26
theorem c7797 (_x9 : ¬ p 1 3) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c7794 h t _x8 _x17 _x6 _x15
  have h2 : p 4 6 := Classical.byContradiction (fun t => c7782 h t _x8 _x15 _x6 _x17)
  have h3 : ¬ p 3 5 := fun t => c7670 h _x9 _x15 t _x6
  have h4 : p 0 5 := Classical.byContradiction (fun t => c477 h _x6 t h3 _x9 _x8 _x17)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c529 h t h1 _x8 _x9 h3 h0)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c409 h _x6 h1 _x8 _x9 h3 t)
  have h7 : ¬ p 2 7 := fun t => c1952 h h5 h4 h6 h2 _x15 t
  have h8 : p 1 6 := Classical.byContradiction (fun t => c2383 h t _x9 h3 h0 h7 _x17)
  have h9 : p 0 3 := Classical.byContradiction (fun t => c1855 h _x6 t h3 h0 h7 _x17)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c1845 h _x6 h1 h7 h0 h3 t)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c499 h h1 t _x9 h3 h0 h7)
  have h12 : ¬ p 2 5 := fun t => c714 h h4 h11 h8 h2 _x15 t
  have h13 : ¬ p 2 3 := fun t => c1564 h h4 h9 t _x15 h2 h6
  have h14 : ¬ p 1 7 := fun t => c7795 h t h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 _x8
  have h15 : p 4 7 := Classical.byContradiction (fun t => c7796 h t h14 h13 h12 h9 h8 h6 h4 h3 _x8)
  have h16 : ¬ p 1 5 := fun t => c1446 h h5 h11 t h6 h2 h15
  have h17 : ¬ p 4 5 := fun t => c1982 h h5 h9 h10 h6 t h15
  have h18 : ¬ p 3 4 := fun t => c1306 h h5 h11 h8 h10 t h15
  exact c2279 h h14 h16 h17 h18 h13 h7
theorem c7798 (_x13 : ¬ p 1 7) (_x3 : p 0 3) (_x20 : ¬ p 3 5) (_x26 : p 5 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c7797 h t _x8 _x17 _x6 _x15)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c7782 h t _x8 _x15 _x6 _x17)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1041 h _x6 t h0 _x13 _x8 _x17)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c2361 h _x13 _x8 _x17 t _x20 h0)
  have h5 : ¬ p 2 3 := fun t => c1564 h h3 _x3 t _x15 h2 _x26
  have h6 : ¬ p 2 5 := fun t => c1594 h h3 _x3 h4 h2 _x15 t
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1885 h t _x6 _x17 h5 _x20 h0)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c2413 h _x13 t _x17 h5 _x20 h0)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c7796 h t _x13 h5 h6 _x3 h8 _x26 h3 _x20 _x8)
  exact c1322 h h7 _x3 h1 h8 h2 h9
theorem c7799 (_x5 : p 0 5) (_x25 : p 4 7) (_x13 : p 1 7) (_x3 : p 0 3) (_x20 : ¬ p 3 5) (_x26 : p 5 6) (_x9 : p 1 3) (_x2 : ¬ p 0 2) (_x24 : p 4 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 2 3 := fun t => c1564 h _x5 _x3 t _x15 _x24 _x26
  have h1 : ¬ p 1 4 := fun t => c1108 h _x5 _x3 _x9 t _x24 _x26
  have h2 : ¬ p 0 1 := fun t => c1460 h _x5 t _x13 _x25 _x24 _x26
  have h3 : ¬ p 4 5 := fun t => c1234 h _x5 _x3 _x9 _x13 _x25 t
  exact c35 h _x2 h2 h1 h3 _x20 h0
theorem c7800 (_x14 : ¬ p 2 3) (_x5 : ¬ p 0 5) (_x25 : p 4 7) (_x3 : p 0 3) (_x20 : ¬ p 3 5) (_x9 : p 1 3) (_x24 : p 4 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1885 h t _x6 _x17 _x14 _x20 h0)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c479 h _x6 _x5 _x20 _x14 _x8 t)
  exact c1322 h h1 _x3 _x9 h2 _x24 _x25
theorem c7801 (_x25 : p 4 7) (_x3 : p 0 3) (_x20 : ¬ p 3 5) (_x26 : p 5 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 7 := Classical.byContradiction (fun t => c7798 h t _x3 _x20 _x26 _x8 _x17 _x6 _x15)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7797 h t _x8 _x17 _x6 _x15)
  have h3 : ¬ p 0 2 := fun t => c7794 h t _x8 _x17 _x6 _x15
  have h4 : p 4 6 := Classical.byContradiction (fun t => c7782 h t _x8 _x15 _x6 _x17)
  have h5 : ¬ p 0 5 := fun t => c7799 h t _x25 h1 _x3 _x20 _x26 h2 h3 h4 _x15
  have h6 : p 2 3 := Classical.byContradiction (fun t => c7800 h t h5 _x25 _x3 _x20 h2 h4 _x8 _x17 _x6)
  have h7 : ¬ p 1 5 := fun t => c2092 h t h2 h6 _x15 h4 _x26
  have h8 : ¬ p 0 1 := fun t => c286 h _x3 t h1 _x25 _x15 h6
  have h9 : p 3 6 := Classical.byContradiction (fun t => c413 h _x6 h3 _x8 h7 _x20 t)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c991 h _x6 h8 h7 h0 t _x17)
  exact c2318 h h1 h2 h9 h4 _x15 h10
theorem c7802 (_x14 : p 2 3) (_x10 : p 1 4) (_x13 : p 1 7) (_x3 : p 0 3) (_x26 : p 5 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c7797 h t _x8 _x17 _x6 _x15)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c7782 h t _x8 _x15 _x6 _x17)
  have h3 : ¬ p 1 5 := fun t => c2092 h t h1 _x14 _x15 h2 _x26
  have h4 : ¬ p 0 7 := fun t => c338 h t _x3 _x14 _x15 _x10 _x13
  exact c1049 h h4 _x6 _x17 _x8 h3 h0
theorem c7803 (_x5 : ¬ p 0 5) (_x3 : p 0 3) (_x20 : ¬ p 3 5) (_x26 : p 5 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c7801 h t _x3 _x20 _x26 _x8 _x17 _x6 _x15
  have h2 : p 1 7 := Classical.byContradiction (fun t => c7798 h t _x3 _x20 _x26 _x8 _x17 _x6 _x15)
  have h3 : ¬ p 0 2 := fun t => c7794 h t _x8 _x17 _x6 _x15
  have h4 : p 4 6 := Classical.byContradiction (fun t => c7782 h t _x8 _x15 _x6 _x17)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c843 h _x5 h3 _x8 t h1 h0)
  have h6 : ¬ p 2 3 := fun t => c7802 h t h5 h2 _x3 _x26 _x8 _x17 _x6 _x15
  have h7 : p 3 7 := Classical.byContradiction (fun t => c1883 h _x6 _x5 h0 t h6 _x17)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c479 h _x6 _x5 _x20 h6 _x8 t)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c1639 h t h3 h6 _x20 h0 h1)
  exact c1338 h h9 _x3 h7 h2 h8 h4
theorem c7804 (_x3 : p 0 3) (_x20 : ¬ p 3 5) (_x26 : p 5 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c7797 h t _x8 _x17 _x6 _x15)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c7782 h t _x8 _x15 _x6 _x17)
  have h3 : ¬ p 4 7 := fun t => c7801 h t _x3 _x20 _x26 _x8 _x17 _x6 _x15
  have h4 : p 0 5 := Classical.byContradiction (fun t => c7803 h t _x3 _x20 _x26 _x8 _x17 _x6 _x15)
  have h5 : ¬ p 2 3 := fun t => c1564 h h4 _x3 t _x15 h2 _x26
  have h6 : ¬ p 1 4 := fun t => c1108 h h4 _x3 h1 t h2 _x26
  exact c2167 h h6 _x8 h5 _x20 h0 h3
theorem c7805 (_x20 : ¬ p 3 5) (_x26 : p 5 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c7794 h t _x8 _x17 _x6 _x15
  have h2 : p 4 6 := Classical.byContradiction (fun t => c7782 h t _x8 _x15 _x6 _x17)
  have h3 : ¬ p 0 3 := fun t => c7804 h t _x20 _x26 _x8 _x17 _x6 _x15
  have h4 : p 1 5 := Classical.byContradiction (fun t => c461 h _x6 h3 _x20 t _x8 _x17)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c539 h h3 h1 _x8 t h0 _x20)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c1855 h _x6 h3 _x20 h0 t _x17)
  exact c2480 h h5 h4 _x26 h2 _x15 h6
theorem c7806 (_x11 : p 1 5) (_x13 : p 1 7) (_x3 : ¬ p 0 3) (_x26 : p 5 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 5 := Classical.byContradiction (fun t => c7805 h t _x26 _x8 _x17 _x6 _x15)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7797 h t _x8 _x17 _x6 _x15)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c7782 h t _x8 _x15 _x6 _x17)
  have h4 : ¬ p 4 7 := fun t => c2502 h _x13 h2 h1 _x26 h3 t
  have h5 : ¬ p 2 7 := fun t => c2480 h _x13 _x11 _x26 h3 _x15 t
  have h6 : p 3 4 := Classical.byContradiction (fun t => c1783 h _x6 _x3 t h4 h5 _x17)
  have h7 : ¬ p 3 7 := fun t => c2552 h _x13 _x11 _x26 h3 h6 t
  have h8 : p 2 5 := Classical.byContradiction (fun t => c1867 h _x6 _x3 h7 h0 t _x17)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c659 h _x6 _x3 h7 h5 _x8 t)
  exact c2110 h h9 h2 h1 h8 _x15 h3
theorem c7807 (_x13 : p 1 7) (_x3 : ¬ p 0 3) (_x26 : p 5 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 5 := Classical.byContradiction (fun t => c7805 h t _x26 _x8 _x17 _x6 _x15)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7797 h t _x8 _x17 _x6 _x15)
  have h3 : ¬ p 0 2 := fun t => c7794 h t _x8 _x17 _x6 _x15
  have h4 : p 4 6 := Classical.byContradiction (fun t => c7782 h t _x8 _x15 _x6 _x17)
  have h5 : ¬ p 4 7 := fun t => c2502 h _x13 h2 h1 _x26 h4 t
  have h6 : ¬ p 1 5 := fun t => c7806 h t _x13 _x3 _x26 _x8 _x17 _x6 _x15
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1049 h t _x6 _x17 _x8 h6 h0)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c847 h t h3 _x8 h6 h0 h5)
  have h9 : p 3 7 := Classical.byContradiction (fun t => c535 h _x3 h3 _x8 h6 h0 t)
  exact c2006 h h7 h8 h4 _x26 h1 h9
theorem c7808 (_x11 : ¬ p 1 5) (_x18 : ¬ p 2 7) (_x22 : p 3 7) (_x5 : p 0 5) (_x26 : p 5 6) (_x9 : p 1 3) (_x2 : ¬ p 0 2) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1049 h t _x6 _x17 _x8 _x11 h0)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c1027 h _x6 _x2 _x18 h0 _x11 t)
  exact c1422 h h1 _x5 _x26 h2 _x9 _x22
theorem c7809 (_x3 : ¬ p 0 3) (_x26 : p 5 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 5 := Classical.byContradiction (fun t => c7805 h t _x26 _x8 _x17 _x6 _x15)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7797 h t _x8 _x17 _x6 _x15)
  have h3 : ¬ p 0 2 := fun t => c7794 h t _x8 _x17 _x6 _x15
  have h4 : p 4 6 := Classical.byContradiction (fun t => c7782 h t _x8 _x15 _x6 _x17)
  have h5 : ¬ p 1 7 := fun t => c7807 h t _x3 _x26 _x8 _x17 _x6 _x15
  have h6 : p 0 5 := Classical.byContradiction (fun t => c1041 h _x6 t h0 h5 _x8 _x17)
  have h7 : p 3 7 := Classical.byContradiction (fun t => c657 h _x6 _x3 t h5 _x8 _x17)
  have h8 : ¬ p 2 7 := fun t => c2606 h t _x15 h4 _x26 h1 h7
  have h9 : p 1 5 := Classical.byContradiction (fun t => c7808 h t h8 h7 h6 _x26 h2 h3 _x8 _x17 _x6)
  have h10 : ¬ p 4 7 := fun t => c2516 h h9 h2 h7 t h4 _x26
  have h11 : p 0 7 := Classical.byContradiction (fun t => c7716 h h9 _x26 _x6 h7 h10 t h3 _x15 h1)
  have h12 : p 3 4 := Classical.byContradiction (fun t => c299 h _x3 h3 _x8 h5 h10 t)
  exact c2024 h h11 h6 _x26 h4 h12 h7
theorem c7810 (_x11 : p 1 5) (_x13 : ¬ p 1 7) (_x26 : p 5 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c7782 h t _x8 _x15 _x6 _x17)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7797 h t _x8 _x17 _x6 _x15)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c7809 h t _x26 _x8 _x17 _x6 _x15)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1041 h _x6 t h0 _x13 _x8 _x17)
  have h5 : ¬ p 1 4 := fun t => c1108 h h4 h3 h2 t h1 _x26
  have h6 : p 3 5 := Classical.byContradiction (fun t => c7805 h t _x26 _x8 _x17 _x6 _x15)
  have h7 : ¬ p 0 2 := fun t => c7794 h t _x8 _x17 _x6 _x15
  have h8 : ¬ p 0 4 := fun t => c1112 h t h3 h2 _x11 _x26 h1
  have h9 : p 4 5 := Classical.byContradiction (fun t => c851 h h8 h7 _x8 _x13 h0 t)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c959 h _x6 h8 h5 _x13 t _x17)
  exact c7768 h h10 _x26 h3 h6 h2 h9 h7 _x11 _x8 _x17 _x6 _x15
theorem c7811 (_x13 : ¬ p 1 7) (_x26 : p 5 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c7809 h t _x26 _x8 _x17 _x6 _x15)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c7805 h t _x26 _x8 _x17 _x6 _x15)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c7797 h t _x8 _x17 _x6 _x15)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c7782 h t _x8 _x15 _x6 _x17)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c1041 h _x6 t h0 _x13 _x8 _x17)
  have h6 : ¬ p 1 4 := fun t => c1108 h h5 h1 h3 t h4 _x26
  have h7 : ¬ p 1 5 := fun t => c7810 h t _x13 _x26 _x8 _x17 _x6 _x15
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1049 h t _x6 _x17 _x8 h7 h0)
  have h9 : ¬ p 4 7 := fun t => c1974 h h8 h1 h2 _x26 h4 t
  have h10 : ¬ p 2 7 := fun t => c1952 h h8 h5 _x26 h4 _x15 t
  have h11 : p 0 4 := Classical.byContradiction (fun t => c969 h _x6 t h9 _x13 _x8 _x17)
  have h12 : p 0 1 := Classical.byContradiction (fun t => c919 h _x6 t h6 h9 h10 _x17)
  exact c1064 h h11 h12 h3 h2 _x26 h4
theorem c7812 (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 5 := Classical.byContradiction (fun t => c7805 h t _x26 _x8 _x17 _x6 _x15)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7797 h t _x8 _x17 _x6 _x15)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c7782 h t _x8 _x15 _x6 _x17)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c7811 h t _x26 _x8 _x17 _x6 _x15)
  have h5 : ¬ p 4 7 := fun t => c2502 h h4 h2 h1 _x26 h3 t
  have h6 : p 0 3 := Classical.byContradiction (fun t => c7809 h t _x26 _x8 _x17 _x6 _x15)
  have h7 : ¬ p 0 2 := fun t => c7794 h t _x8 _x17 _x6 _x15
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1049 h t _x6 _x17 _x8 _x11 h0)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c847 h t h7 _x8 _x11 h0 h5)
  have h10 : ¬ p 1 6 := fun t => c1398 h h8 h6 h1 _x26 t h4
  have h11 : ¬ p 0 1 := fun t => c1064 h h9 t h2 h1 _x26 h3
  have h12 : ¬ p 3 6 := fun t => c1352 h h8 h9 h3 t h2 h4
  have h13 : ¬ p 3 7 := fun t => c2006 h h8 h9 h3 _x26 h1 t
  have h14 : ¬ p 2 7 := fun t => c332 h h9 h6 h2 h4 t _x15
  exact c615 h h7 h11 h10 h12 h13 h14
theorem c7813 (_x26 : p 5 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c7797 h t _x8 _x17 _x6 _x15)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c7782 h t _x8 _x15 _x6 _x17)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c7805 h t _x26 _x8 _x17 _x6 _x15)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c7809 h t _x26 _x8 _x17 _x6 _x15)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c7811 h t _x26 _x8 _x17 _x6 _x15)
  have h6 : ¬ p 4 7 := fun t => c2502 h h5 h1 h3 _x26 h2 t
  have h7 : p 1 5 := Classical.byContradiction (fun t => c7812 h t _x26 _x8 _x17 _x6 _x15)
  have h8 : ¬ p 2 3 := fun t => c2092 h h7 h1 t _x15 h2 _x26
  have h9 : ¬ p 0 4 := fun t => c1112 h t h4 h1 h7 _x26 h2
  have h10 : ¬ p 2 7 := fun t => c2480 h h5 h7 _x26 h2 _x15 t
  have h11 : p 4 5 := Classical.byContradiction (fun t => c1927 h _x6 h9 t h0 h10 _x17)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c1809 h _x6 h9 h6 h10 h8 t)
  have h13 : p 3 7 := Classical.byContradiction (fun t => c1811 h _x6 h9 h6 t h8 _x17)
  exact c2546 h h5 h7 h11 h2 h12 h13
theorem c7814 (_x4 : ¬ p 0 4) (_x1 : p 0 1) (_x18 : ¬ p 2 7) (_x3 : p 0 3) (_x20 : p 3 5) (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x2 : ¬ p 0 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 5 := Classical.byContradiction (fun t => c1927 h _x6 _x4 t h0 _x18 _x17)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c1911 h _x4 _x2 _x17 _x26 h0 t)
  exact c1220 h _x3 _x1 _x13 h2 h1 _x20
theorem c7815 (_x18 : ¬ p 2 7) (_x11 : p 1 5) (_x3 : p 0 3) (_x20 : p 3 5) (_x26 : ¬ p 5 6) (_x9 : p 1 3) (_x2 : ¬ p 0 2) (_x24 : p 4 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 7 := Classical.byContradiction (fun t => c1011 h _x6 _x2 _x8 t h0 _x26)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c987 h _x6 t _x8 _x18 h0 _x26)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c7814 h t h2 _x18 _x3 _x20 h1 _x26 _x2 _x17 _x6)
  have h4 : ¬ p 1 6 := fun t => c1128 h h3 _x3 _x20 _x11 t _x24
  have h5 : ¬ p 4 7 := fun t => c1248 h h3 _x3 _x20 _x11 h1 t
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1009 h t _x2 _x8 h4 _x26 h0)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c2441 h h4 _x8 _x18 h5 t _x26)
  exact c1280 h h6 h3 h7 _x20 _x9 h1
theorem c7816 (_x11 : p 1 5) (_x3 : p 0 3) (_x20 : p 3 5) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c7794 h t _x8 _x17 _x6 _x15
  have h2 : ¬ p 5 6 := fun t => c7813 h t _x8 _x17 _x6 _x15
  have h3 : p 1 7 := Classical.byContradiction (fun t => c1011 h _x6 h1 _x8 t h0 h2)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c7797 h t _x8 _x17 _x6 _x15)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c7782 h t _x8 _x15 _x6 _x17)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c7815 h t _x11 _x3 _x20 h2 h4 h1 h5 _x8 _x17 _x6)
  have h7 : ¬ p 4 5 := fun t => c2234 h h3 h4 _x20 t _x15 h6
  have h8 : ¬ p 3 4 := fun t => c2276 h h3 _x11 _x20 t _x15 h6
  have h9 : ¬ p 3 6 := fun t => c2318 h h3 h4 t h5 _x15 h6
  have h10 : p 1 4 := Classical.byContradiction (fun t => c721 h _x6 h1 _x8 t h7 h2)
  have h11 : p 0 5 := Classical.byContradiction (fun t => c1549 h t h1 _x17 h9 h8 h7)
  have h12 : p 0 7 := Classical.byContradiction (fun t => c2029 h t _x6 h9 h8 h7 h0)
  exact c904 h h12 h11 _x11 h10 _x15 h6
theorem c7817 (_x18 : p 2 7) (_x7 : p 0 7) (_x3 : p 0 3) (_x20 : p 3 5) (_x26 : ¬ p 5 6) (_x9 : p 1 3) (_x2 : ¬ p 0 2) (_x8 : ¬ p 1 2) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 7 := Classical.byContradiction (fun t => c1011 h _x6 _x2 _x8 t h0 _x26)
  have h2 : ¬ p 4 5 := fun t => c2234 h h1 _x9 _x20 t _x15 _x18
  have h3 : ¬ p 1 4 := fun t => c330 h _x7 _x3 _x9 t _x15 _x18
  exact c721 h _x6 _x2 _x8 h3 h2 _x26
theorem c7818 (_x3 : p 0 3) (_x20 : p 3 5) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c7813 h t _x8 _x17 _x6 _x15
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7797 h t _x8 _x17 _x6 _x15)
  have h3 : ¬ p 0 2 := fun t => c7794 h t _x8 _x17 _x6 _x15
  have h4 : p 4 6 := Classical.byContradiction (fun t => c7782 h t _x8 _x15 _x6 _x17)
  have h5 : ¬ p 1 5 := fun t => c7816 h t _x3 _x20 _x8 _x17 _x6 _x15
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1049 h t _x6 _x17 _x8 h5 h0)
  have h7 : ¬ p 2 7 := fun t => c7817 h t h6 _x3 _x20 h1 h2 h3 _x8 _x6 _x15
  have h8 : p 0 1 := Classical.byContradiction (fun t => c987 h _x6 t _x8 h7 h0 h1)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c1027 h _x6 h3 h7 h0 h5 t)
  have h10 : ¬ p 4 7 := fun t => c1322 h h6 _x3 h2 h9 h4 t
  have h11 : ¬ p 4 5 := fun t => c1100 h _x3 h8 h9 h4 t _x20
  exact c1913 h _x6 h3 h7 h10 h11 h1
theorem c7819 (_x18 : ¬ p 2 7) (_x20 : p 3 5) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c7813 h t _x8 _x17 _x6 _x15
  have h2 : ¬ p 0 2 := fun t => c7794 h t _x8 _x17 _x6 _x15
  have h3 : ¬ p 0 3 := fun t => c7818 h t _x20 _x8 _x17 _x6 _x15
  have h4 : p 3 7 := Classical.byContradiction (fun t => c1839 h h3 h2 _x17 h1 h0 t)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1011 h _x6 h2 _x8 t h0 h1)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c7797 h t _x8 _x17 _x6 _x15)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c7782 h t _x8 _x15 _x6 _x17)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1847 h h3 h2 _x18 h0 h1 t)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c1851 h _x6 h3 t _x18 h0 h1)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c987 h _x6 t _x8 _x18 h0 h1)
  have h11 : ¬ p 0 4 := fun t => c1316 h t h10 h5 h4 h8 h7
  have h12 : ¬ p 1 6 := fun t => c2350 h h5 t h7 _x15 h9 h4
  have h13 : p 4 5 := Classical.byContradiction (fun t => c1927 h _x6 h11 t h0 _x18 _x17)
  have h14 : p 1 5 := Classical.byContradiction (fun t => c1027 h _x6 h2 _x18 h0 t h12)
  exact c7764 h h1 h3 _x20 h6 h13 h2 h14 _x8 _x17 _x6 _x15
theorem c7820 (_x20 : p 3 5) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c7794 h t _x8 _x17 _x6 _x15
  have h2 : ¬ p 5 6 := fun t => c7813 h t _x8 _x17 _x6 _x15
  have h3 : p 1 7 := Classical.byContradiction (fun t => c1011 h _x6 h1 _x8 t h0 h2)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c7797 h t _x8 _x17 _x6 _x15)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c7782 h t _x8 _x15 _x6 _x17)
  have h6 : ¬ p 0 3 := fun t => c7818 h t _x20 _x8 _x17 _x6 _x15
  have h7 : p 3 7 := Classical.byContradiction (fun t => c1839 h h6 h1 _x17 h2 h0 t)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c7819 h t _x20 _x8 _x17 _x6 _x15)
  have h9 : ¬ p 4 5 := fun t => c2234 h h3 h4 _x20 t _x15 h8
  have h10 : ¬ p 3 6 := fun t => c2318 h h3 h4 t h5 _x15 h8
  have h11 : ¬ p 1 6 := fun t => c2320 h t h4 h7 h8 _x15 h5
  have h12 : p 1 4 := Classical.byContradiction (fun t => c721 h _x6 h1 _x8 t h9 h2)
  have h13 : p 1 5 := Classical.byContradiction (fun t => c415 h h6 h1 _x8 t h2 h10)
  have h14 : p 0 7 := Classical.byContradiction (fun t => c1009 h t h1 _x8 h11 h2 h0)
  have h15 : p 0 4 := Classical.byContradiction (fun t => c731 h t h1 _x8 h11 h2 h9)
  exact c1266 h h14 h15 h12 h13 _x20 h7
theorem c7821 (_x3 : ¬ p 0 3) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 5 := fun t => c7820 h t _x8 _x17 _x6 _x15
  have h2 : ¬ p 5 6 := fun t => c7813 h t _x8 _x17 _x6 _x15
  have h3 : p 1 3 := Classical.byContradiction (fun t => c7797 h t _x8 _x17 _x6 _x15)
  have h4 : ¬ p 0 2 := fun t => c7794 h t _x8 _x17 _x6 _x15
  have h5 : p 4 6 := Classical.byContradiction (fun t => c7782 h t _x8 _x15 _x6 _x17)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c1855 h _x6 _x3 h1 h0 t _x17)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c419 h _x3 h4 _x8 t h2 h1)
  have h8 : p 3 7 := Classical.byContradiction (fun t => c1839 h _x3 h4 _x17 h2 h0 t)
  exact c2320 h h7 h3 h8 h6 _x15 h5
theorem c7822 (_x18 : p 2 7) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c7821 h t _x8 _x17 _x6 _x15)
  have h2 : ¬ p 3 5 := fun t => c7820 h t _x8 _x17 _x6 _x15
  have h3 : ¬ p 0 2 := fun t => c7794 h t _x8 _x17 _x6 _x15
  have h4 : ¬ p 5 6 := fun t => c7813 h t _x8 _x17 _x6 _x15
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1011 h _x6 h3 _x8 t h0 h4)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c7797 h t _x8 _x17 _x6 _x15)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c7782 h t _x8 _x15 _x6 _x17)
  have h8 : ¬ p 0 4 := fun t => c332 h t h1 h6 h5 _x18 _x15
  have h9 : ¬ p 3 6 := fun t => c2318 h h5 h6 t h7 _x15 _x18
  have h10 : p 4 5 := Classical.byContradiction (fun t => c1551 h h8 h3 _x17 h9 h2 t)
  have h11 : p 3 4 := Classical.byContradiction (fun t => c1557 h h8 h3 _x17 h4 h2 t)
  have h12 : p 0 7 := Classical.byContradiction (fun t => c1833 h t h3 _x17 h9 h2 h0)
  have h13 : p 1 5 := Classical.byContradiction (fun t => c413 h _x6 h3 _x8 t h2 h9)
  exact c1242 h h12 h1 h11 h10 h13 h5
theorem c7823 (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x15 : p 2 4) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c7782 h t _x8 _x15 _x6 _x17)
  have h2 : ¬ p 0 2 := fun t => c7794 h t _x8 _x17 _x6 _x15
  have h3 : ¬ p 5 6 := fun t => c7813 h t _x8 _x17 _x6 _x15
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1011 h _x6 h2 _x8 t h0 h3)
  have h5 : ¬ p 3 5 := fun t => c7820 h t _x8 _x17 _x6 _x15
  have h6 : p 0 3 := Classical.byContradiction (fun t => c7821 h t _x8 _x17 _x6 _x15)
  have h7 : ¬ p 2 7 := fun t => c7822 h t _x8 _x17 _x6 _x15
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1845 h _x6 h2 h7 h0 h5 t)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c987 h _x6 t _x8 h7 h0 h3)
  have h10 : p 3 7 := Classical.byContradiction (fun t => c1841 h _x6 h2 h7 t h5 h3)
  have h11 : ¬ p 4 7 := fun t => c1320 h h6 h9 h4 t h1 h8
  have h12 : ¬ p 0 4 := fun t => c1316 h t h9 h4 h10 h8 h1
  exact c1911 h h12 h2 _x17 h3 h0 h11
theorem c7824 (_x24 : p 4 6) (_x22 : p 3 7) (_x21 : p 3 6) (_x3 : p 0 3) (_x26 : ¬ p 5 6) (_x8 : p 1 2) (_x17 : ¬ p 2 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 0 1 := fun t => c128 h _x3 t _x8 _x15 _x24 _x21
  have h3 : ¬ p 1 7 := fun t => c2286 h t _x8 _x15 _x24 _x21 _x22
  exact c1007 h h1 h2 h3 h0 _x26 _x17
theorem c7825 (_x18 : ¬ p 2 7) (_x3 : p 0 3) (_x20 : ¬ p 3 5) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c1845 h _x6 h1 _x18 h0 _x20 t)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c1841 h _x6 h1 _x18 t _x20 _x26)
  have h5 : ¬ p 4 6 := fun t => c7824 h t h4 h3 _x3 _x26 h2 _x17 _x15
  have h6 : p 4 5 := Classical.byContradiction (fun t => c1917 h _x6 h1 _x18 h0 t h5)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c1919 h t h1 _x18 h0 _x26 h5)
  have h8 : ¬ p 1 6 := fun t => c226 h h7 _x3 h3 t h2 _x15
  have h9 : ¬ p 1 7 := fun t => c346 h h7 _x3 h4 t h2 _x15
  have h10 : p 1 3 := Classical.byContradiction (fun t => c2383 h h8 t _x20 h0 _x18 _x17)
  have h11 : p 0 5 := Classical.byContradiction (fun t => c1019 h t h1 _x17 h8 h9 h0)
  exact c86 h h11 _x3 h10 h2 _x15 h6
theorem c7826 (_x22 : p 3 7) (_x13 : ¬ p 1 7) (_x24 : ¬ p 4 6) (_x3 : p 0 3) (_x20 : ¬ p 3 5) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 0 1 := Classical.byContradiction (fun t => c1007 h h1 t _x13 h0 _x26 _x17)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c7825 h t _x3 _x20 _x26 _x17 _x6 _x15)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h5 : ¬ p 4 7 := fun t => c248 h _x3 h2 h4 _x15 t _x22
  have h6 : p 0 5 := Classical.byContradiction (fun t => c1907 h t h1 _x17 _x24 h5 h0)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c1903 h _x6 h1 t h0 h5 _x24)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c2501 h _x13 t _x20 _x26 _x24 h5)
  exact c502 h h6 h2 h8 _x22 h3 h7
theorem c7827 (_x13 : ¬ p 1 7) (_x24 : ¬ p 4 6) (_x3 : p 0 3) (_x20 : ¬ p 3 5) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 7 := Classical.byContradiction (fun t => c7825 h t _x3 _x20 _x26 _x17 _x6 _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h4 : ¬ p 3 7 := fun t => c7826 h t _x13 _x24 _x3 _x20 _x26 _x17 _x6 _x15
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1837 h t h2 _x17 _x26 _x20 h4)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c1827 h _x6 h2 t h4 h0 _x26)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c2533 h _x13 t _x24 _x26 _x20 h4)
  have h8 : ¬ p 4 7 := fun t => c334 h h5 _x3 h6 h3 h7 t
  have h9 : ¬ p 1 3 := fun t => c330 h h5 _x3 t h7 _x15 h1
  exact c2501 h _x13 h9 _x20 _x26 _x24 h8
theorem c7828 (_x22 : ¬ p 3 7) (_x24 : ¬ p 4 6) (_x3 : p 0 3) (_x20 : ¬ p 3 5) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 7 := Classical.byContradiction (fun t => c7827 h t _x24 _x3 _x20 _x26 _x17 _x6 _x15)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c7825 h t _x3 _x20 _x26 _x17 _x6 _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1837 h t h3 _x17 _x26 _x20 _x22)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c1827 h _x6 h3 t _x22 h0 _x26)
  have h7 : ¬ p 3 4 := fun t => c344 h h5 _x3 t _x15 h4 h1
  have h8 : ¬ p 1 4 := fun t => c338 h h5 _x3 h6 _x15 t h1
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1553 h t h3 _x17 _x24 h7 _x20)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c1537 h _x6 h3 t _x20 h7 _x24)
  have h11 : p 1 3 := Classical.byContradiction (fun t => c2519 h h8 t _x22 h0 _x26 _x24)
  exact c572 h h9 _x3 h11 h1 h2 h10
theorem c7829 (_x24 : ¬ p 4 6) (_x3 : p 0 3) (_x20 : ¬ p 3 5) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 7 := Classical.byContradiction (fun t => c7825 h t _x3 _x20 _x26 _x17 _x6 _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c7827 h t _x24 _x3 _x20 _x26 _x17 _x6 _x15)
  have h5 : p 3 7 := Classical.byContradiction (fun t => c7828 h t _x24 _x3 _x20 _x26 _x17 _x6 _x15)
  have h6 : ¬ p 0 4 := fun t => c346 h t _x3 h5 h4 h3 _x15
  have h7 : p 3 4 := Classical.byContradiction (fun t => c1557 h h6 h2 _x17 _x26 _x20 t)
  have h8 : ¬ p 0 1 := fun t => c280 h _x3 t h4 h1 _x15 h7
  have h9 : ¬ p 0 7 := fun t => c344 h t _x3 h7 _x15 h3 h4
  have h10 : p 1 3 := Classical.byContradiction (fun t => c379 h h2 h8 t _x20 _x26 _x17)
  have h11 : p 4 5 := Classical.byContradiction (fun t => c1905 h h9 h2 _x17 _x24 t h0)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c1929 h h9 h6 _x24 _x17 t h0)
  exact c2226 h h4 h10 h7 h11 h12 h1
theorem c7830 (_x22 : p 3 7) (_x13 : p 1 7) (_x24 : p 4 6) (_x3 : p 0 3) (_x20 : ¬ p 3 5) (_x26 : ¬ p 5 6) (_x8 : p 1 2) (_x17 : ¬ p 2 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 3 6 := fun t => c7824 h _x24 _x22 t _x3 _x26 _x8 _x17 _x15
  have h3 : ¬ p 0 4 := fun t => c346 h t _x3 _x22 _x13 _x8 _x15
  have h4 : p 0 7 := Classical.byContradiction (fun t => c1833 h t h1 _x17 h2 _x20 h0)
  have h5 : p 3 4 := Classical.byContradiction (fun t => c1557 h h3 h1 _x17 _x26 _x20 t)
  exact c344 h h4 _x3 h5 _x15 _x8 _x13
theorem c7831 (_x13 : p 1 7) (_x3 : p 0 3) (_x20 : ¬ p 3 5) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c7829 h t _x3 _x20 _x26 _x17 _x6 _x15)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c7825 h t _x3 _x20 _x26 _x17 _x6 _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h5 : ¬ p 3 7 := fun t => c7830 h t _x13 h1 _x3 _x20 _x26 h4 _x17 _x15
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1837 h t h3 _x17 _x26 _x20 h5)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c1827 h _x6 h3 t h5 h0 _x26)
  have h8 : ¬ p 3 4 := fun t => c344 h h6 _x3 t _x15 h4 _x13
  have h9 : ¬ p 1 4 := fun t => c338 h h6 _x3 h7 _x15 t _x13
  have h10 : p 0 4 := Classical.byContradiction (fun t => c1995 h _x6 t h8 h5 h0 _x26)
  have h11 : p 1 6 := Classical.byContradiction (fun t => c2523 h t h9 h8 h5 h0 _x26)
  exact c966 h h6 h10 h1 h11 h4 h2
theorem c7832 (_x19 : ¬ p 3 4) (_x22 : ¬ p 3 7) (_x16 : p 2 5) (_x12 : ¬ p 1 6) (_x7 : p 0 7) (_x1 : p 0 1) (_x13 : ¬ p 1 7) (_x18 : p 2 7) (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 5 := Classical.byContradiction (fun t => c2567 h _x13 _x12 _x26 t _x19 _x22)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c2523 h _x12 t _x19 _x22 h0 _x26)
  exact c810 h _x7 _x1 h2 h1 _x16 _x18
theorem c7833 (_x22 : ¬ p 3 7) (_x5 : p 0 5) (_x14 : p 2 3) (_x12 : ¬ p 1 6) (_x7 : p 0 7) (_x21 : ¬ p 3 6) (_x1 : p 0 1) (_x13 : ¬ p 1 7) (_x18 : p 2 7) (_x3 : p 0 3) (_x26 : ¬ p 5 6) (_x8 : p 1 2) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 2 5 := Classical.byContradiction (fun t => c1015 h _x6 h1 t h0 _x13 _x12)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c7832 h t _x22 h2 _x12 _x7 _x1 _x13 _x18 _x26)
  have h4 : ¬ p 1 3 := fun t => c4130 h _x18 _x7 _x13 _x15 _x26 t h3 _x22 _x6 _x5
  have h5 : ¬ p 4 7 := fun t => c252 h _x3 _x1 _x8 _x18 t h3
  have h6 : ¬ p 4 5 := fun t => c2 h _x5 _x1 _x8 _x14 h3 t
  exact c2509 h _x13 h4 _x21 _x26 h6 h5
theorem c7834 (_x3 : p 0 3) (_x20 : ¬ p 3 5) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : p 2 7 := Classical.byContradiction (fun t => c7825 h t _x3 _x20 _x26 _x17 _x6 _x15)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c7829 h t _x3 _x20 _x26 _x17 _x6 _x15)
  have h5 : ¬ p 1 7 := fun t => c7831 h t _x3 _x20 _x26 _x17 _x6 _x15
  have h6 : p 0 1 := Classical.byContradiction (fun t => c1007 h h2 t h5 h0 _x26 _x17)
  have h7 : ¬ p 3 6 := fun t => c128 h _x3 h6 h1 _x15 h4 t
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1833 h t h2 _x17 h7 _x20 h0)
  have h9 : ¬ p 1 6 := fun t => c926 h h8 h6 t h4 _x15 h3
  have h10 : p 2 5 := Classical.byContradiction (fun t => c1015 h _x6 h2 t h0 h5 h9)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c2413 h h5 h9 _x17 t _x20 h0)
  have h12 : p 0 5 := Classical.byContradiction (fun t => c1019 h t h2 _x17 h9 h5 h0)
  have h13 : p 3 7 := Classical.byContradiction (fun t => c7833 h t h12 h11 h9 h8 h7 h6 h5 h3 _x3 _x26 h1 _x6 _x15)
  have h14 : ¬ p 4 7 := fun t => c248 h _x3 h6 h1 _x15 t h13
  have h15 : ¬ p 3 4 := fun t => c246 h h8 h6 h1 _x15 t h13
  have h16 : ¬ p 1 3 := fun t => c594 h h8 h12 h10 h1 t h13
  exact c2499 h h9 h16 h15 h14 h0 _x26
theorem c7835 (_x13 : ¬ p 1 7) (_x24 : p 4 6) (_x22 : p 3 7) (_x18 : p 2 7) (_x3 : ¬ p 0 3) (_x20 : ¬ p 3 5) (_x26 : ¬ p 5 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c1395 h _x6 _x3 t _x13 h0 _x26)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c1399 h _x6 _x3 _x20 h0 _x13 t)
  exact c2320 h h2 h1 _x22 _x18 _x15 _x24
theorem c7836 (_x12 : p 1 6) (_x7 : p 0 7) (_x24 : p 4 6) (_x22 : p 3 7) (_x2 : ¬ p 0 2) (_x18 : p 2 7) (_x20 : ¬ p 3 5) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 1 3 := fun t => c2320 h _x12 t _x22 _x18 _x15 _x24
  have h1 : ¬ p 0 1 := fun t => c926 h _x7 t _x12 _x24 _x15 _x18
  exact c379 h _x2 h1 h0 _x20 _x26 _x17
theorem c7837 (_x1 : p 0 1) (_x11 : p 1 5) (_x7 : p 0 7) (_x2 : ¬ p 0 2) (_x18 : p 2 7) (_x3 : ¬ p 0 3) (_x26 : ¬ p 5 6) (_x8 : p 1 2) (_x17 : ¬ p 2 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c1839 h _x3 _x2 _x17 _x26 h0 t)
  have h2 : ¬ p 3 4 := fun t => c246 h _x7 _x1 _x8 _x15 t h1
  have h3 : ¬ p 4 5 := fun t => c822 h _x7 _x1 _x11 t _x15 _x18
  exact c1559 h _x3 _x2 _x17 _x26 h3 h2
theorem c7838 (_x24 : p 4 6) (_x2 : ¬ p 0 2) (_x20 : ¬ p 3 5) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c7834 h t _x20 _x26 _x17 _x6 _x15
  have h2 : p 3 7 := Classical.byContradiction (fun t => c1839 h h1 _x2 _x17 _x26 h0 t)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c1855 h _x6 h1 _x20 h0 t _x17)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c7835 h t _x24 h2 h3 h1 _x20 _x26 _x6 _x15)
  have h6 : ¬ p 3 6 := fun t => c2286 h h5 h4 _x15 _x24 t h2
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1833 h t _x2 _x17 h6 _x20 h0)
  have h8 : ¬ p 1 6 := fun t => c7836 h t h7 _x24 h2 _x2 h3 _x20 _x26 _x17 _x15
  have h9 : p 1 5 := Classical.byContradiction (fun t => c439 h h1 _x2 _x17 h8 t _x20)
  have h10 : ¬ p 0 1 := fun t => c7837 h t h9 h7 _x2 h3 h1 _x26 h4 _x17 _x15
  have h11 : p 1 3 := Classical.byContradiction (fun t => c379 h _x2 h10 t _x20 _x26 _x17)
  have h12 : p 2 3 := Classical.byContradiction (fun t => c407 h _x2 h10 h8 _x26 _x20 t)
  have h13 : p 0 4 := Classical.byContradiction (fun t => c6648 h _x20 h9 _x17 h5 t h2 h1 h10 _x15 h8 _x26)
  exact c356 h h7 h13 _x15 h12 h11 h5
theorem c7839 (_x12 : ¬ p 1 6) (_x24 : ¬ p 4 6) (_x22 : p 3 7) (_x2 : ¬ p 0 2) (_x3 : ¬ p 0 3) (_x20 : ¬ p 3 5) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c1975 h _x6 _x3 _x20 h0 t _x24)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c1555 h _x3 _x2 _x17 _x24 t _x20)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c1855 h _x6 _x3 _x20 h0 t _x17)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c439 h _x3 _x2 _x17 _x12 t _x20)
  have h6 : ¬ p 1 3 := fun t => c2238 h h5 t _x22 h3 _x15 h2
  have h7 : p 1 4 := Classical.byContradiction (fun t => c203 h _x3 _x2 _x17 _x24 t h6)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c433 h _x6 _x2 t _x20 h6 _x12)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c437 h t _x2 _x17 _x12 h6 _x20)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1429 h t _x6 _x12 h6 _x20 h0)
  exact c906 h h10 h9 h8 h4 h7 h1
theorem c7840 (_x9 : ¬ p 1 3) (_x7 : p 0 7) (_x23 : p 4 5) (_x2 : ¬ p 0 2) (_x18 : p 2 7) (_x3 : ¬ p 0 3) (_x20 : ¬ p 3 5) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x15 : p 2 4) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c379 h _x2 t _x9 _x20 _x26 _x17)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c443 h _x3 _x2 _x17 _x26 t _x9)
  exact c822 h _x7 h0 h1 _x23 _x15 _x18
theorem c7841 (_x2 : ¬ p 0 2) (_x20 : ¬ p 3 5) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c7834 h t _x20 _x26 _x17 _x6 _x15
  have h2 : p 2 7 := Classical.byContradiction (fun t => c1855 h _x6 h1 _x20 h0 t _x17)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c1839 h h1 _x2 _x17 _x26 h0 t)
  have h5 : ¬ p 4 6 := fun t => c7838 h t _x2 _x20 _x26 _x17 _x6 _x15
  have h6 : p 4 5 := Classical.byContradiction (fun t => c1555 h h1 _x2 _x17 h5 t _x20)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c1975 h _x6 h1 _x20 h0 t h5)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c7839 h t h5 h4 _x2 h1 _x20 _x17 _x6 _x15)
  have h9 : ¬ p 3 6 := fun t => c2288 h h8 h3 _x15 h7 h4 t
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1833 h t _x2 _x17 h9 _x20 h0)
  have h11 : p 1 3 := Classical.byContradiction (fun t => c7840 h t h10 h6 _x2 h2 h1 _x20 _x26 _x17 _x15)
  have h12 : ¬ p 0 4 := fun t => c354 h h10 t _x15 h3 h11 h4
  have h13 : ¬ p 2 5 := fun t => c2192 h h11 h3 t h6 h7 h4
  exact c1583 h h12 h1 _x20 h13 _x17 h5
theorem c7842 (_x24 : ¬ p 4 6) (_x7 : p 0 7) (_x9 : p 1 3) (_x2 : p 0 2) (_x3 : ¬ p 0 3) (_x20 : ¬ p 3 5) (_x26 : ¬ p 5 6) (_x8 : p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c1975 h _x6 _x3 _x20 h0 t _x24)
  have h2 : ¬ p 3 7 := fun t => c5619 h h1 t _x9 _x26 _x2
  have h3 : ¬ p 3 4 := fun t => c290 h _x7 _x2 _x8 _x9 t h1
  have h4 : p 4 5 := Classical.byContradiction (fun t => c1989 h _x6 _x3 h2 h0 t _x24)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c1867 h _x6 _x3 h2 h0 t _x17)
  have h6 : ¬ p 1 5 := fun t => c846 h _x7 _x2 _x8 t h4 h1
  have h7 : ¬ p 0 1 := fun t => c798 h _x7 t _x8 h5 h4 h1
  exact c1081 h _x6 h7 h6 _x20 h3 _x24
theorem c7843 (_x25 : p 4 7) (_x16 : p 2 5) (_x22 : ¬ p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x7 : p 0 7) (_x2 : p 0 2) (_x3 : ¬ p 0 3) (_x26 : ¬ p 5 6) (_x8 : p 1 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c938 h _x7 _x2 _x8 t _x24 _x25
  have h2 : ¬ p 0 1 := fun t => c798 h _x7 t _x8 _x16 _x23 _x25
  exact c1383 h _x3 h2 h1 _x26 h0 _x22
theorem c7844 (_x22 : ¬ p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x7 : p 0 7) (_x9 : p 1 3) (_x2 : p 0 2) (_x18 : p 2 7) (_x3 : ¬ p 0 3) (_x26 : ¬ p 5 6) (_x8 : p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 5 := Classical.byContradiction (fun t => c1867 h _x6 _x3 _x22 h0 t _x17)
  have h2 : ¬ p 3 6 := fun t => c2072 h _x9 _x8 h1 _x23 _x24 t
  have h3 : ¬ p 4 7 := fun t => c7843 h t h1 _x22 _x23 _x24 _x7 _x2 _x3 _x26 _x8
  have h4 : p 3 4 := Classical.byContradiction (fun t => c1971 h _x6 _x3 t h3 h0 _x26)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c1983 h t _x3 h2 _x26 h0 h3)
  exact c358 h _x7 h5 h4 _x9 _x8 _x18
theorem c7845 (_x22 : p 3 7) (_x24 : p 4 6) (_x7 : p 0 7) (_x9 : p 1 3) (_x2 : p 0 2) (_x18 : p 2 7) (_x3 : ¬ p 0 3) (_x20 : ¬ p 3 5) (_x26 : ¬ p 5 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 4 7 := fun t => c5619 h t _x22 _x9 _x26 _x2
  have h1 : ¬ p 3 6 := fun t => c1758 h _x7 _x2 _x15 _x24 t _x22
  have h2 : p 1 7 := Classical.byContradiction (fun t => c7835 h t _x24 _x22 _x18 _x3 _x20 _x26 _x6 _x15)
  exact c7789 h h0 h2 h1 _x18 _x26 _x9 _x2 _x6
theorem c7846 (_x7 : p 0 7) (_x9 : p 1 3) (_x20 : ¬ p 3 5) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 2 := Classical.byContradiction (fun t => c7841 h t _x20 _x26 _x17 _x6 _x15)
  have h2 : ¬ p 0 3 := fun t => c7834 h t _x20 _x26 _x17 _x6 _x15
  have h3 : p 2 7 := Classical.byContradiction (fun t => c1855 h _x6 h2 _x20 h0 t _x17)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c7842 h t _x7 _x9 h1 h2 _x20 _x26 h4 _x17 _x6)
  have h6 : ¬ p 3 7 := fun t => c7845 h t h5 _x7 _x9 h1 h3 h2 _x20 _x26 _x6 _x15
  have h7 : p 2 5 := Classical.byContradiction (fun t => c1867 h _x6 h2 h6 h0 t _x17)
  have h8 : ¬ p 4 5 := fun t => c7844 h h6 t h5 _x7 _x9 h1 h3 h2 _x26 h4 _x17 _x6
  have h9 : p 4 7 := Classical.byContradiction (fun t => c1985 h _x6 h2 h6 t h8 _x26)
  have h10 : ¬ p 1 6 := fun t => c938 h _x7 h1 h4 t h5 h9
  have h11 : ¬ p 3 6 := fun t => c2304 h _x9 h4 h3 h9 h5 t
  have h12 : p 1 7 := Classical.byContradiction (fun t => c1399 h _x6 h2 _x20 h0 t h10)
  have h13 : p 1 5 := Classical.byContradiction (fun t => c1411 h _x6 h2 h6 h0 t h10)
  have h14 : p 0 4 := Classical.byContradiction (fun t => c1999 h _x6 t h8 h0 h6 h11)
  exact c864 h h14 h1 h7 h13 h12 h9
theorem c7847 (_x22 : ¬ p 3 7) (_x23 : ¬ p 4 5) (_x24 : p 4 6) (_x14 : p 2 3) (_x7 : ¬ p 0 7) (_x9 : p 1 3) (_x2 : p 0 2) (_x18 : p 2 7) (_x3 : ¬ p 0 3) (_x20 : ¬ p 3 5) (_x26 : ¬ p 5 6) (_x8 : p 1 2) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c1985 h _x6 _x3 _x22 t _x23 _x26)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c2039 h _x7 _x6 _x26 _x23 t _x22)
  have h3 : ¬ p 3 6 := fun t => c2304 h _x9 _x8 _x18 h1 _x24 t
  have h4 : ¬ p 1 6 := fun t => c2308 h t _x9 _x14 _x18 h1 _x24
  have h5 : ¬ p 0 1 := fun t => c260 h _x2 t _x9 h2 h1 _x18
  exact c1377 h _x7 h5 h4 h3 _x20 h0
theorem c7848 (_x23 : ¬ p 4 5) (_x24 : p 4 6) (_x14 : p 2 3) (_x7 : ¬ p 0 7) (_x9 : p 1 3) (_x2 : p 0 2) (_x18 : p 2 7) (_x3 : ¬ p 0 3) (_x20 : ¬ p 3 5) (_x26 : ¬ p 5 6) (_x8 : p 1 2) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c7847 h t _x23 _x24 _x14 _x7 _x9 _x2 _x18 _x3 _x20 _x26 _x8 _x6)
  have h1 : ¬ p 4 7 := fun t => c5619 h t h0 _x9 _x26 _x2
  have h2 : p 1 7 := Classical.byContradiction (fun t => c7835 h t _x24 h0 _x18 _x3 _x20 _x26 _x6 _x15)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c2031 h _x7 _x6 t _x20 _x23 h1)
  exact c2286 h h2 _x8 _x15 _x24 h3 h0
theorem c7849 (_x22 : p 3 7) (_x24 : p 4 6) (_x9 : p 1 3) (_x2 : p 0 2) (_x18 : p 2 7) (_x3 : ¬ p 0 3) (_x20 : ¬ p 3 5) (_x26 : ¬ p 5 6) (_x8 : p 1 2) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 4 7 := fun t => c5619 h t _x22 _x9 _x26 _x2
  have h1 : p 1 7 := Classical.byContradiction (fun t => c7835 h t _x24 _x22 _x18 _x3 _x20 _x26 _x6 _x15)
  have h2 : ¬ p 3 6 := fun t => c2286 h h1 _x8 _x15 _x24 t _x22
  exact c7789 h h0 h1 h2 _x18 _x26 _x9 _x2 _x6
theorem c7850 (_x24 : p 4 6) (_x9 : p 1 3) (_x20 : ¬ p 3 5) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 7 := fun t => c7846 h t _x9 _x20 _x26 _x17 _x6 _x15
  have h2 : p 2 3 := Classical.byContradiction (fun t => c1885 h h1 _x6 _x17 t _x20 h0)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c7841 h t _x20 _x26 _x17 _x6 _x15)
  have h4 : ¬ p 0 3 := fun t => c7834 h t _x20 _x26 _x17 _x6 _x15
  have h5 : p 2 7 := Classical.byContradiction (fun t => c1855 h _x6 h4 _x20 h0 t _x17)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c7848 h t _x24 h2 h1 _x9 h3 h5 h4 _x20 _x26 h6 _x6 _x15)
  have h8 : ¬ p 3 7 := fun t => c7849 h t _x24 _x9 h3 h5 h4 _x20 _x26 h6 _x6 _x15
  have h9 : p 2 5 := Classical.byContradiction (fun t => c1867 h _x6 h4 h8 h0 t _x17)
  have h10 : ¬ p 3 6 := fun t => c2072 h _x9 h6 h9 h7 _x24 t
  have h11 : ¬ p 1 6 := fun t => c2094 h t _x9 h2 h9 h7 _x24
  have h12 : p 1 5 := Classical.byContradiction (fun t => c1401 h h1 h4 h10 h11 t h0)
  have h13 : p 1 7 := Classical.byContradiction (fun t => c1399 h _x6 h4 _x20 h0 t h11)
  have h14 : ¬ p 4 7 := fun t => c2218 h h12 _x9 h2 h5 t h7
  exact c7789 h h14 h13 h10 h5 _x26 _x9 h3 _x6
theorem c7851 (_x9 : p 1 3) (_x20 : ¬ p 3 5) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 2 := Classical.byContradiction (fun t => c7841 h t _x20 _x26 _x17 _x6 _x15)
  have h2 : ¬ p 0 3 := fun t => c7834 h t _x20 _x26 _x17 _x6 _x15
  have h3 : p 2 7 := Classical.byContradiction (fun t => c1855 h _x6 h2 _x20 h0 t _x17)
  have h4 : ¬ p 0 7 := fun t => c7846 h t _x9 _x20 _x26 _x17 _x6 _x15
  have h5 : p 2 3 := Classical.byContradiction (fun t => c1885 h h4 _x6 _x17 t _x20 h0)
  have h6 : ¬ p 4 6 := fun t => c7850 h t _x9 _x20 _x26 _x17 _x6 _x15
  have h7 : p 4 7 := Classical.byContradiction (fun t => c1975 h _x6 h2 _x20 h0 t h6)
  have h8 : ¬ p 3 7 := fun t => c6809 h h1 t h6 _x9 h4 _x20 _x26
  have h9 : p 3 4 := Classical.byContradiction (fun t => c2033 h h4 _x6 h6 t _x20 h0)
  have h10 : p 4 5 := Classical.byContradiction (fun t => c2035 h h4 _x6 h6 t _x20 h8)
  have h11 : ¬ p 1 5 := fun t => c2218 h t _x9 h5 h3 h7 h10
  have h12 : p 2 5 := Classical.byContradiction (fun t => c1867 h _x6 h2 h8 h0 t _x17)
  have h13 : ¬ p 1 7 := fun t => c2226 h t _x9 h9 h10 h12 h3
  exact c1407 h _x6 h2 h8 h13 h11 _x26
theorem c7852 (_x22 : ¬ p 3 7) (_x24 : ¬ p 4 6) (_x9 : ¬ p 1 3) (_x18 : p 2 7) (_x3 : ¬ p 0 3) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 7 := Classical.byContradiction (fun t => c1395 h _x6 _x3 _x9 t h0 _x26)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c1989 h _x6 _x3 _x22 h0 t _x24)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c1991 h t _x3 _x22 h0 _x26 _x24)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c1867 h _x6 _x3 _x22 h0 t _x17)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c1371 h _x6 t _x9 _x22 h0 _x26)
  exact c832 h h3 h5 h1 _x18 h4 h2
theorem c7853 (_x16 : p 2 5) (_x10 : p 1 4) (_x23 : p 4 5) (_x22 : p 3 7) (_x13 : p 1 7) (_x2 : p 0 2) (_x20 : ¬ p 3 5) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 3 := fun t => c2262 h _x13 _x10 _x23 _x16 t _x22
  have h2 : ¬ p 0 7 := fun t => c866 h t _x2 _x16 _x23 _x10 _x13
  exact c1885 h h2 _x6 _x17 h1 _x20 h0
theorem c7854 (_x23 : p 4 5) (_x22 : p 3 7) (_x24 : ¬ p 4 6) (_x13 : p 1 7) (_x9 : ¬ p 1 3) (_x2 : p 0 2) (_x3 : ¬ p 0 3) (_x20 : ¬ p 3 5) (_x8 : p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c1975 h _x6 _x3 _x20 h0 t _x24)
  have h2 : ¬ p 0 5 := fun t => c850 h t _x2 _x8 _x13 h1 _x23
  have h3 : p 1 4 := Classical.byContradiction (fun t => c1169 h _x6 h2 _x20 _x9 t _x24)
  have h4 : ¬ p 2 5 := fun t => c7853 h t h3 _x23 _x22 _x13 _x2 _x20 _x17 _x6
  have h5 : p 0 4 := Classical.byContradiction (fun t => c1583 h t _x3 _x20 h4 _x17 _x24)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c1579 h h2 _x3 t _x24 _x17 h4)
  exact c298 h h5 _x2 _x8 _x13 _x22 h6
theorem c7855 (_x24 : ¬ p 4 6) (_x20 : ¬ p 3 5) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c7834 h t _x20 _x26 _x17 _x6 _x15
  have h2 : ¬ p 1 3 := fun t => c7851 h t _x20 _x26 _x17 _x6 _x15
  have h3 : p 1 7 := Classical.byContradiction (fun t => c1395 h _x6 h1 h2 t h0 _x26)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c7841 h t _x20 _x26 _x17 _x6 _x15)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c1855 h _x6 h1 _x20 h0 t _x17)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c1975 h _x6 h1 _x20 h0 t _x24)
  have h8 : p 3 7 := Classical.byContradiction (fun t => c7852 h t _x24 h2 h5 h1 _x26 _x17 _x6)
  have h9 : ¬ p 4 5 := fun t => c7854 h t h8 _x24 h3 h2 h4 h1 _x20 h6 _x17 _x6
  have h10 : p 1 5 := Classical.byContradiction (fun t => c1109 h _x6 h1 h2 t h9 _x24)
  have h11 : p 1 4 := Classical.byContradiction (fun t => c1105 h _x6 h1 h2 t h9 _x26)
  have h12 : p 0 1 := Classical.byContradiction (fun t => c1061 h _x6 t h2 _x20 h9 _x24)
  have h13 : ¬ p 0 5 := fun t => c860 h t h4 _x15 h7 h3 h10
  have h14 : ¬ p 2 3 := fun t => c276 h h4 h12 h11 h7 h8 t
  exact c1569 h h13 h1 h14 _x17 _x24 h9
theorem c7856 (_x14 : ¬ p 2 3) (_x5 : ¬ p 0 5) (_x23 : ¬ p 4 5) (_x22 : p 3 7) (_x13 : p 1 7) (_x2 : p 0 2) (_x3 : ¬ p 0 3) (_x26 : ¬ p 5 6) (_x8 : p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c1571 h t _x3 _x14 _x17 _x26 _x23)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c1631 h _x6 _x5 _x23 t _x14 _x17)
  exact c298 h h0 _x2 _x8 _x13 _x22 h1
theorem c7857 (_x14 : p 2 3) (_x10 : p 1 4) (_x23 : ¬ p 4 5) (_x22 : p 3 7) (_x24 : p 4 6) (_x13 : p 1 7) (_x9 : ¬ p 1 3) (_x2 : p 0 2) (_x20 : ¬ p 3 5) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 0 4 := fun t => c308 h t _x2 _x14 _x22 _x13 _x10
  have h1 : ¬ p 1 6 := fun t => c2350 h _x13 t _x24 _x15 _x14 _x22
  exact c1159 h _x6 h0 _x23 _x20 _x9 h1
theorem c7858 (_x23 : ¬ p 4 5) (_x22 : p 3 7) (_x20 : ¬ p 3 5) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c7855 h t _x20 _x26 _x17 _x6 _x15)
  have h2 : ¬ p 0 3 := fun t => c7834 h t _x20 _x26 _x17 _x6 _x15
  have h3 : ¬ p 1 3 := fun t => c7851 h t _x20 _x26 _x17 _x6 _x15
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1395 h _x6 h2 h3 t h0 _x26)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c7841 h t _x20 _x26 _x17 _x6 _x15)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c1855 h _x6 h2 _x20 h0 t _x17)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c1105 h _x6 h2 h3 t _x23 _x26)
  have h9 : ¬ p 2 3 := fun t => c7857 h t h8 _x23 _x22 h1 h4 h3 h5 _x20 _x6 _x15
  have h10 : p 0 4 := Classical.byContradiction (fun t => c1571 h t h2 h9 _x17 _x26 _x23)
  have h11 : p 0 5 := Classical.byContradiction (fun t => c7856 h h9 t _x23 _x22 h4 h5 h2 _x26 h7 _x17 _x6)
  have h12 : ¬ p 1 6 := fun t => c954 h h10 h5 h6 h4 t h1
  have h13 : ¬ p 3 4 := fun t => c298 h h10 h5 h7 h4 _x22 t
  have h14 : ¬ p 2 5 := fun t => c884 h h11 h10 h8 h4 h6 t
  exact c2105 h h12 h3 h13 _x23 h14 _x17
theorem c7859 (_x5 : p 0 5) (_x23 : p 4 5) (_x24 : p 4 6) (_x13 : p 1 7) (_x9 : ¬ p 1 3) (_x2 : p 0 2) (_x20 : ¬ p 3 5) (_x8 : p 1 2) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c730 h _x5 _x2 _x8 t _x24 _x23
  have h2 : ¬ p 0 7 := fun t => c912 h t _x5 _x23 _x15 _x8 _x13
  exact c1429 h h2 _x6 h1 _x9 _x20 h0
theorem c7860 (_x12 : ¬ p 1 6) (_x5 : ¬ p 0 5) (_x23 : p 4 5) (_x22 : p 3 7) (_x13 : p 1 7) (_x9 : ¬ p 1 3) (_x2 : p 0 2) (_x3 : ¬ p 0 3) (_x20 : ¬ p 3 5) (_x8 : p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c451 h _x5 _x3 _x9 _x12 _x17 t)
  have h1 : ¬ p 3 4 := fun t => c2190 h _x13 _x8 h0 _x23 t _x22
  have h2 : ¬ p 1 4 := fun t => c7853 h h0 t _x23 _x22 _x13 _x2 _x20 _x17 _x6
  exact c1171 h _x6 _x5 _x20 h1 h2 _x12
theorem c7861 (_x22 : p 3 7) (_x20 : ¬ p 3 5) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c7855 h t _x20 _x26 _x17 _x6 _x15)
  have h2 : ¬ p 0 3 := fun t => c7834 h t _x20 _x26 _x17 _x6 _x15
  have h3 : ¬ p 1 3 := fun t => c7851 h t _x20 _x26 _x17 _x6 _x15
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1395 h _x6 h2 h3 t h0 _x26)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c7841 h t _x20 _x26 _x17 _x6 _x15)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c1855 h _x6 h2 _x20 h0 t _x17)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h8 : ¬ p 3 6 := fun t => c2286 h h4 h7 _x15 h1 t _x22
  have h9 : p 4 5 := Classical.byContradiction (fun t => c7858 h t _x22 _x20 _x26 _x17 _x6 _x15)
  have h10 : ¬ p 0 5 := fun t => c7859 h t h9 h1 h4 h3 h5 _x20 h7 _x6 _x15
  have h11 : p 1 6 := Classical.byContradiction (fun t => c7860 h t h10 h9 _x22 h4 h3 h5 h2 _x20 h7 _x17 _x6)
  have h12 : ¬ p 0 4 := fun t => c954 h t h5 h6 h4 h11 h1
  have h13 : ¬ p 3 4 := fun t => c2298 h h11 h7 h6 _x22 t h1
  have h14 : ¬ p 0 7 := fun t => c942 h t h5 _x15 h1 h11 h4
  exact c1993 h h14 h12 h13 h8 _x26 h0
theorem c7862 (_x23 : p 4 5) (_x16 : p 2 5) (_x22 : ¬ p 3 7) (_x24 : p 4 6) (_x13 : p 1 7) (_x9 : ¬ p 1 3) (_x2 : p 0 2) (_x18 : p 2 7) (_x20 : ¬ p 3 5) (_x8 : p 1 2) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 5 := fun t => c7859 h t _x23 _x24 _x13 _x9 _x2 _x20 _x8 _x6 _x15
  have h2 : ¬ p 1 6 := fun t => c2492 h _x13 t _x24 _x23 _x16 _x18
  exact c1427 h _x6 h1 h0 _x22 _x9 h2
theorem c7863 (_x20 : ¬ p 3 5) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h2 : ¬ p 0 3 := fun t => c7834 h t _x20 _x26 _x17 _x6 _x15
  have h3 : p 2 7 := Classical.byContradiction (fun t => c1855 h _x6 h2 _x20 h0 t _x17)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c7841 h t _x20 _x26 _x17 _x6 _x15)
  have h5 : ¬ p 1 3 := fun t => c7851 h t _x20 _x26 _x17 _x6 _x15
  have h6 : p 1 7 := Classical.byContradiction (fun t => c1395 h _x6 h2 h5 t h0 _x26)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c7855 h t _x20 _x26 _x17 _x6 _x15)
  have h8 : ¬ p 3 7 := fun t => c7861 h t _x20 _x26 _x17 _x6 _x15
  have h9 : p 2 5 := Classical.byContradiction (fun t => c1867 h _x6 h2 h8 h0 t _x17)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c1371 h _x6 t h5 h8 h0 _x26)
  have h11 : ¬ p 4 5 := fun t => c7862 h t h9 h8 h7 h6 h5 h4 h3 _x20 h1 _x6 _x15
  have h12 : p 1 4 := Classical.byContradiction (fun t => c1105 h _x6 h2 h5 t h11 _x26)
  have h13 : p 4 7 := Classical.byContradiction (fun t => c1985 h _x6 h2 h8 t h11 _x26)
  have h14 : ¬ p 0 5 := fun t => c814 h t h10 h12 h13 h3 h9
  have h15 : ¬ p 1 6 := fun t => c928 h h4 h10 t h7 h13 h3
  exact c1427 h _x6 h14 h0 h8 h5 h15
theorem c7864 (_x13 : p 1 7) (_x22 : ¬ p 3 7) (_x3 : ¬ p 0 3) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 5 := Classical.byContradiction (fun t => c1867 h _x6 _x3 _x22 h0 t _x17)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c1839 h _x3 t _x17 _x26 h0 _x22)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c7863 h t _x26 _x17 _x6 _x15)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h3 _x6)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h6 : ¬ p 4 7 := fun t => c7791 h t _x13 h3 _x26 h4 h2 _x17 _x6 _x15
  have h7 : p 3 4 := Classical.byContradiction (fun t => c1971 h _x6 _x3 t h6 h0 _x26)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c1985 h _x6 _x3 _x22 h6 t _x26)
  have h9 : ¬ p 0 5 := fun t => c50 h t h2 h5 h4 h7 h8
  have h10 : ¬ p 2 7 := fun t => c2226 h _x13 h4 h7 h8 h1 t
  exact c1865 h h9 _x3 _x22 h10 _x17 _x26
theorem c7865 (_x23 : p 4 5) (_x11 : p 1 5) (_x13 : ¬ p 1 7) (_x2 : p 0 2) (_x22 : ¬ p 3 7) (_x3 : ¬ p 0 3) (_x9 : p 1 3) (_x20 : p 3 5) (_x26 : ¬ p 5 6) (_x8 : p 1 2) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 4 := fun t => c52 h t _x2 _x8 _x9 _x20 _x23
  have h2 : ¬ p 0 1 := fun t => c24 h _x2 t _x9 _x20 _x23 _x15
  have h3 : p 4 6 := Classical.byContradiction (fun t => c1991 h h1 _x3 _x22 h0 _x26 t)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c1391 h _x3 h2 _x13 h0 _x26 t)
  exact c2062 h _x11 _x8 _x15 h3 h4 _x20
theorem c7866 (_x22 : ¬ p 3 7) (_x3 : ¬ p 0 3) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 5 := Classical.byContradiction (fun t => c7863 h t _x26 _x17 _x6 _x15)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h1 _x6)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c1839 h _x3 t _x17 _x26 h0 _x22)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c1867 h _x6 _x3 _x22 h0 t _x17)
  have h6 : ¬ p 1 7 := fun t => c7864 h t _x22 _x3 _x26 _x17 _x6 _x15
  have h7 : p 1 5 := Classical.byContradiction (fun t => c1407 h _x6 _x3 _x22 h6 t _x26)
  have h8 : ¬ p 4 5 := fun t => c7865 h t h7 h6 h4 _x22 _x3 h2 h1 _x26 h3 _x15
  have h9 : p 4 6 := Classical.byContradiction (fun t => c1989 h _x6 _x3 _x22 h0 h8 t)
  have h10 : ¬ p 3 6 := fun t => c2062 h h7 h3 _x15 h9 t h1
  have h11 : ¬ p 1 6 := fun t => c2110 h t h2 h1 h5 _x15 h9
  have h12 : p 0 4 := Classical.byContradiction (fun t => c1999 h _x6 t h8 h0 _x22 h10)
  have h13 : p 3 4 := Classical.byContradiction (fun t => c2557 h h6 h11 h10 t h8 h0)
  exact c58 h h12 h4 h3 h7 h1 h13
theorem c7867 (_x2 : p 0 2) (_x23 : ¬ p 4 5) (_x13 : ¬ p 1 7) (_x3 : ¬ p 0 3) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c7866 h t _x3 _x26 _x17 _x6 _x15)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c7863 h t _x26 _x17 _x6 _x15)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h2 _x6)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h5 : ¬ p 4 7 := fun t => c5619 h t h1 h3 _x26 _x2
  have h6 : p 3 4 := Classical.byContradiction (fun t => c1971 h _x6 _x3 t h5 h0 _x26)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c1457 h _x6 t _x13 h5 _x23 _x26)
  have h8 : ¬ p 0 5 := fun t => c6 h t h7 h4 _x15 h6 h2
  have h9 : ¬ p 0 7 := fun t => c246 h t h7 h4 _x15 h6 h1
  have h10 : ¬ p 1 5 := fun t => c44 h _x2 h7 t h2 h6 _x15
  have h11 : p 1 6 := Classical.byContradiction (fun t => c1491 h _x6 h8 _x23 h5 _x13 t)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c1051 h h9 _x6 _x17 t h10 _x13)
  have h13 : p 4 6 := Classical.byContradiction (fun t => c1507 h h9 _x6 t _x23 h10 _x13)
  exact c2066 h h11 h4 h12 h2 h6 h13
theorem c7868 (_x23 : ¬ p 4 5) (_x13 : ¬ p 1 7) (_x3 : ¬ p 0 3) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c7866 h t _x3 _x26 _x17 _x6 _x15)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c7863 h t _x26 _x17 _x6 _x15)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h4 : ¬ p 0 2 := fun t => c7867 h t _x23 _x13 _x3 _x26 _x17 _x6 _x15
  have h5 : p 0 1 := Classical.byContradiction (fun t => c1007 h h4 t _x13 h0 _x26 _x17)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c1559 h _x3 h4 _x17 _x26 _x23 t)
  have h7 : ¬ p 0 7 := fun t => c246 h t h5 h3 _x15 h6 h1
  have h8 : ¬ p 4 7 := fun t => c7704 h t h7 h4 _x15 _x6 h2
  exact c1909 h h7 h4 _x17 _x26 _x23 h8
theorem c7869 (_x19 : p 3 4) (_x2 : ¬ p 0 2) (_x13 : ¬ p 1 7) (_x3 : ¬ p 0 3) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 1 := Classical.byContradiction (fun t => c1007 h _x2 t _x13 h0 _x26 _x17)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c7868 h t _x13 _x3 _x26 _x17 _x6 _x15)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c7866 h t _x3 _x26 _x17 _x6 _x15)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c7863 h t _x26 _x17 _x6 _x15)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h6 : ¬ p 0 5 := fun t => c6 h t h1 h5 _x15 _x19 h4
  have h7 : ¬ p 0 7 := fun t => c246 h t h1 h5 _x15 _x19 h3
  have h8 : p 1 6 := Classical.byContradiction (fun t => c1019 h h6 _x2 _x17 t _x13 h0)
  have h9 : ¬ p 4 7 := fun t => c7704 h t h7 _x2 _x15 _x6 h4
  have h10 : p 2 3 := Classical.byContradiction (fun t => c1849 h h7 _x3 t _x17 _x26 h0)
  have h11 : ¬ p 4 6 := fun t => c2046 h h8 h5 h10 h4 h2 t
  exact c1907 h h6 _x2 _x17 h11 h9 h0
theorem c7870 (_x2 : ¬ p 0 2) (_x13 : ¬ p 1 7) (_x3 : ¬ p 0 3) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 5 := Classical.byContradiction (fun t => c7868 h t _x13 _x3 _x26 _x17 _x6 _x15)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c7863 h t _x26 _x17 _x6 _x15)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h2 _x6)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c1007 h _x2 t _x13 h0 _x26 _x17)
  have h5 : ¬ p 3 4 := fun t => c7869 h t _x2 _x13 _x3 _x26 _x17 _x6 _x15
  have h6 : p 4 7 := Classical.byContradiction (fun t => c1971 h _x6 _x3 h5 t h0 _x26)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c7704 h h6 t _x2 _x15 _x6 h2)
  exact c1182 h h7 h4 h3 h2 h1 h6
theorem c7871 (_x13 : ¬ p 1 7) (_x3 : ¬ p 0 3) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c7866 h t _x3 _x26 _x17 _x6 _x15)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c7863 h t _x26 _x17 _x6 _x15)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h2 _x6)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c7868 h t _x13 _x3 _x26 _x17 _x6 _x15)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c7870 h t _x13 _x3 _x26 _x17 _x6 _x15)
  have h7 : ¬ p 4 7 := fun t => c5619 h t h1 h3 _x26 h6
  have h8 : ¬ p 0 4 := fun t => c52 h t h6 h4 h3 h2 h5
  have h9 : ¬ p 0 7 := fun t => c1650 h t h6 _x15 h5 h2 h1
  have h10 : ¬ p 0 1 := fun t => c24 h h6 t h3 h2 h5 _x15
  have h11 : p 3 4 := Classical.byContradiction (fun t => c1971 h _x6 _x3 t h7 h0 _x26)
  have h12 : p 1 5 := Classical.byContradiction (fun t => c1479 h _x6 h8 h7 _x13 t _x26)
  have h13 : p 2 5 := Classical.byContradiction (fun t => c1939 h _x6 h8 h7 h0 t _x17)
  have h14 : p 2 3 := Classical.byContradiction (fun t => c1849 h h9 _x3 t _x17 _x26 h0)
  have h15 : p 4 6 := Classical.byContradiction (fun t => c1463 h h8 h10 _x13 h0 _x26 t)
  have h16 : p 1 6 := Classical.byContradiction (fun t => c1455 h h8 h10 t _x26 h0 h7)
  exact c2150 h h16 h12 h13 h14 h11 h15
theorem c7872 (_x2 : p 0 2) (_x3 : ¬ p 0 3) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c7866 h t _x3 _x26 _x17 _x6 _x15)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c7863 h t _x26 _x17 _x6 _x15)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c7871 h t _x3 _x26 _x17 _x6 _x15)
  have h4 : ¬ p 4 5 := fun t => c2178 h h3 h1 _x15 t h2 h0
  have h5 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h2 _x6)
  have h6 : ¬ p 4 7 := fun t => c5619 h t h0 h5 _x26 _x2
  have h7 : ¬ p 0 5 := fun t => c538 h t _x2 h1 h3 h0 h2
  have h8 : p 2 3 := Classical.byContradiction (fun t => c7856 h t h7 h4 h0 h3 _x2 _x3 _x26 h1 _x17 _x6)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c1947 h _x6 h7 h4 h6 t _x17)
  have h10 : p 4 6 := Classical.byContradiction (fun t => c7439 h t h5 h9 h2 _x6 _x3 _x17 h8)
  have h11 : ¬ p 3 6 := fun t => c2318 h h3 h5 t h10 _x15 h9
  exact c7789 h h6 h3 h11 h9 _x26 h5 _x2 _x6
theorem c7873 (_x25 : ¬ p 4 7) (_x2 : ¬ p 0 2) (_x23 : ¬ p 4 5) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x8 : p 1 2) (_x17 : ¬ p 2 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 4 := Classical.byContradiction (fun t => c1911 h t _x2 _x17 _x26 h0 _x25)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1909 h t _x2 _x17 _x26 _x23 _x25)
  exact c354 h h2 h1 _x15 _x8 _x9 _x22
theorem c7874 (_x3 : ¬ p 0 3) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 5 := Classical.byContradiction (fun t => c7863 h t _x26 _x17 _x6 _x15)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h1 _x6)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c7866 h t _x3 _x26 _x17 _x6 _x15)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c7871 h t _x3 _x26 _x17 _x6 _x15)
  have h6 : ¬ p 4 5 := fun t => c2178 h h5 h3 _x15 t h1 h4
  have h7 : ¬ p 0 2 := fun t => c7872 h t _x3 _x26 _x17 _x6 _x15
  have h8 : p 3 4 := Classical.byContradiction (fun t => c1559 h _x3 h7 _x17 _x26 h6 t)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c7873 h t h7 h6 h4 h2 _x26 h3 _x17 _x15)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c7704 h h9 t h7 _x15 _x6 h1)
  have h11 : ¬ p 1 5 := fun t => c2182 h t h3 _x15 h9 h4 h1
  have h12 : ¬ p 2 5 := fun t => c2186 h h5 h3 t h1 h8 h9
  have h13 : ¬ p 0 4 := fun t => c354 h h10 t _x15 h3 h2 h4
  have h14 : ¬ p 0 1 := fun t => c246 h h10 t h3 _x15 h8 h4
  have h15 : p 1 4 := Classical.byContradiction (fun t => c755 h h13 h7 _x17 _x26 h11 t)
  have h16 : p 4 6 := Classical.byContradiction (fun t => c699 h h13 h14 h11 h12 _x17 t)
  have h17 : p 2 7 := Classical.byContradiction (fun t => c1927 h _x6 h13 h6 h0 t _x17)
  have h18 : p 3 6 := Classical.byContradiction (fun t => c1591 h h13 _x3 t _x17 h12 h6)
  exact c2300 h h15 h3 h17 h4 h18 h16
theorem c7875 (_x25 : p 4 7) (_x3 : p 0 3) (_x20 : p 3 5) (_x8 : p 1 2) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c7704 h _x25 t h0 _x15 _x6 _x20)
  exact c326 h h2 _x3 h1 _x8 _x15 _x25
end A5.SixCert
