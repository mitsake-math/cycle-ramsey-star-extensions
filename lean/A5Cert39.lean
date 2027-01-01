import A5Cert38
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c7876 (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c7863 h t _x26 _x17 _x6 _x15)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h2 _x6)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c7874 h t _x26 _x17 _x6 _x15)
  have h5 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h6 : ¬ p 4 7 := fun t => c7875 h t h4 h2 h1 _x6 _x15
  have h7 : p 0 4 := Classical.byContradiction (fun t => c1911 h t h5 _x17 _x26 h0 h6)
  have h8 : ¬ p 0 5 := fun t => c114 h t h7 _x15 h1 h3 h2
  have h9 : ¬ p 1 5 := fun t => c106 h h7 h4 h2 t h1 _x15
  have h10 : ¬ p 2 7 := fun t => c332 h h7 h4 h3 _x13 t _x15
  have h11 : ¬ p 3 7 := fun t => c346 h h7 h4 t _x13 h1 _x15
  have h12 : p 3 6 := Classical.byContradiction (fun t => c1843 h h8 h5 h10 h11 t _x26)
  have h13 : p 1 6 := Classical.byContradiction (fun t => c1027 h _x6 h5 h10 h0 h9 t)
  have h14 : p 0 1 := Classical.byContradiction (fun t => c991 h _x6 t h9 h0 h10 _x17)
  have h15 : p 2 3 := Classical.byContradiction (fun t => c1827 h _x6 h5 t h11 h0 _x26)
  exact c162 h h7 h14 h13 h12 h15 _x15
theorem c7877 (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c7863 h t _x26 _x17 _x6 _x15)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h2 _x6)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c7874 h t _x26 _x17 _x6 _x15)
  have h5 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h6 : ¬ p 4 7 := fun t => c7875 h t h4 h2 h1 _x6 _x15
  have h7 : p 0 4 := Classical.byContradiction (fun t => c1911 h t h5 _x17 _x26 h0 h6)
  have h8 : ¬ p 1 5 := fun t => c106 h h7 h4 h2 t h1 _x15
  have h9 : ¬ p 0 5 := fun t => c114 h t h7 _x15 h1 h3 h2
  have h10 : ¬ p 1 7 := fun t => c7876 h t _x26 _x17 _x6 _x15
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1021 h t h5 _x17 _x26 h8 h10)
  have h12 : p 2 7 := Classical.byContradiction (fun t => c1023 h _x6 h5 t h10 h8 _x26)
  have h13 : p 1 6 := Classical.byContradiction (fun t => c1019 h h9 h5 _x17 t h10 h0)
  have h14 : p 4 6 := Classical.byContradiction (fun t => c1907 h h9 h5 _x17 t h6 h0)
  have h15 : p 0 1 := Classical.byContradiction (fun t => c1007 h h5 t h10 h0 _x26 _x17)
  exact c926 h h11 h15 h13 h14 _x15 h12
theorem c7878 (_x5 : ¬ p 0 5) (_x22 : ¬ p 3 7) (_x4 : p 0 4) (_x13 : ¬ p 1 7) (_x3 : p 0 3) (_x8 : p 1 2) (_x17 : ¬ p 2 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 1 6 := Classical.byContradiction (fun t => c1019 h _x5 h1 _x17 t _x13 h0)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c1835 h _x5 h1 _x17 t _x22 h0)
  exact c226 h _x4 _x3 h3 h2 _x8 _x15
theorem c7879 (_x1 : p 0 1) (_x18 : p 2 7) (_x4 : p 0 4) (_x13 : ¬ p 1 7) (_x9 : p 1 3) (_x3 : p 0 3) (_x26 : p 5 6) (_x8 : p 1 2) (_x17 : ¬ p 2 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 3 7 := fun t => c262 h _x4 _x1 _x9 t _x18 _x15
  have h1 : p 0 5 := Classical.byContradiction (fun t => c7878 h t h0 _x4 _x13 _x3 _x8 _x17 _x15)
  have h2 : ¬ p 3 5 := fun t => c114 h h1 _x4 _x15 _x8 _x9 t
  have h3 : ¬ p 4 6 := fun t => c676 h h1 _x1 _x8 _x15 t _x26
  have h4 : ¬ p 1 6 := fun t => c768 h h1 _x4 _x15 _x8 t _x26
  have h5 : ¬ p 4 5 := fun t => c86 h h1 _x3 _x9 _x8 _x15 t
  exact c2563 h _x13 h4 h3 h5 h2 h0
theorem c7880 (_x18 : p 2 7) (_x4 : p 0 4) (_x13 : ¬ p 1 7) (_x9 : p 1 3) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h4 : ¬ p 4 7 := fun t => c328 h _x4 _x3 _x9 h3 _x18 t
  have h5 : ¬ p 0 1 := fun t => c7879 h t _x18 _x4 _x13 _x9 _x3 h2 h3 _x17 _x15
  have h6 : p 4 6 := Classical.byContradiction (fun t => c935 h h1 h5 _x13 h4 t _x17)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c1005 h _x6 h5 _x13 h0 t _x17)
  have h8 : ¬ p 3 5 := fun t => c2064 h _x9 h3 _x15 h6 h2 t
  have h9 : ¬ p 1 5 := fun t => c1112 h _x4 _x3 _x9 t h2 h6
  have h10 : ¬ p 2 3 := fun t => c1568 h _x4 _x3 t h7 h2 h6
  have h11 : ¬ p 0 7 := fun t => c1934 h t _x4 h6 h2 h7 _x18
  exact c545 h h11 h1 h10 h8 h9 _x13
theorem c7882 (_x11 : p 1 5) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : p 1 3) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h4 : ¬ p 4 6 := fun t => c1112 h _x4 _x3 _x9 _x11 h2 t
  have h5 : ¬ p 3 5 := fun t => c106 h _x4 _x3 t _x11 h3 _x15
  have h6 : p 4 5 := Classical.byContradiction (fun t => c1917 h _x6 h1 _x18 h0 t h4)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c1845 h _x6 h1 _x18 h0 h5 t)
  exact c2060 h _x9 h3 _x15 h6 h2 h7
theorem c7883 (_x4 : p 0 4) (_x13 : ¬ p 1 7) (_x9 : p 1 3) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h4 : ¬ p 2 7 := fun t => c7880 h t _x4 _x13 _x9 _x3 _x17 _x6 _x15
  have h5 : ¬ p 1 5 := fun t => c7882 h t h4 _x4 _x9 _x3 _x17 _x6 _x15
  have h6 : p 0 5 := Classical.byContradiction (fun t => c1031 h _x6 t h5 _x13 h4 _x17)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c1027 h _x6 h1 h4 h0 h5 t)
  exact c768 h h6 _x4 _x15 h3 h7 h2
theorem c7884 (_x18 : ¬ p 2 7) (_x4 : ¬ p 0 4) (_x9 : p 1 3) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c1927 h _x6 _x4 t h0 _x18 _x17)
  have h5 : ¬ p 3 6 := fun t => c2060 h _x9 h3 _x15 h4 h2 t
  have h6 : ¬ p 0 5 := fun t => c86 h t _x3 _x9 h3 _x15 h4
  have h7 : p 3 5 := Classical.byContradiction (fun t => c1845 h _x6 h1 _x18 h0 t h5)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c1931 h h6 _x4 t _x17 _x18 h0)
  exact c2064 h _x9 h3 _x15 h8 h2 h7
theorem c7885 (_x20 : p 3 5) (_x12 : p 1 6) (_x5 : ¬ p 0 5) (_x18 : p 2 7) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h3 : ¬ p 4 6 := fun t => c2064 h _x9 h2 _x15 t h1 _x20
  have h4 : ¬ p 3 4 := fun t => c2054 h _x12 h2 _x15 t _x20 h1
  have h5 : ¬ p 3 7 := fun t => c2370 h _x12 h2 _x18 t _x20 h1
  exact c2025 h _x6 _x5 h0 h5 h4 h3
theorem c7886 (_x24 : ¬ p 4 6) (_x20 : ¬ p 3 5) (_x5 : ¬ p 0 5) (_x18 : p 2 7) (_x4 : ¬ p 0 4) (_x13 : ¬ p 1 7) (_x3 : p 0 3) (_x26 : p 5 6) (_x8 : p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 1 6 := Classical.byContradiction (fun t => c1019 h _x5 h1 _x17 t _x13 h0)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c1617 h _x5 _x4 _x24 _x17 t _x20)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c1553 h _x5 h1 _x17 _x24 t _x20)
  have h5 : p 4 7 := Classical.byContradiction (fun t => c1907 h _x5 h1 _x17 _x24 t h0)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c1497 h _x6 _x5 h0 _x13 t _x24)
  have h7 : ¬ p 4 5 := fun t => c2042 h h2 _x8 h3 h4 t _x26
  have h8 : ¬ p 0 1 := fun t => c274 h _x3 t h6 h5 _x18 h3
  exact c1461 h _x6 h8 _x13 h0 h7 _x24
theorem c7887 (_x5 : ¬ p 0 5) (_x13 : ¬ p 1 7) (_x9 : p 1 3) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 4 := fun t => c7883 h t _x13 _x9 _x3 _x17 _x6 _x15
  have h2 : p 2 7 := Classical.byContradiction (fun t => c7884 h t h1 _x9 _x3 _x17 _x6 _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c1019 h _x5 h3 _x17 t _x13 h0)
  have h7 : ¬ p 3 5 := fun t => c7885 h t h6 _x5 h2 _x9 _x17 _x6 _x15
  have h8 : p 4 6 := Classical.byContradiction (fun t => c7886 h t h7 _x5 h2 h1 _x13 _x3 h4 h5 _x17 _x6)
  have h9 : ¬ p 3 7 := fun t => c2320 h h6 _x9 t h2 _x15 h8
  have h10 : p 3 6 := Classical.byContradiction (fun t => c1835 h _x5 h3 _x17 t h9 h0)
  have h11 : p 1 4 := Classical.byContradiction (fun t => c1267 h _x5 h1 t _x13 h9 h7)
  have h12 : ¬ p 0 7 := fun t => c1790 h t _x3 h10 h8 _x15 h2
  have h13 : ¬ p 4 7 := fun t => c2304 h _x9 h5 h2 t h8 h10
  have h14 : ¬ p 4 5 := fun t => c2060 h _x9 h5 _x15 t h4 h10
  have h15 : ¬ p 2 5 := fun t => c2124 h h11 _x9 h10 h4 t _x15
  exact c1959 h h12 _x6 _x17 h15 h14 h13
theorem c7888 (_x7 : ¬ p 0 7) (_x20 : p 3 5) (_x6 : ¬ p 0 6) (_x25 : ¬ p 4 7) (_x2 : ¬ p 0 2) (_x22 : p 3 7) (_x26 : p 5 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 1 5 := fun t => c7716 h t _x26 _x6 _x22 _x25 _x7 _x2 _x15 _x20
  exact c7721 h h0 _x26 _x6 _x25 _x7 _x15 _x20
theorem c7889 (_x13 : ¬ p 1 7) (_x9 : p 1 3) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h4 : ¬ p 0 4 := fun t => c7883 h t _x13 _x9 _x3 _x17 _x6 _x15
  have h5 : p 2 7 := Classical.byContradiction (fun t => c7884 h t h4 _x9 _x3 _x17 _x6 _x15)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c7887 h t _x13 _x9 _x3 _x17 _x6 _x15)
  have h7 : ¬ p 4 5 := fun t => c86 h h6 _x3 _x9 h3 _x15 t
  have h8 : p 1 6 := Classical.byContradiction (fun t => c1471 h _x6 h4 h7 h0 _x13 t)
  have h9 : ¬ p 2 3 := fun t => c456 h h6 _x3 t h3 h8 h2
  have h10 : ¬ p 0 7 := fun t => c1038 h t h6 h2 h8 h3 h5
  have h11 : p 3 5 := Classical.byContradiction (fun t => c1615 h _x6 h4 h7 t h9 _x17)
  have h12 : p 3 7 := Classical.byContradiction (fun t => c1643 h h4 h1 h9 t h0 h7)
  have h13 : ¬ p 4 7 := fun t => c7704 h t h10 h1 _x15 _x6 h11
  exact c7888 h h10 h11 _x6 h13 h1 h12 h2 _x15
theorem c7890 (_x20 : p 3 5) (_x9 : p 1 3) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 7 := Classical.byContradiction (fun t => c7889 h t _x9 _x3 _x17 _x6 _x15)
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h5 : ¬ p 4 6 := fun t => c2064 h _x9 h4 _x15 t h3 _x20
  have h6 : ¬ p 4 7 := fun t => c7875 h t _x3 _x20 h4 _x6 _x15
  have h7 : p 0 5 := Classical.byContradiction (fun t => c1907 h t h2 _x17 h5 h6 h0)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c1903 h _x6 h2 t h0 h6 h5)
  have h9 : ¬ p 0 4 := fun t => c114 h h7 t _x15 h4 _x9 _x20
  have h10 : ¬ p 2 7 := fun t => c572 h h7 _x3 _x9 h1 t h8
  exact c7884 h h10 h9 _x9 _x3 _x17 _x6 _x15
theorem c7891 (_x4 : ¬ p 0 4) (_x25 : ¬ p 4 7) (_x9 : p 1 3) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 5 := fun t => c7890 h t _x9 _x3 _x17 _x6 _x15
  have h2 : p 1 7 := Classical.byContradiction (fun t => c7889 h t _x9 _x3 _x17 _x6 _x15)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c7884 h t _x4 _x9 _x3 _x17 _x6 _x15)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c1939 h _x6 _x4 _x25 h0 t _x17)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c2011 h _x6 _x4 _x25 h0 h1 t)
  exact c2390 h h2 _x9 h6 h3 h5 h4
theorem c7892 (_x4 : p 0 4) (_x9 : p 1 3) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 5 := fun t => c7890 h t _x9 _x3 _x17 _x6 _x15
  have h2 : p 1 7 := Classical.byContradiction (fun t => c7889 h t _x9 _x3 _x17 _x6 _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h5 : ¬ p 2 7 := fun t => c332 h _x4 _x3 _x9 h2 t _x15
  have h6 : ¬ p 1 5 := fun t => c7882 h t h5 _x4 _x9 _x3 _x17 _x6 _x15
  have h7 : p 3 6 := Classical.byContradiction (fun t => c1845 h _x6 h3 h5 h0 h1 t)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c1027 h _x6 h3 h5 h0 h6 t)
  exact c226 h _x4 _x3 h7 h8 h4 _x15
theorem c7893 (_x9 : p 1 3) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c7889 h t _x9 _x3 _x17 _x6 _x15)
  have h5 : ¬ p 3 5 := fun t => c7890 h t _x9 _x3 _x17 _x6 _x15
  have h6 : ¬ p 0 4 := fun t => c7892 h t _x9 _x3 _x17 _x6 _x15
  have h7 : p 2 7 := Classical.byContradiction (fun t => c7884 h t h6 _x9 _x3 _x17 _x6 _x15)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c7891 h h6 t _x9 _x3 _x17 _x6 _x15)
  have h9 : ¬ p 0 7 := fun t => c326 h t _x3 _x9 h3 _x15 h8
  have h10 : p 3 6 := Classical.byContradiction (fun t => c1833 h h9 h1 _x17 t h5 h0)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c1885 h h9 _x6 _x17 t h5 h0)
  have h12 : ¬ p 4 6 := fun t => c2318 h h4 _x9 h10 t _x15 h7
  have h13 : ¬ p 2 5 := fun t => c2390 h h4 _x9 h10 h2 t h7
  have h14 : ¬ p 1 6 := fun t => c2346 h h4 t h10 h11 _x15 h8
  have h15 : ¬ p 1 5 := fun t => c2408 h h4 t h2 h10 h11 h7
  exact c743 h h6 h1 h13 h15 h14 h12
theorem c7894 (_x12 : ¬ p 1 6) (_x21 : p 3 6) (_x18 : p 2 7) (_x4 : ¬ p 0 4) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x9 : ¬ p 1 3) (_x2 : ¬ p 0 2) (_x26 : p 5 6) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c433 h _x6 _x2 t _x20 _x9 _x12)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c197 h _x4 _x2 _x17 _x12 _x9 t)
  exact c2622 h _x18 h0 _x26 _x21 h1 _x25
theorem c7895 (_x21 : p 3 6) (_x18 : p 2 7) (_x4 : ¬ p 0 4) (_x13 : p 1 7) (_x25 : p 4 7) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 1 3 := fun t => c7893 h t _x3 _x17 _x6 _x15
  have h1 : ¬ p 3 5 := fun t => c7670 h h0 _x15 t _x6
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c7894 h t _x21 _x18 _x4 _x25 h1 h0 h2 h3 _x17 _x6)
  have h5 : ¬ p 4 5 := fun t => c2496 h _x13 h4 h3 t _x15 _x18
  have h6 : ¬ p 2 3 := fun t => c2346 h _x13 h4 _x21 t _x15 _x25
  exact c1615 h _x6 _x4 h5 h1 h6 _x17
theorem c7896 (_x18 : p 2 7) (_x4 : ¬ p 0 4) (_x13 : p 1 7) (_x25 : p 4 7) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 3 := fun t => c7893 h t _x3 _x17 _x6 _x15
  have h2 : ¬ p 3 5 := fun t => c7670 h h1 _x15 t _x6
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h6 : ¬ p 3 6 := fun t => c7895 h t _x18 _x4 _x13 _x25 _x3 _x17 _x6 _x15
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1833 h t h3 _x17 h6 h2 h0)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c1551 h _x4 h3 _x17 h6 h2 t)
  have h9 : ¬ p 3 4 := fun t => c344 h h7 _x3 t _x15 h5 _x13
  have h10 : ¬ p 1 6 := fun t => c2496 h _x13 t h4 h8 _x15 _x18
  exact c197 h _x4 h3 _x17 h10 h1 h9
theorem c7897 (_x4 : ¬ p 0 4) (_x13 : p 1 7) (_x25 : p 4 7) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 3 := fun t => c7893 h t _x3 _x17 _x6 _x15
  have h2 : ¬ p 3 5 := fun t => c7670 h h1 _x15 t _x6
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h5 : ¬ p 2 7 := fun t => c7896 h t _x4 _x13 _x25 _x3 _x17 _x6 _x15
  have h6 : p 4 5 := Classical.byContradiction (fun t => c1927 h _x6 _x4 t h0 h5 _x17)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c1677 h _x4 h3 h5 h0 h2 t)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c2383 h t h1 h2 h0 h5 _x17)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c499 h h3 t h1 h2 h0 h5)
  exact c1104 h _x3 h9 h8 h4 h6 h7
theorem c7898 (_x13 : p 1 7) (_x25 : p 4 7) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 3 := fun t => c7893 h t _x3 _x17 _x6 _x15
  have h2 : ¬ p 3 5 := fun t => c7670 h h1 _x15 t _x6
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c7897 h t _x13 _x25 _x3 _x17 _x6 _x15)
  have h7 : ¬ p 3 7 := fun t => c346 h h6 _x3 t _x13 h5 _x15
  have h8 : ¬ p 2 3 := fun t => c336 h h6 _x3 t h5 _x13 _x25
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1883 h _x6 t h0 h7 h8 _x17)
  have h10 : ¬ p 1 6 := fun t => c768 h h9 h6 _x15 h5 t h4
  have h11 : ¬ p 2 5 := fun t => c898 h h9 h6 _x25 _x13 h5 t
  exact c433 h _x6 h3 h11 h2 h1 h10
theorem c7899 (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x25 : p 4 7) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 7 := fun t => c7898 h t _x25 _x3 _x17 _x6 _x15
  have h2 : ¬ p 1 3 := fun t => c7893 h t _x3 _x17 _x6 _x15
  have h3 : ¬ p 3 5 := fun t => c7670 h h2 _x15 t _x6
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c2383 h _x12 h2 h3 h0 t _x17)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c1015 h _x6 h4 t h0 h1 _x12)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c2413 h h1 _x12 _x17 t h3 h0)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c1019 h t h4 _x17 _x12 h1 h0)
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1429 h t _x6 _x12 h2 h3 h0)
  have h12 : ¬ p 1 5 := fun t => c900 h h10 _x4 _x25 h7 h6 t
  have h13 : ¬ p 4 6 := fun t => c1952 h h11 h10 h5 t _x15 h7
  have h14 : ¬ p 3 6 := fun t => c1596 h _x4 _x3 t h5 h8 _x15
  have h15 : ¬ p 4 5 := fun t => c1686 h h11 _x3 h9 h8 t _x25
  have h16 : ¬ p 3 7 := fun t => c1740 h h10 _x4 _x25 t h9 h8
  exact c2545 h h1 h12 h15 h13 h14 h16
theorem c7900 (_x4 : p 0 4) (_x25 : p 4 7) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 7 := fun t => c7898 h t _x25 _x3 _x17 _x6 _x15
  have h2 : ¬ p 1 3 := fun t => c7893 h t _x3 _x17 _x6 _x15
  have h3 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c7899 h t _x4 _x25 _x3 _x17 _x6 _x15)
  have h6 : ¬ p 3 6 := fun t => c226 h _x4 _x3 t h5 h4 _x15
  have h7 : ¬ p 0 5 := fun t => c768 h t _x4 _x15 h4 h5 h3
  exact c1425 h _x6 h7 h0 h1 h2 h6
theorem c7901 (_x5 : ¬ p 0 5) (_x12 : p 1 6) (_x4 : ¬ p 0 4) (_x13 : ¬ p 1 7) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x9 : ¬ p 1 3) (_x2 : ¬ p 0 2) (_x8 : p 1 2) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 7 := Classical.byContradiction (fun t => c557 h _x5 _x2 t _x13 _x9 _x20)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c1425 h _x6 _x5 h0 _x13 _x9 t)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c1271 h _x5 _x4 t _x9 _x13 h0)
  exact c2302 h _x12 _x8 h1 _x25 h3 h2
theorem c7902 (_x12 : p 1 6) (_x4 : ¬ p 0 4) (_x13 : ¬ p 1 7) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x9 : ¬ p 1 3) (_x3 : p 0 3) (_x26 : p 5 6) (_x8 : p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 0 5 := Classical.byContradiction (fun t => c7901 h t _x12 _x4 _x13 _x25 _x20 _x9 h1 _x8 _x6)
  have h3 : ¬ p 2 3 := fun t => c456 h h2 _x3 t _x8 _x12 _x26
  have h4 : p 0 7 := Classical.byContradiction (fun t => c667 h t _x6 _x17 h3 _x9 _x13)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c1615 h _x6 _x4 t _x20 h3 _x17)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c527 h h1 t _x13 h0 _x20 h3)
  exact c1454 h h4 h6 _x12 _x26 h5 _x25
theorem c7903 (_x25 : p 4 7) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 3 := fun t => c7893 h t _x3 _x17 _x6 _x15
  have h2 : ¬ p 3 5 := fun t => c7670 h h1 _x15 t _x6
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h6 : ¬ p 1 7 := fun t => c7898 h t _x25 _x3 _x17 _x6 _x15
  have h7 : ¬ p 0 4 := fun t => c7900 h t _x25 _x3 _x17 _x6 _x15
  have h8 : ¬ p 1 6 := fun t => c7902 h t h7 h6 _x25 h2 h1 _x3 h4 h5 _x17 _x6
  have h9 : p 2 7 := Classical.byContradiction (fun t => c2383 h h8 h1 h2 h0 t _x17)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c1015 h _x6 h3 t h0 h6 h8)
  have h11 : p 0 5 := Classical.byContradiction (fun t => c1019 h t h3 _x17 h8 h6 h0)
  have h12 : p 3 4 := Classical.byContradiction (fun t => c197 h h7 h3 _x17 h8 h1 t)
  exact c1700 h h11 _x3 h12 _x25 h9 h10
theorem c7904 (_x4 : ¬ p 0 4) (_x25 : ¬ p 4 7) (_x20 : ¬ p 3 5) (_x9 : ¬ p 1 3) (_x3 : p 0 3) (_x26 : p 5 6) (_x8 : p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 1 := Classical.byContradiction (fun t => c1183 h _x4 t _x9 _x20 h0 _x25)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c1939 h _x6 _x4 _x25 h0 t _x17)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c2011 h _x6 _x4 _x25 h0 _x20 t)
  exact c368 h _x3 h1 _x8 h2 _x26 h3
theorem c7905 (_x24 : ¬ p 4 6) (_x4 : p 0 4) (_x25 : ¬ p 4 7) (_x20 : ¬ p 3 5) (_x9 : ¬ p 1 3) (_x2 : ¬ p 0 2) (_x26 : p 5 6) (_x8 : p 1 2) (_x17 : ¬ p 2 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 6 := Classical.byContradiction (fun t => c2503 h t _x9 _x20 h0 _x25 _x24)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c1907 h t _x2 _x17 _x24 _x25 h0)
  exact c768 h h2 _x4 _x15 _x8 h1 _x26
theorem c7906 (_x16 : p 2 5) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : ¬ p 1 3 := fun t => c7893 h t _x3 _x17 _x6 _x15
  have h5 : ¬ p 3 5 := fun t => c7670 h h4 _x15 t _x6
  have h6 : ¬ p 4 7 := fun t => c7903 h t _x3 _x17 _x6 _x15
  have h7 : p 0 4 := Classical.byContradiction (fun t => c7904 h t h6 h5 h4 _x3 h2 h1 _x17 _x6)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c7905 h t h7 h6 h5 h4 h3 h2 h1 _x17 _x15)
  have h9 : ¬ p 3 6 := fun t => c1596 h h7 _x3 t h2 _x16 _x15
  have h10 : ¬ p 0 1 := fun t => c680 h h7 t h1 _x16 h2 h8
  have h11 : p 2 7 := Classical.byContradiction (fun t => c1845 h _x6 h3 t h0 h5 h9)
  have h12 : p 1 5 := Classical.byContradiction (fun t => c391 h h3 h10 t h5 h9 _x17)
  have h13 : p 1 7 := Classical.byContradiction (fun t => c1389 h _x6 h10 t h0 h5 h9)
  exact c2480 h h13 h12 h2 h8 _x15 h11
theorem c7907 (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : ¬ p 1 3 := fun t => c7893 h t _x3 _x17 _x6 _x15
  have h5 : ¬ p 3 5 := fun t => c7670 h h4 _x15 t _x6
  have h6 : ¬ p 4 7 := fun t => c7903 h t _x3 _x17 _x6 _x15
  have h7 : p 0 4 := Classical.byContradiction (fun t => c7904 h t h6 h5 h4 _x3 h1 h2 _x17 _x6)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c7905 h t h7 h6 h5 h4 h3 h1 h2 _x17 _x15)
  have h9 : ¬ p 2 5 := fun t => c7906 h t _x3 _x17 _x6 _x15
  have h10 : p 0 1 := Classical.byContradiction (fun t => c377 h _x6 t h4 h5 h9 _x17)
  have h11 : ¬ p 3 6 := fun t => c128 h _x3 h10 h2 _x15 h8 t
  have h12 : p 2 7 := Classical.byContradiction (fun t => c1845 h _x6 h3 t h0 h5 h11)
  have h13 : p 1 7 := Classical.byContradiction (fun t => c2385 h t h4 h11 _x17 h9 h0)
  have h14 : p 1 5 := Classical.byContradiction (fun t => c429 h _x6 h3 h9 t h4 h11)
  exact c2480 h h13 h14 h1 h8 _x15 h12
theorem c7908 (_x1 : p 0 1) (_x24 : p 4 6) (_x2 : ¬ p 0 2) (_x16 : ¬ p 2 5) (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c7907 h t _x17 _x6 _x15
  have h2 : p 3 7 := Classical.byContradiction (fun t => c1867 h _x6 h1 t h0 _x16 _x17)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c1855 h _x6 h1 _x20 h0 t _x17)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h6 : ¬ p 0 5 := fun t => c676 h t _x1 h5 _x15 _x24 h4
  have h7 : ¬ p 1 3 := fun t => c262 h _x4 _x1 t h2 h3 _x15
  have h8 : ¬ p 3 4 := fun t => c250 h _x4 _x1 h5 h3 h2 t
  have h9 : p 1 6 := Classical.byContradiction (fun t => c437 h h6 _x2 _x17 t h7 _x20)
  have h10 : p 4 5 := Classical.byContradiction (fun t => c1577 h _x6 h1 h8 t _x16 _x17)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c1667 h h1 _x2 _x16 h0 t h8)
  exact c2442 h h9 h5 h3 h11 h10 h4
theorem c7909 (_x24 : p 4 6) (_x2 : ¬ p 0 2) (_x16 : ¬ p 2 5) (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c7907 h t _x17 _x6 _x15
  have h2 : p 3 7 := Classical.byContradiction (fun t => c1867 h _x6 h1 t h0 _x16 _x17)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c1855 h _x6 h1 _x20 h0 t _x17)
  have h4 : ¬ p 0 1 := fun t => c7908 h t _x24 _x2 _x16 _x20 _x4 _x17 _x6 _x15
  have h5 : p 1 3 := Classical.byContradiction (fun t => c377 h _x6 h4 t _x20 _x16 _x17)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c399 h h1 h4 t _x17 _x16 _x20)
  exact c2320 h h6 h5 h2 h3 _x15 _x24
theorem c7910 (_x2 : ¬ p 0 2) (_x16 : ¬ p 2 5) (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c7907 h t _x17 _x6 _x15
  have h2 : p 3 7 := Classical.byContradiction (fun t => c1867 h _x6 h1 t h0 _x16 _x17)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c1855 h _x6 h1 _x20 h0 t _x17)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h6 : ¬ p 4 6 := fun t => c7909 h t _x2 _x16 _x20 _x4 _x17 _x6 _x15
  have h7 : p 4 5 := Classical.byContradiction (fun t => c1555 h h1 _x2 _x17 h6 t _x20)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c1975 h _x6 h1 _x20 h0 t h6)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c7839 h t h6 h2 _x2 h1 _x20 _x17 _x6 _x15)
  exact c2442 h h9 h5 h3 h8 h7 h4
theorem c7911 (_x25 : p 4 7) (_x2 : p 0 2) (_x16 : ¬ p 2 5) (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x8 : p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c1867 h _x6 _x3 t h0 _x16 _x17)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c1855 h _x6 _x3 _x20 h0 t _x17)
  have h3 : ¬ p 1 3 := fun t => c292 h _x4 _x2 _x8 t h1 _x25
  have h4 : p 0 1 := Classical.byContradiction (fun t => c377 h _x6 t h3 _x20 _x16 _x17)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c449 h _x6 _x3 h3 t _x16 _x17)
  have h6 : ¬ p 3 4 := fun t => c250 h _x4 h4 _x8 h2 h1 t
  have h7 : ¬ p 4 5 := fun t => c824 h _x2 h4 h5 t _x25 h2
  exact c1577 h _x6 _x3 h6 h7 _x16 _x17
theorem c7912 (_x16 : ¬ p 2 5) (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c7907 h t _x17 _x6 _x15
  have h2 : p 2 7 := Classical.byContradiction (fun t => c1855 h _x6 h1 _x20 h0 t _x17)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h5 : p 3 7 := Classical.byContradiction (fun t => c1867 h _x6 h1 t h0 _x16 _x17)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c7910 h t _x16 _x20 _x4 _x17 _x6 _x15)
  have h7 : ¬ p 4 7 := fun t => c7911 h t h6 _x16 _x20 _x4 h1 h4 _x17 _x6
  have h8 : p 4 6 := Classical.byContradiction (fun t => c1975 h _x6 h1 _x20 h0 h7 t)
  have h9 : ¬ p 1 5 := fun t => c728 h _x4 h6 h4 t h3 h8
  have h10 : ¬ p 3 6 := fun t => c1772 h _x4 h6 h2 h5 t h8
  have h11 : p 1 3 := Classical.byContradiction (fun t => c449 h _x6 h1 t h9 _x16 _x17)
  have h12 : p 3 4 := Classical.byContradiction (fun t => c2627 h _x17 _x16 h0 h7 t h10)
  have h13 : p 0 7 := Classical.byContradiction (fun t => c1857 h t h1 h10 _x17 _x16 h0)
  have h14 : p 0 1 := Classical.byContradiction (fun t => c387 h h1 t h9 _x16 _x17 h10)
  exact c258 h h13 h14 h11 h12 _x15 h2
theorem c7913 (_x22 : p 3 7) (_x14 : p 2 3) (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 5) (_x24 : p 4 6) (_x16 : p 2 5) (_x18 : p 2 7) (_x3 : ¬ p 0 3) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c2588 h _x16 _x14 _x22 t _x24 _x26
  have h2 : ¬ p 3 4 := fun t => c2624 h _x18 _x16 _x26 _x24 t _x22
  exact c1211 h _x3 _x1 _x11 h0 h1 h2
theorem c7914 (_x24 : p 4 6) (_x2 : p 0 2) (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 5 := Classical.byContradiction (fun t => c7912 h t _x20 _x4 _x17 _x6 _x15)
  have h2 : ¬ p 0 3 := fun t => c7907 h t _x17 _x6 _x15
  have h3 : p 2 7 := Classical.byContradiction (fun t => c1855 h _x6 h2 _x20 h0 t _x17)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h6 : ¬ p 1 5 := fun t => c728 h _x4 _x2 h5 t h4 _x24
  have h7 : ¬ p 0 1 := fun t => c680 h _x4 t h5 h1 h4 _x24
  have h8 : ¬ p 0 7 := fun t => c1934 h t _x4 _x24 h4 h1 h3
  have h9 : p 2 3 := Classical.byContradiction (fun t => c389 h _x6 h7 h6 _x20 t _x17)
  have h10 : ¬ p 3 7 := fun t => c7913 h t h9 h7 h6 _x24 h1 h3 h2 h4
  have h11 : p 1 6 := Classical.byContradiction (fun t => c1411 h _x6 h2 h10 h0 h6 t)
  have h12 : ¬ p 0 5 := fun t => c768 h t _x4 _x15 h5 h11 h4
  have h13 : ¬ p 1 4 := fun t => c748 h _x4 _x2 h1 h4 h11 t
  have h14 : ¬ p 1 3 := fun t => c184 h _x4 _x2 h9 t h11 _x24
  have h15 : ¬ p 4 5 := fun t => c732 h _x4 _x2 h5 h11 h4 t
  exact c1293 h h8 h12 h15 h13 h14 h10
theorem c7915 (_x22 : ¬ p 3 7) (_x24 : ¬ p 4 6) (_x2 : p 0 2) (_x18 : p 2 7) (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x26 : p 5 6) (_x8 : p 1 2) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c1975 h _x6 _x3 _x20 h0 t _x24)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c1989 h _x6 _x3 _x22 h0 t _x24)
  have h3 : ¬ p 1 6 := fun t => c2442 h t _x8 _x18 h1 h2 _x26
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1399 h _x6 _x3 _x20 h0 t h3)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c1411 h _x6 _x3 _x22 h0 t h3)
  exact c872 h _x4 _x2 _x18 h4 h5 h2
theorem c7916 (_x11 : p 1 5) (_x21 : ¬ p 3 6) (_x25 : p 4 7) (_x2 : p 0 2) (_x16 : p 2 5) (_x18 : p 2 7) (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 1 := fun t => c820 h _x4 t _x11 _x16 _x18 _x25
  have h2 : ¬ p 1 7 := fun t => c864 h _x4 _x2 _x16 _x11 t _x25
  exact c1389 h _x6 h1 h2 h0 _x20 _x21
theorem c7917 (_x2 : p 0 2) (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 5 := Classical.byContradiction (fun t => c7912 h t _x20 _x4 _x17 _x6 _x15)
  have h2 : ¬ p 0 3 := fun t => c7907 h t _x17 _x6 _x15
  have h3 : p 2 7 := Classical.byContradiction (fun t => c1855 h _x6 h2 _x20 h0 t _x17)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h6 : ¬ p 4 6 := fun t => c7914 h t _x2 _x20 _x4 _x17 _x6 _x15
  have h7 : p 4 7 := Classical.byContradiction (fun t => c1975 h _x6 h2 _x20 h0 t h6)
  have h8 : p 3 7 := Classical.byContradiction (fun t => c7915 h t h6 _x2 h3 _x20 _x4 h2 h4 h5 _x6)
  have h9 : ¬ p 1 3 := fun t => c292 h _x4 _x2 h5 t h8 h7
  have h10 : ¬ p 3 6 := fun t => c2610 h h1 _x15 h7 h8 t h4
  have h11 : ¬ p 1 5 := fun t => c7916 h t h10 h7 _x2 h1 h3 _x20 _x4 _x6
  have h12 : p 4 5 := Classical.byContradiction (fun t => c1109 h _x6 h2 h9 h11 t h6)
  have h13 : ¬ p 1 6 := fun t => c2442 h t h5 h3 h7 h12 h4
  have h14 : ¬ p 1 7 := fun t => c7854 h h12 h8 h6 t h9 _x2 h2 _x20 h5 _x17 _x6
  exact c1399 h _x6 h2 _x20 h0 h14 h13
theorem c7918 (_x24 : ¬ p 4 6) (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c7917 h t _x20 _x4 _x17 _x6 _x15
  have h2 : p 2 5 := Classical.byContradiction (fun t => c7912 h t _x20 _x4 _x17 _x6 _x15)
  have h3 : ¬ p 0 3 := fun t => c7907 h t _x17 _x6 _x15
  have h4 : p 2 7 := Classical.byContradiction (fun t => c1855 h _x6 h3 _x20 h0 t _x17)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c1555 h h3 h1 _x17 _x24 t _x20)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c1975 h _x6 h3 _x20 h0 t _x24)
  have h9 : ¬ p 1 6 := fun t => c2442 h t h6 h4 h8 h7 h5
  have h10 : p 1 5 := Classical.byContradiction (fun t => c439 h h3 h1 _x17 h9 t _x20)
  have h11 : p 1 7 := Classical.byContradiction (fun t => c1399 h _x6 h3 _x20 h0 t h9)
  have h12 : ¬ p 3 7 := fun t => c7839 h h9 _x24 t h1 h3 _x20 _x17 _x6 _x15
  have h13 : ¬ p 0 1 := fun t => c820 h _x4 t h10 h2 h4 h8
  have h14 : ¬ p 0 5 := fun t => c900 h t _x4 h8 h4 h6 h10
  have h15 : ¬ p 0 7 := fun t => c894 h t _x4 h7 h10 h6 h4
  have h16 : p 3 4 := Classical.byContradiction (fun t => c1097 h h14 h13 h9 _x24 t _x20)
  have h17 : p 2 3 := Classical.byContradiction (fun t => c609 h h15 h13 h9 _x17 t h12)
  exact c2280 h h11 h10 h7 h16 h17 h4
theorem c7919 (_x11 : p 1 5) (_x5 : ¬ p 0 5) (_x14 : p 2 3) (_x21 : p 3 6) (_x24 : p 4 6) (_x16 : p 2 5) (_x18 : p 2 7) (_x3 : ¬ p 0 3) (_x26 : p 5 6) (_x8 : p 1 2) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 1 7 := fun t => c2480 h t _x11 _x26 _x24 _x15 _x18
  have h1 : ¬ p 1 3 := fun t => c2122 h _x11 t _x21 _x24 _x15 _x16
  have h2 : ¬ p 4 7 := fun t => c2444 h _x11 _x8 _x18 t _x24 _x26
  have h3 : ¬ p 4 5 := fun t => c2050 h _x11 _x8 _x14 _x21 _x24 t
  exact c1233 h _x5 _x3 h1 h0 h2 h3
theorem c7920 (_x25 : ¬ p 4 7) (_x12 : p 1 6) (_x11 : ¬ p 1 5) (_x14 : p 2 3) (_x1 : ¬ p 0 1) (_x16 : p 2 5) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c1199 h _x3 _x1 t _x25 h0 _x20)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c1211 h _x3 _x1 _x11 h0 _x25 t)
  exact c2134 h _x12 h1 h2 _x14 _x16 _x26
theorem c7921 (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c7907 h t _x17 _x6 _x15
  have h2 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c1855 h _x6 h1 _x20 h0 t _x17)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c7912 h t _x20 _x4 _x17 _x6 _x15)
  have h6 : ¬ p 0 2 := fun t => c7917 h t _x20 _x4 _x17 _x6 _x15
  have h7 : p 4 6 := Classical.byContradiction (fun t => c7918 h t _x20 _x4 _x17 _x6 _x15)
  have h8 : ¬ p 0 1 := fun t => c680 h _x4 t h3 h5 h2 h7
  have h9 : ¬ p 0 7 := fun t => c1934 h t _x4 h7 h2 h5 h4
  have h10 : p 3 6 := Classical.byContradiction (fun t => c1833 h h9 h6 _x17 t _x20 h0)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c1885 h h9 _x6 _x17 t _x20 h0)
  have h12 : ¬ p 0 5 := fun t => c1620 h t _x4 h7 h10 h11 h5
  have h13 : ¬ p 1 5 := fun t => c7919 h t h12 h11 h10 h7 h5 h4 h1 h2 h3 _x15
  have h14 : p 1 6 := Classical.byContradiction (fun t => c439 h h1 h6 _x17 t h13 _x20)
  have h15 : p 4 7 := Classical.byContradiction (fun t => c7920 h t h14 h13 h11 h8 h5 _x20 h1 h2)
  have h16 : ¬ p 1 3 := fun t => c2304 h t h3 h4 h15 h7 h10
  have h17 : ¬ p 4 5 := fun t => c2582 h h4 h11 h10 h2 t h15
  have h18 : ¬ p 1 4 := fun t => c2464 h h14 t h15 h4 h5 h2
  have h19 : p 3 7 := Classical.byContradiction (fun t => c1293 h h9 h12 h17 h18 h16 t)
  exact c7913 h h19 h11 h8 h13 h7 h5 h4 h1 h2
theorem c7922 (_x2 : ¬ p 0 2) (_x4 : p 0 4) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c7921 h t _x4 _x17 _x6 _x15)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h2 _x6)
  have h4 : ¬ p 0 5 := fun t => c114 h t _x4 _x15 h1 h3 h2
  have h5 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h6 : ¬ p 4 6 := fun t => c2064 h h3 h1 _x15 t h5 h2
  have h7 : ¬ p 0 3 := fun t => c7907 h t _x17 _x6 _x15
  have h8 : p 4 7 := Classical.byContradiction (fun t => c1907 h h4 _x2 _x17 h6 t h0)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c7704 h h8 t _x2 _x15 _x6 h2)
  have h10 : ¬ p 3 7 := fun t => c354 h h9 _x4 _x15 h1 h3 t
  have h11 : p 4 5 := Classical.byContradiction (fun t => c1989 h _x6 h7 h10 h0 t h6)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c1835 h h4 _x2 _x17 t h10 h0)
  exact c2060 h h3 h1 _x15 h11 h5 h12
theorem c7923 (_x4 : p 0 4) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c7907 h t _x17 _x6 _x15
  have h2 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c7921 h t _x4 _x17 _x6 _x15)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h4 _x6)
  have h6 : ¬ p 4 6 := fun t => c2064 h h5 h3 _x15 t h2 h4
  have h7 : ¬ p 0 5 := fun t => c114 h t _x4 _x15 h3 h5 h4
  have h8 : p 0 2 := Classical.byContradiction (fun t => c7922 h t _x4 _x17 _x6 _x15)
  have h9 : ¬ p 4 5 := fun t => c52 h _x4 h8 h3 h5 h4 t
  have h10 : p 3 7 := Classical.byContradiction (fun t => c1989 h _x6 h1 t h0 h9 h6)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c1569 h h7 h1 t _x17 h6 h9)
  have h12 : ¬ p 4 7 := fun t => c292 h _x4 h8 h3 h5 h10 t
  have h13 : ¬ p 2 7 := fun t => c7439 h h6 h5 t h4 _x6 h1 _x17 h11
  exact c1947 h _x6 h7 h9 h12 h13 _x17
theorem c7924 (_x5 : ¬ p 0 5) (_x25 : ¬ p 4 7) (_x20 : p 3 5) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h4 : ¬ p 4 6 := fun t => c2064 h h1 h3 _x15 t h2 _x20
  have h5 : ¬ p 0 4 := fun t => c7923 h t _x17 _x6 _x15
  have h6 : ¬ p 0 3 := fun t => c7907 h t _x17 _x6 _x15
  have h7 : p 2 7 := Classical.byContradiction (fun t => c1931 h _x5 h5 h4 _x17 t h0)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1979 h _x5 h6 t h4 _x25 h0)
  have h9 : ¬ p 2 3 := fun t => c7439 h h4 h1 h7 _x20 _x6 h6 _x17 t
  have h10 : ¬ p 4 5 := fun t => c2060 h h1 h3 _x15 t h2 h8
  exact c1569 h _x5 h6 h9 _x17 h4 h10
theorem c7925 (_x25 : ¬ p 4 7) (_x2 : p 0 2) (_x20 : p 3 5) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h1 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h3 : ¬ p 4 6 := fun t => c2064 h h0 h2 _x15 t h1 _x20
  have h4 : ¬ p 0 4 := fun t => c7923 h t _x17 _x6 _x15
  have h5 : ¬ p 0 3 := fun t => c7907 h t _x17 _x6 _x15
  have h6 : p 0 5 := Classical.byContradiction (fun t => c7924 h t _x25 _x20 _x17 _x6 _x15)
  have h7 : ¬ p 3 6 := fun t => c412 h h6 _x2 h2 h0 t h1
  have h8 : ¬ p 1 4 := fun t => c70 h h6 _x2 _x15 t h0 _x20
  have h9 : p 2 7 := Classical.byContradiction (fun t => c1787 h h4 h5 h7 _x17 t _x25)
  have h10 : ¬ p 2 3 := fun t => c7458 h h0 _x15 h9 h8 _x17 t _x6 _x20
  have h11 : ¬ p 0 7 := fun t => c598 h t h6 _x20 h0 h2 h9
  exact c1777 h h11 h5 h10 _x17 h3 _x25
theorem c7926 (_x5 : p 0 5) (_x2 : p 0 2) (_x20 : p 3 5) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c7925 h t _x2 _x20 _x17 _x6 _x15)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h3 : ¬ p 0 4 := fun t => c7923 h t _x17 _x6 _x15
  have h4 : ¬ p 0 3 := fun t => c7907 h t _x17 _x6 _x15
  have h5 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h7 : ¬ p 3 6 := fun t => c412 h _x5 _x2 h6 h2 t h5
  have h8 : ¬ p 1 4 := fun t => c70 h _x5 _x2 _x15 t h2 _x20
  have h9 : ¬ p 3 7 := fun t => c1654 h _x5 _x2 _x15 h1 t _x20
  have h10 : p 2 5 := Classical.byContradiction (fun t => c1867 h _x6 h4 h9 h0 t _x17)
  have h11 : p 1 7 := Classical.byContradiction (fun t => c1343 h _x6 h3 h8 t h9 h7)
  exact c2230 h h11 h2 _x20 h10 _x15 h1
theorem c7927 (_x2 : p 0 2) (_x20 : p 3 5) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h4 : ¬ p 4 6 := fun t => c2064 h h1 h3 _x15 t h2 _x20
  have h5 : ¬ p 0 4 := fun t => c7923 h t _x17 _x6 _x15
  have h6 : ¬ p 0 3 := fun t => c7907 h t _x17 _x6 _x15
  have h7 : p 4 7 := Classical.byContradiction (fun t => c7925 h t _x2 _x20 _x17 _x6 _x15)
  have h8 : ¬ p 0 5 := fun t => c7926 h t _x2 _x20 _x17 _x6 _x15
  have h9 : p 2 7 := Classical.byContradiction (fun t => c1931 h h8 h5 h4 _x17 t h0)
  have h10 : ¬ p 2 3 := fun t => c7439 h h4 h1 h9 _x20 _x6 h6 _x17 t
  have h11 : ¬ p 4 5 := fun t => c2204 h h1 h3 h9 h7 t _x20
  exact c1569 h h8 h6 h10 _x17 h4 h11
theorem c7928 (_x5 : ¬ p 0 5) (_x25 : p 4 7) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x20 : p 3 5) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x8 : p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 7 := Classical.byContradiction (fun t => c1931 h _x5 _x4 _x24 _x17 t h0)
  have h2 : ¬ p 2 3 := fun t => c7439 h _x24 _x9 h1 _x20 _x6 _x3 _x17 t
  have h3 : ¬ p 4 5 := fun t => c2204 h _x9 _x8 h1 _x25 t _x20
  exact c1569 h _x5 _x3 h2 _x17 _x24 h3
theorem c7929 (_x25 : p 4 7) (_x20 : p 3 5) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 2 := fun t => c7927 h t _x20 _x17 _x6 _x15
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h5 : ¬ p 4 6 := fun t => c2064 h h2 h4 _x15 t h3 _x20
  have h6 : ¬ p 0 4 := fun t => c7923 h t _x17 _x6 _x15
  have h7 : ¬ p 0 3 := fun t => c7907 h t _x17 _x6 _x15
  have h8 : p 0 7 := Classical.byContradiction (fun t => c7704 h _x25 t h1 _x15 _x6 _x20)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c7928 h t _x25 h5 h2 _x20 h6 h7 h4 _x17 _x6)
  have h10 : ¬ p 1 4 := fun t => c1290 h h8 h9 _x20 h2 t _x25
  have h11 : ¬ p 2 7 := fun t => c598 h h8 h9 _x20 h2 h4 t
  have h12 : ¬ p 1 5 := fun t => c902 h h8 h9 t h4 _x15 _x25
  exact c875 h h6 h1 h11 h0 h12 h10
theorem c7930 (_x20 : p 3 5) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c7907 h t _x17 _x6 _x15
  have h2 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 _x20 _x6)
  have h5 : ¬ p 4 6 := fun t => c2064 h h4 h3 _x15 t h2 _x20
  have h6 : ¬ p 0 2 := fun t => c7927 h t _x20 _x17 _x6 _x15
  have h7 : ¬ p 4 7 := fun t => c7929 h t _x20 _x17 _x6 _x15
  have h8 : p 2 5 := Classical.byContradiction (fun t => c1903 h _x6 h6 t h0 h7 h5)
  have h9 : p 3 7 := Classical.byContradiction (fun t => c1767 h h1 h6 _x17 h5 h7 t)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c1907 h t h6 _x17 h5 h7 h0)
  have h11 : p 0 7 := Classical.byContradiction (fun t => c7888 h t _x20 _x6 h7 h6 h9 h2 _x15)
  exact c594 h h11 h10 h8 h3 h4 h9
theorem c7931 (_x5 : p 0 5) (_x25 : ¬ p 4 7) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 4 := fun t => c7923 h t _x17 _x6 _x15
  have h2 : p 2 5 := Classical.byContradiction (fun t => c1939 h _x6 h1 _x25 h0 t _x17)
  have h3 : ¬ p 0 3 := fun t => c7907 h t _x17 _x6 _x15
  have h4 : ¬ p 3 5 := fun t => c7930 h t _x17 _x6 _x15
  have h5 : p 4 6 := Classical.byContradiction (fun t => c1975 h _x6 h3 h4 h0 _x25 t)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c1855 h _x6 h3 h4 h0 t _x17)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h9 : ¬ p 0 7 := fun t => c1952 h t _x5 h7 h5 _x15 h6
  have h10 : ¬ p 0 1 := fun t => c676 h _x5 t h8 _x15 h5 h7
  have h11 : p 2 3 := Classical.byContradiction (fun t => c1885 h h9 _x6 _x17 t h4 h0)
  have h12 : p 1 3 := Classical.byContradiction (fun t => c1183 h h1 h10 t h4 h0 _x25)
  have h13 : p 1 4 := Classical.byContradiction (fun t => c1199 h h3 h10 t _x25 h0 h4)
  exact c2096 h h13 h12 h11 h2 h7 h5
theorem c7932 (_x9 : p 1 3) (_x21 : p 3 6) (_x16 : p 2 5) (_x24 : p 4 6) (_x25 : ¬ p 4 7) (_x18 : p 2 7) (_x20 : ¬ p 3 5) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 1 7 := fun t => c2318 h t _x9 _x21 _x24 _x15 _x18
  have h1 : ¬ p 1 5 := fun t => c2122 h t _x9 _x21 _x24 _x15 _x16
  exact c1247 h _x4 _x3 _x20 h1 h0 _x25
theorem c7933 (_x25 : ¬ p 4 7) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 3 := fun t => c7907 h t _x17 _x6 _x15
  have h2 : ¬ p 3 5 := fun t => c7930 h t _x17 _x6 _x15
  have h3 : p 2 7 := Classical.byContradiction (fun t => c1855 h _x6 h1 h2 h0 t _x17)
  have h4 : ¬ p 0 4 := fun t => c7923 h t _x17 _x6 _x15
  have h5 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c1975 h _x6 h1 h2 h0 _x25 t)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c1939 h _x6 h4 _x25 h0 t _x17)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c2011 h _x6 h4 _x25 h0 h2 t)
  have h9 : ¬ p 0 5 := fun t => c7931 h t _x25 _x17 _x6 _x15
  have h10 : ¬ p 1 3 := fun t => c7932 h t h8 h7 h6 _x25 h3 h2 h4 h1 _x15
  have h11 : p 1 5 := Classical.byContradiction (fun t => c1231 h h4 h1 h10 t h0 _x25)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c1281 h h9 h4 _x25 t h10 h2)
  exact c2480 h h12 h11 h5 h6 _x15 h3
theorem c7934 (_x13 : ¬ p 1 7) (_x9 : ¬ p 1 3) (_x25 : p 4 7) (_x18 : p 2 7) (_x20 : ¬ p 3 5) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x26 : p 5 6) (_x8 : p 1 2) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 6 := Classical.byContradiction (fun t => c1399 h _x6 _x3 _x20 h0 _x13 t)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c1235 h _x4 _x3 _x9 _x13 h0 t)
  exact c2442 h h1 _x8 _x18 _x25 h2 _x26
theorem c7935 (_x24 : p 4 6) (_x13 : p 1 7) (_x9 : ¬ p 1 3) (_x25 : p 4 7) (_x18 : p 2 7) (_x3 : ¬ p 0 3) (_x26 : p 5 6) (_x8 : p 1 2) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 1 5 := fun t => c2444 h t _x8 _x18 _x25 _x24 _x26
  have h1 : ¬ p 2 5 := fun t => c2430 h _x13 _x8 t _x26 _x24 _x25
  exact c449 h _x6 _x3 _x9 h0 h1 _x17
theorem c7936 (_x9 : ¬ p 1 3) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c7933 h t _x17 _x6 _x15)
  have h2 : ¬ p 0 3 := fun t => c7907 h t _x17 _x6 _x15
  have h3 : ¬ p 3 5 := fun t => c7930 h t _x17 _x6 _x15
  have h4 : p 2 7 := Classical.byContradiction (fun t => c1855 h _x6 h2 h3 h0 t _x17)
  have h5 : ¬ p 0 4 := fun t => c7923 h t _x17 _x6 _x15
  have h6 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c7934 h t _x9 h1 h4 h3 h5 h2 h6 h7 _x6)
  have h9 : ¬ p 4 6 := fun t => c7935 h t h8 _x9 h1 h4 h2 h6 h7 _x17 _x6
  have h10 : p 2 5 := Classical.byContradiction (fun t => c1583 h h5 h2 h3 t _x17 h9)
  have h11 : ¬ p 1 6 := fun t => c2494 h h8 t h6 h10 _x15 h1
  have h12 : p 4 5 := Classical.byContradiction (fun t => c1159 h _x6 h5 t h3 _x9 h11)
  have h13 : p 0 7 := Classical.byContradiction (fun t => c1429 h t _x6 h11 _x9 h3 h0)
  have h14 : p 0 5 := Classical.byContradiction (fun t => c1161 h t h5 h9 h11 _x9 h3)
  exact c912 h h13 h14 h12 _x15 h7 h8
theorem c7937 (_x13 : p 1 7) (_x16 : p 2 5) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x25 : p 4 7) (_x18 : p 2 7) (_x20 : ¬ p 3 5) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x26 : p 5 6) (_x8 : p 1 2) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 6 := fun t => c2390 h _x13 _x9 t _x26 _x16 _x18
  have h2 : ¬ p 1 6 := fun t => c2494 h _x13 t _x26 _x16 _x15 _x25
  have h3 : p 0 7 := Classical.byContradiction (fun t => c2001 h t _x4 _x24 h1 _x20 h0)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c1127 h _x4 _x3 _x20 t h2 _x24)
  have h5 : ¬ p 3 7 := fun t => c2242 h h4 _x9 t _x25 _x15 _x16
  have h6 : ¬ p 0 5 := fun t => c902 h h3 t h4 _x8 _x15 _x25
  exact c2003 h h6 _x4 _x24 h1 h5 h0
theorem c7938 (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c7936 h t _x17 _x6 _x15)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c7933 h t _x17 _x6 _x15)
  have h3 : ¬ p 0 3 := fun t => c7907 h t _x17 _x6 _x15
  have h4 : ¬ p 3 5 := fun t => c7930 h t _x17 _x6 _x15
  have h5 : p 2 7 := Classical.byContradiction (fun t => c1855 h _x6 h3 h4 h0 t _x17)
  have h6 : ¬ p 0 4 := fun t => c7923 h t _x17 _x6 _x15
  have h7 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c1583 h h6 h3 h4 t _x17 _x24)
  have h10 : ¬ p 1 7 := fun t => c7937 h t h9 _x24 h1 h2 h5 h4 h6 h3 h7 h8 _x15
  have h11 : p 1 6 := Classical.byContradiction (fun t => c1399 h _x6 h3 h4 h0 h10 t)
  have h12 : p 1 4 := Classical.byContradiction (fun t => c1251 h h6 h3 h4 h0 h10 t)
  exact c2464 h h11 h12 h2 h5 h9 h7
theorem c7939 (_x16 : p 2 5) (_x10 : p 1 4) (_x24 : p 4 6) (_x25 : p 4 7) (_x18 : p 2 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x26 : p 5 6) (_x8 : p 1 2) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 7 := fun t => c2430 h t _x8 _x16 _x26 _x24 _x25
  have h2 : ¬ p 1 6 := fun t => c2464 h t _x10 _x25 _x18 _x16 _x26
  exact c1399 h _x6 _x3 _x20 h0 h1 h2
theorem c7940 (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 2 := Classical.byContradiction (fun t => c7823 h t _x17 _x15 _x6)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c7877 h t _x17 _x6 _x15)
  have h3 : ¬ p 0 3 := fun t => c7907 h t _x17 _x6 _x15
  have h4 : ¬ p 0 4 := fun t => c7923 h t _x17 _x6 _x15
  have h5 : ¬ p 3 5 := fun t => c7930 h t _x17 _x6 _x15
  have h6 : p 2 7 := Classical.byContradiction (fun t => c1855 h _x6 h3 h5 h0 t _x17)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c7933 h t _x17 _x6 _x15)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c7936 h t _x17 _x6 _x15)
  have h9 : p 4 6 := Classical.byContradiction (fun t => c7938 h t _x17 _x6 _x15)
  have h10 : ¬ p 1 5 := fun t => c2444 h t h1 h6 h7 h9 h2
  have h11 : ¬ p 3 6 := fun t => c2304 h h8 h1 h6 h7 h9 t
  have h12 : p 1 4 := Classical.byContradiction (fun t => c1145 h _x6 h4 t h10 h5 h11)
  have h13 : ¬ p 2 5 := fun t => c7939 h t h12 h9 h7 h6 h5 h3 h2 h1 _x6
  have h14 : p 3 7 := Classical.byContradiction (fun t => c1867 h _x6 h3 t h0 h13 _x17)
  have h15 : p 3 4 := Classical.byContradiction (fun t => c1609 h _x6 h4 t h5 h13 _x17)
  have h16 : p 0 7 := Classical.byContradiction (fun t => c1857 h t h3 h11 _x17 h13 h0)
  have h17 : p 0 1 := Classical.byContradiction (fun t => c387 h h3 t h10 h13 _x17 h11)
  exact c246 h h16 h17 h1 _x15 h15 h14
theorem c7941 (_x22 : ¬ p 3 7) (_x21 : ¬ p 3 6) (_x10 : p 1 4) (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x4 : ¬ p 0 4) (_x16 : ¬ p 2 5) (_x17 : p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 2 := Classical.byContradiction (fun t => c1831 h _x6 t _x16 h0 _x22 _x21)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c1999 h _x6 _x4 t h0 _x22 _x21)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c1375 h _x6 t _x11 h0 _x22 _x21)
  exact c692 h h1 h3 _x10 h2 _x26 _x17
theorem c7942 (_x21 : ¬ p 3 6) (_x10 : p 1 4) (_x8 : p 1 2) (_x26 : p 5 6) (_x18 : p 2 7) (_x4 : ¬ p 0 4) (_x16 : ¬ p 2 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x17 : p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 1 5 := fun t => c2444 h t _x8 _x18 _x25 _x24 _x26
  have h1 : p 3 7 := Classical.byContradiction (fun t => c7941 h t _x21 _x10 h0 _x26 _x4 _x16 _x17 _x6)
  have h2 : ¬ p 1 3 := fun t => c2296 h t _x8 _x17 _x24 _x25 h1
  have h3 : p 1 7 := Classical.byContradiction (fun t => c7934 h t h2 _x25 _x18 _x20 _x4 _x3 _x26 _x8 _x6)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c1157 h _x6 _x4 t h0 h2 _x21)
  exact c2438 h h3 _x8 _x17 _x26 h4 _x25
theorem c7943 (_x10 : p 1 4) (_x8 : p 1 2) (_x26 : p 5 6) (_x18 : p 2 7) (_x4 : ¬ p 0 4) (_x16 : ¬ p 2 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c2444 h t _x8 _x18 _x25 _x24 _x26
  have h2 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c7942 h t _x10 _x8 _x26 _x18 _x4 _x16 _x24 _x25 _x20 _x3 h2 _x6)
  have h4 : ¬ p 1 3 := fun t => c2304 h t _x8 _x18 _x25 _x24 h3
  have h5 : ¬ p 3 7 := fun t => c5557 h h3 h1 _x18 _x10 _x4 _x8 _x20 _x15 t _x3
  have h6 : p 1 7 := Classical.byContradiction (fun t => c7934 h t h4 _x25 _x18 _x20 _x4 _x3 _x26 _x8 _x6)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c1411 h _x6 _x3 h5 h0 h1 t)
  have h8 : ¬ p 4 5 := fun t => c2438 h h6 _x8 h2 _x26 t _x25
  have h9 : ¬ p 2 3 := fun t => c2336 h h6 _x10 _x24 h3 t _x18
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1733 h t _x4 h8 _x16 h9 h5)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c1187 h _x4 t h4 h5 h0 h8)
  exact c922 h h10 h11 h7 h2 _x15 _x25
theorem c7944 (_x8 : p 1 2) (_x26 : p 5 6) (_x18 : p 2 7) (_x4 : ¬ p 0 4) (_x16 : ¬ p 2 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 5 := fun t => c2444 h t _x8 _x18 _x25 _x24 _x26
  have h2 : ¬ p 1 4 := fun t => c7943 h t _x8 _x26 _x18 _x4 _x16 _x24 _x25 _x20 _x3 _x6 _x15
  have h3 : p 1 7 := Classical.byContradiction (fun t => c1251 h _x4 _x3 _x20 h0 t h2)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c1145 h _x6 _x4 h2 h1 _x20 t)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c99 h _x4 _x3 t _x16 h1 h2)
  exact c2282 h h3 _x8 h5 h4 _x24 _x25
theorem c7945 (_x21 : p 3 6) (_x12 : p 1 6) (_x10 : p 1 4) (_x8 : ¬ p 1 2) (_x18 : p 2 7) (_x16 : ¬ p 2 5) (_x25 : p 4 7) (_x3 : ¬ p 0 3) (_x17 : p 2 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 3 := fun t => c2316 h _x10 t _x21 _x17 _x18 _x25
  have h2 : ¬ p 3 7 := fun t => c2328 h _x12 _x10 _x15 _x18 t _x21
  have h3 : p 0 7 := Classical.byContradiction (fun t => c565 h t _x3 h1 _x8 _x16 h0)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c487 h _x3 t _x8 _x16 h0 h2)
  exact c922 h h3 h4 _x12 _x17 _x15 _x25
theorem c7946 (_x26 : p 5 6) (_x18 : p 2 7) (_x4 : ¬ p 0 4) (_x16 : ¬ p 2 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h1 : ¬ p 1 2 := fun t => c7944 h t _x26 _x18 _x4 _x16 _x24 _x25 _x20 _x3 _x6 _x15
  have h2 : p 1 4 := Classical.byContradiction (fun t => c107 h _x4 _x3 _x20 _x16 h1 t)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c463 h _x6 _x3 _x20 _x16 h1 t)
  have h4 : ¬ p 1 5 := fun t => c2466 h t h2 _x25 _x18 h0 _x26
  have h5 : ¬ p 3 6 := fun t => c7945 h t h3 h2 h1 _x18 _x16 _x25 _x3 h0 _x15
  have h6 : p 0 2 := Classical.byContradiction (fun t => c413 h _x6 t h1 h4 _x20 h5)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c365 h _x6 t h1 _x16 _x20 h5)
  exact c928 h h6 h7 h3 _x24 _x25 _x18
theorem c7947 (_x8 : ¬ p 1 2) (_x26 : ¬ p 5 6) (_x18 : p 2 7) (_x4 : ¬ p 0 4) (_x16 : ¬ p 2 5) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c445 h _x6 _x3 t _x8 _x16 _x26)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c463 h _x6 _x3 _x20 _x16 _x8 t)
  have h4 : ¬ p 3 7 := fun t => c2324 h h3 h2 t _x25 _x15 h1
  have h5 : ¬ p 3 4 := fun t => c2312 h h3 h2 t _x25 _x18 h1
  exact c1995 h _x6 _x4 h5 h4 h0 _x26
theorem c7948 (_x9 : p 1 3) (_x12 : p 1 6) (_x8 : p 1 2) (_x26 : ¬ p 5 6) (_x18 : p 2 7) (_x4 : ¬ p 0 4) (_x24 : p 4 6) (_x25 : p 4 7) (_x17 : p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 7 := fun t => c2296 h _x9 _x8 _x17 _x24 _x25 t
  have h2 : ¬ p 3 4 := fun t => c2312 h _x12 _x9 t _x25 _x18 _x17
  exact c1995 h _x6 _x4 h2 h1 h0 _x26
theorem c7949 (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x13 : p 1 7) (_x9 : ¬ p 1 3) (_x12 : p 1 6) (_x26 : ¬ p 5 6) (_x18 : p 2 7) (_x4 : ¬ p 0 4) (_x24 : p 4 6) (_x25 : p 4 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c1371 h _x6 t _x9 _x22 h0 _x26)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c1995 h _x6 _x4 t _x22 h0 _x26)
  have h4 : ¬ p 0 7 := fun t => c922 h t h2 _x12 h1 _x15 _x25
  have h5 : ¬ p 0 2 := fun t => c936 h t h2 _x13 _x25 _x24 h1
  have h6 : ¬ p 3 6 := fun t => c2330 h _x13 _x10 h3 t h1 _x18
  have h7 : ¬ p 2 3 := fun t => c2342 h _x13 _x12 h1 t h3 _x25
  exact c1825 h h4 h5 h7 h6 _x26 h0
theorem c7950 (_x12 : p 1 6) (_x18 : p 2 7) (_x4 : ¬ p 0 4) (_x16 : ¬ p 2 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c7946 h t _x18 _x4 _x16 _x24 _x25 _x20 _x3 _x6 _x15
  have h2 : p 1 2 := Classical.byContradiction (fun t => c7947 h t h1 _x18 _x4 _x16 _x25 _x20 _x3 _x6 _x15)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h4 : ¬ p 1 3 := fun t => c7948 h t _x12 h2 h1 _x18 _x4 _x24 _x25 h3 _x6
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1395 h _x6 _x3 h4 t h0 h1)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c1141 h _x6 _x4 t h4 _x20 h1)
  have h7 : p 3 7 := Classical.byContradiction (fun t => c7949 h t h6 h5 h4 _x12 h1 _x18 _x4 _x24 _x25 _x6 _x15)
  have h8 : ¬ p 2 3 := fun t => c2340 h _x12 h6 _x25 h7 t h3
  have h9 : ¬ p 3 4 := fun t => c2332 h _x12 h6 t h7 _x18 h3
  exact c1605 h _x6 _x4 h9 h8 _x16 h1
theorem c7951 (_x9 : ¬ p 1 3) (_x10 : p 1 4) (_x13 : p 1 7) (_x12 : ¬ p 1 6) (_x16 : ¬ p 2 5) (_x24 : p 4 6) (_x20 : ¬ p 3 5) (_x17 : p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 2 := Classical.byContradiction (fun t => c433 h _x6 t _x16 _x20 _x9 _x12)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1429 h t _x6 _x12 _x9 _x20 h0)
  exact c950 h h2 h1 _x17 _x24 _x10 _x13
theorem c7952 (_x18 : p 2 7) (_x4 : ¬ p 0 4) (_x16 : ¬ p 2 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h2 : ¬ p 5 6 := fun t => c7946 h t _x18 _x4 _x16 _x24 _x25 _x20 _x3 _x6 _x15
  have h3 : p 1 2 := Classical.byContradiction (fun t => c7947 h t h2 _x18 _x4 _x16 _x25 _x20 _x3 _x6 _x15)
  have h4 : ¬ p 1 6 := fun t => c7950 h t _x18 _x4 _x16 _x24 _x25 _x20 _x3 _x6 _x15
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1399 h _x6 _x3 _x20 h0 t h4)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c1131 h _x4 _x3 _x20 h2 h4 t)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c7951 h t h6 h5 h4 _x16 _x24 _x20 h1 _x6)
  have h8 : ¬ p 3 7 := fun t => c2296 h h7 h3 h1 _x24 _x25 t
  have h9 : ¬ p 3 4 := fun t => c2310 h h5 h7 t _x24 h1 _x18
  exact c1995 h _x6 _x4 h9 h8 h0 h2
theorem c7953 (_x12 : ¬ p 1 6) (_x14 : p 2 3) (_x22 : p 3 7) (_x26 : ¬ p 5 6) (_x4 : ¬ p 0 4) (_x24 : p 4 6) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x17 : p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 7 := Classical.byContradiction (fun t => c1399 h _x6 _x3 _x20 h0 t _x12)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c1131 h _x4 _x3 _x20 _x26 _x12 t)
  exact c2334 h h1 h2 _x24 _x17 _x14 _x22
theorem c7954 (_x26 : ¬ p 5 6) (_x4 : ¬ p 0 4) (_x16 : ¬ p 2 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 7 := fun t => c7952 h t _x4 _x16 _x24 _x25 _x20 _x3 _x6 _x15
  have h2 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h3 : p 3 7 := Classical.byContradiction (fun t => c1863 h _x6 _x3 t h1 _x16 _x26)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c1851 h _x6 _x3 t h1 h0 _x26)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c7953 h t h4 h3 _x26 _x4 _x24 _x20 _x3 h2 _x6)
  have h6 : ¬ p 1 3 := fun t => c2324 h h5 t h3 _x25 _x15 h2
  have h7 : ¬ p 1 2 := fun t => c2284 h h5 t h4 h3 _x25 _x24
  exact c445 h _x6 _x3 h6 h7 _x16 _x26
theorem c7955 (_x14 : p 2 3) (_x9 : ¬ p 1 3) (_x22 : p 3 7) (_x12 : p 1 6) (_x26 : p 5 6) (_x4 : ¬ p 0 4) (_x16 : ¬ p 2 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x3 : ¬ p 0 3) (_x17 : p 2 6) : False := by
  have h0 : ¬ p 4 5 := fun t => c2586 h _x17 _x14 _x22 _x25 t _x26
  have h1 : ¬ p 1 2 := fun t => c2284 h _x12 t _x14 _x22 _x25 _x24
  exact c87 h _x4 _x3 _x9 h1 _x16 h0
theorem c7956 (_x8 : ¬ p 1 2) (_x9 : ¬ p 1 3) (_x12 : p 1 6) (_x18 : ¬ p 2 7) (_x16 : ¬ p 2 5) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x17 : p 2 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 1 := Classical.byContradiction (fun t => c491 h _x3 t _x8 _x18 h0 _x20)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c565 h t _x3 _x9 _x8 _x16 h0)
  exact c922 h h2 h1 _x12 _x17 _x15 _x25
theorem c7957 (_x22 : p 3 7) (_x12 : p 1 6) (_x4 : ¬ p 0 4) (_x16 : ¬ p 2 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c7954 h t _x4 _x16 _x24 _x25 _x20 _x3 _x6 _x15)
  have h2 : ¬ p 2 7 := fun t => c7952 h t _x4 _x16 _x24 _x25 _x20 _x3 _x6 _x15
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h4 : ¬ p 1 3 := fun t => c2324 h _x12 t _x22 _x25 _x15 h3
  have h5 : ¬ p 2 3 := fun t => c7955 h t h4 _x22 _x12 h1 _x4 _x16 _x24 _x25 _x3 h3
  have h6 : p 4 5 := Classical.byContradiction (fun t => c1691 h _x4 _x3 h5 h2 h0 t)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c7956 h t h4 _x12 h2 _x16 _x25 _x20 _x3 h3 _x15)
  have h8 : ¬ p 3 6 := fun t => c2288 h _x12 h7 _x15 _x25 _x22 t
  have h9 : ¬ p 1 7 := fun t => c2438 h t h7 h3 h1 h6 _x25
  have h10 : p 0 2 := Classical.byContradiction (fun t => c1845 h _x6 t h2 h0 _x20 h8)
  have h11 : p 0 5 := Classical.byContradiction (fun t => c1881 h _x6 t h0 h2 h5 h8)
  have h12 : p 1 4 := Classical.byContradiction (fun t => c1251 h _x4 _x3 _x20 h0 h9 t)
  exact c724 h h11 h10 h7 h12 _x24 h1
theorem c7958 (_x9 : ¬ p 1 3) (_x23 : p 4 5) (_x12 : p 1 6) (_x26 : p 5 6) (_x18 : ¬ p 2 7) (_x4 : ¬ p 0 4) (_x16 : ¬ p 2 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x17 : p 2 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 2 := Classical.byContradiction (fun t => c7956 h t _x9 _x12 _x18 _x16 _x25 _x20 _x3 _x17 _x15)
  have h2 : ¬ p 1 7 := fun t => c2438 h t h1 _x17 _x26 _x23 _x25
  have h3 : p 0 2 := Classical.byContradiction (fun t => c555 h _x3 t _x16 h0 h2 _x9)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c571 h t _x3 _x9 h2 _x18 _x16)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c1251 h _x4 _x3 _x20 h0 h2 t)
  exact c724 h h4 h3 h1 h5 _x24 _x26
theorem c7959 (_x8 : p 1 2) (_x9 : p 1 3) (_x23 : p 4 5) (_x12 : p 1 6) (_x26 : p 5 6) (_x18 : ¬ p 2 7) (_x16 : ¬ p 2 5) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h1 : ¬ p 1 7 := fun t => c2438 h t _x8 h0 _x26 _x23 _x25
  have h2 : ¬ p 3 6 := fun t => c2060 h _x9 _x8 _x15 _x23 _x26 t
  have h3 : p 0 1 := Classical.byContradiction (fun t => c519 h _x3 t h1 _x18 _x16 _x20)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c1891 h t _x6 h2 _x20 _x16 _x18)
  exact c922 h h4 h3 _x12 h0 _x15 _x25
theorem c7960 (_x12 : p 1 6) (_x4 : ¬ p 0 4) (_x16 : ¬ p 2 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c7954 h t _x4 _x16 _x24 _x25 _x20 _x3 _x6 _x15)
  have h2 : ¬ p 2 7 := fun t => c7952 h t _x4 _x16 _x24 _x25 _x20 _x3 _x6 _x15
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h4 : ¬ p 3 7 := fun t => c7957 h t _x12 _x4 _x16 _x24 _x25 _x20 _x3 _x6 _x15
  have h5 : p 4 5 := Classical.byContradiction (fun t => c1711 h _x4 _x3 h4 h2 _x16 t)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c7958 h t h5 _x12 h1 h2 _x4 _x16 _x24 _x25 _x20 _x3 h3 _x15)
  have h7 : ¬ p 1 2 := fun t => c7959 h t h6 h5 _x12 h1 h2 _x16 _x25 _x20 _x3 _x6 _x15
  have h8 : p 0 1 := Classical.byContradiction (fun t => c491 h _x3 t h7 h2 h0 _x20)
  have h9 : ¬ p 0 7 := fun t => c922 h t h8 _x12 h3 _x15 _x25
  have h10 : p 1 7 := Classical.byContradiction (fun t => c583 h h9 _x3 _x20 _x16 h7 t)
  have h11 : p 1 5 := Classical.byContradiction (fun t => c581 h h9 _x3 _x20 t h7 h2)
  exact c2478 h h10 h11 h1 h3 _x15 _x25
theorem c7961 (_x4 : ¬ p 0 4) (_x16 : ¬ p 2 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h2 : ¬ p 2 7 := fun t => c7952 h t _x4 _x16 _x24 _x25 _x20 _x3 _x6 _x15
  have h3 : p 5 6 := Classical.byContradiction (fun t => c7954 h t _x4 _x16 _x24 _x25 _x20 _x3 _x6 _x15)
  have h4 : ¬ p 1 6 := fun t => c7960 h t _x4 _x16 _x24 _x25 _x20 _x3 _x6 _x15
  have h5 : p 1 2 := Classical.byContradiction (fun t => c463 h _x6 _x3 _x20 _x16 t h4)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c1399 h _x6 _x3 _x20 h0 t h4)
  have h7 : ¬ p 1 5 := fun t => c2478 h h6 t h3 h1 _x15 _x25
  have h8 : ¬ p 4 5 := fun t => c2438 h h6 h5 h1 h3 t _x25
  have h9 : p 0 2 := Classical.byContradiction (fun t => c1027 h _x6 t h2 h0 h7 h4)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1047 h t _x6 h4 h7 _x16 h2)
  have h11 : p 3 7 := Classical.byContradiction (fun t => c1411 h _x6 _x3 t h0 h7 h4)
  have h12 : p 1 3 := Classical.byContradiction (fun t => c1159 h _x6 _x4 h8 _x20 t h4)
  have h13 : p 1 4 := Classical.byContradiction (fun t => c1129 h _x6 _x3 _x20 h8 t h4)
  exact c310 h h10 h9 _x15 h13 h12 h11
theorem c7962 (_x12 : ¬ p 1 6) (_x16 : ¬ p 2 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 4 := Classical.byContradiction (fun t => c7961 h t _x16 _x24 _x25 _x20 _x3 _x6 _x15)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c463 h _x6 _x3 _x20 _x16 t _x12)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1399 h _x6 _x3 _x20 h0 t _x12)
  have h5 : ¬ p 0 7 := fun t => c968 h t h1 _x24 h2 h3 h4
  have h6 : p 1 3 := Classical.byContradiction (fun t => c1429 h h5 _x6 _x12 t _x20 h0)
  have h7 : ¬ p 2 3 := fun t => c2306 h h4 h6 t h2 _x24 _x25
  have h8 : ¬ p 3 6 := fun t => c2314 h h4 h6 t h2 _x15 _x25
  exact c1889 h h5 _x6 h8 h7 _x16 h0
theorem c7963 (_x13 : p 1 7) (_x9 : p 1 3) (_x12 : p 1 6) (_x4 : p 0 4) (_x16 : ¬ p 2 5) (_x25 : p 4 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h2 : ¬ p 3 7 := fun t => c2324 h _x12 _x9 t _x25 _x15 h1
  have h3 : ¬ p 0 2 := fun t => c948 h _x4 t h1 _x12 _x13 _x25
  have h4 : ¬ p 3 6 := fun t => c2314 h _x13 _x9 t h1 _x15 _x25
  exact c1831 h _x6 h3 _x16 h0 h2 h4
theorem c7964 (_x21 : ¬ p 3 6) (_x8 : p 1 2) (_x13 : ¬ p 1 7) (_x22 : ¬ p 3 7) (_x12 : p 1 6) (_x4 : p 0 4) (_x16 : ¬ p 2 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x17 : p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 2 := Classical.byContradiction (fun t => c1831 h _x6 t _x16 h0 _x22 _x21)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c1389 h _x6 t _x13 h0 _x20 _x21)
  have h3 : ¬ p 0 7 := fun t => c938 h t h1 _x8 _x12 _x24 _x25
  have h4 : ¬ p 2 7 := fun t => c924 h _x4 h2 _x12 _x17 t _x25
  exact c1891 h h3 _x6 _x21 _x20 _x16 h4
theorem c7965 (_x8 : p 1 2) (_x9 : p 1 3) (_x12 : p 1 6) (_x4 : p 0 4) (_x16 : ¬ p 2 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 1 7 := fun t => c7963 h t _x9 _x12 _x4 _x16 _x25 _x6 _x15
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h2 : ¬ p 3 7 := fun t => c2324 h _x12 _x9 t _x25 _x15 h1
  have h3 : p 3 6 := Classical.byContradiction (fun t => c7964 h t _x8 h0 h2 _x12 _x4 _x16 _x24 _x25 _x20 h1 _x6)
  have h4 : ¬ p 0 2 := fun t => c172 h _x4 t _x8 _x9 h3 _x24
  have h5 : ¬ p 0 1 := fun t => c142 h _x4 t _x9 h3 h1 _x15
  exact c523 h h4 h5 h0 h2 _x20 _x16
theorem c7966 (_x9 : p 1 3) (_x16 : ¬ p 2 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 6 := Classical.byContradiction (fun t => c7962 h t _x16 _x24 _x25 _x20 _x3 _x6 _x15)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c7961 h t _x16 _x24 _x25 _x20 _x3 _x6 _x15)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h4 : ¬ p 3 7 := fun t => c2324 h h1 _x9 t _x25 _x15 h3
  have h5 : ¬ p 1 7 := fun t => c7963 h t _x9 h1 h2 _x16 _x25 _x6 _x15
  have h6 : ¬ p 1 2 := fun t => c7965 h t _x9 h1 h2 _x16 _x24 _x25 _x20 _x6 _x15
  have h7 : p 0 7 := Classical.byContradiction (fun t => c583 h t _x3 _x20 _x16 h6 h5)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c487 h _x3 t h6 _x16 h0 h4)
  exact c922 h h7 h8 h1 h3 _x15 _x25
theorem c7967 (_x8 : ¬ p 1 2) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x12 : p 1 6) (_x16 : ¬ p 2 5) (_x25 : p 4 7) (_x3 : ¬ p 0 3) (_x17 : p 2 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c565 h t _x3 _x9 _x8 _x16 h0)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c487 h _x3 t _x8 _x16 h0 _x22)
  exact c922 h h1 h2 _x12 _x17 _x15 _x25
theorem c7968 (_x22 : ¬ p 3 7) (_x13 : ¬ p 1 7) (_x16 : ¬ p 2 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 3 := fun t => c7966 h t _x16 _x24 _x25 _x20 _x3 _x6 _x15
  have h2 : p 0 2 := Classical.byContradiction (fun t => c555 h _x3 t _x16 h0 _x13 h1)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c1395 h _x6 _x3 h1 _x13 h0 t)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c7962 h t _x16 _x24 _x25 _x20 _x3 _x6 _x15)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c7961 h t _x16 _x24 _x25 _x20 _x3 _x6 _x15)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c7967 h t _x22 h1 h4 _x16 _x25 _x3 h6 _x15)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c7964 h t h7 _x13 _x22 h4 h5 _x16 _x24 _x25 _x20 h6 _x6)
  have h9 : ¬ p 1 5 := fun t => c728 h h5 h2 h7 t h3 _x24
  have h10 : ¬ p 4 5 := fun t => c732 h h5 h2 h7 h4 h3 t
  have h11 : ¬ p 0 7 := fun t => c938 h t h2 h7 h4 _x24 _x25
  have h12 : ¬ p 3 4 := fun t => c178 h h5 h2 h7 h4 h8 t
  exact c1241 h h11 _x3 h12 h10 h9 _x13
theorem c7969 (_x13 : ¬ p 1 7) (_x16 : ¬ p 2 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 3 := fun t => c7966 h t _x16 _x24 _x25 _x20 _x3 _x6 _x15
  have h2 : p 1 6 := Classical.byContradiction (fun t => c7962 h t _x16 _x24 _x25 _x20 _x3 _x6 _x15)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c7961 h t _x16 _x24 _x25 _x20 _x3 _x6 _x15)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c1395 h _x6 _x3 h1 _x13 h0 t)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c555 h _x3 t _x16 h0 _x13 h1)
  have h7 : p 3 7 := Classical.byContradiction (fun t => c7968 h t _x13 _x16 _x24 _x25 _x20 _x3 _x6 _x15)
  have h8 : ¬ p 3 6 := fun t => c1764 h h3 h6 h4 t h7 _x25
  have h9 : p 0 1 := Classical.byContradiction (fun t => c1389 h _x6 t _x13 h0 _x20 h8)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c1425 h _x6 t h0 _x13 h1 h8)
  have h11 : ¬ p 0 7 := fun t => c922 h t h9 h2 h4 _x15 _x25
  have h12 : ¬ p 1 2 := fun t => c768 h h10 h3 _x15 t h2 h5
  exact c565 h h11 _x3 h1 h12 _x16 h0
theorem c7970 (_x22 : p 3 7) (_x8 : p 1 2) (_x7 : ¬ p 0 7) (_x13 : p 1 7) (_x12 : p 1 6) (_x16 : ¬ p 2 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 3 6 := fun t => c2288 h _x12 _x8 _x15 _x25 _x22 t
  have h2 : ¬ p 2 3 := fun t => c2350 h _x13 _x12 _x24 _x15 t _x22
  exact c1889 h _x7 _x6 h1 h2 _x16 h0
theorem c7971 (_x16 : ¬ p 2 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c7961 h t _x16 _x24 _x25 _x20 _x3 _x6 _x15)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c7962 h t _x16 _x24 _x25 _x20 _x3 _x6 _x15)
  have h4 : ¬ p 1 3 := fun t => c7966 h t _x16 _x24 _x25 _x20 _x3 _x6 _x15
  have h5 : p 1 7 := Classical.byContradiction (fun t => c7969 h t _x16 _x24 _x25 _x20 _x3 _x6 _x15)
  have h6 : ¬ p 0 2 := fun t => c948 h h2 t h1 h3 h5 _x25
  have h7 : ¬ p 0 7 := fun t => c962 h t h2 _x15 h1 h3 h5
  have h8 : p 1 2 := Classical.byContradiction (fun t => c565 h h7 _x3 h4 t _x16 h0)
  have h9 : ¬ p 3 7 := fun t => c7970 h t h8 h7 h5 h3 _x16 _x24 _x25 _x6 _x15
  have h10 : p 3 6 := Classical.byContradiction (fun t => c1831 h _x6 h6 _x16 h0 h9 t)
  have h11 : p 1 5 := Classical.byContradiction (fun t => c549 h h7 h6 _x16 t h4 h9)
  have h12 : ¬ p 2 3 := fun t => c2346 h h5 h3 h10 t _x15 _x25
  have h13 : ¬ p 5 6 := fun t => c2478 h h5 h11 t h1 _x15 _x25
  exact c1893 h h7 _x6 h13 _x16 h12 h9
theorem c7973 (_x18 : p 2 7) (_x14 : p 2 3) (_x1 : ¬ p 0 1) (_x21 : p 3 6) (_x26 : p 5 6) (_x8 : p 1 2) (_x22 : ¬ p 3 7) (_x12 : p 1 6) (_x25 : p 4 7) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 5 := fun t => c2442 h _x12 _x8 _x18 _x25 t _x26
  have h2 : ¬ p 1 4 := fun t => c2338 h _x12 t _x25 _x18 _x14 _x21
  exact c1195 h _x3 _x1 h2 h1 h0 _x22
theorem c7974 (_x2 : p 0 2) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x8 : p 1 2) (_x22 : ¬ p 3 7) (_x12 : p 1 6) (_x16 : p 2 5) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 1 4 := fun t => c748 h _x4 _x2 _x16 _x26 _x12 t
  have h1 : ¬ p 4 5 := fun t => c732 h _x4 _x2 _x8 _x12 _x26 t
  exact c1253 h _x5 _x3 _x22 _x13 h0 h1
theorem c7975 (_x4 : p 0 4) (_x13 : ¬ p 1 7) (_x8 : p 1 2) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x12 : p 1 6) (_x24 : p 4 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c1395 h _x6 _x3 _x9 _x13 h0 t)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c7971 h t _x24 _x25 _x20 _x3 _x6 _x15)
  have h3 : ¬ p 0 5 := fun t => c778 h t _x4 _x24 _x12 _x8 h2
  have h4 : p 3 6 := Classical.byContradiction (fun t => c1425 h _x6 h3 h0 _x13 _x9 t)
  have h5 : ¬ p 0 1 := fun t => c718 h _x4 t _x12 h1 h2 _x15
  have h6 : ¬ p 0 2 := fun t => c7974 h t h3 _x4 h1 _x13 _x8 _x22 _x12 h2 _x3
  have h7 : p 2 7 := Classical.byContradiction (fun t => c557 h h3 h6 t _x13 _x9 _x20)
  have h8 : ¬ p 2 3 := fun t => c7973 h h7 t h5 h4 h1 _x8 _x22 _x12 _x25 _x3
  exact c543 h h3 h6 h8 _x9 _x13 h0
theorem c7976 (_x2 : ¬ p 0 2) (_x18 : ¬ p 2 7) (_x23 : p 4 5) (_x4 : ¬ p 0 4) (_x8 : p 1 2) (_x13 : ¬ p 1 7) (_x9 : ¬ p 1 3) (_x12 : p 1 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c7901 h t _x12 _x4 _x13 _x25 _x20 _x9 _x2 _x8 _x6)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c499 h _x2 t _x9 _x20 h0 _x18)
  exact c710 h h2 h3 _x12 h1 _x15 _x23
theorem c7977 (_x4 : ¬ p 0 4) (_x8 : p 1 2) (_x13 : ¬ p 1 7) (_x9 : ¬ p 1 3) (_x12 : p 1 6) (_x16 : p 2 5) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c1395 h _x6 _x3 _x9 _x13 h0 t)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c1251 h _x4 _x3 _x20 h0 _x13 t)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c1235 h _x4 _x3 _x9 _x13 h0 t)
  have h4 : ¬ p 2 7 := fun t => c7934 h _x13 _x9 _x25 t _x20 _x4 _x3 h1 _x8 _x6
  have h5 : p 0 2 := Classical.byContradiction (fun t => c7976 h t h4 h3 _x4 _x8 _x13 _x9 _x12 _x25 _x20 _x6 _x15)
  have h6 : ¬ p 0 5 := fun t => c736 h t h5 _x15 h2 _x12 h1
  have h7 : p 3 4 := Classical.byContradiction (fun t => c1271 h h6 _x4 t _x9 _x13 h0)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1425 h _x6 h6 h0 _x13 _x9 t)
  exact c2070 h _x12 _x8 _x16 h3 h7 h8
theorem c7978 (_x8 : p 1 2) (_x13 : ¬ p 1 7) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x12 : p 1 6) (_x16 : p 2 5) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c1395 h _x6 _x3 _x9 _x13 h0 t)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c7977 h t _x8 _x13 _x9 _x12 _x16 _x25 _x20 _x3 _x6 _x15)
  have h3 : ¬ p 4 6 := fun t => c7975 h h2 _x13 _x8 _x22 _x9 _x12 t _x25 _x20 _x3 _x6 _x15
  have h4 : ¬ p 0 5 := fun t => c768 h t h2 _x15 _x8 _x12 h1
  have h5 : p 4 5 := Classical.byContradiction (fun t => c1989 h _x6 _x3 _x22 h0 t h3)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c2025 h _x6 h4 h0 _x22 t h3)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c1425 h _x6 h4 h0 _x13 _x9 t)
  exact c2070 h _x12 _x8 _x16 h5 h6 h7
theorem c7979 (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x2 : p 0 2) (_x8 : ¬ p 1 2) (_x13 : ¬ p 1 7) (_x9 : ¬ p 1 3) (_x12 : p 1 6) (_x25 : p 4 7) (_x3 : ¬ p 0 3) (_x17 : p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c1395 h _x6 _x3 _x9 _x13 h0 t)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c567 h _x5 _x3 _x9 _x8 t h0)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c575 h _x5 _x3 t _x8 _x13 h0)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c1425 h _x6 _x5 h0 _x13 _x9 t)
  have h5 : ¬ p 1 4 := fun t => c2338 h _x12 t _x25 h2 h3 h4
  have h6 : ¬ p 4 5 := fun t => c2582 h h2 h3 h4 h1 t _x25
  have h7 : ¬ p 3 7 := fun t => c1764 h _x4 _x2 _x17 h4 t _x25
  exact c1253 h _x5 _x3 h7 _x13 h5 h6
theorem c7980 (_x4 : p 0 4) (_x8 : ¬ p 1 2) (_x13 : ¬ p 1 7) (_x9 : ¬ p 1 3) (_x12 : p 1 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 2 := Classical.byContradiction (fun t => c539 h _x3 t _x8 _x13 h0 _x20)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c1395 h _x6 _x3 _x9 _x13 h0 t)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c7979 h t _x4 h1 _x8 _x13 _x9 _x12 _x25 _x3 h3 _x6)
  have h5 : ¬ p 1 5 := fun t => c772 h h4 _x4 _x15 h3 _x12 t
  have h6 : ¬ p 2 7 := fun t => c1938 h h4 _x4 _x25 t h3 h2
  have h7 : ¬ p 0 7 := fun t => c1950 h t h4 h2 h3 _x15 _x25
  exact c581 h h7 _x3 _x20 h5 _x8 h6
theorem c7981 (_x8 : ¬ p 1 2) (_x13 : ¬ p 1 7) (_x9 : ¬ p 1 3) (_x12 : p 1 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c1395 h _x6 _x3 _x9 _x13 h0 t)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c539 h _x3 t _x8 _x13 h0 _x20)
  have h3 : ¬ p 0 4 := fun t => c7980 h t _x8 _x13 _x9 _x12 _x25 _x20 _x3 _x6 _x15
  have h4 : p 1 4 := Classical.byContradiction (fun t => c1251 h h3 _x3 _x20 h0 _x13 t)
  have h5 : ¬ p 0 5 := fun t => c736 h t h2 _x15 h4 _x12 h1
  have h6 : p 2 7 := Classical.byContradiction (fun t => c567 h h5 _x3 _x9 _x8 t h0)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c575 h h5 _x3 t _x8 _x13 h0)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1425 h _x6 h5 h0 _x13 _x9 t)
  exact c2338 h _x12 h4 _x25 h6 h7 h8
theorem c7982 (_x4 : ¬ p 0 4) (_x13 : ¬ p 1 7) (_x9 : ¬ p 1 3) (_x12 : p 1 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 2 := Classical.byContradiction (fun t => c7981 h t _x13 _x9 _x12 _x25 _x20 _x3 _x6 _x15)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c1395 h _x6 _x3 _x9 _x13 h0 t)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c1235 h _x4 _x3 _x9 _x13 h0 t)
  have h4 : ¬ p 2 7 := fun t => c7934 h _x13 _x9 _x25 t _x20 _x4 _x3 h2 h1 _x6
  have h5 : ¬ p 2 5 := fun t => c7977 h _x4 h1 _x13 _x9 _x12 t _x25 _x20 _x3 _x6 _x15
  have h6 : p 0 1 := Classical.byContradiction (fun t => c519 h _x3 t _x13 h4 h5 _x20)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c7976 h t h4 h3 _x4 h1 _x13 _x9 _x12 _x25 _x20 _x6 _x15)
  exact c720 h h7 h6 _x12 h2 h3 _x15
theorem c7983 (_x13 : ¬ p 1 7) (_x9 : ¬ p 1 3) (_x12 : p 1 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c1395 h _x6 _x3 _x9 _x13 h0 t)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c7981 h t _x13 _x9 _x12 _x25 _x20 _x3 _x6 _x15)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c7982 h t _x13 _x9 _x12 _x25 _x20 _x3 _x6 _x15)
  have h4 : ¬ p 0 5 := fun t => c768 h t h3 _x15 h2 _x12 h1
  have h5 : p 3 6 := Classical.byContradiction (fun t => c1425 h _x6 h4 h0 _x13 _x9 t)
  have h6 : ¬ p 3 7 := fun t => c2288 h _x12 h2 _x15 _x25 t h5
  have h7 : ¬ p 2 5 := fun t => c7978 h h2 _x13 h6 _x9 _x12 t _x25 _x20 _x3 _x6 _x15
  have h8 : ¬ p 4 6 := fun t => c7975 h h3 _x13 h2 h6 _x9 _x12 t _x25 _x20 _x3 _x6 _x15
  have h9 : p 0 2 := Classical.byContradiction (fun t => c555 h _x3 t h7 h0 _x13 _x9)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c571 h h4 _x3 _x9 _x13 t h7)
  exact c7915 h h6 h8 h9 h10 _x20 h3 _x3 h1 h2 _x6
theorem c7984 (_x26 : p 5 6) (_x9 : ¬ p 1 3) (_x12 : p 1 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c7983 h t _x9 _x12 _x25 _x20 _x3 _x6 _x15)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h2 : ¬ p 1 5 := fun t => c2478 h h0 t _x26 h1 _x15 _x25
  have h3 : ¬ p 2 5 := fun t => c2494 h h0 _x12 _x26 t _x15 _x25
  have h4 : ¬ p 4 6 := fun t => c7971 h h3 t _x25 _x20 _x3 _x6 _x15
  have h5 : p 1 4 := Classical.byContradiction (fun t => c1125 h _x6 _x3 _x20 h2 t h4)
  have h6 : p 4 5 := Classical.byContradiction (fun t => c1109 h _x6 _x3 _x9 h2 t h4)
  have h7 : ¬ p 2 7 := fun t => c2454 h h0 h5 h6 _x26 h1 t
  have h8 : ¬ p 1 2 := fun t => c2438 h h0 t h1 _x26 h6 _x25
  exact c7956 h h8 _x9 _x12 h7 h3 _x25 _x20 _x3 h1 _x15
theorem c7988 (_x4 : ¬ p 0 4) (_x24 : p 4 6) (_x11 : ¬ p 1 5) (_x10 : p 1 4) (_x18 : p 2 7) (_x26 : ¬ p 5 6) (_x13 : p 1 7) (_x9 : ¬ p 1 3) (_x12 : p 1 6) (_x25 : p 4 7) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c1149 h _x6 _x4 t _x9 _x11 _x26)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c7949 h t _x10 _x13 _x9 _x12 _x26 _x18 _x4 _x24 _x25 _x6 _x15)
  exact c2344 h _x13 _x12 h0 _x15 h1 h2
theorem c7989 (_x11 : ¬ p 1 5) (_x23 : ¬ p 4 5) (_x18 : p 2 7) (_x26 : ¬ p 5 6) (_x13 : p 1 7) (_x9 : ¬ p 1 3) (_x12 : p 1 6) (_x25 : p 4 7) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c1105 h _x6 _x3 _x9 t _x23 _x26)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c1109 h _x6 _x3 _x9 _x11 _x23 t)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c7988 h t h3 _x11 h1 _x18 _x26 _x13 _x9 _x12 _x25 _x6 _x15)
  have h5 : ¬ p 0 2 := fun t => c948 h h4 t h2 _x12 _x13 _x25
  have h6 : ¬ p 0 7 := fun t => c962 h t h4 _x15 h2 _x12 _x13
  have h7 : p 2 3 := Classical.byContradiction (fun t => c541 h h6 h5 t _x9 _x11 h0)
  have h8 : p 3 7 := Classical.byContradiction (fun t => c1437 h h6 _x6 _x26 _x11 _x9 t)
  exact c2340 h _x12 h1 _x25 h8 h7 h2
theorem c7990 (_x16 : p 2 5) (_x18 : p 2 7) (_x9 : ¬ p 1 3) (_x12 : p 1 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c7984 h t _x9 _x12 _x25 _x20 _x3 _x6 _x15
  have h2 : p 1 7 := Classical.byContradiction (fun t => c7983 h t _x9 _x12 _x25 _x20 _x3 _x6 _x15)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h4 : ¬ p 4 5 := fun t => c2488 h h2 _x12 h3 _x16 t _x25
  have h5 : p 1 5 := Classical.byContradiction (fun t => c7989 h t h4 _x18 h1 h2 _x9 _x12 _x25 _x3 _x6 _x15)
  have h6 : ¬ p 4 6 := fun t => c2472 h _x12 h5 _x16 _x18 _x25 t
  have h7 : p 3 7 := Classical.byContradiction (fun t => c1989 h _x6 _x3 t h0 h4 h6)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c1061 h _x6 t _x9 _x20 h4 h6)
  have h9 : ¬ p 3 6 := fun t => c2398 h h2 h5 _x16 h3 t h7
  have h10 : ¬ p 0 7 := fun t => c922 h t h8 _x12 h3 _x15 _x25
  have h11 : ¬ p 0 4 := fun t => c924 h t h8 _x12 h3 _x18 _x25
  exact c2001 h h10 h11 h6 h9 _x20 h0
theorem c7991 (_x23 : ¬ p 4 5) (_x24 : ¬ p 4 6) (_x16 : ¬ p 2 5) (_x26 : ¬ p 5 6) (_x9 : ¬ p 1 3) (_x12 : p 1 6) (_x25 : p 4 7) (_x3 : ¬ p 0 3) (_x17 : p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c1105 h _x6 _x3 _x9 t _x23 _x26)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c1989 h _x6 _x3 t h0 _x23 _x24)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c1565 h _x6 _x3 t _x16 _x23 _x24)
  exact c2340 h _x12 h1 _x25 h2 h3 _x17
theorem c7992 (_x18 : p 2 7) (_x9 : ¬ p 1 3) (_x12 : p 1 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c7984 h t _x9 _x12 _x25 _x20 _x3 _x6 _x15
  have h2 : p 1 7 := Classical.byContradiction (fun t => c7983 h t _x9 _x12 _x25 _x20 _x3 _x6 _x15)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h4 : ¬ p 2 5 := fun t => c7990 h t _x18 _x9 _x12 _x25 _x20 _x3 _x6 _x15
  have h5 : ¬ p 4 6 := fun t => c7971 h h4 t _x25 _x20 _x3 _x6 _x15
  have h6 : p 4 5 := Classical.byContradiction (fun t => c7991 h t h5 h4 h1 _x9 _x12 _x25 _x3 h3 _x6)
  have h7 : ¬ p 1 5 := fun t => c2476 h _x12 t h6 _x25 _x18 h3
  have h8 : p 0 4 := Classical.byContradiction (fun t => c1111 h t _x3 _x9 h7 h1 h5)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c1125 h _x6 _x3 _x20 h7 t h5)
  have h10 : ¬ p 0 2 := fun t => c948 h h8 t h3 _x12 h2 _x25
  have h11 : ¬ p 0 7 := fun t => c962 h t h8 _x15 h3 _x12 h2
  have h12 : p 2 3 := Classical.byContradiction (fun t => c541 h h11 h10 t _x9 h7 h0)
  have h13 : p 3 7 := Classical.byContradiction (fun t => c549 h h11 h10 h4 h7 _x9 t)
  exact c2340 h _x12 h9 _x25 h13 h12 h3
theorem c7993 (_x9 : ¬ p 1 3) (_x12 : p 1 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c7983 h t _x9 _x12 _x25 _x20 _x3 _x6 _x15)
  have h3 : ¬ p 5 6 := fun t => c7984 h t _x9 _x12 _x25 _x20 _x3 _x6 _x15
  have h4 : ¬ p 2 7 := fun t => c7992 h t _x9 _x12 _x25 _x20 _x3 _x6 _x15
  have h5 : p 2 3 := Classical.byContradiction (fun t => c1851 h _x6 _x3 t h4 h0 h3)
  have h6 : ¬ p 3 6 := fun t => c2346 h h2 _x12 t h5 _x15 _x25
  have h7 : ¬ p 3 4 := fun t => c2342 h h2 _x12 h1 h5 t _x25
  have h8 : p 0 2 := Classical.byContradiction (fun t => c1845 h _x6 t h4 h0 _x20 h6)
  have h9 : ¬ p 0 4 := fun t => c948 h t h8 h1 _x12 h2 _x25
  have h10 : p 1 4 := Classical.byContradiction (fun t => c1141 h _x6 h9 t _x9 _x20 h3)
  have h11 : p 3 7 := Classical.byContradiction (fun t => c1995 h _x6 h9 h7 t h0 h3)
  exact c2340 h _x12 h10 _x25 h11 h5 h1
theorem c7994 (_x13 : p 1 7) (_x7 : ¬ p 0 7) (_x2 : p 0 2) (_x14 : p 2 3) (_x9 : p 1 3) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x17 : p 2 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 6 := fun t => c2306 h _x13 _x9 _x14 _x17 t _x25
  have h2 : ¬ p 3 6 := fun t => c2314 h _x13 _x9 t _x17 _x15 _x25
  have h3 : ¬ p 0 4 := fun t => c304 h t _x2 _x14 _x9 _x13 _x25
  exact c2001 h _x7 h3 h1 h2 _x20 h0
theorem c7995 (_x4 : ¬ p 0 4) (_x11 : p 1 5) (_x16 : p 2 5) (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x9 : p 1 3) (_x3 : ¬ p 0 3) (_x17 : p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 4 := Classical.byContradiction (fun t => c1995 h _x6 _x4 t _x22 h0 _x26)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c1991 h _x4 _x3 _x22 h0 _x26 t)
  exact c2108 h _x11 _x9 h1 h2 _x17 _x16
theorem c7996 (_x10 : p 1 4) (_x18 : ¬ p 2 7) (_x26 : ¬ p 5 6) (_x12 : p 1 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7993 h t _x12 _x25 _x20 _x3 _x6 _x15)
  have h3 : ¬ p 3 7 := fun t => c2324 h _x12 h2 t _x25 _x15 h1
  have h4 : p 2 5 := Classical.byContradiction (fun t => c1863 h _x6 _x3 h3 _x18 t _x26)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c1841 h _x6 t _x18 h3 _x20 _x26)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c1851 h _x6 _x3 t _x18 h0 _x26)
  have h7 : ¬ p 0 7 := fun t => c302 h t h5 h6 h2 _x10 _x25
  have h8 : ¬ p 1 7 := fun t => c7994 h t h7 h5 h6 h2 _x25 _x20 h1 _x15
  have h9 : p 1 5 := Classical.byContradiction (fun t => c1407 h _x6 _x3 h3 h8 t _x26)
  have h10 : p 0 4 := Classical.byContradiction (fun t => c7995 h t h9 h4 _x26 h3 h2 _x3 h1 _x6)
  have h11 : ¬ p 0 5 := fun t => c764 h t h10 _x10 _x12 h1 h4
  have h12 : ¬ p 4 6 := fun t => c744 h h10 h5 h4 h9 _x12 t
  have h13 : ¬ p 3 4 := fun t => c78 h h10 h5 h4 h9 h2 t
  exact c2025 h _x6 h11 h0 h3 h13 h12
theorem c7997 (_x13 : ¬ p 1 7) (_x10 : ¬ p 1 4) (_x16 : p 2 5) (_x2 : p 0 2) (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x12 : p 1 6) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c1407 h _x6 _x3 _x22 _x13 t _x26)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c1467 h _x6 t _x10 _x13 h0 _x26)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c2533 h _x13 _x10 t _x26 _x20 _x22)
  exact c744 h h2 _x2 _x16 h1 _x12 h3
theorem c7998 (_x18 : ¬ p 2 7) (_x26 : ¬ p 5 6) (_x12 : p 1 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7993 h t _x12 _x25 _x20 _x3 _x6 _x15)
  have h3 : ¬ p 3 7 := fun t => c2324 h _x12 h2 t _x25 _x15 h1
  have h4 : p 2 3 := Classical.byContradiction (fun t => c1851 h _x6 _x3 t _x18 h0 _x26)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c1841 h _x6 t _x18 h3 _x20 _x26)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c1863 h _x6 _x3 h3 _x18 t _x26)
  have h7 : ¬ p 1 4 := fun t => c7996 h t _x18 _x26 _x12 _x25 _x20 _x3 _x6 _x15
  have h8 : p 1 7 := Classical.byContradiction (fun t => c7997 h t h7 h6 h5 _x26 h3 _x12 _x20 _x3 _x6)
  have h9 : ¬ p 4 6 := fun t => c2306 h h8 h2 h4 h1 t _x25
  have h10 : ¬ p 0 4 := fun t => c304 h t h5 h4 h2 h8 _x25
  exact c1991 h h10 _x3 h3 h0 _x26 h9
theorem c7999 (_x26 : ¬ p 5 6) (_x12 : p 1 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7993 h t _x12 _x25 _x20 _x3 _x6 _x15)
  have h3 : ¬ p 3 7 := fun t => c2324 h _x12 h2 t _x25 _x15 h1
  have h4 : p 2 7 := Classical.byContradiction (fun t => c7998 h t _x26 _x12 _x25 _x20 _x3 _x6 _x15)
  have h5 : ¬ p 3 4 := fun t => c2312 h _x12 h2 t _x25 h4 h1
  have h6 : p 0 4 := Classical.byContradiction (fun t => c1995 h _x6 t h5 h3 h0 _x26)
  have h7 : ¬ p 0 1 := fun t => c924 h h6 t _x12 h1 h4 _x25
  have h8 : p 1 7 := Classical.byContradiction (fun t => c1385 h _x6 h7 t h3 _x20 _x26)
  have h9 : ¬ p 3 6 := fun t => c2314 h h8 h2 t h1 _x15 _x25
  have h10 : p 2 5 := Classical.byContradiction (fun t => c7963 h h8 h2 _x12 h6 t _x25 _x6 _x15)
  have h11 : ¬ p 4 5 := fun t => c2488 h h8 _x12 h1 h10 t _x25
  have h12 : ¬ p 0 7 := fun t => c962 h t h6 _x15 h1 _x12 h8
  exact c2029 h h12 _x6 h9 h5 h11 h0
theorem c8000 (_x13 : p 1 7) (_x18 : p 2 7) (_x26 : p 5 6) (_x9 : p 1 3) (_x12 : p 1 6) (_x25 : p 4 7) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h2 : ¬ p 3 4 := fun t => c2312 h _x12 _x9 t _x25 _x18 h1
  have h3 : ¬ p 3 7 := fun t => c2324 h _x12 _x9 t _x25 _x15 h1
  have h4 : ¬ p 3 6 := fun t => c2314 h _x13 _x9 t h1 _x15 _x25
  have h5 : ¬ p 1 5 := fun t => c2478 h _x13 t _x26 h1 _x15 _x25
  have h6 : ¬ p 2 5 := fun t => c2494 h _x13 _x12 _x26 t _x15 _x25
  have h7 : ¬ p 4 5 := fun t => c2496 h _x13 _x12 _x26 t _x15 _x18
  have h8 : ¬ p 4 6 := fun t => c2887 h h2 h6 _x13 h5 h1 h4 _x6 h7 t _x25
  exact c1989 h _x6 _x3 h3 h0 h7 h8
theorem c8001 (_x16 : ¬ p 2 5) (_x18 : p 2 7) (_x12 : p 1 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c7993 h t _x12 _x25 _x20 _x3 _x6 _x15)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c7999 h t _x12 _x25 _x20 _x3 _x6 _x15)
  have h3 : ¬ p 1 7 := fun t => c8000 h t _x18 h2 h1 _x12 _x25 _x3 _x6 _x15
  have h4 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h5 : ¬ p 3 4 := fun t => c2312 h _x12 h1 t _x25 _x18 h4
  have h6 : ¬ p 3 7 := fun t => c2324 h _x12 h1 t _x25 _x15 h4
  have h7 : ¬ p 4 6 := fun t => c7971 h _x16 t _x25 _x20 _x3 _x6 _x15
  have h8 : p 1 4 := Classical.byContradiction (fun t => c1335 h _x6 _x3 h6 h3 t h7)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c2025 h _x6 t h0 h6 h5 h7)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c1537 h _x6 t _x16 _x20 h5 h7)
  exact c736 h h9 h10 _x15 h8 _x12 h2
theorem c8002 (_x18 : p 2 7) (_x12 : p 1 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c7999 h t _x12 _x25 _x20 _x3 _x6 _x15)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7993 h t _x12 _x25 _x20 _x3 _x6 _x15)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h4 : ¬ p 3 4 := fun t => c2312 h _x12 h2 t _x25 _x18 h3
  have h5 : ¬ p 1 7 := fun t => c8000 h t _x18 h1 h2 _x12 _x25 _x3 _x6 _x15
  have h6 : p 2 5 := Classical.byContradiction (fun t => c8001 h t _x18 _x12 _x25 _x20 _x3 _x6 _x15)
  have h7 : ¬ p 1 4 := fun t => c2464 h _x12 t _x25 _x18 h6 h1
  have h8 : p 0 4 := Classical.byContradiction (fun t => c1251 h t _x3 _x20 h0 h5 h7)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1239 h t _x3 h4 h7 h5 h0)
  exact c1938 h h9 h8 _x25 _x18 h3 h1
theorem c8003 (_x10 : ¬ p 1 4) (_x19 : ¬ p 3 4) (_x16 : p 2 5) (_x13 : ¬ p 1 7) (_x18 : ¬ p 2 7) (_x22 : ¬ p 3 7) (_x12 : p 1 6) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 2 := Classical.byContradiction (fun t => c2205 h _x10 t _x18 h0 _x20 _x19)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c1251 h t _x3 _x20 h0 _x13 _x10)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c1335 h _x6 _x3 _x22 _x13 _x10 t)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1239 h t _x3 _x19 _x10 _x13 h0)
  exact c778 h h4 h2 h3 _x12 h1 _x16
theorem c8004 (_x16 : p 2 5) (_x13 : ¬ p 1 7) (_x12 : p 1 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 7 := fun t => c8002 h t _x12 _x25 _x20 _x3 _x6 _x15
  have h2 : p 5 6 := Classical.byContradiction (fun t => c7999 h t _x12 _x25 _x20 _x3 _x6 _x15)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c7993 h t _x12 _x25 _x20 _x3 _x6 _x15)
  have h5 : ¬ p 3 7 := fun t => c2324 h _x12 h4 t _x25 _x15 h3
  have h6 : ¬ p 3 4 := fun t => c2102 h _x12 h4 t _x15 _x16 h2
  have h7 : p 1 4 := Classical.byContradiction (fun t => c8003 h t h6 _x16 _x13 h1 h5 _x12 _x20 _x3 _x6)
  have h8 : ¬ p 3 6 := fun t => c2124 h h7 h4 t h2 _x16 _x15
  have h9 : p 0 1 := Classical.byContradiction (fun t => c1389 h _x6 t _x13 h0 _x20 h8)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c1845 h _x6 t h1 h0 _x20 h8)
  have h11 : ¬ p 0 7 := fun t => c922 h t h9 _x12 h3 _x15 _x25
  have h12 : ¬ p 4 6 := fun t => c696 h h10 h9 h7 t h2 _x16
  exact c2033 h h11 _x6 h12 h6 _x20 h0
theorem c8005 (_x13 : ¬ p 1 7) (_x12 : p 1 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 7 := fun t => c8002 h t _x12 _x25 _x20 _x3 _x6 _x15
  have h2 : p 5 6 := Classical.byContradiction (fun t => c7999 h t _x12 _x25 _x20 _x3 _x6 _x15)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c7993 h t _x12 _x25 _x20 _x3 _x6 _x15)
  have h5 : ¬ p 3 7 := fun t => c2324 h _x12 h4 t _x25 _x15 h3
  have h6 : ¬ p 2 5 := fun t => c8004 h t _x13 _x12 _x25 _x20 _x3 _x6 _x15
  have h7 : ¬ p 4 6 := fun t => c7971 h h6 t _x25 _x20 _x3 _x6 _x15
  have h8 : p 0 1 := Classical.byContradiction (fun t => c519 h _x3 t _x13 h1 h6 _x20)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c1989 h _x6 _x3 h5 h0 t h7)
  have h10 : ¬ p 0 7 := fun t => c922 h t h8 _x12 h3 _x15 _x25
  have h11 : ¬ p 1 2 := fun t => c7959 h t h4 h9 _x12 h2 h1 h6 _x25 _x20 _x3 _x6 _x15
  exact c583 h h10 _x3 _x20 h6 h11 _x13
theorem c8006 (_x12 : p 1 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7993 h t _x12 _x25 _x20 _x3 _x6 _x15)
  have h3 : ¬ p 3 7 := fun t => c2324 h _x12 h2 t _x25 _x15 h1
  have h4 : p 5 6 := Classical.byContradiction (fun t => c7999 h t _x12 _x25 _x20 _x3 _x6 _x15)
  have h5 : ¬ p 2 7 := fun t => c8002 h t _x12 _x25 _x20 _x3 _x6 _x15
  have h6 : p 1 7 := Classical.byContradiction (fun t => c8005 h t _x12 _x25 _x20 _x3 _x6 _x15)
  have h7 : ¬ p 3 6 := fun t => c2314 h h6 h2 t h1 _x15 _x25
  have h8 : ¬ p 1 5 := fun t => c2478 h h6 t h4 h1 _x15 _x25
  have h9 : ¬ p 2 5 := fun t => c2494 h h6 _x12 h4 t _x15 _x25
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1891 h t _x6 h7 _x20 h9 h5)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c1375 h _x6 t h8 h0 h3 h7)
  exact c922 h h10 h11 _x12 h1 _x15 _x25
theorem c8007 (_x16 : ¬ p 2 5) (_x18 : ¬ p 2 7) (_x11 : ¬ p 1 5) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c8006 h t _x25 _x20 _x3 _x6 _x15
  have h2 : p 3 7 := Classical.byContradiction (fun t => c1411 h _x6 _x3 t h0 _x11 h1)
  have h3 : ¬ p 4 6 := fun t => c7971 h _x16 t _x25 _x20 _x3 _x6 _x15
  have h4 : p 1 2 := Classical.byContradiction (fun t => c463 h _x6 _x3 _x20 _x16 t h1)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c457 h _x6 _x3 t _x16 _x11 h1)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1047 h t _x6 h1 _x11 _x16 _x18)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c1125 h _x6 _x3 _x20 _x11 t h3)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c1127 h t _x3 _x20 _x11 h1 h3)
  exact c350 h h6 h8 h7 h4 h5 h2
theorem c8008 (_x18 : ¬ p 2 7) (_x26 : p 5 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c8006 h t _x25 _x20 _x3 _x6 _x15
  have h2 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c1399 h _x6 _x3 _x20 h0 t h1)
  have h4 : ¬ p 1 5 := fun t => c2478 h h3 t _x26 h2 _x15 _x25
  have h5 : p 3 7 := Classical.byContradiction (fun t => c1411 h _x6 _x3 t h0 h4 h1)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c1027 h _x6 t _x18 h0 h4 h1)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c8007 h t _x18 h4 _x25 _x20 _x3 _x6 _x15)
  have h8 : ¬ p 3 6 := fun t => c2610 h h7 _x15 _x25 h5 t _x26
  have h9 : p 1 2 := Classical.byContradiction (fun t => c2373 h h1 t _x18 h0 _x20 h8)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c2409 h h1 h4 h0 _x18 t h8)
  have h11 : ¬ p 4 6 := fun t => c2430 h h3 h9 h7 _x26 t _x25
  have h12 : p 1 4 := Classical.byContradiction (fun t => c1125 h _x6 _x3 _x20 h4 t h11)
  have h13 : p 0 4 := Classical.byContradiction (fun t => c1127 h t _x3 _x20 h4 h1 h11)
  exact c308 h h13 h6 h10 h5 h3 h12
theorem c8009 (_x24 : ¬ p 4 6) (_x5 : ¬ p 0 5) (_x18 : p 2 7) (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x12 : ¬ p 1 6) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c1411 h _x6 _x3 t h0 _x11 _x12)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c1399 h _x6 _x3 _x20 h0 t _x12)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c1125 h _x6 _x3 _x20 _x11 t _x24)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c1127 h t _x3 _x20 _x11 _x12 _x24)
  have h6 : ¬ p 4 5 := fun t => c2454 h h2 h4 t _x26 h3 _x18
  have h7 : p 1 3 := Classical.byContradiction (fun t => c1113 h _x5 _x3 t _x12 _x24 h6)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c1099 h _x3 t _x12 _x24 h6 _x20)
  exact c262 h h5 h8 h7 h1 _x18 _x15
theorem c8010 (_x16 : p 2 5) (_x26 : p 5 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 7 := Classical.byContradiction (fun t => c8008 h t _x26 _x25 _x20 _x3 _x6 _x15)
  have h2 : ¬ p 1 6 := fun t => c8006 h t _x25 _x20 _x3 _x6 _x15
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1399 h _x6 _x3 _x20 h0 t h2)
  have h5 : ¬ p 1 5 := fun t => c2478 h h4 t _x26 h3 _x15 _x25
  have h6 : p 3 7 := Classical.byContradiction (fun t => c1411 h _x6 _x3 t h0 h5 h2)
  have h7 : ¬ p 3 6 := fun t => c2610 h _x16 _x15 _x25 h6 t _x26
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1401 h t _x3 h7 h2 h5 h0)
  have h9 : ¬ p 0 5 := fun t => c1950 h h8 t _x26 h3 _x15 _x25
  have h10 : p 4 6 := Classical.byContradiction (fun t => c8009 h t h9 h1 h5 _x26 h2 _x20 _x3 _x6 _x15)
  have h11 : ¬ p 1 2 := fun t => c2430 h h4 t _x16 _x26 h10 _x25
  have h12 : ¬ p 0 2 := fun t => c1902 h h8 t _x16 _x26 h10 _x25
  have h13 : ¬ p 0 4 := fun t => c1934 h h8 t h10 _x26 _x16 h1
  have h14 : ¬ p 3 4 := fun t => c2624 h h1 _x16 _x26 h10 t h6
  exact c57 h h13 h12 h11 h5 _x20 h14
theorem c8011 (_x26 : p 5 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c8006 h t _x25 _x20 _x3 _x6 _x15
  have h2 : p 1 7 := Classical.byContradiction (fun t => c1399 h _x6 _x3 _x20 h0 t h1)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h4 : ¬ p 1 5 := fun t => c2478 h h2 t _x26 h3 _x15 _x25
  have h5 : p 2 7 := Classical.byContradiction (fun t => c8008 h t _x26 _x25 _x20 _x3 _x6 _x15)
  have h6 : ¬ p 2 5 := fun t => c8010 h t _x26 _x25 _x20 _x3 _x6 _x15
  have h7 : ¬ p 4 6 := fun t => c7971 h h6 t _x25 _x20 _x3 _x6 _x15
  have h8 : p 0 4 := Classical.byContradiction (fun t => c1127 h t _x3 _x20 h4 h1 h7)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c8009 h h7 t h5 h4 _x26 h1 _x20 _x3 _x6 _x15)
  exact c1938 h h9 h8 _x25 h5 h3 _x26
theorem c8012 (_x16 : ¬ p 2 5) (_x7 : p 0 7) (_x4 : p 0 4) (_x10 : p 1 4) (_x11 : ¬ p 1 5) (_x12 : ¬ p 1 6) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 7 := Classical.byContradiction (fun t => c1411 h _x6 _x3 t h0 _x11 _x12)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c463 h _x6 _x3 _x20 _x16 t _x12)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c457 h _x6 _x3 t _x16 _x11 _x12)
  exact c350 h _x7 _x4 _x10 h2 h3 h1
theorem c8013 (_x8 : p 1 2) (_x19 : p 3 4) (_x16 : p 2 5) (_x7 : p 0 7) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x22 : p 3 7) (_x13 : p 1 7) (_x12 : ¬ p 1 6) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 0 1 := fun t => c246 h _x7 t _x8 _x15 _x19 _x22
  have h1 : ¬ p 4 5 := fun t => c896 h _x7 _x4 t _x16 _x8 _x13
  exact c1099 h _x3 h0 _x12 _x24 h1 _x20
theorem c8014 (_x24 : ¬ p 4 6) (_x11 : ¬ p 1 5) (_x18 : p 2 7) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c8006 h t _x25 _x20 _x3 _x6 _x15
  have h2 : p 3 7 := Classical.byContradiction (fun t => c1411 h _x6 _x3 t h0 _x11 h1)
  have h3 : ¬ p 5 6 := fun t => c8011 h t _x25 _x20 _x3 _x6 _x15
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1399 h _x6 _x3 _x20 h0 t h1)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c1125 h _x6 _x3 _x20 _x11 t _x24)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c1127 h t _x3 _x20 _x11 h1 _x24)
  have h8 : ¬ p 3 6 := fun t => c2326 h h4 h6 _x15 h5 t h2
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1401 h t _x3 h8 h1 _x11 h0)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c8012 h t h9 h7 h6 _x11 h1 _x20 _x3 _x6)
  have h11 : ¬ p 0 5 := fun t => c884 h t h7 h6 h4 _x18 h10
  have h12 : p 3 4 := Classical.byContradiction (fun t => c1123 h h11 _x3 t _x24 h1 _x11)
  have h13 : ¬ p 1 2 := fun t => c8013 h t h12 h10 h9 h7 _x24 h2 h4 h1 _x20 _x3 _x15
  have h14 : p 0 2 := Classical.byContradiction (fun t => c419 h _x3 t h13 h1 h3 _x20)
  have h15 : p 2 3 := Classical.byContradiction (fun t => c453 h _x6 _x3 t h13 _x11 h3)
  exact c306 h h9 h14 h15 h12 h6 h4
theorem c8015 (_x7 : p 0 7) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x24 : p 4 6) (_x22 : p 3 7) (_x26 : ¬ p 5 6) (_x13 : p 1 7) (_x12 : ¬ p 1 6) (_x3 : ¬ p 0 3) (_x17 : p 2 6) : False := by
  have h0 : ¬ p 2 3 := fun t => c1806 h _x7 _x4 _x24 _x17 t _x22
  have h1 : ¬ p 1 2 := fun t => c968 h _x7 _x4 _x24 _x17 t _x13
  exact c455 h _x5 _x3 h0 h1 _x12 _x26
theorem c8016 (_x7 : ¬ p 0 7) (_x11 : ¬ p 1 5) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c8006 h t _x25 _x20 _x3 _x6 _x15
  have h2 : p 1 7 := Classical.byContradiction (fun t => c1399 h _x6 _x3 _x20 h0 t h1)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c1429 h _x7 _x6 h1 t _x20 h0)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c1401 h _x7 _x3 t h1 _x11 h0)
  exact c2314 h h2 h4 h5 h3 _x15 _x25
theorem c8017 (_x24 : p 4 6) (_x11 : ¬ p 1 5) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c8016 h t _x11 _x25 _x20 _x3 _x6 _x15)
  have h2 : ¬ p 1 6 := fun t => c8006 h t _x25 _x20 _x3 _x6 _x15
  have h3 : p 3 7 := Classical.byContradiction (fun t => c1411 h _x6 _x3 t h0 _x11 h2)
  have h4 : ¬ p 5 6 := fun t => c8011 h t _x25 _x20 _x3 _x6 _x15
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1399 h _x6 _x3 _x20 h0 t h2)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c7971 h t _x24 _x25 _x20 _x3 _x6 _x15)
  have h8 : ¬ p 0 5 := fun t => c1942 h h1 t h7 h6 _x24 _x25
  have h9 : ¬ p 0 4 := fun t => c8015 h h1 h8 t _x24 h3 h4 h5 h2 _x3 h6
  have h10 : p 3 4 := Classical.byContradiction (fun t => c1153 h _x6 h9 t _x20 _x11 h2)
  have h11 : ¬ p 2 3 := fun t => c7953 h h2 t h3 h4 h9 _x24 _x20 _x3 h6 _x6
  have h12 : ¬ p 1 2 := fun t => c2294 h h5 t h6 _x24 h10 h3
  exact c455 h h8 _x3 h11 h12 h2 h4
theorem c8018 (_x11 : ¬ p 1 5) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 5 6 := fun t => c8011 h t _x25 _x20 _x3 _x6 _x15
  have h2 : ¬ p 1 6 := fun t => c8006 h t _x25 _x20 _x3 _x6 _x15
  have h3 : p 1 7 := Classical.byContradiction (fun t => c1399 h _x6 _x3 _x20 h0 t h2)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c1411 h _x6 _x3 t h0 _x11 h2)
  have h5 : ¬ p 4 6 := fun t => c8017 h t _x11 _x25 _x20 _x3 _x6 _x15
  have h6 : p 1 4 := Classical.byContradiction (fun t => c1125 h _x6 _x3 _x20 _x11 t h5)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c1127 h t _x3 _x20 _x11 h2 h5)
  have h8 : ¬ p 2 7 := fun t => c8014 h h5 _x11 t _x25 _x20 _x3 _x6 _x15
  have h9 : p 2 3 := Classical.byContradiction (fun t => c1851 h _x6 _x3 t h8 h0 h1)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c1027 h _x6 t h8 h0 _x11 h2)
  exact c308 h h7 h10 h9 h4 h3 h6
theorem c8019 (_x14 : p 2 3) (_x22 : p 3 7) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x11 : p 1 5) (_x13 : p 1 7) (_x12 : ¬ p 1 6) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 0 1 := fun t => c282 h _x4 t _x13 _x22 _x14 _x15
  have h1 : ¬ p 4 5 := fun t => c2278 h _x13 _x11 t _x15 _x14 _x22
  exact c1099 h _x3 h0 _x12 _x24 h1 _x20
theorem c8020 (_x1 : ¬ p 0 1) (_x5 : ¬ p 0 5) (_x14 : ¬ p 2 3) (_x22 : p 3 7) (_x24 : ¬ p 4 6) (_x11 : p 1 5) (_x26 : ¬ p 5 6) (_x13 : p 1 7) (_x12 : ¬ p 1 6) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c405 h _x3 _x1 _x12 _x26 t _x14)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c1097 h _x5 _x1 _x12 _x24 t _x20)
  exact c2272 h _x13 _x11 h0 _x15 h1 _x22
theorem c8021 (_x22 : p 3 7) (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c8018 h t _x25 _x20 _x3 _x6 _x15)
  have h2 : ¬ p 5 6 := fun t => c8011 h t _x25 _x20 _x3 _x6 _x15
  have h3 : ¬ p 1 6 := fun t => c8006 h t _x25 _x20 _x3 _x6 _x15
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1399 h _x6 _x3 _x20 h0 t h3)
  have h5 : ¬ p 2 3 := fun t => c8019 h t _x22 _x4 _x24 h1 h4 h3 _x20 _x3 _x15
  have h6 : p 2 7 := Classical.byContradiction (fun t => c1851 h _x6 _x3 h5 t h0 h2)
  have h7 : ¬ p 0 5 := fun t => c892 h t _x4 _x15 h6 h4 h1
  have h8 : p 0 1 := Classical.byContradiction (fun t => c8020 h t h7 h5 _x22 _x24 h1 h2 h4 h3 _x20 _x3 _x15)
  have h9 : ¬ p 1 3 := fun t => c262 h _x4 h8 t _x22 h6 _x15
  have h10 : ¬ p 2 5 := fun t => c820 h _x4 h8 h1 t h6 _x25
  exact c475 h _x6 h7 h10 h5 h9 h3
theorem c8022 (_x14 : ¬ p 2 3) (_x23 : p 4 5) (_x22 : ¬ p 3 7) (_x4 : p 0 4) (_x11 : p 1 5) (_x26 : ¬ p 5 6) (_x13 : p 1 7) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 2 := Classical.byContradiction (fun t => c1827 h _x6 t _x14 _x22 h0 _x26)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c1851 h _x6 _x3 _x14 t h0 _x26)
  exact c872 h _x4 h1 h2 _x13 _x11 _x23
theorem c8023 (_x18 : p 2 7) (_x14 : p 2 3) (_x23 : p 4 5) (_x1 : p 0 1) (_x22 : ¬ p 3 7) (_x4 : p 0 4) (_x11 : p 1 5) (_x26 : ¬ p 5 6) (_x13 : p 1 7) (_x12 : ¬ p 1 6) (_x25 : p 4 7) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 0 5 := fun t => c892 h t _x4 _x15 _x18 _x13 _x11
  have h1 : ¬ p 1 3 := fun t => c2218 h _x11 t _x14 _x18 _x25 _x23
  have h2 : ¬ p 0 7 := fun t => c822 h t _x1 _x11 _x23 _x15 _x18
  exact c1421 h h2 h0 _x26 _x12 h1 _x22
theorem c8024 (_x4 : p 0 4) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c8018 h t _x25 _x20 _x3 _x6 _x15)
  have h2 : ¬ p 5 6 := fun t => c8011 h t _x25 _x20 _x3 _x6 _x15
  have h3 : ¬ p 1 6 := fun t => c8006 h t _x25 _x20 _x3 _x6 _x15
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1399 h _x6 _x3 _x20 h0 t h3)
  have h5 : ¬ p 3 7 := fun t => c8021 h t _x4 _x24 _x25 _x20 _x3 _x6 _x15
  have h6 : p 0 1 := Classical.byContradiction (fun t => c1383 h _x3 t h3 h2 h0 h5)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c1989 h _x6 _x3 h5 h0 t _x24)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c8022 h t h7 h5 _x4 h1 h2 h4 _x3 _x6)
  have h9 : ¬ p 2 7 := fun t => c8023 h t h8 h7 h6 h5 _x4 h1 h2 h4 h3 _x25 _x15
  have h10 : p 0 2 := Classical.byContradiction (fun t => c1841 h _x6 t h9 h5 _x20 h2)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c1863 h _x6 _x3 h5 h9 t h2)
  exact c864 h _x4 h10 h11 h1 h4 _x25
theorem c8025 (_x14 : p 2 3) (_x7 : p 0 7) (_x21 : ¬ p 3 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x4 : ¬ p 0 4) (_x11 : p 1 5) (_x13 : p 1 7) (_x12 : ¬ p 1 6) (_x20 : ¬ p 3 5) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 4 5 := fun t => c2278 h _x13 _x11 t _x15 _x14 _x22
  have h1 : ¬ p 0 1 := fun t => c266 h _x7 t _x10 _x15 _x14 _x22
  exact c1095 h _x4 h1 _x12 _x21 _x20 h0
theorem c8026 (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c8018 h t _x25 _x20 _x3 _x6 _x15)
  have h2 : ¬ p 5 6 := fun t => c8011 h t _x25 _x20 _x3 _x6 _x15
  have h3 : ¬ p 1 6 := fun t => c8006 h t _x25 _x20 _x3 _x6 _x15
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1399 h _x6 _x3 _x20 h0 t h3)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h6 : ¬ p 0 4 := fun t => c8024 h t _x24 _x25 _x20 _x3 _x6 _x15
  have h7 : p 3 7 := Classical.byContradiction (fun t => c1991 h h6 _x3 t h0 h2 _x24)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c1131 h h6 _x3 _x20 h2 h3 t)
  have h9 : ¬ p 3 6 := fun t => c2326 h h4 h8 _x15 h5 t h7
  have h10 : p 0 7 := Classical.byContradiction (fun t => c2001 h t h6 _x24 h9 _x20 h0)
  have h11 : ¬ p 2 3 := fun t => c8025 h t h10 h9 h8 h7 h6 h1 h4 h3 _x20 _x15
  have h12 : p 0 2 := Classical.byContradiction (fun t => c1519 h h6 t h11 _x20 h2 _x24)
  have h13 : p 2 5 := Classical.byContradiction (fun t => c1567 h h6 _x3 h11 t h2 _x24)
  exact c862 h h10 h12 h13 h1 h8 _x25
theorem c8027 (_x25 : p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h2 : ¬ p 1 6 := fun t => c8006 h t _x25 _x20 _x3 _x6 _x15
  have h3 : p 1 7 := Classical.byContradiction (fun t => c1399 h _x6 _x3 _x20 h0 t h2)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c8018 h t _x25 _x20 _x3 _x6 _x15)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c8026 h t _x25 _x20 _x3 _x6 _x15)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c7971 h t h5 _x25 _x20 _x3 _x6 _x15)
  exact c2470 h h3 h4 h6 h1 h5 _x25
theorem c8028 (_x4 : ¬ p 0 4) (_x16 : p 2 5) (_x11 : p 1 5) (_x13 : p 1 7) (_x12 : ¬ p 1 6) (_x24 : p 4 6) (_x25 : ¬ p 4 7) (_x20 : ¬ p 3 5) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c2011 h _x6 _x4 _x25 h0 _x20 t)
  have h3 : ¬ p 1 3 := fun t => c2122 h _x11 t h2 _x24 _x15 _x16
  have h4 : ¬ p 3 7 := fun t => c2398 h _x13 _x11 _x16 h1 h2 t
  exact c1355 h _x6 _x4 _x25 h4 h3 _x12
theorem c8029 (_x16 : p 2 5) (_x11 : p 1 5) (_x13 : p 1 7) (_x12 : ¬ p 1 6) (_x24 : p 4 6) (_x25 : ¬ p 4 7) (_x20 : ¬ p 3 5) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c8028 h t _x16 _x11 _x13 _x12 _x24 _x25 _x20 _x6 _x15)
  have h3 : ¬ p 0 1 := fun t => c700 h h2 t _x11 _x16 h1 _x24
  have h4 : ¬ p 0 7 := fun t => c890 h t h2 _x15 _x16 _x11 _x13
  have h5 : p 1 3 := Classical.byContradiction (fun t => c1429 h h4 _x6 _x12 t _x20 h0)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c1377 h h4 h3 _x12 t _x20 h0)
  exact c2122 h _x11 h5 h6 _x24 _x15 _x16
theorem c8030 (_x21 : p 3 6) (_x9 : p 1 3) (_x4 : p 0 4) (_x8 : p 1 2) (_x16 : ¬ p 2 5) (_x11 : p 1 5) (_x13 : p 1 7) (_x24 : p 4 6) (_x25 : ¬ p 4 7) (_x3 : ¬ p 0 3) (_x17 : p 2 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 0 2 := fun t => c172 h _x4 t _x8 _x9 _x21 _x24
  have h1 : ¬ p 4 5 := fun t => c2118 h _x11 _x9 _x21 _x17 _x15 t
  have h2 : ¬ p 3 7 := fun t => c2286 h _x13 _x8 _x15 _x24 _x21 t
  exact c1663 h _x3 h0 _x16 h1 _x25 h2
theorem c8031 (_x4 : p 0 4) (_x11 : p 1 5) (_x12 : ¬ p 1 6) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c8027 h t _x20 _x3 _x6 _x15
  have h2 : p 4 6 := Classical.byContradiction (fun t => c1975 h _x6 _x3 _x20 h0 h1 t)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c1399 h _x6 _x3 _x20 h0 t _x12)
  have h4 : ¬ p 2 5 := fun t => c8029 h t _x11 h3 _x12 h2 h1 _x20 _x6 _x15
  have h5 : p 1 2 := Classical.byContradiction (fun t => c463 h _x6 _x3 _x20 h4 t _x12)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h7 : ¬ p 0 7 := fun t => c968 h t _x4 h2 h6 h5 h3
  have h8 : p 1 3 := Classical.byContradiction (fun t => c1429 h h7 _x6 _x12 t _x20 h0)
  have h9 : ¬ p 3 6 := fun t => c8030 h t h8 _x4 h5 h4 _x11 h3 h2 h1 _x3 h6 _x15
  have h10 : p 4 5 := Classical.byContradiction (fun t => c2031 h h7 _x6 h9 _x20 t h1)
  have h11 : p 2 7 := Classical.byContradiction (fun t => c1891 h h7 _x6 h9 _x20 h4 t)
  exact c2474 h h3 _x11 h10 h2 h6 h11
theorem c8032 (_x11 : p 1 5) (_x12 : ¬ p 1 6) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 7 := Classical.byContradiction (fun t => c1399 h _x6 _x3 _x20 h0 t _x12)
  have h2 : ¬ p 4 7 := fun t => c8027 h t _x20 _x3 _x6 _x15
  have h3 : p 4 6 := Classical.byContradiction (fun t => c1975 h _x6 _x3 _x20 h0 h2 t)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h5 : ¬ p 2 5 := fun t => c8029 h t _x11 h1 _x12 h3 h2 _x20 _x6 _x15
  have h6 : p 1 2 := Classical.byContradiction (fun t => c463 h _x6 _x3 _x20 h5 t _x12)
  have h7 : ¬ p 0 4 := fun t => c8031 h t _x11 _x12 _x20 _x3 _x6 _x15
  have h8 : p 2 7 := Classical.byContradiction (fun t => c1703 h h7 _x3 _x20 h5 t h2)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c2011 h _x6 h7 h2 h0 _x20 t)
  have h10 : ¬ p 5 6 := fun t => c2480 h h1 _x11 t h3 _x15 h8
  have h11 : ¬ p 4 5 := fun t => c2474 h h1 _x11 t h3 h4 h8
  have h12 : ¬ p 3 7 := fun t => c2286 h h1 h6 _x15 h3 h9 t
  exact c1985 h _x6 _x3 h12 h2 h11 h10
theorem c8033 (_x8 : p 1 2) (_x22 : p 3 7) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x13 : p 1 7) (_x12 : ¬ p 1 6) (_x24 : p 4 6) (_x3 : ¬ p 0 3) (_x17 : p 2 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 0 7 := fun t => c968 h t _x4 _x24 _x17 _x8 _x13
  have h2 : ¬ p 3 6 := fun t => c2286 h _x13 _x8 _x15 _x24 t _x22
  exact c1401 h h1 _x3 h2 _x12 _x11 h0
theorem c8034 (_x21 : ¬ p 3 6) (_x8 : ¬ p 1 2) (_x11 : ¬ p 1 5) (_x12 : ¬ p 1 6) (_x25 : ¬ p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x17 : p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 7 := Classical.byContradiction (fun t => c1399 h _x6 _x3 _x20 h0 t _x12)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c1975 h _x6 _x3 _x20 h0 _x25 t)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1401 h t _x3 _x21 _x12 _x11 h0)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c2539 h _x12 t _x25 h0 _x20 _x21)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c413 h _x6 t _x8 _x11 _x20 _x21)
  exact c950 h h3 h5 _x17 h2 h4 h1
theorem c8035 (_x12 : ¬ p 1 6) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c8027 h t _x20 _x3 _x6 _x15
  have h2 : p 4 6 := Classical.byContradiction (fun t => c1975 h _x6 _x3 _x20 h0 h1 t)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1399 h _x6 _x3 _x20 h0 t _x12)
  have h5 : ¬ p 1 5 := fun t => c8032 h t _x12 _x20 _x3 _x6 _x15
  have h6 : p 0 4 := Classical.byContradiction (fun t => c1483 h _x6 t h1 h0 h5 _x12)
  have h7 : p 3 7 := Classical.byContradiction (fun t => c1411 h _x6 _x3 t h0 h5 _x12)
  have h8 : ¬ p 1 2 := fun t => c8033 h t h7 h6 h5 h4 _x12 h2 _x3 h3 _x15
  have h9 : p 3 6 := Classical.byContradiction (fun t => c8034 h t h8 h5 _x12 h1 _x20 _x3 h3 _x6)
  have h10 : ¬ p 0 7 := fun t => c1798 h t h6 _x15 h3 h9 h7
  have h11 : ¬ p 1 4 := fun t => c2326 h h4 t _x15 h3 h9 h7
  exact c1245 h h10 _x3 _x20 h5 h11 h1
theorem c8036 (_x8 : ¬ p 1 2) (_x22 : ¬ p 3 7) (_x7 : ¬ p 0 7) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x13 : p 1 7) (_x12 : p 1 6) (_x24 : p 4 6) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 2 := Classical.byContradiction (fun t => c535 h _x3 t _x8 _x11 h0 _x22)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c581 h _x7 _x3 _x20 _x11 _x8 t)
  exact c954 h _x4 h1 h2 _x13 _x12 _x24
theorem c8037 (_x2 : p 0 2) (_x8 : p 1 2) (_x22 : ¬ p 3 7) (_x21 : p 3 6) (_x10 : p 1 4) (_x7 : ¬ p 0 7) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x12 : p 1 6) (_x24 : p 4 6) (_x25 : ¬ p 4 7) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 1 3 := fun t => c172 h _x4 _x2 _x8 t _x21 _x24
  have h1 : ¬ p 3 4 := fun t => c178 h _x4 _x2 _x8 _x12 _x21 t
  have h2 : p 5 6 := Classical.byContradiction (fun t => c1437 h _x7 _x6 t _x11 h0 _x22)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1285 h _x7 t _x11 h0 h1 _x25)
  exact c724 h h3 _x2 _x8 _x10 _x24 h2
theorem c8038 (_x9 : ¬ p 1 3) (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x7 : ¬ p 0 7) (_x11 : ¬ p 1 5) (_x13 : p 1 7) (_x12 : p 1 6) (_x24 : p 4 6) (_x25 : ¬ p 4 7) (_x3 : ¬ p 0 3) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c1229 h _x7 _x3 _x9 _x11 t _x25)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c549 h _x7 _x2 t _x11 _x9 _x22)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c561 h _x5 _x2 t _x22 _x9 _x11)
  exact c2492 h _x13 _x12 _x24 h0 h1 h2
theorem c8039 (_x9 : p 1 3) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x21 : p 3 6) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x13 : p 1 7) (_x24 : p 4 6) (_x20 : ¬ p 3 5) (_x17 : p 2 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 2 7 := fun t => c2318 h _x13 _x9 _x21 _x24 _x15 t
  have h1 : ¬ p 0 1 := fun t => c142 h _x4 t _x9 _x21 _x17 _x15
  exact c511 h _x2 h1 _x11 _x20 _x22 h0
theorem c8040 (_x21 : p 3 6) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x13 : p 1 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c8027 h t _x20 _x3 _x6 _x15
  have h2 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c8035 h t _x20 _x3 _x6 _x15)
  have h4 : ¬ p 0 7 := fun t => c962 h t _x4 _x15 h2 h3 _x13
  have h5 : p 1 4 := Classical.byContradiction (fun t => c1245 h h4 _x3 _x20 _x11 t h1)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c1975 h _x6 _x3 _x20 h0 h1 t)
  have h7 : ¬ p 3 7 := fun t => c2326 h _x13 h5 _x15 h2 _x21 t
  have h8 : p 1 2 := Classical.byContradiction (fun t => c8036 h t h7 h4 _x4 _x11 _x13 h3 h6 _x20 _x3)
  have h9 : ¬ p 0 2 := fun t => c8037 h t h8 h7 _x21 h5 h4 _x4 _x11 h3 h6 h1 _x6
  have h10 : ¬ p 1 3 := fun t => c8039 h t h9 h7 _x21 _x4 _x11 _x13 h6 _x20 h2 _x15
  have h11 : p 5 6 := Classical.byContradiction (fun t => c1437 h h4 _x6 t _x11 h10 h7)
  have h12 : p 0 5 := Classical.byContradiction (fun t => c8038 h h10 t h9 h7 h4 _x11 _x13 h3 h6 h1 _x3)
  exact c760 h h12 _x4 h5 h8 h2 h11
theorem c8041 (_x1 : p 0 1) (_x8 : p 1 2) (_x23 : p 4 5) (_x21 : ¬ p 3 6) (_x7 : ¬ p 0 7) (_x4 : p 0 4) (_x13 : p 1 7) (_x12 : p 1 6) (_x24 : p 4 6) (_x3 : ¬ p 0 3) (_x17 : p 2 6) : False := by
  have h0 : ¬ p 2 7 := fun t => c932 h _x4 _x1 _x13 t _x17 _x24
  have h1 : ¬ p 5 6 := fun t => c684 h _x4 _x1 _x8 _x17 t _x23
  have h2 : ¬ p 2 5 := fun t => c712 h _x4 _x1 _x12 _x17 t _x23
  exact c1861 h _x7 _x3 _x21 h1 h2 h0
theorem c8042 (_x1 : ¬ p 0 1) (_x21 : ¬ p 3 6) (_x11 : ¬ p 1 5) (_x13 : p 1 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 6 := Classical.byContradiction (fun t => c8035 h t _x20 _x3 _x6 _x15)
  have h2 : ¬ p 4 7 := fun t => c8027 h t _x20 _x3 _x6 _x15
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c1375 h _x6 _x1 _x11 h0 t _x21)
  have h5 : p 3 4 := Classical.byContradiction (fun t => c1211 h _x3 _x1 _x11 h0 h2 t)
  exact c2344 h _x13 h1 h3 _x15 h5 h4
theorem c8043 (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x13 : p 1 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 6 := Classical.byContradiction (fun t => c8035 h t _x20 _x3 _x6 _x15)
  have h2 : ¬ p 4 7 := fun t => c8027 h t _x20 _x3 _x6 _x15
  have h3 : p 4 6 := Classical.byContradiction (fun t => c1975 h _x6 _x3 _x20 h0 h2 t)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h5 : ¬ p 0 7 := fun t => c962 h t _x4 _x15 h4 h1 _x13
  have h6 : ¬ p 3 6 := fun t => c8040 h t _x4 _x11 _x13 _x20 _x3 _x6 _x15
  have h7 : p 4 5 := Classical.byContradiction (fun t => c2031 h h5 _x6 h6 _x20 t h2)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c8042 h t h6 _x11 _x13 _x20 _x3 _x6 _x15)
  have h9 : ¬ p 2 7 := fun t => c932 h _x4 h8 _x13 t h4 h3
  have h10 : ¬ p 1 2 := fun t => c8041 h h8 t h7 h6 h5 _x4 _x13 h1 h3 _x3 h4
  exact c581 h h5 _x3 _x20 _x11 h10 h9
theorem c8044 (_x8 : ¬ p 1 2) (_x18 : ¬ p 2 7) (_x4 : ¬ p 0 4) (_x11 : ¬ p 1 5) (_x13 : p 1 7) (_x12 : p 1 6) (_x24 : p 4 6) (_x25 : ¬ p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 2 := Classical.byContradiction (fun t => c847 h _x4 t _x8 _x11 h0 _x25)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c581 h t _x3 _x20 _x11 _x8 _x18)
  exact c942 h h2 h1 _x15 _x24 _x12 _x13
theorem c8045 (_x11 : ¬ p 1 5) (_x13 : p 1 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 6 := Classical.byContradiction (fun t => c8035 h t _x20 _x3 _x6 _x15)
  have h2 : ¬ p 4 7 := fun t => c8027 h t _x20 _x3 _x6 _x15
  have h3 : p 4 6 := Classical.byContradiction (fun t => c1975 h _x6 _x3 _x20 h0 h2 t)
  have h4 : ¬ p 0 4 := fun t => c8043 h t _x11 _x13 _x20 _x3 _x6 _x15
  have h5 : p 3 6 := Classical.byContradiction (fun t => c2011 h _x6 h4 h2 h0 _x20 t)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c1231 h h4 _x3 t _x11 h0 h2)
  have h7 : ¬ p 2 7 := fun t => c2318 h _x13 h6 h5 h3 _x15 t
  have h8 : p 2 5 := Classical.byContradiction (fun t => c1703 h h4 _x3 _x20 t h7 h2)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c8044 h t h7 h4 _x11 _x13 h1 h3 h2 _x20 _x3 _x15)
  have h10 : ¬ p 3 7 := fun t => c2286 h _x13 h9 _x15 h3 h5 t
  have h11 : ¬ p 4 5 := fun t => c2072 h h6 h9 h8 t h3 h5
  have h12 : p 5 6 := Classical.byContradiction (fun t => c2007 h _x6 h4 h2 h10 _x20 t)
  have h13 : p 0 1 := Classical.byContradiction (fun t => c1203 h h4 t _x11 _x20 h10 h2)
  have h14 : p 1 4 := Classical.byContradiction (fun t => c1259 h h4 _x3 h10 h0 _x11 t)
  have h15 : p 0 2 := Classical.byContradiction (fun t => c1671 h h4 t h7 h10 _x20 h11)
  exact c696 h h15 h13 h14 h3 h12 h8
theorem c8046 (_x8 : p 1 2) (_x4 : ¬ p 0 4) (_x13 : p 1 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c8027 h t _x20 _x3 _x6 _x15
  have h2 : p 3 6 := Classical.byContradiction (fun t => c2011 h _x6 _x4 h1 h0 _x20 t)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c8045 h t _x13 _x20 _x3 _x6 _x15)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c1975 h _x6 _x3 _x20 h0 h1 t)
  have h5 : ¬ p 3 7 := fun t => c2286 h _x13 _x8 _x15 h4 h2 t
  have h6 : p 5 6 := Classical.byContradiction (fun t => c2007 h _x6 _x4 h1 h5 _x20 t)
  have h7 : ¬ p 2 7 := fun t => c2480 h _x13 h3 h6 h4 _x15 t
  have h8 : ¬ p 3 4 := fun t => c2056 h h3 _x8 _x15 t h2 h6
  have h9 : p 2 5 := Classical.byContradiction (fun t => c1703 h _x4 _x3 _x20 t h7 h1)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c1677 h _x4 t h7 h0 _x20 h8)
  have h11 : ¬ p 1 3 := fun t => c2122 h h3 t h2 h4 _x15 h9
  have h12 : ¬ p 0 1 := fun t => c708 h h10 t h3 h6 h4 _x15
  exact c1183 h _x4 h12 h11 _x20 h0 h1
theorem c8047 (_x18 : ¬ p 2 7) (_x8 : ¬ p 1 2) (_x21 : p 3 6) (_x4 : ¬ p 0 4) (_x11 : p 1 5) (_x24 : p 4 6) (_x25 : ¬ p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c327 h _x4 _x3 t _x8 _x18 _x25)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c1703 h _x4 _x3 _x20 t _x18 _x25)
  exact c2122 h _x11 h0 _x21 _x24 _x15 h1
theorem c8048 (_x4 : ¬ p 0 4) (_x13 : p 1 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c8045 h t _x13 _x20 _x3 _x6 _x15)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c8035 h t _x20 _x3 _x6 _x15)
  have h3 : ¬ p 4 7 := fun t => c8027 h t _x20 _x3 _x6 _x15
  have h4 : p 4 6 := Classical.byContradiction (fun t => c1975 h _x6 _x3 _x20 h0 h3 t)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c2011 h _x6 _x4 h3 h0 _x20 t)
  have h6 : ¬ p 1 2 := fun t => c8046 h t _x4 _x13 _x20 _x3 _x6 _x15
  have h7 : p 2 7 := Classical.byContradiction (fun t => c8047 h t h6 h5 _x4 h1 h4 h3 _x20 _x3 _x15)
  have h8 : ¬ p 5 6 := fun t => c2480 h _x13 h1 t h4 _x15 h7
  have h9 : ¬ p 3 4 := fun t => c2348 h _x13 h2 h5 t _x15 h7
  exact c1971 h _x6 _x3 h9 h3 h0 h8
theorem c8049 (_x18 : p 2 7) (_x21 : p 3 6) (_x4 : p 0 4) (_x11 : p 1 5) (_x13 : p 1 7) (_x12 : p 1 6) (_x24 : p 4 6) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h1 : ¬ p 0 1 := fun t => c932 h _x4 t _x13 _x18 h0 _x24
  have h2 : ¬ p 5 6 := fun t => c2480 h _x13 _x11 t _x24 _x15 _x18
  have h3 : ¬ p 4 5 := fun t => c2474 h _x13 _x11 t _x24 h0 _x18
  have h4 : ¬ p 1 3 := fun t => c2318 h _x13 t _x21 _x24 _x15 _x18
  have h5 : ¬ p 3 4 := fun t => c2348 h _x13 _x12 _x21 t _x15 _x18
  exact c1057 h _x6 h1 h4 h5 h3 h2
theorem c8050 (_x8 : ¬ p 1 2) (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x17 : p 2 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 1 := Classical.byContradiction (fun t => c491 h _x3 t _x8 _x18 h0 _x20)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c567 h _x5 _x3 t _x8 _x18 h0)
  exact c142 h _x4 h1 h2 _x21 _x17 _x15
theorem c8051 (_x9 : p 1 3) (_x8 : p 1 2) (_x21 : p 3 6) (_x4 : p 0 4) (_x11 : p 1 5) (_x13 : p 1 7) (_x24 : p 4 6) (_x25 : ¬ p 4 7) (_x3 : ¬ p 0 3) (_x17 : p 2 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 2 5 := fun t => c2122 h _x11 _x9 _x21 _x24 _x15 t
  exact c8030 h _x21 _x9 _x4 _x8 h0 _x11 _x13 _x24 _x25 _x3 _x17 _x15
theorem c8052 (_x16 : ¬ p 2 5) (_x22 : ¬ p 3 7) (_x8 : p 1 2) (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x5 : ¬ p 0 5) (_x11 : p 1 5) (_x25 : ¬ p 4 7) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c1699 h _x5 _x3 t _x25 _x18 _x16)
  have h1 : p 5 6 := Classical.byContradiction (fun t => c1863 h _x6 _x3 _x22 _x18 _x16 t)
  exact c2056 h _x11 _x8 _x15 h0 _x21 h1
theorem c8053 (_x21 : p 3 6) (_x13 : p 1 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c8035 h t _x20 _x3 _x6 _x15)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c8045 h t _x13 _x20 _x3 _x6 _x15)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c8048 h t _x13 _x20 _x3 _x6 _x15)
  have h5 : ¬ p 0 5 := fun t => c772 h t h4 _x15 h1 h2 h3
  have h6 : ¬ p 4 7 := fun t => c8027 h t _x20 _x3 _x6 _x15
  have h7 : p 4 6 := Classical.byContradiction (fun t => c1975 h _x6 _x3 _x20 h0 h6 t)
  have h8 : ¬ p 2 7 := fun t => c8049 h t _x21 h4 h3 _x13 h2 h7 _x6 _x15
  have h9 : p 1 2 := Classical.byContradiction (fun t => c8050 h t h8 _x21 h5 h4 _x20 _x3 h1 _x15)
  have h10 : ¬ p 3 7 := fun t => c2286 h _x13 h9 _x15 h7 _x21 t
  have h11 : ¬ p 1 3 := fun t => c8051 h t h9 _x21 h4 h3 _x13 h7 h6 _x3 h1 _x15
  have h12 : p 2 5 := Classical.byContradiction (fun t => c8052 h t h10 h9 h8 _x21 h5 h3 h6 _x3 _x6 _x15)
  have h13 : ¬ p 0 1 := fun t => c700 h h4 t h3 h12 h1 h7
  have h14 : ¬ p 0 2 := fun t => c744 h h4 t h12 h3 h2 h7
  exact c499 h h14 h13 h11 _x20 h0 h8
theorem c8054 (_x13 : p 1 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 6 := Classical.byContradiction (fun t => c8035 h t _x20 _x3 _x6 _x15)
  have h2 : ¬ p 4 7 := fun t => c8027 h t _x20 _x3 _x6 _x15
  have h3 : p 4 6 := Classical.byContradiction (fun t => c1975 h _x6 _x3 _x20 h0 h2 t)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c8045 h t _x13 _x20 _x3 _x6 _x15)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c8048 h t _x13 _x20 _x3 _x6 _x15)
  have h7 : ¬ p 0 7 := fun t => c962 h t h6 _x15 h4 h1 _x13
  have h8 : ¬ p 3 6 := fun t => c8053 h t _x13 _x20 _x3 _x6 _x15
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2031 h h7 _x6 h8 _x20 t h2)
  have h10 : ¬ p 2 7 := fun t => c2474 h _x13 h5 h9 h3 h4 t
  have h11 : ¬ p 0 2 := fun t => c752 h h6 t h4 h1 h5 h9
  exact c1845 h _x6 h11 h10 h0 _x20 h8
theorem c8055 (_x21 : ¬ p 3 6) (_x4 : p 0 4) (_x11 : p 1 5) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c8035 h t _x20 _x3 _x6 _x15)
  have h3 : ¬ p 0 5 := fun t => c772 h t _x4 _x15 h1 h2 _x11
  have h4 : ¬ p 1 7 := fun t => c8054 h t _x20 _x3 _x6 _x15
  have h5 : ¬ p 4 7 := fun t => c8027 h t _x20 _x3 _x6 _x15
  have h6 : p 4 6 := Classical.byContradiction (fun t => c1975 h _x6 _x3 _x20 h0 h5 t)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c1389 h _x6 t h4 h0 _x20 _x21)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c2027 h _x6 h3 h0 h5 t _x21)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c1425 h _x6 h3 h0 h4 t _x21)
  have h10 : ¬ p 2 3 := fun t => c136 h _x4 h7 h9 t h1 h6
  have h11 : ¬ p 5 6 := fun t => c706 h _x4 h7 _x11 t h1 _x15
  have h12 : ¬ p 0 2 := fun t => c198 h _x4 t h1 h2 h9 h8
  have h13 : p 2 7 := Classical.byContradiction (fun t => c1881 h _x6 h3 h0 t h10 _x21)
  have h14 : p 3 7 := Classical.byContradiction (fun t => c1827 h _x6 h12 h10 t h0 h11)
  exact c7835 h h4 h6 h14 h13 _x3 _x20 h11 _x6 _x15
theorem c8056 (_x22 : p 3 7) (_x8 : p 1 2) (_x18 : p 2 7) (_x21 : p 3 6) (_x11 : p 1 5) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 7 := fun t => c8054 h t _x20 _x3 _x6 _x15
  have h2 : ¬ p 4 7 := fun t => c8027 h t _x20 _x3 _x6 _x15
  have h3 : p 4 6 := Classical.byContradiction (fun t => c1975 h _x6 _x3 _x20 h0 h2 t)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c7835 h h1 h3 _x22 _x18 _x3 _x20 t _x6 _x15)
  exact c2372 h _x11 _x8 _x18 _x22 _x21 h4
theorem c8057 (_x26 : p 5 6) (_x8 : p 1 2) (_x21 : p 3 6) (_x5 : ¬ p 0 5) (_x4 : p 0 4) (_x11 : p 1 5) (_x13 : ¬ p 1 7) (_x25 : ¬ p 4 7) (_x20 : ¬ p 3 5) (_x17 : p 2 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 0 1 := fun t => c706 h _x4 t _x11 _x26 _x17 _x15
  have h1 : ¬ p 3 4 := fun t => c2056 h _x11 _x8 _x15 t _x21 _x26
  exact c1217 h _x5 h0 _x13 _x25 h1 _x20
theorem c8058 (_x8 : p 1 2) (_x18 : p 2 7) (_x4 : p 0 4) (_x11 : p 1 5) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 6 := Classical.byContradiction (fun t => c8055 h t _x4 _x11 _x20 _x3 _x6 _x15)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c8035 h t _x20 _x3 _x6 _x15)
  have h4 : ¬ p 0 5 := fun t => c772 h t _x4 _x15 h2 h3 _x11
  have h5 : ¬ p 1 7 := fun t => c8054 h t _x20 _x3 _x6 _x15
  have h6 : ¬ p 4 7 := fun t => c8027 h t _x20 _x3 _x6 _x15
  have h7 : ¬ p 3 7 := fun t => c8056 h t _x8 _x18 h1 _x11 _x20 _x3 _x6 _x15
  have h8 : ¬ p 5 6 := fun t => c8057 h t _x8 h1 h4 _x4 _x11 h5 h6 _x20 h2 _x15
  have h9 : p 1 3 := Classical.byContradiction (fun t => c1395 h _x6 _x3 t h5 h0 h8)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c1385 h _x6 t h5 h7 _x20 h8)
  exact c142 h _x4 h10 h9 h1 h2 _x15
theorem c8059 (_x18 : p 2 7) (_x4 : p 0 4) (_x11 : p 1 5) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 6 := Classical.byContradiction (fun t => c8055 h t _x4 _x11 _x20 _x3 _x6 _x15)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c8035 h t _x20 _x3 _x6 _x15)
  have h4 : ¬ p 0 5 := fun t => c772 h t _x4 _x15 h2 h3 _x11
  have h5 : ¬ p 1 7 := fun t => c8054 h t _x20 _x3 _x6 _x15
  have h6 : ¬ p 4 7 := fun t => c8027 h t _x20 _x3 _x6 _x15
  have h7 : p 4 6 := Classical.byContradiction (fun t => c1975 h _x6 _x3 _x20 h0 h6 t)
  have h8 : ¬ p 1 2 := fun t => c8058 h t _x18 _x4 _x11 _x20 _x3 _x6 _x15
  have h9 : p 0 2 := Classical.byContradiction (fun t => c539 h _x3 t h8 h5 h0 _x20)
  have h10 : ¬ p 3 7 := fun t => c1772 h _x4 h9 _x18 t h1 h7
  have h11 : ¬ p 2 5 := fun t => c744 h _x4 h9 t _x11 h3 h7
  exact c585 h h4 _x3 h10 h5 h8 h11
theorem c8060 (_x4 : p 0 4) (_x11 : p 1 5) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 7 := fun t => c8054 h t _x20 _x3 _x6 _x15
  have h2 : p 1 6 := Classical.byContradiction (fun t => c8035 h t _x20 _x3 _x6 _x15)
  have h3 : ¬ p 4 7 := fun t => c8027 h t _x20 _x3 _x6 _x15
  have h4 : p 4 6 := Classical.byContradiction (fun t => c1975 h _x6 _x3 _x20 h0 h3 t)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h6 : ¬ p 0 5 := fun t => c772 h t _x4 _x15 h5 h2 _x11
  have h7 : p 3 6 := Classical.byContradiction (fun t => c8055 h t _x4 _x11 _x20 _x3 _x6 _x15)
  have h8 : ¬ p 2 7 := fun t => c8059 h t _x4 _x11 _x20 _x3 _x6 _x15
  have h9 : p 1 2 := Classical.byContradiction (fun t => c8050 h t h8 h7 h6 _x4 _x20 _x3 h5 _x15)
  have h10 : ¬ p 5 6 := fun t => c8057 h t h9 h7 h6 _x4 _x11 h1 h3 _x20 h5 _x15
  have h11 : p 1 3 := Classical.byContradiction (fun t => c1395 h _x6 _x3 t h1 h0 h10)
  have h12 : ¬ p 2 5 := fun t => c2122 h _x11 h11 h7 h4 _x15 t
  have h13 : ¬ p 0 1 := fun t => c142 h _x4 t h11 h7 h5 _x15
  exact c519 h _x3 h13 h1 h8 h12 _x20
theorem c8061 (_x16 : ¬ p 2 5) (_x11 : p 1 5) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c8027 h t _x20 _x3 _x6 _x15
  have h2 : ¬ p 0 4 := fun t => c8060 h t _x11 _x20 _x3 _x6 _x15
  have h3 : p 3 6 := Classical.byContradiction (fun t => c2011 h _x6 h2 h1 h0 _x20 t)
  have h4 : ¬ p 1 7 := fun t => c8054 h t _x20 _x3 _x6 _x15
  have h5 : p 1 4 := Classical.byContradiction (fun t => c1251 h h2 _x3 _x20 h0 h4 t)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c8035 h t _x20 _x3 _x6 _x15)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c1703 h h2 _x3 _x20 _x16 t h1)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c1687 h h2 _x3 t _x16 h0 h1)
  have h9 : ¬ p 3 7 := fun t => c2328 h h6 h5 _x15 h7 t h3
  have h10 : ¬ p 5 6 := fun t => c2128 h _x11 h5 _x15 h8 h3 t
  exact c2007 h _x6 h2 h1 h9 _x20 h10
theorem c8062 (_x11 : p 1 5) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 7 := fun t => c8054 h t _x20 _x3 _x6 _x15
  have h2 : p 1 6 := Classical.byContradiction (fun t => c8035 h t _x20 _x3 _x6 _x15)
  have h3 : ¬ p 4 7 := fun t => c8027 h t _x20 _x3 _x6 _x15
  have h4 : p 4 6 := Classical.byContradiction (fun t => c1975 h _x6 _x3 _x20 h0 h3 t)
  have h5 : ¬ p 0 4 := fun t => c8060 h t _x11 _x20 _x3 _x6 _x15
  have h6 : p 1 4 := Classical.byContradiction (fun t => c1251 h h5 _x3 _x20 h0 h1 t)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c2011 h _x6 h5 h3 h0 _x20 t)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c8061 h t _x11 _x20 _x3 _x6 _x15)
  have h9 : ¬ p 3 4 := fun t => c2152 h h2 _x11 h8 _x15 t h7
  have h10 : ¬ p 1 3 := fun t => c2122 h _x11 t h7 h4 _x15 h8
  have h11 : ¬ p 2 3 := fun t => c2148 h _x11 h6 h4 h7 t h8
  have h12 : p 5 6 := Classical.byContradiction (fun t => c1971 h _x6 _x3 h9 h3 h0 t)
  have h13 : p 0 1 := Classical.byContradiction (fun t => c1221 h h5 t h1 h0 _x20 h9)
  have h14 : p 0 2 := Classical.byContradiction (fun t => c303 h h5 t h11 h10 h1 h3)
  exact c708 h h14 h13 _x11 h12 h4 _x15
theorem c8063 (_x26 : p 5 6) (_x16 : p 2 5) (_x11 : ¬ p 1 5) (_x13 : ¬ p 1 7) (_x12 : p 1 6) (_x25 : ¬ p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 0 4 := Classical.byContradiction (fun t => c1247 h t _x3 _x20 _x11 _x13 _x25)
  have h2 : ¬ p 0 1 := fun t => c718 h h1 t _x12 _x26 _x16 _x15
  have h3 : p 1 4 := Classical.byContradiction (fun t => c1199 h _x3 h2 t _x25 h0 _x20)
  have h4 : ¬ p 2 3 := fun t => c7920 h _x25 _x12 _x11 t h2 _x16 _x20 _x3 _x26
  have h5 : ¬ p 0 2 := fun t => c748 h h1 t _x16 _x26 _x12 h3
  exact c527 h h5 h2 _x13 h0 _x20 h4
theorem c8064 (_x16 : p 2 5) (_x21 : p 3 6) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c8027 h t _x20 _x3 _x6 _x15
  have h2 : ¬ p 1 7 := fun t => c8054 h t _x20 _x3 _x6 _x15
  have h3 : ¬ p 1 5 := fun t => c8062 h t _x20 _x3 _x6 _x15
  have h4 : p 0 4 := Classical.byContradiction (fun t => c1247 h t _x3 _x20 h3 h2 h1)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c8035 h t _x20 _x3 _x6 _x15)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h7 : ¬ p 5 6 := fun t => c8063 h t _x16 h3 h2 h5 h1 _x20 _x3 _x15
  have h8 : p 1 3 := Classical.byContradiction (fun t => c1395 h _x6 _x3 t h2 h0 h7)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c1971 h _x6 _x3 t h1 h0 h7)
  have h10 : ¬ p 0 1 := fun t => c142 h h4 t h8 _x21 h6 _x15
  have h11 : ¬ p 4 5 := fun t => c2106 h h5 h8 h9 t _x16 h6
  exact c1219 h _x3 h10 h2 h1 h11 _x20
theorem c8065 (_x26 : ¬ p 5 6) (_x21 : p 3 6) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 2 5 := fun t => c8064 h t _x21 _x20 _x3 _x6 _x15
  have h2 : ¬ p 4 7 := fun t => c8027 h t _x20 _x3 _x6 _x15
  have h3 : ¬ p 1 7 := fun t => c8054 h t _x20 _x3 _x6 _x15
  have h4 : ¬ p 1 5 := fun t => c8062 h t _x20 _x3 _x6 _x15
  have h5 : p 0 4 := Classical.byContradiction (fun t => c1247 h t _x3 _x20 h4 h3 h2)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c8035 h t _x20 _x3 _x6 _x15)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c1975 h _x6 _x3 _x20 h0 h2 t)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c1395 h _x6 _x3 t h3 h0 _x26)
  have h10 : p 3 7 := Classical.byContradiction (fun t => c1407 h _x6 _x3 t h3 h4 _x26)
  have h11 : ¬ p 0 1 := fun t => c142 h h5 t h9 _x21 h8 _x15
  have h12 : ¬ p 2 7 := fun t => c2320 h h6 h9 h10 t _x15 h7
  exact c519 h _x3 h11 h3 h12 h1 _x20
theorem c8066 (_x1 : ¬ p 0 1) (_x26 : p 5 6) (_x16 : ¬ p 2 5) (_x21 : p 3 6) (_x4 : p 0 4) (_x13 : ¬ p 1 7) (_x12 : p 1 6) (_x25 : ¬ p 4 7) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x17 : p 2 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 7 := Classical.byContradiction (fun t => c519 h _x3 _x1 _x13 t _x16 _x20)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c1199 h _x3 _x1 t _x25 h0 _x20)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c1219 h _x3 _x1 _x13 _x25 t _x20)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c525 h _x3 _x1 _x13 h0 _x16 t)
  have h5 : ¬ p 0 7 := fun t => c958 h t _x4 h2 _x12 _x17 h1
  have h6 : ¬ p 1 2 := fun t => c2052 h h2 t h4 _x21 _x26 h3
  exact c583 h h5 _x3 _x20 _x16 h6 _x13
theorem c8067 (_x21 : p 3 6) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 4 7 := fun t => c8027 h t _x20 _x3 _x6 _x15
  have h2 : ¬ p 1 7 := fun t => c8054 h t _x20 _x3 _x6 _x15
  have h3 : ¬ p 1 5 := fun t => c8062 h t _x20 _x3 _x6 _x15
  have h4 : p 0 4 := Classical.byContradiction (fun t => c1247 h t _x3 _x20 h3 h2 h1)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c8035 h t _x20 _x3 _x6 _x15)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h7 : ¬ p 2 5 := fun t => c8064 h t _x21 _x20 _x3 _x6 _x15
  have h8 : p 5 6 := Classical.byContradiction (fun t => c8065 h t _x21 _x20 _x3 _x6 _x15)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c8066 h t h8 h7 _x21 h4 h2 h5 h1 _x20 _x3 h6)
  have h10 : ¬ p 1 3 := fun t => c142 h h4 h9 t _x21 h6 _x15
  have h11 : ¬ p 2 3 := fun t => c162 h h4 h9 h5 _x21 t _x15
  have h12 : p 0 2 := Classical.byContradiction (fun t => c555 h _x3 t h7 h0 h2 h10)
  have h13 : p 1 4 := Classical.byContradiction (fun t => c2215 h t h10 h11 h7 h0 h1)
  have h14 : p 4 5 := Classical.byContradiction (fun t => c2213 h h2 h10 h11 h7 t h1)
  exact c692 h h12 h9 h13 h14 h8 h6
theorem c8068 (_x14 : ¬ p 2 3) (_x23 : ¬ p 4 5) (_x16 : ¬ p 2 5) (_x2 : p 0 2) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x13 : ¬ p 1 7) (_x12 : p 1 6) (_x25 : ¬ p 4 7) (_x17 : p 2 6) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c2213 h _x13 t _x14 _x16 _x23 _x25)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2279 h _x13 _x11 _x23 t _x14 _x18)
  exact c198 h _x4 _x2 _x17 _x12 h0 h1
theorem c8069 (_x23 : ¬ p 4 5) (_x16 : ¬ p 2 5) (_x2 : p 0 2) (_x18 : ¬ p 2 7) (_x1 : p 0 1) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x13 : ¬ p 1 7) (_x12 : p 1 6) (_x24 : p 4 6) (_x25 : ¬ p 4 7) (_x17 : p 2 6) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c8068 h t _x23 _x16 _x2 _x18 _x4 _x11 _x13 _x12 _x25 _x17)
  have h1 : ¬ p 1 3 := fun t => c136 h _x4 _x1 t h0 _x17 _x24
  have h2 : ¬ p 3 4 := fun t => c158 h _x4 _x1 _x12 _x17 h0 t
  exact c2225 h _x13 h1 h2 _x23 _x16 _x18
theorem c8070 (_x26 : ¬ p 5 6) (_x2 : p 0 2) (_x4 : p 0 4) (_x13 : ¬ p 1 7) (_x12 : p 1 6) (_x25 : ¬ p 4 7) (_x3 : ¬ p 0 3) (_x17 : p 2 6) (_x6 : ¬ p 0 6) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c1395 h _x6 _x3 t _x13 h0 _x26)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c1971 h _x6 _x3 t _x25 h0 _x26)
  exact c198 h _x4 _x2 _x17 _x12 h1 h2
theorem c8071 (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h2 : ¬ p 4 7 := fun t => c8027 h t _x20 _x3 _x6 _x15
  have h3 : p 4 6 := Classical.byContradiction (fun t => c1975 h _x6 _x3 _x20 h0 h2 t)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c8035 h t _x20 _x3 _x6 _x15)
  have h5 : ¬ p 1 7 := fun t => c8054 h t _x20 _x3 _x6 _x15
  have h6 : ¬ p 1 5 := fun t => c8062 h t _x20 _x3 _x6 _x15
  have h7 : p 0 4 := Classical.byContradiction (fun t => c1247 h t _x3 _x20 h6 h5 h2)
  have h8 : ¬ p 3 6 := fun t => c8067 h t _x20 _x3 _x6 _x15
  have h9 : p 0 1 := Classical.byContradiction (fun t => c1389 h _x6 t h5 h0 _x20 h8)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1435 h t _x6 h8 _x20 h6 h5)
  have h11 : ¬ p 2 7 := fun t => c926 h h10 h9 h4 h3 _x15 t
  have h12 : p 0 2 := Classical.byContradiction (fun t => c559 h _x3 t h11 h5 h6 _x20)
  have h13 : p 5 6 := Classical.byContradiction (fun t => c8070 h t h12 h7 h5 h4 h2 _x3 h1 _x6)
  have h14 : ¬ p 2 5 := fun t => c718 h h7 h9 h4 h13 t _x15
  have h15 : ¬ p 4 5 := fun t => c720 h h12 h9 h4 h13 t _x15
  exact c8069 h h15 h14 h12 h11 h9 h7 h6 h5 h4 h3 h2 h1
theorem c8072 (_x1 : p 0 1) (_x26 : p 5 6) (_x23 : ¬ p 4 5) (_x4 : p 0 4) (_x9 : p 1 3) (_x20 : p 3 5) (_x3 : ¬ p 0 3) (_x17 : p 2 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 0 2 := fun t => c380 h t _x1 _x9 _x20 _x26 _x17
  have h1 : ¬ p 2 5 := fun t => c22 h _x4 _x1 _x9 _x20 t _x15
  have h2 : ¬ p 3 6 := fun t => c142 h _x4 _x1 _x9 t _x17 _x15
  have h3 : ¬ p 4 6 := fun t => c1064 h _x4 _x1 _x9 _x20 _x26 t
  exact c1543 h _x3 h0 h1 _x23 h3 h2
theorem c8073 (_x13 : ¬ p 1 7) (_x26 : p 5 6) (_x23 : ¬ p 4 5) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 5 := Classical.byContradiction (fun t => c8071 h t _x3 _x6 _x15)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h1 _x6)
  have h4 : ¬ p 1 4 := fun t => c2116 h t h3 h1 _x26 h2 _x15
  have h5 : ¬ p 0 1 := fun t => c8072 h t _x26 _x23 _x4 h3 h1 _x3 h2 _x15
  have h6 : p 3 7 := Classical.byContradiction (fun t => c1195 h _x3 h5 h4 _x23 h0 t)
  have h7 : ¬ p 4 7 := fun t => c2608 h h2 _x15 t h6 h1 _x26
  have h8 : p 3 4 := Classical.byContradiction (fun t => c1223 h _x3 h5 _x13 h0 _x23 t)
  have h9 : p 4 6 := Classical.byContradiction (fun t => c1461 h _x6 h5 _x13 h0 _x23 t)
  have h10 : ¬ p 0 2 := fun t => c1558 h _x4 t h2 _x26 h1 h8
  have h11 : ¬ p 0 7 := fun t => c2006 h t _x4 h9 _x26 h1 h6
  exact c7888 h h11 h1 _x6 h7 h10 h6 _x26 _x15
theorem c8074 (_x26 : p 5 6) (_x12 : p 1 6) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 5 := Classical.byContradiction (fun t => c8071 h t _x3 _x6 _x15)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h1 _x6)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h4 : ¬ p 4 5 := fun t => c2114 h _x12 h2 h1 t _x15 h3
  have h5 : ¬ p 1 4 := fun t => c2116 h t h2 h1 _x26 h3 _x15
  have h6 : ¬ p 0 1 := fun t => c8072 h t _x26 h4 _x4 h2 h1 _x3 h3 _x15
  have h7 : p 3 7 := Classical.byContradiction (fun t => c1195 h _x3 h6 h5 h4 h0 t)
  have h8 : ¬ p 4 7 := fun t => c2608 h h3 _x15 t h7 h1 _x26
  have h9 : p 1 7 := Classical.byContradiction (fun t => c8073 h t _x26 h4 _x4 _x3 _x6 _x15)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c7727 h h3 _x26 _x6 h8 t _x15 h1)
  exact c962 h h10 _x4 _x15 h3 _x12 h9
theorem c8075 (_x25 : ¬ p 4 7) (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x12 : p 1 6) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 5 := Classical.byContradiction (fun t => c8071 h t _x3 _x6 _x15)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h1 _x6)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h4 : ¬ p 4 5 := fun t => c2114 h _x12 h2 h1 t _x15 h3
  have h5 : p 3 4 := Classical.byContradiction (fun t => c1971 h _x6 _x3 t _x25 h0 _x26)
  have h6 : p 3 7 := Classical.byContradiction (fun t => c1985 h _x6 _x3 t _x25 h4 _x26)
  exact c2344 h _x13 _x12 h3 _x15 h5 h6
theorem c8076 (_x13 : p 1 7) (_x12 : p 1 6) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 6 := fun t => c8074 h t _x12 _x4 _x3 _x6 _x15
  have h1 : p 3 5 := Classical.byContradiction (fun t => c8071 h t _x3 _x6 _x15)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h3 : ¬ p 0 7 := fun t => c962 h t _x4 _x15 h2 _x12 _x13
  have h4 : p 4 7 := Classical.byContradiction (fun t => c8075 h t _x13 h0 _x12 _x3 _x6 _x15)
  have h5 : ¬ p 0 2 := fun t => c948 h _x4 t h2 _x12 _x13 h4
  exact c7704 h h4 h3 h5 _x15 _x6 h1
theorem c8077 (_x1 : ¬ p 0 1) (_x13 : ¬ p 1 7) (_x26 : ¬ p 5 6) (_x12 : p 1 6) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : p 3 5 := Classical.byContradiction (fun t => c8071 h t _x3 _x6 _x15)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h1 _x6)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h4 : ¬ p 4 5 := fun t => c2114 h _x12 h2 h1 t _x15 h3
  have h5 : p 4 7 := Classical.byContradiction (fun t => c1457 h _x6 _x1 _x13 t h4 _x26)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c1223 h _x3 _x1 _x13 h0 h4 t)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c1461 h _x6 _x1 _x13 h0 h4 t)
  have h8 : ¬ p 3 7 := fun t => c2324 h _x12 h2 t h5 _x15 h3
  have h9 : ¬ p 2 7 := fun t => c2312 h _x12 h2 h6 h5 t h3
  have h10 : ¬ p 2 5 := fun t => c2110 h _x12 h2 h1 t _x15 h7
  exact c1863 h _x6 _x3 h8 h9 h10 _x26
theorem c8078 (_x25 : p 4 7) (_x12 : p 1 6) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c8071 h t _x3 _x6 _x15)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h0 _x6)
  have h2 : ¬ p 5 6 := fun t => c8074 h t _x12 _x4 _x3 _x6 _x15
  have h3 : ¬ p 1 7 := fun t => c8076 h t _x12 _x4 _x3 _x6 _x15
  have h4 : p 0 1 := Classical.byContradiction (fun t => c8077 h t h3 h2 _x12 _x3 _x6 _x15)
  have h5 : ¬ p 2 5 := fun t => c22 h _x4 h4 h1 h0 t _x15
  have h6 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h7 : ¬ p 3 7 := fun t => c2324 h _x12 h1 t _x25 _x15 h6
  have h8 : ¬ p 2 7 := fun t => c924 h _x4 h4 _x12 h6 t _x25
  exact c1863 h _x6 _x3 h7 h8 h5 h2
theorem c8079 (_x12 : p 1 6) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c8071 h t _x3 _x6 _x15)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h0 _x6)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h3 : ¬ p 4 5 := fun t => c2114 h _x12 h1 h0 t _x15 h2
  have h4 : ¬ p 5 6 := fun t => c8074 h t _x12 _x4 _x3 _x6 _x15
  have h5 : ¬ p 1 7 := fun t => c8076 h t _x12 _x4 _x3 _x6 _x15
  have h6 : p 0 1 := Classical.byContradiction (fun t => c8077 h t h5 h4 _x12 _x3 _x6 _x15)
  have h7 : ¬ p 2 5 := fun t => c22 h _x4 h6 h1 h0 t _x15
  have h8 : ¬ p 3 6 := fun t => c142 h _x4 h6 h1 t h2 _x15
  have h9 : ¬ p 4 7 := fun t => c8078 h t _x12 _x4 _x3 _x6 _x15
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1981 h t _x3 h8 h4 h3 h9)
  have h11 : p 3 7 := Classical.byContradiction (fun t => c1985 h _x6 _x3 t h9 h3 h4)
  have h12 : ¬ p 0 2 := fun t => c8070 h h4 t _x4 h5 _x12 h9 _x3 h2 _x6
  have h13 : ¬ p 4 6 := fun t => c1350 h h10 _x4 t _x12 h1 h11
  exact c1543 h _x3 h12 h7 h3 h13 h8
theorem c8080 (_x1 : p 0 1) (_x22 : p 3 7) (_x25 : ¬ p 4 7) (_x26 : ¬ p 5 6) (_x4 : p 0 4) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 5 7 := fun t => c7412 h t
  have h1 : ¬ p 1 6 := fun t => c8079 h t _x4 _x3 _x6 _x15
  have h2 : p 3 5 := Classical.byContradiction (fun t => c8071 h t _x3 _x6 _x15)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c7670 h t _x15 h2 _x6)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c7940 h t _x6 _x15)
  have h5 : ¬ p 2 5 := fun t => c22 h _x4 _x1 h3 h2 t _x15
  have h6 : ¬ p 3 6 := fun t => c142 h _x4 _x1 h3 t h4 _x15
  have h7 : ¬ p 2 7 := fun t => c262 h _x4 _x1 h3 _x22 t _x15
  have h8 : p 1 4 := Classical.byContradiction (fun t => c2463 h h1 t _x25 h7 h5 _x26)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c1851 h _x6 _x3 t h7 h0 _x26)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1861 h t _x3 h6 _x26 h5 h7)
  exact c266 h h10 _x1 h8 _x15 h9 _x22
end A5.SixCert
