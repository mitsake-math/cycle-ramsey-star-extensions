import A5Cert47
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c9959 (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x5 : ¬ p 0 5) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c9954 h t _x7 _x6 _x11 _x22)
  have h1 : ¬ p 3 5 := fun t => c1432 h _x7 _x6 h0 _x11 t _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : ¬ p 1 3 := fun t => c9956 h t _x26 _x10 _x5 h1 h0 _x7 _x6 _x22
  have h4 : p 2 6 := Classical.byContradiction (fun t => c9957 h t _x26 _x10 _x5 h1 h0 _x7 _x22)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c9958 h t _x26 _x10 _x5 _x7 _x6 _x11 _x22)
  have h6 : ¬ p 0 3 := fun t => c5541 h t h5
  have h7 : ¬ p 4 7 := fun t => c946 h _x7 h5 h4 h0 _x10 t
  have h8 : p 2 3 := Classical.byContradiction (fun t => c9069 h _x5 t h6 h7)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c8909 h _x5 t h3 h2 h7)
  exact c610 h _x7 h9 h0 h4 h8 _x22
theorem c9960 (_x10 : p 1 4) (_x5 : ¬ p 0 5) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c9954 h t _x7 _x6 _x11 _x22)
  have h1 : ¬ p 3 5 := fun t => c1432 h _x7 _x6 h0 _x11 t _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : p 5 6 := Classical.byContradiction (fun t => c9959 h t _x10 _x5 _x7 _x6 _x11 _x22)
  have h4 : ¬ p 1 3 := fun t => c1438 h _x7 _x6 h3 _x11 t _x22
  have h5 : ¬ p 4 7 := fun t => c1510 h _x7 _x6 h3 _x11 _x10 t
  have h6 : p 0 1 := Classical.byContradiction (fun t => c8909 h _x5 t h4 h2 h5)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c8908 h h4 t h1 h5)
  have h8 : ¬ p 3 6 := fun t => c1374 h _x7 h6 _x11 h3 t _x22
  have h9 : ¬ p 2 7 := fun t => c1054 h _x7 _x6 h3 _x11 h7 t
  have h10 : ¬ p 2 3 := fun t => c662 h _x7 _x6 h0 h7 t _x22
  have h11 : p 4 6 := Classical.byContradiction (fun t => c8984 h h1 h9 h8 t)
  have h12 : p 0 4 := Classical.byContradiction (fun t => c1737 h _x5 t h5 h9 h10 h1)
  have h13 : p 0 2 := Classical.byContradiction (fun t => c1673 h _x5 t h9 h5 h2 h1)
  exact c728 h h12 h13 h7 _x11 h3 h11
theorem c9961 (_x26 : p 5 6) (_x5 : ¬ p 0 5) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 4 := fun t => c9960 h t _x5 _x7 _x6 _x11 _x22
  have h1 : p 1 6 := Classical.byContradiction (fun t => c9954 h t _x7 _x6 _x11 _x22)
  have h2 : ¬ p 3 5 := fun t => c1432 h _x7 _x6 h1 _x11 t _x22
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : ¬ p 1 3 := fun t => c1438 h _x7 _x6 _x26 _x11 t _x22
  have h5 : p 0 2 := Classical.byContradiction (fun t => c9397 h h2 h4 _x5 t h0)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c8924 h h2 h4 t h0)
  have h7 : ¬ p 0 3 := fun t => c5541 h t h5
  have h8 : ¬ p 1 7 := fun t => c1024 h _x6 h5 h6 t _x11 _x26
  exact c9365 h _x5 h8 h3 h7 h0
theorem c9962 (_x2 : p 0 2) (_x5 : ¬ p 0 5) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c9961 h t _x5 _x7 _x6 _x11 _x22
  have h1 : ¬ p 1 4 := fun t => c9960 h t _x5 _x7 _x6 _x11 _x22
  have h2 : p 1 6 := Classical.byContradiction (fun t => c9954 h t _x7 _x6 _x11 _x22)
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h5 : p 1 7 := Classical.byContradiction (fun t => c9365 h _x5 t h3 h4 h1)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c8990 h _x5 h3 h4 t)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c9068 h h3 h0 t _x5 h4)
  have h8 : ¬ p 2 5 := fun t => c1052 h _x7 _x6 h7 t _x11 h5
  have h9 : ¬ p 1 3 := fun t => c644 h _x6 _x2 h6 _x22 t h2
  exact c9111 h h8 h9 h1 _x5 h4
theorem c9963 (_x5 : ¬ p 0 5) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c9954 h t _x7 _x6 _x11 _x22)
  have h1 : ¬ p 3 5 := fun t => c1432 h _x7 _x6 h0 _x11 t _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : ¬ p 1 4 := fun t => c9960 h t _x5 _x7 _x6 _x11 _x22
  have h4 : ¬ p 5 6 := fun t => c9961 h t _x5 _x7 _x6 _x11 _x22
  have h5 : ¬ p 0 2 := fun t => c9962 h t _x5 _x7 _x6 _x11 _x22
  have h6 : p 1 7 := Classical.byContradiction (fun t => c9044 h t h5 _x5 h3)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c9046 h h4 h2 _x5 t h5)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c53 h _x5 h5 t h3 h2 h1)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c9397 h h1 t _x5 h5 h3)
  have h10 : ¬ p 2 3 := fun t => c672 h _x7 _x6 h7 t h8 h6
  have h11 : p 0 1 := Classical.byContradiction (fun t => c9398 h h10 h1 t _x5 h3)
  have h12 : p 4 7 := Classical.byContradiction (fun t => c9375 h _x5 h2 h10 t h5)
  have h13 : p 4 6 := Classical.byContradiction (fun t => c1515 h _x5 h5 h10 h2 t h4)
  exact c1300 h _x6 h11 h9 _x22 h12 h13
theorem c9964 (_x26 : ¬ p 5 6) (_x10 : ¬ p 1 4) (_x21 : ¬ p 3 6) (_x5 : p 0 5) (_x20 : ¬ p 3 5) (_x12 : p 1 6) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x19 : ¬ p 3 4) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c8982 h _x19 t _x26 _x21)
  have h1 : ¬ p 2 6 := fun t => c1030 h _x7 _x5 _x11 _x12 t h0
  have h2 : ¬ p 2 5 := fun t => c1048 h _x7 _x6 _x12 _x11 t h0
  have h3 : p 1 2 := Classical.byContradiction (fun t => c2085 h _x10 t h1 _x26 _x20 _x19)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c8936 h _x21 _x20 t h1)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c9621 h _x26 _x19 t h2 _x21)
  exact c900 h _x5 h5 h4 h0 h3 _x11
theorem c9965 (_x10 : ¬ p 1 4) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c9954 h t _x7 _x6 _x11 _x22)
  have h1 : p 0 5 := Classical.byContradiction (fun t => c9963 h t _x7 _x6 _x11 _x22)
  have h2 : ¬ p 3 6 := fun t => c1414 h _x7 h1 _x11 h0 t _x22
  have h3 : ¬ p 3 5 := fun t => c1432 h _x7 _x6 h0 _x11 t _x22
  have h4 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h5 : p 5 6 := Classical.byContradiction (fun t => c9964 h t _x10 h2 h1 h3 h0 _x7 _x6 _x11 h4)
  have h6 : ¬ p 1 3 := fun t => c1438 h _x7 _x6 h5 _x11 t _x22
  have h7 : p 2 7 := Classical.byContradiction (fun t => c8924 h h3 h6 t _x10)
  have h8 : ¬ p 2 6 := fun t => c1030 h _x7 h1 _x11 h0 t h7
  have h9 : ¬ p 2 5 := fun t => c1048 h _x7 _x6 h0 _x11 t h7
  have h10 : ¬ p 1 2 := fun t => c1054 h _x7 _x6 h5 _x11 t h7
  have h11 : p 4 5 := Classical.byContradiction (fun t => c2079 h _x10 h10 h8 h2 h3 t)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c9189 h t h6 h9 h4)
  have h13 : p 4 6 := Classical.byContradiction (fun t => c2111 h _x10 h6 h3 h9 h8 t)
  exact c1508 h _x7 _x6 h13 h11 _x11 h12
theorem c9966 (_x26 : p 5 6) (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c9965 h t _x7 _x6 _x11 _x22)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c9954 h t _x7 _x6 _x11 _x22)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c9963 h t _x7 _x6 _x11 _x22)
  have h3 : ¬ p 3 6 := fun t => c1414 h _x7 h2 _x11 h1 t _x22
  have h4 : ¬ p 3 5 := fun t => c1432 h _x7 _x6 h1 _x11 t _x22
  have h5 : ¬ p 1 3 := fun t => c1438 h _x7 _x6 _x26 _x11 t _x22
  have h6 : ¬ p 4 7 := fun t => c1510 h _x7 _x6 _x26 _x11 h0 t
  have h7 : p 1 2 := Classical.byContradiction (fun t => c8908 h h5 t h4 h6)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c8936 h h3 h4 h6 t)
  have h9 : ¬ p 2 7 := fun t => c1054 h _x7 _x6 _x26 _x11 h7 t
  have h10 : ¬ p 1 7 := fun t => c1040 h _x7 h2 _x26 h8 h7 t
  have h11 : ¬ p 4 5 := fun t => c790 h _x6 h2 t h0 h7 h8
  exact c9245 h h10 h4 h9 h5 h11
theorem c9967 (_x7 : p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : p 1 6 := Classical.byContradiction (fun t => c9954 h t _x7 _x6 _x11 _x22)
  have h2 : ¬ p 3 5 := fun t => c1432 h _x7 _x6 h1 _x11 t _x22
  have h3 : p 0 5 := Classical.byContradiction (fun t => c9963 h t _x7 _x6 _x11 _x22)
  have h4 : ¬ p 3 6 := fun t => c1414 h _x7 h3 _x11 h1 t _x22
  have h5 : ¬ p 5 6 := fun t => c9966 h t _x7 _x6 _x11 _x22
  have h6 : p 2 7 := Classical.byContradiction (fun t => c8982 h h0 t h5 h4)
  have h7 : ¬ p 2 6 := fun t => c1030 h _x7 h3 _x11 h1 t h6
  have h8 : ¬ p 2 5 := fun t => c1048 h _x7 _x6 h1 _x11 t h6
  have h9 : p 4 7 := Classical.byContradiction (fun t => c8936 h h4 h2 t h7)
  have h10 : p 0 4 := Classical.byContradiction (fun t => c9621 h h5 h0 t h8 h4)
  have h11 : ¬ p 4 5 := fun t => c1504 h _x7 _x6 h1 _x11 t h9
  have h12 : ¬ p 4 6 := fun t => c1486 h _x7 h3 _x11 h1 t h9
  have h13 : ¬ p 1 2 := fun t => c972 h _x6 h10 h9 h6 t h1
  have h14 : ¬ p 1 3 := fun t => c1356 h _x6 h10 h9 _x22 t h1
  exact c2083 h h14 h13 h7 h12 h11 h2
theorem c9968 (_x21 : ¬ p 3 6) (_x1 : p 0 1) (_x2 : p 0 2) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : p 4 6 := Classical.byContradiction (fun t => c9364 h t _x26 _x7 h1 h0)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c9187 h h0 _x7 h1 t)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c9147 h t _x26 _x21 h0 _x7)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c8982 h h0 t _x26 _x21)
  have h6 : ¬ p 1 6 := fun t => c744 h h4 _x2 h3 _x11 t h2
  have h7 : ¬ p 1 3 := fun t => c502 h _x5 _x1 t _x22 h5 h3
  exact c9351 h _x26 h7 h1 h6 _x7
theorem c9969 (_x20 : ¬ p 3 5) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c9967 h t _x6 _x11 _x22
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : p 0 2 := Classical.byContradiction (fun t => c9049 h h1 t _x20 h0)
  have h3 : ¬ p 0 3 := fun t => c5541 h t h2
  have h4 : p 2 5 := Classical.byContradiction (fun t => c9187 h h1 h0 h3 t)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c9364 h t _x26 h0 h3 h1)
  have h6 : ¬ p 1 4 := fun t => c742 h _x6 h2 h4 _x11 t h5
  have h7 : p 0 1 := Classical.byContradiction (fun t => c9333 h _x20 t h1 h0 h6)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c9968 h t h7 h2 _x26 _x5 h0 _x11 _x22)
  have h9 : ¬ p 1 7 := fun t => c1416 h _x6 _x5 _x11 t _x22 h8
  have h10 : ¬ p 2 3 := fun t => c386 h _x6 h7 _x11 h4 t h8
  exact c9084 h h9 h10 _x20 h6
theorem c9970 (_x2 : p 0 2) (_x12 : p 1 6) (_x10 : ¬ p 1 4) (_x13 : ¬ p 1 7) (_x20 : p 3 5) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : ¬ p 2 3 := fun t => c426 h _x6 _x2 t _x20 _x11 _x12
  exact c9109 h _x13 h1 h0 _x10 _x7
theorem c9971 (_x10 : ¬ p 1 4) (_x18 : ¬ p 2 7) (_x16 : p 2 5) (_x13 : ¬ p 1 7) (_x20 : p 3 5) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x19 : ¬ p 3 4) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c9086 h _x26 _x18 t _x10)
  have h1 : ¬ p 0 2 := fun t => c9970 h t h0 _x10 _x13 _x20 _x7 _x6 _x11
  have h2 : p 1 3 := Classical.byContradiction (fun t => c9370 h _x13 t h1 _x7 _x19)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c305 h _x7 h1 t _x19 _x10 _x13)
  exact c476 h _x6 _x5 _x16 h3 h2 h0
theorem c9972 (_x24 : p 4 6) (_x10 : p 1 4) (_x16 : p 2 5) (_x13 : ¬ p 1 7) (_x21 : p 3 6) (_x20 : p 3 5) (_x5 : p 0 5) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) : False := by
  have h0 : ¬ p 0 4 := fun t => c1146 h _x6 t _x10 _x11 _x20 _x21
  have h1 : ¬ p 1 3 := fun t => c1170 h _x6 _x5 _x20 t _x10 _x24
  have h2 : ¬ p 2 3 := fun t => c2148 h _x11 _x10 _x24 _x21 t _x16
  exact c9155 h h2 h0 _x7 _x13 h1
theorem c9973 (_x16 : p 2 5) (_x21 : p 3 6) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c1416 h _x6 _x5 _x11 t _x22 _x21
  have h1 : p 3 5 := Classical.byContradiction (fun t => c9969 h t _x26 _x5 _x6 _x11 _x22)
  have h2 : ¬ p 0 7 := fun t => c9967 h t _x6 _x11 _x22
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : ¬ p 2 7 := fun t => c1872 h _x6 _x5 _x16 t _x22 _x21
  have h5 : p 1 4 := Classical.byContradiction (fun t => c9971 h t h4 _x16 h0 h1 _x26 _x5 h2 _x6 _x11 h3)
  have h6 : ¬ p 0 4 := fun t => c1146 h _x6 t h5 _x11 h1 _x21
  have h7 : ¬ p 4 6 := fun t => c9972 h t h5 _x16 h0 _x21 h1 _x5 h2 _x6 _x11
  have h8 : p 0 1 := Classical.byContradiction (fun t => c9330 h h0 h6 h7 t _x26)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c9079 h h0 h7 t _x26)
  exact c366 h _x6 h8 h9 _x16 h1 _x21
theorem c9974 (_x21 : p 3 6) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c9967 h t _x6 _x11 _x22
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : ¬ p 1 7 := fun t => c1416 h _x6 _x5 _x11 t _x22 _x21
  have h3 : ¬ p 2 5 := fun t => c9973 h t _x21 _x26 _x5 _x6 _x11 _x22
  have h4 : p 0 3 := Classical.byContradiction (fun t => c9187 h h1 h0 t h3)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c9189 h h2 t h3 h1)
  have h6 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h7 : p 4 6 := Classical.byContradiction (fun t => c9053 h _x26 t h6 h0)
  have h8 : ¬ p 1 4 := fun t => c1138 h _x5 h4 _x21 h7 t _x11
  have h9 : ¬ p 4 5 := fun t => c1110 h _x6 h4 h5 _x11 t h7
  exact c865 h h0 h6 h3 h9 h8 h2
theorem c9975 (_x16 : ¬ p 2 5) (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c9969 h t _x26 _x5 _x6 _x11 _x22)
  have h1 : ¬ p 1 6 := fun t => c1420 h _x6 _x5 h0 _x22 _x13 t
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : ¬ p 3 6 := fun t => c9974 h t _x26 _x5 _x6 _x11 _x22
  have h4 : p 2 7 := Classical.byContradiction (fun t => c8982 h h2 t _x26 h3)
  have h5 : ¬ p 2 6 := fun t => c1876 h _x6 _x5 h0 _x22 h4 t
  have h6 : ¬ p 0 7 := fun t => c9967 h t _x6 _x11 _x22
  have h7 : p 0 4 := Classical.byContradiction (fun t => c9147 h t _x26 h3 h2 h6)
  have h8 : ¬ p 4 7 := fun t => c9930 h h7 t _x16 _x13 _x5 h1 _x6 _x11 _x22
  exact c8938 h h3 h8 _x16 h2 h5
theorem c9976 (_x25 : ¬ p 4 7) (_x10 : ¬ p 1 4) (_x17 : ¬ p 2 6) (_x21 : ¬ p 3 6) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : p 2 7 := Classical.byContradiction (fun t => c8982 h h0 t _x26 _x21)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c8918 h _x26 t _x21 _x25 _x10)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c1761 h _x7 t _x17 _x21 h0 _x25)
  exact c562 h _x5 h3 h1 _x22 h2 _x11
theorem c9977 (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c9969 h t _x26 _x5 _x6 _x11 _x22)
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : ¬ p 3 6 := fun t => c9974 h t _x26 _x5 _x6 _x11 _x22
  have h3 : p 2 7 := Classical.byContradiction (fun t => c8982 h h1 t _x26 h2)
  have h4 : ¬ p 2 6 := fun t => c1876 h _x6 _x5 h0 _x22 h3 t
  have h5 : ¬ p 0 7 := fun t => c9967 h t _x6 _x11 _x22
  have h6 : p 0 4 := Classical.byContradiction (fun t => c9147 h t _x26 h2 h1 h5)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c8967 h _x26 t h4 _x10)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c9975 h t h7 _x26 _x5 _x6 _x11 _x22)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c9976 h t _x10 h4 h2 _x26 _x5 h5 _x11 _x22)
  have h10 : ¬ p 4 6 := fun t => c1488 h _x6 _x5 _x11 h7 h9 t
  have h11 : ¬ p 0 3 := fun t => c1704 h h6 t h0 h8 h3 h9
  exact c9364 h h10 _x26 h5 h11 h1
theorem c9978 (_x25 : p 4 7) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c9977 h t _x26 _x5 _x6 _x11 _x22)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c9969 h t _x26 _x5 _x6 _x11 _x22)
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : ¬ p 3 6 := fun t => c9974 h t _x26 _x5 _x6 _x11 _x22
  have h4 : p 2 7 := Classical.byContradiction (fun t => c8982 h h2 t _x26 h3)
  have h5 : ¬ p 2 6 := fun t => c1876 h _x6 _x5 h1 _x22 h4 t
  have h6 : ¬ p 0 7 := fun t => c9967 h t _x6 _x11 _x22
  have h7 : p 0 4 := Classical.byContradiction (fun t => c9147 h t _x26 h3 h2 h6)
  have h8 : ¬ p 0 1 := fun t => c1198 h _x5 t h0 _x25 _x22 h1
  have h9 : ¬ p 0 2 := fun t => c874 h _x5 t h4 _x25 h0 _x11
  have h10 : ¬ p 4 6 := fun t => c2016 h _x6 _x5 h1 _x22 _x25 t
  have h11 : ¬ p 1 3 := fun t => c1284 h _x5 h7 _x25 _x22 t _x11
  exact c139 h h9 h8 h11 h2 h10 h5
theorem c9979 (_x25 : ¬ p 4 7) (_x17 : ¬ p 2 6) (_x7 : ¬ p 0 7) (_x19 : ¬ p 3 4) (_x21 : ¬ p 3 6) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c1761 h _x7 t _x17 _x21 _x19 _x25)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c9217 h _x21 t _x17 _x7 _x25)
  exact c9541 h h1 h0
theorem c9980 (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c9967 h t _x6 _x11 _x22
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : p 3 5 := Classical.byContradiction (fun t => c9969 h t _x26 _x5 _x6 _x11 _x22)
  have h3 : ¬ p 3 6 := fun t => c9974 h t _x26 _x5 _x6 _x11 _x22
  have h4 : p 2 7 := Classical.byContradiction (fun t => c8982 h h1 t _x26 h3)
  have h5 : ¬ p 2 6 := fun t => c1876 h _x6 _x5 h2 _x22 h4 t
  have h6 : ¬ p 4 7 := fun t => c9978 h t _x26 _x5 _x6 _x11 _x22
  exact c9979 h h6 h5 h0 h1 h3
theorem c9981 (_x18 : p 2 7) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c1416 h _x6 _x5 _x11 t _x22 _x21
  have h1 : p 5 6 := Classical.byContradiction (fun t => c9980 h t _x5 _x6 _x11 _x22)
  have h2 : ¬ p 0 7 := fun t => c9967 h t _x6 _x11 _x22
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : ¬ p 2 5 := fun t => c1872 h _x6 _x5 t _x18 _x22 _x21
  have h5 : ¬ p 0 2 := fun t => c1844 h _x5 t _x18 _x22 _x21 h1
  have h6 : ¬ p 1 2 := fun t => c2372 h _x11 t _x18 _x22 _x21 h1
  have h7 : p 0 3 := Classical.byContradiction (fun t => c9187 h h3 h2 t h4)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c9189 h h0 t h4 h3)
  have h9 : p 4 6 := Classical.byContradiction (fun t => c7683 h t _x21 h0 h6 _x17 h1 _x5 h2 h5 h8)
  have h10 : ¬ p 1 4 := fun t => c1138 h _x5 h7 _x21 h9 t _x11
  have h11 : ¬ p 0 4 := fun t => c1164 h _x5 t h9 _x21 h8 _x11
  exact c9127 h h11 h4 h0 h10 h5
theorem c9982 (_x10 : ¬ p 1 4) (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x13 : ¬ p 1 7) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x19 : ¬ p 3 4) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c9370 h _x13 t _x2 _x7 _x19)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c949 h _x7 _x2 _x17 t _x10 _x13)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c305 h _x7 _x2 t _x19 _x10 _x13)
  have h3 : ¬ p 4 5 := fun t => c1110 h _x6 _x3 h0 _x11 t h1
  have h4 : ¬ p 1 2 := fun t => c470 h _x6 _x5 _x11 t h2 _x21
  exact c9405 h h4 h3 _x2 _x7 _x10
theorem c9983 (_x3 : p 0 3) (_x2 : ¬ p 0 2) (_x13 : ¬ p 1 7) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x26 : p 5 6) (_x5 : p 0 5) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x19 : ¬ p 3 4) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c9370 h _x13 t _x2 _x7 _x19)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c9982 h t _x3 _x2 _x13 _x21 _x17 _x5 _x7 _x6 _x11 _x19)
  have h2 : ¬ p 4 5 := fun t => c1106 h _x6 _x3 h0 h1 t _x26
  have h3 : ¬ p 4 6 := fun t => c1108 h _x5 _x3 h0 h1 t _x26
  exact c8943 h h2 h3 _x17 _x7 _x2
theorem c9984 (_x2 : ¬ p 0 2) (_x20 : p 3 5) (_x18 : ¬ p 2 7) (_x13 : ¬ p 1 7) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x26 : p 5 6) (_x5 : p 0 5) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x19 : ¬ p 3 4) : False := by
  have h0 : ¬ p 0 3 := fun t => c9983 h t _x2 _x13 _x21 _x17 _x26 _x5 _x7 _x6 _x11 _x19
  have h1 : p 2 5 := Classical.byContradiction (fun t => c9187 h _x19 _x7 h0 t)
  have h2 : ¬ p 4 6 := fun t => c9637 h _x13 _x2 h0 t _x18 _x19 _x7 h1 _x21 _x20
  exact c1781 h _x7 h0 _x19 h2 _x17 _x18
theorem c9985 (_x20 : p 3 5) (_x18 : ¬ p 2 7) (_x19 : ¬ p 3 4) (_x13 : ¬ p 1 7) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x26 : p 5 6) (_x5 : p 0 5) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c9984 h t _x20 _x18 _x13 _x21 _x17 _x26 _x5 _x7 _x6 _x11 _x19)
  have h1 : ¬ p 0 3 := fun t => c5541 h t h0
  have h2 : ¬ p 1 2 := fun t => c414 h _x6 h0 t _x11 _x20 _x21
  exact c9409 h _x19 h2 h1 _x7 _x13
theorem c9986 (_x18 : ¬ p 2 7) (_x13 : ¬ p 1 7) (_x19 : ¬ p 3 4) (_x11 : p 1 5) (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x26 : p 5 6) (_x5 : p 0 5) (_x7 : ¬ p 0 7) (_x6 : p 0 6) : False := by
  have h0 : ¬ p 3 5 := fun t => c9985 h t _x18 _x19 _x13 _x21 _x17 _x26 _x5 _x7 _x6 _x11
  have h1 : p 4 6 := Classical.byContradiction (fun t => c8987 h h0 _x18 _x17 _x19 t)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c9049 h _x19 t h0 _x7)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c9076 h _x19 h0 t _x13)
  have h4 : ¬ p 0 3 := fun t => c5541 h t h2
  have h5 : ¬ p 1 4 := fun t => c724 h _x5 h2 h3 t h1 _x26
  have h6 : ¬ p 0 4 := fun t => c728 h t h2 h3 _x11 _x26 h1
  exact c9129 h _x13 h6 h5 h4 h0
theorem c9987 (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c9980 h t _x5 _x6 _x11 _x22)
  have h1 : ¬ p 0 7 := fun t => c9967 h t _x6 _x11 _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : ¬ p 1 7 := fun t => c1416 h _x6 _x5 _x11 t _x22 _x21
  have h4 : ¬ p 2 7 := fun t => c9981 h t _x21 _x17 _x5 _x6 _x11 _x22
  exact c9986 h h4 h3 h2 _x11 _x21 _x17 h0 _x5 h1 _x6
theorem c9988 (_x18 : ¬ p 2 7) (_x13 : ¬ p 1 7) (_x21 : ¬ p 3 6) (_x17 : ¬ p 2 6) (_x26 : p 5 6) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : p 4 7 := Classical.byContradiction (fun t => c9979 h t _x17 _x7 h0 _x21)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c8986 h _x21 _x18 _x17 h0 t)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c2329 h _x13 t h0 _x21 _x17 _x18)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c9360 h _x13 _x21 _x18 h0 t)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c1801 h _x7 t h0 _x21 _x17 _x18)
  have h6 : ¬ p 0 3 := fun t => c1986 h _x6 t _x22 h1 h2 _x26
  have h7 : ¬ p 1 3 := fun t => c1356 h _x6 h5 h1 _x22 t h4
  have h8 : p 2 5 := Classical.byContradiction (fun t => c9187 h h0 _x7 h6 t)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c9370 h _x13 h7 t _x7 h0)
  exact c748 h h5 h9 h8 _x26 h4 h3
theorem c9989 (_x2 : p 0 2) (_x18 : p 2 7) (_x13 : ¬ p 1 7) (_x25 : p 4 7) (_x5 : p 0 5) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c9980 h t _x5 _x6 _x11 _x22)
  have h1 : ¬ p 0 7 := fun t => c9967 h t _x6 _x11 _x22
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : ¬ p 3 5 := fun t => c1842 h _x6 _x2 _x18 _x22 t h0
  have h4 : ¬ p 1 4 := fun t => c874 h _x5 _x2 _x18 _x25 t _x11
  have h5 : ¬ p 4 5 := fun t => c1914 h _x6 _x2 _x18 _x25 t h0
  exact c1249 h h1 h2 h3 h5 h4 _x13
theorem c9990 (_x13 : ¬ p 1 7) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 0 7 := fun t => c9967 h t _x6 _x11 _x22
  have h2 : ¬ p 3 6 := fun t => c9987 h t _x17 _x5 _x6 _x11 _x22
  have h3 : p 4 7 := Classical.byContradiction (fun t => c9979 h t _x17 h1 h0 h2)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c9980 h t _x5 _x6 _x11 _x22)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c9988 h t _x13 h2 _x17 h4 h1 _x6 _x22)
  have h6 : ¬ p 0 2 := fun t => c9989 h t h5 _x13 h3 _x5 _x6 _x11 _x22
  have h7 : p 3 5 := Classical.byContradiction (fun t => c9049 h h0 h6 t h1)
  have h8 : ¬ p 4 6 := fun t => c2016 h _x6 _x5 h7 _x22 h3 t
  have h9 : ¬ p 0 4 := fun t => c2008 h _x6 t h3 _x22 h7 h4
  have h10 : p 1 6 := Classical.byContradiction (fun t => c9414 h _x13 h8 h6 h1 t)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c9193 h h8 h9 t _x17 h1)
  have h12 : p 1 4 := Classical.byContradiction (fun t => c949 h h1 h6 _x17 h8 t _x13)
  exact c2464 h h10 h12 h3 h5 h11 h4
theorem c9991 (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c9980 h t _x5 _x6 _x11 _x22)
  have h1 : ¬ p 0 7 := fun t => c9967 h t _x6 _x11 _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : ¬ p 3 6 := fun t => c9987 h t _x17 _x5 _x6 _x11 _x22
  have h4 : p 4 7 := Classical.byContradiction (fun t => c9979 h t _x17 h1 h2 h3)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c9990 h t _x17 _x5 _x6 _x11 _x22)
  have h6 : ¬ p 0 3 := fun t => c1408 h _x6 t _x22 h5 _x11 h0
  have h7 : ¬ p 4 6 := fun t => c1488 h _x6 _x5 _x11 h5 h4 t
  have h8 : p 2 5 := Classical.byContradiction (fun t => c9187 h h2 h1 h6 t)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c9237 h h3 h1 t h6 h7)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c1781 h h1 h6 h2 h7 _x17 t)
  have h11 : ¬ p 1 6 := fun t => c1036 h _x6 _x5 h8 h10 h5 t
  have h12 : ¬ p 0 1 := fun t => c1458 h _x6 t h5 h4 h9 h0
  have h13 : ¬ p 0 2 := fun t => c1914 h _x6 t h10 h4 h9 h0
  exact c9227 h h12 h2 h13 h11 h3
theorem c9992 (_x20 : p 3 5) (_x24 : p 4 6) (_x18 : ¬ p 2 7) (_x3 : ¬ p 0 3) (_x13 : p 1 7) (_x17 : p 2 6) (_x26 : p 5 6) (_x7 : ¬ p 0 7) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 1 4 := fun t => c2534 h _x13 t _x24 _x26 _x20 _x22
  have h2 : ¬ p 1 2 := fun t => c2366 h _x13 t _x17 _x26 _x20 _x22
  exact c341 h _x7 _x3 h0 h1 h2 _x18
theorem c9993 (_x13 : p 1 7) (_x21 : ¬ p 3 6) (_x5 : p 0 5) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9991 h t _x5 _x6 _x11 _x22)
  have h1 : p 5 6 := Classical.byContradiction (fun t => c9980 h t _x5 _x6 _x11 _x22)
  have h2 : ¬ p 0 7 := fun t => c9967 h t _x6 _x11 _x22
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : ¬ p 0 3 := fun t => c1408 h _x6 t _x22 _x13 _x11 h1
  have h5 : ¬ p 2 7 := fun t => c1032 h _x6 _x5 _x11 _x13 t h0
  have h6 : ¬ p 2 3 := fun t => c2406 h _x13 _x11 h1 h0 t _x22
  have h7 : p 4 6 := Classical.byContradiction (fun t => c9120 h _x21 t h5 h4 h2)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c9073 h h6 h2 h4 t)
  have h9 : ¬ p 3 5 := fun t => c9992 h t h7 h5 h4 _x13 h0 h1 h2 _x22
  have h10 : p 0 2 := Classical.byContradiction (fun t => c9049 h h3 t h9 h2)
  have h11 : ¬ p 1 4 := fun t => c754 h _x5 h10 h0 h7 t _x11
  have h12 : ¬ p 0 1 := fun t => c704 h h10 t _x11 h8 h7 h0
  exact c9333 h h9 h12 h3 h2 h11
theorem c9994 (_x2 : p 0 2) (_x18 : ¬ p 2 7) (_x13 : ¬ p 1 7) (_x21 : ¬ p 3 6) (_x26 : p 5 6) (_x5 : p 0 5) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x19 : ¬ p 3 4) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c9360 h _x13 _x21 _x18 _x19 t)
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : p 2 5 := Classical.byContradiction (fun t => c9187 h _x19 _x7 h1 t)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c9409 h _x19 t h1 _x7 _x13)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c9120 h _x21 t _x18 h1 _x7)
  have h5 : ¬ p 0 4 := fun t => c728 h t _x2 h3 _x11 _x26 h4
  have h6 : ¬ p 1 4 := fun t => c786 h _x6 _x5 h2 h3 t h4
  have h7 : p 3 5 := Classical.byContradiction (fun t => c9132 h h5 _x18 t h1)
  exact c9970 h _x2 h0 h6 _x13 h7 _x7 _x6 _x11
theorem c9995 (_x18 : ¬ p 2 7) (_x13 : ¬ p 1 7) (_x21 : ¬ p 3 6) (_x17 : p 2 6) (_x26 : p 5 6) (_x5 : p 0 5) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x19 : ¬ p 3 4) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c9360 h _x13 _x21 _x18 _x19 t)
  have h1 : ¬ p 0 2 := fun t => c9994 h t _x18 _x13 _x21 _x26 _x5 _x7 _x6 _x11 _x19
  have h2 : p 3 5 := Classical.byContradiction (fun t => c9049 h _x19 h1 t _x7)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c9370 h _x13 t h1 _x7 _x19)
  have h4 : ¬ p 1 2 := fun t => c478 h _x6 _x5 h2 h3 t _x17
  have h5 : ¬ p 2 3 := fun t => c472 h _x6 _x5 _x11 h3 t _x17
  have h6 : p 0 3 := Classical.byContradiction (fun t => c9409 h _x19 h4 t _x7 _x13)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c9381 h h5 h4 t _x13 _x19)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c305 h _x7 h1 h5 _x19 t _x13)
  exact c1130 h _x6 h6 h2 h7 h8 h0
theorem c9996 (_x10 : p 1 4) (_x16 : p 2 5) (_x8 : p 1 2) (_x2 : p 0 2) (_x9 : ¬ p 1 3) (_x13 : ¬ p 1 7) (_x21 : ¬ p 3 6) (_x17 : p 2 6) (_x26 : p 5 6) (_x5 : p 0 5) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) : False := by
  have h0 : ¬ p 0 4 := fun t => c762 h _x6 t _x10 _x11 _x16 _x17
  have h1 : ¬ p 4 6 := fun t => c724 h _x5 _x2 _x8 _x10 t _x26
  exact c1351 h _x7 h0 h1 _x21 _x9 _x13
theorem c9997 (_x21 : ¬ p 3 6) (_x5 : p 0 5) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c9991 h t _x5 _x6 _x11 _x22)
  have h1 : p 5 6 := Classical.byContradiction (fun t => c9980 h t _x5 _x6 _x11 _x22)
  have h2 : ¬ p 0 7 := fun t => c9967 h t _x6 _x11 _x22
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : ¬ p 1 7 := fun t => c9993 h t _x21 _x5 _x6 _x11 _x22
  have h5 : p 2 7 := Classical.byContradiction (fun t => c9995 h t h4 _x21 h0 h1 _x5 h2 _x6 _x11 h3)
  have h6 : ¬ p 3 5 := fun t => c1876 h _x6 _x5 t _x22 h5 h0
  have h7 : ¬ p 0 3 := fun t => c1866 h _x5 t _x22 h5 h0 h1
  have h8 : ¬ p 1 3 := fun t => c2394 h _x11 t _x22 h5 h0 h1
  have h9 : p 0 2 := Classical.byContradiction (fun t => c9049 h h3 t h6 h2)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c9076 h h3 h6 t h4)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c9187 h h3 h2 h7 t)
  have h12 : ¬ p 1 4 := fun t => c9996 h t h11 h10 h9 h8 h4 _x21 h0 h1 _x5 h2 _x6 _x11
  have h13 : p 0 1 := Classical.byContradiction (fun t => c9333 h h6 t h3 h2 h12)
  have h14 : p 4 6 := Classical.byContradiction (fun t => c9214 h h4 h6 _x21 h12 t)
  have h15 : p 0 4 := Classical.byContradiction (fun t => c9129 h h4 t h12 h7 h6)
  exact c700 h h15 h13 _x11 h11 h0 h14
theorem c9998 (_x18 : p 2 7) (_x21 : p 3 6) (_x17 : p 2 6) (_x26 : p 5 6) (_x5 : p 0 5) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 2 5 := fun t => c1872 h _x6 _x5 t _x18 _x22 _x21
  have h2 : ¬ p 0 3 := fun t => c1866 h _x5 t _x22 _x18 _x17 _x26
  exact c9187 h h0 _x7 h2 h1
theorem c9999 (_x3 : ¬ p 0 3) (_x18 : ¬ p 2 7) (_x13 : ¬ p 1 7) (_x21 : p 3 6) (_x17 : p 2 6) (_x26 : p 5 6) (_x5 : p 0 5) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x19 : ¬ p 3 4) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c9187 h _x19 _x7 _x3 t)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c9409 h _x19 t _x3 _x7 _x13)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c9367 h _x19 _x13 _x18 _x3 t)
  have h3 : ¬ p 2 3 := fun t => c470 h _x6 _x5 _x11 h1 t _x21
  have h4 : ¬ p 1 3 := fun t => c474 h _x6 _x5 h0 h1 t _x21
  have h5 : p 4 5 := Classical.byContradiction (fun t => c9073 h h3 _x7 _x3 t)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c9109 h _x13 h3 _x3 t _x7)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c9370 h _x13 h4 t _x7 _x19)
  exact c692 h h7 h2 h6 h5 _x26 _x17
theorem c10000 (_x18 : ¬ p 2 7) (_x13 : ¬ p 1 7) (_x19 : ¬ p 3 4) (_x21 : p 3 6) (_x17 : p 2 6) (_x26 : p 5 6) (_x5 : p 0 5) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c9999 h t _x18 _x13 _x21 _x17 _x26 _x5 _x7 _x6 _x11 _x19)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : ¬ p 1 2 := fun t => c468 h _x5 h0 _x21 _x17 t _x11
  have h3 : p 1 3 := Classical.byContradiction (fun t => c9370 h _x13 t h1 _x7 _x19)
  have h4 : ¬ p 2 3 := fun t => c472 h _x6 _x5 _x11 h3 t _x17
  have h5 : p 4 5 := Classical.byContradiction (fun t => c9381 h h4 h2 t _x13 _x19)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c359 h _x7 t _x19 h4 h2 _x13)
  exact c1158 h _x6 h6 h5 _x11 h3 _x21
theorem c10001 (_x5 : p 0 5) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c9967 h t _x6 _x11 _x22
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : p 5 6 := Classical.byContradiction (fun t => c9980 h t _x5 _x6 _x11 _x22)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c9991 h t _x5 _x6 _x11 _x22)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c9997 h t _x5 _x6 _x11 _x22)
  have h5 : ¬ p 1 7 := fun t => c1416 h _x6 _x5 _x11 t _x22 h4
  have h6 : ¬ p 2 7 := fun t => c9998 h t h4 h3 h2 _x5 h0 _x6 _x22
  exact c10000 h h6 h5 h1 h4 h3 h2 _x5 h0 _x6 _x11
theorem c10002 (_x18 : ¬ p 2 7) (_x26 : p 5 6) (_x21 : p 3 6) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 5 := fun t => c10001 h t _x6 _x11 _x22
  have h1 : ¬ p 0 7 := fun t => c9967 h t _x6 _x11 _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : p 3 5 := Classical.byContradiction (fun t => c9372 h h1 h2 _x18 h0 t)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c8990 h h0 h2 t _x18)
  have h5 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h6 : ¬ p 1 7 := fun t => c1408 h _x6 h4 _x22 t _x11 _x26
  have h7 : p 1 3 := Classical.byContradiction (fun t => c9370 h h6 t h5 h1 h2)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c9044 h h6 h5 h0 t)
  have h9 : ¬ p 0 4 := fun t => c1146 h _x6 t h8 _x11 h3 _x21
  have h10 : ¬ p 4 5 := fun t => c1106 h _x6 h4 h7 h8 t _x26
  have h11 : ¬ p 4 6 := fun t => c1126 h _x6 h4 h3 _x11 h8 t
  have h12 : p 1 2 := Classical.byContradiction (fun t => c9058 h h9 t h0 h6)
  have h13 : p 2 6 := Classical.byContradiction (fun t => c1945 h h1 h0 h10 h11 t _x18)
  exact c462 h _x6 h4 h3 _x11 h12 h13
theorem c10003 (_x13 : ¬ p 1 7) (_x9 : ¬ p 1 3) (_x17 : p 2 6) (_x8 : ¬ p 1 2) (_x21 : p 3 6) (_x5 : ¬ p 0 5) (_x7 : ¬ p 0 7) (_x19 : ¬ p 3 4) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c9146 h t _x9 _x19 _x13 _x5)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c9413 h t _x8 _x7 _x13 _x5)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c9076 h _x19 t _x8 _x13)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c9370 h _x13 _x9 t _x7 _x19)
  exact c1552 h h0 h3 _x17 _x21 h2 h1
theorem c10004 (_x17 : p 2 6) (_x26 : p 5 6) (_x21 : p 3 6) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c10002 h t _x26 _x21 _x6 _x11 _x22)
  have h1 : ¬ p 1 2 := fun t => c2372 h _x11 t h0 _x22 _x21 _x26
  have h2 : ¬ p 0 5 := fun t => c10001 h t _x6 _x11 _x22
  have h3 : ¬ p 0 7 := fun t => c9967 h t _x6 _x11 _x22
  have h4 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h5 : ¬ p 1 3 := fun t => c2394 h _x11 t _x22 h0 _x17 _x26
  have h6 : p 1 7 := Classical.byContradiction (fun t => c10003 h t h5 _x17 h1 _x21 h2 h3 h4)
  have h7 : ¬ p 0 3 := fun t => c1408 h _x6 t _x22 h6 _x11 _x26
  have h8 : ¬ p 2 5 := fun t => c2398 h h6 _x11 t _x17 _x21 _x22
  exact c9187 h h4 h3 h7 h8
theorem c10005 (_x13 : p 1 7) (_x26 : p 5 6) (_x21 : p 3 6) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c10004 h t _x26 _x21 _x6 _x11 _x22
  have h1 : p 2 7 := Classical.byContradiction (fun t => c10002 h t _x26 _x21 _x6 _x11 _x22)
  have h2 : ¬ p 0 5 := fun t => c10001 h t _x6 _x11 _x22
  have h3 : ¬ p 0 7 := fun t => c9967 h t _x6 _x11 _x22
  have h4 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h5 : ¬ p 0 3 := fun t => c1408 h _x6 t _x22 _x13 _x11 _x26
  have h6 : ¬ p 0 2 := fun t => c1024 h _x6 t h1 _x13 _x11 _x26
  have h7 : ¬ p 2 3 := fun t => c2408 h _x13 _x11 _x26 _x21 t h1
  have h8 : p 2 5 := Classical.byContradiction (fun t => c9187 h h4 h3 h5 t)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c9375 h h2 h4 h7 t h6)
  have h10 : ¬ p 1 6 := fun t => c2400 h t _x11 h8 h1 _x22 _x21
  have h11 : ¬ p 1 3 := fun t => c2390 h _x13 t _x21 _x26 h8 h1
  have h12 : ¬ p 0 4 := fun t => c1480 h _x6 t h9 _x13 _x11 _x26
  exact c9614 h h4 h12 h0 h10 h11
theorem c10006 (_x26 : p 5 6) (_x21 : p 3 6) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 5 := fun t => c10001 h t _x6 _x11 _x22
  have h1 : ¬ p 0 7 := fun t => c9967 h t _x6 _x11 _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : p 2 7 := Classical.byContradiction (fun t => c10002 h t _x26 _x21 _x6 _x11 _x22)
  have h4 : ¬ p 1 2 := fun t => c2372 h _x11 t h3 _x22 _x21 _x26
  have h5 : ¬ p 1 7 := fun t => c10005 h t _x26 _x21 _x6 _x11 _x22
  have h6 : p 0 3 := Classical.byContradiction (fun t => c9409 h h2 h4 t h1 h5)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c9413 h t h4 h1 h5 h0)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c9058 h t h4 h0 h5)
  have h9 : ¬ p 0 2 := fun t => c5541 h h6 t
  have h10 : ¬ p 1 3 := fun t => c1158 h _x6 h8 h7 _x11 t _x21
  exact c9370 h h5 h10 h9 h1 h2
theorem c10007 (_x9 : ¬ p 1 3) (_x13 : ¬ p 1 7) (_x18 : p 2 7) (_x26 : ¬ p 5 6) (_x21 : p 3 6) (_x5 : ¬ p 0 5) (_x7 : ¬ p 0 7) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : p 4 6 := Classical.byContradiction (fun t => c8920 h _x9 t h0 _x13 _x26)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c9146 h t _x9 h0 _x13 _x5)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c9370 h _x13 _x9 t _x7 h0)
  exact c1772 h h2 h3 _x18 _x22 _x21 h1
theorem c10008 (_x2 : p 0 2) (_x9 : p 1 3) (_x21 : p 3 6) (_x7 : ¬ p 0 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x19 : ¬ p 3 4) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : ¬ p 2 5 := fun t => c430 h _x6 _x2 t _x11 _x9 _x21
  exact c9187 h _x19 _x7 h0 h1
theorem c10009 (_x13 : ¬ p 1 7) (_x18 : p 2 7) (_x21 : p 3 6) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c10006 h t _x21 _x6 _x11 _x22
  have h1 : ¬ p 0 5 := fun t => c10001 h t _x6 _x11 _x22
  have h2 : ¬ p 0 7 := fun t => c9967 h t _x6 _x11 _x22
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : p 1 3 := Classical.byContradiction (fun t => c10007 h t _x13 _x18 h0 _x21 h1 h2 _x22)
  have h5 : ¬ p 0 2 := fun t => c10008 h t h4 _x21 h2 _x6 _x11 h3
  have h6 : p 3 5 := Classical.byContradiction (fun t => c9049 h h3 h5 t h2)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c9053 h h0 t h5 h2)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c9044 h _x13 h5 h1 t)
  have h9 : ¬ p 0 4 := fun t => c1146 h _x6 t h8 _x11 h6 _x21
  have h10 : ¬ p 2 6 := fun t => c2322 h h8 h4 _x22 _x18 t h7
  exact c8954 h h9 h0 h10 h2
theorem c10010 (_x2 : ¬ p 0 2) (_x13 : p 1 7) (_x18 : p 2 7) (_x26 : ¬ p 5 6) (_x21 : p 3 6) (_x5 : ¬ p 0 5) (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x19 : ¬ p 3 4) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c9049 h _x19 _x2 t _x7)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c9053 h _x26 t _x2 _x7)
  have h2 : ¬ p 2 6 := fun t => c2402 h _x13 _x11 h0 _x21 t _x18
  have h3 : ¬ p 4 7 := fun t => c2542 h _x13 _x11 h0 _x21 h1 t
  exact c8955 h _x5 _x26 h3 _x7 h2
theorem c10011 (_x18 : p 2 7) (_x21 : p 3 6) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c10006 h t _x21 _x6 _x11 _x22
  have h1 : ¬ p 0 5 := fun t => c10001 h t _x6 _x11 _x22
  have h2 : ¬ p 0 7 := fun t => c9967 h t _x6 _x11 _x22
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : p 1 7 := Classical.byContradiction (fun t => c10009 h t _x18 _x21 _x6 _x11 _x22)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c10010 h t h4 _x18 h0 _x21 h1 h2 _x11 h3)
  have h6 : ¬ p 0 3 := fun t => c5541 h t h5
  have h7 : ¬ p 1 3 := fun t => c640 h _x6 h5 _x18 h4 t _x21
  have h8 : ¬ p 1 2 := fun t => c628 h _x6 h5 t h4 _x22 _x21
  have h9 : p 2 6 := Classical.byContradiction (fun t => c9068 h h3 h0 t h1 h6)
  have h10 : p 4 6 := Classical.byContradiction (fun t => c9364 h t h0 h2 h6 h3)
  have h11 : p 4 5 := Classical.byContradiction (fun t => c9115 h h7 h8 h6 h1 t)
  exact c2474 h h4 _x11 h11 h10 h9 _x18
theorem c10012 (_x21 : p 3 6) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 5 := fun t => c10001 h t _x6 _x11 _x22
  have h1 : ¬ p 0 7 := fun t => c9967 h t _x6 _x11 _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : ¬ p 5 6 := fun t => c10006 h t _x21 _x6 _x11 _x22
  have h4 : ¬ p 2 7 := fun t => c10011 h t _x21 _x6 _x11 _x22
  have h5 : p 4 6 := Classical.byContradiction (fun t => c8993 h t h3 h4 h1 h0)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c9372 h h1 h2 h4 h0 t)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c8990 h h0 h2 t h4)
  have h8 : ¬ p 0 2 := fun t => c5541 h h7 t
  have h9 : ¬ p 1 4 := fun t => c1126 h _x6 h7 h6 _x11 t h5
  have h10 : p 1 6 := Classical.byContradiction (fun t => c9947 h h3 h9 t h2 h0)
  have h11 : p 1 7 := Classical.byContradiction (fun t => c9044 h t h8 h0 h9)
  have h12 : p 0 1 := Classical.byContradiction (fun t => c9066 h h4 t h0 h9)
  have h13 : ¬ p 4 5 := fun t => c2564 h h11 h10 h5 t h6 _x22
  have h14 : ¬ p 4 7 := fun t => c2544 h h10 _x11 h6 _x22 t h5
  have h15 : p 2 3 := Classical.byContradiction (fun t => c1751 h h1 h0 h13 h2 t h4)
  have h16 : p 2 6 := Classical.byContradiction (fun t => c1909 h h1 h8 t h3 h13 h14)
  exact c622 h _x6 h12 h11 _x22 h15 h16
theorem c10013 (_x26 : ¬ p 5 6) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c10012 h t _x6 _x11 _x22
  have h1 : ¬ p 0 5 := fun t => c10001 h t _x6 _x11 _x22
  have h2 : ¬ p 0 7 := fun t => c9967 h t _x6 _x11 _x22
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : p 0 2 := Classical.byContradiction (fun t => c9046 h _x26 h3 h1 h0 t)
  have h5 : p 4 7 := Classical.byContradiction (fun t => c2021 h h2 h1 _x26 h0 h3 t)
  have h6 : ¬ p 0 3 := fun t => c5541 h t h4
  have h7 : ¬ p 1 3 := fun t => c5619 h h5 _x22 t _x26 h4
  have h8 : p 2 6 := Classical.byContradiction (fun t => c9068 h h3 _x26 t h1 h6)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c9187 h h3 h2 h6 t)
  have h10 : p 4 6 := Classical.byContradiction (fun t => c9364 h t _x26 h2 h6 h3)
  have h11 : p 1 7 := Classical.byContradiction (fun t => c1423 h h2 h1 _x26 h0 h7 t)
  exact c2470 h h11 _x11 h9 h8 h10 h5
theorem c10014 (_x13 : p 1 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c10013 h t _x6 _x11 _x22)
  have h1 : ¬ p 3 6 := fun t => c10012 h t _x6 _x11 _x22
  have h2 : ¬ p 0 5 := fun t => c10001 h t _x6 _x11 _x22
  have h3 : ¬ p 0 7 := fun t => c9967 h t _x6 _x11 _x22
  have h4 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h5 : ¬ p 0 3 := fun t => c1408 h _x6 t _x22 _x13 _x11 h0
  have h6 : p 2 7 := Classical.byContradiction (fun t => c8990 h h2 h4 h5 t)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c9187 h h4 h3 h5 t)
  have h8 : ¬ p 0 2 := fun t => c1024 h _x6 t h6 _x13 _x11 h0
  have h9 : ¬ p 0 1 := fun t => c1002 h _x6 t _x13 h6 h7 h0
  have h10 : p 3 5 := Classical.byContradiction (fun t => c9049 h h4 h8 t h3)
  have h11 : p 1 6 := Classical.byContradiction (fun t => c9227 h h9 h4 h8 t h1)
  have h12 : ¬ p 1 2 := fun t => c2370 h h11 t h6 _x22 h10 h0
  have h13 : ¬ p 1 3 := fun t => c2392 h h11 t _x22 h6 h7 h0
  have h14 : p 4 5 := Classical.byContradiction (fun t => c9115 h h13 h12 h5 h2 t)
  have h15 : p 4 6 := Classical.byContradiction (fun t => c9220 h h12 t h5 h9 h1)
  exact c2492 h _x13 h11 h15 h14 h7 h6
theorem c10015 (_x2 : ¬ p 0 2) (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c10014 h t _x6 _x11 _x22
  have h1 : p 5 6 := Classical.byContradiction (fun t => c10013 h t _x6 _x11 _x22)
  have h2 : ¬ p 3 6 := fun t => c10012 h t _x6 _x11 _x22
  have h3 : ¬ p 0 5 := fun t => c10001 h t _x6 _x11 _x22
  have h4 : ¬ p 0 7 := fun t => c9967 h t _x6 _x11 _x22
  have h5 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h6 : p 3 5 := Classical.byContradiction (fun t => c9049 h h5 _x2 t h4)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c9370 h h0 t _x2 h4 h5)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c9044 h h0 _x2 h3 t)
  have h9 : ¬ p 0 4 := fun t => c1142 h _x6 t h8 h7 h6 h1
  have h10 : p 1 6 := Classical.byContradiction (fun t => c1345 h h4 h9 h5 h2 t h0)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c9058 h h9 t h3 h0)
  have h12 : ¬ p 4 7 := fun t => c2536 h h10 h8 t _x22 h6 h1
  have h13 : ¬ p 2 7 := fun t => c2370 h h10 h11 t _x22 h6 h1
  have h14 : p 2 6 := Classical.byContradiction (fun t => c9979 h h12 t h4 h5 h2)
  have h15 : p 0 3 := Classical.byContradiction (fun t => c8990 h h3 h5 t h13)
  exact c462 h _x6 h15 h6 _x11 h11 h14
theorem c10016 (_x6 : p 0 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 0 7 := fun t => c9967 h t _x6 _x11 _x22
  have h2 : ¬ p 0 5 := fun t => c10001 h t _x6 _x11 _x22
  have h3 : ¬ p 3 6 := fun t => c10012 h t _x6 _x11 _x22
  have h4 : p 5 6 := Classical.byContradiction (fun t => c10013 h t _x6 _x11 _x22)
  have h5 : ¬ p 1 7 := fun t => c10014 h t _x6 _x11 _x22
  have h6 : p 0 2 := Classical.byContradiction (fun t => c10015 h t _x6 _x11 _x22)
  have h7 : ¬ p 0 3 := fun t => c5541 h t h6
  have h8 : p 2 7 := Classical.byContradiction (fun t => c8990 h h2 h0 h7 t)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c9187 h h0 h1 h7 t)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c9362 h h5 h3 t h2 h7)
  have h11 : p 1 4 := Classical.byContradiction (fun t => c9365 h h2 h5 h0 h7 t)
  have h12 : ¬ p 3 5 := fun t => c1842 h _x6 h6 h8 _x22 t h4
  have h13 : ¬ p 4 6 := fun t => c9945 h h6 h9 t h5 h2 _x6 _x11 h0
  have h14 : ¬ p 4 7 := fun t => c2464 h h10 h11 t h8 h9 h4
  exact c2013 h h1 h2 h12 h3 h13 h14
theorem c10017 (_x13 : ¬ p 1 7) (_x5 : ¬ p 0 5) (_x7 : ¬ p 0 7) (_x21 : ¬ p 3 6) (_x6 : ¬ p 0 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : p 2 5 := Classical.byContradiction (fun t => c9299 h h0 t _x21 _x5 _x6)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c9272 h _x21 _x7 t _x6 h0)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c9235 h h0 _x21 t _x6 _x7)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c9274 h _x13 t _x21 _x6 _x5)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c1363 h _x7 _x6 _x21 h0 t _x13)
  exact c2240 h h5 h4 _x22 h3 h1 h2
theorem c10018 (_x10 : p 1 4) (_x26 : p 5 6) (_x13 : p 1 7) (_x16 : p 2 5) (_x25 : p 4 7) (_x5 : ¬ p 0 5) (_x23 : p 4 5) (_x18 : p 2 7) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : ¬ p 2 6 := fun t => c2454 h _x13 _x10 _x23 _x26 t _x18
  have h3 : ¬ p 1 6 := fun t => c2464 h t _x10 _x25 _x18 _x16 _x26
  have h4 : ¬ p 1 3 := fun t => c2240 h _x10 t _x22 _x18 _x16 _x23
  have h5 : p 3 5 := Classical.byContradiction (fun t => c9289 h h1 _x5 h2 h0 t)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c9104 h h4 h1 h0 t h2)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c9292 h h1 t h4 h0 h3)
  exact c512 h h7 h6 _x11 h5 _x22 _x18
theorem c10019 (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x13 : p 1 7) (_x16 : p 2 5) (_x25 : p 4 7) (_x23 : p 4 5) (_x21 : ¬ p 3 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h1 : p 0 2 := Classical.byContradiction (fun t => c9221 h _x9 t _x10 _x21 h0)
  have h2 : ¬ p 0 3 := fun t => c5541 h t h1
  have h3 : ¬ p 0 1 := fun t => c836 h h1 t _x13 _x25 _x23 _x16
  have h4 : p 2 6 := Classical.byContradiction (fun t => c9103 h _x9 h2 _x10 t h0)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c9224 h t h3 _x21 _x10 h0)
  exact c2406 h _x13 _x11 _x26 h4 h5 _x22
theorem c10020 (_x26 : p 5 6) (_x5 : ¬ p 0 5) (_x7 : ¬ p 0 7) (_x21 : ¬ p 3 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h1 : p 1 7 := Classical.byContradiction (fun t => c10017 h t _x5 _x7 _x21 h0 _x22)
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : p 2 5 := Classical.byContradiction (fun t => c9299 h h2 t _x21 _x5 h0)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c9260 h _x5 _x21 h0 h2 t)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c9272 h _x21 _x7 t h0 h2)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c9235 h h2 _x21 t h0 _x7)
  have h7 : ¬ p 1 4 := fun t => c10018 h t _x26 h1 h3 h4 _x5 h5 h6 _x11 _x22
  have h8 : p 1 3 := Classical.byContradiction (fun t => c10019 h t h7 _x26 h1 h3 h4 h5 _x21 _x11 _x22)
  have h9 : ¬ p 2 6 := fun t => c2394 h _x11 h8 _x22 h6 t _x26
  have h10 : ¬ p 1 6 := fun t => c2392 h t h8 _x22 h6 h3 _x26
  have h11 : ¬ p 2 3 := fun t => c2214 h h1 h8 t h3 h5 h4
  have h12 : p 3 5 := Classical.byContradiction (fun t => c9289 h h2 _x5 h9 h0 t)
  have h13 : p 0 1 := Classical.byContradiction (fun t => c149 h h0 t h7 h2 h11 h9)
  have h14 : p 0 2 := Classical.byContradiction (fun t => c185 h h0 t h11 h2 h7 h10)
  exact c512 h h14 h13 _x11 h12 _x22 h6
theorem c10021 (_x5 : ¬ p 0 5) (_x7 : ¬ p 0 7) (_x21 : ¬ p 3 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h2 : p 4 5 := Classical.byContradiction (fun t => c9272 h _x21 _x7 t h1 h0)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c9235 h h0 _x21 t h1 _x7)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c10017 h t _x5 _x7 _x21 h1 _x22)
  have h5 : ¬ p 5 6 := fun t => c10020 h t _x5 _x7 _x21 _x11 _x22
  have h6 : p 0 2 := Classical.byContradiction (fun t => c9046 h h5 h0 _x5 _x21 t)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c9147 h t h5 _x21 h0 _x7)
  exact c872 h h7 h6 h3 h4 _x11 h2
theorem c10022 (_x26 : ¬ p 5 6) (_x13 : p 1 7) (_x7 : ¬ p 0 7) (_x21 : ¬ p 3 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c10021 h t _x7 _x21 _x11 _x22)
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h3 : p 4 5 := Classical.byContradiction (fun t => c9272 h _x21 _x7 t h2 h1)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c9235 h h1 _x21 t h2 _x7)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c9147 h t _x26 _x21 h1 _x7)
  have h6 : ¬ p 0 3 := fun t => c1256 h h5 t _x22 _x13 _x11 h3
  have h7 : ¬ p 0 2 := fun t => c872 h h5 t h4 _x13 _x11 h3
  have h8 : p 2 5 := Classical.byContradiction (fun t => c9187 h h1 _x7 h6 t)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c9269 h h1 _x26 h2 h6 t)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c9376 h t _x21 h7 _x7 _x26)
  exact c1740 h h0 h5 h9 _x22 h10 h8
theorem c10023 (_x1 : ¬ p 0 1) (_x20 : p 3 5) (_x2 : ¬ p 0 2) (_x26 : p 5 6) (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x6 : ¬ p 0 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : p 1 2 := Classical.byContradiction (fun t => c9231 h h0 _x1 t _x21 _x6)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c9227 h _x1 h0 _x2 t _x21)
  exact c2370 h h2 h1 _x18 _x22 _x20 _x26
theorem c10024 (_x2 : ¬ p 0 2) (_x26 : p 5 6) (_x13 : p 1 7) (_x5 : p 0 5) (_x7 : ¬ p 0 7) (_x21 : ¬ p 3 6) (_x6 : ¬ p 0 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : p 4 5 := Classical.byContradiction (fun t => c9272 h _x21 _x7 t _x6 h0)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c9235 h h0 _x21 t _x6 _x7)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c9049 h h0 _x2 t _x7)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c10023 h t h3 _x2 _x26 h2 _x21 _x6 _x22)
  have h5 : ¬ p 2 3 := fun t => c518 h _x5 h4 _x13 h2 t h3
  have h6 : ¬ p 1 2 := fun t => c490 h _x5 h4 t h2 _x22 h3
  have h7 : ¬ p 0 4 := fun t => c1216 h t h4 _x13 _x22 h3 h1
  have h8 : p 2 5 := Classical.byContradiction (fun t => c9380 h h5 t _x7 _x6 _x21)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c9230 h t h6 h7 _x6 _x21)
  exact c502 h _x5 h4 h9 _x22 h2 h8
theorem c10025 (_x13 : p 1 7) (_x7 : ¬ p 0 7) (_x21 : ¬ p 3 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c10021 h t _x7 _x21 _x11 _x22)
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h3 : p 4 5 := Classical.byContradiction (fun t => c9272 h _x21 _x7 t h2 h1)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c9235 h h1 _x21 t h2 _x7)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c10022 h t _x13 _x7 _x21 _x11 _x22)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c10024 h t h5 _x13 h0 _x7 _x21 h2 _x22)
  have h7 : ¬ p 0 3 := fun t => c5541 h t h6
  have h8 : ¬ p 1 6 := fun t => c1026 h h0 h6 h4 _x13 t h5
  have h9 : ¬ p 2 3 := fun t => c548 h h0 h6 t _x22 _x13 _x11
  have h10 : ¬ p 1 4 := fun t => c870 h h0 h6 h4 _x13 t h3
  exact c9114 h h9 h7 h2 h10 h8
theorem c10026 (_x2 : p 0 2) (_x7 : ¬ p 0 7) (_x21 : ¬ p 3 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : ¬ p 1 7 := fun t => c10025 h t _x7 _x21 _x11 _x22
  have h3 : p 1 4 := Classical.byContradiction (fun t => c1363 h _x7 h0 _x21 h1 t h2)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c10021 h t _x7 _x21 _x11 _x22)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c9272 h _x21 _x7 t h0 h1)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c9235 h h1 _x21 t h0 _x7)
  have h7 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h8 : ¬ p 1 3 := fun t => c562 h h4 _x2 h6 _x22 t _x11
  have h9 : ¬ p 4 7 := fun t => c874 h h4 _x2 h6 t h3 _x11
  have h10 : p 2 5 := Classical.byContradiction (fun t => c9187 h h1 _x7 h7 t)
  have h11 : p 4 6 := Classical.byContradiction (fun t => c1323 h h0 h7 h8 h2 h9 t)
  have h12 : p 1 6 := Classical.byContradiction (fun t => c1357 h _x7 h0 t h8 h1 h9)
  have h13 : p 0 1 := Classical.byContradiction (fun t => c1317 h h0 t h2 h9 h1 _x21)
  exact c716 h _x2 h13 h12 h11 h5 h10
theorem c10027 (_x26 : p 5 6) (_x7 : ¬ p 0 7) (_x21 : ¬ p 3 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 1 7 := fun t => c10025 h t _x7 _x21 _x11 _x22
  have h2 : ¬ p 0 2 := fun t => c10026 h t _x7 _x21 _x11 _x22
  have h3 : p 1 3 := Classical.byContradiction (fun t => c9370 h h1 t h2 _x7 h0)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c9049 h h0 h2 t _x7)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c10021 h t _x7 _x21 _x11 _x22)
  have h6 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h7 : p 4 5 := Classical.byContradiction (fun t => c9272 h _x21 _x7 t h6 h0)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c9235 h h0 _x21 t h6 _x7)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c10023 h t h4 h2 _x26 h8 _x21 h6 _x22)
  have h10 : ¬ p 2 5 := fun t => c502 h h5 h9 h3 _x22 h8 t
  have h11 : ¬ p 2 6 := fun t => c2394 h _x11 h3 _x22 h8 t _x26
  have h12 : ¬ p 4 7 := fun t => c1186 h h5 h9 h3 _x22 t h7
  exact c8938 h _x21 h12 h10 h0 h11
theorem c10028 (_x7 : ¬ p 0 7) (_x21 : ¬ p 3 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : p 2 7 := Classical.byContradiction (fun t => c9235 h h1 _x21 t h0 _x7)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c9272 h _x21 _x7 t h0 h1)
  have h4 : ¬ p 1 7 := fun t => c10025 h t _x7 _x21 _x11 _x22
  have h5 : p 1 4 := Classical.byContradiction (fun t => c1363 h _x7 h0 _x21 h1 t h4)
  have h6 : ¬ p 0 2 := fun t => c10026 h t _x7 _x21 _x11 _x22
  have h7 : p 3 5 := Classical.byContradiction (fun t => c9049 h h1 h6 t _x7)
  have h8 : ¬ p 1 2 := fun t => c2200 h h5 t h2 _x22 h7 h3
  have h9 : ¬ p 5 6 := fun t => c10027 h t _x7 _x21 _x11 _x22
  exact c9002 h h9 h8 h0 h6 h4
theorem c10030 (_x10 : p 1 4) (_x20 : p 3 5) (_x5 : p 0 5) (_x23 : p 4 5) (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c10028 h t _x21 _x11 _x22)
  have h1 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h2 : ¬ p 0 4 := fun t => c1266 h h0 t _x10 _x11 _x20 _x22
  have h3 : ¬ p 1 2 := fun t => c910 h h0 _x5 _x23 _x10 t _x18
  have h4 : ¬ p 1 3 := fun t => c1294 h h0 _x5 _x23 _x10 t _x22
  exact c9230 h h4 h3 h2 h1 _x21
theorem c10031 (_x26 : ¬ p 5 6) (_x2 : ¬ p 0 2) (_x23 : p 4 5) (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c10028 h t _x21 _x11 _x22)
  have h1 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : p 0 5 := Classical.byContradiction (fun t => c9046 h _x26 h2 t _x21 _x2)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c9045 h h2 _x26 t _x2 h1)
  have h5 : ¬ p 1 4 := fun t => c10030 h t h4 h3 _x23 _x18 _x21 _x11 _x22
  have h6 : p 1 3 := Classical.byContradiction (fun t => c9221 h t _x2 h5 _x21 h1)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c173 h h1 _x2 t h5 h2 _x21)
  exact c598 h h0 h3 h4 h6 h7 _x18
theorem c10032 (_x5 : p 0 5) (_x1 : p 0 1) (_x8 : p 1 2) (_x9 : p 1 3) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x23 : p 4 5) (_x18 : p 2 7) (_x7 : p 0 7) (_x21 : ¬ p 3 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 6 := fun t => c1422 h _x7 _x5 _x26 t _x9 _x22
  have h1 : ¬ p 3 5 := fun t => c598 h _x7 _x5 t _x9 _x8 _x18
  have h2 : ¬ p 4 7 := fun t => c802 h _x5 _x1 _x8 _x18 t _x23
  exact c9349 h h0 _x21 h2 h1 _x10
theorem c10033 (_x10 : ¬ p 1 4) (_x2 : ¬ p 0 2) (_x23 : p 4 5) (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c10031 h t _x2 _x23 _x18 _x21 _x11 _x22)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c10028 h t _x21 _x11 _x22)
  have h2 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : p 1 3 := Classical.byContradiction (fun t => c9221 h t _x2 _x10 _x21 h2)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c173 h h2 _x2 t _x10 h3 _x21)
  have h6 : ¬ p 2 6 := fun t => c2394 h _x11 h4 _x22 _x18 t h0
  have h7 : p 0 1 := Classical.byContradiction (fun t => c151 h _x2 t _x10 h3 _x21 h6)
  have h8 : ¬ p 0 5 := fun t => c10032 h t h7 h5 h4 _x10 h0 _x23 _x18 h1 _x21 _x22
  have h9 : p 4 7 := Classical.byContradiction (fun t => c9260 h h8 _x21 h2 h3 t)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c9299 h h3 t _x21 h8 h2)
  exact c2192 h h4 h5 h10 _x23 h9 _x22
theorem c10034 (_x8 : p 1 2) (_x2 : ¬ p 0 2) (_x23 : p 4 5) (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c10033 h t _x2 _x23 _x18 _x21 _x11 _x22)
  have h1 : p 5 6 := Classical.byContradiction (fun t => c10031 h t _x2 _x23 _x18 _x21 _x11 _x22)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c10028 h t _x21 _x11 _x22)
  have h3 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h4 : ¬ p 0 4 := fun t => c894 h h2 t _x23 _x11 _x8 _x18
  have h5 : ¬ p 3 5 := fun t => c2200 h h0 _x8 _x18 _x22 t _x23
  have h6 : ¬ p 0 5 := fun t => c910 h h2 t _x23 h0 _x8 _x18
  have h7 : p 4 6 := Classical.byContradiction (fun t => c9234 h t _x21 h5 _x2 h6)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c9144 h h4 h5 h3 _x21 t)
  exact c2444 h _x11 _x8 _x18 h8 h7 h1
theorem c10035 (_x2 : ¬ p 0 2) (_x23 : p 4 5) (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c10028 h t _x21 _x11 _x22)
  have h1 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : p 5 6 := Classical.byContradiction (fun t => c10031 h t _x2 _x23 _x18 _x21 _x11 _x22)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c10033 h t _x2 _x23 _x18 _x21 _x11 _x22)
  have h5 : ¬ p 1 2 := fun t => c10034 h t _x2 _x23 _x18 _x21 _x11 _x22
  have h6 : p 0 1 := Classical.byContradiction (fun t => c9231 h h2 t h5 _x21 h1)
  have h7 : ¬ p 3 5 := fun t => c1194 h h0 h6 h4 _x23 t _x22
  have h8 : ¬ p 2 5 := fun t => c810 h h0 h6 h4 _x23 t _x18
  have h9 : ¬ p 2 6 := fun t => c990 h h0 h6 _x11 h3 t _x18
  have h10 : p 1 7 := Classical.byContradiction (fun t => c9076 h h2 h7 h5 t)
  have h11 : p 4 6 := Classical.byContradiction (fun t => c1537 h h1 _x2 h8 h7 h2 t)
  have h12 : p 0 4 := Classical.byContradiction (fun t => c1609 h h1 t h2 h7 h8 h9)
  exact c1478 h h0 h12 h11 h3 _x11 h10
theorem c10036 (_x1 : p 0 1) (_x26 : p 5 6) (_x23 : p 4 5) (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c10035 h t _x23 _x18 _x21 _x11 _x22)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c10028 h t _x21 _x11 _x22)
  have h2 : ¬ p 3 5 := fun t => c512 h h0 _x1 _x11 t _x22 _x18
  have h3 : ¬ p 4 7 := fun t => c824 h h0 _x1 _x11 _x23 t _x18
  have h4 : ¬ p 2 6 := fun t => c990 h h1 _x1 _x11 _x26 t _x18
  exact c8936 h _x21 h2 h3 h4
theorem c10037 (_x8 : p 1 2) (_x23 : p 4 5) (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c10035 h t _x23 _x18 _x21 _x11 _x22)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c10028 h t _x21 _x11 _x22)
  have h2 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h3 : ¬ p 3 5 := fun t => c534 h h1 h0 _x8 _x11 t _x22
  have h4 : ¬ p 4 7 := fun t => c846 h h1 h0 _x8 _x11 _x23 t
  have h5 : ¬ p 0 4 := fun t => c894 h h1 t _x23 _x11 _x8 _x18
  exact c9144 h h5 h3 h2 _x21 h4
theorem c10038 (_x23 : p 4 5) (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : p 0 2 := Classical.byContradiction (fun t => c10035 h t _x23 _x18 _x21 _x11 _x22)
  have h3 : ¬ p 1 2 := fun t => c10037 h t _x23 _x18 _x21 _x11 _x22
  have h4 : p 0 1 := Classical.byContradiction (fun t => c9231 h h1 t h3 _x21 h0)
  have h5 : ¬ p 3 5 := fun t => c512 h h2 h4 _x11 t _x22 _x18
  have h6 : ¬ p 4 7 := fun t => c824 h h2 h4 _x11 _x23 t _x18
  have h7 : ¬ p 5 6 := fun t => c10036 h h4 t _x23 _x18 _x21 _x11 _x22
  have h8 : p 1 7 := Classical.byContradiction (fun t => c9076 h h1 h5 h3 t)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c8908 h t h3 h5 h6)
  exact c7789 h h6 h8 _x21 _x18 h7 h9 h2 h0
theorem c10039 (_x8 : ¬ p 1 2) (_x2 : p 0 2) (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : ¬ p 4 5 := fun t => c10038 h t _x18 _x21 _x11 _x22
  have h2 : p 0 7 := Classical.byContradiction (fun t => c10028 h t _x21 _x11 _x22)
  have h3 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h4 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h5 : p 0 1 := Classical.byContradiction (fun t => c9231 h h4 t _x8 _x21 h3)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c9283 h h4 t h3 h0 _x8)
  have h7 : ¬ p 3 5 := fun t => c512 h _x2 h5 _x11 t _x22 _x18
  have h8 : p 2 6 := Classical.byContradiction (fun t => c9113 h h7 h1 h3 t h0)
  have h9 : ¬ p 0 5 := fun t => c1030 h h2 t _x11 h6 h8 _x18
  have h10 : ¬ p 2 3 := fun t => c610 h h2 h5 h6 h8 t _x22
  exact c9252 h h10 h1 h9 h3 _x21
theorem c10040 (_x1 : p 0 1) (_x17 : p 2 6) (_x3 : ¬ p 0 3) (_x23 : ¬ p 4 5) (_x18 : p 2 7) (_x7 : p 0 7) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : ¬ p 5 6 := fun t => c990 h _x7 _x1 _x11 t _x17 _x18
  have h3 : p 2 3 := Classical.byContradiction (fun t => c9071 h h2 t _x3 _x23 h0)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c9186 h h1 h2 _x3 h0 t)
  exact c506 h _x7 _x1 _x11 h4 h3 _x22
theorem c10041 (_x2 : p 0 2) (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c10038 h t _x18 _x21 _x11 _x22
  have h1 : p 0 7 := Classical.byContradiction (fun t => c10028 h t _x21 _x11 _x22)
  have h2 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h5 : p 1 2 := Classical.byContradiction (fun t => c10039 h t _x2 _x18 _x21 _x11 _x22)
  have h6 : ¬ p 3 5 := fun t => c534 h h1 _x2 h5 _x11 t _x22
  have h7 : p 2 6 := Classical.byContradiction (fun t => c9113 h h6 h0 h2 t h4)
  have h8 : ¬ p 0 1 := fun t => c10040 h t h7 h4 h0 _x18 h1 _x11 _x22
  have h9 : p 1 7 := Classical.byContradiction (fun t => c9334 h h0 h8 h4 h3 t)
  have h10 : ¬ p 5 6 := fun t => c1022 h h1 _x2 h7 t _x11 h9
  have h11 : p 1 3 := Classical.byContradiction (fun t => c1057 h h2 h8 t h3 h0 h10)
  have h12 : p 1 6 := Classical.byContradiction (fun t => c1103 h h4 h8 t h10 h0 h3)
  exact c634 h h1 _x2 h7 h12 h11 _x22
theorem c10042 (_x1 : ¬ p 0 1) (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c10038 h t _x18 _x21 _x11 _x22
  have h1 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h2 : ¬ p 0 2 := fun t => c10041 h t _x18 _x21 _x11 _x22
  have h3 : p 3 5 := Classical.byContradiction (fun t => c9233 h t h0 _x21 h2 h1)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c10028 h t _x21 _x11 _x22)
  have h5 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h6 : p 1 2 := Classical.byContradiction (fun t => c9231 h h5 _x1 t _x21 h1)
  have h7 : ¬ p 5 6 := fun t => c10023 h _x1 h3 h2 t _x18 _x21 h1 _x22
  have h8 : ¬ p 0 3 := fun t => c582 h h4 t h3 _x11 h6 _x18
  exact c9047 h h7 h8 _x21 h0 h2
theorem c10043 (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c10028 h t _x21 _x11 _x22)
  have h1 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : ¬ p 4 5 := fun t => c10038 h t _x18 _x21 _x11 _x22
  have h4 : ¬ p 0 2 := fun t => c10041 h t _x18 _x21 _x11 _x22
  have h5 : p 2 5 := Classical.byContradiction (fun t => c1541 h h1 h4 t h3 h2 _x21)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c9233 h t h3 _x21 h4 h1)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c10042 h t _x18 _x21 _x11 _x22)
  have h8 : ¬ p 0 3 := fun t => c508 h t h7 _x11 h5 _x18 _x22
  have h9 : ¬ p 2 6 := fun t => c10040 h h7 t h8 h3 _x18 h0 _x11 _x22
  have h10 : ¬ p 1 3 := fun t => c498 h h0 h7 t h6 h5 _x18
  have h11 : ¬ p 2 3 := fun t => c506 h h0 h7 _x11 h5 t _x22
  have h12 : ¬ p 1 2 := fun t => c486 h h0 h7 t h5 h6 _x22
  have h13 : p 0 4 := Classical.byContradiction (fun t => c9230 h h10 h12 t h1 _x21)
  have h14 : p 1 7 := Classical.byContradiction (fun t => c9381 h h11 h12 h3 t h2)
  exact c7580 h h13 h12 h14 _x22 _x11 h0 h9 h8 h1 h6
theorem c10044 (_x2 : ¬ p 0 2) (_x23 : ¬ p 4 5) (_x18 : ¬ p 2 7) (_x7 : p 0 7) (_x21 : ¬ p 3 6) (_x6 : ¬ p 0 6) (_x19 : ¬ p 3 4) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c8982 h _x19 _x18 t _x21)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c9233 h t _x23 _x21 _x2 _x6)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c1773 h _x6 _x2 _x18 t _x19 _x21)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c9008 h _x23 _x2 t _x19 _x18)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c9011 h t _x18 _x23 _x6 _x2)
  exact c1974 h _x7 h3 h1 h0 h4 h2
theorem c10045 (_x23 : ¬ p 4 5) (_x21 : ¬ p 3 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 2 7 := fun t => c10043 h t _x21 _x11 _x22
  have h2 : p 5 6 := Classical.byContradiction (fun t => c8982 h h0 h1 t _x21)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c10028 h t _x21 _x11 _x22)
  have h4 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h5 : p 2 6 := Classical.byContradiction (fun t => c8986 h _x21 h1 t h0 _x23)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c10044 h t _x23 h1 h3 _x21 h4 h0)
  have h7 : ¬ p 0 3 := fun t => c5541 h t h6
  have h8 : ¬ p 3 5 := fun t => c1838 h h3 h6 h5 h2 t _x22
  have h9 : ¬ p 1 7 := fun t => c1022 h h3 h6 h5 h2 _x11 t
  have h10 : p 0 5 := Classical.byContradiction (fun t => c8990 h t h0 h7 h1)
  have h11 : p 1 6 := Classical.byContradiction (fun t => c9261 h h9 t h7 h8 h4)
  have h12 : p 1 3 := Classical.byContradiction (fun t => c9245 h h9 h8 h1 t _x23)
  exact c1422 h h3 h10 h2 h11 h12 _x22
theorem c10046 (_x20 : ¬ p 3 5) (_x2 : p 0 2) (_x23 : p 4 5) (_x18 : ¬ p 2 7) (_x7 : p 0 7) (_x21 : ¬ p 3 6) (_x6 : ¬ p 0 6) (_x11 : p 1 5) (_x19 : ¬ p 3 4) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 0 5 := Classical.byContradiction (fun t => c8990 h t _x19 h0 _x18)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c8982 h _x19 _x18 t _x21)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c9265 h _x18 h0 t _x6 _x20)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c8984 h _x20 _x18 _x21 t)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c9132 h t _x18 _x20 h0)
  have h6 : ¬ p 1 7 := fun t => c1022 h _x7 _x2 h3 h2 _x11 t
  have h7 : p 1 6 := Classical.byContradiction (fun t => c9939 h _x21 h3 h4 h6 h1 t _x7 _x19)
  exact c752 h h5 _x2 h3 h7 _x11 _x23
theorem c10047 (_x2 : p 0 2) (_x21 : ¬ p 3 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c10045 h t _x21 _x11 _x22)
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : ¬ p 2 7 := fun t => c10043 h t _x21 _x11 _x22
  have h3 : p 5 6 := Classical.byContradiction (fun t => c8982 h h1 h2 t _x21)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c10028 h t _x21 _x11 _x22)
  have h5 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h6 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h7 : p 3 5 := Classical.byContradiction (fun t => c10046 h t _x2 h0 h2 h4 _x21 h5 _x11 h1)
  have h8 : ¬ p 2 6 := fun t => c1838 h h4 _x2 t h3 h7 _x22
  have h9 : ¬ p 1 2 := fun t => c534 h h4 _x2 t _x11 h7 _x22
  have h10 : p 1 4 := Classical.byContradiction (fun t => c221 h h5 h6 h1 t h9 h8)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c9231 h h1 t h9 _x21 h5)
  exact c1194 h h4 h11 h10 h0 h7 _x22
theorem c10048 (_x1 : p 0 1) (_x25 : p 4 7) (_x20 : p 3 5) (_x2 : ¬ p 0 2) (_x23 : p 4 5) (_x7 : p 0 7) (_x21 : ¬ p 3 6) (_x6 : ¬ p 0 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 4 := fun t => c1194 h _x7 _x1 t _x23 _x20 _x22
  have h1 : ¬ p 1 3 := fun t => c1182 h _x7 _x1 t _x20 _x23 _x25
  exact c9221 h h1 _x2 h0 _x21 _x6
theorem c10049 (_x5 : p 0 5) (_x21 : ¬ p 3 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 0 2 := fun t => c10047 h t _x21 _x11 _x22
  have h2 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h3 : p 0 7 := Classical.byContradiction (fun t => c10028 h t _x21 _x11 _x22)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c10045 h t _x21 _x11 _x22)
  have h5 : ¬ p 2 7 := fun t => c10043 h t _x21 _x11 _x22
  have h6 : p 3 5 := Classical.byContradiction (fun t => c9009 h h5 _x21 t h2 h1)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c1773 h h2 h1 h5 t h0 _x21)
  have h8 : ¬ p 0 1 := fun t => c10048 h t h7 h6 h1 h4 h3 _x21 h2 _x22
  have h9 : p 1 6 := Classical.byContradiction (fun t => c9227 h h8 h0 h1 t _x21)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c9231 h h0 h8 t _x21 h2)
  have h11 : p 5 6 := Classical.byContradiction (fun t => c8982 h h0 h5 t _x21)
  have h12 : ¬ p 2 3 := fun t => c590 h h3 _x5 _x11 h10 t _x22
  have h13 : ¬ p 1 4 := fun t => c1494 h h3 _x5 h11 h9 t h7
  exact c9224 h h12 h8 _x21 h13 h2
theorem c10050 (_x21 : ¬ p 3 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : p 0 7 := Classical.byContradiction (fun t => c10028 h t _x21 _x11 _x22)
  have h3 : ¬ p 2 7 := fun t => c10043 h t _x21 _x11 _x22
  have h4 : p 5 6 := Classical.byContradiction (fun t => c8982 h h1 h3 t _x21)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c10045 h t _x21 _x11 _x22)
  have h6 : ¬ p 0 2 := fun t => c10047 h t _x21 _x11 _x22
  have h7 : p 3 5 := Classical.byContradiction (fun t => c9009 h h3 _x21 t h0 h6)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c1773 h h0 h6 h3 t h1 _x21)
  have h9 : ¬ p 0 1 := fun t => c10048 h t h8 h7 h6 h5 h2 _x21 h0 _x22
  have h10 : p 1 6 := Classical.byContradiction (fun t => c9227 h h9 h1 h6 t _x21)
  have h11 : ¬ p 0 5 := fun t => c10049 h t _x21 _x11 _x22
  have h12 : p 1 4 := Classical.byContradiction (fun t => c9066 h h3 h9 h11 t)
  exact c2536 h h10 h12 h8 _x22 h7 h4
theorem c10051 (_x25 : p 4 7) (_x10 : p 1 4) (_x1 : ¬ p 0 1) (_x7 : p 0 7) (_x18 : ¬ p 2 7) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c10050 h t _x11 _x22)
  have h1 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : ¬ p 5 6 := fun t => c2538 h _x11 _x10 _x25 _x22 h0 t
  have h4 : p 1 2 := Classical.byContradiction (fun t => c9278 h _x1 _x18 h3 h1 t)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c9063 h h3 _x18 t h1)
  have h6 : ¬ p 2 6 := fun t => c2292 h _x10 h4 t h0 _x22 _x25
  have h7 : ¬ p 3 5 := fun t => c1266 h _x7 h5 _x10 _x11 t _x22
  have h8 : p 0 5 := Classical.byContradiction (fun t => c9289 h h2 t h6 h1 h7)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c9104 h t h2 h1 _x1 h6)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c9045 h h2 h3 h7 t h1)
  exact c5571 h h8 _x25 _x22 h9 h3 h10
theorem c10052 (_x26 : ¬ p 5 6) (_x25 : ¬ p 4 7) (_x6 : ¬ p 0 6) (_x19 : ¬ p 3 4) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c9054 h _x26 t _x25 _x6)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c9269 h _x19 _x26 _x6 t _x25)
  exact c9541 h h1 h0
theorem c10053 (_x2 : p 0 2) (_x25 : ¬ p 4 7) (_x1 : ¬ p 0 1) (_x7 : p 0 7) (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x11 : p 1 5) (_x19 : ¬ p 3 4) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c10052 h t _x25 _x6 _x19)
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : p 1 7 := Classical.byContradiction (fun t => c9367 h _x19 t _x18 h1 _x1)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c1783 h _x6 h1 _x19 _x25 _x18 t)
  exact c1022 h _x7 _x2 h3 h0 _x11 h2
theorem c10054 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x25 : ¬ p 4 7) (_x7 : p 0 7) (_x18 : ¬ p 2 7) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c10050 h t _x11 _x22)
  have h1 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : p 0 5 := Classical.byContradiction (fun t => c8990 h t h2 _x3 _x18)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c1783 h h1 _x3 h2 _x25 _x18 t)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c9162 h t _x25 h2 _x3 _x2)
  exact c1870 h _x7 h3 h5 h4 h0 _x22
theorem c10055 (_x10 : p 1 4) (_x1 : ¬ p 0 1) (_x7 : p 0 7) (_x18 : ¬ p 2 7) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c10050 h t _x11 _x22)
  have h1 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : ¬ p 4 7 := fun t => c10051 h t _x10 _x1 _x7 _x18 _x11 _x22
  have h4 : p 5 6 := Classical.byContradiction (fun t => c10052 h t h3 h1 h2)
  have h5 : ¬ p 0 2 := fun t => c10053 h t h3 _x1 _x7 _x18 h1 _x11 h2
  have h6 : p 1 3 := Classical.byContradiction (fun t => c259 h h5 _x1 t h2 h3 _x18)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c10054 h t h5 h3 _x7 _x18 _x11 _x22)
  have h8 : ¬ p 1 7 := fun t => c1406 h _x7 h7 h0 h4 _x11 t
  have h9 : ¬ p 0 4 := fun t => c1140 h t h7 h0 h4 _x11 _x10
  have h10 : p 4 5 := Classical.byContradiction (fun t => c9097 h _x1 h8 h5 t)
  have h11 : p 2 6 := Classical.byContradiction (fun t => c9108 h h8 _x1 h3 t h1)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c9180 h h9 t _x1 h8)
  exact c2120 h _x10 h6 h0 h11 h12 h10
theorem c10056 (_x25 : ¬ p 4 7) (_x12 : ¬ p 1 6) (_x10 : ¬ p 1 4) (_x1 : ¬ p 0 1) (_x7 : p 0 7) (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x11 : p 1 5) (_x19 : ¬ p 3 4) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c955 h _x6 t _x18 _x25 _x10 _x12)
  exact c10053 h h0 _x25 _x1 _x7 _x18 _x6 _x11 _x19
theorem c10057 (_x1 : ¬ p 0 1) (_x7 : p 0 7) (_x18 : ¬ p 2 7) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c10050 h t _x11 _x22)
  have h1 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : ¬ p 1 4 := fun t => c10055 h t _x1 _x7 _x18 _x11 _x22
  have h4 : p 0 5 := Classical.byContradiction (fun t => c9066 h _x18 _x1 t h3)
  have h5 : ¬ p 1 6 := fun t => c1414 h _x7 h4 _x11 t h0 _x22
  have h6 : p 5 6 := Classical.byContradiction (fun t => c9086 h t _x18 h5 h3)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c10056 h t h5 h3 _x1 _x7 _x18 h1 _x11 h2)
  have h8 : ¬ p 0 4 := fun t => c2010 h h4 t h7 _x22 h0 h6
  have h9 : p 1 7 := Classical.byContradiction (fun t => c9287 h _x18 h8 h1 h5 t)
  have h10 : ¬ p 0 3 := fun t => c1406 h _x7 t h0 h6 _x11 h9
  have h11 : ¬ p 1 3 := fun t => c1424 h _x7 h4 h6 h0 t h9
  have h12 : p 2 3 := Classical.byContradiction (fun t => c9114 h t h10 h1 h3 h5)
  have h13 : p 3 5 := Classical.byContradiction (fun t => c9132 h h8 _x18 t h10)
  have h14 : p 0 2 := Classical.byContradiction (fun t => c9292 h h2 t h11 h1 h5)
  exact c546 h _x7 h14 h12 h13 _x11 h9
theorem c10058 (_x7 : p 0 7) (_x18 : ¬ p 2 7) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c10050 h t _x11 _x22)
  have h1 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : p 0 1 := Classical.byContradiction (fun t => c10057 h t _x7 _x18 _x11 _x22)
  have h4 : ¬ p 5 6 := fun t => c1374 h _x7 h3 _x11 t h0 _x22
  have h5 : p 0 4 := Classical.byContradiction (fun t => c9063 h h4 _x18 t h1)
  have h6 : p 4 7 := Classical.byContradiction (fun t => c10052 h h4 t h1 h2)
  have h7 : ¬ p 1 6 := fun t => c1308 h h5 h3 t h0 _x22 h6
  have h8 : ¬ p 3 5 := fun t => c1204 h h5 h3 _x11 t _x22 h6
  have h9 : p 1 4 := Classical.byContradiction (fun t => c9086 h h4 _x18 h7 t)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c9045 h h2 h4 h8 t h1)
  have h11 : ¬ p 4 6 := fun t => c1302 h _x7 h3 h9 t h0 _x22
  have h12 : ¬ p 1 3 := fun t => c5619 h h6 _x22 t h4 h10
  have h13 : ¬ p 2 5 := fun t => c862 h _x7 h10 t _x11 h9 h6
  exact c9205 h h13 h12 h8 h11 h7
theorem c10059 (_x25 : p 4 7) (_x10 : p 1 4) (_x1 : p 0 1) (_x18 : ¬ p 2 7) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c10058 h t _x18 _x11 _x22
  have h1 : p 3 6 := Classical.byContradiction (fun t => c10050 h t _x11 _x22)
  have h2 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : ¬ p 5 6 := fun t => c2538 h _x11 _x10 _x25 _x22 h1 t
  have h5 : p 0 4 := Classical.byContradiction (fun t => c9063 h h4 _x18 t h2)
  have h6 : p 4 5 := Classical.byContradiction (fun t => c9094 h t h4 h2 h0 _x18)
  have h7 : ¬ p 1 6 := fun t => c1308 h h5 _x1 t h1 _x22 _x25
  have h8 : ¬ p 3 5 := fun t => c1204 h h5 _x1 _x11 t _x22 _x25
  have h9 : ¬ p 0 3 := fun t => c1208 h t _x1 _x11 h6 _x25 _x22
  have h10 : p 1 2 := Classical.byContradiction (fun t => c9074 h h3 h7 h4 t h8)
  have h11 : p 2 6 := Classical.byContradiction (fun t => c1853 h h0 h9 h8 h4 t _x18)
  exact c2292 h _x10 h10 h11 h1 _x22 _x25
theorem c10060 (_x4 : p 0 4) (_x9 : p 1 3) (_x26 : p 5 6) (_x10 : p 1 4) (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x11 : p 1 5) (_x19 : ¬ p 3 4) : False := by
  have h0 : ¬ p 0 3 := fun t => c1140 h _x4 t _x21 _x26 _x11 _x10
  have h1 : ¬ p 0 5 := fun t => c1144 h t _x4 _x10 _x9 _x21 _x26
  exact c8990 h h1 _x19 h0 _x18
theorem c10061 (_x13 : p 1 7) (_x10 : p 1 4) (_x1 : p 0 1) (_x18 : ¬ p 2 7) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h2 : ¬ p 4 7 := fun t => c10059 h t _x10 _x1 _x18 _x11 _x22
  have h3 : p 5 6 := Classical.byContradiction (fun t => c10052 h t h2 h1 h0)
  have h4 : ¬ p 0 7 := fun t => c10058 h t _x18 _x11 _x22
  have h5 : p 3 6 := Classical.byContradiction (fun t => c10050 h t _x11 _x22)
  have h6 : ¬ p 0 5 := fun t => c1388 h t _x1 _x13 _x22 h5 h3
  have h7 : p 4 6 := Classical.byContradiction (fun t => c9096 h t _x18 h1 h6)
  have h8 : p 3 5 := Classical.byContradiction (fun t => c9372 h h4 h0 _x18 h6 t)
  exact c2534 h _x13 _x10 h7 h3 h8 _x22
theorem c10063 (_x4 : p 0 4) (_x13 : ¬ p 1 7) (_x25 : ¬ p 4 7) (_x10 : p 1 4) (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x6 : ¬ p 0 6) (_x11 : p 1 5) (_x19 : ¬ p 3 4) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c10052 h t _x25 _x6 _x19)
  have h1 : ¬ p 0 3 := fun t => c1140 h _x4 t _x21 h0 _x11 _x10
  have h2 : ¬ p 1 3 := fun t => c10060 h _x4 t h0 _x10 _x18 _x21 _x11 _x19
  have h3 : p 0 5 := Classical.byContradiction (fun t => c8990 h t _x19 h1 _x18)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c1783 h _x6 h1 _x19 _x25 _x18 t)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c1323 h _x6 h1 h2 _x13 _x25 t)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c9370 h _x13 h2 t _x7 _x19)
  exact c754 h h3 h6 h4 h5 _x10 _x11
theorem c10064 (_x9 : ¬ p 1 3) (_x4 : ¬ p 0 4) (_x13 : ¬ p 1 7) (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x19 : ¬ p 3 4) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c9101 h _x9 _x13 _x4 _x18 t)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c9370 h _x13 _x9 t _x7 _x19)
  exact c9541 h h0 h1
theorem c10065 (_x3 : p 0 3) (_x26 : p 5 6) (_x10 : p 1 4) (_x1 : p 0 1) (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x6 : ¬ p 0 6) (_x19 : ¬ p 3 4) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 4 5 := fun t => c1076 h _x3 _x1 _x10 t _x26 _x21
  have h2 : p 3 5 := Classical.byContradiction (fun t => c9049 h _x19 h0 t _x7)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c9011 h t _x18 h1 _x6 h0)
  exact c1080 h _x3 _x1 _x10 h3 _x26 h2
theorem c10066 (_x10 : p 1 4) (_x1 : p 0 1) (_x18 : ¬ p 2 7) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c10058 h t _x18 _x11 _x22
  have h1 : p 3 6 := Classical.byContradiction (fun t => c10050 h t _x11 _x22)
  have h2 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : ¬ p 4 7 := fun t => c10059 h t _x10 _x1 _x18 _x11 _x22
  have h5 : p 5 6 := Classical.byContradiction (fun t => c10052 h t h4 h2 h3)
  have h6 : ¬ p 1 7 := fun t => c10061 h t _x10 _x1 _x18 _x11 _x22
  have h7 : ¬ p 0 4 := fun t => c10063 h t h6 h4 _x10 h0 _x18 h1 h2 _x11 h3
  have h8 : p 1 3 := Classical.byContradiction (fun t => c10064 h t h7 h6 h0 _x18 h3)
  have h9 : ¬ p 0 3 := fun t => c10065 h t h5 _x10 _x1 h0 _x18 h1 h2 h3
  have h10 : p 0 5 := Classical.byContradiction (fun t => c8990 h t h3 h9 _x18)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c9187 h h3 h0 h9 t)
  have h12 : p 2 6 := Classical.byContradiction (fun t => c1783 h h2 h9 h3 h4 _x18 t)
  exact c382 h h10 _x1 h8 h1 h12 h11
theorem c10067 (_x3 : ¬ p 0 3) (_x25 : ¬ p 4 7) (_x10 : ¬ p 1 4) (_x1 : p 0 1) (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x6 : ¬ p 0 6) (_x19 : ¬ p 3 4) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c8990 h t _x19 _x3 _x18)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c9187 h _x19 _x7 _x3 t)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c1783 h _x6 _x3 _x19 _x25 _x18 t)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c9112 h t _x18 _x7 _x3 _x10)
  exact c382 h h0 _x1 h3 _x21 h2 h1
theorem c10068 (_x5 : p 0 5) (_x9 : p 1 3) (_x3 : p 0 3) (_x26 : p 5 6) (_x10 : ¬ p 1 4) (_x1 : p 0 1) (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 3 5 := Classical.byContradiction (fun t => c9049 h h0 h1 t _x7)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c9286 h _x18 _x7 _x10 t _x6)
  have h4 : ¬ p 1 7 := fun t => c1410 h _x5 _x3 _x22 t h3 _x26
  have h5 : p 4 6 := Classical.byContradiction (fun t => c951 h _x6 h1 _x18 h4 _x10 t)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c9297 h h4 _x7 _x10 t _x6)
  have h7 : ¬ p 4 5 := fun t => c1114 h _x5 _x3 _x9 h3 h5 t
  exact c7658 h _x1 _x7 h5 h6 h1 h7 _x5 h3 h2
theorem c10069 (_x5 : ¬ p 0 5) (_x20 : p 3 5) (_x2 : ¬ p 0 2) (_x25 : ¬ p 4 7) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : p 5 6 := Classical.byContradiction (fun t => c10052 h t _x25 _x6 h0)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c9044 h t _x2 _x5 _x10)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c9258 h _x5 _x25 _x6 t)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c9424 h _x5 t _x10 _x2 _x25)
  exact c2366 h h2 h4 h3 h1 _x20 _x22
theorem c10070 (_x25 : ¬ p 4 7) (_x1 : p 0 1) (_x18 : ¬ p 2 7) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h1 : ¬ p 0 7 := fun t => c10058 h t _x18 _x11 _x22
  have h2 : ¬ p 1 4 := fun t => c10066 h t _x1 _x18 _x11 _x22
  have h3 : p 1 6 := Classical.byContradiction (fun t => c9286 h _x18 h1 h2 t h0)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c10050 h t _x11 _x22)
  have h5 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h6 : p 5 6 := Classical.byContradiction (fun t => c10052 h t _x25 h0 h5)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c10067 h t _x25 h2 _x1 h1 _x18 h4 h0 h5)
  have h8 : ¬ p 0 2 := fun t => c5541 h h7 t
  have h9 : p 3 5 := Classical.byContradiction (fun t => c9049 h h5 h8 t h1)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c10069 h t h9 h8 _x25 h2 h0 _x22)
  have h11 : ¬ p 1 7 := fun t => c1410 h h10 h7 _x22 t h3 h6
  have h12 : ¬ p 1 3 := fun t => c10068 h h10 t h7 h6 h2 _x1 h1 _x18 h0 _x22
  exact c9370 h h11 h12 h8 h1 h5
theorem c10071 (_x3 : p 0 3) (_x23 : ¬ p 4 5) (_x25 : p 4 7) (_x12 : p 1 6) (_x1 : p 0 1) (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 4 6 := fun t => c1312 h _x3 _x1 _x12 t _x25 _x22
  exact c9011 h h1 _x18 _x23 _x6 h0
theorem c10072 (_x1 : p 0 1) (_x18 : ¬ p 2 7) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c10058 h t _x18 _x11 _x22
  have h1 : p 3 6 := Classical.byContradiction (fun t => c10050 h t _x11 _x22)
  have h2 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : ¬ p 1 4 := fun t => c10066 h t _x1 _x18 _x11 _x22
  have h5 : p 1 6 := Classical.byContradiction (fun t => c9286 h _x18 h0 h4 t h2)
  have h6 : p 4 7 := Classical.byContradiction (fun t => c10070 h t _x1 _x18 _x11 _x22)
  have h7 : ¬ p 0 4 := fun t => c1308 h t _x1 h5 h1 _x22 h6
  have h8 : ¬ p 4 5 := fun t => c2548 h h5 _x11 t h6 _x22 h1
  have h9 : p 5 6 := Classical.byContradiction (fun t => c9063 h t _x18 h7 h2)
  have h10 : ¬ p 0 3 := fun t => c10071 h t h8 h6 h5 _x1 _x18 h2 _x22
  have h11 : p 0 5 := Classical.byContradiction (fun t => c8990 h t h3 h10 _x18)
  have h12 : p 1 2 := Classical.byContradiction (fun t => c341 h h0 h10 h3 h4 t _x18)
  have h13 : p 1 3 := Classical.byContradiction (fun t => c9112 h t _x18 h0 h10 h4)
  have h14 : p 0 2 := Classical.byContradiction (fun t => c9008 h h8 t h10 h3 _x18)
  exact c412 h h11 h14 h12 h13 h1 h9
theorem c10073 (_x10 : ¬ p 1 4) (_x18 : ¬ p 2 7) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c10058 h t _x18 _x11 _x22
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : ¬ p 0 1 := fun t => c10072 h t _x18 _x11 _x22
  have h3 : p 1 3 := Classical.byContradiction (fun t => c9369 h h0 h1 _x18 h2 t)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c10050 h t _x11 _x22)
  have h5 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h6 : p 1 6 := Classical.byContradiction (fun t => c9286 h _x18 h0 _x10 t h5)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c9066 h _x18 h2 t _x10)
  have h8 : p 3 5 := Classical.byContradiction (fun t => c9333 h t h2 h1 h0 _x10)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c9176 h t h2 h0 _x10)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c269 h h0 h2 _x10 h1 t _x18)
  have h11 : ¬ p 0 2 := fun t => c428 h h7 t h10 h4 h6 _x11
  have h12 : p 4 5 := Classical.byContradiction (fun t => c9017 h h2 _x18 h11 t _x10)
  have h13 : ¬ p 4 7 := fun t => c2548 h h6 _x11 h12 t _x22 h4
  have h14 : ¬ p 4 6 := fun t => c2094 h h6 h3 h10 h9 h12 t
  have h15 : p 2 6 := Classical.byContradiction (fun t => c919 h h5 h2 _x10 h13 _x18 t)
  have h16 : p 5 6 := Classical.byContradiction (fun t => c9281 h h2 t h5 _x10 h13)
  have h17 : p 1 2 := Classical.byContradiction (fun t => c981 h h0 h5 h14 _x10 t _x18)
  have h18 : p 1 7 := Classical.byContradiction (fun t => c9021 h h14 _x18 h5 t h2)
  exact c2366 h h18 h17 h15 h16 h8 _x22
theorem c10074 (_x13 : ¬ p 1 7) (_x2 : ¬ p 0 2) (_x4 : ¬ p 0 4) (_x25 : ¬ p 4 7) (_x10 : p 1 4) (_x1 : ¬ p 0 1) (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x6 : ¬ p 0 6) (_x11 : p 1 5) (_x19 : ¬ p 3 4) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c9021 h t _x18 _x6 _x13 _x1)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c287 h _x2 _x1 _x13 _x25 _x19 t)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c9180 h _x4 t _x1 _x13)
  exact c2148 h _x11 _x10 h0 _x21 h1 h2
theorem c10075 (_x2 : ¬ p 0 2) (_x25 : ¬ p 4 7) (_x18 : ¬ p 2 7) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : p 3 6 := Classical.byContradiction (fun t => c10050 h t _x11 _x22)
  have h2 : ¬ p 0 7 := fun t => c10058 h t _x18 _x11 _x22
  have h3 : ¬ p 0 1 := fun t => c10072 h t _x18 _x11 _x22
  have h4 : p 1 3 := Classical.byContradiction (fun t => c9369 h h2 h0 _x18 h3 t)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c10073 h t _x18 _x11 _x22)
  have h6 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h7 : p 5 6 := Classical.byContradiction (fun t => c10052 h t _x25 h6 h0)
  have h8 : ¬ p 0 4 := fun t => c10060 h t h4 h7 h5 _x18 h1 _x11 h0
  have h9 : p 3 5 := Classical.byContradiction (fun t => c9049 h h0 _x2 t h2)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c10074 h t _x2 h8 _x25 h5 h3 _x18 h1 h6 _x11 h0)
  have h11 : ¬ p 4 5 := fun t => c2526 h h10 h5 t h7 h1 _x22
  have h12 : ¬ p 4 6 := fun t => c2534 h h10 h5 t h7 h9 _x22
  exact c9011 h h12 _x18 h11 h6 _x2
theorem c10076 (_x25 : ¬ p 4 7) (_x18 : ¬ p 2 7) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c10058 h t _x18 _x11 _x22
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : ¬ p 0 1 := fun t => c10072 h t _x18 _x11 _x22
  have h3 : p 1 3 := Classical.byContradiction (fun t => c9369 h h0 h1 _x18 h2 t)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c10050 h t _x11 _x22)
  have h5 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h6 : p 5 6 := Classical.byContradiction (fun t => c10052 h t _x25 h5 h1)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c10075 h t _x25 _x18 _x11 _x22)
  have h8 : ¬ p 0 3 := fun t => c5541 h t h7
  have h9 : p 0 5 := Classical.byContradiction (fun t => c8990 h t h1 h8 _x18)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c251 h h8 h2 t _x18 _x25 h1)
  exact c412 h h9 h7 h10 h3 h4 h6
theorem c10077 (_x18 : ¬ p 2 7) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c10050 h t _x11 _x22)
  have h1 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : ¬ p 0 7 := fun t => c10058 h t _x18 _x11 _x22
  have h4 : ¬ p 0 1 := fun t => c10072 h t _x18 _x11 _x22
  have h5 : p 1 3 := Classical.byContradiction (fun t => c9369 h h3 h2 _x18 h4 t)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c10073 h t _x18 _x11 _x22)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c10076 h t _x18 _x11 _x22)
  have h8 : ¬ p 5 6 := fun t => c2538 h _x11 h6 h7 _x22 h0 t
  have h9 : ¬ p 0 2 := fun t => c5619 h h7 _x22 h5 h8 t
  have h10 : p 4 5 := Classical.byContradiction (fun t => c9094 h t h8 h1 h3 _x18)
  have h11 : p 1 6 := Classical.byContradiction (fun t => c9016 h h4 _x18 h8 h9 t)
  exact c2548 h h11 _x11 h10 h7 _x22 h0
theorem c10078 (_x10 : p 1 4) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : ¬ p 0 2) (_x25 : p 4 7) (_x1 : ¬ p 0 1) (_x18 : p 2 7) (_x21 : p 3 6) (_x6 : ¬ p 0 6) (_x11 : p 1 5) (_x19 : ¬ p 3 4) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c9045 h _x19 _x26 t _x2 _x6)
  have h1 : ¬ p 2 5 := fun t => c2232 h _x10 _x9 h0 t _x18 _x25
  have h2 : ¬ p 2 3 := fun t => c2266 h _x11 _x10 _x25 _x18 t h0
  have h3 : ¬ p 2 6 := fun t => c2316 h _x10 _x9 _x21 t _x18 _x25
  have h4 : p 0 3 := Classical.byContradiction (fun t => c9186 h _x19 _x26 t _x6 h1)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c1605 h _x6 t _x19 h2 h1 _x26)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c8971 h t _x1 h3 _x2 _x26)
  exact c1248 h h5 h4 h0 _x11 h6 _x25
theorem c10079 (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : ¬ p 0 2) (_x25 : p 4 7) (_x1 : ¬ p 0 1) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : p 3 5 := Classical.byContradiction (fun t => c9045 h h1 _x26 t _x2 h0)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c10077 h t _x11 _x22)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c10050 h t _x11 _x22)
  have h5 : ¬ p 1 4 := fun t => c10078 h t _x9 _x26 _x2 _x25 _x1 h3 h4 h0 _x11 h1
  have h6 : ¬ p 4 6 := fun t => c9643 h _x1 _x26 h4 h5 t h0 h2 h3
  have h7 : p 2 5 := Classical.byContradiction (fun t => c9175 h t _x26 h0 h5 _x1)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c9053 h _x26 h6 _x2 t)
  have h9 : ¬ p 1 6 := fun t => c2400 h t _x11 h7 h3 _x22 h4
  have h10 : ¬ p 0 3 := fun t => c570 h h8 t _x9 _x11 h7 h3
  have h11 : p 2 3 := Classical.byContradiction (fun t => c167 h _x2 _x1 h9 h6 h1 t)
  have h12 : p 0 5 := Classical.byContradiction (fun t => c9042 h _x26 _x2 h5 h9 t)
  have h13 : p 1 2 := Classical.byContradiction (fun t => c179 h h10 _x2 t h9 h6 h1)
  exact c590 h h8 h12 _x11 h13 h11 _x22
theorem c10080 (_x26 : ¬ p 5 6) (_x2 : ¬ p 0 2) (_x25 : p 4 7) (_x1 : ¬ p 0 1) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c10077 h t _x11 _x22)
  have h1 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : p 3 5 := Classical.byContradiction (fun t => c9045 h h2 _x26 t _x2 h1)
  have h4 : ¬ p 1 3 := fun t => c10079 h t _x26 _x2 _x25 _x1 _x11 _x22
  have h5 : p 1 6 := Classical.byContradiction (fun t => c9292 h h2 _x2 h4 h1 t)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c9104 h h4 h2 h1 _x1 t)
  exact c2404 h h5 _x11 h3 _x22 h0 h6
theorem c10081 (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c10077 h t _x11 _x22)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c10050 h t _x11 _x22)
  have h2 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : p 1 6 := Classical.byContradiction (fun t => c9292 h h3 _x2 _x9 h2 t)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c9104 h _x9 h3 h2 _x1 t)
  have h6 : ¬ p 2 5 := fun t => c2400 h h4 _x11 t h0 _x22 h1
  have h7 : ¬ p 3 5 := fun t => c2404 h h4 _x11 t _x22 h0 h5
  exact c31 h _x2 _x1 _x10 h3 h7 h6
theorem c10082 (_x2 : ¬ p 0 2) (_x25 : p 4 7) (_x1 : ¬ p 0 1) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c10077 h t _x11 _x22)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c10050 h t _x11 _x22)
  have h2 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : p 5 6 := Classical.byContradiction (fun t => c10080 h t _x2 _x25 _x1 _x11 _x22)
  have h5 : ¬ p 1 4 := fun t => c2538 h _x11 t _x25 _x22 h1 h4
  have h6 : p 1 3 := Classical.byContradiction (fun t => c10081 h t h5 _x2 _x1 _x11 _x22)
  have h7 : ¬ p 2 6 := fun t => c2394 h _x11 h6 _x22 h0 t h4
  have h8 : p 2 3 := Classical.byContradiction (fun t => c149 h h2 _x1 h5 h3 t h7)
  have h9 : ¬ p 1 7 := fun t => c2408 h t _x11 h4 h1 h8 h0
  have h10 : ¬ p 4 5 := fun t => c2218 h _x11 h6 h8 h0 _x25 t
  exact c9097 h _x1 h9 _x2 h10
theorem c10083 (_x26 : p 5 6) (_x25 : p 4 7) (_x1 : ¬ p 0 1) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c10082 h t _x25 _x1 _x11 _x22)
  have h1 : ¬ p 0 3 := fun t => c5541 h t h0
  have h2 : p 2 7 := Classical.byContradiction (fun t => c10077 h t _x11 _x22)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c10050 h t _x11 _x22)
  have h4 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h5 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h6 : ¬ p 0 5 := fun t => c1844 h t h0 h2 _x22 h3 _x26
  have h7 : ¬ p 1 4 := fun t => c2538 h _x11 t _x25 _x22 h3 _x26
  have h8 : ¬ p 1 2 := fun t => c2372 h _x11 t h2 _x22 h3 _x26
  have h9 : p 1 7 := Classical.byContradiction (fun t => c9365 h h6 t h5 h1 h7)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c9422 h h6 t _x1 h5 h8)
  have h11 : p 2 6 := Classical.byContradiction (fun t => c221 h h4 h1 h5 h7 h8 t)
  exact c2402 h h9 _x11 h10 h3 h11 h2
theorem c10084 (_x25 : p 4 7) (_x1 : ¬ p 0 1) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c10050 h t _x11 _x22)
  have h1 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : p 0 2 := Classical.byContradiction (fun t => c10082 h t _x25 _x1 _x11 _x22)
  have h4 : ¬ p 0 3 := fun t => c5541 h t h3
  have h5 : ¬ p 5 6 := fun t => c10083 h t _x25 _x1 _x11 _x22
  have h6 : ¬ p 1 3 := fun t => c5619 h _x25 _x22 t h5 h3
  have h7 : p 2 5 := Classical.byContradiction (fun t => c9186 h h2 h5 h4 h1 t)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c9104 h h6 h2 h1 _x1 t)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c1057 h h1 _x1 h6 h2 t h5)
  exact c2620 h h8 h7 h9 _x25 _x22 h0
theorem c10085 (_x9 : ¬ p 1 3) (_x1 : ¬ p 0 1) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c10050 h t _x11 _x22)
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h3 : ¬ p 4 7 := fun t => c10084 h t _x1 _x11 _x22
  have h4 : p 5 6 := Classical.byContradiction (fun t => c10052 h t h3 h2 h1)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c10077 h t _x11 _x22)
  have h6 : ¬ p 1 2 := fun t => c2372 h _x11 t h5 _x22 h0 h4
  have h7 : p 0 5 := Classical.byContradiction (fun t => c9065 h h6 _x1 t h3)
  have h8 : ¬ p 0 2 := fun t => c1844 h h7 t h5 _x22 h0 h4
  have h9 : p 1 6 := Classical.byContradiction (fun t => c9292 h h1 h8 _x9 h2 t)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c8894 h _x9 h6 h1 t h3)
  exact c2400 h h9 _x11 h10 h5 _x22 h0
theorem c10086 (_x1 : ¬ p 0 1) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c10077 h t _x11 _x22)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c10050 h t _x11 _x22)
  have h2 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : ¬ p 4 7 := fun t => c10084 h t _x1 _x11 _x22
  have h5 : p 5 6 := Classical.byContradiction (fun t => c10052 h t h4 h2 h3)
  have h6 : ¬ p 1 2 := fun t => c2372 h _x11 t h0 _x22 h1 h5
  have h7 : p 0 5 := Classical.byContradiction (fun t => c9065 h h6 _x1 t h4)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c10085 h t _x1 _x11 _x22)
  have h9 : ¬ p 2 6 := fun t => c2394 h _x11 h8 _x22 h0 t h5
  have h10 : p 1 7 := Classical.byContradiction (fun t => c9108 h t _x1 h4 h9 h2)
  have h11 : ¬ p 0 7 := fun t => c1424 h t h7 h5 h1 h8 h10
  have h12 : ¬ p 2 3 := fun t => c2408 h h10 _x11 h5 h1 t h0
  exact c241 h h11 _x1 h6 h12 h3 h4
theorem c10087 (_x25 : ¬ p 4 7) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c10086 h t _x11 _x22)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c10077 h t _x11 _x22)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c10050 h t _x11 _x22)
  have h3 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h4 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h5 : p 5 6 := Classical.byContradiction (fun t => c10052 h t _x25 h3 h4)
  have h6 : ¬ p 0 7 := fun t => c1374 h t h0 _x11 h5 h2 _x22
  have h7 : ¬ p 1 2 := fun t => c2372 h _x11 t h1 _x22 h2 h5
  have h8 : p 1 6 := Classical.byContradiction (fun t => c9293 h h7 h6 _x25 t h3)
  have h9 : ¬ p 2 5 := fun t => c2400 h h8 _x11 t h1 _x22 h2
  have h10 : ¬ p 0 2 := fun t => c616 h t h0 h8 h2 _x22 h1
  have h11 : p 0 3 := Classical.byContradiction (fun t => c9162 h h9 _x25 h4 t h10)
  have h12 : p 4 6 := Classical.byContradiction (fun t => c9164 h t h9 _x25 h10 h3)
  have h13 : ¬ p 2 6 := fun t => c612 h h11 h0 h8 t h1 _x22
  have h14 : ¬ p 4 5 := fun t => c1088 h h11 h0 _x11 t h12 h2
  exact c8949 h h6 h14 h13 h3
theorem c10089 (_x3 : p 0 3) (_x26 : p 5 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c10050 h t _x11 _x22)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c10077 h t _x11 _x22)
  have h2 : ¬ p 1 2 := fun t => c2372 h _x11 t h1 _x22 h0 _x26
  have h3 : p 4 7 := Classical.byContradiction (fun t => c10087 h t _x11 _x22)
  have h4 : ¬ p 1 4 := fun t => c2538 h _x11 t h3 _x22 h0 _x26
  have h5 : p 0 1 := Classical.byContradiction (fun t => c10086 h t _x11 _x22)
  have h6 : ¬ p 0 7 := fun t => c1374 h t h5 _x11 _x26 h0 _x22
  have h7 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h8 : ¬ p 4 5 := fun t => c1208 h _x3 h5 _x11 t h3 _x22
  exact c9405 h h2 h8 h7 h6 h4
theorem c10090 (_x26 : p 5 6) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c10086 h t _x11 _x22)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c10077 h t _x11 _x22)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c10050 h t _x11 _x22)
  have h3 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h4 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h5 : ¬ p 0 7 := fun t => c1374 h t h0 _x11 _x26 h2 _x22
  have h6 : ¬ p 1 2 := fun t => c2372 h _x11 t h1 _x22 h2 _x26
  have h7 : ¬ p 0 3 := fun t => c10089 h t _x26 _x11 _x22
  have h8 : p 1 6 := Classical.byContradiction (fun t => c9283 h h4 t h3 h7 h6)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c9187 h h4 h5 h7 t)
  exact c2400 h h8 _x11 h9 h1 _x22 h2
theorem c10091 (_x3 : ¬ p 0 3) (_x7 : ¬ p 0 7) (_x8 : ¬ p 1 2) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c10077 h t _x11 _x22)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c10050 h t _x11 _x22)
  have h2 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : p 1 6 := Classical.byContradiction (fun t => c9283 h h3 t h2 _x3 _x8)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c9187 h h3 _x7 _x3 t)
  exact c2400 h h4 _x11 h5 h0 _x22 h1
theorem c10092 (_x7 : ¬ p 0 7) (_x8 : ¬ p 1 2) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c10090 h t _x11 _x22
  have h1 : p 4 7 := Classical.byContradiction (fun t => c10087 h t _x11 _x22)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c10086 h t _x11 _x22)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c10077 h t _x11 _x22)
  have h4 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h5 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h6 : p 0 3 := Classical.byContradiction (fun t => c10091 h t _x7 _x8 _x11 _x22)
  have h7 : ¬ p 0 2 := fun t => c5541 h h6 t
  have h8 : ¬ p 4 5 := fun t => c1208 h h6 h2 _x11 t h1 _x22
  have h9 : p 3 5 := Classical.byContradiction (fun t => c9049 h h5 h7 t _x7)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c9001 h h0 _x7 t h7 _x8)
  have h11 : p 2 6 := Classical.byContradiction (fun t => c8949 h _x7 h8 t h4)
  exact c2404 h h10 _x11 h9 _x22 h3 h11
theorem c10093 (_x3 : p 0 3) (_x8 : ¬ p 1 2) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c10092 h t _x8 _x11 _x22)
  have h1 : ¬ p 5 6 := fun t => c10090 h t _x11 _x22
  have h2 : p 4 7 := Classical.byContradiction (fun t => c10087 h t _x11 _x22)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c10086 h t _x11 _x22)
  have h4 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h5 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h6 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h7 : ¬ p 4 5 := fun t => c1208 h _x3 h3 _x11 t h2 _x22
  have h8 : p 3 5 := Classical.byContradiction (fun t => c9045 h h5 h1 t h6 h4)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c721 h h4 h6 _x8 t h7 h1)
  exact c1246 h h0 _x3 h8 _x11 h9 h2
theorem c10094 (_x8 : ¬ p 1 2) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 5 6 := fun t => c10090 h t _x11 _x22
  have h1 : p 2 7 := Classical.byContradiction (fun t => c10077 h t _x11 _x22)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c10050 h t _x11 _x22)
  have h3 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h4 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h5 : ¬ p 0 3 := fun t => c10093 h t _x8 _x11 _x22
  have h6 : p 1 6 := Classical.byContradiction (fun t => c9283 h h4 t h3 h5 _x8)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c9186 h h4 h0 h5 h3 t)
  exact c2400 h h6 _x11 h7 h1 _x22 h2
theorem c10095 (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c10077 h t _x11 _x22)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c10086 h t _x11 _x22)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c10087 h t _x11 _x22)
  have h3 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h4 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h5 : ¬ p 5 6 := fun t => c10090 h t _x11 _x22
  have h6 : p 2 5 := Classical.byContradiction (fun t => c9186 h h4 h5 _x3 h3 t)
  have h7 : ¬ p 0 4 := fun t => c820 h t h1 _x11 h6 h0 h2
  have h8 : p 1 2 := Classical.byContradiction (fun t => c10094 h t _x11 _x22)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c10050 h t _x11 _x22)
  have h10 : ¬ p 2 6 := fun t => c602 h _x7 h1 h8 t h9 _x22
  have h11 : ¬ p 2 3 := fun t => c506 h _x7 h1 _x11 h6 t _x22
  have h12 : ¬ p 4 5 := fun t => c798 h _x7 h1 h8 h6 t h2
  exact c1571 h h7 _x3 h11 h10 h5 h12
theorem c10096 (_x3 : ¬ p 0 3) (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c10094 h t _x11 _x22)
  have h1 : ¬ p 5 6 := fun t => c10090 h t _x11 _x22
  have h2 : p 4 7 := Classical.byContradiction (fun t => c10087 h t _x11 _x22)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c10077 h t _x11 _x22)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c10050 h t _x11 _x22)
  have h5 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h6 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h7 : p 2 5 := Classical.byContradiction (fun t => c9186 h h6 h1 _x3 h5 t)
  have h8 : ¬ p 1 6 := fun t => c2400 h t _x11 h7 h3 _x22 h4
  have h9 : ¬ p 0 7 := fun t => c10095 h t _x3 _x11 _x22
  have h10 : p 4 6 := Classical.byContradiction (fun t => c9364 h t h1 h9 _x3 h6)
  have h11 : p 1 3 := Classical.byContradiction (fun t => c9351 h h1 t _x3 h8 h9)
  exact c2304 h h11 h0 h3 h2 h10 h4
theorem c10097 (_x11 : p 1 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 0 6 := fun t => c10016 h t _x11 _x22
  have h2 : p 3 6 := Classical.byContradiction (fun t => c10050 h t _x11 _x22)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c10077 h t _x11 _x22)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c10086 h t _x11 _x22)
  have h5 : p 4 7 := Classical.byContradiction (fun t => c10087 h t _x11 _x22)
  have h6 : ¬ p 5 6 := fun t => c10090 h t _x11 _x22
  have h7 : p 1 2 := Classical.byContradiction (fun t => c10094 h t _x11 _x22)
  have h8 : p 0 3 := Classical.byContradiction (fun t => c10096 h t _x11 _x22)
  have h9 : ¬ p 0 2 := fun t => c5541 h h8 t
  have h10 : ¬ p 4 5 := fun t => c1208 h h8 h4 _x11 t h5 _x22
  have h11 : ¬ p 0 5 := fun t => c588 h t h8 _x22 h3 h7 _x11
  have h12 : p 3 5 := Classical.byContradiction (fun t => c9045 h h0 h6 t h9 h1)
  have h13 : p 2 3 := Classical.byContradiction (fun t => c9627 h h6 t h10 h0 h1)
  have h14 : ¬ p 0 4 := fun t => c1204 h t h4 _x11 h12 _x22 h5
  have h15 : ¬ p 0 7 := fun t => c582 h t h8 h12 _x11 h7 h3
  have h16 : ¬ p 1 4 := fun t => c2266 h _x11 t h5 h3 h13 h12
  have h17 : ¬ p 1 7 := fun t => c10010 h h9 t h3 h6 h2 h11 h15 _x11 h0
  exact c9139 h h17 h14 h1 h16 h6
theorem c10098 (_x25 : p 4 7) (_x7 : ¬ p 0 7) (_x21 : p 3 6) (_x26 : ¬ p 5 6) (_x2 : ¬ p 0 2) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c9053 h _x26 t _x2 _x7)
  have h1 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h2 : p 1 4 := Classical.byContradiction (fun t => c9043 h _x2 _x7 h1 t)
  have h3 : ¬ p 2 7 := fun t => c2300 h h2 _x8 t _x22 _x21 h0
  have h4 : ¬ p 2 6 := fun t => c2292 h h2 _x8 t _x21 _x22 _x25
  have h5 : p 1 6 := Classical.byContradiction (fun t => c8939 h t _x2 h1 h4 _x7)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c8954 h t _x26 h4 _x7)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c989 h _x7 t h1 _x26 h4 h3)
  exact c1308 h h6 h7 h5 _x21 _x22 _x25
theorem c10099 (_x7 : ¬ p 0 7) (_x21 : p 3 6) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : p 3 5 := Classical.byContradiction (fun t => c9049 h h2 h0 t _x7)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c9053 h _x26 t h0 _x7)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c9043 h h0 _x7 h1 t)
  have h6 : ¬ p 4 7 := fun t => c10098 h t _x7 _x21 _x26 h0 _x8 _x22
  have h7 : p 0 1 := Classical.byContradiction (fun t => c9093 h t h0 h1 h6)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c10052 h _x26 h6 t h2)
  have h9 : ¬ p 0 5 := fun t => c1078 h t h7 h5 h4 _x21 h3
  have h10 : ¬ p 2 3 := fun t => c214 h h8 _x3 t _x8 h5 h4
  exact c9375 h h9 h2 h10 h6 h0
theorem c10100 (_x25 : ¬ p 4 7) (_x7 : p 0 7) (_x21 : p 3 6) (_x26 : ¬ p 5 6) (_x2 : ¬ p 0 2) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : p 0 1 := Classical.byContradiction (fun t => c9093 h t _x2 h0 _x25)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c10052 h _x26 _x25 t h1)
  have h4 : ¬ p 2 6 := fun t => c602 h _x7 h2 _x8 t _x21 _x22
  have h5 : p 1 6 := Classical.byContradiction (fun t => c8976 h t _x25 h0 h4)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c8931 h _x25 t h1 _x26 h4)
  exact c662 h _x7 h3 h5 _x8 h6 _x22
theorem c10101 (_x6 : p 0 6) (_x9 : p 1 3) (_x1 : p 0 1) (_x25 : p 4 7) (_x7 : p 0 7) (_x21 : p 3 6) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c1298 h _x7 _x1 _x9 _x21 t _x25
  have h1 : ¬ p 2 6 := fun t => c602 h _x7 _x1 _x8 t _x21 _x22
  have h2 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h3 : ¬ p 2 7 := fun t => c604 h _x6 _x1 _x8 t _x22 _x21
  have h4 : ¬ p 1 4 := fun t => c1362 h _x7 _x6 _x21 _x9 t _x25
  exact c8995 h h0 h3 h2 h4 h1
theorem c10102 (_x1 : p 0 1) (_x21 : p 3 6) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 0 7 := Classical.byContradiction (fun t => c10099 h t _x21 _x26 _x3 _x8 _x22)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c10100 h t h1 _x21 _x26 h0 _x8 _x22)
  have h3 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h4 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h5 : ¬ p 2 6 := fun t => c602 h h1 _x1 _x8 t _x21 _x22
  have h6 : p 1 3 := Classical.byContradiction (fun t => c9088 h h4 t h5 h3 _x26)
  have h7 : ¬ p 4 6 := fun t => c1298 h h1 _x1 h6 _x21 t h2
  have h8 : ¬ p 0 6 := fun t => c10101 h t h6 _x1 h2 h1 _x21 _x8 _x22
  have h9 : p 1 4 := Classical.byContradiction (fun t => c9041 h _x26 h0 h3 h8 t)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c9045 h h4 _x26 t h0 h8)
  have h11 : ¬ p 0 5 := fun t => c1290 h h1 t h10 h6 h9 h2
  have h12 : ¬ p 1 6 := fun t => c1330 h h1 _x3 _x21 t h9 h2
  exact c9320 h h7 h0 h11 h12 h3
theorem c10103 (_x21 : p 3 6) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : p 0 7 := Classical.byContradiction (fun t => c10099 h t _x21 _x26 _x3 _x8 _x22)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c10100 h t h3 _x21 _x26 h0 _x8 _x22)
  have h5 : ¬ p 0 1 := fun t => c10102 h t _x21 _x26 _x3 _x8 _x22
  have h6 : p 4 6 := Classical.byContradiction (fun t => c9098 h t h5 h1 h0 _x26)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c9325 h h2 h1 h5 t h0)
  have h8 : ¬ p 0 5 := fun t => c2014 h h3 t h7 _x21 h6 h4
  have h9 : p 1 3 := Classical.byContradiction (fun t => c9020 h h2 h8 h1 t h0)
  have h10 : ¬ p 2 7 := fun t => c2304 h h9 _x8 t h4 h6 _x21
  have h11 : ¬ p 1 6 := fun t => c1322 h h3 _x3 h9 t h6 h4
  exact c9016 h h5 h10 _x26 h0 h11
theorem c10105 (_x25 : p 4 7) (_x12 : ¬ p 1 6) (_x6 : p 0 6) (_x1 : p 0 1) (_x18 : p 2 7) (_x5 : p 0 5) (_x21 : ¬ p 3 6) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c490 h _x5 _x1 _x8 _x18 _x22 t
  have h1 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : p 2 6 := Classical.byContradiction (fun t => c9322 h h2 _x12 h1 h0 t)
  have h4 : ¬ p 4 5 := fun t => c802 h _x5 _x1 _x8 _x18 _x25 t
  have h5 : ¬ p 4 6 := fun t => c916 h _x6 _x1 _x8 _x18 _x25 t
  have h6 : p 1 7 := Classical.byContradiction (fun t => c9355 h t h4 h2 _x12 _x21)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c9389 h t _x12 h1 h5 h0)
  exact c622 h _x6 _x1 h6 _x22 h7 h3
theorem c10106 (_x1 : p 0 1) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 3 6 := fun t => c10103 h t _x26 _x3 _x8 _x22
  have h2 : p 2 7 := Classical.byContradiction (fun t => c8982 h h0 t _x26 h1)
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : p 0 5 := Classical.byContradiction (fun t => c9046 h _x26 h0 t h1 h3)
  have h5 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h6 : ¬ p 3 5 := fun t => c490 h h4 _x1 _x8 h2 _x22 t
  have h7 : p 0 6 := Classical.byContradiction (fun t => c9045 h h0 _x26 h6 h3 t)
  have h8 : ¬ p 1 6 := fun t => c660 h h7 _x3 _x22 h2 _x8 t
  have h9 : p 2 6 := Classical.byContradiction (fun t => c9322 h h0 h8 h5 h6 t)
  have h10 : ¬ p 1 3 := fun t => c608 h h7 _x1 t _x22 h2 h9
  have h11 : ¬ p 4 7 := fun t => c10105 h t h8 h7 _x1 h2 h4 h1 _x8 _x22
  exact c8921 h h11 h10 h8 h0 _x26
theorem c10107 (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : ¬ p 3 6 := fun t => c10103 h t _x26 _x3 _x8 _x22
  have h4 : p 0 5 := Classical.byContradiction (fun t => c9046 h _x26 h2 t h3 h0)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c8982 h h2 t _x26 h3)
  have h6 : ¬ p 0 1 := fun t => c10106 h t _x26 _x3 _x8 _x22
  have h7 : p 0 4 := Classical.byContradiction (fun t => c1089 h t h6 h1 _x26 h3 h2)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c9093 h h6 h0 h1 t)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c395 h h0 h6 h1 _x26 h3 t)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c9325 h h2 h1 h6 t h0)
  exact c1738 h h4 h7 h8 h5 h9 h10
theorem c10108 (_x1 : ¬ p 0 1) (_x21 : ¬ p 3 6) (_x3 : p 0 3) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c10107 h t _x3 _x8 _x22)
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : p 4 7 := Classical.byContradiction (fun t => c9093 h _x1 h1 h2 t)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c9325 h h3 h2 _x1 t h1)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c9227 h _x1 h3 h1 t _x21)
  have h7 : ¬ p 2 7 := fun t => c2370 h h6 _x8 t _x22 h5 h0
  have h8 : ¬ p 1 4 := fun t => c2536 h h6 t h4 _x22 h5 h0
  have h9 : p 1 3 := Classical.byContradiction (fun t => c8991 h h7 h3 t h2)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c9066 h h7 _x1 t h8)
  have h11 : p 2 6 := Classical.byContradiction (fun t => c151 h h1 _x1 h8 h3 _x21 t)
  exact c448 h h10 _x3 h9 _x8 h11 h0
theorem c10109 (_x23 : p 4 5) (_x25 : p 4 7) (_x9 : p 1 3) (_x21 : ¬ p 3 6) (_x26 : p 5 6) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : ¬ p 1 6 := fun t => c2514 h t _x9 _x22 _x25 _x23 _x26
  have h3 : ¬ p 2 5 := fun t => c2192 h _x9 _x8 t _x23 _x25 _x22
  exact c9194 h h3 _x21 h1 h0 h2
theorem c10110 (_x25 : p 4 7) (_x18 : ¬ p 2 7) (_x21 : ¬ p 3 6) (_x3 : p 0 3) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h2 : p 1 3 := Classical.byContradiction (fun t => c8991 h _x18 h0 t h1)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c10108 h t _x21 _x3 _x8 _x22)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c10107 h t _x3 _x8 _x22)
  have h5 : ¬ p 4 5 := fun t => c10109 h t _x25 h2 _x21 h4 _x8 _x22
  have h6 : p 2 6 := Classical.byContradiction (fun t => c8986 h _x21 _x18 t h0 h5)
  have h7 : ¬ p 4 6 := fun t => c2296 h h2 _x8 h6 t _x25 _x22
  have h8 : ¬ p 3 5 := fun t => c372 h _x3 h3 _x8 h6 h4 t
  exact c8984 h h8 _x18 _x21 h7
theorem c10111 (_x18 : ¬ p 2 7) (_x21 : ¬ p 3 6) (_x3 : p 0 3) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c10108 h t _x21 _x3 _x8 _x22)
  have h1 : p 5 6 := Classical.byContradiction (fun t => c10107 h t _x3 _x8 _x22)
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h4 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h5 : p 1 3 := Classical.byContradiction (fun t => c8991 h _x18 h4 t h3)
  have h6 : ¬ p 4 7 := fun t => c10110 h t _x18 _x21 _x3 _x8 _x22
  have h7 : p 0 6 := Classical.byContradiction (fun t => c1773 h t h2 _x18 h6 h4 _x21)
  have h8 : ¬ p 2 5 := fun t => c446 h h7 _x3 h5 _x8 t h1
  have h9 : p 2 6 := Classical.byContradiction (fun t => c8938 h _x21 h6 h8 h4 t)
  have h10 : ¬ p 0 5 := fun t => c448 h t _x3 h5 _x8 h9 h1
  have h11 : ¬ p 3 5 := fun t => c372 h _x3 h0 _x8 h9 h1 t
  exact c1673 h h10 h2 _x18 h6 h4 h11
theorem c10112 (_x25 : ¬ p 4 7) (_x21 : ¬ p 3 6) (_x3 : p 0 3) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c10111 h t _x21 _x3 _x8 _x22)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c10108 h t _x21 _x3 _x8 _x22)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c10107 h t _x3 _x8 _x22)
  have h3 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h4 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h5 : p 1 6 := Classical.byContradiction (fun t => c9314 h t _x21 h3 _x25 h4)
  have h6 : ¬ p 3 5 := fun t => c2370 h h5 _x8 h0 _x22 t h2
  have h7 : ¬ p 2 6 := fun t => c612 h _x3 h1 h5 t h0 _x22
  exact c8936 h _x21 h6 _x25 h7
theorem c10113 (_x20 : ¬ p 3 5) (_x17 : ¬ p 2 6) (_x21 : ¬ p 3 6) (_x3 : p 0 3) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c10112 h t _x21 _x3 _x8 _x22)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c10111 h t _x21 _x3 _x8 _x22)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c10108 h t _x21 _x3 _x8 _x22)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c10107 h t _x3 _x8 _x22)
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h6 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h7 : p 0 7 := Classical.byContradiction (fun t => c9049 h h6 h4 _x20 t)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c9395 h _x20 _x21 _x17 h5 t)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c9322 h h6 t h5 _x20 _x17)
  have h10 : ¬ p 0 5 := fun t => c1038 h h7 t h3 h9 _x8 h1
  have h11 : ¬ p 2 5 := fun t => c998 h h7 h2 h9 h3 t h1
  have h12 : ¬ p 0 6 := fun t => c1340 h t _x3 _x22 h0 h8 h9
  exact c9299 h h6 h11 _x21 h10 h12
theorem c10114 (_x17 : ¬ p 2 6) (_x21 : ¬ p 3 6) (_x3 : p 0 3) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c10111 h t _x21 _x3 _x8 _x22)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c10108 h t _x21 _x3 _x8 _x22)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c10107 h t _x3 _x8 _x22)
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h5 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h6 : p 3 5 := Classical.byContradiction (fun t => c10113 h t _x17 _x21 _x3 _x8 _x22)
  have h7 : ¬ p 0 5 := fun t => c490 h t h1 _x8 h0 _x22 h6
  have h8 : ¬ p 1 6 := fun t => c2370 h t _x8 h0 _x22 h6 h2
  have h9 : p 1 3 := Classical.byContradiction (fun t => c9020 h h5 h7 h4 t h3)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c9194 h t _x21 h5 h4 h8)
  have h11 : p 0 7 := Classical.byContradiction (fun t => c8939 h h8 h3 h4 _x17 t)
  exact c498 h h11 h1 h9 h6 h10 h0
theorem c10115 (_x21 : ¬ p 3 6) (_x3 : p 0 3) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c10107 h t _x3 _x8 _x22)
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : p 0 1 := Classical.byContradiction (fun t => c10108 h t _x21 _x3 _x8 _x22)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c10111 h t _x21 _x3 _x8 _x22)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c10114 h t _x21 _x3 _x8 _x22)
  have h7 : ¬ p 1 6 := fun t => c612 h _x3 h4 t h6 h5 _x22
  have h8 : ¬ p 0 5 := fun t => c1866 h t _x3 _x22 h5 h6 h0
  have h9 : ¬ p 3 5 := fun t => c372 h _x3 h4 _x8 h6 h0 t
  have h10 : p 2 5 := Classical.byContradiction (fun t => c9194 h t _x21 h3 h2 h7)
  have h11 : p 4 6 := Classical.byContradiction (fun t => c9320 h t h1 h8 h7 h2)
  have h12 : p 0 4 := Classical.byContradiction (fun t => c1155 h h8 t h3 _x21 h7 h2)
  have h13 : p 0 7 := Classical.byContradiction (fun t => c9049 h h3 h1 h9 t)
  exact c1934 h h13 h12 h11 h0 h10 h5
theorem c10116 (_x1 : p 0 1) (_x17 : p 2 6) (_x3 : p 0 3) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c10115 h t _x3 _x8 _x22)
  have h1 : p 5 6 := Classical.byContradiction (fun t => c10107 h t _x3 _x8 _x22)
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : ¬ p 0 7 := fun t => c602 h t _x1 _x8 _x17 h0 _x22
  have h5 : ¬ p 3 5 := fun t => c372 h _x3 _x1 _x8 _x17 h1 t
  exact c9049 h h3 h2 h5 h4
theorem c10117 (_x17 : p 2 6) (_x18 : p 2 7) (_x3 : p 0 3) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c10115 h t _x3 _x8 _x22)
  have h1 : p 5 6 := Classical.byContradiction (fun t => c10107 h t _x3 _x8 _x22)
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h4 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h5 : ¬ p 0 1 := fun t => c10116 h t _x17 _x3 _x8 _x22
  have h6 : p 4 7 := Classical.byContradiction (fun t => c9093 h h5 h2 h3 t)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c9325 h h4 h3 h5 t h2)
  have h8 : ¬ p 1 4 := fun t => c2292 h t _x8 _x17 h0 _x22 h6
  have h9 : ¬ p 0 7 := fun t => c1854 h t _x3 h7 h1 _x17 _x18
  exact c9043 h h2 h9 h3 h8
theorem c10118 (_x1 : ¬ p 0 1) (_x18 : p 2 7) (_x3 : p 0 3) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c10117 h t _x18 _x3 _x8 _x22
  have h1 : p 3 6 := Classical.byContradiction (fun t => c10115 h t _x3 _x8 _x22)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c10107 h t _x3 _x8 _x22)
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h5 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h6 : p 4 7 := Classical.byContradiction (fun t => c9093 h _x1 h3 h4 t)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c9325 h h5 h4 _x1 t h3)
  have h8 : ¬ p 1 6 := fun t => c2370 h t _x8 _x18 _x22 h7 h2
  have h9 : p 0 7 := Classical.byContradiction (fun t => c8939 h h8 h3 h4 h0 t)
  have h10 : ¬ p 2 5 := fun t => c1862 h h9 _x3 h1 h2 t _x18
  have h11 : ¬ p 4 6 := fun t => c1974 h h9 _x3 h7 h2 t h6
  have h12 : ¬ p 4 5 := fun t => c1982 h h9 _x3 h1 h2 t h6
  exact c715 h h3 _x1 h8 h11 h12 h10
theorem c10119 (_x20 : p 3 5) (_x18 : p 2 7) (_x3 : p 0 3) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c10115 h t _x3 _x8 _x22)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c10118 h t _x18 _x3 _x8 _x22)
  have h2 : ¬ p 0 6 := fun t => c604 h t h1 _x8 _x18 _x22 h0
  have h3 : ¬ p 2 6 := fun t => c10117 h t _x18 _x3 _x8 _x22
  have h4 : p 5 6 := Classical.byContradiction (fun t => c10107 h t _x3 _x8 _x22)
  have h5 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h6 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h7 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h8 : ¬ p 0 5 := fun t => c490 h t h1 _x8 _x18 _x22 _x20
  have h9 : ¬ p 1 6 := fun t => c2370 h t _x8 _x18 _x22 _x20 h4
  have h10 : p 1 3 := Classical.byContradiction (fun t => c9020 h h7 h8 h6 t h5)
  have h11 : p 4 6 := Classical.byContradiction (fun t => c9320 h t h5 h8 h9 h6)
  have h12 : p 4 7 := Classical.byContradiction (fun t => c9258 h h8 t h2 h3)
  exact c2304 h h10 _x8 _x18 h12 h11 h0
theorem c10120 (_x18 : p 2 7) (_x3 : p 0 3) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c10115 h t _x3 _x8 _x22)
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : ¬ p 2 6 := fun t => c10117 h t _x18 _x3 _x8 _x22
  have h5 : ¬ p 3 5 := fun t => c10119 h t _x18 _x3 _x8 _x22
  have h6 : p 0 7 := Classical.byContradiction (fun t => c9049 h h3 h1 h5 t)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c9322 h h3 t h2 h5 h4)
  exact c654 h h6 _x3 h0 h7 _x8 _x18
theorem c10121 (_x20 : ¬ p 3 5) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x3 : p 0 3) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : p 1 7 := Classical.byContradiction (fun t => c9102 h _x18 _x20 h2 t h1)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c9007 h _x20 t h2 h0 _x18)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c8987 h _x20 _x18 _x17 h2 t)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c9322 h h2 t h1 _x20 _x17)
  exact c1338 h h4 _x3 _x22 h3 h6 h5
theorem c10122 (_x4 : p 0 4) (_x24 : p 4 6) (_x12 : p 1 6) (_x20 : p 3 5) (_x26 : p 5 6) (_x3 : p 0 3) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h2 : ¬ p 1 4 := fun t => c1132 h _x4 _x3 _x20 _x26 _x12 t
  have h3 : ¬ p 0 7 := fun t => c2006 h t _x4 _x24 _x26 _x20 _x22
  exact c9043 h h0 h3 h1 h2
theorem c10123 (_x24 : p 4 6) (_x12 : p 1 6) (_x20 : p 3 5) (_x18 : ¬ p 2 7) (_x26 : p 5 6) (_x3 : p 0 3) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h2 : ¬ p 0 4 := fun t => c10122 h t _x24 _x12 _x20 _x26 _x3 _x22
  have h3 : p 1 4 := Classical.byContradiction (fun t => c9128 h h2 _x18 h0 t h1)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c9304 h h2 _x18 h1 t)
  exact c1080 h _x3 h4 h3 _x24 _x26 _x20
theorem c10124 (_x12 : p 1 6) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c10120 h t _x3 _x8 _x22
  have h1 : p 3 5 := Classical.byContradiction (fun t => c10121 h t _x17 h0 _x3 _x22)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c10115 h t _x3 _x8 _x22)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c10107 h t _x3 _x8 _x22)
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h6 : ¬ p 4 6 := fun t => c10123 h t _x12 h1 h0 h3 _x3 _x22
  have h7 : p 1 4 := Classical.byContradiction (fun t => c8995 h h6 h0 h5 t _x17)
  have h8 : ¬ p 4 7 := fun t => c2536 h _x12 h7 t _x22 h1 h3
  have h9 : ¬ p 0 4 := fun t => c1132 h t _x3 h1 h3 _x12 h7
  have h10 : p 0 1 := Classical.byContradiction (fun t => c9093 h t h4 h5 h8)
  have h11 : p 0 5 := Classical.byContradiction (fun t => c8944 h t h6 _x17 h8 h4)
  have h12 : ¬ p 2 5 := fun t => c368 h _x3 h10 _x8 t h3 h2
  have h13 : ¬ p 0 7 := fun t => c1382 h t h10 _x12 h3 h1 _x22
  have h14 : ¬ p 1 7 := fun t => c1410 h h11 _x3 _x22 t _x12 h3
  exact c9198 h h9 h12 h5 h14 h13
theorem c10125 (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c10120 h t _x3 _x8 _x22
  have h1 : p 5 6 := Classical.byContradiction (fun t => c10107 h t _x3 _x8 _x22)
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h4 : p 3 5 := Classical.byContradiction (fun t => c10121 h t _x17 h0 _x3 _x22)
  have h5 : ¬ p 1 6 := fun t => c10124 h t _x17 _x3 _x8 _x22
  have h6 : p 4 6 := Classical.byContradiction (fun t => c9099 h t h0 h5 h3)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c8939 h h5 h2 h3 _x17 t)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c8976 h h5 t h3 _x17)
  exact c1974 h h7 _x3 h4 h1 h6 h8
theorem c10126 (_x3 : p 0 3) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : p 5 6 := Classical.byContradiction (fun t => c10107 h t _x3 _x8 _x22)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c10115 h t _x3 _x8 _x22)
  have h5 : ¬ p 2 7 := fun t => c10120 h t _x3 _x8 _x22
  have h6 : p 1 3 := Classical.byContradiction (fun t => c8991 h h5 h1 t h0)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c10125 h t _x3 _x8 _x22)
  have h8 : ¬ p 0 5 := fun t => c448 h t _x3 h6 _x8 h7 h3
  have h9 : ¬ p 0 1 := fun t => c10116 h t h7 _x3 _x8 _x22
  have h10 : p 1 4 := Classical.byContradiction (fun t => c9066 h h5 h9 h8 t)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c9093 h h9 h2 h0 t)
  exact c2292 h h10 _x8 h7 h4 _x22 h11
theorem c10127 (_x25 : p 4 7) (_x26 : p 5 6) (_x18 : ¬ p 2 7) (_x2 : ¬ p 0 2) (_x17 : p 2 6) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h2 : p 4 5 := Classical.byContradiction (fun t => c9008 h t _x2 h1 h0 _x18)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c8990 h t h0 h1 _x18)
  have h4 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h5 : p 1 3 := Classical.byContradiction (fun t => c8991 h _x18 h0 t h4)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c10109 h h2 _x25 h5 t _x26 _x8 _x22)
  have h7 : ¬ p 4 6 := fun t => c2296 h h5 _x8 _x17 t _x25 _x22
  have h8 : ¬ p 1 7 := fun t => c2510 h t h5 h6 _x26 h2 _x25
  have h9 : ¬ p 0 6 := fun t => c2020 h t h3 h2 _x25 _x22 h6
  have h10 : ¬ p 1 4 := fun t => c2292 h t _x8 _x17 h6 _x22 _x25
  exact c951 h h9 _x2 _x18 h8 h10 h7
theorem c10128 (_x26 : p 5 6) (_x18 : ¬ p 2 7) (_x2 : ¬ p 0 2) (_x17 : p 2 6) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : p 0 5 := Classical.byContradiction (fun t => c8990 h t h1 h0 _x18)
  have h3 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h4 : p 1 3 := Classical.byContradiction (fun t => c8991 h _x18 h1 t h3)
  have h5 : ¬ p 4 7 := fun t => c10127 h t _x26 _x18 _x2 _x17 _x8 _x22
  have h6 : p 0 1 := Classical.byContradiction (fun t => c9303 h h5 t h3 h0 h1)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c9162 h t h5 h1 h0 _x2)
  have h8 : p 3 5 := Classical.byContradiction (fun t => c9052 h _x2 h0 t h5)
  have h9 : ¬ p 2 3 := fun t => c376 h h2 h6 h4 t _x17 _x26
  have h10 : ¬ p 0 7 := fun t => c486 h t h6 _x8 h7 h8 _x22
  have h11 : ¬ p 3 6 := fun t => c382 h h2 h6 h4 t _x17 h7
  have h12 : ¬ p 0 6 := fun t => c378 h t h6 h4 h8 h7 _x17
  exact c9294 h h9 h11 h12 h5 h10
theorem c10129 (_x25 : ¬ p 4 7) (_x18 : ¬ p 2 7) (_x2 : ¬ p 0 2) (_x17 : p 2 6) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h1 : ¬ p 5 6 := fun t => c10128 h t _x18 _x2 _x17 _x8 _x22
  have h2 : p 3 6 := Classical.byContradiction (fun t => c9010 h h1 _x18 _x2 t h0)
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : p 0 5 := Classical.byContradiction (fun t => c8990 h t h3 h0 _x18)
  have h5 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h6 : p 0 1 := Classical.byContradiction (fun t => c9303 h _x25 t h5 h0 h3)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c9052 h _x2 h0 t _x25)
  exact c370 h h4 h6 _x8 _x17 h2 h7
theorem c10130 (_x18 : ¬ p 2 7) (_x2 : ¬ p 0 2) (_x17 : p 2 6) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h1 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : p 1 3 := Classical.byContradiction (fun t => c8991 h _x18 h2 t h1)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c8990 h t h2 h0 _x18)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c9008 h t _x2 h0 h2 _x18)
  have h6 : ¬ p 5 6 := fun t => c10128 h t _x18 _x2 _x17 _x8 _x22
  have h7 : p 4 7 := Classical.byContradiction (fun t => c10129 h t _x18 _x2 _x17 _x8 _x22)
  have h8 : ¬ p 4 6 := fun t => c2296 h h3 _x8 _x17 t h7 _x22
  have h9 : ¬ p 0 1 := fun t => c1186 h h4 t h3 _x22 h7 h5
  exact c1091 h h0 h9 h1 h6 h8 h2
theorem c10131 (_x1 : ¬ p 0 1) (_x5 : p 0 5) (_x25 : p 4 7) (_x2 : ¬ p 0 2) (_x17 : p 2 6) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c10130 h t _x2 _x17 _x8 _x22)
  have h1 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h2 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : p 3 5 := Classical.byContradiction (fun t => c9325 h h3 h2 _x1 t _x2)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c9191 h t h3 h2 h1 _x1)
  have h6 : ¬ p 0 6 := fun t => c1876 h t _x5 h4 _x22 h0 _x17
  have h7 : ¬ p 1 4 := fun t => c2188 h t _x8 h5 h4 _x22 _x25
  have h8 : p 5 6 := Classical.byContradiction (fun t => c1117 h h6 h1 h3 h7 h2 t)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c9043 h _x2 t h2 h7)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c10023 h _x1 h4 _x2 h8 h0 t h6 _x22)
  exact c1870 h h9 _x5 h5 _x17 h10 _x22
theorem c10132 (_x5 : p 0 5) (_x25 : p 4 7) (_x2 : ¬ p 0 2) (_x17 : p 2 6) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c10130 h t _x2 _x17 _x8 _x22)
  have h1 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h2 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : p 0 1 := Classical.byContradiction (fun t => c10131 h t _x5 _x25 _x2 _x17 _x8 _x22)
  have h5 : ¬ p 3 5 := fun t => c490 h _x5 h4 _x8 h0 _x22 t
  have h6 : ¬ p 4 5 := fun t => c802 h _x5 h4 _x8 h0 _x25 t
  have h7 : p 0 7 := Classical.byContradiction (fun t => c9049 h h3 _x2 h5 t)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c9396 h h5 _x2 t h2 h1)
  have h9 : ¬ p 4 6 := fun t => c914 h h7 h4 _x8 _x17 t _x25
  have h10 : ¬ p 3 6 := fun t => c602 h h7 h4 _x8 _x17 t _x22
  have h11 : ¬ p 2 5 := fun t => c906 h h7 _x5 t _x8 h8 _x25
  exact c1543 h h1 _x2 h11 h6 h9 h10
theorem c10133 (_x21 : ¬ p 3 6) (_x24 : ¬ p 4 6) (_x5 : ¬ p 0 5) (_x18 : p 2 7) (_x2 : ¬ p 0 2) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h1 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : p 1 6 := Classical.byContradiction (fun t => c1123 h _x5 h1 h2 _x24 t h0)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c9046 h t h2 _x5 _x21 _x2)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c9234 h _x24 _x21 t _x2 _x5)
  exact c2370 h h3 _x8 _x18 _x22 h5 h4
theorem c10134 (_x25 : p 4 7) (_x2 : ¬ p 0 2) (_x17 : p 2 6) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c10130 h t _x2 _x17 _x8 _x22)
  have h1 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h2 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : ¬ p 0 5 := fun t => c10132 h t _x25 _x2 _x17 _x8 _x22
  have h5 : p 1 3 := Classical.byContradiction (fun t => c9020 h h3 h4 h2 t _x2)
  have h6 : ¬ p 4 6 := fun t => c2296 h h5 _x8 _x17 t _x25 _x22
  have h7 : p 1 6 := Classical.byContradiction (fun t => c1123 h h4 h1 h3 h6 t h2)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c10133 h t h6 h4 h0 _x2 _x8 _x22)
  have h9 : ¬ p 1 4 := fun t => c2292 h t _x8 _x17 h8 _x22 _x25
  have h10 : p 1 7 := Classical.byContradiction (fun t => c9044 h t _x2 h4 h9)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c9396 h t _x2 h9 h2 h1)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c79 h h1 _x2 t h2 h9 h3)
  exact c2416 h h10 h7 _x17 h12 h11 _x22
theorem c10135 (_x2 : ¬ p 0 2) (_x17 : p 2 6) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h1 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : p 2 7 := Classical.byContradiction (fun t => c10130 h t _x2 _x17 _x8 _x22)
  have h4 : ¬ p 4 7 := fun t => c10134 h t _x2 _x17 _x8 _x22
  have h5 : p 0 1 := Classical.byContradiction (fun t => c9303 h h4 t h1 h0 h2)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c9162 h t h4 h2 h0 _x2)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c9052 h _x2 h0 t h4)
  have h8 : ¬ p 0 7 := fun t => c486 h t h5 _x8 h6 h7 _x22
  have h9 : ¬ p 0 5 := fun t => c490 h t h5 _x8 h3 _x22 h7
  have h10 : p 1 4 := Classical.byContradiction (fun t => c9043 h _x2 h8 h1 t)
  have h11 : p 1 3 := Classical.byContradiction (fun t => c9020 h h2 h9 h1 t _x2)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c1243 h h9 h0 h2 h4 t h1)
  have h13 : ¬ p 4 5 := fun t => c2200 h h10 _x8 h3 _x22 h7 t
  have h14 : ¬ p 0 6 := fun t => c608 h t h5 h11 _x22 h3 _x17
  have h15 : ¬ p 1 6 := fun t => c2416 h h12 t _x17 h6 h7 _x22
  exact c1503 h h8 h14 h15 h1 h13 h4
theorem c10136 (_x5 : ¬ p 0 5) (_x25 : ¬ p 4 7) (_x2 : p 0 2) (_x17 : p 2 6) (_x3 : ¬ p 0 3) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h2 : p 0 1 := Classical.byContradiction (fun t => c9303 h _x25 t h1 _x3 h0)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c1243 h _x5 _x3 h0 _x25 t h1)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c9069 h _x5 t _x3 _x25)
  have h5 : ¬ p 3 6 := fun t => c624 h _x2 h2 h3 _x22 t _x17
  have h6 : ¬ p 0 6 := fun t => c622 h t h2 h3 _x22 h4 _x17
  exact c9260 h _x5 h5 h6 h0 _x25
theorem c10137 (_x13 : p 1 7) (_x5 : p 0 5) (_x1 : p 0 1) (_x25 : ¬ p 4 7) (_x18 : p 2 7) (_x2 : p 0 2) (_x17 : p 2 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : ¬ p 3 6 := fun t => c624 h _x2 _x1 _x13 _x22 t _x17
  have h3 : ¬ p 5 6 := fun t => c1004 h _x5 _x1 _x13 _x18 _x17 t
  have h4 : p 1 6 := Classical.byContradiction (fun t => c9314 h t h2 h0 _x25 h1)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c9039 h t h3 h2 _x25)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c10052 h h3 _x25 t h1)
  exact c632 h h6 _x2 h5 _x22 _x13 h4
theorem c10138 (_x6 : p 0 6) (_x25 : ¬ p 4 7) (_x18 : p 2 7) (_x17 : p 2 6) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h2 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h3 : p 0 1 := Classical.byContradiction (fun t => c9303 h _x25 t h2 h1 h0)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c10135 h t _x17 _x8 _x22)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c10136 h t _x25 h4 _x17 h1 _x22)
  have h6 : ¬ p 3 5 := fun t => c490 h h5 h3 _x8 _x18 _x22 t
  have h7 : ¬ p 1 7 := fun t => c10137 h t h5 h3 _x25 _x18 h4 _x17 _x22
  have h8 : p 0 4 := Classical.byContradiction (fun t => c1247 h t h1 h6 h2 h7 _x25)
  have h9 : ¬ p 3 6 := fun t => c604 h _x6 h3 _x8 _x18 _x22 t
  have h10 : ¬ p 1 3 := fun t => c608 h _x6 h3 t _x22 _x18 _x17
  have h11 : p 1 6 := Classical.byContradiction (fun t => c9314 h t h9 h2 _x25 h0)
  have h12 : p 4 6 := Classical.byContradiction (fun t => c2541 h h7 h2 h6 h9 t _x25)
  have h13 : p 2 5 := Classical.byContradiction (fun t => c9189 h h7 h10 t h0)
  exact c778 h h5 h8 h12 h11 _x8 h13
theorem c10139 (_x25 : ¬ p 4 7) (_x18 : p 2 7) (_x17 : p 2 6) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c10135 h t _x17 _x8 _x22)
  have h1 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h2 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : p 0 1 := Classical.byContradiction (fun t => c9303 h _x25 t h2 h1 h3)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c10136 h t _x25 h0 _x17 h1 _x22)
  have h6 : ¬ p 3 5 := fun t => c490 h h5 h4 _x8 _x18 _x22 t
  have h7 : ¬ p 1 7 := fun t => c10137 h t h5 h4 _x25 _x18 h0 _x17 _x22
  have h8 : p 2 3 := Classical.byContradiction (fun t => c9386 h h7 t _x25 h2 h6)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c1247 h t h1 h6 h2 h7 _x25)
  have h10 : ¬ p 0 6 := fun t => c10138 h t _x25 _x18 _x17 _x8 _x22
  have h11 : p 5 6 := Classical.byContradiction (fun t => c10052 h t _x25 h10 h3)
  have h12 : p 4 6 := Classical.byContradiction (fun t => c9267 h t h1 h10 h6 _x25)
  have h13 : ¬ p 0 7 := fun t => c7460 h h11 h2 _x8 h3 h5 t _x25 h8 _x18
  have h14 : ¬ p 2 5 := fun t => c680 h h9 h4 _x8 t h11 h12
  exact c9187 h h3 h13 h1 h14
theorem c10140 (_x1 : p 0 1) (_x13 : ¬ p 1 7) (_x5 : p 0 5) (_x18 : p 2 7) (_x17 : p 2 6) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c10139 h t _x18 _x17 _x8 _x22)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c10135 h t _x17 _x8 _x22)
  have h2 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h3 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h4 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h5 : ¬ p 3 5 := fun t => c490 h _x5 _x1 _x8 _x18 _x22 t
  have h6 : ¬ p 4 5 := fun t => c802 h _x5 _x1 _x8 _x18 h0 t
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1241 h t h2 h4 h6 h3 _x13)
  have h8 : ¬ p 4 6 := fun t => c914 h h7 _x1 _x8 _x17 t h0
  have h9 : ¬ p 3 6 := fun t => c602 h h7 _x1 _x8 _x17 t _x22
  have h10 : p 1 6 := Classical.byContradiction (fun t => c9356 h h5 _x13 h8 t h4)
  have h11 : p 1 3 := Classical.byContradiction (fun t => c8916 h t _x13 h9 h8 h6)
  exact c634 h h7 h1 _x17 h10 h11 _x22
theorem c10141 (_x13 : ¬ p 1 7) (_x5 : p 0 5) (_x18 : p 2 7) (_x17 : p 2 6) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c10139 h t _x18 _x17 _x8 _x22)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c10135 h t _x17 _x8 _x22)
  have h2 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h3 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h4 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h5 : ¬ p 0 1 := fun t => c10140 h t _x13 _x5 _x18 _x17 _x8 _x22
  have h6 : p 2 5 := Classical.byContradiction (fun t => c9191 h t h4 h3 h2 h5)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c9334 h t h5 h2 h4 _x13)
  have h8 : ¬ p 1 3 := fun t => c2192 h t _x8 h6 h7 h0 _x22
  have h9 : ¬ p 0 6 := fun t => c1948 h t _x5 h7 h0 _x18 _x17
  have h10 : ¬ p 3 6 := fun t => c2620 h _x17 h6 h7 h0 _x22 t
  have h11 : ¬ p 2 3 := fun t => c1642 h _x5 h1 t _x22 h0 h7
  have h12 : p 0 7 := Classical.byContradiction (fun t => c8928 h h10 h8 h3 t h9)
  have h13 : p 1 4 := Classical.byContradiction (fun t => c9224 h h11 h5 h10 t h9)
  exact c910 h h12 _x5 h7 h13 _x8 _x18
theorem c10142 (_x7 : p 0 7) (_x1 : ¬ p 0 1) (_x23 : ¬ p 4 5) (_x5 : p 0 5) (_x25 : p 4 7) (_x17 : p 2 6) (_x3 : ¬ p 0 3) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : p 2 5 := Classical.byContradiction (fun t => c9191 h t h1 h0 _x3 _x1)
  have h3 : ¬ p 3 6 := fun t => c1870 h _x7 _x5 h2 _x17 t _x22
  have h4 : ¬ p 4 6 := fun t => c1942 h _x7 _x5 h2 _x17 t _x25
  exact c1087 h _x3 _x1 h0 _x23 h4 h3
theorem c10143 (_x1 : ¬ p 0 1) (_x5 : p 0 5) (_x18 : p 2 7) (_x17 : p 2 6) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c10139 h t _x18 _x17 _x8 _x22)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c10135 h t _x17 _x8 _x22)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c10141 h t _x5 _x18 _x17 _x8 _x22)
  have h3 : ¬ p 4 5 := fun t => c850 h _x5 h1 _x8 h2 h0 t
  have h4 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h5 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h6 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h7 : ¬ p 0 7 := fun t => c10142 h t _x1 h3 _x5 h0 _x17 h4 _x22
  have h8 : p 1 4 := Classical.byContradiction (fun t => c9310 h h6 h7 h4 t h5)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c8913 h _x1 t h3 h6 h7)
  have h10 : ¬ p 3 6 := fun t => c2292 h h8 _x8 _x17 t _x22 h0
  have h11 : ¬ p 4 6 := fun t => c2322 h h8 h9 _x22 _x18 _x17 t
  exact c1087 h h4 _x1 h5 h3 h11 h10
theorem c10144 (_x5 : p 0 5) (_x18 : p 2 7) (_x17 : p 2 6) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c10139 h t _x18 _x17 _x8 _x22)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c10135 h t _x17 _x8 _x22)
  have h2 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h3 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h4 : p 1 7 := Classical.byContradiction (fun t => c10141 h t _x5 _x18 _x17 _x8 _x22)
  have h5 : ¬ p 4 5 := fun t => c850 h _x5 h1 _x8 h4 h0 t
  have h6 : p 0 1 := Classical.byContradiction (fun t => c10143 h t _x5 _x18 _x17 _x8 _x22)
  have h7 : ¬ p 3 6 := fun t => c624 h h1 h6 h4 _x22 t _x17
  have h8 : ¬ p 4 6 := fun t => c936 h h1 h6 h4 h0 t _x17
  have h9 : ¬ p 5 6 := fun t => c1004 h _x5 h6 h4 _x18 _x17 t
  have h10 : ¬ p 1 3 := fun t => c5619 h h0 _x22 t h9 h1
  have h11 : p 0 6 := Classical.byContradiction (fun t => c1109 h t h2 h10 h3 h5 h8)
  have h12 : p 2 3 := Classical.byContradiction (fun t => c9087 h t h10 h9 h3 h8)
  have h13 : ¬ p 1 6 := fun t => c632 h h11 h1 h12 _x22 h4 t
  exact c10105 h h0 h13 h11 h6 _x18 _x5 h7 _x8 _x22
theorem c10145 (_x24 : ¬ p 4 6) (_x23 : ¬ p 4 5) (_x21 : ¬ p 3 6) (_x5 : ¬ p 0 5) (_x25 : p 4 7) (_x2 : p 0 2) (_x17 : p 2 6) (_x3 : ¬ p 0 3) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : p 1 6 := Classical.byContradiction (fun t => c1123 h _x5 _x3 h1 _x24 t h0)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c1137 h _x5 _x3 _x21 _x24 t h0)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c9237 h _x21 t _x23 _x3 _x24)
  exact c946 h h4 _x2 _x17 h2 h3 _x25
theorem c10146 (_x24 : p 4 6) (_x21 : ¬ p 3 6) (_x1 : p 0 1) (_x25 : p 4 7) (_x18 : p 2 7) (_x2 : p 0 2) (_x17 : p 2 6) (_x3 : ¬ p 0 3) (_x8 : p 1 2) (_x11 : ¬ p 1 5) : False := by
  have h0 : ¬ p 1 6 := fun t => c928 h _x2 _x1 t _x24 _x25 _x18
  have h1 : ¬ p 0 7 := fun t => c914 h t _x1 _x8 _x17 _x24 _x25
  exact c9316 h _x21 _x3 h1 h0 _x11
theorem c10147 (_x21 : ¬ p 3 6) (_x1 : p 0 1) (_x18 : p 2 7) (_x17 : p 2 6) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 5 := fun t => c10144 h t _x18 _x17 _x8 _x22
  have h1 : p 4 7 := Classical.byContradiction (fun t => c10139 h t _x18 _x17 _x8 _x22)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c10135 h t _x17 _x8 _x22)
  have h3 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h4 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h5 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h6 : ¬ p 4 6 := fun t => c10146 h t _x21 _x1 h1 _x18 h2 _x17 h3 _x8 h4
  have h7 : p 1 6 := Classical.byContradiction (fun t => c1123 h h0 h3 h5 h6 t h4)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c1137 h h0 h3 _x21 h6 t h4)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c9027 h t h6 h0 _x21 h3)
  have h10 : p 4 5 := Classical.byContradiction (fun t => c10145 h h6 t _x21 h0 h1 h2 _x17 h3 _x22)
  have h11 : ¬ p 0 4 := fun t => c924 h t _x1 h7 _x17 _x18 h1
  have h12 : ¬ p 5 6 := fun t => c2442 h h7 _x8 _x18 h1 h10 t
  have h13 : ¬ p 0 7 := fun t => c810 h t _x1 h8 h10 h9 _x18
  have h14 : ¬ p 1 7 := fun t => c2488 h t h7 _x17 h9 h10 h1
  exact c1477 h h13 h11 h6 h12 h4 h14
theorem c10148 (_x1 : p 0 1) (_x18 : p 2 7) (_x17 : p 2 6) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c10139 h t _x18 _x17 _x8 _x22)
  have h1 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h2 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : p 3 6 := Classical.byContradiction (fun t => c10147 h t _x1 _x18 _x17 _x8 _x22)
  have h5 : ¬ p 1 4 := fun t => c2292 h t _x8 _x17 h4 _x22 h0
  have h6 : ¬ p 0 7 := fun t => c602 h t _x1 _x8 _x17 h4 _x22
  exact c9310 h h3 h6 h1 h5 h2
theorem c10149 (_x21 : p 3 6) (_x18 : p 2 7) (_x17 : p 2 6) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 5 := fun t => c10144 h t _x18 _x17 _x8 _x22
  have h1 : p 4 7 := Classical.byContradiction (fun t => c10139 h t _x18 _x17 _x8 _x22)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c10135 h t _x17 _x8 _x22)
  have h3 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h4 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h5 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h6 : ¬ p 1 4 := fun t => c2292 h t _x8 _x17 _x21 _x22 h1
  have h7 : p 2 3 := Classical.byContradiction (fun t => c9426 h h0 t h4 h6 h3)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c9310 h h5 t h3 h6 h4)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c9365 h h0 t h5 h3 h6)
  have h10 : ¬ p 4 6 := fun t => c2282 h h9 _x8 h7 _x21 t h1
  have h11 : ¬ p 1 6 := fun t => c630 h h8 h2 h7 _x21 t h9
  exact c1123 h h0 h3 h5 h10 h11 h4
theorem c10150 (_x10 : ¬ p 1 4) (_x21 : ¬ p 3 6) (_x5 : ¬ p 0 5) (_x25 : p 4 7) (_x2 : p 0 2) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h1 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : p 1 7 := Classical.byContradiction (fun t => c9365 h _x5 t h2 h0 _x10)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c1167 h t _x5 h1 _x10 h2 _x21)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c1137 h _x5 h0 _x21 t _x10 h1)
  exact c940 h h4 _x2 _x8 h3 _x25 h5
theorem c10151 (_x7 : p 0 7) (_x18 : p 2 7) (_x17 : p 2 6) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h1 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : ¬ p 0 1 := fun t => c10148 h t _x18 _x17 _x8 _x22
  have h4 : p 2 5 := Classical.byContradiction (fun t => c9191 h t h2 h1 h0 h3)
  have h5 : p 4 7 := Classical.byContradiction (fun t => c10139 h t _x18 _x17 _x8 _x22)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c10135 h t _x17 _x8 _x22)
  have h7 : ¬ p 0 5 := fun t => c10144 h t _x18 _x17 _x8 _x22
  have h8 : ¬ p 3 6 := fun t => c10149 h t _x18 _x17 _x8 _x22
  have h9 : p 1 4 := Classical.byContradiction (fun t => c10150 h t h8 h7 h5 h6 _x8 _x22)
  have h10 : ¬ p 3 5 := fun t => c2188 h h9 _x8 h4 t _x22 h5
  have h11 : ¬ p 0 6 := fun t => c978 h _x7 t _x17 _x8 h9 h5
  have h12 : ¬ p 1 6 := fun t => c946 h _x7 h6 _x17 t h9 h5
  have h13 : p 1 7 := Classical.byContradiction (fun t => c9276 h t h8 h10 h11 h3)
  have h14 : p 4 6 := Classical.byContradiction (fun t => c1081 h h11 h3 h1 h10 h2 t)
  have h15 : ¬ p 5 6 := fun t => c7939 h h4 h9 h14 h5 _x18 h10 h0 t _x8 h11
  have h16 : p 0 4 := Classical.byContradiction (fun t => c1153 h h11 t h2 h10 h1 h12)
  exact c8015 h _x7 h7 h16 h14 _x22 h15 h13 h12 h0 _x17
theorem c10152 (_x18 : p 2 7) (_x17 : p 2 6) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c10135 h t _x17 _x8 _x22)
  have h1 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h2 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : p 4 7 := Classical.byContradiction (fun t => c10139 h t _x18 _x17 _x8 _x22)
  have h5 : ¬ p 0 5 := fun t => c10144 h t _x18 _x17 _x8 _x22
  have h6 : ¬ p 0 1 := fun t => c10148 h t _x18 _x17 _x8 _x22
  have h7 : p 2 5 := Classical.byContradiction (fun t => c9191 h t h3 h2 h1 h6)
  have h8 : ¬ p 3 6 := fun t => c10149 h t _x18 _x17 _x8 _x22
  have h9 : p 1 4 := Classical.byContradiction (fun t => c10150 h t h8 h5 h4 h0 _x8 _x22)
  have h10 : ¬ p 3 5 := fun t => c2188 h h9 _x8 h7 t _x22 h4
  have h11 : ¬ p 0 7 := fun t => c10151 h t _x18 _x17 _x8 _x22
  have h12 : p 1 6 := Classical.byContradiction (fun t => c9316 h h8 h1 h11 t h2)
  have h13 : ¬ p 2 3 := fun t => c2340 h h12 h9 h4 _x22 t _x17
  have h14 : ¬ p 0 6 := fun t => c956 h t h0 _x18 h4 h9 h12
  have h15 : ¬ p 5 6 := fun t => c2464 h h12 h9 h4 _x18 h7 t
  have h16 : p 0 4 := Classical.byContradiction (fun t => c9061 h t h13 h10 h11)
  have h17 : p 1 3 := Classical.byContradiction (fun t => c9562 h _x17 h16 h14 t h0 h8 h3 h5 h12)
  exact c5619 h h4 _x22 h17 h15 h0
theorem c10153 (_x25 : p 4 7) (_x17 : p 2 6) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h2 : ¬ p 2 7 := fun t => c10152 h t _x17 _x8 _x22
  have h3 : p 1 3 := Classical.byContradiction (fun t => c8991 h h2 h0 t h1)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c10135 h t _x17 _x8 _x22)
  have h5 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h6 : p 5 6 := Classical.byContradiction (fun t => c5619 h _x25 _x22 h3 t h4)
  have h7 : ¬ p 0 4 := fun t => c292 h t h4 _x8 h3 _x22 _x25
  have h8 : p 0 1 := Classical.byContradiction (fun t => c9304 h h7 h2 h1 t)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c9132 h h7 h2 t h5)
  exact c380 h h4 h8 h3 h9 h6 _x17
theorem c10154 (_x26 : p 5 6) (_x17 : p 2 6) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h2 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h3 : ¬ p 4 7 := fun t => c10153 h t _x17 _x8 _x22
  have h4 : p 0 1 := Classical.byContradiction (fun t => c9303 h h3 t h2 h1 h0)
  have h5 : ¬ p 2 7 := fun t => c10152 h t _x17 _x8 _x22
  have h6 : p 0 5 := Classical.byContradiction (fun t => c8990 h t h0 h1 h5)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c8991 h h5 h0 t h2)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c10135 h t _x17 _x8 _x22)
  have h9 : ¬ p 3 6 := fun t => c412 h h6 h8 _x8 h7 t _x26
  have h10 : ¬ p 2 3 := fun t => c376 h h6 h4 h7 t _x17 _x26
  have h11 : ¬ p 3 5 := fun t => c380 h h8 h4 h7 t _x26 _x17
  have h12 : p 4 6 := Classical.byContradiction (fun t => c8984 h h11 h5 h9 t)
  have h13 : p 1 4 := Classical.byContradiction (fun t => c8989 h h5 h0 h10 h2 t)
  exact c724 h h6 h8 _x8 h13 h12 _x26
theorem c10155 (_x17 : p 2 6) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h1 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : ¬ p 2 7 := fun t => c10152 h t _x17 _x8 _x22
  have h4 : p 1 3 := Classical.byContradiction (fun t => c8991 h h3 h2 t h1)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c8990 h t h2 h0 h3)
  have h6 : ¬ p 4 7 := fun t => c10153 h t _x17 _x8 _x22
  have h7 : p 0 1 := Classical.byContradiction (fun t => c9303 h h6 t h1 h0 h2)
  have h8 : ¬ p 5 6 := fun t => c10154 h t _x17 _x8 _x22
  have h9 : p 3 6 := Classical.byContradiction (fun t => c8982 h h2 h3 h8 t)
  have h10 : ¬ p 2 5 := fun t => c382 h h5 h7 h4 h9 _x17 t
  have h11 : ¬ p 3 5 := fun t => c370 h h5 h7 _x8 _x17 h9 t
  have h12 : ¬ p 0 7 := fun t => c602 h t h7 _x8 _x17 h9 _x22
  exact c9209 h h10 h0 h11 h6 h12
theorem c10156 (_x20 : ¬ p 3 5) (_x21 : p 3 6) (_x1 : p 0 1) (_x18 : ¬ p 2 7) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c10155 h t _x8 _x22
  have h1 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h2 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : p 1 7 := Classical.byContradiction (fun t => c9102 h _x18 _x20 h3 t h2)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c9132 h t _x18 _x20 h1)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c8987 h _x20 _x18 h0 h3 t)
  exact c1316 h h5 _x1 h4 _x22 _x21 h6
theorem c10157 (_x24 : p 4 6) (_x26 : ¬ p 5 6) (_x1 : p 0 1) (_x18 : ¬ p 2 7) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : p 3 6 := Classical.byContradiction (fun t => c8982 h h0 _x18 _x26 t)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c10156 h t h1 _x1 _x18 _x8 _x22)
  have h3 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h4 : p 0 5 := Classical.byContradiction (fun t => c8990 h t h0 h3 _x18)
  have h5 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h6 : p 1 3 := Classical.byContradiction (fun t => c8991 h _x18 h0 t h5)
  have h7 : ¬ p 2 6 := fun t => c10155 h t _x8 _x22
  have h8 : ¬ p 4 5 := fun t => c1066 h h4 _x1 h6 h1 _x24 t
  have h9 : ¬ p 1 4 := fun t => c1078 h h4 _x1 t _x24 h1 h2
  have h10 : p 0 2 := Classical.byContradiction (fun t => c9008 h h8 t h3 h0 _x18)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c2465 h h5 h9 t _x18 h7 _x26)
  exact c5619 h h11 _x22 h6 _x26 h10
theorem c10158 (_x26 : ¬ p 5 6) (_x1 : p 0 1) (_x18 : ¬ p 2 7) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : p 0 5 := Classical.byContradiction (fun t => c8990 h t h1 h0 _x18)
  have h3 : ¬ p 2 6 := fun t => c10155 h t _x8 _x22
  have h4 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h5 : p 3 6 := Classical.byContradiction (fun t => c8982 h h1 _x18 _x26 t)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c10156 h t h5 _x1 _x18 _x8 _x22)
  have h7 : ¬ p 4 6 := fun t => c10157 h t _x26 _x1 _x18 _x8 _x22
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1781 h t h0 h1 h7 h3 _x18)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c8996 h h7 _x26 _x18 t h4)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c8980 h t _x26 h7 h1 _x18)
  exact c600 h h8 h2 h6 h10 _x8 h9
theorem c10159 (_x21 : p 3 6) (_x20 : p 3 5) (_x1 : p 0 1) (_x18 : ¬ p 2 7) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c10158 h t _x1 _x18 _x8 _x22)
  have h1 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : p 0 5 := Classical.byContradiction (fun t => c8990 h t h2 h1 _x18)
  have h4 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h5 : p 1 3 := Classical.byContradiction (fun t => c8991 h _x18 h2 t h4)
  have h6 : ¬ p 2 6 := fun t => c10155 h t _x8 _x22
  have h7 : ¬ p 1 7 := fun t => c1388 h h3 _x1 t _x22 _x21 h0
  have h8 : ¬ p 0 2 := fun t => c412 h h3 t _x8 h5 _x21 h0
  have h9 : ¬ p 2 3 := fun t => c364 h h3 _x1 _x8 t _x21 h0
  have h10 : p 1 4 := Classical.byContradiction (fun t => c319 h h1 h8 _x18 h7 t h2)
  have h11 : p 4 5 := Classical.byContradiction (fun t => c2279 h h7 h4 t h2 h9 _x18)
  have h12 : ¬ p 4 6 := fun t => c1078 h h3 _x1 h10 t _x21 _x20
  have h13 : ¬ p 0 7 := fun t => c1194 h t _x1 h10 h11 _x20 _x22
  exact c1781 h h13 h1 h2 h12 h6 _x18
theorem c10160 (_x20 : p 3 5) (_x1 : p 0 1) (_x18 : ¬ p 2 7) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c10158 h t _x1 _x18 _x8 _x22)
  have h1 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : p 0 5 := Classical.byContradiction (fun t => c8990 h t h2 h1 _x18)
  have h4 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h5 : p 1 3 := Classical.byContradiction (fun t => c8991 h _x18 h2 t h4)
  have h6 : ¬ p 2 6 := fun t => c10155 h t _x8 _x22
  have h7 : ¬ p 3 6 := fun t => c10159 h t _x20 _x1 _x18 _x8 _x22
  have h8 : p 4 5 := Classical.byContradiction (fun t => c8986 h h7 _x18 h6 h2 t)
  have h9 : ¬ p 4 7 := fun t => c1186 h h3 _x1 h5 _x22 t h8
  have h10 : p 1 6 := Classical.byContradiction (fun t => c8976 h t h9 h4 h6)
  have h11 : p 0 7 := Classical.byContradiction (fun t => c9217 h h7 h1 h6 t h9)
  exact c1382 h h11 _x1 h10 h0 _x20 _x22
theorem c10161 (_x1 : p 0 1) (_x18 : ¬ p 2 7) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : p 0 5 := Classical.byContradiction (fun t => c8990 h t h1 h0 _x18)
  have h3 : ¬ p 2 6 := fun t => c10155 h t _x8 _x22
  have h4 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h5 : p 5 6 := Classical.byContradiction (fun t => c10158 h t _x1 _x18 _x8 _x22)
  have h6 : ¬ p 3 5 := fun t => c10160 h t _x1 _x18 _x8 _x22
  have h7 : p 1 7 := Classical.byContradiction (fun t => c9102 h _x18 h6 h1 t h4)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c9132 h t _x18 h6 h0)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c9322 h h1 t h4 h6 h3)
  have h10 : ¬ p 3 6 := fun t => c10156 h h6 t _x1 _x18 _x8 _x22
  have h11 : ¬ p 4 7 := fun t => c1482 h h2 h8 t h7 h9 h5
  exact c8936 h h10 h6 h11 h3
theorem c10162 (_x18 : ¬ p 2 7) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h1 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : p 0 5 := Classical.byContradiction (fun t => c8990 h t h2 h0 _x18)
  have h4 : ¬ p 0 1 := fun t => c10161 h t _x18 _x8 _x22
  have h5 : p 4 7 := Classical.byContradiction (fun t => c9303 h t h4 h1 h0 h2)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c9304 h t _x18 h1 h4)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c9191 h t h2 h1 h0 h4)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c9367 h h2 t _x18 h0 h4)
  exact c898 h h3 h6 h5 h8 _x8 h7
end A5.SixCert
