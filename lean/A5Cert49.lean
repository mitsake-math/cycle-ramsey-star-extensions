import A5Cert48
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c10163 (_x6 : ¬ p 0 6) (_x1 : ¬ p 0 1) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h1 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : p 2 5 := Classical.byContradiction (fun t => c9191 h t h2 h1 h0 _x1)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c9303 h t _x1 h1 h0 h2)
  have h5 : ¬ p 2 6 := fun t => c10155 h t _x8 _x22
  have h6 : p 4 5 := Classical.byContradiction (fun t => c8975 h t _x1 h1 h5 _x6)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c9104 h t h2 _x6 _x1 h5)
  exact c2192 h h7 _x8 h3 h6 h4 _x22
theorem c10164 (_x5 : p 0 5) (_x1 : ¬ p 0 1) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c10162 h t _x8 _x22)
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h3 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h4 : p 4 7 := Classical.byContradiction (fun t => c9303 h t _x1 h3 h2 h1)
  have h5 : ¬ p 2 6 := fun t => c10155 h t _x8 _x22
  have h6 : p 1 6 := Classical.byContradiction (fun t => c9342 h h1 t h2 h5 _x1)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c10163 h t _x1 _x8 _x22)
  have h8 : ¬ p 0 4 := fun t => c972 h h7 t h4 h0 _x8 h6
  have h9 : p 2 5 := Classical.byContradiction (fun t => c9191 h t h1 h3 h2 _x1)
  have h10 : ¬ p 3 6 := fun t => c1872 h h7 _x5 h9 h0 _x22 t
  have h11 : ¬ p 4 6 := fun t => c1944 h h7 _x5 h9 h0 h4 t
  have h12 : p 1 4 := Classical.byContradiction (fun t => c9343 h _x1 h2 h10 t h5)
  have h13 : p 3 5 := Classical.byContradiction (fun t => c1083 h h8 _x1 h3 t h10 h11)
  have h14 : p 4 5 := Classical.byContradiction (fun t => c1087 h h2 _x1 h3 t h11 h10)
  exact c2200 h h12 _x8 h0 _x22 h13 h14
theorem c10165 (_x1 : ¬ p 0 1) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c10162 h t _x8 _x22)
  have h1 : ¬ p 2 6 := fun t => c10155 h t _x8 _x22
  have h2 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h3 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h4 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h5 : p 4 7 := Classical.byContradiction (fun t => c9303 h t _x1 h3 h2 h4)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c9342 h h4 t h2 h1 _x1)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c9191 h t h4 h3 h2 _x1)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c10163 h t _x1 _x8 _x22)
  have h9 : ¬ p 0 4 := fun t => c972 h h8 t h5 h0 _x8 h6
  have h10 : ¬ p 0 5 := fun t => c10164 h t _x1 _x8 _x22
  have h11 : p 5 6 := Classical.byContradiction (fun t => c8962 h _x1 t h1 h3 h9)
  have h12 : ¬ p 1 4 := fun t => c2464 h h6 t h5 h0 h7 h11
  have h13 : p 2 3 := Classical.byContradiction (fun t => c9426 h h10 t h3 h12 h2)
  have h14 : p 0 7 := Classical.byContradiction (fun t => c9310 h h4 t h2 h12 h3)
  exact c662 h h14 h8 h6 _x8 h13 _x22
theorem c10166 (_x6 : p 0 6) (_x16 : p 2 5) (_x25 : p 4 7) (_x5 : ¬ p 0 5) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h2 : ¬ p 2 6 := fun t => c10155 h t _x8 _x22
  have h3 : p 5 6 := Classical.byContradiction (fun t => c9068 h h0 t h2 _x5 h1)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c10165 h t _x8 _x22)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c10162 h t _x8 _x22)
  have h6 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h7 : ¬ p 3 6 := fun t => c604 h _x6 h4 _x8 h5 _x22 t
  have h8 : ¬ p 4 6 := fun t => c916 h _x6 h4 _x8 h5 _x25 t
  have h9 : ¬ p 0 4 := fun t => c1936 h _x6 t _x25 h5 _x16 h3
  have h10 : p 3 5 := Classical.byContradiction (fun t => c9400 h h9 h7 _x5 t h2)
  have h11 : p 1 6 := Classical.byContradiction (fun t => c1123 h _x5 h1 h0 h8 t h6)
  exact c2370 h h11 _x8 h5 _x22 h10 h3
theorem c10167 (_x16 : p 2 5) (_x25 : p 4 7) (_x5 : ¬ p 0 5) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c10155 h t _x8 _x22
  have h1 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : ¬ p 0 6 := fun t => c10166 h t _x16 _x25 _x5 _x8 _x22
  have h4 : p 3 5 := Classical.byContradiction (fun t => c9289 h h2 _x5 h0 h3 t)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c9428 h _x5 t h1 h3 h0)
  exact c2188 h h5 _x8 _x16 h4 _x22 _x25
theorem c10168 (_x25 : p 4 7) (_x5 : ¬ p 0 5) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c10165 h t _x8 _x22)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c10162 h t _x8 _x22)
  have h2 : ¬ p 2 6 := fun t => c10155 h t _x8 _x22
  have h3 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h4 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h5 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h6 : ¬ p 2 5 := fun t => c10167 h t _x25 _x5 _x8 _x22
  have h7 : p 4 6 := Classical.byContradiction (fun t => c1579 h _x5 h3 h5 t h2 h6)
  have h8 : ¬ p 0 6 := fun t => c916 h t h0 _x8 h1 _x25 h7
  have h9 : p 3 5 := Classical.byContradiction (fun t => c9289 h h5 _x5 h2 h8 t)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c9428 h _x5 t h4 h8 h2)
  have h11 : p 4 5 := Classical.byContradiction (fun t => c1577 h h8 h3 h5 t h6 h2)
  exact c2200 h h10 _x8 h1 _x22 h9 h11
theorem c10169 (_x5 : ¬ p 0 5) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c10165 h t _x8 _x22)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c10162 h t _x8 _x22)
  have h2 : ¬ p 2 6 := fun t => c10155 h t _x8 _x22
  have h3 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h4 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h5 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h6 : p 5 6 := Classical.byContradiction (fun t => c9068 h h5 t h2 _x5 h3)
  have h7 : ¬ p 4 7 := fun t => c10168 h t _x5 _x8 _x22
  have h8 : p 1 6 := Classical.byContradiction (fun t => c8976 h t h7 h4 h2)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c1243 h _x5 h3 h5 h7 t h4)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c9258 h _x5 h7 t h2)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c9069 h _x5 t h3 h7)
  have h12 : ¬ p 3 5 := fun t => c2370 h h8 _x8 h1 _x22 t h6
  have h13 : ¬ p 2 5 := fun t => c1002 h h10 h0 h9 h1 t h6
  have h14 : ¬ p 0 7 := fun t => c662 h t h10 h8 _x8 h11 _x22
  exact c9209 h h13 h3 h12 h7 h14
theorem c10170 (_x25 : ¬ p 4 7) (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c10155 h t _x8 _x22
  have h1 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : p 0 1 := Classical.byContradiction (fun t => c10165 h t _x8 _x22)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c10162 h t _x8 _x22)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c10169 h t _x8 _x22)
  have h6 : ¬ p 3 5 := fun t => c490 h h5 h3 _x8 h4 _x22 t
  have h7 : p 1 6 := Classical.byContradiction (fun t => c9322 h h2 t h1 h6 h0)
  have h8 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h9 : p 0 2 := Classical.byContradiction (fun t => c9052 h t h8 h6 _x25)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c8936 h t h6 _x25 h0)
  exact c616 h h9 h3 h7 h10 _x22 h4
theorem c10171 (_x8 : p 1 2) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : ¬ p 0 3 := fun t => c10126 h t _x8 _x22
  have h3 : ¬ p 2 6 := fun t => c10155 h t _x8 _x22
  have h4 : p 2 7 := Classical.byContradiction (fun t => c10162 h t _x8 _x22)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c10165 h t _x8 _x22)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c10169 h t _x8 _x22)
  have h7 : ¬ p 3 5 := fun t => c490 h h6 h5 _x8 h4 _x22 t
  have h8 : p 1 6 := Classical.byContradiction (fun t => c9322 h h1 t h0 h7 h3)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c10170 h t _x8 _x22)
  have h10 : ¬ p 4 5 := fun t => c802 h h6 h5 _x8 h4 h9 t
  have h11 : p 0 6 := Classical.byContradiction (fun t => c9113 h h7 h10 t h3 h2)
  have h12 : ¬ p 3 6 := fun t => c604 h h11 h5 _x8 h4 _x22 t
  have h13 : ¬ p 4 6 := fun t => c916 h h11 h5 _x8 h4 h9 t
  have h14 : ¬ p 0 4 := fun t => c972 h h11 t h9 h4 _x8 h8
  have h15 : p 1 4 := Classical.byContradiction (fun t => c9395 h h7 h12 h3 h0 t)
  have h16 : p 2 5 := Classical.byContradiction (fun t => c1583 h h14 h2 h7 t h3 h13)
  have h17 : p 5 6 := Classical.byContradiction (fun t => c9135 h h14 t h3 h7 h2)
  exact c2464 h h8 h15 h9 h4 h16 h17
theorem c10172 (_x1 : p 0 1) (_x18 : p 2 7) (_x12 : p 1 6) (_x24 : p 4 6) (_x20 : ¬ p 3 5) (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : p 1 7 := Classical.byContradiction (fun t => c9076 h h1 _x20 h0 t)
  have h3 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h4 : ¬ p 0 3 := fun t => c1312 h t _x1 _x12 _x24 _x25 _x22
  have h5 : ¬ p 0 2 := fun t => c928 h t _x1 _x12 _x24 _x25 _x18
  have h6 : p 0 5 := Classical.byContradiction (fun t => c9324 h t h3 h4 h0 h1)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c59 h h4 h5 h0 h3 t h1)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c9049 h h1 h5 _x20 t)
  exact c1490 h h8 h6 h7 _x24 _x12 h2
theorem c10173 (_x18 : p 2 7) (_x12 : p 1 6) (_x24 : p 4 6) (_x20 : ¬ p 3 5) (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : p 1 7 := Classical.byContradiction (fun t => c9076 h h1 _x20 h0 t)
  have h3 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h4 : ¬ p 0 1 := fun t => c10172 h t _x18 _x12 _x24 _x20 _x25 _x22
  have h5 : p 0 2 := Classical.byContradiction (fun t => c9325 h h1 h3 h4 _x20 t)
  have h6 : ¬ p 0 3 := fun t => c5541 h t h5
  have h7 : ¬ p 0 4 := fun t => c954 h t h5 _x18 h2 _x12 _x24
  exact c9321 h h7 h0 _x20 h3 h6
theorem c10174 (_x20 : ¬ p 3 5) (_x17 : ¬ p 2 6) (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h1 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : p 4 6 := Classical.byContradiction (fun t => c2081 h h1 h0 _x17 t h2 _x20)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c9322 h h2 t h1 _x20 _x17)
  have h5 : ¬ p 2 7 := fun t => c10173 h t h4 h3 _x20 _x25 _x22
  have h6 : p 1 3 := Classical.byContradiction (fun t => c8991 h h5 h2 t h1)
  have h7 : ¬ p 0 3 := fun t => c10121 h _x20 _x17 h5 t _x22
  have h8 : p 0 4 := Classical.byContradiction (fun t => c9132 h t h5 _x20 h7)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c9265 h h5 h7 _x17 t _x20)
  exact c1356 h h9 h8 _x25 _x22 h6 h4
theorem c10175 (_x24 : p 4 6) (_x12 : p 1 6) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h2 : p 1 3 := Classical.byContradiction (fun t => c8991 h _x18 h0 t h1)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c10174 h t _x17 _x25 _x22)
  have h4 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h5 : ¬ p 0 6 := fun t => c2016 h t _x5 h3 _x22 _x25 _x24
  have h6 : ¬ p 0 4 := fun t => c1162 h _x5 t _x24 _x12 h2 h3
  have h7 : p 0 1 := Classical.byContradiction (fun t => c8973 h t _x18 _x17 h1 h5)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c773 h h5 h6 t h1 h4 _x17)
  exact c1186 h _x5 h7 h2 _x22 _x25 h8
theorem c10176 (_x24 : ¬ p 4 6) (_x3 : ¬ p 0 3) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h2 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h3 : p 0 5 := Classical.byContradiction (fun t => c9324 h t h2 _x3 h1 h0)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c8991 h _x18 h0 t h2)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c10174 h t _x17 _x25 _x22)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1781 h t _x3 h0 _x24 _x17 _x18)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c8995 h _x24 _x18 h2 t _x17)
  exact c1290 h h6 h3 h5 h4 h7 _x25
theorem c10177 (_x3 : ¬ p 0 3) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c10174 h t _x17 _x25 _x22)
  have h1 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h2 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : p 0 5 := Classical.byContradiction (fun t => c9324 h t h2 _x3 h1 h3)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c10176 h t _x3 _x18 _x17 _x25 _x22)
  have h6 : ¬ p 0 6 := fun t => c2016 h t h4 h0 _x22 _x25 h5
  have h7 : ¬ p 1 6 := fun t => c10175 h h5 t h4 _x18 _x17 _x25 _x22
  exact c9283 h h3 h7 h6 _x3 h1
theorem c10178 (_x12 : ¬ p 1 6) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c10177 h t _x18 _x17 _x25 _x22)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h4 : p 1 3 := Classical.byContradiction (fun t => c8991 h _x18 h2 t h3)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c10174 h t _x17 _x25 _x22)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c9099 h t _x18 _x12 h3)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c8939 h _x12 h1 h3 _x17 t)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c9013 h _x18 h1 h3 t _x12)
  have h9 : ¬ p 5 6 := fun t => c1974 h h7 h0 h5 t h6 _x25
  have h10 : ¬ p 0 5 := fun t => c2016 h h8 t h5 _x22 _x25 h6
  have h11 : ¬ p 0 1 := fun t => c1300 h h8 t h4 _x22 _x25 h6
  have h12 : ¬ p 1 4 := fun t => c1366 h h7 h8 h6 t h4 _x22
  exact c8960 h h9 h10 h11 _x17 h12
theorem c10179 (_x24 : p 4 6) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c10178 h t _x18 _x17 _x25 _x22)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c10177 h t _x18 _x17 _x25 _x22)
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h4 : p 1 3 := Classical.byContradiction (fun t => c8991 h _x18 h2 t h3)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c10174 h t _x17 _x25 _x22)
  have h6 : ¬ p 0 7 := fun t => c1322 h t h1 h4 h0 _x24 _x25
  have h7 : ¬ p 5 6 := fun t => c10123 h _x24 h0 h5 _x18 t h1 _x22
  have h8 : ¬ p 0 1 := fun t => c1312 h h1 t h0 _x24 _x25 _x22
  exact c989 h h6 h8 h3 h7 _x17 _x18
theorem c10180 (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c10174 h t _x17 _x25 _x22)
  have h1 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h2 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : p 0 3 := Classical.byContradiction (fun t => c10177 h t _x18 _x17 _x25 _x22)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c10178 h t _x18 _x17 _x25 _x22)
  have h6 : ¬ p 4 6 := fun t => c10179 h t _x18 _x17 _x25 _x22
  have h7 : p 1 4 := Classical.byContradiction (fun t => c8995 h h6 _x18 h2 t _x17)
  have h8 : ¬ p 5 6 := fun t => c2536 h h5 h7 _x25 _x22 h0 t
  have h9 : ¬ p 0 6 := fun t => c1340 h t h4 _x22 _x25 h7 h5
  have h10 : p 3 6 := Classical.byContradiction (fun t => c9075 h t h8 h1 h3 h2)
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1053 h t h9 h8 h2 h1 _x18)
  have h12 : p 0 4 := Classical.byContradiction (fun t => c9063 h h8 _x18 t h9)
  exact c1342 h h11 h12 h7 h5 h10 _x22
theorem c10181 (_x26 : ¬ p 5 6) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x12 : p 1 6) (_x2 : ¬ p 0 2) (_x18 : p 2 7) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h1 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : p 3 6 := Classical.byContradiction (fun t => c9075 h t _x26 h0 h2 h1)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c2043 h h1 h0 t h2 _x24 _x26)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c9098 h _x24 t h1 _x2 _x26)
  exact c614 h _x7 h5 _x12 h3 h4 _x18
theorem c10182 (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x12 : p 1 6) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 2 7 := Classical.byContradiction (fun t => c10180 h t _x17 _x25 _x22)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c10174 h t _x17 _x25 _x22)
  have h3 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h4 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h5 : p 5 6 := Classical.byContradiction (fun t => c10181 h t _x7 _x24 _x12 h0 h1 _x22)
  have h6 : ¬ p 1 7 := fun t => c1398 h _x7 _x3 h2 h5 _x12 t
  have h7 : ¬ p 0 1 := fun t => c1382 h _x7 t _x12 h5 h2 _x22
  have h8 : p 4 5 := Classical.byContradiction (fun t => c8957 h h3 _x24 h6 _x17 t)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c139 h h0 h7 t h4 _x24 _x17)
  exact c2514 h _x12 h9 _x22 _x25 h8 h5
theorem c10183 (_x7 : ¬ p 0 7) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h2 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h3 : p 1 4 := Classical.byContradiction (fun t => c9043 h h0 _x7 h2 t)
  have h4 : ¬ p 0 6 := fun t => c8843 h _x3 _x25 h3 _x7 t h2 _x17 _x22
  exact c8947 h h1 _x7 h2 h4 _x17
theorem c10184 (_x12 : p 1 6) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c10183 h t _x3 _x17 _x25 _x22)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c10174 h t _x17 _x25 _x22)
  have h2 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : p 4 6 := Classical.byContradiction (fun t => c10182 h h0 t _x12 _x3 _x17 _x25 _x22)
  have h5 : ¬ p 1 3 := fun t => c1322 h h0 _x3 t _x12 h4 _x25
  have h6 : ¬ p 5 6 := fun t => c1974 h h0 _x3 h1 t h4 _x25
  exact c9088 h h3 h5 _x17 h2 h6
theorem c10185 (_x24 : p 4 6) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 6 := fun t => c10184 h t _x3 _x17 _x25 _x22
  have h1 : p 0 7 := Classical.byContradiction (fun t => c10183 h t _x3 _x17 _x25 _x22)
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : p 2 7 := Classical.byContradiction (fun t => c10180 h t _x17 _x25 _x22)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c10174 h t _x17 _x25 _x22)
  have h5 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h6 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h7 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h8 : ¬ p 5 6 := fun t => c1974 h h1 _x3 h4 t _x24 _x25
  have h9 : p 3 6 := Classical.byContradiction (fun t => c9075 h t h8 h5 h7 h6)
  have h10 : p 1 3 := Classical.byContradiction (fun t => c9088 h h7 t _x17 h6 h8)
  have h11 : ¬ p 2 5 := fun t => c2614 h h3 t h4 h9 _x24 _x25
  have h12 : ¬ p 0 1 := fun t => c1298 h h1 t h10 h9 _x24 _x25
  have h13 : p 0 4 := Classical.byContradiction (fun t => c9177 h t h8 h0 h11 h12)
  have h14 : p 1 7 := Classical.byContradiction (fun t => c8971 h t h12 _x17 h2 h8)
  exact c1352 h h1 h13 _x24 h9 h10 h14
theorem c10186 (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x24 : ¬ p 4 6) (_x2 : ¬ p 0 2) (_x18 : p 2 7) (_x20 : p 3 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h1 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2043 h h1 h0 t h2 _x24 _x26)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c9098 h _x24 t h1 _x2 _x26)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c9079 h t _x24 h0 _x26)
  exact c518 h _x5 h4 h5 _x18 h3 _x20
theorem c10187 (_x13 : p 1 7) (_x1 : p 0 1) (_x26 : p 5 6) (_x24 : ¬ p 4 6) (_x3 : p 0 3) (_x20 : p 3 5) (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h2 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h3 : ¬ p 0 6 := fun t => c1386 h t _x1 _x13 _x22 _x20 _x26
  have h4 : ¬ p 4 5 := fun t => c1220 h _x3 _x1 _x13 _x25 t _x20
  exact c725 h h3 h0 h1 h2 h4 _x24
theorem c10188 (_x1 : p 0 1) (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c10174 h t _x17 _x25 _x22)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c10180 h t _x17 _x25 _x22)
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : ¬ p 4 6 := fun t => c10185 h t _x3 _x17 _x25 _x22
  have h4 : ¬ p 1 6 := fun t => c10184 h t _x3 _x17 _x25 _x22
  have h5 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h6 : p 0 5 := Classical.byContradiction (fun t => c9320 h h3 h2 t h4 h5)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c10186 h t h6 h3 h2 h1 h0 _x22)
  have h8 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h9 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h10 : ¬ p 1 4 := fun t => c1198 h h6 _x1 t _x25 _x22 h0
  have h11 : ¬ p 1 7 := fun t => c10187 h t _x1 h7 h3 _x3 h0 _x25 _x22
  have h12 : p 4 5 := Classical.byContradiction (fun t => c8957 h h8 h3 h11 _x17 t)
  have h13 : ¬ p 2 3 := fun t => c1690 h h6 _x3 t h1 _x25 h12
  have h14 : ¬ p 0 6 := fun t => c1986 h t _x3 _x22 _x25 h12 h7
  exact c185 h h14 h2 h13 h9 h10 h4
theorem c10189 (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c10180 h t _x17 _x25 _x22)
  have h1 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : ¬ p 1 6 := fun t => c10184 h t _x3 _x17 _x25 _x22
  have h5 : ¬ p 4 6 := fun t => c10185 h t _x3 _x17 _x25 _x22
  have h6 : p 0 5 := Classical.byContradiction (fun t => c9320 h h5 h3 t h4 h1)
  have h7 : ¬ p 0 1 := fun t => c10188 h t _x3 _x17 _x25 _x22
  have h8 : p 4 5 := Classical.byContradiction (fun t => c703 h h3 h7 h1 t h5 _x17)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c167 h h3 h7 h4 h5 h2 t)
  exact c1690 h h6 _x3 h9 h0 _x25 h8
theorem c10190 (_x2 : ¬ p 0 2) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h2 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h3 : ¬ p 0 3 := fun t => c10189 h t _x17 _x25 _x22
  have h4 : p 0 5 := Classical.byContradiction (fun t => c9324 h t h2 h3 h1 h0)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c10174 h t _x17 _x25 _x22)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c131 h h3 t h1 _x17 _x24 h0)
  have h7 : ¬ p 1 4 := fun t => c1198 h h4 h6 t _x25 _x22 h5
  have h8 : p 4 5 := Classical.byContradiction (fun t => c59 h h3 _x2 h1 h2 t h0)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c203 h h3 _x2 _x17 _x24 h7 t)
  exact c1186 h h4 h6 h9 _x22 _x25 h8
theorem c10191 (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h2 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h3 : ¬ p 0 3 := fun t => c10189 h t _x17 _x25 _x22
  have h4 : p 0 5 := Classical.byContradiction (fun t => c9324 h t h2 h3 h1 h0)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c10180 h t _x17 _x25 _x22)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c10174 h t _x17 _x25 _x22)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c131 h h3 t h1 _x17 _x24 h0)
  have h8 : ¬ p 1 4 := fun t => c1198 h h4 h7 t _x25 _x22 h6
  have h9 : p 0 6 := Classical.byContradiction (fun t => c221 h t h3 h0 h8 h1 _x17)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c10190 h t _x24 _x17 _x25 _x22)
  have h11 : ¬ p 5 6 := fun t => c1842 h h9 h10 h5 _x22 h6 t
  have h12 : p 1 3 := Classical.byContradiction (fun t => c9088 h h0 t _x17 h2 h11)
  exact c5619 h _x25 _x22 h12 h11 h10
theorem c10192 (_x17 : ¬ p 2 6) (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h1 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : p 3 5 := Classical.byContradiction (fun t => c10174 h t _x17 _x25 _x22)
  have h4 : ¬ p 0 3 := fun t => c10189 h t _x17 _x25 _x22
  have h5 : p 0 5 := Classical.byContradiction (fun t => c9324 h t h1 h4 h0 h2)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c10191 h t _x17 _x25 _x22)
  have h7 : ¬ p 0 6 := fun t => c2016 h t h5 h3 _x22 _x25 h6
  have h8 : p 0 7 := Classical.byContradiction (fun t => c8947 h h0 t h1 h7 _x17)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c9283 h h2 t h7 h4 h0)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c221 h h7 h4 h2 t h0 _x17)
  have h11 : ¬ p 3 6 := fun t => c2014 h h8 h5 h3 t h6 _x25
  have h12 : ¬ p 5 6 := fun t => c2536 h h9 h10 _x25 _x22 h3 t
  exact c9075 h h11 h12 h0 h2 h1
theorem c10193 (_x20 : p 3 5) (_x10 : p 1 4) (_x24 : p 4 6) (_x3 : ¬ p 0 3) (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h2 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h3 : p 0 5 := Classical.byContradiction (fun t => c9324 h t h2 _x3 h1 h0)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c10192 h t _x25 _x22)
  have h5 : ¬ p 2 5 := fun t => c2616 h h4 t _x20 _x22 _x25 _x24
  have h6 : ¬ p 0 1 := fun t => c1198 h h3 t _x10 _x25 _x22 _x20
  exact c9191 h h5 h0 h2 _x3 h6
theorem c10194 (_x10 : p 1 4) (_x24 : p 4 6) (_x3 : ¬ p 0 3) (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h2 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h3 : p 0 5 := Classical.byContradiction (fun t => c9324 h t h2 _x3 h1 h0)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c10192 h t _x25 _x22)
  have h5 : ¬ p 3 5 := fun t => c10193 h t _x10 _x24 _x3 _x25 _x22
  have h6 : p 1 7 := Classical.byContradiction (fun t => c9076 h h0 h5 h1 t)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c9321 h t h1 h5 h2 _x3)
  have h8 : ¬ p 2 3 := fun t => c2334 h h6 _x10 _x24 h4 t _x22
  have h9 : p 0 7 := Classical.byContradiction (fun t => c9308 h h8 h1 t _x3 h2)
  have h10 : ¬ p 5 6 := fun t => c1496 h h9 h3 t _x24 _x10 h6
  have h11 : p 0 6 := Classical.byContradiction (fun t => c453 h t _x3 h8 h1 h2 h10)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c9075 h t h10 h1 h0 h2)
  exact c1344 h h11 h7 _x10 h6 _x22 h12
theorem c10195 (_x24 : p 4 6) (_x3 : ¬ p 0 3) (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h2 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h3 : p 0 5 := Classical.byContradiction (fun t => c9324 h t h2 _x3 h1 h0)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c10192 h t _x25 _x22)
  have h5 : ¬ p 1 4 := fun t => c10194 h t _x24 _x3 _x25 _x22
  have h6 : p 0 7 := Classical.byContradiction (fun t => c9310 h h0 t _x3 h5 h2)
  have h7 : ¬ p 2 5 := fun t => c1942 h h6 h3 t h4 _x24 _x25
  have h8 : p 0 1 := Classical.byContradiction (fun t => c9191 h h7 h0 h2 _x3 t)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c79 h _x3 t h7 h2 h5 h0)
  have h10 : ¬ p 1 7 := fun t => c936 h h9 h8 t _x25 _x24 h4
  have h11 : p 3 5 := Classical.byContradiction (fun t => c9076 h h0 t h1 h10)
  have h12 : p 1 3 := Classical.byContradiction (fun t => c9189 h h10 t h7 h0)
  have h13 : ¬ p 5 6 := fun t => c380 h h9 h8 h12 h11 t h4
  exact c5619 h _x25 _x22 h12 h13 h9
theorem c10196 (_x26 : ¬ p 5 6) (_x20 : p 3 5) (_x7 : p 0 7) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) (_x5 : p 0 5) (_x17 : p 2 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h1 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : p 3 6 := Classical.byContradiction (fun t => c9075 h t _x26 h0 h2 h1)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c9419 h _x24 _x26 t _x10 h0)
  exact c1874 h _x7 _x5 _x20 h3 _x17 h4
theorem c10197 (_x20 : p 3 5) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) (_x3 : ¬ p 0 3) (_x17 : p 2 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : p 0 7 := Classical.byContradiction (fun t => c9310 h h1 t _x3 _x10 h0)
  have h3 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h4 : p 0 5 := Classical.byContradiction (fun t => c9324 h t h0 _x3 h3 h1)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c10196 h t _x20 h2 _x10 _x24 h4 _x17 _x22)
  have h6 : ¬ p 2 3 := fun t => c1878 h h2 h4 h5 _x17 t _x22
  have h7 : ¬ p 0 2 := fun t => c1838 h h2 t _x17 h5 _x20 _x22
  have h8 : p 2 7 := Classical.byContradiction (fun t => c8989 h t h1 h6 h0 _x10)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c175 h _x3 h7 h3 _x10 _x24 t)
  exact c1874 h h2 h4 _x20 h9 _x17 h8
theorem c10198 (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c10195 h t _x3 _x25 _x22
  have h1 : p 2 6 := Classical.byContradiction (fun t => c10192 h t _x25 _x22)
  have h2 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h3 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h4 : ¬ p 3 5 := fun t => c10197 h t _x10 h0 _x3 h1 _x22
  have h5 : p 3 6 := Classical.byContradiction (fun t => c9327 h h2 t h3 h0 h4)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c9321 h t h2 h4 h3 _x3)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c9396 h h4 t _x10 h3 _x3)
  exact c1764 h h6 h7 h1 h5 _x22 _x25
theorem c10199 (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c10195 h t _x3 _x25 _x22
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h3 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h4 : p 0 5 := Classical.byContradiction (fun t => c9324 h t h3 _x3 h2 h1)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c10192 h t _x25 _x22)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c9327 h h2 t h3 h0 _x20)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c9321 h t h2 _x20 h3 _x3)
  have h8 : ¬ p 5 6 := fun t => c2010 h h4 h7 _x25 _x22 h6 t
  have h9 : ¬ p 0 2 := fun t => c1764 h h7 t h5 h6 _x22 _x25
  exact c9048 h h0 h8 h9 _x20 _x3
theorem c10200 (_x3 : ¬ p 0 3) (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c10192 h t _x25 _x22)
  have h1 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h2 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : p 0 5 := Classical.byContradiction (fun t => c9324 h t h2 _x3 h1 h3)
  have h5 : ¬ p 4 6 := fun t => c10195 h t _x3 _x25 _x22
  have h6 : p 1 4 := Classical.byContradiction (fun t => c10198 h t _x3 _x25 _x22)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c10199 h t _x3 _x25 _x22)
  have h8 : ¬ p 0 1 := fun t => c1198 h h4 t h6 _x25 _x22 h7
  have h9 : p 2 5 := Classical.byContradiction (fun t => c9191 h t h3 h2 _x3 h8)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c9220 h h1 h5 _x3 h8 t)
  have h11 : p 5 6 := Classical.byContradiction (fun t => c1091 h _x3 h8 h2 t h5 h3)
  have h12 : ¬ p 0 7 := fun t => c1870 h t h4 h9 h0 h10 _x22
  have h13 : ¬ p 0 4 := fun t => c2010 h h4 t _x25 _x22 h10 h11
  exact c9057 h h1 h13 h2 h12
theorem c10201 (_x4 : ¬ p 0 4) (_x21 : p 3 6) (_x20 : p 3 5) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c10200 h t _x25 _x22)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : p 2 6 := Classical.byContradiction (fun t => c10192 h t _x25 _x22)
  have h3 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h4 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h5 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h6 : p 0 7 := Classical.byContradiction (fun t => c9057 h h3 _x4 h4 t)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c727 h _x4 h1 h3 h4 t _x24)
  have h8 : ¬ p 2 7 := fun t => c1854 h h6 h0 _x20 h7 h2 t
  have h9 : ¬ p 4 5 := fun t => c1982 h h6 h0 _x21 h7 t _x25
  have h10 : p 1 3 := Classical.byContradiction (fun t => c8991 h h8 h5 t h4)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c725 h t h1 h3 h4 h9 _x24)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c9004 h _x4 h3 h1 h9 t)
  exact c1440 h h6 h11 h7 _x20 h10 h12
theorem c10202 (_x21 : p 3 6) (_x20 : p 3 5) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c10200 h t _x25 _x22)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c10192 h t _x25 _x22)
  have h2 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h3 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h4 : p 0 4 := Classical.byContradiction (fun t => c10201 h t _x21 _x20 _x24 _x25 _x22)
  have h5 : ¬ p 2 7 := fun t => c1788 h h4 h0 _x21 h1 t _x25
  have h6 : p 1 3 := Classical.byContradiction (fun t => c8991 h h5 h3 t h2)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c9099 h _x24 h5 t h2)
  have h8 : ¬ p 0 6 := fun t => c1356 h t h4 _x25 _x22 h6 h7
  have h9 : ¬ p 0 1 := fun t => c1308 h h4 t h7 _x21 _x22 _x25
  have h10 : ¬ p 1 7 := fun t => c1332 h h4 h0 _x21 h7 t _x25
  exact c9021 h _x24 h5 h8 h10 h9
theorem c10203 (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c10202 h t _x20 _x24 _x25 _x22
  have h1 : p 0 3 := Classical.byContradiction (fun t => c10200 h t _x25 _x22)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h4 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h5 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h6 : p 0 5 := Classical.byContradiction (fun t => c9323 h h3 _x24 _x6 h4 t)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c173 h _x6 h2 h3 t h5 h0)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c9231 h h5 t h3 h0 _x6)
  exact c1198 h h6 h8 h7 _x25 _x22 _x20
theorem c10204 (_x20 : p 3 5) (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c10200 h t _x25 _x22)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : p 2 6 := Classical.byContradiction (fun t => c10192 h t _x25 _x22)
  have h3 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h4 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h5 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h6 : ¬ p 3 6 := fun t => c10202 h t _x20 _x24 _x25 _x22
  have h7 : p 5 6 := Classical.byContradiction (fun t => c9075 h h6 t h3 h5 h4)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c10203 h t _x20 _x24 _x25 _x22)
  have h9 : ¬ p 4 5 := fun t => c1986 h h8 h0 _x22 _x25 t h7
  have h10 : ¬ p 0 4 := fun t => c2008 h h8 t _x25 _x22 _x20 h7
  have h11 : p 1 7 := Classical.byContradiction (fun t => c9004 h h10 h3 h1 h9 t)
  have h12 : p 2 3 := Classical.byContradiction (fun t => c2049 h h4 h3 t h6 _x24 h9)
  have h13 : p 0 7 := Classical.byContradiction (fun t => c9057 h h3 h10 h4 t)
  have h14 : p 1 6 := Classical.byContradiction (fun t => c177 h h10 h1 h3 t h6 h5)
  exact c650 h h13 h0 h12 h2 h14 h11
theorem c10205 (_x24 : ¬ p 4 6) (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c10200 h t _x25 _x22)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : p 2 6 := Classical.byContradiction (fun t => c10192 h t _x25 _x22)
  have h3 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h4 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h5 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h6 : ¬ p 3 5 := fun t => c10204 h t _x24 _x25 _x22
  have h7 : p 3 6 := Classical.byContradiction (fun t => c9327 h h3 t h4 _x24 h6)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c9076 h h5 h6 h3 t)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c57 h t h1 h3 h4 h6 h5)
  have h10 : ¬ p 1 6 := fun t => c1332 h h9 h0 h7 t h8 _x25
  have h11 : ¬ p 2 7 := fun t => c1788 h h9 h0 h7 h2 t _x25
  exact c9099 h _x24 h11 h10 h4
theorem c10206 (_x20 : ¬ p 3 5) (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10205 h t _x25 _x22)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c10200 h t _x25 _x22)
  have h2 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h3 : p 2 6 := Classical.byContradiction (fun t => c10192 h t _x25 _x22)
  have h4 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h5 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h6 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h7 : p 1 7 := Classical.byContradiction (fun t => c9076 h h6 _x20 h4 t)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c57 h t h2 h4 h5 _x20 h6)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c9325 h h6 h5 t _x20 h2)
  have h10 : ¬ p 1 6 := fun t => c1338 h h8 h1 _x22 h7 t h0
  have h11 : ¬ p 2 7 := fun t => c1794 h h8 h1 _x22 t h3 h0
  have h12 : ¬ p 3 6 := fun t => c1316 h h8 h9 h7 _x22 t h0
  exact c9345 h h10 h12 h11 _x20 h4
theorem c10208 (_x18 : p 2 7) (_x12 : p 1 6) (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c10205 h t _x25 _x22)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c10200 h t _x25 _x22)
  have h2 : ¬ p 0 1 := fun t => c1312 h h1 t _x12 h0 _x25 _x22
  have h3 : p 3 5 := Classical.byContradiction (fun t => c10206 h t _x25 _x22)
  have h4 : ¬ p 0 2 := fun t => c5541 h h1 t
  have h5 : p 2 6 := Classical.byContradiction (fun t => c10192 h t _x25 _x22)
  have h6 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h7 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h8 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h9 : ¬ p 4 5 := fun t => c2636 h _x18 h5 h0 t h3 _x22
  have h10 : ¬ p 0 4 := fun t => c1794 h t h1 _x22 _x18 h5 h0
  have h11 : p 1 7 := Classical.byContradiction (fun t => c9004 h h10 h6 h4 h9 t)
  have h12 : p 0 7 := Classical.byContradiction (fun t => c9072 h h2 h6 t h9)
  have h13 : p 2 3 := Classical.byContradiction (fun t => c47 h h4 h2 h7 h9 h8 t)
  exact c650 h h12 h1 h13 h5 _x12 h11
theorem c10209 (_x12 : p 1 6) (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c10206 h t _x25 _x22)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c10205 h t _x25 _x22)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c10200 h t _x25 _x22)
  have h3 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h4 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h5 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h6 : ¬ p 0 1 := fun t => c1312 h h2 t _x12 h1 _x25 _x22
  have h7 : ¬ p 2 7 := fun t => c10208 h t _x12 _x25 _x22
  have h8 : p 1 3 := Classical.byContradiction (fun t => c8991 h h7 h5 t h4)
  have h9 : ¬ p 5 6 := fun t => c10123 h h1 _x12 h0 h7 t h2 _x22
  have h10 : p 0 4 := Classical.byContradiction (fun t => c9304 h t h7 h4 h6)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c9278 h h6 h7 h9 t h3)
  exact c1356 h h11 h10 _x25 _x22 h8 _x12
theorem c10210 (_x18 : ¬ p 2 7) (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 6 := fun t => c10209 h t _x25 _x22
  have h1 : p 3 5 := Classical.byContradiction (fun t => c10206 h t _x25 _x22)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c10205 h t _x25 _x22)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c10200 h t _x25 _x22)
  have h4 : ¬ p 0 2 := fun t => c5541 h h3 t
  have h5 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h6 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h7 : p 1 3 := Classical.byContradiction (fun t => c8991 h _x18 h6 t h5)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c9013 h _x18 h4 h5 t h0)
  have h9 : ¬ p 0 5 := fun t => c2016 h h8 t h1 _x22 _x25 h2
  have h10 : ¬ p 1 7 := fun t => c1324 h h8 h3 h7 t _x25 h2
  have h11 : ¬ p 0 1 := fun t => c1300 h h8 t h7 _x22 _x25 h2
  have h12 : p 1 4 := Classical.byContradiction (fun t => c9066 h _x18 h11 h9 t)
  have h13 : p 0 4 := Classical.byContradiction (fun t => c8999 h h10 t h5 _x18 h9)
  have h14 : p 5 6 := Classical.byContradiction (fun t => c1025 h h9 h4 _x18 h10 h0 t)
  exact c1142 h h8 h13 h12 h7 h1 h14
theorem c10211 (_x25 : p 4 7) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h1 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : p 2 6 := Classical.byContradiction (fun t => c10192 h t _x25 _x22)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c10200 h t _x25 _x22)
  have h5 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h6 : p 4 6 := Classical.byContradiction (fun t => c10205 h t _x25 _x22)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c10206 h t _x25 _x22)
  have h8 : ¬ p 2 5 := fun t => c2616 h h3 t h7 _x22 _x25 h6
  have h9 : ¬ p 1 6 := fun t => c10209 h t _x25 _x22
  have h10 : p 2 7 := Classical.byContradiction (fun t => c10210 h t _x25 _x22)
  have h11 : ¬ p 4 5 := fun t => c2636 h h10 h3 h6 t h7 _x22
  have h12 : ¬ p 0 4 := fun t => c1794 h t h4 _x22 h10 h3 h6
  have h13 : p 1 7 := Classical.byContradiction (fun t => c9004 h h12 h0 h5 h11 t)
  have h14 : p 0 6 := Classical.byContradiction (fun t => c9018 h h11 h5 h1 t h9)
  have h15 : p 1 3 := Classical.byContradiction (fun t => c77 h h12 h5 h8 h1 t h2)
  exact c1324 h h14 h4 h15 h13 _x25 h6
theorem c10212 (_x26 : p 5 6) (_x3 : p 0 3) (_x20 : p 3 5) (_x24 : p 4 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c10211 h t _x22
  have h1 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : p 0 1 := Classical.byContradiction (fun t => c9093 h t h2 h1 h0)
  have h4 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h5 : p 0 4 := Classical.byContradiction (fun t => c9003 h h4 h2 t h1 h0)
  have h6 : ¬ p 0 7 := fun t => c2006 h t h5 _x24 _x26 _x20 _x22
  have h7 : ¬ p 1 4 := fun t => c1080 h _x3 h3 t _x24 _x26 _x20
  exact c9043 h h2 h6 h1 h7
theorem c10213 (_x3 : p 0 3) (_x20 : p 3 5) (_x24 : p 4 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h1 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : ¬ p 4 7 := fun t => c10211 h t _x22
  have h4 : p 2 3 := Classical.byContradiction (fun t => c9313 h h0 t h2 h1 h3)
  have h5 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h6 : p 0 4 := Classical.byContradiction (fun t => c9003 h h0 h5 t h1 h3)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c9093 h t h5 h1 h3)
  have h8 : ¬ p 5 6 := fun t => c10212 h t _x3 _x20 _x24 _x22
  have h9 : p 3 6 := Classical.byContradiction (fun t => c9075 h t h8 h0 h2 h1)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c9080 h h0 h8 t h3)
  have h11 : ¬ p 1 7 := fun t => c1316 h h6 h7 t _x22 h9 _x24
  have h12 : ¬ p 4 5 := fun t => c1100 h _x3 h7 h10 _x24 t _x20
  have h13 : p 2 6 := Classical.byContradiction (fun t => c2437 h h11 h0 t h8 h12 h3)
  have h14 : p 0 5 := Classical.byContradiction (fun t => c9417 h t h11 h1 h5 h3)
  exact c1618 h h14 h6 _x24 h13 h4 _x20
theorem c10214 (_x4 : p 0 4) (_x12 : p 1 6) (_x20 : p 3 5) (_x24 : p 4 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 4 7 := fun t => c10211 h t _x22
  have h2 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h3 : ¬ p 0 3 := fun t => c10213 h t _x20 _x24 _x22
  have h4 : p 0 1 := Classical.byContradiction (fun t => c9303 h h1 t h2 h3 h0)
  have h5 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h6 : p 2 3 := Classical.byContradiction (fun t => c9313 h h5 t h0 h2 h1)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c9324 h t h2 h3 h5 h0)
  have h8 : ¬ p 2 6 := fun t => c398 h h7 h4 _x12 t h6 _x20
  have h9 : ¬ p 1 3 := fun t => c1162 h h7 _x4 _x24 _x12 t _x20
  have h10 : p 5 6 := Classical.byContradiction (fun t => c9088 h h0 h9 h8 h2 t)
  have h11 : p 0 7 := Classical.byContradiction (fun t => c9408 h h9 h5 h3 h1 t)
  exact c2006 h h11 _x4 _x24 h10 _x20 _x22
theorem c10215 (_x12 : p 1 6) (_x20 : p 3 5) (_x24 : p 4 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 4 7 := fun t => c10211 h t _x22
  have h2 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h3 : ¬ p 0 3 := fun t => c10213 h t _x20 _x24 _x22
  have h4 : p 0 1 := Classical.byContradiction (fun t => c9303 h h1 t h2 h3 h0)
  have h5 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h6 : p 0 5 := Classical.byContradiction (fun t => c9324 h t h2 h3 h5 h0)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c9313 h h5 t h0 h2 h1)
  have h8 : ¬ p 2 6 := fun t => c398 h h6 h4 _x12 t h7 _x20
  have h9 : ¬ p 0 4 := fun t => c10214 h t _x12 _x20 _x24 _x22
  have h10 : p 0 7 := Classical.byContradiction (fun t => c9057 h h5 h9 h2 t)
  have h11 : ¬ p 5 6 := fun t => c1382 h h10 h4 _x12 t _x20 _x22
  have h12 : p 3 6 := Classical.byContradiction (fun t => c9075 h t h11 h5 h0 h2)
  have h13 : p 1 4 := Classical.byContradiction (fun t => c8959 h h11 h5 h1 t h8)
  exact c1078 h h6 h4 h13 _x24 h12 _x20
theorem c10216 (_x20 : p 3 5) (_x24 : p 4 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h1 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : ¬ p 4 7 := fun t => c10211 h t _x22
  have h4 : p 2 3 := Classical.byContradiction (fun t => c9313 h h0 t h2 h1 h3)
  have h5 : ¬ p 0 3 := fun t => c10213 h t _x20 _x24 _x22
  have h6 : p 0 5 := Classical.byContradiction (fun t => c9324 h t h1 h5 h0 h2)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c9303 h h3 t h1 h5 h2)
  have h8 : ¬ p 1 6 := fun t => c10215 h t _x20 _x24 _x22
  have h9 : p 5 6 := Classical.byContradiction (fun t => c9080 h h0 t h8 h3)
  have h10 : p 2 6 := Classical.byContradiction (fun t => c8976 h h8 h3 h1 t)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c9314 h h8 t h1 h3 h2)
  have h12 : ¬ p 0 7 := fun t => c1878 h t h6 h9 h10 h4 _x22
  have h13 : ¬ p 1 7 := fun t => c1388 h h6 h7 t _x22 h11 h9
  exact c9409 h h2 h0 h5 h12 h13
theorem c10217 (_x5 : p 0 5) (_x12 : ¬ p 1 6) (_x20 : ¬ p 3 5) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : p 5 6 := Classical.byContradiction (fun t => c9074 h h1 _x12 t h0 _x20)
  have h3 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h4 : p 2 6 := Classical.byContradiction (fun t => c9322 h h1 _x12 h3 _x20 t)
  have h5 : ¬ p 4 7 := fun t => c10211 h t _x22
  have h6 : p 2 7 := Classical.byContradiction (fun t => c2201 h h3 h0 t h5 h1 _x20)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c8908 h t h0 _x20 h5)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c9313 h h0 t h1 h3 h5)
  have h9 : ¬ p 0 1 := fun t => c376 h _x5 t h7 h8 h4 h2
  have h10 : ¬ p 0 3 := fun t => c1866 h _x5 t _x22 h6 h4 h2
  exact c9303 h h5 h9 h3 h10 h1
theorem c10218 (_x12 : ¬ p 1 6) (_x24 : p 4 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h1 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h2 : ¬ p 3 5 := fun t => c10216 h t _x24 _x22
  have h3 : p 1 7 := Classical.byContradiction (fun t => c9076 h h1 h2 h0 t)
  have h4 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h5 : ¬ p 4 7 := fun t => c10211 h t _x22
  have h6 : p 2 3 := Classical.byContradiction (fun t => c9313 h h0 t h1 h4 h5)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c9322 h h1 _x12 h4 h2 t)
  have h8 : ¬ p 1 4 := fun t => c2334 h h3 t _x24 h7 h6 _x22
  have h9 : ¬ p 0 5 := fun t => c10217 h t _x12 h2 _x22
  have h10 : p 0 3 := Classical.byContradiction (fun t => c9324 h h9 h4 t h0 h1)
  have h11 : p 0 2 := Classical.byContradiction (fun t => c53 h h9 t h0 h8 h1 h2)
  exact c9541 h h10 h11
theorem c10220 (_x3 : p 0 3) (_x24 : p 4 6) (_x22 : p 3 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c10218 h t _x24 _x22)
  have h1 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : ¬ p 3 5 := fun t => c10216 h t _x24 _x22
  have h4 : p 1 7 := Classical.byContradiction (fun t => c9076 h h2 h3 h1 t)
  have h5 : ¬ p 4 7 := fun t => c10211 h t _x22
  have h6 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h7 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h8 : ¬ p 0 4 := fun t => c1338 h t _x3 _x22 h4 h0 _x24
  exact c9003 h h1 h7 h8 h6 h5
theorem c10221 (_x24 : p 4 6) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h1 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h2 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h3 : ¬ p 4 7 := fun t => c10211 h t _x22
  have h4 : p 2 3 := Classical.byContradiction (fun t => c9313 h h0 t h2 h1 h3)
  have h5 : ¬ p 3 5 := fun t => c10216 h t _x24 _x22
  have h6 : p 1 3 := Classical.byContradiction (fun t => c8908 h t h0 h5 h3)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c10218 h t _x24 _x22)
  have h8 : ¬ p 0 3 := fun t => c10220 h t _x24 _x22
  have h9 : p 0 4 := Classical.byContradiction (fun t => c9321 h t h0 h5 h1 h8)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c9052 h t h8 h5 h3)
  exact c184 h h9 h10 h4 h6 h7 _x24
theorem c10222 (_x12 : p 1 6) (_x3 : ¬ p 0 3) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 4 7 := fun t => c10211 h t _x22
  have h2 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h3 : p 0 1 := Classical.byContradiction (fun t => c9303 h h1 t h2 _x3 h0)
  have h4 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h5 : p 0 5 := Classical.byContradiction (fun t => c9324 h t h2 _x3 h4 h0)
  have h6 : ¬ p 4 6 := fun t => c10221 h t _x22
  have h7 : p 2 6 := Classical.byContradiction (fun t => c8958 h h4 h6 h2 h1 t)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c9313 h h4 t h0 h2 h1)
  have h9 : ¬ p 0 7 := fun t => c610 h t h3 _x12 h7 h8 _x22
  have h10 : ¬ p 3 5 := fun t => c398 h h5 h3 _x12 h7 h8 t
  have h11 : p 1 7 := Classical.byContradiction (fun t => c9409 h h0 h4 _x3 h9 t)
  have h12 : p 0 6 := Classical.byContradiction (fun t => c9273 h h6 h10 t h9 h0)
  exact c622 h h12 h3 h11 _x22 h8 h7
theorem c10223 (_x3 : ¬ p 0 3) (_x22 : p 3 7) : False := by
  have h0 : ¬ p 4 6 := fun t => c10221 h t _x22
  have h1 : ¬ p 4 7 := fun t => c10211 h t _x22
  have h2 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h3 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h4 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h5 : p 0 5 := Classical.byContradiction (fun t => c9324 h t h3 _x3 h2 h4)
  have h6 : ¬ p 1 6 := fun t => c10222 h t _x3 _x22
  have h7 : p 5 6 := Classical.byContradiction (fun t => c9080 h h2 t h6 h1)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c9099 h h0 t h6 h3)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c9314 h h6 t h3 h1 h4)
  have h10 : ¬ p 0 2 := fun t => c1844 h h5 t h8 _x22 h9 h7
  exact c179 h _x3 h10 h2 h6 h0 h4
theorem c10224 (_x12 : ¬ p 1 6) (_x22 : p 3 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c10223 h t _x22)
  have h1 : ¬ p 0 2 := fun t => c5541 h h0 t
  have h2 : ¬ p 4 7 := fun t => c10211 h t _x22
  have h3 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h4 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h5 : ¬ p 4 6 := fun t => c10221 h t _x22
  have h6 : p 2 6 := Classical.byContradiction (fun t => c8958 h h3 h5 h4 h2 t)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c9080 h h3 t _x12 h2)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c9099 h h5 t _x12 h4)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c937 h t h1 h3 _x12 h5 h2)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c9320 h h5 h1 t _x12 h4)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c10217 h h10 _x12 t _x22)
  exact c1854 h h9 h0 h11 h7 h6 h8
theorem c10225 (_x22 : p 3 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c9928 h t _x22
  have h1 : ¬ p 1 5 := fun t => c10097 h t _x22
  have h2 : ¬ p 1 2 := fun t => c10171 h t _x22
  have h3 : ¬ p 4 7 := fun t => c10211 h t _x22
  have h4 : p 2 3 := Classical.byContradiction (fun t => c9313 h h2 t h0 h1 h3)
  have h5 : ¬ p 4 6 := fun t => c10221 h t _x22
  have h6 : p 2 6 := Classical.byContradiction (fun t => c8958 h h2 h5 h1 h3 t)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c10223 h t _x22)
  have h8 : ¬ p 0 2 := fun t => c5541 h h7 t
  have h9 : p 0 4 := Classical.byContradiction (fun t => c9003 h h2 h8 t h1 h3)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c9093 h t h8 h1 h3)
  have h11 : p 1 6 := Classical.byContradiction (fun t => c10224 h t _x22)
  have h12 : ¬ p 0 7 := fun t => c610 h t h10 h11 h6 h4 _x22
  have h13 : ¬ p 1 4 := fun t => c220 h h9 h7 h4 h6 h11 t
  exact c9043 h h8 h12 h1 h13
theorem c10226 (_x25 : ¬ p 4 7) (_x11 : ¬ p 1 5) (_x12 : p 1 6) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 3 4 := Classical.byContradiction (fun t => c9077 h h0 t _x11 _x8)
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : p 3 5 := Classical.byContradiction (fun t => c9078 h h0 _x25 t _x8 _x11)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c8958 h _x8 _x24 _x11 _x25 t)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c9003 h _x8 h2 t _x11 _x25)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c9093 h t h2 _x11 _x25)
  have h7 : ¬ p 2 5 := fun t => c400 h _x3 h6 _x12 h4 t h3
  have h8 : ¬ p 2 3 := fun t => c158 h h5 h6 _x12 h4 t h1
  have h9 : ¬ p 5 6 := fun t => c1102 h h5 h6 _x12 t h3 h1
  exact c2587 h h7 h8 h0 _x25 _x24 h9
theorem c10227 (_x26 : ¬ p 5 6) (_x11 : ¬ p 1 5) (_x5 : p 0 5) (_x12 : p 1 6) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c10226 h t _x11 _x12 _x8 _x3 _x24)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c9077 h h0 t _x11 _x8)
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : p 1 7 := Classical.byContradiction (fun t => c9079 h t _x24 _x8 _x26)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c9053 h _x26 _x24 h3 t)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c9098 h _x24 t _x11 h3 _x26)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c727 h t h3 _x8 _x11 _x26 _x24)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c9040 h h0 t _x26 _x24)
  have h9 : ¬ p 0 6 := fun t => c1328 h t _x3 h2 h1 h4 _x12
  have h10 : ¬ p 2 7 := fun t => c278 h h7 h6 h4 t h8 h2
  have h11 : ¬ p 3 6 := fun t => c1346 h h5 h7 h2 t _x12 h4
  have h12 : ¬ p 3 5 := fun t => c1218 h _x5 h6 h4 h1 h2 t
  exact c9009 h h10 h11 h12 h9 h3
theorem c10228 (_x11 : ¬ p 1 5) (_x5 : p 0 5) (_x12 : p 1 6) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 3 4 := Classical.byContradiction (fun t => c9077 h h0 t _x11 _x8)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c10226 h t _x11 _x12 _x8 _x3 _x24)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c10227 h t _x11 _x5 _x12 _x8 _x3 _x24)
  have h5 : ¬ p 1 4 := fun t => c1120 h _x5 _x3 h2 t _x12 h4
  have h6 : p 0 7 := Classical.byContradiction (fun t => c9043 h h1 t _x11 h5)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c9312 h _x24 t _x11 h5 h0)
  exact c2022 h h6 _x5 h4 h7 h2 h3
theorem c10229 (_x19 : p 3 4) (_x26 : p 5 6) (_x25 : p 4 7) (_x5 : p 0 5) (_x12 : p 1 6) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c10228 h t _x5 _x12 _x8 _x3 _x24)
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : ¬ p 1 7 := fun t => c1244 h _x5 _x3 _x19 _x25 t h1
  have h4 : ¬ p 1 4 := fun t => c1120 h _x5 _x3 _x19 t _x12 _x26
  have h5 : p 3 6 := Classical.byContradiction (fun t => c9232 h _x24 h0 h3 _x8 t)
  have h6 : ¬ p 0 7 := fun t => c2022 h t _x5 _x26 h5 _x19 _x25
  have h7 : ¬ p 0 4 := fun t => c1156 h _x5 t _x19 h5 _x12 h1
  have h8 : p 0 6 := Classical.byContradiction (fun t => c9296 h _x8 h3 h6 t _x24)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c307 h h7 h2 t h0 h3 h4)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c9172 h t h7 h4 h6 _x8)
  exact c458 h h8 _x3 h9 h10 h1 _x12
theorem c10230 (_x7 : ¬ p 0 7) (_x19 : ¬ p 3 4) (_x26 : p 5 6) (_x11 : p 1 5) (_x5 : p 0 5) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 1 4 := Classical.byContradiction (fun t => c293 h _x7 h1 _x8 t _x19 h0)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c1765 h _x7 h1 t _x24 _x19 h0)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c9026 h _x24 t _x7 h0 h1)
  have h5 : ¬ p 0 4 := fun t => c1140 h t _x3 h4 _x26 _x11 h2
  have h6 : ¬ p 2 5 := fun t => c9453 h t h3 _x5 _x11 h0 _x3 _x7 h4 _x19
  exact c9131 h h6 h5 _x19 h1 h0
theorem c10231 (_x21 : p 3 6) (_x26 : p 5 6) (_x25 : p 4 7) (_x5 : p 0 5) (_x12 : p 1 6) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c10228 h t _x5 _x12 _x8 _x3 _x24)
  have h2 : ¬ p 3 4 := fun t => c10229 h t _x26 _x25 _x5 _x12 _x8 _x3 _x24
  have h3 : p 0 7 := Classical.byContradiction (fun t => c10230 h t h2 _x26 h1 _x5 _x8 _x3 _x24)
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : ¬ p 1 7 := fun t => c1406 h h3 _x3 _x21 _x26 h1 t
  have h6 : ¬ p 4 5 := fun t => c1982 h h3 _x3 _x21 _x26 t _x25
  have h7 : p 0 1 := Classical.byContradiction (fun t => c9368 h h0 h5 h2 t h4)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c2293 h h5 _x8 t _x24 h2 h0)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c9076 h h2 t _x8 h5)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c9381 h t _x8 h6 h5 h2)
  exact c398 h _x5 h7 _x12 h8 h10 h9
theorem c10232 (_x26 : p 5 6) (_x25 : p 4 7) (_x5 : p 0 5) (_x12 : p 1 6) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c10228 h t _x5 _x12 _x8 _x3 _x24)
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : ¬ p 3 4 := fun t => c10229 h t _x26 _x25 _x5 _x12 _x8 _x3 _x24
  have h4 : p 0 7 := Classical.byContradiction (fun t => c10230 h t h3 _x26 h1 _x5 _x8 _x3 _x24)
  have h5 : ¬ p 1 4 := fun t => c1494 h h4 _x5 _x26 _x12 t _x25
  have h6 : p 2 5 := Classical.byContradiction (fun t => c9169 h t h3 h5 h0 _x8)
  have h7 : ¬ p 3 6 := fun t => c10231 h t _x26 _x25 _x5 _x12 _x8 _x3 _x24
  have h8 : p 2 7 := Classical.byContradiction (fun t => c2299 h h5 _x8 t h0 h7 _x24)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c173 h t h2 _x8 h5 h3 h7)
  exact c1048 h h4 h9 _x12 h1 h6 h8
theorem c10233 (_x25 : p 4 7) (_x5 : p 0 5) (_x12 : p 1 6) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c10228 h t _x5 _x12 _x8 _x3 _x24)
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : ¬ p 5 6 := fun t => c10232 h t _x25 _x5 _x12 _x8 _x3 _x24
  have h4 : p 1 7 := Classical.byContradiction (fun t => c9079 h t _x24 _x8 h3)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c9053 h h3 _x24 h2 t)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c9040 h h0 t h3 _x24)
  have h7 : ¬ p 3 4 := fun t => c1244 h _x5 _x3 t _x25 h4 h1
  have h8 : ¬ p 2 6 := fun t => c650 h h5 _x3 h6 t _x12 h4
  exact c8934 h h0 h7 h8 h3
theorem c10234 (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x12 : p 1 6) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 4 7 := fun t => c10233 h t _x5 _x12 _x8 _x3 _x24
  have h2 : p 1 5 := Classical.byContradiction (fun t => c10228 h t _x5 _x12 _x8 _x3 _x24)
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : p 0 6 := Classical.byContradiction (fun t => c9054 h _x26 h3 h1 t)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c9079 h t _x24 _x8 _x26)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c9053 h _x26 _x24 h3 t)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c9040 h h0 t _x26 _x24)
  have h8 : ¬ p 2 5 := fun t => c458 h h4 _x3 h7 t h2 _x12
  have h9 : ¬ p 2 6 := fun t => c650 h h6 _x3 h7 t _x12 h5
  have h10 : ¬ p 2 7 := fun t => c580 h _x5 _x3 h7 t h5 h2
  have h11 : p 3 6 := Classical.byContradiction (fun t => c9033 h h0 h8 h1 t _x26)
  have h12 : p 3 4 := Classical.byContradiction (fun t => c2623 h h10 h8 _x26 _x24 t h0)
  have h13 : p 1 4 := Classical.byContradiction (fun t => c8959 h _x26 _x8 h1 t h9)
  exact c1364 h h6 h4 h11 h12 h13 h5
theorem c10235 (_x17 : ¬ p 2 6) (_x7 : p 0 7) (_x19 : p 3 4) (_x5 : p 0 5) (_x12 : p 1 6) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c10234 h t _x5 _x12 _x8 _x3 _x24)
  have h2 : ¬ p 1 4 := fun t => c1120 h _x5 _x3 _x19 t _x12 h1
  have h3 : ¬ p 4 7 := fun t => c10233 h t _x5 _x12 _x8 _x3 _x24
  have h4 : p 1 5 := Classical.byContradiction (fun t => c10228 h t _x5 _x12 _x8 _x3 _x24)
  have h5 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h6 : p 1 3 := Classical.byContradiction (fun t => c2295 h t _x8 _x17 _x24 h3 h0)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c2291 h h2 _x8 _x17 t h0 h3)
  have h8 : ¬ p 0 4 := fun t => c1152 h _x5 t _x19 h6 _x12 h1
  have h9 : ¬ p 1 7 := fun t => c1406 h _x7 _x3 h7 h1 h4 t
  have h10 : p 2 3 := Classical.byContradiction (fun t => c307 h h8 h5 t h0 h9 h2)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c9127 h h8 t h9 h2 h5)
  have h12 : p 0 1 := Classical.byContradiction (fun t => c935 h h5 t h9 h3 _x24 _x17)
  exact c406 h _x3 h12 _x12 h1 h11 h10
theorem c10236 (_x7 : p 0 7) (_x19 : p 3 4) (_x5 : p 0 5) (_x12 : p 1 6) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c10234 h t _x5 _x12 _x8 _x3 _x24)
  have h2 : ¬ p 1 4 := fun t => c1120 h _x5 _x3 _x19 t _x12 h1
  have h3 : ¬ p 4 7 := fun t => c10233 h t _x5 _x12 _x8 _x3 _x24
  have h4 : p 1 5 := Classical.byContradiction (fun t => c10228 h t _x5 _x12 _x8 _x3 _x24)
  have h5 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h6 : p 2 6 := Classical.byContradiction (fun t => c10235 h t _x7 _x19 _x5 _x12 _x8 _x3 _x24)
  have h7 : ¬ p 2 3 := fun t => c460 h _x5 _x3 t h6 _x12 h4
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1755 h t h5 h7 h0 h3 _x24)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c9382 h t _x8 h7 h3 h2)
  have h10 : p 0 4 := Classical.byContradiction (fun t => c8266 h _x7 h1 h9 h2 t h7 _x3 _x12 h4 h8)
  exact c1154 h h8 h10 _x19 h9 h4 _x12
theorem c10237 (_x19 : p 3 4) (_x5 : p 0 5) (_x12 : p 1 6) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c10234 h t _x5 _x12 _x8 _x3 _x24)
  have h2 : ¬ p 4 7 := fun t => c10233 h t _x5 _x12 _x8 _x3 _x24
  have h3 : p 1 5 := Classical.byContradiction (fun t => c10228 h t _x5 _x12 _x8 _x3 _x24)
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : ¬ p 1 4 := fun t => c1120 h _x5 _x3 _x19 t _x12 h1
  have h6 : ¬ p 0 7 := fun t => c10236 h t _x19 _x5 _x12 _x8 _x3 _x24
  have h7 : p 3 6 := Classical.byContradiction (fun t => c9026 h _x24 t h6 h0 h4)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c9405 h _x8 t h4 h6 h5)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c9407 h h0 h4 h5 h6 t)
  have h10 : ¬ p 0 1 := fun t => c1104 h _x3 t _x12 h1 h8 _x19
  have h11 : ¬ p 0 6 := fun t => c1122 h t _x3 _x19 h8 h3 _x12
  have h12 : p 2 7 := Classical.byContradiction (fun t => c915 h h11 h10 _x8 t h2 _x24)
  have h13 : p 1 7 := Classical.byContradiction (fun t => c939 h h11 h4 _x8 t h2 _x24)
  exact c7773 h h13 h0 h12 h1 h9 h8 h4 h3 h7 _x24 h11
theorem c10238 (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x7 : p 0 7) (_x19 : ¬ p 3 4) (_x26 : p 5 6) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 2 5 := Classical.byContradiction (fun t => c9169 h t _x19 _x10 h0 _x8)
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : p 2 7 := Classical.byContradiction (fun t => c1769 h _x6 h2 t h0 _x19 _x24)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c173 h _x6 h2 _x8 _x10 _x19 t)
  exact c1862 h _x7 _x3 h4 _x26 h1 h3
theorem c10239 (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x12 : p 1 6) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c10228 h t _x5 _x12 _x8 _x3 _x24)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c10234 h t _x5 _x12 _x8 _x3 _x24)
  have h3 : ¬ p 3 4 := fun t => c10237 h t _x5 _x12 _x8 _x3 _x24
  have h4 : p 0 7 := Classical.byContradiction (fun t => c10230 h t h3 h2 h1 _x5 _x8 _x3 _x24)
  have h5 : ¬ p 4 7 := fun t => c10233 h t _x5 _x12 _x8 _x3 _x24
  have h6 : p 2 5 := Classical.byContradiction (fun t => c9169 h t h3 _x10 h0 _x8)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c10238 h t _x10 h4 h3 h2 _x8 _x3 _x24)
  have h8 : ¬ p 2 3 := fun t => c458 h h7 _x3 t h6 h1 _x12
  have h9 : ¬ p 2 7 := fun t => c1048 h h4 h7 _x12 h1 h6 t
  have h10 : p 4 5 := Classical.byContradiction (fun t => c9383 h t _x8 h8 _x10 h0)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c9382 h t _x8 h8 h5 _x10)
  have h12 : p 0 4 := Classical.byContradiction (fun t => c8266 h h4 h2 h11 _x10 t h8 _x3 _x12 h1 h7)
  have h13 : p 3 6 := Classical.byContradiction (fun t => c2299 h _x10 _x8 h9 h0 t _x24)
  exact c1136 h h12 _x3 h13 _x12 h1 h10
theorem c10240 (_x21 : p 3 6) (_x10 : p 1 4) (_x7 : p 0 7) (_x19 : ¬ p 3 4) (_x26 : p 5 6) (_x11 : p 1 5) (_x8 : ¬ p 1 2) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 1 7 := fun t => c1406 h _x7 _x3 _x21 _x26 _x11 t
  have h3 : ¬ p 0 4 := fun t => c1140 h t _x3 _x21 _x26 _x11 _x10
  exact c297 h h3 h1 _x8 h2 h0 _x19
theorem c10241 (_x6 : p 0 6) (_x20 : ¬ p 3 5) (_x13 : p 1 7) (_x16 : p 2 5) (_x7 : p 0 7) (_x25 : ¬ p 4 7) (_x11 : p 1 5) (_x12 : p 1 6) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 2 3 := fun t => c458 h _x6 _x3 t _x16 _x11 _x12
  have h1 : ¬ p 2 6 := fun t => c1052 h _x7 _x6 t _x16 _x11 _x13
  exact c8932 h h0 _x20 _x25 _x24 h1
theorem c10242 (_x5 : p 0 5) (_x12 : p 1 6) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 1 5 := Classical.byContradiction (fun t => c10228 h t _x5 _x12 _x8 _x3 _x24)
  have h3 : ¬ p 4 7 := fun t => c10233 h t _x5 _x12 _x8 _x3 _x24
  have h4 : p 5 6 := Classical.byContradiction (fun t => c10234 h t _x5 _x12 _x8 _x3 _x24)
  have h5 : ¬ p 3 4 := fun t => c10237 h t _x5 _x12 _x8 _x3 _x24
  have h6 : p 0 7 := Classical.byContradiction (fun t => c10230 h t h5 h4 h2 _x5 _x8 _x3 _x24)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c10239 h t _x5 _x12 _x8 _x3 _x24)
  have h8 : ¬ p 3 6 := fun t => c10240 h t h7 h6 h5 h4 h2 _x8 _x3
  have h9 : p 2 5 := Classical.byContradiction (fun t => c9159 h h8 _x24 t h0)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c9232 h _x24 h0 t _x8 h8)
  have h11 : ¬ p 3 5 := fun t => c1398 h h6 _x3 t h4 _x12 h10
  have h12 : ¬ p 0 6 := fun t => c10241 h t h11 h10 h9 h6 h3 h2 _x12 _x3 _x24
  exact c9222 h h0 h8 h12 h1 h3
theorem c10243 (_x21 : ¬ p 3 6) (_x7 : p 0 7) (_x11 : p 1 5) (_x5 : ¬ p 0 5) (_x8 : ¬ p 1 2) (_x2 : ¬ p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 3 4 := Classical.byContradiction (fun t => c9050 h t _x2 h0 _x5)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c9031 h _x21 t _x24 _x5 h0)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c9234 h _x24 _x21 t _x2 _x5)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c9232 h _x24 h0 t _x8 _x21)
  exact c1274 h _x7 h2 h1 h3 _x11 h4
theorem c10244 (_x13 : ¬ p 1 7) (_x26 : p 5 6) (_x5 : ¬ p 0 5) (_x12 : p 1 6) (_x8 : ¬ p 1 2) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 3 5 := Classical.byContradiction (fun t => c537 h _x5 h1 _x8 _x13 h0 t)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c9058 h t _x8 _x5 _x13)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c9044 h _x13 h1 _x5 t)
  exact c1132 h h3 _x3 h2 _x26 _x12 h4
theorem c10245 (_x7 : p 0 7) (_x13 : p 1 7) (_x26 : p 5 6) (_x11 : p 1 5) (_x5 : ¬ p 0 5) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h1 : p 3 6 := Classical.byContradiction (fun t => c10243 h t _x7 _x11 _x5 _x8 h0 _x24)
  exact c1406 h _x7 _x3 h1 _x26 _x11 _x13
theorem c10246 (_x26 : p 5 6) (_x11 : p 1 5) (_x12 : p 1 6) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 0 5 := fun t => c10242 h t _x12 _x8 _x3 _x24
  have h3 : p 3 4 := Classical.byContradiction (fun t => c9050 h t h1 h0 h2)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c10244 h t _x26 h2 _x12 _x8 _x3)
  have h5 : ¬ p 0 7 := fun t => c10245 h t h4 _x26 _x11 h2 _x8 _x3 _x24
  have h6 : p 3 6 := Classical.byContradiction (fun t => c9026 h _x24 t h5 h0 h1)
  have h7 : ¬ p 4 7 := fun t => c2550 h h4 _x11 _x26 h6 h3 t
  have h8 : p 3 5 := Classical.byContradiction (fun t => c9399 h h2 h7 h0 h1 t)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c9065 h _x8 t h2 h7)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c9424 h h2 _x8 t h1 h7)
  have h11 : p 2 6 := Classical.byContradiction (fun t => c8944 h h2 _x24 t h7 h1)
  have h12 : ¬ p 2 7 := fun t => c2402 h h4 _x11 h8 h6 h11 t
  have h13 : ¬ p 0 6 := fun t => c1070 h t h9 h10 h3 h8 _x26
  exact c9096 h _x24 h12 h13 h2
theorem c10247 (_x11 : p 1 5) (_x12 : p 1 6) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 0 5 := fun t => c10242 h t _x12 _x8 _x3 _x24
  have h3 : p 3 4 := Classical.byContradiction (fun t => c9050 h t h1 h0 h2)
  have h4 : ¬ p 5 6 := fun t => c10246 h t _x11 _x12 _x8 _x3 _x24
  have h5 : p 1 7 := Classical.byContradiction (fun t => c9079 h t _x24 _x8 h4)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c9053 h h4 _x24 h1 t)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c723 h h2 h1 _x8 t _x24 h4)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c9040 h h0 t h4 _x24)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c9064 h t h4 _x8 h2 _x24)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c10243 h t h6 _x11 h2 _x8 h1 _x24)
  have h11 : ¬ p 4 5 := fun t => c1242 h h6 _x3 h3 t _x11 h5
  have h12 : ¬ p 0 6 := fun t => c1364 h h6 t h10 h3 h7 h5
  have h13 : ¬ p 2 7 := fun t => c270 h h6 h9 h7 h3 h8 t
  have h14 : ¬ p 4 7 := fun t => c1330 h h6 _x3 h10 _x12 h7 t
  have h15 : ¬ p 2 6 := fun t => c650 h h6 _x3 h8 t _x12 h5
  exact c1947 h h12 h2 h11 h14 h13 h15
theorem c10248 (_x12 : p 1 6) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 0 5 := fun t => c10242 h t _x12 _x8 _x3 _x24
  have h3 : p 3 4 := Classical.byContradiction (fun t => c9050 h t h1 h0 h2)
  have h4 : ¬ p 1 5 := fun t => c10247 h t _x12 _x8 _x3 _x24
  have h5 : p 4 7 := Classical.byContradiction (fun t => c10226 h t h4 _x12 _x8 _x3 _x24)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c9323 h _x8 _x24 t h4 h2)
  have h7 : ¬ p 1 7 := fun t => c1328 h h6 _x3 h3 h5 t _x12
  have h8 : p 5 6 := Classical.byContradiction (fun t => c9079 h h7 _x24 _x8 t)
  exact c10244 h h7 h8 h2 _x12 _x8 _x3
theorem c10249 (_x13 : ¬ p 1 7) (_x11 : ¬ p 1 5) (_x12 : ¬ p 1 6) (_x8 : ¬ p 1 2) (_x2 : ¬ p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 0 5 := Classical.byContradiction (fun t => c9320 h _x24 _x2 t _x12 _x11)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c9099 h _x24 t _x12 _x11)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c9029 h _x13 t _x12 _x24 h0)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c9079 h _x13 _x24 _x8 t)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c9414 h _x13 _x24 _x2 t _x12)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c9232 h _x24 h0 _x13 _x8 t)
  exact c1880 h h5 h1 h4 h6 h3 h2
theorem c10250 (_x21 : p 3 6) (_x7 : p 0 7) (_x26 : p 5 6) (_x5 : p 0 5) (_x18 : p 2 7) (_x19 : p 3 4) (_x12 : ¬ p 1 6) (_x8 : ¬ p 1 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 4 7 := fun t => c2022 h _x7 _x5 _x26 _x21 _x19 t
  have h2 : ¬ p 2 3 := fun t => c1880 h _x7 _x5 _x26 _x21 t _x18
  exact c2283 h _x12 _x8 h2 h0 h1 _x24
theorem c10251 (_x21 : ¬ p 3 6) (_x26 : p 5 6) (_x11 : ¬ p 1 5) (_x12 : ¬ p 1 6) (_x8 : ¬ p 1 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 2 7 := Classical.byContradiction (fun t => c9099 h _x24 t _x12 _x11)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c9077 h h0 t _x11 _x8)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c8956 h _x21 t _x8 h0 _x11)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c9327 h _x8 _x21 _x11 _x24 t)
  have h5 : p 4 7 := Classical.byContradiction (fun t => c9236 h h0 t _x21 _x8 _x12)
  exact c2638 h h1 h3 _x26 h4 h2 h5
theorem c10252 (_x26 : p 5 6) (_x11 : ¬ p 1 5) (_x12 : ¬ p 1 6) (_x8 : ¬ p 1 2) (_x2 : ¬ p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 0 5 := Classical.byContradiction (fun t => c9320 h _x24 _x2 t _x12 _x11)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c9099 h _x24 t _x12 _x11)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c9077 h h0 t _x11 _x8)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c10251 h t _x26 _x11 _x12 _x8 _x24)
  have h5 : ¬ p 0 7 := fun t => c10250 h h4 t _x26 h1 h2 h3 _x12 _x8 _x24
  have h6 : p 0 4 := Classical.byContradiction (fun t => c9057 h _x8 t _x11 h5)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c8939 h _x12 _x2 _x11 t h5)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c937 h h5 _x2 _x8 _x12 _x24 t)
  exact c1938 h h1 h6 h8 h2 h7 _x26
theorem c10253 (_x11 : ¬ p 1 5) (_x12 : ¬ p 1 6) (_x8 : ¬ p 1 2) (_x2 : ¬ p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 3 4 := Classical.byContradiction (fun t => c9077 h h0 t _x11 _x8)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c9099 h _x24 t _x12 _x11)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c10249 h t _x11 _x12 _x8 _x2 _x24)
  have h4 : ¬ p 5 6 := fun t => c10252 h t _x11 _x12 _x8 _x2 _x24
  have h5 : p 2 3 := Classical.byContradiction (fun t => c9353 h _x12 h4 t h0 _x8)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c9098 h _x24 t _x11 _x2 h4)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c727 h t _x2 _x8 _x11 h4 _x24)
  exact c278 h h7 h6 h3 h2 h5 h1
theorem c10254 (_x18 : p 2 7) (_x26 : ¬ p 5 6) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 7 := Classical.byContradiction (fun t => c9079 h t _x24 _x8 _x26)
  have h2 : ¬ p 1 6 := fun t => c10248 h t _x8 _x3 _x24
  have h3 : p 2 3 := Classical.byContradiction (fun t => c9353 h h2 _x26 t h0 _x8)
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : p 1 5 := Classical.byContradiction (fun t => c10253 h t h2 _x8 h4 _x24)
  have h6 : ¬ p 0 5 := fun t => c580 h t _x3 h3 _x18 h1 h5
  have h7 : p 3 4 := Classical.byContradiction (fun t => c9050 h t h4 h0 h6)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c9056 h _x26 _x8 t h2 h6)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c9064 h t _x26 _x8 h6 _x24)
  exact c278 h h8 h9 h1 _x18 h3 h7
theorem c10255 (_x26 : ¬ p 5 6) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 1 6 := fun t => c10248 h t _x8 _x3 _x24
  have h3 : p 1 5 := Classical.byContradiction (fun t => c10253 h t h2 _x8 h1 _x24)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c9079 h t _x24 _x8 _x26)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c9053 h _x26 _x24 h1 t)
  have h6 : ¬ p 2 7 := fun t => c10254 h t _x26 _x8 _x3 _x24
  have h7 : p 3 5 := Classical.byContradiction (fun t => c8985 h h0 h6 t _x26 _x24)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c2297 h h2 _x8 h6 h0 t _x24)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c9012 h _x24 _x26 t h1 h6)
  exact c1274 h h5 h9 h8 h7 h3 h4
theorem c10256 (_x13 : p 1 7) (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 1 6 := fun t => c10248 h t _x8 _x3 _x24
  have h2 : p 4 5 := Classical.byContradiction (fun t => c9346 h _x18 _x8 t h1 _x24)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c2297 h h1 _x8 _x18 h0 t _x24)
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : p 1 5 := Classical.byContradiction (fun t => c10253 h t h1 _x8 h4 _x24)
  have h6 : ¬ p 0 7 := fun t => c1242 h t _x3 h3 h2 h5 _x13
  have h7 : ¬ p 4 7 := fun t => c1244 h _x5 _x3 h3 t _x13 h5
  exact c937 h h6 h4 _x8 h1 _x24 h7
theorem c10257 (_x4 : p 0 4) (_x18 : ¬ p 2 7) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 1 6 := fun t => c10248 h t _x8 _x3 _x24
  have h2 : p 1 3 := Classical.byContradiction (fun t => c9023 h _x24 h0 t h1 _x18)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c2297 h h1 _x8 _x18 h0 t _x24)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c10255 h t _x8 _x3 _x24)
  have h5 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h6 : p 1 5 := Classical.byContradiction (fun t => c10253 h t h1 _x8 h5 _x24)
  have h7 : ¬ p 0 6 := fun t => c1150 h t _x4 h3 h2 h6 h4
  have h8 : p 0 5 := Classical.byContradiction (fun t => c9096 h _x24 _x18 h7 t)
  have h9 : ¬ p 1 7 := fun t => c10256 h t h8 _x18 _x8 _x3 _x24
  have h10 : p 2 3 := Classical.byContradiction (fun t => c9029 h h9 t h1 _x24 h0)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c9092 h _x24 t h9 h1)
  have h12 : p 0 1 := Classical.byContradiction (fun t => c9021 h _x24 _x18 h7 h9 t)
  exact c38 h _x4 h12 h6 h11 h10 h3
theorem c10258 (_x18 : ¬ p 2 7) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c10255 h t _x8 _x3 _x24)
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : ¬ p 1 6 := fun t => c10248 h t _x8 _x3 _x24
  have h4 : p 1 5 := Classical.byContradiction (fun t => c10253 h t h3 _x8 h2 _x24)
  have h5 : ¬ p 0 4 := fun t => c10257 h t _x18 _x8 _x3 _x24
  have h6 : p 3 6 := Classical.byContradiction (fun t => c1771 h h5 h2 _x18 h0 t _x24)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c953 h h5 h2 _x18 t h3 _x24)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c965 h t h5 _x24 h3 _x8 _x18)
  exact c1406 h h8 _x3 h6 h1 h4 h7
theorem c10259 (_x7 : p 0 7) (_x4 : ¬ p 0 4) (_x13 : p 1 7) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c10255 h t _x8 _x3 _x24)
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : ¬ p 1 6 := fun t => c10248 h t _x8 _x3 _x24
  have h4 : p 1 5 := Classical.byContradiction (fun t => c10253 h t h3 _x8 h2 _x24)
  have h5 : ¬ p 3 6 := fun t => c1406 h _x7 _x3 t h1 h4 _x13
  have h6 : p 0 5 := Classical.byContradiction (fun t => c10245 h _x7 _x13 h1 h4 t _x8 _x3 _x24)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c9236 h h0 t h5 _x8 h3)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c177 h _x4 h2 _x8 h3 h5 t)
  exact c1244 h h6 _x3 h8 h7 _x13 h4
theorem c10260 (_x4 : ¬ p 0 4) (_x13 : p 1 7) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 2 7 := Classical.byContradiction (fun t => c10258 h t _x8 _x3 _x24)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c10255 h t _x8 _x3 _x24)
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : ¬ p 1 6 := fun t => c10248 h t _x8 _x3 _x24
  have h5 : p 1 5 := Classical.byContradiction (fun t => c10253 h t h4 _x8 h3 _x24)
  have h6 : ¬ p 0 7 := fun t => c10259 h t _x4 _x13 _x8 _x3 _x24
  have h7 : p 3 6 := Classical.byContradiction (fun t => c625 h h6 h3 _x8 h4 t h0)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c937 h h6 h3 _x8 h4 _x24 t)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c9411 h h0 _x4 t _x8 h6)
  have h10 : ¬ p 2 3 := fun t => c2408 h _x13 h5 h2 h7 t h1
  have h11 : ¬ p 3 4 := fun t => c2550 h _x13 h5 h2 h7 t h8
  have h12 : ¬ p 4 5 := fun t => c2510 h _x13 h9 h7 h2 t h8
  exact c9374 h h10 h6 h12 h3 h11
theorem c10261 (_x7 : ¬ p 0 7) (_x4 : p 0 4) (_x13 : p 1 7) (_x18 : p 2 7) (_x26 : p 5 6) (_x12 : ¬ p 1 6) (_x8 : ¬ p 1 2) (_x2 : ¬ p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c10253 h t _x12 _x8 _x2 _x24)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c625 h _x7 _x2 _x8 _x12 t h0)
  have h3 : p 4 7 := Classical.byContradiction (fun t => c937 h _x7 _x2 _x8 _x12 _x24 t)
  have h4 : ¬ p 2 3 := fun t => c2408 h _x13 h1 _x26 h2 t _x18
  have h5 : ¬ p 0 6 := fun t => c1480 h t _x4 h3 _x13 h1 _x26
  exact c661 h _x7 h5 _x12 _x8 h4 h0
theorem c10262 (_x13 : p 1 7) (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 2 7 := Classical.byContradiction (fun t => c10258 h t _x8 _x3 _x24)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c10255 h t _x8 _x3 _x24)
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : ¬ p 1 6 := fun t => c10248 h t _x8 _x3 _x24
  have h5 : p 1 5 := Classical.byContradiction (fun t => c10253 h t h4 _x8 h3 _x24)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c10260 h t _x13 _x8 _x3 _x24)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c10261 h t h6 _x13 h1 h2 h4 _x8 h3 _x24)
  have h8 : ¬ p 3 6 := fun t => c1406 h h7 _x3 t h2 h5 _x13
  have h9 : p 0 5 := Classical.byContradiction (fun t => c10245 h h7 _x13 h2 h5 t _x8 _x3 _x24)
  have h10 : p 4 7 := Classical.byContradiction (fun t => c9236 h h0 t h8 _x8 h4)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c9159 h h8 _x24 t h0)
  have h12 : ¬ p 2 3 := fun t => c580 h h9 _x3 t h1 _x13 h5
  have h13 : ¬ p 1 4 := fun t => c884 h h9 h6 t _x13 h1 h11
  have h14 : ¬ p 0 6 := fun t => c1480 h t h6 h10 _x13 h5 h2
  have h15 : ¬ p 1 3 := fun t => c570 h h7 _x3 t h5 h11 h1
  exact c181 h h14 h3 h12 h15 h13 _x24
theorem c10263 (_x8 : ¬ p 1 2) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 1 6 := fun t => c10248 h t _x8 _x3 _x24
  have h3 : p 5 6 := Classical.byContradiction (fun t => c10255 h t _x8 _x3 _x24)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c10258 h t _x8 _x3 _x24)
  have h5 : ¬ p 1 7 := fun t => c10262 h t _x8 _x3 _x24
  have h6 : p 2 5 := Classical.byContradiction (fun t => c9092 h _x24 t h5 h2)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c9414 h h5 _x24 h1 t h2)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c9232 h _x24 h0 h5 _x8 t)
  exact c1862 h h7 _x3 h8 h3 h6 h4
theorem c10264 (_x21 : p 3 6) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x12 : ¬ p 1 6) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 0 7 := Classical.byContradiction (fun t => c9414 h _x13 _x24 h1 t _x12)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c9092 h _x24 t _x13 _x12)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c9029 h _x13 t _x12 _x24 h0)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c10263 h t _x3 _x24)
  have h6 : ¬ p 0 1 := fun t => c368 h _x3 t h5 h3 _x26 _x21
  have h7 : ¬ p 2 7 := fun t => c1862 h h2 _x3 _x21 _x26 h3 t
  have h8 : p 4 7 := Classical.byContradiction (fun t => c927 h h1 h6 _x12 _x24 t h7)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c9097 h h6 _x13 h1 t)
  exact c1686 h h2 _x3 h4 h3 h9 h8
theorem c10265 (_x18 : ¬ p 2 7) (_x21 : ¬ p 3 6) (_x13 : ¬ p 1 7) (_x12 : ¬ p 1 6) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 2 5 := Classical.byContradiction (fun t => c9092 h _x24 t _x13 _x12)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c9029 h _x13 t _x12 _x24 h0)
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : p 1 5 := Classical.byContradiction (fun t => c9099 h _x24 _x18 _x12 t)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c953 h t h3 _x18 _x13 _x12 _x24)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c9223 h _x12 _x21 _x18 h0 t)
  exact c100 h h5 _x3 h2 h1 h4 h6
theorem c10266 (_x11 : p 1 5) (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x12 : ¬ p 1 6) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 3 6 := fun t => c10264 h t _x26 _x13 _x12 _x3 _x24
  have h2 : p 2 7 := Classical.byContradiction (fun t => c10265 h t h1 _x13 _x12 _x3 _x24)
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : p 0 7 := Classical.byContradiction (fun t => c9414 h _x13 _x24 h3 t _x12)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c9029 h _x13 t _x12 _x24 h0)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c10263 h t _x3 _x24)
  have h7 : ¬ p 0 6 := fun t => c454 h t _x3 h5 h6 _x11 _x26
  have h8 : ¬ p 3 5 := fun t => c582 h h4 _x3 t _x11 h6 h2
  have h9 : p 4 7 := Classical.byContradiction (fun t => c9288 h _x13 h3 _x12 h7 t)
  have h10 : p 3 4 := Classical.byContradiction (fun t => c9356 h h8 _x13 _x24 _x12 t)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c9276 h _x13 h1 h8 h7 t)
  exact c242 h h4 h11 h6 h5 h10 h9
theorem c10267 (_x26 : p 5 6) (_x13 : ¬ p 1 7) (_x12 : ¬ p 1 6) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 0 7 := Classical.byContradiction (fun t => c9414 h _x13 _x24 h1 t _x12)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c10263 h t _x3 _x24)
  have h4 : ¬ p 3 6 := fun t => c10264 h t _x26 _x13 _x12 _x3 _x24
  have h5 : p 2 7 := Classical.byContradiction (fun t => c10265 h t h4 _x13 _x12 _x3 _x24)
  have h6 : ¬ p 1 5 := fun t => c10266 h t _x26 _x13 _x12 _x3 _x24
  have h7 : p 3 4 := Classical.byContradiction (fun t => c9315 h _x12 t _x24 h0 h6)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c9312 h _x24 h4 h6 t h0)
  exact c342 h h2 _x3 h7 h8 h3 h5
theorem c10268 (_x11 : ¬ p 1 5) (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x7 : p 0 7) (_x12 : ¬ p 1 6) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 2 := Classical.byContradiction (fun t => c10263 h t _x3 _x24)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c9315 h _x12 t _x24 h0 _x11)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c9312 h _x24 _x21 _x11 t h0)
  exact c342 h _x7 _x3 h2 h3 h1 _x18
theorem c10270 (_x11 : p 1 5) (_x18 : p 2 7) (_x26 : ¬ p 5 6) (_x7 : p 0 7) (_x16 : p 2 5) (_x14 : p 2 3) (_x13 : ¬ p 1 7) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 2 := Classical.byContradiction (fun t => c10263 h t _x3 _x24)
  have h2 : ¬ p 3 5 := fun t => c582 h _x7 _x3 t _x11 h1 _x18
  have h3 : ¬ p 1 3 := fun t => c570 h _x7 _x3 t _x11 _x16 _x18
  have h4 : p 1 4 := Classical.byContradiction (fun t => c2533 h _x13 t _x24 _x26 h2 h0)
  have h5 : p 4 7 := Classical.byContradiction (fun t => c2501 h _x13 h3 h2 _x26 _x24 t)
  exact c334 h _x7 _x3 _x14 h1 h4 h5
theorem c10271 (_x18 : p 2 7) (_x13 : ¬ p 1 7) (_x12 : ¬ p 1 6) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 5 6 := fun t => c10267 h t _x13 _x12 _x3 _x24
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : p 0 7 := Classical.byContradiction (fun t => c9414 h _x13 _x24 h2 t _x12)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c9092 h _x24 t _x13 _x12)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c9029 h _x13 t _x12 _x24 h0)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c10263 h t _x3 _x24)
  have h7 : ¬ p 1 5 := fun t => c10270 h t _x18 h1 h3 h4 h5 _x13 _x3 _x24
  have h8 : p 3 4 := Classical.byContradiction (fun t => c9315 h _x12 t _x24 h0 h7)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c9320 h _x24 h2 t _x12 h7)
  have h10 : ¬ p 1 4 := fun t => c342 h h3 _x3 h8 t h6 _x18
  have h11 : p 1 3 := Classical.byContradiction (fun t => c8915 h t _x24 h1 h0 h10)
  have h12 : p 0 6 := Classical.byContradiction (fun t => c9041 h h1 h2 h7 t h10)
  have h13 : p 3 5 := Classical.byContradiction (fun t => c2533 h _x13 h10 _x24 h1 t h0)
  have h14 : p 2 6 := Classical.byContradiction (fun t => c8967 h h1 _x13 t h10)
  exact c478 h h12 h9 h13 h11 h6 h14
theorem c10272 (_x13 : ¬ p 1 7) (_x12 : ¬ p 1 6) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 2 := Classical.byContradiction (fun t => c10263 h t _x3 _x24)
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : p 2 5 := Classical.byContradiction (fun t => c9092 h _x24 t _x13 _x12)
  have h4 : ¬ p 5 6 := fun t => c10267 h t _x13 _x12 _x3 _x24
  have h5 : ¬ p 2 7 := fun t => c10271 h t _x13 _x12 _x3 _x24
  have h6 : p 3 5 := Classical.byContradiction (fun t => c8985 h h0 h5 t h4 _x24)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c9012 h _x24 h4 t h2 h5)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c9086 h h4 h5 _x12 t)
  exact c108 h h7 _x3 h6 h3 h1 h8
theorem c10273 (_x26 : ¬ p 5 6) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 7 := Classical.byContradiction (fun t => c10272 h t _x12 _x3 _x24)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c10263 h t _x3 _x24)
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : p 0 7 := Classical.byContradiction (fun t => c9053 h _x26 _x24 h3 t)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c9040 h h0 t _x26 _x24)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c8985 h h0 _x18 t _x26 _x24)
  have h7 : ¬ p 0 5 := fun t => c600 h h4 t h6 h5 h2 h1
  exact c9629 h _x24 _x26 h7 _x18 h3 h6 _x3 _x12
theorem c10274 (_x7 : p 0 7) (_x20 : p 3 5) (_x26 : p 5 6) (_x11 : p 1 5) (_x13 : p 1 7) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 2 := Classical.byContradiction (fun t => c10263 h t _x3 _x24)
  have h2 : ¬ p 2 5 := fun t => c584 h _x7 _x3 _x20 t h1 _x13
  have h3 : ¬ p 3 6 := fun t => c1406 h _x7 _x3 t _x26 _x11 _x13
  exact c9159 h h3 _x24 h2 h0
theorem c10275 (_x20 : p 3 5) (_x10 : p 1 4) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c10273 h t _x18 _x12 _x3 _x24)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c9099 h _x24 _x18 _x12 t)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c10272 h t _x12 _x3 _x24)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c10263 h t _x3 _x24)
  have h5 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h6 : ¬ p 0 7 := fun t => c10274 h t _x20 h1 h2 h3 _x3 _x24
  have h7 : p 3 6 := Classical.byContradiction (fun t => c9026 h _x24 t h6 h0 h5)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c9024 h t _x18 h6 _x24 _x12)
  have h9 : ¬ p 2 6 := fun t => c372 h _x3 h8 h4 t h1 _x20
  have h10 : ¬ p 4 5 := fun t => c1076 h _x3 h8 _x10 t h1 h7
  exact c8943 h h10 _x24 h9 h6 h5
theorem c10276 (_x10 : p 1 4) (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c10273 h t _x18 _x12 _x3 _x24)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c9099 h _x24 _x18 _x12 t)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c10272 h t _x12 _x3 _x24)
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : ¬ p 3 5 := fun t => c10275 h t _x10 _x18 _x12 _x3 _x24
  have h6 : p 3 6 := Classical.byContradiction (fun t => c8984 h h5 _x18 t _x24)
  have h7 : ¬ p 0 7 := fun t => c1406 h t _x3 h6 h1 h2 h3
  have h8 : p 0 1 := Classical.byContradiction (fun t => c9024 h t _x18 h7 _x24 _x12)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c9242 h h7 h0 h4 h5 t)
  exact c1076 h _x3 h8 _x10 h9 h1 h6
theorem c10277 (_x20 : ¬ p 3 5) (_x16 : ¬ p 2 5) (_x6 : p 0 6) (_x1 : p 0 1) (_x7 : ¬ p 0 7) (_x9 : p 1 3) (_x11 : p 1 5) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 2 := Classical.byContradiction (fun t => c10263 h t _x3 _x24)
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : p 0 4 := Classical.byContradiction (fun t => c9211 h h0 _x20 _x7 _x16 t)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c9049 h t h2 _x20 _x7)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c8345 h _x7 _x24 _x20 _x1 t h2 h4 _x11 _x6)
  exact c238 h _x6 h3 h4 _x9 h1 h5
theorem c10278 (_x18 : ¬ p 2 7) (_x12 : ¬ p 1 6) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 7 := Classical.byContradiction (fun t => c10272 h t _x12 _x3 _x24)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c10263 h t _x3 _x24)
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : p 1 5 := Classical.byContradiction (fun t => c9099 h _x24 _x18 _x12 t)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c9023 h _x24 h0 t _x12 _x18)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c10273 h t _x18 _x12 _x3 _x24)
  have h7 : ¬ p 1 4 := fun t => c10276 h t _x18 _x12 _x3 _x24
  have h8 : p 3 6 := Classical.byContradiction (fun t => c9223 h _x12 t _x18 h0 h7)
  have h9 : ¬ p 0 7 := fun t => c1406 h t _x3 h8 h6 h4 h1
  have h10 : p 0 1 := Classical.byContradiction (fun t => c9024 h t _x18 h9 _x24 _x12)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c9286 h _x18 h9 h7 _x12 t)
  have h12 : ¬ p 2 5 := fun t => c368 h _x3 h10 h2 t h6 h8
  have h13 : ¬ p 2 3 := fun t => c454 h h11 _x3 t h2 h4 h6
  have h14 : p 3 5 := Classical.byContradiction (fun t => c10277 h t h12 h11 h10 h9 h5 h4 _x3 _x24)
  have h15 : ¬ p 2 6 := fun t => c372 h _x3 h10 h2 t h6 h14
  have h16 : p 3 4 := Classical.byContradiction (fun t => c1765 h h9 h3 h15 _x24 t h0)
  have h17 : p 4 7 := Classical.byContradiction (fun t => c2339 h _x12 h7 t h0 h13 h15)
  exact c2550 h h1 h4 h6 h8 h16 h17
theorem c10279 (_x11 : p 1 5) (_x7 : ¬ p 0 7) (_x20 : p 3 5) (_x26 : p 5 6) (_x18 : p 2 7) (_x13 : p 1 7) (_x12 : ¬ p 1 6) (_x2 : ¬ p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 3 6 := Classical.byContradiction (fun t => c9026 h _x24 t _x7 h0 _x2)
  have h2 : ¬ p 2 3 := fun t => c2408 h _x13 _x11 _x26 h1 t _x18
  have h3 : ¬ p 2 6 := fun t => c2402 h _x13 _x11 _x20 h1 t _x18
  have h4 : p 0 1 := Classical.byContradiction (fun t => c609 h _x7 t _x12 h3 h2 h0)
  have h5 : p 3 4 := Classical.byContradiction (fun t => c1765 h _x7 _x2 h3 _x24 t h0)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c1805 h _x7 t _x24 h3 h2 h0)
  exact c1090 h h6 h4 _x11 _x26 h1 h5
theorem c10280 (_x7 : ¬ p 0 7) (_x20 : p 3 5) (_x26 : p 5 6) (_x12 : ¬ p 1 6) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 2 7 := Classical.byContradiction (fun t => c10278 h t _x12 _x3 _x24)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c10272 h t _x12 _x3 _x24)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c10263 h t _x3 _x24)
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : ¬ p 1 5 := fun t => c10279 h t _x7 _x20 _x26 h1 h2 _x12 h4 _x24
  have h6 : p 3 4 := Classical.byContradiction (fun t => c9315 h _x12 t _x24 h0 h5)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c9043 h h4 _x7 h5 t)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c8939 h _x12 h4 h5 t _x7)
  exact c2086 h h7 h3 h8 _x26 _x20 h6
theorem c10281 (_x20 : p 3 5) (_x26 : p 5 6) (_x12 : ¬ p 1 6) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 2 7 := Classical.byContradiction (fun t => c10278 h t _x12 _x3 _x24)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c10272 h t _x12 _x3 _x24)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c10263 h t _x3 _x24)
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : p 0 7 := Classical.byContradiction (fun t => c10280 h t _x20 _x26 _x12 _x3 _x24)
  have h6 : ¬ p 2 5 := fun t => c584 h h5 _x3 _x20 t h3 h2
  have h7 : ¬ p 1 5 := fun t => c10274 h h5 _x20 _x26 t h2 _x3 _x24
  have h8 : ¬ p 2 6 := fun t => c1854 h h5 _x3 _x20 _x26 t h1
  have h9 : p 3 6 := Classical.byContradiction (fun t => c9159 h t _x24 h6 h0)
  have h10 : p 1 3 := Classical.byContradiction (fun t => c8929 h h8 t h0 _x12 h6)
  have h11 : p 0 5 := Classical.byContradiction (fun t => c9320 h _x24 h4 t _x12 h7)
  exact c1424 h h5 h11 _x26 h9 h10 h2
theorem c10282 (_x11 : ¬ p 1 5) (_x7 : p 0 7) (_x26 : p 5 6) (_x12 : ¬ p 1 6) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 5 := fun t => c10281 h t _x26 _x12 _x3 _x24
  have h1 : p 2 7 := Classical.byContradiction (fun t => c10278 h t _x12 _x3 _x24)
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : p 0 5 := Classical.byContradiction (fun t => c9320 h _x24 h2 t _x12 _x11)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c10268 h _x11 h1 t _x7 _x12 _x3 _x24)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c9389 h t _x12 _x11 _x24 h0)
  exact c1880 h _x7 h3 _x26 h4 h5 h1
theorem c10283 (_x7 : p 0 7) (_x26 : p 5 6) (_x12 : ¬ p 1 6) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 3 5 := fun t => c10281 h t _x26 _x12 _x3 _x24
  have h2 : p 2 7 := Classical.byContradiction (fun t => c10278 h t _x12 _x3 _x24)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c10272 h t _x12 _x3 _x24)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c10263 h t _x3 _x24)
  have h5 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h6 : p 1 5 := Classical.byContradiction (fun t => c10282 h t _x7 _x26 _x12 _x3 _x24)
  have h7 : ¬ p 3 6 := fun t => c1406 h _x7 _x3 t _x26 h6 h3
  have h8 : ¬ p 0 6 := fun t => c1054 h _x7 t _x26 h6 h4 h2
  have h9 : p 2 5 := Classical.byContradiction (fun t => c9159 h h7 _x24 t h0)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c9234 h _x24 h7 h1 h5 t)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c9222 h h0 h7 h8 h5 t)
  have h12 : ¬ p 0 4 := fun t => c898 h h10 t h11 h3 h4 h9
  have h13 : ¬ p 1 3 := fun t => c570 h _x7 _x3 t h6 h9 h2
  have h14 : ¬ p 2 6 := fun t => c1040 h _x7 h10 _x26 t h4 h3
  have h15 : ¬ p 1 4 := fun t => c906 h _x7 h10 h9 h4 t h11
  exact c201 h h12 h5 h14 h7 h13 h15
theorem c10284 (_x11 : p 1 5) (_x23 : p 4 5) (_x19 : p 3 4) (_x21 : p 3 6) (_x20 : ¬ p 3 5) (_x26 : p 5 6) (_x18 : p 2 7) (_x13 : p 1 7) (_x8 : p 1 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 2 3 := fun t => c2408 h _x13 _x11 _x26 _x21 t _x18
  have h1 : ¬ p 4 7 := fun t => c2550 h _x13 _x11 _x26 _x21 _x19 t
  have h2 : ¬ p 2 6 := fun t => c2078 h _x11 _x8 t _x21 _x19 _x23
  exact c8932 h h0 _x20 h1 _x24 h2
theorem c10285 (_x26 : p 5 6) (_x12 : ¬ p 1 6) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 2 7 := Classical.byContradiction (fun t => c10278 h t _x12 _x3 _x24)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c10272 h t _x12 _x3 _x24)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c10263 h t _x3 _x24)
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : ¬ p 3 5 := fun t => c10281 h t _x26 _x12 _x3 _x24
  have h6 : ¬ p 0 7 := fun t => c10283 h t _x26 _x12 _x3 _x24
  have h7 : p 3 6 := Classical.byContradiction (fun t => c9026 h _x24 t h6 h0 h4)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c9049 h t h4 h5 h6)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c9242 h h6 h0 h4 h5 t)
  have h10 : ¬ p 1 5 := fun t => c10284 h t h9 h8 h7 h5 _x26 h1 h2 h3 _x24
  have h11 : p 0 5 := Classical.byContradiction (fun t => c9320 h _x24 h4 t _x12 h10)
  have h12 : p 4 7 := Classical.byContradiction (fun t => c2543 h _x12 h10 h5 h0 t _x24)
  have h13 : p 2 3 := Classical.byContradiction (fun t => c9389 h t _x12 h10 _x24 h5)
  exact c1690 h h11 _x3 h13 h1 h12 h9
theorem c10286 (_x11 : ¬ p 1 5) (_x20 : ¬ p 3 5) (_x12 : ¬ p 1 6) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 5 6 := fun t => c10285 h t _x12 _x3 _x24
  have h2 : p 2 7 := Classical.byContradiction (fun t => c10278 h t _x12 _x3 _x24)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c10263 h t _x3 _x24)
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : p 3 4 := Classical.byContradiction (fun t => c9315 h _x12 t _x24 h0 _x11)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c9098 h _x24 t _x11 h4 h1)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c2543 h _x12 _x11 _x20 h0 t _x24)
  exact c252 h _x3 h6 h3 h2 h7 h5
theorem c10287 (_x5 : ¬ p 0 5) (_x7 : p 0 7) (_x26 : ¬ p 5 6) (_x18 : p 2 7) (_x12 : ¬ p 1 6) (_x8 : p 1 2) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 3 4 := Classical.byContradiction (fun t => c9050 h t h1 h0 _x5)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c9042 h _x26 h1 t _x12 _x5)
  exact c342 h _x7 _x3 h2 h3 _x8 _x18
theorem c10288 (_x12 : ¬ p 1 6) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 2 := Classical.byContradiction (fun t => c10263 h t _x3 _x24)
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : p 1 7 := Classical.byContradiction (fun t => c10272 h t _x12 _x3 _x24)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c10278 h t _x12 _x3 _x24)
  have h5 : ¬ p 5 6 := fun t => c10285 h t _x12 _x3 _x24
  have h6 : p 0 7 := Classical.byContradiction (fun t => c9053 h h5 _x24 h2 t)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c9040 h h0 t h5 _x24)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c10287 h t h6 h5 h4 _x12 h1 _x3)
  have h9 : ¬ p 1 5 := fun t => c580 h h8 _x3 h7 h4 h3 t
  have h10 : ¬ p 3 5 := fun t => c600 h h6 h8 t h7 h1 h3
  exact c10286 h h9 h10 _x12 _x3 _x24
theorem c10289 (_x11 : ¬ p 1 5) (_x26 : ¬ p 5 6) (_x18 : p 2 7) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 6 := Classical.byContradiction (fun t => c10288 h t _x3 _x24)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c10263 h t _x3 _x24)
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : p 0 7 := Classical.byContradiction (fun t => c9053 h _x26 _x24 h3 t)
  have h5 : ¬ p 3 6 := fun t => c654 h h4 _x3 t h1 h2 _x18
  have h6 : p 2 5 := Classical.byContradiction (fun t => c9159 h h5 _x24 t h0)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c9040 h h0 t _x26 _x24)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c9098 h _x24 t _x11 h3 _x26)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c9312 h _x24 h5 _x11 t h0)
  have h10 : ¬ p 4 5 := fun t => c810 h h4 h8 h9 t h6 _x18
  have h11 : ¬ p 3 4 := fun t => c270 h h4 h8 h9 t h7 _x18
  have h12 : ¬ p 4 7 := fun t => c274 h _x3 h8 h9 t _x18 h7
  have h13 : p 1 7 := Classical.byContradiction (fun t => c2545 h t _x11 h10 _x24 h5 h0)
  have h14 : p 0 6 := Classical.byContradiction (fun t => c10052 h _x26 h12 t h11)
  exact c652 h h14 _x3 h7 _x18 h13 h1
theorem c10290 (_x11 : p 1 5) (_x7 : p 0 7) (_x18 : p 2 7) (_x24 : ¬ p 4 6) (_x26 : ¬ p 5 6) (_x14 : p 2 3) (_x16 : p 2 5) (_x3 : p 0 3) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c10270 h _x11 _x18 _x26 _x7 _x16 _x14 t _x3 _x24)
  exact c578 h _x7 _x3 _x14 _x16 _x11 h0
theorem c10291 (_x26 : ¬ p 5 6) (_x18 : p 2 7) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 6 := Classical.byContradiction (fun t => c10288 h t _x3 _x24)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c10263 h t _x3 _x24)
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : p 0 7 := Classical.byContradiction (fun t => c9053 h _x26 _x24 h3 t)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c9040 h h0 t _x26 _x24)
  have h6 : ¬ p 3 6 := fun t => c654 h h4 _x3 t h1 h2 _x18
  have h7 : p 2 5 := Classical.byContradiction (fun t => c9159 h h6 _x24 t h0)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c10289 h t _x26 _x18 _x3 _x24)
  exact c10290 h h8 h4 _x18 _x24 _x26 h5 h7 _x3
theorem c10292 (_x7 : p 0 7) (_x11 : p 1 5) (_x18 : p 2 7) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c10291 h t _x18 _x3 _x24)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c10288 h t _x3 _x24)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c10263 h t _x3 _x24)
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : ¬ p 3 6 := fun t => c654 h _x7 _x3 t h1 h2 _x18
  have h5 : ¬ p 0 5 := fun t => c1038 h _x7 t h0 h1 h2 _x18
  have h6 : ¬ p 3 5 := fun t => c582 h _x7 _x3 t _x11 h2 _x18
  exact c9234 h _x24 h4 h6 h3 h5
theorem c10293 (_x5 : ¬ p 0 5) (_x11 : p 1 5) (_x18 : p 2 7) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 0 7 := fun t => c10292 h t _x11 _x18 _x3 _x24
  have h3 : p 3 6 := Classical.byContradiction (fun t => c9026 h _x24 t h2 h0 h1)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c10291 h t _x18 _x3 _x24)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c10288 h t _x3 _x24)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c10263 h t _x3 _x24)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c9050 h t h1 h0 _x5)
  have h8 : ¬ p 4 7 := fun t => c2302 h h5 h6 _x18 t h7 h3
  have h9 : p 3 5 := Classical.byContradiction (fun t => c9399 h _x5 h8 h0 h1 t)
  have h10 : p 2 6 := Classical.byContradiction (fun t => c8944 h _x5 _x24 t h8 h1)
  have h11 : ¬ p 1 7 := fun t => c2402 h t _x11 h9 h3 h10 _x18
  have h12 : ¬ p 1 4 := fun t => c2086 h t h6 h10 h4 h9 h7
  exact c9044 h h11 h1 _x5 h12
theorem c10294 (_x11 : p 1 5) (_x18 : p 2 7) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c10291 h t _x18 _x3 _x24)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c10288 h t _x3 _x24)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c10263 h t _x3 _x24)
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : ¬ p 0 7 := fun t => c10292 h t _x11 _x18 _x3 _x24
  have h6 : p 3 6 := Classical.byContradiction (fun t => c9026 h _x24 t h5 h0 h4)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c10293 h t _x11 _x18 _x3 _x24)
  have h8 : ¬ p 2 6 := fun t => c468 h h7 _x3 h6 t h3 _x11
  have h9 : ¬ p 2 3 := fun t => c456 h h7 _x3 t h3 h2 h1
  have h10 : p 3 4 := Classical.byContradiction (fun t => c1765 h h5 h4 h8 _x24 t h0)
  have h11 : p 0 4 := Classical.byContradiction (fun t => c1805 h h5 t _x24 h8 h9 h0)
  exact c1156 h h7 h11 h10 h6 h2 _x11
theorem c10295 (_x5 : p 0 5) (_x10 : p 1 4) (_x7 : ¬ p 0 7) (_x21 : p 3 6) (_x26 : p 5 6) (_x12 : p 1 6) (_x8 : p 1 2) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 2 5 := fun t => c466 h _x5 _x3 _x21 _x12 _x8 t
  have h3 : ¬ p 3 4 := fun t => c1120 h _x5 _x3 t _x10 _x12 _x26
  have h4 : ¬ p 4 5 := fun t => c1134 h _x5 _x3 _x21 _x12 _x10 t
  exact c1661 h _x7 h1 h2 h4 h3 h0
theorem c10296 (_x21 : p 3 6) (_x18 : p 2 7) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 1 5 := fun t => c10294 h t _x18 _x3 _x24
  have h2 : p 5 6 := Classical.byContradiction (fun t => c10291 h t _x18 _x3 _x24)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c10288 h t _x3 _x24)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c10263 h t _x3 _x24)
  have h5 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h6 : ¬ p 0 7 := fun t => c654 h t _x3 _x21 h3 h4 _x18
  have h7 : p 1 4 := Classical.byContradiction (fun t => c9043 h h5 h6 h1 t)
  have h8 : ¬ p 0 5 := fun t => c10295 h t h7 h6 _x21 h2 h3 h4 _x3
  have h9 : p 3 4 := Classical.byContradiction (fun t => c9050 h t h5 h0 h8)
  have h10 : ¬ p 4 7 := fun t => c2302 h h3 h4 _x18 t h9 _x21
  have h11 : p 3 5 := Classical.byContradiction (fun t => c9399 h h8 h10 h0 h5 t)
  have h12 : p 2 6 := Classical.byContradiction (fun t => c8944 h h8 _x24 t h10 h5)
  exact c2086 h h7 h4 h12 h2 h11 h9
theorem c10297 (_x18 : p 2 7) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 6 := Classical.byContradiction (fun t => c10288 h t _x3 _x24)
  have h2 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h3 : p 5 6 := Classical.byContradiction (fun t => c10291 h t _x18 _x3 _x24)
  have h4 : ¬ p 1 5 := fun t => c10294 h t _x18 _x3 _x24
  have h5 : ¬ p 3 6 := fun t => c10296 h t _x18 _x3 _x24
  have h6 : p 2 5 := Classical.byContradiction (fun t => c9159 h h5 _x24 t h0)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c9026 h _x24 h5 t h0 h2)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c9312 h _x24 h5 h4 t h0)
  have h9 : ¬ p 0 1 := fun t => c998 h h7 t h1 h3 h6 _x18
  have h10 : ¬ p 4 7 := fun t => c2464 h h1 h8 t _x18 h6 h3
  exact c9093 h h9 h2 h4 h10
theorem c10298 (_x21 : ¬ p 3 6) (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 2 7 := fun t => c10297 h t _x3 _x24
  have h2 : p 1 6 := Classical.byContradiction (fun t => c10288 h t _x3 _x24)
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : p 3 5 := Classical.byContradiction (fun t => c8984 h t h1 _x21 _x24)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c1771 h t h3 h1 h0 _x21 _x24)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c9312 h _x24 _x21 _x11 t h0)
  exact c1132 h h5 _x3 h4 _x26 h2 h6
theorem c10299 (_x20 : p 3 5) (_x10 : p 1 4) (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 3 6 := Classical.byContradiction (fun t => c10298 h t _x11 _x26 _x3 _x24)
  have h2 : ¬ p 2 7 := fun t => c10297 h t _x3 _x24
  have h3 : p 1 6 := Classical.byContradiction (fun t => c10288 h t _x3 _x24)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c10263 h t _x3 _x24)
  have h5 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h6 : ¬ p 0 4 := fun t => c1132 h t _x3 _x20 _x26 h3 _x10
  have h7 : p 0 1 := Classical.byContradiction (fun t => c9304 h h6 h2 _x11 t)
  have h8 : ¬ p 2 5 := fun t => c368 h _x3 h7 h4 t _x26 h1
  have h9 : ¬ p 2 6 := fun t => c372 h _x3 h7 h4 t _x26 _x20
  have h10 : p 3 4 := Classical.byContradiction (fun t => c9131 h h8 h6 t h5 h0)
  have h11 : p 0 5 := Classical.byContradiction (fun t => c8994 h _x24 h6 h2 h9 t)
  exact c1120 h h11 _x3 h10 _x10 h3 _x26
theorem c10300 (_x10 : p 1 4) (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 3 6 := Classical.byContradiction (fun t => c10298 h t _x11 _x26 _x3 _x24)
  have h2 : ¬ p 2 7 := fun t => c10297 h t _x3 _x24
  have h3 : p 1 2 := Classical.byContradiction (fun t => c10263 h t _x3 _x24)
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : ¬ p 3 5 := fun t => c10299 h t _x10 _x11 _x26 _x3 _x24
  have h6 : p 0 1 := Classical.byContradiction (fun t => c511 h h4 t _x11 h5 h0 h2)
  have h7 : ¬ p 4 5 := fun t => c1076 h _x3 h6 _x10 t _x26 h1
  have h8 : p 2 6 := Classical.byContradiction (fun t => c2635 h h2 t _x24 h7 h5 h0)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c1671 h t h4 h2 h0 h5 h7)
  exact c228 h h9 _x3 h1 h8 h3 _x10
theorem c10301 (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 2 7 := fun t => c10297 h t _x3 _x24
  have h2 : p 1 6 := Classical.byContradiction (fun t => c10288 h t _x3 _x24)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c10263 h t _x3 _x24)
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : ¬ p 1 4 := fun t => c10300 h t _x11 _x26 _x3 _x24
  have h6 : p 0 7 := Classical.byContradiction (fun t => c9043 h h4 t _x11 h5)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c9085 h t h0 h5 _x11)
  have h8 : p 3 5 := Classical.byContradiction (fun t => c8998 h h0 h1 t _x11 h5)
  have h9 : ¬ p 1 7 := fun t => c1398 h h6 _x3 h8 _x26 h2 t
  have h10 : ¬ p 0 5 := fun t => c456 h t _x3 h7 h3 h2 _x26
  exact c9044 h h9 h4 h10 h5
theorem c10302 (_x5 : ¬ p 0 5) (_x20 : p 3 5) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c10301 h t _x26 _x3 _x24)
  have h2 : ¬ p 2 7 := fun t => c10297 h t _x3 _x24
  have h3 : p 1 6 := Classical.byContradiction (fun t => c10288 h t _x3 _x24)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c10263 h t _x3 _x24)
  have h5 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h6 : p 3 4 := Classical.byContradiction (fun t => c9050 h t h5 h0 _x5)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c9096 h _x24 h2 t _x5)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c9044 h t h5 _x5 _x10)
  have h9 : ¬ p 4 7 := fun t => c2566 h h8 h3 _x26 _x20 h6 t
  have h10 : ¬ p 2 6 := fun t => c462 h h7 _x3 _x20 h1 h4 t
  exact c8944 h _x5 _x24 h10 h9 h5
theorem c10303 (_x6 : p 0 6) (_x9 : p 1 3) (_x18 : ¬ p 2 7) (_x7 : ¬ p 0 7) (_x24 : ¬ p 4 6) (_x2 : ¬ p 0 2) (_x12 : p 1 6) (_x17 : ¬ p 2 6) (_x11 : p 1 5) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 3 4 := fun t => c8306 h _x17 _x7 _x2 _x9 t _x24 _x18 _x12 _x11 _x6
  exact c1765 h _x7 _x2 _x17 _x24 h1 h0
theorem c10304 (_x7 : ¬ p 0 7) (_x14 : ¬ p 2 3) (_x5 : p 0 5) (_x10 : ¬ p 1 4) (_x11 : p 1 5) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 2 7 := fun t => c10297 h t _x3 _x24
  have h2 : p 1 6 := Classical.byContradiction (fun t => c10288 h t _x3 _x24)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c10263 h t _x3 _x24)
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : p 3 6 := Classical.byContradiction (fun t => c9026 h _x24 t _x7 h0 h4)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c9407 h h0 h4 _x10 _x7 t)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c9284 h h0 _x14 t _x7 _x24)
  have h8 : ¬ p 2 6 := fun t => c468 h _x5 _x3 h5 t h3 _x11
  exact c10303 h h7 h6 h1 _x7 _x24 h4 h2 h8 _x11
theorem c10305 (_x20 : p 3 5) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c10301 h t _x26 _x3 _x24)
  have h2 : ¬ p 2 7 := fun t => c10297 h t _x3 _x24
  have h3 : p 1 6 := Classical.byContradiction (fun t => c10288 h t _x3 _x24)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c10263 h t _x3 _x24)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c10302 h t _x20 _x10 _x26 _x3 _x24)
  have h6 : ¬ p 2 3 := fun t => c456 h h5 _x3 t h4 h3 _x26
  have h7 : p 0 7 := Classical.byContradiction (fun t => c10304 h t h6 h5 _x10 h1 _x3 _x24)
  have h8 : ¬ p 1 7 := fun t => c10274 h h7 _x20 _x26 h1 t _x3 _x24
  have h9 : p 3 6 := Classical.byContradiction (fun t => c2335 h h8 _x10 _x24 t h6 h2)
  have h10 : p 2 6 := Classical.byContradiction (fun t => c2333 h h8 _x10 _x24 t h6 h0)
  exact c468 h h5 _x3 h9 h10 h4 h1
theorem c10306 (_x5 : ¬ p 0 5) (_x20 : ¬ p 3 5) (_x10 : ¬ p 1 4) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 2 7 := fun t => c10297 h t _x3 _x24
  have h2 : p 3 6 := Classical.byContradiction (fun t => c8984 h _x20 h1 t _x24)
  have h3 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h4 : p 3 4 := Classical.byContradiction (fun t => c9050 h t h3 h0 _x5)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c9096 h _x24 h1 t _x5)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c9066 h h1 t _x5 _x10)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c9399 h _x5 t h0 h3 _x20)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c9044 h t h3 _x5 _x10)
  exact c1318 h h5 h6 h8 h7 h4 h2
theorem c10307 (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c10301 h t _x26 _x3 _x24)
  have h1 : ¬ p 2 7 := fun t => c10297 h t _x3 _x24
  have h2 : p 1 6 := Classical.byContradiction (fun t => c10288 h t _x3 _x24)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c10263 h t _x3 _x24)
  have h4 : ¬ p 3 5 := fun t => c10305 h t _x10 _x26 _x3 _x24
  have h5 : p 3 6 := Classical.byContradiction (fun t => c8984 h h4 h1 t _x24)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c10306 h t h4 _x10 _x3 _x24)
  have h7 : ¬ p 2 3 := fun t => c456 h h6 _x3 t h3 h2 _x26
  have h8 : p 1 7 := Classical.byContradiction (fun t => c9084 h t h7 h4 _x10)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c10304 h t h7 h6 _x10 h0 _x3 _x24)
  exact c1406 h h9 _x3 h5 _x26 h0 h8
theorem c10308 (_x20 : ¬ p 3 5) (_x26 : p 5 6) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c10307 h t _x26 _x3 _x24)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c10301 h t _x26 _x3 _x24)
  have h3 : ¬ p 2 7 := fun t => c10297 h t _x3 _x24
  have h4 : p 1 6 := Classical.byContradiction (fun t => c10288 h t _x3 _x24)
  have h5 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h6 : p 3 6 := Classical.byContradiction (fun t => c8984 h _x20 h3 t _x24)
  have h7 : ¬ p 0 4 := fun t => c1140 h t _x3 h6 _x26 h2 h1
  have h8 : p 0 5 := Classical.byContradiction (fun t => c9402 h h7 _x20 t h0 h3)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c9007 h _x20 h7 t h5 h3)
  exact c1120 h h8 _x3 h9 h1 h4 _x26
theorem c10309 (_x5 : p 0 5) (_x21 : p 3 6) (_x4 : ¬ p 0 4) (_x10 : p 1 4) (_x26 : p 5 6) (_x12 : p 1 6) (_x8 : p 1 2) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 2 3 := fun t => c456 h _x5 _x3 t _x8 _x12 _x26
  have h3 : ¬ p 4 5 := fun t => c1134 h _x5 _x3 _x21 _x12 _x10 t
  exact c9141 h h3 _x4 h1 h0 h2
theorem c10310 (_x26 : p 5 6) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 2 7 := fun t => c10297 h t _x3 _x24
  have h2 : p 1 6 := Classical.byContradiction (fun t => c10288 h t _x3 _x24)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c10263 h t _x3 _x24)
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : p 1 5 := Classical.byContradiction (fun t => c10301 h t _x26 _x3 _x24)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c10307 h t _x26 _x3 _x24)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c10308 h t _x26 _x3 _x24)
  have h8 : ¬ p 0 4 := fun t => c1132 h t _x3 h7 _x26 h2 h6
  have h9 : p 3 6 := Classical.byContradiction (fun t => c1771 h h8 h4 h1 h0 t _x24)
  have h10 : ¬ p 0 5 := fun t => c10309 h t h9 h8 h6 _x26 h2 h3 _x3
  have h11 : p 3 4 := Classical.byContradiction (fun t => c9050 h t h4 h0 h10)
  have h12 : p 0 6 := Classical.byContradiction (fun t => c9096 h _x24 h1 t h10)
  exact c1118 h h12 _x3 h11 h6 h5 _x26
theorem c10311 (_x10 : p 1 4) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : ¬ p 2 7 := fun t => c10297 h t _x3 _x24
  have h3 : ¬ p 5 6 := fun t => c10310 h t _x3 _x24
  have h4 : p 0 4 := Classical.byContradiction (fun t => c9012 h _x24 h3 t h1 h2)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c8985 h h0 h2 t h3 _x24)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c9040 h h0 t h3 _x24)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c9053 h h3 _x24 h1 t)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c10288 h t _x3 _x24)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c10263 h t _x3 _x24)
  have h10 : ¬ p 4 7 := fun t => c334 h h7 _x3 h6 h9 _x10 t
  have h11 : ¬ p 0 5 := fun t => c110 h t h4 _x10 h9 h6 h5
  have h12 : ¬ p 2 6 := fun t => c220 h h4 _x3 h6 t h8 _x10
  exact c8944 h h11 _x24 h12 h10 h1
theorem c10312 (_x5 : ¬ p 0 5) (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 1 4 := fun t => c10311 h t _x3 _x24
  have h2 : ¬ p 5 6 := fun t => c10310 h t _x3 _x24
  have h3 : ¬ p 2 7 := fun t => c10297 h t _x3 _x24
  have h4 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h5 : p 3 4 := Classical.byContradiction (fun t => c9050 h t h4 h0 _x5)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c9096 h _x24 h3 t _x5)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c9066 h h3 t _x5 h1)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1843 h _x5 h4 h3 h0 t h2)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c1915 h _x5 h4 h3 t _x24 h2)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c9044 h t h4 _x5 h1)
  exact c1318 h h6 h7 h10 h9 h5 h8
theorem c10313 (_x3 : p 0 3) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h2 : p 1 2 := Classical.byContradiction (fun t => c10263 h t _x3 _x24)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c10288 h t _x3 _x24)
  have h4 : ¬ p 2 7 := fun t => c10297 h t _x3 _x24
  have h5 : ¬ p 5 6 := fun t => c10310 h t _x3 _x24
  have h6 : p 0 7 := Classical.byContradiction (fun t => c9053 h h5 _x24 h1 t)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c9040 h h0 t h5 _x24)
  have h8 : p 3 5 := Classical.byContradiction (fun t => c8985 h h0 h4 t h5 _x24)
  have h9 : ¬ p 1 4 := fun t => c10311 h t _x3 _x24
  have h10 : p 0 5 := Classical.byContradiction (fun t => c10312 h t _x3 _x24)
  have h11 : ¬ p 1 7 := fun t => c600 h h6 h10 h8 h7 h2 t
  have h12 : ¬ p 0 6 := fun t => c480 h t h10 h8 h7 h2 h3
  exact c951 h h12 h1 h4 h11 h9 _x24
theorem c10314 (_x26 : ¬ p 5 6) (_x18 : ¬ p 2 7) (_x2 : ¬ p 0 2) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h2 : p 0 1 := Classical.byContradiction (fun t => c9119 h h0 _x18 h1 _x10 t)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 _x2 t h1)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c9134 h _x24 _x26 h0 h1 t)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c9048 h _x24 _x26 _x2 t h1)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c9040 h h0 t _x26 _x24)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c9419 h _x24 _x26 _x18 _x10 t)
  exact c4 h h4 h2 h7 h6 h5 h3
theorem c10315 (_x18 : ¬ p 2 7) (_x2 : ¬ p 0 2) (_x5 : p 0 5) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h2 : p 1 7 := Classical.byContradiction (fun t => c9106 h h0 t h1 _x10 _x2)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 _x2 t h1)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c9030 h h0 _x18 h1 t _x24)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c9119 h h0 _x18 h1 _x10 t)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c10314 h t _x18 _x2 _x10 _x24)
  have h7 : ¬ p 4 7 := fun t => c1458 h h4 h5 h2 t h3 h6
  have h8 : p 2 6 := Classical.byContradiction (fun t => c1767 h h1 _x2 t _x24 h7 h0)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c295 h h1 _x2 t _x10 h7 h0)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c9052 h _x2 h1 t h7)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c1775 h h1 _x2 _x18 h7 _x24 t)
  exact c370 h _x5 h5 h9 h8 h11 h10
theorem c10316 (_x1 : p 0 1) (_x8 : p 1 2) (_x26 : p 5 6) (_x18 : p 2 7) (_x13 : p 1 7) (_x2 : ¬ p 0 2) (_x5 : p 0 5) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h2 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 _x2 t h1)
  have h3 : ¬ p 4 7 := fun t => c802 h _x5 _x1 _x8 _x18 t h2
  have h4 : ¬ p 2 6 := fun t => c1004 h _x5 _x1 _x13 _x18 t _x26
  exact c1767 h h1 _x2 h4 _x24 h3 h0
theorem c10317 (_x25 : ¬ p 4 7) (_x1 : ¬ p 0 1) (_x20 : p 3 5) (_x26 : p 5 6) (_x18 : p 2 7) (_x13 : p 1 7) (_x2 : ¬ p 0 2) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h2 : p 2 6 := Classical.byContradiction (fun t => c1767 h h1 _x2 t _x24 _x25 h0)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c9118 h h0 t _x1 _x2 _x25)
  exact c2382 h _x13 h3 _x20 _x26 h2 _x18
theorem c10318 (_x8 : p 1 2) (_x20 : p 3 5) (_x26 : p 5 6) (_x18 : p 2 7) (_x13 : p 1 7) (_x2 : ¬ p 0 2) (_x5 : p 0 5) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h2 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 _x2 t h1)
  have h3 : ¬ p 0 1 := fun t => c10316 h t _x8 _x26 _x18 _x13 _x2 _x5 _x24
  have h4 : p 4 7 := Classical.byContradiction (fun t => c10317 h t h3 _x20 _x26 _x18 _x13 _x2 _x24)
  have h5 : ¬ p 1 6 := fun t => c2442 h t _x8 _x18 h4 h2 _x26
  have h6 : ¬ p 1 3 := fun t => c2204 h t _x8 _x18 h4 h2 _x20
  exact c9022 h _x24 h6 _x2 h5 h1
theorem c10319 (_x20 : p 3 5) (_x26 : p 5 6) (_x2 : ¬ p 0 2) (_x5 : p 0 5) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 2 7 := Classical.byContradiction (fun t => c10315 h t _x2 _x5 _x10 _x24)
  have h2 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h3 : p 1 7 := Classical.byContradiction (fun t => c9106 h h0 t h2 _x10 _x2)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 _x2 t h2)
  have h5 : ¬ p 1 2 := fun t => c10318 h t _x20 _x26 h1 h3 _x2 _x5 _x24
  have h6 : p 1 5 := Classical.byContradiction (fun t => c9005 h h0 h5 _x2 t h2)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c295 h h2 _x2 h5 _x10 t h0)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c175 h h2 _x2 h5 _x10 _x24 t)
  have h9 : ¬ p 1 6 := fun t => c2560 h h3 t h8 _x20 h4 h7
  have h10 : ¬ p 3 4 := fun t => c2550 h h3 h6 _x26 h8 t h7
  exact c179 h h2 _x2 h5 h9 _x24 h10
theorem c10320 (_x8 : ¬ p 1 2) (_x26 : p 5 6) (_x2 : ¬ p 0 2) (_x5 : p 0 5) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h2 : ¬ p 3 5 := fun t => c10319 h t _x26 _x2 _x5 _x10 _x24
  have h3 : p 1 5 := Classical.byContradiction (fun t => c9396 h h2 _x2 _x10 t h1)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c9052 h _x2 h1 h2 t)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c10315 h t _x2 _x5 _x10 _x24)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c9106 h h0 t h1 _x10 _x2)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 _x2 t h1)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c175 h h1 _x2 _x8 _x10 _x24 t)
  have h9 : ¬ p 2 3 := fun t => c2408 h h6 h3 _x26 h8 t h5
  have h10 : ¬ p 1 3 := fun t => c2510 h h6 t h8 _x26 h7 h4
  have h11 : p 0 6 := Classical.byContradiction (fun t => c213 h t h1 h9 _x8 _x10 _x24)
  have h12 : p 2 6 := Classical.byContradiction (fun t => c203 h h1 _x2 t _x24 _x10 h10)
  exact c1032 h h11 _x5 h3 h6 h5 h12
theorem c10321 (_x26 : p 5 6) (_x2 : ¬ p 0 2) (_x5 : p 0 5) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 2 7 := Classical.byContradiction (fun t => c10315 h t _x2 _x5 _x10 _x24)
  have h2 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h3 : p 1 7 := Classical.byContradiction (fun t => c9106 h h0 t h2 _x10 _x2)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 _x2 t h2)
  have h5 : ¬ p 3 5 := fun t => c10319 h t _x26 _x2 _x5 _x10 _x24
  have h6 : p 4 7 := Classical.byContradiction (fun t => c9052 h _x2 h2 h5 t)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c9396 h h5 _x2 _x10 t h2)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c10320 h t _x26 _x2 _x5 _x10 _x24)
  have h9 : ¬ p 0 1 := fun t => c10316 h t h8 _x26 h1 h3 _x2 _x5 _x24
  have h10 : ¬ p 1 6 := fun t => c2442 h t h8 h1 h6 h4 _x26
  have h11 : ¬ p 2 6 := fun t => c2438 h h3 h8 t _x26 h4 h6
  have h12 : ¬ p 0 4 := fun t => c900 h _x5 t h6 h1 h8 h7
  have h13 : p 1 3 := Classical.byContradiction (fun t => c9022 h _x24 t _x2 h10 h2)
  have h14 : p 3 4 := Classical.byContradiction (fun t => c9342 h t h10 h2 h11 h9)
  exact c8341 h h6 h12 _x5 h1 _x24 h11 h13 h14 h7
theorem c10322 (_x2 : ¬ p 0 2) (_x5 : p 0 5) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h2 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 _x2 t h1)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c10315 h t _x2 _x5 _x10 _x24)
  have h4 : ¬ p 5 6 := fun t => c10321 h t _x2 _x5 _x10 _x24
  have h5 : p 0 4 := Classical.byContradiction (fun t => c9134 h _x24 h4 h0 h1 t)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c9048 h _x24 h4 _x2 t h1)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c9053 h h4 _x24 _x2 t)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c9040 h h0 t h4 _x24)
  exact c1736 h h7 h5 h2 h6 h8 h3
theorem c10323 (_x20 : p 3 5) (_x23 : p 4 5) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x18 : p 2 7) (_x2 : p 0 2) (_x5 : p 0 5) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h2 : p 0 4 := Classical.byContradiction (fun t => c9134 h _x24 _x26 h0 h1 t)
  have h3 : ¬ p 1 7 := fun t => c558 h _x5 _x2 _x18 t _x9 _x20
  have h4 : ¬ p 1 2 := fun t => c52 h h2 _x2 t _x9 _x20 _x23
  exact c9079 h h3 _x24 h4 _x26
theorem c10324 (_x23 : p 4 5) (_x26 : ¬ p 5 6) (_x18 : p 2 7) (_x5 : p 0 5) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c8915 h t _x24 _x26 h0 _x10)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c9040 h h0 t _x26 _x24)
  have h3 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h4 : p 0 4 := Classical.byContradiction (fun t => c9134 h _x24 _x26 h0 h3 t)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c10322 h t _x5 _x10 _x24)
  have h6 : ¬ p 1 5 := fun t => c64 h h4 h5 h2 h1 t _x23
  have h7 : p 3 6 := Classical.byContradiction (fun t => c9312 h _x24 t h6 _x10 h0)
  have h8 : ¬ p 3 5 := fun t => c10323 h t _x23 h1 _x26 _x18 h5 _x5 _x24
  have h9 : p 0 1 := Classical.byContradiction (fun t => c1079 h h3 t _x10 _x24 _x26 h8)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c2533 h t _x10 _x24 _x26 h8 h0)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c1125 h t h3 h8 h6 _x10 _x24)
  exact c618 h h11 h9 h10 _x18 h2 h7
theorem c10325 (_x20 : ¬ p 3 5) (_x25 : ¬ p 4 7) (_x6 : p 0 6) (_x26 : ¬ p 5 6) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c8915 h t _x24 _x26 h0 _x10)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c9040 h h0 t _x26 _x24)
  have h3 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h4 : p 1 6 := Classical.byContradiction (fun t => c2535 h t _x10 _x25 h0 _x20 _x26)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1973 h t h3 _x20 _x26 _x24 _x25)
  exact c664 h h5 _x6 h4 h1 h2 _x18
theorem c10326 (_x26 : ¬ p 5 6) (_x18 : p 2 7) (_x5 : p 0 5) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 0 2 := Classical.byContradiction (fun t => c10322 h t _x5 _x10 _x24)
  have h2 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h3 : p 0 4 := Classical.byContradiction (fun t => c9134 h _x24 _x26 h0 h2 t)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c9040 h h0 t _x26 _x24)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c8915 h t _x24 _x26 h0 _x10)
  have h6 : ¬ p 4 5 := fun t => c10324 h t _x26 _x18 _x5 _x10 _x24
  have h7 : p 0 1 := Classical.byContradiction (fun t => c9339 h h6 t h2 h0 _x10)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c9268 h _x24 h0 h2 h6 t)
  have h9 : ¬ p 4 7 := fun t => c256 h h3 h7 h5 h4 _x18 t
  have h10 : p 3 5 := Classical.byContradiction (fun t => c10325 h t h9 h8 _x26 _x18 _x10 _x24)
  have h11 : ¬ p 1 7 := fun t => c558 h _x5 h1 _x18 t h5 h10
  have h12 : p 1 2 := Classical.byContradiction (fun t => c9079 h h11 _x24 t _x26)
  have h13 : p 2 6 := Classical.byContradiction (fun t => c8967 h _x26 h11 t _x10)
  have h14 : p 3 6 := Classical.byContradiction (fun t => c2525 h h11 _x10 h6 _x26 t h0)
  exact c370 h _x5 h7 h12 h13 h14 h10
theorem c10327 (_x9 : p 1 3) (_x20 : p 3 5) (_x1 : p 0 1) (_x23 : ¬ p 4 5) (_x26 : p 5 6) (_x18 : p 2 7) (_x2 : p 0 2) (_x5 : p 0 5) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h2 : p 0 6 := Classical.byContradiction (fun t => c9268 h _x24 h0 h1 _x23 t)
  have h3 : ¬ p 1 7 := fun t => c558 h _x5 _x2 _x18 t _x9 _x20
  have h4 : ¬ p 2 6 := fun t => c380 h _x2 _x1 _x9 _x20 _x26 t
  have h5 : ¬ p 1 2 := fun t => c410 h h2 _x2 t _x9 _x20 _x26
  exact c8957 h h5 _x24 h3 h4 _x23
theorem c10328 (_x9 : ¬ p 1 3) (_x23 : ¬ p 4 5) (_x26 : p 5 6) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h2 : p 0 1 := Classical.byContradiction (fun t => c9339 h _x23 t h1 h0 _x10)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c8930 h t _x9 h0 _x10)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c8914 h _x9 t _x24 h0 _x23)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c9404 h _x9 h1 t _x10 _x23)
  exact c998 h h5 h2 h4 _x26 h3 _x18
theorem c10329 (_x12 : p 1 6) (_x7 : p 0 7) (_x20 : ¬ p 3 5) (_x1 : p 0 1) (_x26 : p 5 6) (_x18 : p 2 7) (_x2 : p 0 2) (_x5 : p 0 5) (_x10 : ¬ p 1 4) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 2 5 := fun t => c998 h _x7 _x1 _x12 _x26 t _x18
  have h2 : ¬ p 1 7 := fun t => c1026 h _x5 _x2 _x18 t _x12 _x26
  exact c9208 h h2 _x20 _x10 h0 h1
theorem c10330 (_x7 : p 0 7) (_x23 : ¬ p 4 5) (_x18 : p 2 7) (_x5 : p 0 5) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 0 2 := Classical.byContradiction (fun t => c10322 h t _x5 _x10 _x24)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c10326 h t _x18 _x5 _x10 _x24)
  have h3 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h4 : p 0 1 := Classical.byContradiction (fun t => c9339 h _x23 t h3 h0 _x10)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c10328 h t _x23 h2 _x18 _x10 _x24)
  have h6 : ¬ p 3 5 := fun t => c10327 h h5 t h4 _x23 h2 _x18 h1 _x5 _x24
  have h7 : ¬ p 1 6 := fun t => c10329 h t _x7 h6 h4 h2 _x18 h1 _x5 _x10
  have h8 : p 3 6 := Classical.byContradiction (fun t => c9348 h _x23 t _x10 h0 h7)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c2563 h t h7 _x24 _x23 h6 h0)
  exact c1424 h _x7 _x5 h2 h8 h5 h9
theorem c10331 (_x23 : ¬ p 4 5) (_x18 : p 2 7) (_x5 : p 0 5) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c10326 h t _x18 _x5 _x10 _x24)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c10322 h t _x5 _x10 _x24)
  have h3 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h4 : p 0 1 := Classical.byContradiction (fun t => c9339 h _x23 t h3 h0 _x10)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c9268 h _x24 h0 h3 _x23 t)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c10328 h t _x23 h1 _x18 _x10 _x24)
  have h7 : ¬ p 3 5 := fun t => c10327 h h6 t h4 _x23 h1 _x18 h2 _x5 _x24
  have h8 : ¬ p 0 7 := fun t => c10330 h t _x23 _x18 _x5 _x10 _x24
  have h9 : p 1 7 := Classical.byContradiction (fun t => c1249 h h8 h3 h7 _x23 _x10 t)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c9237 h t h8 _x23 h3 _x24)
  exact c640 h h5 h2 _x18 h9 h6 h10
theorem c10332 (_x21 : p 3 6) (_x1 : p 0 1) (_x9 : p 1 3) (_x23 : p 4 5) (_x26 : p 5 6) (_x2 : p 0 2) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 2 5 := fun t => c384 h _x2 _x1 _x9 _x21 _x26 t
  have h2 : ¬ p 0 4 := fun t => c1068 h t _x1 _x9 _x21 _x26 _x23
  exact c9133 h h0 h1 _x3 h2
theorem c10333 (_x13 : p 1 7) (_x16 : p 2 5) (_x21 : ¬ p 3 6) (_x1 : p 0 1) (_x20 : ¬ p 3 5) (_x23 : p 4 5) (_x26 : p 5 6) (_x18 : p 2 7) (_x2 : p 0 2) (_x5 : p 0 5) (_x10 : ¬ p 1 4) : False := by
  have h0 : ¬ p 1 6 := fun t => c1026 h _x5 _x2 _x18 _x13 t _x26
  have h1 : p 4 7 := Classical.byContradiction (fun t => c9349 h h0 _x21 t _x20 _x10)
  exact c836 h _x2 _x1 _x13 h1 _x23 _x16
theorem c10334 (_x1 : p 0 1) (_x9 : p 1 3) (_x20 : ¬ p 3 5) (_x18 : p 2 7) (_x5 : p 0 5) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 5 := Classical.byContradiction (fun t => c10331 h t _x18 _x5 _x10 _x24)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c10326 h t _x18 _x5 _x10 _x24)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c10322 h t _x5 _x10 _x24)
  have h4 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h5 : ¬ p 3 6 := fun t => c10332 h t _x1 _x9 h1 h2 h3 h4
  have h6 : p 2 5 := Classical.byContradiction (fun t => c9159 h h5 _x24 t h0)
  have h7 : ¬ p 1 7 := fun t => c10333 h t h6 h5 _x1 _x20 h1 h2 _x18 h3 _x5 _x10
  exact c9214 h h7 _x20 h5 _x10 _x24
theorem c10335 (_x9 : p 1 3) (_x20 : ¬ p 3 5) (_x18 : p 2 7) (_x5 : p 0 5) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 5 := Classical.byContradiction (fun t => c10331 h t _x18 _x5 _x10 _x24)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c10326 h t _x18 _x5 _x10 _x24)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c10322 h t _x5 _x10 _x24)
  have h4 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h5 : ¬ p 0 1 := fun t => c10334 h t _x9 _x20 _x18 _x5 _x10 _x24
  have h6 : p 2 5 := Classical.byContradiction (fun t => c9202 h t h5 h4 _x20 _x10)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c9332 h _x20 h5 h4 _x10 t)
  have h8 : ¬ p 0 6 := fun t => c1914 h t h3 _x18 h7 h1 h2
  have h9 : p 1 5 := Classical.byContradiction (fun t => c1125 h h8 h4 _x20 t _x10 _x24)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c1335 h h8 h4 h0 t _x10 _x24)
  have h11 : ¬ p 0 4 := fun t => c872 h t h3 _x18 h10 h9 h1
  have h12 : ¬ p 1 6 := fun t => c1026 h _x5 h3 _x18 h10 t h2
  have h13 : ¬ p 3 6 := fun t => c2390 h h10 _x9 t h2 h6 _x18
  have h14 : ¬ p 1 2 := fun t => c850 h _x5 h3 t h10 h7 h1
  exact c9154 h h11 h14 h12 h4 h13
theorem c10336 (_x25 : p 4 7) (_x9 : ¬ p 1 3) (_x23 : p 4 5) (_x26 : p 5 6) (_x18 : p 2 7) (_x2 : p 0 2) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h2 : ¬ p 0 6 := fun t => c1914 h t _x2 _x18 _x25 _x23 _x26
  have h3 : p 1 2 := Classical.byContradiction (fun t => c9282 h _x24 _x9 h1 t h2)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c9103 h _x9 h1 _x10 t h2)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1335 h h2 h1 h0 t _x10 _x24)
  exact c2438 h h5 h3 h4 _x26 _x23 _x25
theorem c10337 (_x20 : ¬ p 3 5) (_x18 : p 2 7) (_x5 : p 0 5) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 5 := Classical.byContradiction (fun t => c10331 h t _x18 _x5 _x10 _x24)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c10326 h t _x18 _x5 _x10 _x24)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c10322 h t _x5 _x10 _x24)
  have h4 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h5 : ¬ p 1 3 := fun t => c10335 h t _x20 _x18 _x5 _x10 _x24
  have h6 : p 2 5 := Classical.byContradiction (fun t => c8930 h t h5 h0 _x10)
  have h7 : ¬ p 4 7 := fun t => c10336 h t h5 h1 h2 _x18 h3 _x10 _x24
  have h8 : p 0 1 := Classical.byContradiction (fun t => c9332 h _x20 t h4 _x10 h7)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c9267 h _x24 h4 t _x20 h7)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c8908 h h5 t _x20 h7)
  have h11 : p 1 6 := Classical.byContradiction (fun t => c8919 h _x24 h5 t h7 _x20)
  have h12 : ¬ p 1 7 := fun t => c1002 h h9 h8 t _x18 h6 h2
  have h13 : ¬ p 0 4 := fun t => c732 h t h3 h10 h11 h2 h1
  exact c9129 h h12 h13 _x10 h4 _x20
theorem c10338 (_x14 : ¬ p 2 3) (_x13 : ¬ p 1 7) (_x1 : p 0 1) (_x26 : p 5 6) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h2 : p 1 5 := Classical.byContradiction (fun t => c9085 h _x14 h0 _x10 t)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c9109 h _x13 _x14 h1 _x10 t)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c2333 h _x13 _x10 _x24 t _x14 h0)
  exact c990 h h3 _x1 h2 _x26 h4 _x18
theorem c10339 (_x13 : ¬ p 1 7) (_x1 : p 0 1) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x20 : p 3 5) (_x26 : p 5 6) (_x18 : p 2 7) (_x2 : p 0 2) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h2 : p 0 6 := Classical.byContradiction (fun t => c1335 h t h1 h0 _x13 _x10 _x24)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c10338 h t _x13 _x1 _x26 _x18 _x10 _x24)
  have h4 : ¬ p 0 7 := fun t => c1896 h t h2 _x26 _x20 h3 _x18
  have h5 : ¬ p 1 6 := fun t => c408 h _x2 _x1 t _x26 _x20 h3
  exact c1321 h h4 h1 _x9 h5 _x24 _x25
theorem c10340 (_x1 : p 0 1) (_x9 : ¬ p 1 3) (_x18 : p 2 7) (_x5 : p 0 5) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 0 2 := Classical.byContradiction (fun t => c10322 h t _x5 _x10 _x24)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c10326 h t _x18 _x5 _x10 _x24)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c10331 h t _x18 _x5 _x10 _x24)
  have h4 : ¬ p 4 7 := fun t => c10336 h t _x9 h3 h2 _x18 h1 _x10 _x24
  have h5 : p 2 5 := Classical.byContradiction (fun t => c8930 h t _x9 h0 _x10)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c10337 h t _x18 _x5 _x10 _x24)
  have h7 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h8 : p 1 7 := Classical.byContradiction (fun t => c10339 h t _x1 h4 _x9 h6 h2 _x18 h1 _x10 _x24)
  have h9 : ¬ p 1 6 := fun t => c1026 h _x5 h1 _x18 h8 t h2
  have h10 : ¬ p 2 3 := fun t => c518 h _x5 _x1 h8 _x18 t h6
  have h11 : ¬ p 0 6 := fun t => c1002 h t _x1 h8 _x18 h5 h2
  exact c9114 h h10 h7 h11 _x10 h9
theorem c10341 (_x9 : ¬ p 1 3) (_x18 : p 2 7) (_x5 : p 0 5) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 3 5 := Classical.byContradiction (fun t => c10337 h t _x18 _x5 _x10 _x24)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c10331 h t _x18 _x5 _x10 _x24)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c10326 h t _x18 _x5 _x10 _x24)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c10322 h t _x5 _x10 _x24)
  have h5 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h6 : ¬ p 4 7 := fun t => c10336 h t _x9 h2 h3 _x18 h4 _x10 _x24
  have h7 : ¬ p 0 1 := fun t => c10340 h t _x9 _x18 _x5 _x10 _x24
  have h8 : p 1 2 := Classical.byContradiction (fun t => c9121 h t h0 h7 h6 h5)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c1311 h h5 h7 t _x24 h6 h0)
  have h10 : ¬ p 3 6 := fun t => c418 h _x5 h4 h8 h9 t h1
  have h11 : ¬ p 1 7 := fun t => c1026 h _x5 h4 _x18 t h9 h3
  exact c1319 h h5 h7 h11 h6 _x24 h10
theorem c10342 (_x18 : p 2 7) (_x5 : p 0 5) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 0 2 := Classical.byContradiction (fun t => c10322 h t _x5 _x10 _x24)
  have h2 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h3 : p 5 6 := Classical.byContradiction (fun t => c10326 h t _x18 _x5 _x10 _x24)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c10331 h t _x18 _x5 _x10 _x24)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c10337 h t _x18 _x5 _x10 _x24)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c10341 h t _x18 _x5 _x10 _x24)
  have h7 : ¬ p 1 7 := fun t => c558 h _x5 h1 _x18 t h6 h5
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1335 h t h2 h0 h7 _x10 _x24)
  have h9 : ¬ p 4 7 := fun t => c1914 h h8 h1 _x18 t h4 h3
  have h10 : ¬ p 1 2 := fun t => c410 h h8 h1 t h6 h5 h3
  have h11 : p 3 6 := Classical.byContradiction (fun t => c9232 h _x24 h0 h7 h10 t)
  have h12 : p 0 1 := Classical.byContradiction (fun t => c9121 h h10 h0 t h9 h2)
  have h13 : p 0 4 := Classical.byContradiction (fun t => c9034 h h0 t h10 h7 h2)
  exact c1068 h h13 h12 h6 h11 h3 h4
theorem c10343 (_x9 : p 1 3) (_x13 : ¬ p 1 7) (_x20 : p 3 5) (_x26 : p 5 6) (_x5 : p 0 5) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h2 : ¬ p 2 7 := fun t => c10342 h t _x5 _x10 _x24
  have h3 : p 0 1 := Classical.byContradiction (fun t => c9119 h h0 h2 h1 _x10 t)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c9030 h h0 h2 h1 t _x24)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c10322 h t _x5 _x10 _x24)
  have h6 : ¬ p 1 2 := fun t => c410 h h4 h5 t _x9 _x20 _x26
  have h7 : ¬ p 2 6 := fun t => c380 h h5 h3 _x9 _x20 _x26 t
  have h8 : p 0 4 := Classical.byContradiction (fun t => c347 h t h1 h0 h2 h6 _x10)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c2299 h _x10 h6 h2 h0 t _x24)
  have h10 : p 4 5 := Classical.byContradiction (fun t => c8957 h h6 _x24 _x13 h7 t)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c2333 h _x13 _x10 _x24 h7 t h0)
  exact c1524 h h8 h5 h11 h9 _x26 h10
theorem c10344 (_x13 : ¬ p 1 7) (_x20 : p 3 5) (_x26 : p 5 6) (_x5 : p 0 5) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h2 : ¬ p 2 7 := fun t => c10342 h t _x5 _x10 _x24
  have h3 : p 0 1 := Classical.byContradiction (fun t => c9119 h h0 h2 h1 _x10 t)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c10322 h t _x5 _x10 _x24)
  have h5 : ¬ p 1 3 := fun t => c10343 h t _x13 _x20 _x26 _x5 _x10 _x24
  have h6 : p 2 5 := Classical.byContradiction (fun t => c8930 h t h5 h0 _x10)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c9226 h _x24 h5 _x13 h2 t)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c9023 h _x24 h0 h5 t h2)
  exact c404 h h4 h3 h8 h7 _x20 h6
theorem c10345 (_x9 : ¬ p 1 3) (_x13 : p 1 7) (_x26 : p 5 6) (_x5 : p 0 5) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 2 7 := fun t => c10342 h t _x5 _x10 _x24
  have h2 : p 0 2 := Classical.byContradiction (fun t => c10322 h t _x5 _x10 _x24)
  have h3 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h4 : p 2 5 := Classical.byContradiction (fun t => c8930 h t _x9 h0 _x10)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c9112 h _x9 h1 t h3 _x10)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c9023 h _x24 h0 _x9 t h1)
  exact c1014 h h5 h2 h4 _x26 h6 _x13
theorem c10346 (_x20 : p 3 5) (_x26 : p 5 6) (_x5 : p 0 5) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h2 : ¬ p 2 7 := fun t => c10342 h t _x5 _x10 _x24
  have h3 : p 0 1 := Classical.byContradiction (fun t => c9119 h h0 h2 h1 _x10 t)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c9030 h h0 h2 h1 t _x24)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c10322 h t _x5 _x10 _x24)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c10344 h t _x20 _x26 _x5 _x10 _x24)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c10345 h t h6 _x26 _x5 _x10 _x24)
  have h8 : ¬ p 1 2 := fun t => c410 h h4 h5 t h7 _x20 _x26
  have h9 : ¬ p 2 6 := fun t => c380 h h5 h3 h7 _x20 _x26 t
  have h10 : ¬ p 0 7 := fun t => c1440 h t h4 _x26 _x20 h7 h6
  have h11 : p 0 4 := Classical.byContradiction (fun t => c347 h t h1 h0 h2 h8 _x10)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c2299 h _x10 h8 h2 h0 t _x24)
  have h13 : p 1 5 := Classical.byContradiction (fun t => c8995 h _x24 h2 t _x10 h9)
  have h14 : p 3 4 := Classical.byContradiction (fun t => c341 h h10 h1 t _x10 h8 h2)
  exact c1090 h h11 h3 h13 _x26 h12 h14
theorem c10347 (_x26 : p 5 6) (_x5 : p 0 5) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h2 : ¬ p 2 7 := fun t => c10342 h t _x5 _x10 _x24
  have h3 : p 0 6 := Classical.byContradiction (fun t => c9030 h h0 h2 h1 t _x24)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c10322 h t _x5 _x10 _x24)
  have h5 : ¬ p 3 5 := fun t => c10346 h t _x26 _x5 _x10 _x24
  have h6 : p 1 5 := Classical.byContradiction (fun t => c8998 h h0 h2 h5 t _x10)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c9132 h t h2 h5 h1)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c8984 h h5 h2 t _x24)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c8924 h h5 t h2 _x10)
  have h10 : ¬ p 4 5 := fun t => c1158 h h3 h7 t h6 h9 h8
  have h11 : ¬ p 2 3 := fun t => c422 h h3 h4 t h9 h6 _x26
  have h12 : ¬ p 1 2 := fun t => c412 h _x5 h4 t h9 h8 _x26
  exact c9383 h h10 h12 h11 _x10 h0
theorem c10348 (_x5 : p 0 5) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h2 : ¬ p 2 7 := fun t => c10342 h t _x5 _x10 _x24
  have h3 : p 0 6 := Classical.byContradiction (fun t => c9030 h h0 h2 h1 t _x24)
  have h4 : ¬ p 5 6 := fun t => c10347 h t _x5 _x10 _x24
  have h5 : p 2 3 := Classical.byContradiction (fun t => c9040 h h0 t h4 _x24)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c8985 h h0 h2 t h4 _x24)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c9086 h h4 h2 t _x10)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c9419 h _x24 h4 h2 _x10 t)
  exact c480 h h3 _x5 h6 h5 h8 h7
theorem c10349 (_x26 : ¬ p 5 6) (_x2 : p 0 2) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 5 := fun t => c10348 h t _x10 _x24
  have h2 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h3 : p 4 7 := Classical.byContradiction (fun t => c1987 h h1 h2 h0 t _x24 _x26)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c9134 h _x24 _x26 h0 h2 t)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c9067 h _x24 _x26 h2 h1 t)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c8915 h t _x24 _x26 h0 _x10)
  have h7 : ¬ p 1 7 := fun t => c304 h h4 _x2 h5 h6 t h3
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1335 h t h2 h0 h7 _x10 _x24)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c1253 h h1 h2 h0 h7 _x10 t)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c2533 h h7 _x10 _x24 _x26 t h0)
  have h11 : p 2 6 := Classical.byContradiction (fun t => c8967 h _x26 h7 t _x10)
  exact c1616 h h8 h4 h9 h10 h5 h11
theorem c10350 (_x12 : p 1 6) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x2 : p 0 2) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h2 : ¬ p 0 5 := fun t => c10348 h t _x10 _x24
  have h3 : p 4 7 := Classical.byContradiction (fun t => c9425 h h2 _x9 _x10 h1 t)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c9423 h t _x9 h0 _x10 h2)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c8930 h t _x9 h0 _x10)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c10349 h t _x2 _x10 _x24)
  have h7 : ¬ p 1 7 := fun t => c948 h h4 _x2 _x17 _x12 t h3
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1335 h t h1 h0 h7 _x10 _x24)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c1253 h h2 h1 h0 h7 _x10 t)
  have h10 : p 3 4 := Classical.byContradiction (fun t => c9365 h h2 h7 t h1 _x10)
  have h11 : ¬ p 0 1 := fun t => c712 h h4 t _x12 _x17 h5 h9
  exact c8364 h h6 h3 h9 h2 h11 _x2 _x9 h10 h8
theorem c10351 (_x12 : ¬ p 1 6) (_x25 : p 4 7) (_x4 : p 0 4) (_x16 : p 2 5) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x5 : ¬ p 0 5) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 2 7 := Classical.byContradiction (fun t => c9023 h _x24 h0 _x9 _x12 t)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c9254 h _x5 h0 _x9 t _x12)
  exact c1936 h h2 _x4 _x25 h1 _x16 _x26
theorem c10352 (_x9 : ¬ p 1 3) (_x2 : p 0 2) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 5 6 := Classical.byContradiction (fun t => c10349 h t _x2 _x10 _x24)
  have h2 : ¬ p 0 5 := fun t => c10348 h t _x10 _x24
  have h3 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h4 : p 2 5 := Classical.byContradiction (fun t => c8930 h t _x9 h0 _x10)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c9423 h t _x9 h0 _x10 h2)
  have h6 : p 4 7 := Classical.byContradiction (fun t => c9425 h h2 _x9 _x10 h3 t)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c10351 h t h6 h5 h4 _x9 h1 h2 _x24)
  have h8 : ¬ p 2 6 := fun t => c10350 h h7 t _x9 _x2 _x10 _x24
  have h9 : p 2 7 := Classical.byContradiction (fun t => c2321 h _x10 _x9 h0 t h8 _x24)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c9103 h _x9 h3 _x10 h8 t)
  exact c1936 h h10 h5 h6 h9 h4 h1
theorem c10353 (_x25 : ¬ p 4 7) (_x4 : p 0 4) (_x2 : p 0 2) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10352 h t _x2 _x10 _x24)
  have h2 : ¬ p 0 5 := fun t => c10348 h t _x10 _x24
  have h3 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h4 : p 1 5 := Classical.byContradiction (fun t => c1257 h h2 h3 h0 _x25 _x10 t)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c9122 h t h2 h0 _x25 h3)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c9363 h t h2 _x24 h3 _x25)
  have h7 : ¬ p 3 4 := fun t => c78 h _x4 _x2 h5 h4 h1 t
  have h8 : ¬ p 0 6 := fun t => c430 h t _x2 h5 h4 h1 h6
  exact c9259 h _x24 h2 h8 h0 h7
theorem c10354 (_x12 : p 1 6) (_x25 : p 4 7) (_x4 : p 0 4) (_x17 : p 2 6) (_x9 : p 1 3) (_x2 : p 0 2) (_x5 : ¬ p 0 5) (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 3 4 := fun t => c198 h _x4 _x2 _x17 _x12 _x9 t
  have h1 : ¬ p 1 7 := fun t => c948 h _x4 _x2 _x17 _x12 t _x25
  exact c9365 h _x5 h1 h0 _x3 _x10
theorem c10355 (_x16 : p 2 5) (_x21 : p 3 6) (_x4 : p 0 4) (_x9 : p 1 3) (_x26 : p 5 6) (_x2 : p 0 2) (_x5 : ¬ p 0 5) (_x10 : ¬ p 1 4) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 1 := fun t => c384 h _x2 t _x9 _x21 _x26 _x16
  have h2 : ¬ p 3 4 := fun t => c1546 h _x4 _x2 _x16 _x26 _x21 t
  exact c9366 h _x5 h1 h2 h0 _x10
theorem c10356 (_x21 : p 3 6) (_x12 : ¬ p 1 6) (_x4 : p 0 4) (_x2 : p 0 2) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c10353 h t _x4 _x2 _x10 _x24)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10352 h t _x2 _x10 _x24)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c10349 h t _x2 _x10 _x24)
  have h3 : ¬ p 0 5 := fun t => c10348 h t _x10 _x24
  have h4 : ¬ p 2 5 := fun t => c10355 h t _x21 _x4 h1 h2 _x2 h3 _x10
  have h5 : p 1 7 := Classical.byContradiction (fun t => c9092 h _x24 h4 t _x12)
  have h6 : ¬ p 0 6 := fun t => c1354 h t _x4 h0 h5 h1 _x21
  exact c9291 h h4 _x12 _x10 h6 h3
theorem c10357 (_x4 : p 0 4) (_x17 : p 2 6) (_x2 : p 0 2) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10352 h t _x2 _x10 _x24)
  have h2 : ¬ p 0 5 := fun t => c10348 h t _x10 _x24
  have h3 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h4 : p 4 7 := Classical.byContradiction (fun t => c10353 h t _x4 _x2 _x10 _x24)
  have h5 : ¬ p 1 6 := fun t => c10354 h t h4 _x4 _x17 h1 _x2 h2 _x10 h3
  have h6 : ¬ p 3 6 := fun t => c10356 h t h5 _x4 _x2 _x10 _x24
  have h7 : p 2 5 := Classical.byContradiction (fun t => c9159 h h6 _x24 t h0)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c9362 h t h6 h5 h2 h3)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c9348 h t h6 _x10 h0 h5)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c9338 h h6 h2 h5 t h0)
  exact c836 h _x2 h10 h8 h4 h9 h7
theorem c10358 (_x4 : ¬ p 0 4) (_x2 : p 0 2) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10352 h t _x2 _x10 _x24)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c10349 h t _x2 _x10 _x24)
  have h3 : ¬ p 0 5 := fun t => c10348 h t _x10 _x24
  have h4 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h5 : p 1 5 := Classical.byContradiction (fun t => c9130 h h0 _x4 _x10 t h4)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c9031 h t _x4 _x24 h3 h0)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c9133 h h0 t h4 _x4)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c9062 h t _x4 h0 h3)
  have h9 : ¬ p 0 1 := fun t => c396 h _x2 t h5 h2 h6 h8
  have h10 : ¬ p 0 6 := fun t => c430 h t _x2 h7 h5 h1 h6
  have h11 : p 2 7 := Classical.byContradiction (fun t => c9066 h t h9 h3 _x10)
  have h12 : p 4 5 := Classical.byContradiction (fun t => c9339 h t h9 h4 h0 _x10)
  have h13 : p 1 7 := Classical.byContradiction (fun t => c1335 h h10 h4 h0 t _x10 _x24)
  exact c7438 h h2 h13 h6 h12 h9 _x24 h8 h10 h11
theorem c10359 (_x21 : p 3 6) (_x2 : p 0 2) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 0 4 := Classical.byContradiction (fun t => c10358 h t _x2 _x10 _x24)
  have h2 : ¬ p 2 6 := fun t => c10357 h h1 t _x2 _x10 _x24
  have h3 : p 4 7 := Classical.byContradiction (fun t => c10353 h t h1 _x2 _x10 _x24)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c10352 h t _x2 _x10 _x24)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c10349 h t _x2 _x10 _x24)
  have h6 : ¬ p 0 5 := fun t => c10348 h t _x10 _x24
  have h7 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h8 : ¬ p 2 5 := fun t => c10355 h t _x21 h1 h4 h5 _x2 h6 _x10
  have h9 : p 0 6 := Classical.byContradiction (fun t => c9266 h h8 h0 h7 h2 t)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c8968 h _x24 h8 t _x10 h2)
  exact c1354 h h9 h1 h3 h10 h4 _x21
theorem c10360 (_x2 : p 0 2) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 5 := fun t => c10348 h t _x10 _x24
  have h2 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h3 : p 0 4 := Classical.byContradiction (fun t => c10358 h t _x2 _x10 _x24)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c10353 h t h3 _x2 _x10 _x24)
  have h5 : ¬ p 2 6 := fun t => c10357 h h3 t _x2 _x10 _x24
  have h6 : ¬ p 3 6 := fun t => c10359 h t _x2 _x10 _x24
  have h7 : p 0 1 := Classical.byContradiction (fun t => c9343 h t h2 h6 _x10 h5)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c9159 h h6 _x24 t h0)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c9312 h _x24 h6 t _x10 h0)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c8992 h t h1 h6 h5 h2)
  exact c820 h h3 h7 h9 h8 h10 h4
theorem c10361 (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h2 : ¬ p 0 2 := fun t => c10360 h t _x10 _x24
  have h3 : p 1 7 := Classical.byContradiction (fun t => c9106 h h0 t h1 _x10 h2)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h2 t h1)
  have h5 : ¬ p 0 5 := fun t => c10348 h t _x10 _x24
  have h6 : p 2 5 := Classical.byContradiction (fun t => c8930 h t _x9 h0 _x10)
  have h7 : p 4 7 := Classical.byContradiction (fun t => c9425 h h5 _x9 _x10 h1 t)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c9022 h _x24 _x9 h2 t h1)
  have h9 : p 2 6 := Classical.byContradiction (fun t => c203 h h1 h2 t _x24 _x10 _x9)
  exact c2488 h h3 h8 h9 h6 h4 h7
theorem c10362 (_x25 : ¬ p 4 7) (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 5 := fun t => c10348 h t _x10 _x24
  have h2 : ¬ p 0 2 := fun t => c10360 h t _x10 _x24
  have h3 : p 3 4 := Classical.byContradiction (fun t => c9050 h t h2 h0 h1)
  have h4 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h5 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h2 t h4)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c1257 h h1 h4 h0 _x25 _x10 t)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c9424 h h1 t _x10 h2 _x25)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c9363 h t h1 _x24 h4 _x25)
  exact c2078 h h6 h7 _x17 h8 h3 h5
theorem c10363 (_x26 : ¬ p 5 6) (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 4 7 := Classical.byContradiction (fun t => c10362 h t _x17 _x10 _x24)
  have h2 : ¬ p 0 5 := fun t => c10348 h t _x10 _x24
  have h3 : ¬ p 0 2 := fun t => c10360 h t _x10 _x24
  have h4 : p 3 4 := Classical.byContradiction (fun t => c9050 h t h3 h0 h2)
  have h5 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h6 : p 1 7 := Classical.byContradiction (fun t => c9106 h h0 t h5 _x10 h3)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c9067 h _x24 _x26 h5 h2 t)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c9042 h _x26 h3 _x10 t h2)
  exact c2342 h h6 h8 _x17 h7 h4 h1
theorem c10364 (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c10361 h t _x10 _x24)
  have h2 : ¬ p 0 5 := fun t => c10348 h t _x10 _x24
  have h3 : ¬ p 0 2 := fun t => c10360 h t _x10 _x24
  have h4 : p 3 4 := Classical.byContradiction (fun t => c9050 h t h3 h0 h2)
  have h5 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h6 : p 1 7 := Classical.byContradiction (fun t => c9106 h h0 t h5 _x10 h3)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h3 t h5)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c10362 h t _x17 _x10 _x24)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c10363 h t _x17 _x10 _x24)
  have h10 : ¬ p 1 2 := fun t => c2088 h h1 t _x17 h9 h7 h4
  have h11 : ¬ p 3 6 := fun t => c2510 h h6 h1 t h9 h7 h8
  exact c175 h h5 h3 h10 _x10 _x24 h11
theorem c10365 (_x10 : ¬ p 1 4) (_x24 : ¬ p 4 6) : False := by
  have h0 : ¬ p 3 7 := fun t => c10225 h t
  have h1 : ¬ p 0 3 := fun t => c10313 h t _x24
  have h2 : ¬ p 0 5 := fun t => c10348 h t _x10 _x24
  have h3 : ¬ p 0 2 := fun t => c10360 h t _x10 _x24
  have h4 : p 4 5 := Classical.byContradiction (fun t => c9051 h h0 h3 t h1)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c9106 h h0 t h1 _x10 h3)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c10361 h t _x10 _x24)
  have h7 : ¬ p 2 6 := fun t => c10364 h t _x10 _x24
  have h8 : p 5 6 := Classical.byContradiction (fun t => c8942 h h0 h7 h3 h1 t)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c8941 h h2 h7 h3 h0 t)
  have h10 : p 4 7 := Classical.byContradiction (fun t => c1767 h h1 h3 h7 _x24 t h0)
  exact c2510 h h5 h6 h9 h8 h4 h10
end A5.SixCert
