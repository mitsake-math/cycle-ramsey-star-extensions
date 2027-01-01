import A5Cert24
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c5026 (_x13 : p 1 7) (_x26 : p 5 6) (_x24 : p 4 6) (_x10 : p 1 4) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x5 : ¬ p 0 5) (_x15 : p 2 4) (_x18 : p 2 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : ¬ p 3 4 := fun t => c320 h _x3 _x2 _x18 _x13 _x10 t
  have h2 : ¬ p 3 6 := fun t => c2318 h _x13 _x9 t _x24 _x15 _x18
  have h3 : ¬ p 2 5 := fun t => c2462 h _x13 _x10 _x24 _x26 t _x18
  exact c1611 h _x5 h0 h1 h2 _x17 h3
theorem c5027 (_x10 : p 1 4) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5023 h t _x9 _x17 _x12 _x27 _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c5020 h t _x12 _x27 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 0 7 := fun t => c330 h t _x3 _x9 _x10 h2 h3
  have h6 : ¬ p 4 7 := fun t => c324 h _x3 _x2 h3 t _x10 _x9
  have h7 : p 4 6 := Classical.byContradiction (fun t => c5024 h t _x10 h0 _x9 _x12 _x27 _x3 _x2)
  have h8 : p 5 6 := Classical.byContradiction (fun t => c5025 h t h7 h6 h5 _x10 h0 _x17 h1 h3 _x12 h4)
  have h9 : ¬ p 3 5 := fun t => c1536 h _x3 _x2 h2 h7 h8 t
  have h10 : ¬ p 1 7 := fun t => c5026 h t h8 h7 _x10 _x9 _x17 h1 h2 h3 _x3 _x2
  have h11 : p 2 5 := Classical.byContradiction (fun t => c1033 h h5 h1 t _x17 _x12 h10)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c1417 h h5 h1 h9 t _x12 h10)
  exact c2124 h _x10 _x9 h12 h8 h11 h2
theorem c5028 (_x24 : ¬ p 4 6) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x9 : p 1 3) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5020 h t _x12 _x27 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1475 h h0 h3 _x24 _x12 t _x27)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c2003 h h0 h3 _x24 t _x22 _x27)
  have h6 : ¬ p 4 7 := fun t => c316 h _x3 _x2 h1 t h4 _x9
  have h7 : ¬ p 0 6 := fun t => c640 h t _x2 h2 h4 _x9 h5
  exact c1499 h h7 h0 _x27 h6 _x10 _x12
theorem c5029 (_x26 : ¬ p 5 6) (_x24 : p 4 6) (_x10 : ¬ p 1 4) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x5 : ¬ p 0 5) (_x15 : p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c759 h _x5 _x4 _x10 t _x17 _x26)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1465 h t _x4 _x10 _x12 _x26 _x27)
  have h2 : ¬ p 0 6 := fun t => c206 h t _x3 _x9 h0 _x15 _x24
  have h3 : ¬ p 4 7 := fun t => c326 h h1 _x3 _x9 h0 _x15 t
  exact c1499 h h2 _x5 _x27 h3 _x10 _x12
theorem c5030 (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5020 h t _x12 _x27 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 3 7 := fun t => c5023 h t _x9 _x17 _x12 _x27 _x3 _x2
  have h5 : ¬ p 1 4 := fun t => c5027 h t _x9 _x17 _x12 _x27 _x3 _x2
  have h6 : p 4 6 := Classical.byContradiction (fun t => c5028 h t h5 h4 _x9 _x12 _x27 _x3 _x2)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c5029 h t h6 h5 _x9 _x17 h0 h1 _x12 _x27 h3 _x3)
  have h8 : ¬ p 3 5 := fun t => c1536 h _x3 _x2 h1 h6 h7 t
  have h9 : p 1 7 := Classical.byContradiction (fun t => c1267 h h0 h3 h5 t h4 h8)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c1147 h h0 h3 h5 _x12 t h8)
  exact c2318 h h9 _x9 h10 h6 h1 h2
theorem c5031 (_x10 : p 1 4) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5030 h t _x17 _x12 _x27 _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c5020 h t _x12 _x27 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h2 _x10 t _x22
  have h6 : p 4 6 := Classical.byContradiction (fun t => c1475 h h1 h4 t _x12 h5 _x27)
  have h7 : ¬ p 0 6 := fun t => c1792 h t _x3 _x22 h3 h2 h6
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1425 h h7 h1 _x27 h5 h0 t)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c1041 h h7 h1 _x27 h5 t _x17)
  exact c176 h _x3 _x2 h9 _x10 h6 h8
theorem c5032 (_x24 : ¬ p 4 6) (_x16 : p 2 5) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x9 : ¬ p 1 3) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5020 h t _x12 _x27 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1475 h h0 h3 _x24 _x12 t _x27)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c1161 h h0 h3 _x24 _x12 _x9 t)
  have h6 : ¬ p 1 5 := fun t => c552 h _x3 _x2 _x16 t h4 _x22
  have h7 : ¬ p 0 1 := fun t => c520 h _x3 t h4 h2 _x16 h5
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1473 h t h3 _x24 _x12 h6 _x27)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c4747 h t h7 _x22 _x27 _x12 h2 _x10 h1 h0 _x3)
  exact c1702 h h8 _x3 h5 _x16 h1 h9
theorem c5033 (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5030 h t _x17 _x12 _x27 _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c5020 h t _x12 _x27 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 1 4 := fun t => c5031 h t _x22 _x17 _x12 _x27 _x3 _x2
  have h6 : p 2 5 := Classical.byContradiction (fun t => c763 h h1 h4 h5 _x12 _x17 t)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c5032 h t h6 h5 _x22 h0 _x12 _x27 _x3 _x2)
  have h8 : ¬ p 0 6 := fun t => c1792 h t _x3 _x22 h3 h2 h7
  have h9 : p 4 7 := Classical.byContradiction (fun t => c1499 h h8 h1 _x27 t h5 _x12)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c231 h h8 h4 h5 h0 t _x17)
  have h11 : ¬ p 3 6 := fun t => c1776 h _x3 _x2 h3 h9 h7 t
  have h12 : ¬ p 5 6 := fun t => c2588 h h6 h10 _x22 h9 h7 t
  exact c1143 h h1 h4 h5 h0 h11 h12
theorem c5034 (_x24 : ¬ p 4 6) (_x16 : p 2 5) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x5 : ¬ p 0 5) (_x18 : p 2 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c1427 h t _x5 _x27 _x22 _x9 _x12)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c2003 h _x5 _x4 _x24 t _x22 _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c1161 h _x5 _x4 _x24 _x12 _x9 t)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1349 h t _x4 _x24 _x12 _x9 _x22)
  exact c1892 h h3 h0 h1 h2 _x16 _x18
theorem c5035 (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5020 h t _x12 _x27 _x3 _x2
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : ¬ p 1 3 := fun t => c5030 h t _x17 _x12 _x27 _x3 _x2
  have h4 : ¬ p 3 7 := fun t => c5033 h t _x17 _x12 _x27 _x3 _x2
  have h5 : p 1 4 := Classical.byContradiction (fun t => c1263 h h0 h2 t h3 h4 _x27)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c2395 h _x12 h3 h4 _x27 t _x17)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c1427 h t h0 _x27 h4 h3 _x12)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c5034 h t h6 h4 h3 h0 h1 _x12 _x27 h2)
  have h9 : ¬ p 1 5 := fun t => c742 h h7 _x2 h6 t h5 h8
  have h10 : p 2 3 := Classical.byContradiction (fun t => c2411 h _x12 h9 _x27 h4 t _x17)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c1283 h h0 h2 t h4 h3 h9)
  exact c1780 h h7 _x3 h10 h1 h11 h8
theorem c5036 (_x24 : ¬ p 4 6) (_x22 : p 3 7) (_x9 : p 1 3) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5035 h t _x12 _x27 _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c5020 h t _x12 _x27 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1475 h h1 h4 _x24 _x12 t _x27)
  have h6 : ¬ p 1 4 := fun t => c312 h _x3 _x2 h2 t h5 _x22
  have h7 : ¬ p 0 6 := fun t => c648 h t _x3 _x9 h5 h3 h0
  have h8 : ¬ p 4 7 := fun t => c316 h _x3 _x2 h2 t h5 _x9
  exact c4434 h h7 h8 _x24 _x27 h0 h6 _x22 h1 _x3 _x2
theorem c5037 (_x22 : p 3 7) (_x9 : p 1 3) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5035 h t _x12 _x27 _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c5020 h t _x12 _x27 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c5036 h t _x22 _x9 _x12 _x27 _x3 _x2)
  have h5 : ¬ p 1 4 := fun t => c204 h _x3 _x2 h0 h4 t _x9
  have h6 : ¬ p 4 7 := fun t => c1768 h _x3 _x2 h0 h4 t _x22
  have h7 : ¬ p 0 6 := fun t => c1792 h t _x3 _x22 h3 h2 h4
  exact c1499 h h7 h1 _x27 h6 h5 _x12
theorem c5038 (_x24 : ¬ p 4 6) (_x22 : ¬ p 3 7) (_x2 : p 0 2) (_x9 : p 1 3) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 1 4 := fun t => c5024 h _x24 t _x22 _x9 _x12 _x27 _x3 _x2
  exact c5028 h _x24 h0 _x22 _x9 _x12 _x27 _x3 _x2
theorem c5039 (_x9 : p 1 3) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5035 h t _x12 _x27 _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c5020 h t _x12 _x27 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 3 7 := fun t => c5037 h t _x9 _x12 _x27 _x3 _x2
  have h6 : p 4 6 := Classical.byContradiction (fun t => c5038 h t h5 _x2 _x9 _x12 _x27 _x3)
  have h7 : ¬ p 1 4 := fun t => c204 h _x3 _x2 h0 h6 t _x9
  have h8 : p 5 6 := Classical.byContradiction (fun t => c4978 h t h6 h0 h5 h7 h3 _x12 _x27 h4 _x3)
  have h9 : ¬ p 3 5 := fun t => c1536 h _x3 _x2 h2 h6 h8 t
  have h10 : ¬ p 1 5 := fun t => c444 h _x3 _x2 h0 h8 t _x9
  have h11 : p 1 7 := Classical.byContradiction (fun t => c1267 h h1 h4 h7 t h5 h9)
  have h12 : ¬ p 0 7 := fun t => c4852 h h11 t h10 _x9 h0 h2 _x12 _x27 _x3 _x2
  exact c1265 h h12 h4 h7 h10 h9 h5
theorem c5040 (_x24 : ¬ p 4 6) (_x22 : p 3 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5039 h t _x12 _x27 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5035 h t _x12 _x27 _x3 _x2)
  have h2 : ¬ p 0 5 := fun t => c5020 h t _x12 _x27 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : p 1 7 := Classical.byContradiction (fun t => c1475 h h2 h5 _x24 _x12 t _x27)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c1161 h h2 h5 _x24 _x12 h0 t)
  have h8 : ¬ p 1 4 := fun t => c312 h _x3 _x2 h3 t h6 _x22
  have h9 : ¬ p 1 5 := fun t => c560 h _x3 _x2 h4 h6 t h7
  have h10 : ¬ p 2 5 := fun t => c5032 h _x24 t h8 _x22 h0 _x12 _x27 _x3 _x2
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1473 h t h5 _x24 _x12 h9 _x27)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c1163 h h2 h5 _x24 t h0 h9)
  have h13 : p 1 2 := Classical.byContradiction (fun t => c777 h h2 h5 _x24 _x12 t h10)
  exact c656 h h11 _x3 h12 h1 h13 h6
theorem c5041 (_x22 : p 3 7) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5039 h t _x12 _x27 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5035 h t _x12 _x27 _x3 _x2)
  have h2 : ¬ p 0 5 := fun t => c5020 h t _x12 _x27 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : p 4 6 := Classical.byContradiction (fun t => c5040 h t _x22 _x12 _x27 _x3 _x2)
  have h7 : ¬ p 4 7 := fun t => c1768 h _x3 _x2 h1 h6 t _x22
  have h8 : ¬ p 0 6 := fun t => c1792 h t _x3 _x22 h4 h3 h6
  have h9 : p 1 4 := Classical.byContradiction (fun t => c1499 h h8 h2 _x27 h7 t _x12)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c1483 h h8 h5 h7 _x27 t _x12)
  have h11 : ¬ p 0 1 := fun t => c268 h _x3 t h9 h3 h4 _x22
  have h12 : ¬ p 3 5 := fun t => c2252 h h10 h9 h3 h4 _x22 t
  exact c1183 h h5 h11 h0 h12 _x27 h7
theorem c5042 (_x24 : ¬ p 4 6) (_x22 : ¬ p 3 7) (_x9 : ¬ p 1 3) (_x17 : p 2 6) (_x5 : ¬ p 0 5) (_x15 : p 2 4) (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c1427 h t _x5 _x27 _x22 _x9 _x12)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c1263 h _x5 _x4 t _x9 _x22 _x27)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c1475 h _x5 _x4 _x24 _x12 t _x27)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1349 h t _x4 _x24 _x12 _x9 _x22)
  exact c980 h h3 h0 _x17 _x15 h1 h2
theorem c5043 (_x12 : ¬ p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : p 2 7 := Classical.byContradiction (fun t => c4913 h t _x12 _x27 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c4988 h t _x12 _x27 _x3 _x2)
  have h3 : ¬ p 0 5 := fun t => c5020 h t _x12 _x27 _x3 _x2
  have h4 : p 2 6 := Classical.byContradiction (fun t => c5035 h t _x12 _x27 _x3 _x2)
  have h5 : ¬ p 1 3 := fun t => c5039 h t _x12 _x27 _x3 _x2
  have h6 : ¬ p 3 7 := fun t => c5041 h t _x12 _x27 _x3 _x2
  have h7 : p 1 4 := Classical.byContradiction (fun t => c1263 h h3 h0 t h5 h6 _x27)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1427 h t h3 _x27 h6 h5 _x12)
  have h9 : p 4 6 := Classical.byContradiction (fun t => c5042 h t h6 h5 h4 h3 h2 _x12 _x27 h0)
  have h10 : ¬ p 1 7 := fun t => c952 h h8 _x2 h1 t h7 h9
  have h11 : p 3 4 := Classical.byContradiction (fun t => c1271 h h3 h0 t h5 h10 _x27)
  have h12 : ¬ p 0 7 := fun t => c1782 h t _x3 h11 h9 h4 h1
  have h13 : ¬ p 4 7 := fun t => c1784 h h8 _x3 h11 t h1 h4
  have h14 : p 5 6 := Classical.byContradiction (fun t => c1421 h h12 h3 t _x12 h5 h6)
  have h15 : p 3 5 := Classical.byContradiction (fun t => c1281 h h3 h0 h13 h10 h5 t)
  exact c1536 h _x3 _x2 h2 h9 h14 h15
theorem c5044 (_x6 : ¬ p 0 6) (_x15 : ¬ p 2 4) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x5 : p 0 5) (_x22 : p 3 7) (_x9 : p 1 3) (_x12 : p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c1927 h _x6 _x4 t _x27 _x18 _x17)
  have h1 : p 5 6 := Classical.byContradiction (fun t => c1923 h _x6 _x4 _x15 _x18 _x27 t)
  have h2 : ¬ p 3 6 := fun t => c1134 h _x5 _x3 t _x12 _x10 h0
  have h3 : ¬ p 0 7 := fun t => c1294 h t _x5 h0 _x10 _x9 _x22
  have h4 : ¬ p 3 4 := fun t => c1120 h _x5 _x3 t _x10 _x12 h1
  exact c1801 h h3 _x4 h4 h2 _x17 _x18
theorem c5045 (_x7 : p 0 7) (_x25 : ¬ p 4 7) (_x6 : p 0 6) (_x15 : ¬ p 2 4) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x24 : ¬ p 4 6) (_x5 : p 0 5) (_x22 : p 3 7) (_x9 : p 1 3) (_x12 : p 1 6) (_x27 : ¬ p 5 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c1360 h _x7 _x6 _x12 _x10 t _x22
  have h1 : ¬ p 5 6 := fun t => c1422 h _x7 _x5 t _x12 _x9 _x22
  have h2 : p 3 5 := Classical.byContradiction (fun t => c2633 h _x18 _x17 _x24 h0 t _x27)
  have h3 : ¬ p 1 7 := fun t => c1420 h _x6 _x5 h2 _x22 t _x12
  have h4 : ¬ p 1 5 := fun t => c1432 h _x7 _x6 _x12 t h2 _x22
  exact c2477 h h3 h4 h1 _x17 _x15 _x25
theorem c5046 (_x15 : ¬ p 2 4) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x24 : ¬ p 4 6) (_x5 : p 0 5) (_x22 : p 3 7) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : p 0 6 := Classical.byContradiction (fun t => c5044 h t _x15 _x18 _x17 _x10 _x5 _x22 _x9 h0 _x27 h1 _x3)
  have h3 : ¬ p 4 7 := fun t => c1340 h h2 _x3 _x22 t _x10 h0
  have h4 : ¬ p 0 7 := fun t => c5045 h t h3 h2 _x15 _x18 _x17 _x10 _x24 _x5 _x22 _x9 h0 _x27
  have h5 : p 5 6 := Classical.byContradiction (fun t => c1921 h h4 h1 _x15 _x17 t _x27)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c1929 h h4 h1 _x24 _x17 t _x27)
  exact c436 h _x3 _x2 h6 h5 h0 _x9
theorem c5047 (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x24 : ¬ p 4 6) (_x5 : p 0 5) (_x22 : p 3 7) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c5046 h t _x18 _x17 _x10 _x24 _x5 _x22 _x9 _x27 _x3 _x2)
  have h3 : ¬ p 5 6 := fun t => c736 h _x5 _x2 h2 _x10 h0 t
  have h4 : ¬ p 0 7 := fun t => c310 h t _x2 h2 _x10 _x9 _x22
  have h5 : ¬ p 2 5 := fun t => c90 h _x5 _x3 _x9 _x10 h2 t
  exact c1933 h h4 h1 _x24 h3 h5 _x18
theorem c5048 (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x24 : ¬ p 4 6) (_x5 : p 0 5) (_x22 : p 3 7) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : p 2 7 := Classical.byContradiction (fun t => c5047 h t _x17 _x10 _x24 _x5 _x22 _x9 _x27 _x3 _x2)
  have h3 : ¬ p 0 6 := fun t => c644 h t _x2 h2 _x22 _x9 h0
  have h4 : ¬ p 1 5 := fun t => c562 h _x5 _x2 h2 _x22 _x9 t
  have h5 : ¬ p 4 7 := fun t => c324 h _x3 _x2 h2 t _x10 _x9
  have h6 : p 0 1 := Classical.byContradiction (fun t => c1447 h h3 t h4 _x27 h5 _x24)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c1939 h h3 h1 h5 _x27 t _x17)
  exact c502 h _x5 h6 _x9 _x22 h2 h7
theorem c5049 (_x10 : p 1 4) (_x24 : ¬ p 4 6) (_x5 : p 0 5) (_x22 : p 3 7) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c5048 h t _x10 _x24 _x5 _x22 _x9 _x27 _x3 _x2)
  have h3 : ¬ p 0 7 := fun t => c634 h t _x2 h2 h0 _x9 _x22
  have h4 : ¬ p 1 7 := fun t => c636 h _x3 _x2 h2 h0 t _x22
  have h5 : ¬ p 2 5 := fun t => c452 h _x5 _x3 _x9 h0 h2 t
  have h6 : ¬ p 3 5 := fun t => c438 h _x5 _x2 h2 h0 _x9 t
  have h7 : ¬ p 3 4 := fun t => c200 h _x3 _x2 h2 h0 _x10 t
  have h8 : p 2 3 := Classical.byContradiction (fun t => c1725 h h3 h1 h7 t h5 _x27)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c1273 h h3 h1 h7 h6 t h4)
  exact c460 h _x5 _x3 h8 h2 h0 h9
theorem c5050 (_x7 : p 0 7) (_x15 : ¬ p 2 4) (_x11 : p 1 5) (_x18 : ¬ p 2 7) (_x24 : ¬ p 4 6) (_x5 : p 0 5) (_x22 : p 3 7) (_x9 : p 1 3) (_x12 : p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) : False := by
  have h0 : ¬ p 5 6 := fun t => c1422 h _x7 _x5 t _x12 _x9 _x22
  have h1 : ¬ p 3 6 := fun t => c1414 h _x7 _x5 _x11 _x12 t _x22
  have h2 : p 0 6 := Classical.byContradiction (fun t => c1923 h t _x4 _x15 _x18 _x27 h0)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c2601 h _x18 _x15 _x24 h1 t _x27)
  exact c1432 h _x7 h2 _x12 _x11 h3 _x22
theorem c5051 (_x15 : ¬ p 2 4) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x24 : ¬ p 4 6) (_x5 : p 0 5) (_x22 : p 3 7) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5049 h t _x24 _x5 _x22 _x9 _x27 _x3 _x2
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2459 h t h0 _x24 _x17 _x18 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 0 7 := fun t => c5050 h t _x15 h1 _x18 _x24 _x5 _x22 _x9 h2 _x27 h3
  have h5 : p 2 5 := Classical.byContradiction (fun t => c1929 h h4 h3 _x24 _x17 t _x27)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c1921 h h4 h3 _x15 _x17 t _x27)
  exact c436 h _x3 _x2 h5 h6 h2 _x9
theorem c5052 (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x24 : ¬ p 4 6) (_x5 : p 0 5) (_x22 : p 3 7) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5049 h t _x24 _x5 _x22 _x9 _x27 _x3 _x2
  have h1 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 1 5 := Classical.byContradiction (fun t => c2459 h t h0 _x24 _x17 _x18 _x27)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c5051 h t _x18 _x17 _x24 _x5 _x22 _x9 _x27 _x3 _x2)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c4332 h h3 t _x27 _x18 _x17 h4 _x9 _x5 _x3 _x2)
  have h6 : ¬ p 3 4 := fun t => c74 h _x5 _x2 h4 t _x9 h3
  have h7 : ¬ p 2 3 := fun t => c428 h _x5 _x2 t h5 h1 h3
  have h8 : ¬ p 0 7 := fun t => c1414 h t _x5 h3 h1 h5 _x22
  have h9 : ¬ p 2 5 := fun t => c432 h _x3 _x2 t h3 h1 h5
  exact c1725 h h8 h2 h6 h7 h9 _x27
theorem c5053 (_x17 : ¬ p 2 6) (_x24 : ¬ p 4 6) (_x5 : p 0 5) (_x22 : p 3 7) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5049 h t _x24 _x5 _x22 _x9 _x27 _x3 _x2
  have h1 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 2 7 := Classical.byContradiction (fun t => c5052 h t _x17 _x24 _x5 _x22 _x9 _x27 _x3 _x2)
  have h4 : ¬ p 0 6 := fun t => c644 h t _x2 h3 _x22 _x9 h1
  have h5 : ¬ p 1 5 := fun t => c562 h _x5 _x2 h3 _x22 _x9 t
  have h6 : p 2 5 := Classical.byContradiction (fun t => c761 h h4 h2 h0 h5 t _x17)
  have h7 : ¬ p 1 7 := fun t => c572 h _x5 _x3 _x9 t h3 h6
  have h8 : ¬ p 5 6 := fun t => c436 h _x3 _x2 h6 t h1 _x9
  exact c1467 h h4 h2 h0 h7 _x27 h8
theorem c5054 (_x24 : ¬ p 4 6) (_x5 : p 0 5) (_x22 : p 3 7) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 1 4 := fun t => c5049 h t _x24 _x5 _x22 _x9 _x27 _x3 _x2
  have h3 : p 2 6 := Classical.byContradiction (fun t => c5053 h t _x24 _x5 _x22 _x9 _x27 _x3 _x2)
  have h4 : ¬ p 0 7 := fun t => c634 h t _x2 h3 h0 _x9 _x22
  have h5 : ¬ p 1 7 := fun t => c636 h _x3 _x2 h3 h0 t _x22
  have h6 : ¬ p 2 5 := fun t => c452 h _x5 _x3 _x9 h0 h3 t
  have h7 : ¬ p 3 5 := fun t => c438 h _x5 _x2 h3 h0 _x9 t
  have h8 : p 1 2 := Classical.byContradiction (fun t => c877 h h4 h1 h2 t h6 _x27)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c2001 h h4 h1 _x24 t h7 _x27)
  have h10 : ¬ p 5 6 := fun t => c448 h _x5 _x3 _x9 h8 h3 t
  have h11 : ¬ p 1 5 := fun t => c442 h _x5 _x2 h3 h9 _x9 t
  exact c1477 h h4 h1 _x24 h10 h11 h5
theorem c5055 (_x10 : p 1 4) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x22 : p 3 7) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c5054 h t _x5 _x22 _x9 _x27 _x3 _x2)
  have h2 : ¬ p 4 5 := fun t => c1114 h _x5 _x3 _x9 h0 h1 t
  have h3 : ¬ p 2 4 := fun t => c196 h _x3 _x2 t h1 h0 _x9
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 5 6 := fun t => c1108 h _x5 _x3 _x9 _x10 h1 t
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1921 h t h4 h3 _x17 h5 _x27)
  have h7 : ¬ p 4 7 := fun t => c1322 h h6 _x3 _x9 h0 h1 t
  have h8 : ¬ p 0 6 := fun t => c1366 h h6 t h1 _x10 _x9 _x22
  have h9 : p 2 7 := Classical.byContradiction (fun t => c1927 h h8 h4 h2 _x27 t _x17)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c1939 h h8 h4 h7 _x27 t _x17)
  have h11 : ¬ p 1 5 := fun t => c562 h _x5 _x2 h9 _x22 _x9 t
  have h12 : ¬ p 1 7 := fun t => c572 h _x5 _x3 _x9 t h9 h10
  exact c2477 h h12 h11 h5 _x17 h3 h7
theorem c5056 (_x7 : p 0 7) (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x22 : p 3 7) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c5054 h t _x5 _x22 _x9 _x27 _x3 _x2)
  have h2 : ¬ p 4 5 := fun t => c1114 h _x5 _x3 _x9 h0 h1 t
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : p 0 6 := Classical.byContradiction (fun t => c1927 h t h3 h2 _x27 _x18 _x17)
  have h5 : ¬ p 1 4 := fun t => c5055 h t _x17 _x5 _x22 _x9 _x27 _x3 _x2
  have h6 : ¬ p 2 4 := fun t => c196 h _x3 _x2 t h1 h0 _x9
  have h7 : ¬ p 4 7 := fun t => c1322 h _x7 _x3 _x9 h0 h1 t
  have h8 : ¬ p 5 6 := fun t => c1422 h _x7 _x5 t h0 _x9 _x22
  have h9 : p 1 7 := Classical.byContradiction (fun t => c2449 h t h5 h6 _x17 h8 _x27)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c2465 h t h5 h7 _x18 _x17 h8)
  have h11 : ¬ p 2 3 := fun t => c548 h _x5 _x2 t _x22 h9 h10
  have h12 : ¬ p 3 6 := fun t => c1416 h h4 _x5 h10 h9 _x22 t
  exact c2581 h _x18 h11 h12 h8 h2 h7
theorem c5057 (_x7 : ¬ p 0 7) (_x10 : ¬ p 1 4) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : p 5 6 := Classical.byContradiction (fun t => c1921 h _x7 h1 _x15 _x17 t _x27)
  have h3 : ¬ p 2 3 := fun t => c424 h _x5 _x2 t _x9 h0 h2
  have h4 : ¬ p 2 5 := fun t => c436 h _x3 _x2 t h2 h0 _x9
  have h5 : p 3 5 := Classical.byContradiction (fun t => c1717 h _x7 h1 _x15 h3 t _x27)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c877 h _x7 h1 _x10 t h4 _x27)
  exact c420 h _x3 _x2 h6 h0 h2 h5
theorem c5058 (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x22 : p 3 7) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c5054 h t _x5 _x22 _x9 _x27 _x3 _x2)
  have h2 : ¬ p 2 4 := fun t => c196 h _x3 _x2 t h1 h0 _x9
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 1 4 := fun t => c5055 h t _x17 _x5 _x22 _x9 _x27 _x3 _x2
  have h5 : p 0 7 := Classical.byContradiction (fun t => c5057 h t h4 _x17 h2 _x5 _x9 _x27 _x3 _x2)
  have h6 : ¬ p 5 6 := fun t => c1422 h h5 _x5 t h0 _x9 _x22
  have h7 : p 2 7 := Classical.byContradiction (fun t => c5056 h h5 t _x17 _x5 _x22 _x9 _x27 _x3 _x2)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c2449 h t h4 h2 _x17 h6 _x27)
  have h9 : ¬ p 0 6 := fun t => c644 h t _x2 h7 _x22 _x9 h0
  have h10 : ¬ p 1 5 := fun t => c562 h _x5 _x2 h7 _x22 _x9 t
  have h11 : ¬ p 2 5 := fun t => c572 h _x5 _x3 _x9 h8 h7 t
  exact c761 h h9 h3 h4 h10 h11 _x17
theorem c5059 (_x5 : p 0 5) (_x22 : p 3 7) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : p 4 6 := Classical.byContradiction (fun t => c5054 h t _x5 _x22 _x9 _x27 _x3 _x2)
  have h3 : ¬ p 2 4 := fun t => c196 h _x3 _x2 t h2 h0 _x9
  have h4 : p 2 6 := Classical.byContradiction (fun t => c5058 h t _x5 _x22 _x9 _x27 _x3 _x2)
  have h5 : ¬ p 0 7 := fun t => c634 h t _x2 h4 h0 _x9 _x22
  have h6 : ¬ p 1 7 := fun t => c636 h _x3 _x2 h4 h0 t _x22
  have h7 : ¬ p 2 5 := fun t => c452 h _x5 _x3 _x9 h0 h4 t
  have h8 : ¬ p 3 5 := fun t => c438 h _x5 _x2 h4 h0 _x9 t
  have h9 : ¬ p 1 4 := fun t => c204 h _x3 _x2 h4 h2 t _x9
  have h10 : p 2 3 := Classical.byContradiction (fun t => c2245 h h6 h9 h3 t h8 _x27)
  have h11 : p 1 5 := Classical.byContradiction (fun t => c889 h h5 h1 h3 h7 t h6)
  exact c460 h _x5 _x3 h10 h4 h0 h11
theorem c5060 (_x24 : ¬ p 4 6) (_x10 : p 1 4) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5059 h t _x22 _x9 _x27 _x3 _x2
  have h1 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 2 7 := Classical.byContradiction (fun t => c1931 h h0 h2 _x24 _x17 t _x27)
  have h4 : ¬ p 0 6 := fun t => c644 h t _x2 h3 _x22 _x9 h1
  have h5 : ¬ p 4 7 := fun t => c324 h _x3 _x2 h3 t _x10 _x9
  have h6 : p 2 5 := Classical.byContradiction (fun t => c1939 h h4 h2 h5 _x27 t _x17)
  have h7 : p 2 4 := Classical.byContradiction (fun t => c1955 h h4 h0 _x27 h5 t _x17)
  have h8 : ¬ p 5 6 := fun t => c436 h _x3 _x2 h6 t h1 _x9
  have h9 : ¬ p 0 1 := fun t => c268 h _x3 t _x10 h7 h3 _x22
  have h10 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h7 _x10 t _x22
  exact c1459 h h0 h9 h10 h5 _x24 h8
theorem c5061 (_x7 : p 0 7) (_x15 : ¬ p 2 4) (_x24 : p 4 6) (_x10 : p 1 4) (_x17 : ¬ p 2 6) (_x5 : ¬ p 0 5) (_x22 : p 3 7) (_x9 : p 1 3) (_x12 : p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 4 7 := fun t => c1322 h _x7 _x3 _x9 _x12 _x24 t
  have h1 : ¬ p 0 6 := fun t => c1366 h _x7 t _x24 _x10 _x9 _x22
  exact c1955 h h1 _x5 _x27 h0 _x15 _x17
theorem c5062 (_x6 : ¬ p 0 6) (_x18 : ¬ p 2 7) (_x16 : ¬ p 2 5) (_x26 : p 5 6) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x9 : p 1 3) (_x12 : p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c1927 h _x6 _x4 t _x27 _x18 _x17)
  have h1 : p 4 7 := Classical.byContradiction (fun t => c1939 h _x6 _x4 t _x27 _x16 _x17)
  exact c2514 h _x12 _x9 _x22 h1 h0 _x26
theorem c5063 (_x6 : p 0 6) (_x26 : p 5 6) (_x7 : ¬ p 0 7) (_x24 : p 4 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h1 : ¬ p 2 5 := fun t => c436 h _x3 _x2 t _x26 h0 _x9
  have h2 : ¬ p 2 4 := fun t => c196 h _x3 _x2 t _x24 h0 _x9
  have h3 : ¬ p 0 5 := fun t => c5059 h t _x22 _x9 _x27 _x3 _x2
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 4 7 := fun t => c1340 h _x6 _x3 _x22 t _x10 h0
  have h6 : ¬ p 1 7 := fun t => c1336 h _x6 _x3 _x22 t _x10 _x24
  have h7 : ¬ p 2 3 := fun t => c182 h _x6 _x2 t _x9 _x10 _x24
  have h8 : p 0 1 := Classical.byContradiction (fun t => c833 h h3 t h6 h5 h2 h1)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c1717 h _x7 h4 h2 h7 t _x27)
  exact c1080 h _x3 h8 _x10 _x24 _x26 h9
theorem c5064 (_x10 : p 1 4) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5059 h t _x22 _x9 _x27 _x3 _x2
  have h1 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 4 6 := Classical.byContradiction (fun t => c5060 h t _x10 _x17 _x22 _x9 _x27 _x3 _x2)
  have h4 : ¬ p 2 4 := fun t => c196 h _x3 _x2 t h3 h1 _x9
  have h5 : ¬ p 0 7 := fun t => c5061 h t h4 h3 _x10 _x17 h0 _x22 _x9 h1 _x27 _x3
  have h6 : p 5 6 := Classical.byContradiction (fun t => c1921 h h5 h2 h4 _x17 t _x27)
  have h7 : ¬ p 2 5 := fun t => c436 h _x3 _x2 t h6 h1 _x9
  have h8 : ¬ p 0 6 := fun t => c5063 h t h6 h5 h3 _x10 _x22 _x9 _x27 _x3 _x2
  have h9 : p 4 7 := Classical.byContradiction (fun t => c1939 h h8 h2 t _x27 h7 _x17)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c5062 h h8 t h7 h6 _x17 _x22 _x9 h1 _x27 h2)
  exact c324 h _x3 _x2 h10 h9 _x10 _x9
theorem c5065 (_x15 : ¬ p 2 4) (_x21 : ¬ p 3 6) (_x13 : p 1 7) (_x6 : ¬ p 0 6) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x17 : ¬ p 2 6) (_x5 : ¬ p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : p 1 5 := Classical.byContradiction (fun t => c783 h _x6 _x5 t _x10 _x15 _x17)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c1603 h _x5 h0 _x15 _x17 _x21 t)
  exact c560 h _x3 _x2 _x18 _x13 h1 h2
theorem c5066 (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5064 h t _x17 _x22 _x9 _x27 _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c5059 h t _x22 _x9 _x27 _x3 _x2
  have h2 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : p 2 7 := Classical.byContradiction (fun t => c1931 h h1 h3 _x24 _x17 t _x27)
  have h5 : ¬ p 0 6 := fun t => c644 h t _x2 h4 _x22 _x9 h2
  have h6 : p 1 7 := Classical.byContradiction (fun t => c1497 h h5 h1 _x27 t h0 _x24)
  have h7 : ¬ p 3 6 := fun t => c642 h _x3 _x2 h4 h6 h2 t
  have h8 : p 2 4 := Classical.byContradiction (fun t => c5065 h t h7 h6 h5 h4 h0 _x17 h1 _x3 _x2)
  have h9 : ¬ p 4 7 := fun t => c316 h _x3 _x2 h8 t h6 _x9
  have h10 : p 2 5 := Classical.byContradiction (fun t => c1939 h h5 h3 h9 _x27 t _x17)
  have h11 : p 3 4 := Classical.byContradiction (fun t => c2027 h h5 h1 _x27 h9 t h7)
  have h12 : ¬ p 5 6 := fun t => c436 h _x3 _x2 h10 t h2 _x9
  have h13 : ¬ p 1 5 := fun t => c552 h _x3 _x2 h10 t h6 _x22
  exact c4129 h h6 h13 h8 h12 _x9 h11 h0 h5 _x3 _x2
theorem c5067 (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c5066 h t _x17 _x22 _x9 _x27 _x3 _x2)
  have h2 : ¬ p 2 4 := fun t => c196 h _x3 _x2 t h1 h0 _x9
  have h3 : ¬ p 1 4 := fun t => c5064 h t _x17 _x22 _x9 _x27 _x3 _x2
  have h4 : ¬ p 0 5 := fun t => c5059 h t _x22 _x9 _x27 _x3 _x2
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : p 1 2 := Classical.byContradiction (fun t => c879 h h4 h5 h3 t _x18 _x27)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c807 h h4 t h3 h2 _x18 _x27)
  have h8 : ¬ p 3 4 := fun t => c180 h _x3 _x2 h6 h0 h1 t
  have h9 : ¬ p 4 7 := fun t => c1312 h _x3 h7 h0 h1 t _x22
  have h10 : p 2 3 := Classical.byContradiction (fun t => c1727 h h4 h5 h8 t _x18 _x27)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c1955 h t h4 _x27 h9 h2 _x17)
  have h12 : p 5 6 := Classical.byContradiction (fun t => c1937 h h4 h5 h9 _x18 _x17 t)
  have h13 : ¬ p 1 7 := fun t => c632 h h11 _x2 h10 _x22 t h0
  have h14 : ¬ p 1 5 := fun t => c422 h h11 _x2 h10 _x9 t h12
  exact c891 h h4 h5 h2 _x18 h13 h14
theorem c5068 (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5059 h t _x22 _x9 _x27 _x3 _x2
  have h1 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c5064 h t _x17 _x22 _x9 _x27 _x3 _x2
  have h3 : p 4 6 := Classical.byContradiction (fun t => c5066 h t _x17 _x22 _x9 _x27 _x3 _x2)
  have h4 : ¬ p 2 4 := fun t => c196 h _x3 _x2 t h3 h1 _x9
  have h5 : p 2 7 := Classical.byContradiction (fun t => c5067 h t _x17 _x22 _x9 _x27 _x3 _x2)
  have h6 : ¬ p 0 6 := fun t => c644 h t _x2 h5 _x22 _x9 h1
  have h7 : p 1 5 := Classical.byContradiction (fun t => c783 h h6 h0 t h2 h4 _x17)
  have h8 : p 4 7 := Classical.byContradiction (fun t => c1955 h h6 h0 _x27 t h4 _x17)
  have h9 : ¬ p 2 5 := fun t => c2472 h h1 h7 t h5 h8 h3
  have h10 : ¬ p 0 1 := fun t => c928 h _x2 t h1 h3 h8 h5
  have h11 : ¬ p 0 7 := fun t => c1322 h t _x3 _x9 h1 h3 h8
  exact c805 h h11 h10 h2 h4 h9 _x27
theorem c5069 (_x18 : ¬ p 2 7) (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x13 : ¬ p 1 7) (_x7 : ¬ p 0 7) (_x17 : p 2 6) (_x5 : ¬ p 0 5) (_x9 : p 1 3) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : p 5 6 := Classical.byContradiction (fun t => c1951 h _x7 _x5 t _x24 _x15 _x18)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c891 h _x5 h0 _x15 _x18 _x13 t)
  exact c444 h _x3 _x2 _x17 h1 h2 _x9
theorem c5070 (_x15 : ¬ p 2 4) (_x10 : p 1 4) (_x22 : p 3 7) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5068 h t _x22 _x9 _x27 _x3 _x2)
  have h1 : ¬ p 4 6 := fun t => c204 h _x3 _x2 h0 t _x10 _x9
  have h2 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h3 : ¬ p 1 7 := fun t => c636 h _x3 _x2 h0 h2 t _x22
  have h4 : ¬ p 0 7 := fun t => c634 h t _x2 h0 h2 _x9 _x22
  have h5 : ¬ p 0 5 := fun t => c5059 h t _x22 _x9 _x27 _x3 _x2
  have h6 : p 2 7 := Classical.byContradiction (fun t => c5069 h t _x15 h1 h3 h4 h0 h5 _x9 _x3 _x2)
  have h7 : ¬ p 0 6 := fun t => c644 h t _x2 h6 _x22 _x9 h2
  have h8 : ¬ p 0 1 := fun t => c612 h _x3 t h2 h0 h6 _x22
  have h9 : p 2 5 := Classical.byContradiction (fun t => c1961 h h4 h7 h1 _x15 t _x27)
  have h10 : p 4 5 := Classical.byContradiction (fun t => c1461 h h7 h8 h3 _x27 t h1)
  exact c84 h _x3 _x2 h9 h10 _x10 _x9
theorem c5071 (_x10 : p 1 4) (_x22 : p 3 7) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5068 h t _x22 _x9 _x27 _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c5059 h t _x22 _x9 _x27 _x3 _x2
  have h2 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h3 : ¬ p 3 4 := fun t => c200 h _x3 _x2 h0 h2 _x10 t
  have h4 : p 2 4 := Classical.byContradiction (fun t => c5070 h t _x10 _x22 _x9 _x27 _x3 _x2)
  have h5 : ¬ p 0 6 := fun t => c210 h t _x3 _x9 _x10 h4 h0
  have h6 : ¬ p 3 6 := fun t => c192 h _x3 _x2 h4 _x10 h2 t
  have h7 : ¬ p 4 7 := fun t => c2324 h h2 _x9 _x22 t h4 h0
  exact c2027 h h5 h1 _x27 h7 h3 h6
theorem c5072 (_x24 : ¬ p 4 6) (_x22 : p 3 7) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5071 h t _x22 _x9 _x27 _x3 _x2
  have h1 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c5068 h t _x22 _x9 _x27 _x3 _x2)
  have h3 : ¬ p 1 7 := fun t => c636 h _x3 _x2 h2 h1 t _x22
  have h4 : ¬ p 0 7 := fun t => c634 h t _x2 h2 h1 _x9 _x22
  have h5 : ¬ p 0 5 := fun t => c5059 h t _x22 _x9 _x27 _x3 _x2
  have h6 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h7 : p 0 6 := Classical.byContradiction (fun t => c1497 h t h5 _x27 h3 h0 _x24)
  have h8 : p 5 6 := Classical.byContradiction (fun t => c1495 h h4 h5 t _x24 h0 h3)
  have h9 : ¬ p 2 7 := fun t => c644 h h7 _x2 t _x22 _x9 h1
  have h10 : ¬ p 2 5 := fun t => c436 h _x3 _x2 t h8 h1 _x9
  exact c883 h h5 h6 h0 h3 h9 h10
theorem c5073 (_x22 : p 3 7) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 0 5 := fun t => c5059 h t _x22 _x9 _x27 _x3 _x2
  have h3 : p 2 6 := Classical.byContradiction (fun t => c5068 h t _x22 _x9 _x27 _x3 _x2)
  have h4 : ¬ p 0 7 := fun t => c634 h t _x2 h3 h0 _x9 _x22
  have h5 : ¬ p 1 7 := fun t => c636 h _x3 _x2 h3 h0 t _x22
  have h6 : ¬ p 1 4 := fun t => c5071 h t _x22 _x9 _x27 _x3 _x2
  have h7 : p 4 6 := Classical.byContradiction (fun t => c5072 h t _x22 _x9 _x27 _x3 _x2)
  have h8 : ¬ p 2 4 := fun t => c196 h _x3 _x2 t h7 h0 _x9
  have h9 : p 1 2 := Classical.byContradiction (fun t => c887 h h2 h1 h8 t h5 _x27)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c907 h h4 h2 t h8 h6 h5)
  have h11 : ¬ p 3 4 := fun t => c180 h _x3 _x2 h9 h0 h7 t
  have h12 : ¬ p 5 6 := fun t => c436 h _x3 _x2 h10 t h0 _x9
  have h13 : p 3 5 := Classical.byContradiction (fun t => c1291 h h4 h2 t h11 h6 h5)
  have h14 : p 0 6 := Classical.byContradiction (fun t => c1467 h t h1 h6 h5 _x27 h12)
  exact c434 h h14 _x2 h10 h13 _x9 h0
theorem c5074 (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x5 : p 0 5) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5073 h t _x9 _x27 _x3 _x2
  have h1 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 3 6 := Classical.byContradiction (fun t => c4308 h _x27 _x17 h0 _x24 t _x15 _x9 _x10 _x3 _x2)
  have h4 : ¬ p 4 5 := fun t => c1134 h _x5 _x3 h3 h1 _x10 t
  have h5 : p 2 3 := Classical.byContradiction (fun t => c2589 h _x17 t h0 _x27 h4 _x24)
  have h6 : ¬ p 5 6 := fun t => c424 h _x5 _x2 h5 _x9 h1 t
  have h7 : ¬ p 1 5 := fun t => c428 h _x5 _x2 h5 h3 h1 t
  have h8 : p 3 4 := Classical.byContradiction (fun t => c2595 h _x17 _x15 t h0 _x27 h6)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1921 h t h2 _x15 _x17 h6 _x27)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c705 h h2 t h7 h6 _x17 _x15)
  have h11 : ¬ p 0 6 := fun t => c186 h t _x2 h5 h8 _x10 h1
  have h12 : ¬ p 4 7 := fun t => c302 h h9 _x2 h5 _x9 _x10 t
  have h13 : ¬ p 2 5 := fun t => c30 h _x5 h10 _x10 h8 h5 t
  exact c1939 h h11 h2 h12 _x27 h13 _x17
theorem c5075 (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x5 : p 0 5) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5073 h t _x9 _x27 _x3 _x2
  have h1 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c5074 h t _x24 _x17 _x10 _x5 _x9 _x27 _x3 _x2)
  have h4 : ¬ p 5 6 := fun t => c736 h _x5 _x2 h3 _x10 h1 t
  have h5 : ¬ p 3 5 := fun t => c70 h _x5 _x2 h3 _x10 _x9 t
  have h6 : ¬ p 2 5 := fun t => c90 h _x5 _x3 _x9 _x10 h3 t
  have h7 : ¬ p 3 6 := fun t => c192 h _x3 _x2 h3 _x10 h1 t
  have h8 : p 0 7 := Classical.byContradiction (fun t => c2005 h t h2 _x24 h4 h5 h0)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c2615 h _x17 h6 h5 h0 t _x24)
  have h10 : p 3 4 := Classical.byContradiction (fun t => c2625 h _x17 h6 _x27 h0 t _x24)
  have h11 : ¬ p 2 7 := fun t => c330 h h8 _x3 _x9 _x10 h3 t
  have h12 : p 1 5 := Classical.byContradiction (fun t => c4331 h t h4 h7 _x27 h11 h8 _x17 h0 h6 h3 _x9 _x5 _x3)
  exact c1286 h h8 _x5 h12 _x9 h10 h9
theorem c5076 (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x5 : p 0 5) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5073 h t _x9 _x27 _x3 _x2
  have h1 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 4 6 := Classical.byContradiction (fun t => c5075 h t _x17 _x10 _x5 _x9 _x27 _x3 _x2)
  have h4 : ¬ p 2 4 := fun t => c196 h _x3 _x2 t h3 h1 _x9
  have h5 : ¬ p 4 5 := fun t => c1114 h _x5 _x3 _x9 h1 h3 t
  have h6 : ¬ p 5 6 := fun t => c1108 h _x5 _x3 _x9 _x10 h3 t
  have h7 : p 3 6 := Classical.byContradiction (fun t => c2599 h _x17 h4 h5 _x27 h0 t)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c2595 h _x17 h4 t h0 _x27 h6)
  have h9 : ¬ p 1 5 := fun t => c4817 h h6 t h7 _x17 h0 _x10 h4 _x5 _x27 _x3 _x2
  have h10 : ¬ p 1 2 := fun t => c176 h _x3 _x2 t _x10 h3 h7
  have h11 : ¬ p 0 6 := fun t => c3997 h h1 _x17 _x27 h8 h4 h0 _x10 h6 t _x5 _x3 _x2
  exact c765 h h11 h2 h4 h10 h9 h6
theorem c5077 (_x15 : ¬ p 2 4) (_x10 : p 1 4) (_x5 : p 0 5) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5076 h t _x10 _x5 _x9 _x27 _x3 _x2)
  have h2 : ¬ p 3 4 := fun t => c200 h _x3 _x2 h1 h0 _x10 t
  have h3 : ¬ p 4 6 := fun t => c204 h _x3 _x2 h1 t _x10 _x9
  have h4 : ¬ p 3 5 := fun t => c438 h _x5 _x2 h1 h0 _x9 t
  have h5 : ¬ p 2 5 := fun t => c452 h _x5 _x3 _x9 h0 h1 t
  have h6 : ¬ p 3 7 := fun t => c5073 h t _x9 _x27 _x3 _x2
  have h7 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1721 h t h7 _x15 h5 h4 h6)
  have h9 : ¬ p 5 6 := fun t => c4064 h t _x27 h1 _x9 _x15 h2 h6 _x5 _x3 _x2
  have h10 : ¬ p 2 7 := fun t => c646 h h8 _x3 _x9 h0 h1 t
  exact c2623 h h10 h5 h9 h3 h2 h6
theorem c5078 (_x10 : p 1 4) (_x5 : p 0 5) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5073 h t _x9 _x27 _x3 _x2
  have h1 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c5076 h t _x10 _x5 _x9 _x27 _x3 _x2)
  have h3 : ¬ p 2 5 := fun t => c452 h _x5 _x3 _x9 h1 h2 t
  have h4 : ¬ p 3 5 := fun t => c438 h _x5 _x2 h2 h1 _x9 t
  have h5 : ¬ p 4 6 := fun t => c204 h _x3 _x2 h2 t _x10 _x9
  have h6 : ¬ p 4 5 := fun t => c750 h _x5 _x2 h2 h1 _x10 t
  have h7 : p 2 4 := Classical.byContradiction (fun t => c5077 h t _x10 _x5 _x9 _x27 _x3 _x2)
  have h8 : ¬ p 0 6 := fun t => c210 h t _x3 _x9 _x10 h7 h2
  have h9 : ¬ p 3 6 := fun t => c192 h _x3 _x2 h7 _x10 h1 t
  exact c4335 h h6 h5 h9 h0 h3 h4 h7 _x9 _x10 h8 _x3
theorem c5079 (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x7 : p 0 7) (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x22 : ¬ p 3 7) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c959 h _x6 _x4 _x10 t _x18 _x17)
  have h1 : p 5 6 := Classical.byContradiction (fun t => c1923 h _x6 _x4 _x15 _x18 _x27 t)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c1799 h _x6 _x4 _x15 _x18 _x22 t)
  exact c1424 h _x7 _x5 h1 h2 _x9 h0
theorem c5080 (_x26 : ¬ p 5 6) (_x18 : p 2 7) (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5078 h t _x5 _x9 _x27 _x3 _x2
  have h1 : p 0 7 := Classical.byContradiction (fun t => c5057 h t h0 _x17 _x15 _x5 _x9 _x27 _x3 _x2)
  have h2 : ¬ p 3 7 := fun t => c5073 h t _x9 _x27 _x3 _x2
  have h3 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c2449 h t h0 _x15 _x17 _x26 _x27)
  have h5 : p 3 4 := Classical.byContradiction (fun t => c2595 h _x17 _x15 t h2 _x27 _x26)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c2591 h _x15 t h2 _x27 _x26 _x24)
  have h7 : ¬ p 3 6 := fun t => c642 h _x3 _x2 _x18 h4 h3 t
  have h8 : p 1 5 := Classical.byContradiction (fun t => c3664 h h7 _x15 _x17 _x27 h2 h5 t _x9 _x5 _x2)
  exact c592 h h1 _x5 h8 _x9 h6 _x18
theorem c5081 (_x18 : p 2 7) (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5078 h t _x5 _x9 _x27 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c5073 h t _x9 _x27 _x3 _x2
  have h2 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c5080 h t _x18 _x15 _x24 _x17 _x5 _x9 _x27 _x3 _x2)
  have h4 : ¬ p 2 3 := fun t => c424 h _x5 _x2 t _x9 h2 h3
  have h5 : ¬ p 1 7 := fun t => c1026 h _x5 _x2 _x18 t h2 h3
  exact c2333 h h5 h0 _x24 _x17 h4 h1
theorem c5082 (_x26 : ¬ p 5 6) (_x18 : ¬ p 2 7) (_x7 : p 0 7) (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x27 : ¬ p 5 7) (_x2 : p 0 2) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c2459 h t _x10 _x24 _x17 _x18 _x27)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c2449 h t _x10 _x15 _x17 _x26 _x27)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c2591 h _x15 t _x22 _x27 _x26 _x24)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c2605 h _x18 _x15 _x24 _x26 t _x22)
  exact c546 h _x7 _x2 h2 h3 h0 h1
theorem c5083 (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5078 h t _x5 _x9 _x27 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c5073 h t _x9 _x27 _x3 _x2
  have h2 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : p 0 7 := Classical.byContradiction (fun t => c5057 h t h0 _x17 _x15 _x5 _x9 _x27 _x3 _x2)
  have h5 : ¬ p 2 7 := fun t => c5081 h t _x15 _x24 _x17 _x5 _x9 _x27 _x3 _x2
  have h6 : p 0 6 := Classical.byContradiction (fun t => c5079 h h5 t h4 _x15 _x17 h0 _x5 h1 _x9 _x27 h3)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c5082 h t h5 h4 _x15 _x24 _x17 h0 h1 _x27 _x2)
  have h8 : ¬ p 2 3 := fun t => c424 h _x5 _x2 t _x9 h2 h7
  have h9 : ¬ p 2 5 := fun t => c436 h _x3 _x2 t h7 h2 _x9
  have h10 : p 4 5 := Classical.byContradiction (fun t => c2589 h _x17 h8 h1 _x27 t _x24)
  have h11 : p 3 4 := Classical.byContradiction (fun t => c2625 h _x17 h9 _x27 h1 t _x24)
  exact c1176 h h6 _x5 h10 h11 _x9 h2
theorem c5084 (_x18 : ¬ p 2 7) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c5083 h t _x24 _x17 _x5 _x9 _x27 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c5078 h t _x5 _x9 _x27 _x3 _x2
  have h2 : ¬ p 3 7 := fun t => c5073 h t _x9 _x27 _x3 _x2
  have h3 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c2459 h t h1 _x24 _x17 _x18 _x27)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c4332 h h4 t _x27 _x18 _x17 h0 _x9 _x5 _x3 _x2)
  have h6 : ¬ p 3 4 := fun t => c74 h _x5 _x2 h0 t _x9 h4
  have h7 : ¬ p 2 5 := fun t => c432 h _x3 _x2 t h4 h3 h5
  exact c2625 h _x17 h7 _x27 h2 h6 _x24
theorem c5085 (_x6 : ¬ p 0 6) (_x26 : ¬ p 5 6) (_x7 : p 0 7) (_x15 : p 2 4) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c1467 h _x6 _x4 _x10 t _x27 _x26)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c1995 h _x6 _x4 t _x22 _x27 _x26)
  exact c314 h _x7 _x2 _x15 h1 _x9 h0
theorem c5086 (_x26 : ¬ p 5 6) (_x7 : p 0 7) (_x18 : p 2 7) (_x15 : p 2 4) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x9 : p 1 3) (_x12 : p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c5085 h t _x26 _x7 _x15 _x10 _x22 _x9 _x27 _x4 _x2)
  have h1 : ¬ p 2 3 := fun t => c664 h _x7 h0 _x12 _x9 t _x18
  have h2 : ¬ p 3 4 := fun t => c194 h h0 _x2 _x15 t _x9 _x12
  have h3 : p 4 5 := Classical.byContradiction (fun t => c2589 h _x17 h1 _x22 _x27 t _x24)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c2135 h t _x10 h2 h1 _x17 _x26)
  exact c738 h h0 _x2 _x15 h3 h4 _x12
theorem c5087 (_x26 : p 5 6) (_x18 : p 2 7) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x22 : ¬ p 3 7) (_x9 : p 1 3) (_x12 : p 1 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 3 := fun t => c424 h _x5 _x2 t _x9 _x12 _x26
  have h1 : ¬ p 1 7 := fun t => c1026 h _x5 _x2 _x18 t _x12 _x26
  exact c2333 h h1 _x10 _x24 _x17 h0 _x22
theorem c5088 (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5078 h t _x5 _x9 _x27 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c5073 h t _x9 _x27 _x3 _x2
  have h2 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : p 2 4 := Classical.byContradiction (fun t => c5083 h t _x24 _x17 _x5 _x9 _x27 _x3 _x2)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c5084 h t _x24 _x17 _x5 _x9 _x27 _x3 _x2)
  have h6 : ¬ p 5 6 := fun t => c5087 h t h5 _x24 _x17 h0 _x5 h1 _x9 h2 _x2
  have h7 : ¬ p 0 7 := fun t => c5086 h h6 t h5 h4 _x24 _x17 h0 h1 _x9 h2 _x27 h3 _x2
  have h8 : p 2 3 := Classical.byContradiction (fun t => c1805 h h7 h3 _x24 _x17 t h1)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c1929 h h7 h3 _x24 _x17 t _x27)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c1441 h h7 t h0 _x24 h6 _x27)
  have h11 : ¬ p 4 5 := fun t => c14 h _x5 h10 _x9 h8 h4 t
  have h12 : ¬ p 1 7 := fun t => c572 h _x5 _x3 _x9 t h5 h9
  have h13 : ¬ p 0 6 := fun t => c476 h t _x5 h9 h8 _x9 h2
  exact c1511 h h7 h13 h6 h11 h0 h12
theorem c5090 (_x26 : p 5 6) (_x21 : p 3 6) (_x23 : ¬ p 4 5) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x22 : ¬ p 3 7) (_x9 : p 1 3) (_x12 : p 1 6) (_x27 : ¬ p 5 7) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 3 := fun t => c424 h _x5 _x2 t _x9 _x12 _x26
  have h1 : ¬ p 1 2 := fun t => c412 h _x5 _x2 t _x9 _x21 _x26
  exact c2171 h _x10 h1 h0 _x22 _x27 _x23
theorem c5091 (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5078 h t _x5 _x9 _x27 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c5073 h t _x9 _x27 _x3 _x2
  have h2 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c5088 h t _x17 _x5 _x9 _x27 _x3 _x2)
  have h4 : ¬ p 2 4 := fun t => c196 h _x3 _x2 t h3 h2 _x9
  have h5 : ¬ p 4 5 := fun t => c1114 h _x5 _x3 _x9 h2 h3 t
  have h6 : p 0 7 := Classical.byContradiction (fun t => c5057 h t h0 _x17 h4 _x5 _x9 _x27 _x3 _x2)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c2599 h _x17 h4 h5 _x27 h1 t)
  have h8 : ¬ p 4 7 := fun t => c1322 h h6 _x3 _x9 h2 h3 t
  have h9 : ¬ p 5 6 := fun t => c5090 h t h7 h5 h0 _x5 h1 _x9 h2 _x27 _x2
  have h10 : p 1 7 := Classical.byContradiction (fun t => c2449 h t h0 h4 _x17 h9 _x27)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c2585 h _x17 t h1 h8 h5 h9)
  exact c630 h h6 _x2 h11 h7 h2 h10
theorem c5092 (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5091 h t _x5 _x9 _x27 _x3 _x2)
  have h2 : ¬ p 3 5 := fun t => c438 h _x5 _x2 h1 h0 _x9 t
  have h3 : ¬ p 2 5 := fun t => c452 h _x5 _x3 _x9 h0 h1 t
  have h4 : ¬ p 1 4 := fun t => c5078 h t _x5 _x9 _x27 _x3 _x2
  have h5 : ¬ p 3 7 := fun t => c5073 h t _x9 _x27 _x3 _x2
  have h6 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1721 h t h6 _x15 h3 h2 h5)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c2249 h t h4 _x15 h3 h2 h5)
  have h9 : ¬ p 2 7 := fun t => c646 h h7 _x3 _x9 h0 h1 t
  have h10 : ¬ p 3 6 := fun t => c638 h h7 _x2 h1 t _x9 h8
  have h11 : p 1 5 := Classical.byContradiction (fun t => c2251 h t h4 _x15 h9 h5 h2)
  have h12 : p 0 6 := Classical.byContradiction (fun t => c1799 h t h6 _x15 h9 h5 h10)
  have h13 : p 4 6 := Classical.byContradiction (fun t => c2603 h h3 _x15 t h10 h5 _x27)
  have h14 : ¬ p 5 6 := fun t => c444 h _x3 _x2 h1 t h11 _x9
  have h15 : ¬ p 3 4 := fun t => c1166 h h12 _x5 h11 _x9 t h13
  exact c3682 h _x15 h0 h14 _x27 h11 h5 h15 _x9 h7 _x5 _x3 _x2
theorem c5093 (_x26 : ¬ p 5 6) (_x18 : ¬ p 2 7) (_x7 : p 0 7) (_x24 : ¬ p 4 6) (_x15 : p 2 4) (_x16 : ¬ p 2 5) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x27 : ¬ p 5 7) (_x3 : p 0 3) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c2447 h _x10 t _x18 _x27 _x26 _x24)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2623 h _x18 _x16 _x26 _x24 t _x22)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c2461 h t _x10 _x24 _x26 _x16 _x18)
  exact c344 h _x7 _x3 h1 _x15 h0 h2
theorem c5094 (_x7 : p 0 7) (_x5 : p 0 5) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5092 h t _x5 _x9 _x27 _x3 _x2)
  have h2 : ¬ p 4 6 := fun t => c196 h _x3 _x2 h1 t h0 _x9
  have h3 : p 2 6 := Classical.byContradiction (fun t => c5091 h t _x5 _x9 _x27 _x3 _x2)
  have h4 : ¬ p 2 5 := fun t => c452 h _x5 _x3 _x9 h0 h3 t
  have h5 : ¬ p 1 4 := fun t => c5078 h t _x5 _x9 _x27 _x3 _x2
  have h6 : ¬ p 3 7 := fun t => c5073 h t _x9 _x27 _x3 _x2
  have h7 : ¬ p 2 7 := fun t => c646 h _x7 _x3 _x9 h0 h3 t
  have h8 : p 5 6 := Classical.byContradiction (fun t => c5093 h t h7 _x7 h2 h1 h4 h5 h6 _x27 _x3)
  have h9 : ¬ p 2 3 := fun t => c424 h _x5 _x2 t _x9 h0 h8
  have h10 : ¬ p 1 5 := fun t => c444 h _x3 _x2 h3 h8 t _x9
  have h11 : ¬ p 3 4 := fun t => c1576 h _x5 _x3 t h1 h3 h8
  exact c2255 h h10 h5 h11 h9 h7 _x27
theorem c5095 (_x5 : p 0 5) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5073 h t _x9 _x27 _x3 _x2
  have h1 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : ¬ p 1 4 := fun t => c5078 h t _x5 _x9 _x27 _x3 _x2
  have h4 : p 2 6 := Classical.byContradiction (fun t => c5091 h t _x5 _x9 _x27 _x3 _x2)
  have h5 : ¬ p 2 5 := fun t => c452 h _x5 _x3 _x9 h1 h4 t
  have h6 : ¬ p 3 5 := fun t => c438 h _x5 _x2 h4 h1 _x9 t
  have h7 : p 2 4 := Classical.byContradiction (fun t => c5092 h t _x5 _x9 _x27 _x3 _x2)
  have h8 : ¬ p 4 6 := fun t => c196 h _x3 _x2 h7 t h1 _x9
  have h9 : ¬ p 0 7 := fun t => c5094 h t _x5 _x9 _x27 _x3 _x2
  have h10 : p 5 6 := Classical.byContradiction (fun t => c2005 h h9 h2 h8 t h6 h0)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c877 h h9 h2 h3 t h5 _x27)
  exact c448 h _x5 _x3 _x9 h11 h4 h10
theorem c5096 (_x24 : ¬ p 4 6) (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5095 h t _x9 _x27 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c5073 h t _x9 _x27 _x3 _x2
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 2 3 := Classical.byContradiction (fun t => c1719 h h0 h2 _x15 t h1 _x27)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c2003 h h0 h2 _x24 t h1 _x27)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c1931 h h0 h2 _x24 _x17 t _x27)
  have h7 : ¬ p 4 7 := fun t => c2338 h h4 _x10 t h6 h3 h5
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1955 h t h0 _x27 h7 _x15 _x17)
  have h9 : ¬ p 0 7 := fun t => c664 h t h8 h4 _x9 h3 h6
  have h10 : p 2 5 := Classical.byContradiction (fun t => c1929 h h9 h2 _x24 _x17 t _x27)
  have h11 : p 5 6 := Classical.byContradiction (fun t => c1921 h h9 h2 _x15 _x17 t _x27)
  exact c436 h _x3 _x2 h10 h11 h4 _x9
theorem c5097 (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5095 h t _x9 _x27 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c5073 h t _x9 _x27 _x3 _x2
  have h2 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : p 2 3 := Classical.byContradiction (fun t => c1719 h h0 h3 _x15 t h1 _x27)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c5096 h t _x15 _x17 _x10 _x9 _x27 _x3 _x2)
  have h6 : ¬ p 2 7 := fun t => c4947 h _x9 _x17 h4 h0 h5 _x10 _x15 t _x27 _x3 _x2
  have h7 : ¬ p 0 6 := fun t => c182 h t _x2 h4 _x9 _x10 h5
  have h8 : p 3 5 := Classical.byContradiction (fun t => c1723 h h0 h3 _x15 h6 h1 t)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c1955 h h7 h0 _x27 t _x15 _x17)
  have h10 : p 5 6 := Classical.byContradiction (fun t => c1923 h h7 h3 _x15 h6 _x27 t)
  have h11 : ¬ p 0 1 := fun t => c1080 h _x3 t _x10 h5 h10 h8
  have h12 : ¬ p 1 7 := fun t => c2502 h t _x9 h8 h10 h5 h9
  have h13 : ¬ p 2 5 := fun t => c436 h _x3 _x2 t h10 h2 _x9
  exact c837 h h3 h11 h12 _x27 h13 _x15
theorem c5098 (_x15 : p 2 4) (_x10 : p 1 4) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5095 h t _x9 _x27 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c5073 h t _x9 _x27 _x3 _x2
  have h2 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 4 6 := fun t => c196 h _x3 _x2 _x15 t h2 _x9
  have h5 : ¬ p 3 6 := fun t => c192 h _x3 _x2 _x15 _x10 h2 t
  exact c2003 h h0 h3 h4 h5 h1 _x27
theorem c5099 (_x26 : ¬ p 5 6) (_x21 : p 3 6) (_x19 : ¬ p 3 4) (_x24 : ¬ p 4 6) (_x17 : p 2 6) (_x14 : p 2 3) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x22 : ¬ p 3 7) (_x9 : p 1 3) (_x12 : p 1 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : p 0 7 := Classical.byContradiction (fun t => c2023 h t _x5 _x26 _x24 _x19 _x22)
  have h2 : ¬ p 2 7 := fun t => c646 h h1 _x3 _x9 _x12 _x17 t
  have h3 : ¬ p 1 7 := fun t => c630 h h1 _x2 _x14 _x21 _x12 t
  have h4 : p 3 5 := Classical.byContradiction (fun t => c1723 h _x5 h0 _x15 h2 _x22 t)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c2479 h h3 t _x26 _x24 _x15 h2)
  exact c440 h _x3 _x2 _x17 _x12 h5 h4
theorem c5100 (_x10 : p 1 4) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5095 h t _x9 _x27 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c5073 h t _x9 _x27 _x3 _x2
  have h2 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 2 4 := fun t => c5098 h t _x10 _x9 _x27 _x3 _x2
  have h5 : p 2 3 := Classical.byContradiction (fun t => c1719 h h0 h3 h4 t h1 _x27)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c5097 h h4 t _x10 _x9 _x27 _x3 _x2)
  have h7 : ¬ p 4 6 := fun t => c204 h _x3 _x2 h6 t _x10 _x9
  have h8 : ¬ p 3 4 := fun t => c200 h _x3 _x2 h6 h2 _x10 t
  have h9 : p 3 6 := Classical.byContradiction (fun t => c2003 h h0 h3 h7 t h1 _x27)
  have h10 : p 5 6 := Classical.byContradiction (fun t => c5099 h t h9 h8 h7 h6 h5 h4 h0 h1 _x9 h2 _x3 _x2)
  have h11 : ¬ p 2 5 := fun t => c436 h _x3 _x2 t h10 h2 _x9
  have h12 : p 2 7 := Classical.byContradiction (fun t => c1731 h h0 h3 h8 h1 t h11)
  have h13 : p 0 7 := Classical.byContradiction (fun t => c1743 h t h0 h11 h4 h8 h1)
  exact c646 h h13 _x3 _x9 h2 h6 h12
theorem c5101 (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5100 h t _x9 _x27 _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c5095 h t _x9 _x27 _x3 _x2
  have h2 : ¬ p 3 7 := fun t => c5073 h t _x9 _x27 _x3 _x2
  have h3 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 3 6 := Classical.byContradiction (fun t => c2003 h h1 h4 _x24 t h2 _x27)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c1931 h h1 h4 _x24 _x17 t _x27)
  have h7 : ¬ p 1 7 := fun t => c642 h _x3 _x2 h6 t h3 h5
  have h8 : p 3 5 := Classical.byContradiction (fun t => c1267 h h1 h4 h0 h7 h2 t)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c2457 h h7 h0 _x24 _x17 t _x27)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c1497 h t h1 _x27 h7 h0 _x24)
  exact c434 h h10 _x2 h9 h8 _x9 h3
theorem c5102 (_x26 : ¬ p 5 6) (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c5101 h t _x17 _x9 _x27 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c5100 h t _x9 _x27 _x3 _x2
  have h2 : ¬ p 0 5 := fun t => c5095 h t _x9 _x27 _x3 _x2
  have h3 : ¬ p 3 7 := fun t => c5073 h t _x9 _x27 _x3 _x2
  have h4 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : p 1 2 := Classical.byContradiction (fun t => c759 h h2 h5 h1 t _x17 _x26)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c2595 h _x17 _x15 t h3 _x27 _x26)
  exact c180 h _x3 _x2 h6 h4 h0 h7
theorem c5103 (_x18 : ¬ p 2 7) (_x16 : ¬ p 2 5) (_x24 : p 4 6) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5100 h t _x9 _x27 _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c5095 h t _x9 _x27 _x3 _x2
  have h2 : ¬ p 3 7 := fun t => c5073 h t _x9 _x27 _x3 _x2
  have h3 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 1 2 := Classical.byContradiction (fun t => c879 h h1 h4 h0 t _x18 _x27)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c1731 h h1 h4 t h2 _x18 _x16)
  exact c180 h _x3 _x2 h5 h3 _x24 h6
theorem c5104 (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c5101 h t _x17 _x9 _x27 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c5100 h t _x9 _x27 _x3 _x2
  have h2 : ¬ p 0 5 := fun t => c5095 h t _x9 _x27 _x3 _x2
  have h3 : ¬ p 3 7 := fun t => c5073 h t _x9 _x27 _x3 _x2
  have h4 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : p 2 3 := Classical.byContradiction (fun t => c1719 h h2 h5 _x15 t h3 _x27)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c5102 h t _x15 _x17 _x9 _x27 _x3 _x2)
  have h8 : ¬ p 2 5 := fun t => c436 h _x3 _x2 t h7 h4 _x9
  have h9 : p 2 7 := Classical.byContradiction (fun t => c5103 h t h8 h0 _x9 _x27 _x3 _x2)
  have h10 : ¬ p 4 7 := fun t => c2308 h h4 _x9 h6 h9 t h0
  have h11 : p 0 6 := Classical.byContradiction (fun t => c1955 h t h2 _x27 h10 _x15 _x17)
  have h12 : ¬ p 0 7 := fun t => c664 h t h11 h4 _x9 h6 h9
  have h13 : ¬ p 1 7 := fun t => c652 h h11 _x3 h6 h9 t h4
  exact c907 h h12 h2 h8 _x15 h1 h13
theorem c5105 (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c5101 h t _x17 _x9 _x27 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c5104 h t _x17 _x9 _x27 _x3 _x2)
  exact c196 h _x3 _x2 h2 h1 h0 _x9
theorem c5106 (_x18 : ¬ p 2 7) (_x26 : ¬ p 5 6) (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5073 h t _x9 _x27 _x3 _x2
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 0 5 := fun t => c5095 h t _x9 _x27 _x3 _x2
  have h3 : p 3 6 := Classical.byContradiction (fun t => c2003 h h2 h1 _x24 t h0 _x27)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c5105 h t _x9 _x27 _x3 _x2)
  have h5 : ¬ p 1 4 := fun t => c5100 h t _x9 _x27 _x3 _x2
  have h6 : p 0 6 := Classical.byContradiction (fun t => c1953 h t h2 _x27 _x18 _x15 _x24)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c879 h h2 h1 h5 t _x18 _x27)
  have h8 : p 3 5 := Classical.byContradiction (fun t => c1723 h h2 h1 _x15 _x18 h0 t)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1951 h t h2 _x26 _x24 _x15 _x18)
  have h10 : ¬ p 1 7 := fun t => c656 h h9 _x3 h3 h4 h7 t
  have h11 : ¬ p 1 5 := fun t => c414 h h6 _x2 h7 t h8 h3
  exact c2479 h h10 h11 _x26 _x24 _x15 _x18
theorem c5107 (_x26 : ¬ p 5 6) (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5073 h t _x9 _x27 _x3 _x2
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 0 5 := fun t => c5095 h t _x9 _x27 _x3 _x2
  have h3 : p 3 6 := Classical.byContradiction (fun t => c2003 h h2 h1 _x24 t h0 _x27)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c5105 h t _x9 _x27 _x3 _x2)
  have h5 : ¬ p 1 4 := fun t => c5100 h t _x9 _x27 _x3 _x2
  have h6 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c5106 h t _x26 _x15 _x24 _x9 _x27 _x3 _x2)
  have h8 : ¬ p 0 7 := fun t => c646 h t _x3 _x9 h6 h4 h7
  have h9 : ¬ p 1 7 := fun t => c642 h _x3 _x2 h7 t h6 h3
  exact c1495 h h8 h2 _x26 _x24 h5 h9
theorem c5108 (_x18 : ¬ p 2 7) (_x11 : ¬ p 1 5) (_x16 : ¬ p 2 5) (_x15 : ¬ p 2 4) (_x21 : p 3 6) (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x5 : ¬ p 0 5) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c879 h _x5 _x4 _x10 t _x18 _x27)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c883 h _x5 _x4 _x10 t _x18 _x16)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c903 h t _x5 _x11 _x10 _x15 _x18)
  exact c656 h h2 _x3 _x21 _x17 h0 h1
theorem c5109 (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5073 h t _x9 _x27 _x3 _x2
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 0 5 := fun t => c5095 h t _x9 _x27 _x3 _x2
  have h3 : p 3 6 := Classical.byContradiction (fun t => c2003 h h2 h1 _x24 t h0 _x27)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c5105 h t _x9 _x27 _x3 _x2)
  have h5 : ¬ p 1 4 := fun t => c5100 h t _x9 _x27 _x3 _x2
  have h6 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c5107 h t _x15 _x24 _x9 _x27 _x3 _x2)
  have h8 : ¬ p 2 5 := fun t => c436 h _x3 _x2 t h7 h6 _x9
  have h9 : ¬ p 1 5 := fun t => c444 h _x3 _x2 h4 h7 t _x9
  have h10 : p 2 7 := Classical.byContradiction (fun t => c5108 h t h9 h8 _x15 h3 h4 h5 h2 _x27 h1 _x3)
  have h11 : ¬ p 0 7 := fun t => c646 h t _x3 _x9 h6 h4 h10
  have h12 : ¬ p 1 7 := fun t => c642 h _x3 _x2 h10 t h6 h3
  exact c907 h h11 h2 h8 _x15 h5 h12
theorem c5110 (_x7 : p 0 7) (_x18 : ¬ p 2 7) (_x26 : ¬ p 5 6) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c5109 h t _x24 _x9 _x27 _x3 _x2)
  have h1 : ¬ p 3 7 := fun t => c5073 h t _x9 _x27 _x3 _x2
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : ¬ p 0 5 := fun t => c5095 h t _x9 _x27 _x3 _x2
  have h4 : p 3 6 := Classical.byContradiction (fun t => c2003 h h3 h2 _x24 t h1 _x27)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c5105 h t _x9 _x27 _x3 _x2)
  have h6 : ¬ p 1 4 := fun t => c5100 h t _x9 _x27 _x3 _x2
  have h7 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c5093 h _x26 _x18 _x7 _x24 h0 t h6 h1 _x27 _x3)
  have h9 : ¬ p 1 7 := fun t => c638 h _x7 _x2 h5 h4 _x9 t
  have h10 : p 0 6 := Classical.byContradiction (fun t => c5085 h t _x26 _x7 h0 h6 h1 _x9 _x27 h2 _x2)
  have h11 : ¬ p 3 5 := fun t => c434 h h10 _x2 h8 t _x9 h7
  exact c1267 h h3 h2 h6 h9 h1 h11
theorem c5111 (_x7 : ¬ p 0 7) (_x26 : ¬ p 5 6) (_x15 : p 2 4) (_x24 : ¬ p 4 6) (_x17 : p 2 6) (_x10 : ¬ p 1 4) (_x5 : ¬ p 0 5) (_x22 : ¬ p 3 7) (_x12 : p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c2023 h _x7 _x5 _x26 _x24 t _x22)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c1441 h _x7 t _x10 _x24 _x26 _x27)
  exact c160 h _x3 h1 _x12 _x17 _x15 h0
theorem c5112 (_x26 : ¬ p 5 6) (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c5109 h t _x24 _x9 _x27 _x3 _x2)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5105 h t _x9 _x27 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c5100 h t _x9 _x27 _x3 _x2
  have h3 : ¬ p 0 5 := fun t => c5095 h t _x9 _x27 _x3 _x2
  have h4 : ¬ p 3 7 := fun t => c5073 h t _x9 _x27 _x3 _x2
  have h5 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c5111 h t _x26 h0 _x24 h1 h2 h3 h4 h5 _x27 _x3)
  have h7 : ¬ p 2 7 := fun t => c646 h h6 _x3 _x9 h5 h1 t
  exact c5110 h h6 h7 _x26 _x24 _x9 _x27 _x3 _x2
theorem c5113 (_x18 : ¬ p 2 7) (_x11 : ¬ p 1 5) (_x16 : ¬ p 2 5) (_x15 : p 2 4) (_x10 : ¬ p 1 4) (_x5 : ¬ p 0 5) (_x22 : ¬ p 3 7) (_x9 : p 1 3) (_x4 : ¬ p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c1731 h _x5 _x4 t _x22 _x18 _x16)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c883 h _x5 _x4 _x10 t _x18 _x16)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c881 h t _x4 _x10 _x11 _x16 _x18)
  exact c314 h h2 _x2 _x15 h0 _x9 h1
theorem c5114 (_x24 : ¬ p 4 6) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5105 h t _x9 _x27 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c5100 h t _x9 _x27 _x3 _x2
  have h2 : ¬ p 0 5 := fun t => c5095 h t _x9 _x27 _x3 _x2
  have h3 : ¬ p 3 7 := fun t => c5073 h t _x9 _x27 _x3 _x2
  have h4 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : p 2 4 := Classical.byContradiction (fun t => c5109 h t _x24 _x9 _x27 _x3 _x2)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c5112 h t _x24 _x9 _x27 _x3 _x2)
  have h8 : ¬ p 2 5 := fun t => c436 h _x3 _x2 t h7 h4 _x9
  have h9 : ¬ p 1 5 := fun t => c444 h _x3 _x2 h0 h7 t _x9
  have h10 : p 2 7 := Classical.byContradiction (fun t => c5113 h t h9 h8 h6 h1 h2 h3 _x9 h5 _x2)
  have h11 : ¬ p 0 7 := fun t => c646 h t _x3 _x9 h4 h0 h10
  have h12 : p 1 2 := Classical.byContradiction (fun t => c877 h h11 h5 h1 t h8 _x27)
  have h13 : p 3 5 := Classical.byContradiction (fun t => c1265 h h11 h5 h1 h9 t h3)
  exact c420 h _x3 _x2 h12 h4 h7 h13
theorem c5115 (_x18 : ¬ p 2 7) (_x26 : ¬ p 5 6) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c5114 h t _x9 _x27 _x3 _x2)
  have h2 : ¬ p 2 4 := fun t => c196 h _x3 _x2 t h1 h0 _x9
  have h3 : p 2 6 := Classical.byContradiction (fun t => c5105 h t _x9 _x27 _x3 _x2)
  have h4 : ¬ p 1 4 := fun t => c5100 h t _x9 _x27 _x3 _x2
  have h5 : ¬ p 0 5 := fun t => c5095 h t _x9 _x27 _x3 _x2
  have h6 : ¬ p 3 7 := fun t => c5073 h t _x9 _x27 _x3 _x2
  have h7 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h8 : p 0 1 := Classical.byContradiction (fun t => c807 h h5 t h4 h2 _x18 _x27)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c1723 h h5 h7 h2 _x18 h6 t)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c1923 h t h7 h2 _x18 _x27 _x26)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c5103 h _x18 t h1 _x9 _x27 _x3 _x2)
  exact c378 h h10 h8 _x9 h9 h11 h3
theorem c5116 (_x26 : ¬ p 5 6) (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5095 h t _x9 _x27 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c5073 h t _x9 _x27 _x3 _x2
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c5114 h t _x9 _x27 _x3 _x2)
  have h5 : ¬ p 2 4 := fun t => c196 h _x3 _x2 t h4 h3 _x9
  have h6 : p 2 3 := Classical.byContradiction (fun t => c1719 h h0 h2 h5 t h1 _x27)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c5105 h t _x9 _x27 _x3 _x2)
  have h8 : ¬ p 1 4 := fun t => c5100 h t _x9 _x27 _x3 _x2
  have h9 : p 2 7 := Classical.byContradiction (fun t => c5115 h t _x26 _x9 _x27 _x3 _x2)
  have h10 : ¬ p 0 7 := fun t => c646 h t _x3 _x9 h3 h7 h9
  have h11 : ¬ p 4 7 := fun t => c2308 h h3 _x9 h6 h9 t h4
  have h12 : p 3 6 := Classical.byContradiction (fun t => c2009 h h0 h2 h11 h1 t _x26)
  have h13 : ¬ p 1 7 := fun t => c642 h _x3 _x2 h9 t h3 h12
  have h14 : p 3 5 := Classical.byContradiction (fun t => c1267 h h0 h2 h8 h13 h1 t)
  have h15 : p 0 6 := Classical.byContradiction (fun t => c1467 h t h2 h8 h13 _x27 _x26)
  have h16 : p 2 5 := Classical.byContradiction (fun t => c907 h h10 h0 t h5 h8 h13)
  exact c434 h h15 _x2 h16 h14 _x9 h3
theorem c5117 (_x9 : p 1 3) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 3 7 := fun t => c5073 h t _x9 _x27 _x3 _x2
  have h3 : p 2 6 := Classical.byContradiction (fun t => c5105 h t _x9 _x27 _x3 _x2)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c5114 h t _x9 _x27 _x3 _x2)
  have h5 : ¬ p 2 4 := fun t => c196 h _x3 _x2 t h4 h0 _x9
  have h6 : p 5 6 := Classical.byContradiction (fun t => c5116 h t _x9 _x27 _x3 _x2)
  have h7 : ¬ p 2 5 := fun t => c436 h _x3 _x2 t h6 h0 _x9
  have h8 : ¬ p 1 5 := fun t => c444 h _x3 _x2 h3 h6 t _x9
  have h9 : p 2 7 := Classical.byContradiction (fun t => c5103 h t h7 h4 _x9 _x27 _x3 _x2)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c4943 h t h8 h3 h2 h4 h5 h9 _x27 h1 _x3)
  have h11 : ¬ p 0 7 := fun t => c646 h t _x3 _x9 h0 h3 h9
  have h12 : ¬ p 3 5 := fun t => c420 h _x3 _x2 h10 h0 h6 t
  exact c1721 h h11 h1 h5 h7 h12 h2
theorem c5118 (_x18 : ¬ p 2 7) (_x26 : ¬ p 5 6) (_x22 : p 3 7) (_x10 : p 1 4) (_x5 : p 0 5) (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x9 : ¬ p 1 3) (_x12 : p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1921 h t _x4 _x15 _x17 _x26 _x27)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c1923 h t _x4 _x15 _x18 _x27 _x26)
  have h2 : ¬ p 4 7 := fun t => c1340 h h1 _x3 _x22 t _x10 _x12
  have h3 : ¬ p 3 4 := fun t => c1360 h h0 h1 _x12 _x10 t _x22
  have h4 : p 3 5 := Classical.byContradiction (fun t => c2637 h _x18 _x17 _x26 t h3 h2)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c2309 h t _x9 h3 _x24 _x17 _x18)
  exact c1420 h h1 _x5 h4 _x22 h5 _x12
theorem c5119 (_x13 : p 1 7) (_x16 : p 2 5) (_x18 : p 2 7) (_x26 : ¬ p 5 6) (_x22 : p 3 7) (_x10 : p 1 4) (_x5 : p 0 5) (_x17 : ¬ p 2 6) (_x9 : ¬ p 1 3) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 5 := fun t => c1254 h _x5 _x3 _x22 _x13 _x10 t
  have h1 : ¬ p 3 4 := fun t => c320 h _x3 _x2 _x18 _x13 _x10 t
  have h2 : ¬ p 1 2 := fun t => c586 h _x5 _x3 _x22 _x13 t _x16
  exact c2087 h _x9 h2 _x17 _x26 h0 h1
theorem c5120 (_x13 : ¬ p 1 7) (_x7 : p 0 7) (_x26 : ¬ p 5 6) (_x22 : p 3 7) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x9 : ¬ p 1 3) (_x27 : ¬ p 5 7) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c2497 h _x13 _x9 t _x24 _x26 _x27)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c2425 h _x13 t _x15 _x24 _x26 _x27)
  exact c294 h _x7 _x2 h1 _x10 h0 _x22
theorem c5121 (_x26 : ¬ p 5 6) (_x22 : p 3 7) (_x10 : p 1 4) (_x5 : p 0 5) (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h1 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1921 h t h2 _x15 _x17 _x26 _x27)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c5118 h t _x26 _x22 _x10 _x5 _x15 _x24 _x17 h0 h1 _x27 h2 _x3)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c5120 h t h3 _x26 _x22 _x10 _x15 _x24 h0 _x27 _x2)
  have h6 : ¬ p 4 5 := fun t => c1254 h _x5 _x3 _x22 h5 _x10 t
  have h7 : ¬ p 3 6 := fun t => c642 h _x3 _x2 h4 h5 h1 t
  have h8 : ¬ p 3 4 := fun t => c320 h _x3 _x2 h4 h5 _x10 t
  have h9 : ¬ p 2 5 := fun t => c5119 h h5 t h4 _x26 _x22 _x10 _x5 _x17 h0 _x3 _x2
  have h10 : p 1 2 := Classical.byContradiction (fun t => c2087 h h0 t _x17 _x26 h6 h8)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c2627 h _x17 h9 _x27 t h8 h7)
  exact c296 h _x3 _x2 h10 _x10 h11 _x22
theorem c5122 (_x22 : p 3 7) (_x10 : p 1 4) (_x5 : p 0 5) (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h1 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c5121 h t _x22 _x10 _x5 _x15 _x24 _x17 _x27 _x3 _x2)
  have h3 : ¬ p 1 7 := fun t => c1410 h _x5 _x3 _x22 t h1 h2
  have h4 : ¬ p 3 4 := fun t => c1120 h _x5 _x3 t _x10 h1 h2
  have h5 : p 2 7 := Classical.byContradiction (fun t => c2309 h h3 h0 h4 _x24 _x17 t)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c2221 h h3 h0 h4 _x15 t _x27)
  have h7 : ¬ p 3 6 := fun t => c1844 h _x5 _x2 h5 _x22 t h2
  have h8 : ¬ p 4 7 := fun t => c2464 h h1 _x10 t h5 h6 h2
  exact c2313 h h3 h0 h7 _x17 _x15 h8
theorem c5123 (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : p 3 4 := Classical.byContradiction (fun t => c2595 h _x17 _x15 t _x22 _x27 _x26)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c1921 h t h1 _x15 _x17 _x26 _x27)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c2367 h h0 t _x17 _x26 _x27 _x22)
  have h5 : ¬ p 0 6 := fun t => c3745 h _x15 _x27 _x26 _x10 _x22 h2 h0 h3 t _x3 _x2
  have h6 : ¬ p 2 7 := fun t => c342 h h3 _x3 h2 _x10 h4 t
  exact c1923 h h5 h1 _x15 h6 _x27 _x26
theorem c5124 (_x18 : ¬ p 2 7) (_x19 : ¬ p 3 4) (_x26 : p 5 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2625 h _x17 t _x27 _x22 _x19 _x24)
  have h1 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h2 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : p 0 1 := Classical.byContradiction (fun t => c261 h h3 t h1 _x22 _x18 _x15)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c2309 h t h1 _x19 _x24 _x17 _x18)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c2223 h t h1 _x19 _x15 _x18 _x27)
  have h7 : ¬ p 2 3 := fun t => c406 h _x3 h4 h2 _x26 h0 t
  have h8 : ¬ p 0 7 := fun t => c1014 h t _x2 h0 _x26 h2 h5
  have h9 : ¬ p 3 6 := fun t => c432 h _x3 _x2 h0 h6 h2 t
  exact c1807 h h8 h3 _x24 h9 h7 _x18
theorem c5125 (_x10 : p 1 4) (_x5 : p 0 5) (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h1 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h2 : ¬ p 3 7 := fun t => c5122 h t _x10 _x5 _x15 _x24 _x17 _x27 _x3 _x2
  have h3 : p 5 6 := Classical.byContradiction (fun t => c5123 h t h2 _x10 _x15 _x17 _x27 _x3 _x2)
  have h4 : ¬ p 3 4 := fun t => c1120 h _x5 _x3 t _x10 h1 h3
  have h5 : p 2 5 := Classical.byContradiction (fun t => c2625 h _x17 t _x27 h2 h4 _x24)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c5124 h t h4 h3 h2 _x15 _x24 _x17 _x27 _x3 _x2)
  have h7 : ¬ p 1 7 := fun t => c1026 h _x5 _x2 h6 t h1 h3
  have h8 : ¬ p 4 7 := fun t => c2464 h h1 _x10 t h6 h5 h3
  have h9 : p 1 2 := Classical.byContradiction (fun t => c2293 h h7 t _x17 _x24 h4 h2)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c2313 h h7 h0 t _x17 _x15 h8)
  exact c466 h _x5 _x3 h10 h1 h9 h5
theorem c5126 (_x26 : ¬ p 5 6) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x9 : ¬ p 1 3) (_x12 : p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c2449 h t _x10 _x15 _x17 _x26 _x27)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1921 h t _x4 _x15 _x17 _x26 _x27)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c2115 h _x10 _x9 t _x26 _x17 _x15)
  have h3 : ¬ p 0 6 := fun t => c1420 h t _x5 h2 _x22 h0 _x12
  have h4 : ¬ p 3 6 := fun t => c1418 h h1 _x5 h2 t _x12 h0
  have h5 : ¬ p 1 2 := fun t => c538 h _x5 _x2 t h0 _x22 h2
  exact c233 h h3 _x4 _x15 h5 _x9 h4
theorem c5127 (_x18 : ¬ p 2 7) (_x13 : ¬ p 1 7) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2457 h _x13 _x10 _x24 _x17 t _x27)
  have h1 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h2 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c2459 h t _x10 _x24 _x17 _x18 _x27)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c2317 h _x13 h1 t _x24 _x15 _x18)
  exact c432 h _x3 _x2 h0 h3 h2 h4
theorem c5128 (_x22 : p 3 7) (_x5 : p 0 5) (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5125 h t _x5 _x15 _x24 _x17 _x27 _x3 _x2
  have h1 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h2 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : p 5 6 := Classical.byContradiction (fun t => c5126 h t _x22 h0 _x5 _x15 _x17 h1 h2 _x27 h3 _x2)
  have h5 : ¬ p 1 7 := fun t => c1410 h _x5 _x3 _x22 t h2 h4
  have h6 : p 2 7 := Classical.byContradiction (fun t => c5127 h t h5 h0 _x15 _x24 _x17 _x27 _x3 _x2)
  have h7 : ¬ p 3 6 := fun t => c1844 h _x5 _x2 h6 _x22 t h4
  have h8 : ¬ p 4 7 := fun t => c4954 h t _x24 h1 _x17 _x5 _x22 h0 _x15 h6 _x27 _x3 _x2
  exact c2313 h h5 h1 h7 _x17 _x15 h8
theorem c5129 (_x5 : p 0 5) (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h1 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : ¬ p 1 4 := fun t => c5125 h t _x5 _x15 _x24 _x17 _x27 _x3 _x2
  have h4 : ¬ p 3 7 := fun t => c5128 h t _x5 _x15 _x24 _x17 _x27 _x3 _x2
  have h5 : p 2 7 := Classical.byContradiction (fun t => c2321 h h3 h0 h4 t _x17 _x24)
  have h6 : p 5 6 := Classical.byContradiction (fun t => c2519 h h3 h0 h4 _x27 t _x24)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c2243 h h3 h0 h4 _x27 t _x15)
  have h8 : ¬ p 1 7 := fun t => c1026 h _x5 _x2 h5 t h1 h6
  have h9 : p 3 6 := Classical.byContradiction (fun t => c2325 h h8 h3 _x15 _x17 t h4)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c2333 h h8 h3 _x24 _x17 t h4)
  have h11 : ¬ p 0 7 := fun t => c1880 h t _x5 h6 h9 h10 h5
  have h12 : ¬ p 1 2 := fun t => c466 h _x5 _x3 h9 h1 t h7
  exact c353 h h11 h2 _x15 h12 h0 h4
theorem c5131 (_x13 : p 1 7) (_x22 : p 3 7) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c5129 h t _x15 _x24 _x17 _x27 _x3 _x2
  have h2 : p 2 7 := Classical.byContradiction (fun t => c1931 h h1 h0 _x24 _x17 t _x27)
  have h3 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h4 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h5 : ¬ p 3 4 := fun t => c320 h _x3 _x2 h2 _x13 _x10 t
  have h6 : ¬ p 3 6 := fun t => c642 h _x3 _x2 h2 _x13 h4 t
  have h7 : p 1 5 := Classical.byContradiction (fun t => c1163 h h1 h0 _x24 h6 h3 t)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c141 h h0 t h3 h6 _x17 _x15)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c1611 h h1 h0 h5 h6 _x17 t)
  exact c508 h _x3 h8 h7 h9 h2 _x22
theorem c5132 (_x22 : p 3 7) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c5129 h t _x15 _x24 _x17 _x27 _x3 _x2
  have h2 : p 2 7 := Classical.byContradiction (fun t => c1931 h h1 h0 _x24 _x17 t _x27)
  have h3 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h4 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h5 : ¬ p 1 7 := fun t => c5131 h t _x22 _x10 _x15 _x24 _x17 _x27 _x3 _x2
  have h6 : p 3 4 := Classical.byContradiction (fun t => c1271 h h1 h0 t h3 h5 _x27)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c887 h h1 h0 _x15 t h5 _x27)
  have h8 : ¬ p 0 1 := fun t => c272 h _x2 t _x10 h6 _x22 h2
  have h9 : ¬ p 4 7 := fun t => c296 h _x3 _x2 h7 _x10 t _x22
  have h10 : ¬ p 0 6 := fun t => c660 h t _x3 _x22 h2 h7 h4
  exact c933 h h10 h8 h5 h9 _x15 _x17
theorem c5133 (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c5129 h t _x15 _x24 _x17 _x27 _x3 _x2
  have h2 : p 2 7 := Classical.byContradiction (fun t => c1931 h h1 h0 _x24 _x17 t _x27)
  have h3 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h4 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h5 : ¬ p 3 7 := fun t => c5132 h t _x10 _x15 _x24 _x17 _x27 _x3 _x2
  have h6 : p 3 6 := Classical.byContradiction (fun t => c2003 h h1 h0 _x24 t h5 _x27)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c1719 h h1 h0 _x15 t h5 _x27)
  have h8 : ¬ p 1 7 := fun t => c642 h _x3 _x2 h2 t h4 h6
  have h9 : ¬ p 4 7 := fun t => c2338 h h4 _x10 t h2 h7 h6
  have h10 : p 3 4 := Classical.byContradiction (fun t => c1271 h h1 h0 t h3 h8 _x27)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c1955 h t h1 _x27 h9 _x15 _x17)
  exact c186 h h11 _x2 h7 h10 _x10 h4
theorem c5134 (_x26 : ¬ p 5 6) (_x10 : ¬ p 1 4) (_x5 : ¬ p 0 5) (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x9 : ¬ p 1 3) (_x12 : p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c1263 h _x5 _x4 _x10 _x9 t _x27)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c759 h _x5 _x4 _x10 t _x17 _x26)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1921 h t _x4 _x15 _x17 _x26 _x27)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c1143 h _x5 _x4 _x10 _x9 t _x26)
  exact c626 h h2 _x2 h1 _x12 h3 h0
theorem c5135 (_x13 : p 1 7) (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h3 : ¬ p 0 5 := fun t => c5129 h t _x15 _x24 _x17 _x27 _x3 _x2
  have h4 : ¬ p 1 4 := fun t => c5133 h t _x15 _x24 _x17 _x27 _x3 _x2
  have h5 : p 5 6 := Classical.byContradiction (fun t => c5134 h t h4 h3 _x15 _x17 h2 h1 _x27 h0 _x2)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c1931 h h3 h0 _x24 _x17 t _x27)
  have h7 : ¬ p 3 6 := fun t => c642 h _x3 _x2 h6 _x13 h1 t
  have h8 : p 1 5 := Classical.byContradiction (fun t => c1163 h h3 h0 _x24 h7 h2 t)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c5065 h _x15 h7 _x13 t h6 h4 _x17 h3 _x3 _x2)
  exact c1024 h h9 _x2 h6 _x13 h8 h5
theorem c5136 (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 0 5 := fun t => c5129 h t _x15 _x24 _x17 _x27 _x3 _x2
  have h3 : p 2 7 := Classical.byContradiction (fun t => c1931 h h2 h1 _x24 _x17 t _x27)
  have h4 : ¬ p 1 4 := fun t => c5133 h t _x15 _x24 _x17 _x27 _x3 _x2
  have h5 : p 3 7 := Classical.byContradiction (fun t => c1263 h h2 h1 h4 h0 t _x27)
  have h6 : ¬ p 1 7 := fun t => c5135 h t _x15 _x24 _x17 _x27 _x3 _x2
  have h7 : p 0 6 := Classical.byContradiction (fun t => c1497 h t h2 _x27 h6 h4 _x24)
  exact c4404 h h6 _x24 h3 h7 _x27 _x17 h4 h5 _x15 _x3
theorem c5137 (_x22 : p 3 7) (_x10 : p 1 4) (_x5 : p 0 5) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c5136 h t _x24 _x17 _x27 _x3 _x2)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c736 h _x5 _x2 h0 _x10 h1 t
  have h3 : ¬ p 3 6 := fun t => c192 h _x3 _x2 h0 _x10 h1 t
  have h4 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h0 _x10 t _x22
  have h7 : p 3 4 := Classical.byContradiction (fun t => c2497 h h6 h4 t _x24 h2 _x27)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c2385 h h6 h4 h3 _x17 t _x27)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1351 h t h5 _x24 h3 h4 h6)
  exact c1744 h h9 _x5 h8 h0 h7 _x22
theorem c5138 (_x10 : p 1 4) (_x5 : p 0 5) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c5136 h t _x24 _x17 _x27 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h2 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h3 : ¬ p 5 6 := fun t => c736 h _x5 _x2 h0 _x10 h2 t
  have h4 : ¬ p 3 7 := fun t => c5137 h t _x10 _x5 _x24 _x17 _x27 _x3 _x2
  have h5 : ¬ p 3 4 := fun t => c4299 h _x17 h4 _x2 h3 h0 t h1 _x10 _x5 _x3
  have h6 : p 2 5 := Classical.byContradiction (fun t => c2625 h _x17 t _x27 h4 h5 _x24)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c4258 h h3 _x27 _x2 _x17 h4 h0 h5 h1 _x10 t _x5 _x3)
  exact c788 h h7 _x5 h6 h0 _x10 h2
theorem c5139 (_x18 : ¬ p 2 7) (_x26 : ¬ p 5 6) (_x22 : p 3 7) (_x5 : p 0 5) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5138 h t _x5 _x24 _x17 _x27 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5136 h t _x24 _x17 _x27 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h3 : p 1 5 := Classical.byContradiction (fun t => c2459 h t h0 _x24 _x17 _x18 _x27)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c2447 h h0 t _x18 _x27 _x26 _x24)
  have h5 : ¬ p 1 7 := fun t => c4862 h t h3 h2 h0 _x22 h1 _x5 _x27 _x3 _x2
  have h6 : ¬ p 3 4 := fun t => c104 h _x5 _x3 t h1 h4 h3
  exact c2497 h h5 h2 h6 _x24 _x26 _x27
theorem c5140 (_x13 : p 1 7) (_x14 : p 2 3) (_x18 : p 2 7) (_x22 : p 3 7) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x15 : p 2 4) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 5 := fun t => c1710 h _x5 _x3 _x22 _x18 _x15 t
  have h1 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h2 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 1 5 := fun t => c4862 h _x13 t h1 _x10 _x22 _x15 _x5 _x27 _x3 _x2
  have h5 : ¬ p 3 6 := fun t => c642 h _x3 _x2 _x18 _x13 h2 t
  have h6 : ¬ p 0 6 := fun t => c632 h t _x2 _x14 _x22 _x13 h2
  exact c1157 h h6 h3 h0 h4 h1 h5
theorem c5141 (_x26 : ¬ p 5 6) (_x22 : p 3 7) (_x5 : p 0 5) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5138 h t _x5 _x24 _x17 _x27 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5136 h t _x24 _x17 _x27 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h3 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 2 7 := Classical.byContradiction (fun t => c5139 h t _x26 _x22 _x5 _x24 _x17 _x27 _x3 _x2)
  have h6 : ¬ p 4 5 := fun t => c1710 h _x5 _x3 _x22 h5 h1 t
  have h7 : p 2 3 := Classical.byContradiction (fun t => c2099 h h0 h2 t _x17 _x26 h6)
  have h8 : ¬ p 1 7 := fun t => c5140 h t h7 h5 _x22 h0 _x5 h1 _x27 _x3 _x2
  have h9 : p 3 4 := Classical.byContradiction (fun t => c2497 h h8 h2 t _x24 _x26 _x27)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c1463 h h4 t h8 _x27 _x26 _x24)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c2505 h h8 h2 t _x24 h6 _x27)
  exact c164 h _x2 h10 h3 h11 h9 h1
theorem c5142 (_x22 : p 3 7) (_x5 : p 0 5) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5138 h t _x5 _x24 _x17 _x27 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5136 h t _x24 _x17 _x27 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h3 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 5 6 := Classical.byContradiction (fun t => c5141 h t _x22 _x5 _x24 _x17 _x27 _x3 _x2)
  have h6 : ¬ p 1 7 := fun t => c1410 h _x5 _x3 _x22 t h3 h5
  have h7 : p 2 5 := Classical.byContradiction (fun t => c2457 h h6 h0 _x24 _x17 t _x27)
  have h8 : ¬ p 4 7 := fun t => c1714 h _x5 _x3 _x22 t h1 h7
  have h9 : p 2 3 := Classical.byContradiction (fun t => c2305 h h6 h2 t _x17 _x24 h8)
  have h10 : ¬ p 1 2 := fun t => c456 h _x5 _x3 h9 t h3 h5
  have h11 : ¬ p 0 1 := fun t => c406 h _x3 t h3 h5 h7 h9
  have h12 : p 1 5 := Classical.byContradiction (fun t => c2435 h t h10 _x17 _x24 h8 _x27)
  have h13 : p 0 6 := Classical.byContradiction (fun t => c969 h t h4 h8 h6 h10 _x17)
  have h14 : p 2 7 := Classical.byContradiction (fun t => c931 h h4 h11 h6 t _x17 _x24)
  exact c3880 h h14 h12 _x17 _x22 h1 h0 h5 h13 _x5 _x3 _x2
theorem c5143 (_x5 : p 0 5) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h1 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c5138 h t _x5 _x24 _x17 _x27 _x3 _x2
  have h3 : ¬ p 3 7 := fun t => c5142 h t _x5 _x24 _x17 _x27 _x3 _x2
  have h4 : p 2 7 := Classical.byContradiction (fun t => c2321 h h2 h0 h3 t _x17 _x24)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c2519 h h2 h0 h3 _x27 t _x24)
  have h6 : ¬ p 1 7 := fun t => c1026 h _x5 _x2 h4 t h1 h5
  have h7 : p 2 3 := Classical.byContradiction (fun t => c2333 h h6 h2 _x24 _x17 t h3)
  have h8 : ¬ p 1 2 := fun t => c456 h _x5 _x3 h7 t h1 h5
  have h9 : p 4 7 := Classical.byContradiction (fun t => c2295 h h0 h8 _x17 _x24 t h3)
  have h10 : p 4 5 := Classical.byContradiction (fun t => c2433 h h6 h8 _x17 _x24 t _x27)
  exact c1690 h _x5 _x3 h7 h4 h9 h10
theorem c5144 (_x10 : p 1 4) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c5143 h t _x24 _x17 _x27 _x3 _x2
  have h2 : p 2 7 := Classical.byContradiction (fun t => c1931 h h1 h0 _x24 _x17 t _x27)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c5136 h t _x24 _x17 _x27 _x3 _x2)
  have h4 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h5 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h6 : ¬ p 3 6 := fun t => c192 h _x3 _x2 h3 _x10 h5 t
  have h7 : p 1 5 := Classical.byContradiction (fun t => c1163 h h1 h0 _x24 h6 h4 t)
  have h8 : p 3 7 := Classical.byContradiction (fun t => c2003 h h1 h0 _x24 h6 t _x27)
  have h9 : ¬ p 3 5 := fun t => c2252 h h7 _x10 h3 h2 h8 t
  have h10 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h3 _x10 t h8
  have h11 : p 4 7 := Classical.byContradiction (fun t => c1281 h h1 h0 t h10 h4 h9)
  have h12 : p 1 2 := Classical.byContradiction (fun t => c2361 h h10 t _x17 h6 h9 _x27)
  exact c296 h _x3 _x2 h12 _x10 h11 h8
theorem c5145 (_x26 : ¬ p 5 6) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5143 h t _x24 _x17 _x27 _x3 _x2
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h3 : ¬ p 1 4 := fun t => c5144 h t _x24 _x17 _x27 _x3 _x2
  have h4 : p 3 7 := Classical.byContradiction (fun t => c1263 h h0 h1 h3 h2 t _x27)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c1931 h h0 h1 _x24 _x17 t _x27)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c759 h h0 h1 h3 t _x17 _x26)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1143 h h0 h1 h3 h2 t _x26)
  have h9 : ¬ p 0 6 := fun t => c660 h t _x3 h4 h5 h7 h6
  have h10 : ¬ p 1 7 := fun t => c642 h _x3 _x2 h5 t h6 h8
  exact c1497 h h9 h0 _x27 h10 h3 _x24
theorem c5146 (_x13 : p 1 7) (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c5145 h t _x24 _x17 _x27 _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c5143 h t _x24 _x17 _x27 _x3 _x2
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h4 : ¬ p 1 4 := fun t => c5144 h t _x24 _x17 _x27 _x3 _x2
  have h5 : p 3 7 := Classical.byContradiction (fun t => c1263 h h1 h2 h4 h3 t _x27)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c1931 h h1 h2 _x24 _x17 t _x27)
  have h7 : p 2 4 := Classical.byContradiction (fun t => c5136 h t _x24 _x17 _x27 _x3 _x2)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h9 : ¬ p 4 5 := fun t => c2496 h _x13 h8 h0 t h7 h6
  have h10 : ¬ p 3 6 := fun t => c642 h _x3 _x2 h6 _x13 h8 t
  have h11 : p 0 1 := Classical.byContradiction (fun t => c1065 h h1 t h3 h10 _x24 h9)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c2119 h h4 h3 h10 _x17 t h9)
  have h13 : p 1 5 := Classical.byContradiction (fun t => c1163 h h1 h2 _x24 h10 h3 t)
  exact c508 h _x3 h11 h13 h12 h6 h5
theorem c5147 (_x24 : ¬ p 4 6) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c5136 h t _x24 _x17 _x27 _x3 _x2)
  have h3 : ¬ p 0 5 := fun t => c5143 h t _x24 _x17 _x27 _x3 _x2
  have h4 : ¬ p 1 4 := fun t => c5144 h t _x24 _x17 _x27 _x3 _x2
  have h5 : p 5 6 := Classical.byContradiction (fun t => c5145 h t _x24 _x17 _x27 _x3 _x2)
  have h6 : ¬ p 1 7 := fun t => c5146 h t _x24 _x17 _x27 _x3 _x2
  have h7 : p 3 4 := Classical.byContradiction (fun t => c1271 h h3 h1 t h0 h6 _x27)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c2457 h h6 h4 _x24 _x17 t _x27)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c1497 h t h3 _x27 h6 h4 _x24)
  exact c1574 h h9 _x3 h7 h2 h8 h5
theorem c5148 (_x13 : p 1 7) (_x7 : p 0 7) (_x26 : ¬ p 5 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x10 : p 1 4) (_x5 : p 0 5) (_x24 : p 4 6) (_x9 : ¬ p 1 3) (_x12 : p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 4 5 := fun t => c1254 h _x5 _x3 _x22 _x13 _x10 t
  have h1 : ¬ p 0 6 := fun t => c1336 h t _x3 _x22 _x13 _x10 _x24
  have h2 : ¬ p 3 4 := fun t => c1326 h _x7 _x3 t _x24 _x12 _x13
  have h3 : ¬ p 3 6 := fun t => c1334 h _x7 _x3 t _x24 _x10 _x13
  have h4 : p 1 2 := Classical.byContradiction (fun t => c2059 h _x9 t _x15 h0 _x26 h3)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c1923 h h1 _x4 _x15 t _x27 _x26)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c1149 h h1 _x4 h2 _x9 t _x26)
  exact c588 h _x5 _x3 _x22 h5 h4 h6
theorem c5149 (_x18 : ¬ p 2 7) (_x13 : ¬ p 1 7) (_x26 : ¬ p 5 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x10 : p 1 4) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2377 h _x13 h0 t _x17 _x26 _x27)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : p 0 6 := Classical.byContradiction (fun t => c1923 h t h3 _x15 _x18 _x27 _x26)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c2381 h _x13 h0 t _x26 _x17 _x18)
  have h6 : ¬ p 4 7 := fun t => c1340 h h4 _x3 _x22 t _x10 h2
  have h7 : ¬ p 1 5 := fun t => c426 h h4 _x2 h1 h5 t h2
  exact c2477 h _x13 h7 _x26 _x17 _x15 h6
theorem c5150 (_x21 : p 3 6) (_x14 : p 2 3) (_x26 : ¬ p 5 6) (_x15 : ¬ p 2 4) (_x10 : p 1 4) (_x5 : p 0 5) (_x24 : p 4 6) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : ¬ p 1 5 := fun t => c1138 h _x5 _x3 _x21 _x24 _x10 t
  have h2 : ¬ p 0 1 := fun t => c156 h _x2 t _x10 _x24 _x21 _x14
  exact c705 h h0 h2 h1 _x26 _x17 _x15
theorem c5151 (_x26 : ¬ p 5 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x10 : p 1 4) (_x5 : p 0 5) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c5147 h t _x17 _x27 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h2 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : p 0 7 := Classical.byContradiction (fun t => c1921 h t h3 _x15 _x17 _x26 _x27)
  have h5 : ¬ p 1 7 := fun t => c5148 h t h4 _x26 _x22 _x15 _x10 _x5 h0 h1 h2 _x27 h3 _x3
  have h6 : p 2 3 := Classical.byContradiction (fun t => c2377 h h5 h1 t _x17 _x26 _x27)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c5149 h t h5 _x26 _x22 _x15 _x10 _x17 _x27 _x3 _x2)
  have h8 : ¬ p 3 6 := fun t => c5150 h t h6 _x26 _x15 _x10 _x5 h0 _x17 _x3 _x2
  have h9 : p 0 1 := Classical.byContradiction (fun t => c141 h h3 t h1 h8 _x17 _x15)
  have h10 : p 4 7 := Classical.byContradiction (fun t => c2313 h h5 h1 h8 _x17 _x15 t)
  exact c928 h _x2 h9 h2 h0 h10 h7
theorem c5152 (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x10 : p 1 4) (_x5 : p 0 5) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c5147 h t _x17 _x27 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h2 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : p 5 6 := Classical.byContradiction (fun t => c5151 h t _x22 _x15 _x10 _x5 _x17 _x27 _x3 _x2)
  have h5 : ¬ p 1 2 := fun t => c724 h _x5 _x2 t _x10 h0 h4
  have h6 : ¬ p 4 7 := fun t => c1988 h _x5 _x3 _x22 t h0 h4
  have h7 : ¬ p 1 7 := fun t => c1410 h _x5 _x3 _x22 t h2 h4
  have h8 : ¬ p 3 4 := fun t => c1120 h _x5 _x3 t _x10 h2 h4
  have h9 : p 3 5 := Classical.byContradiction (fun t => c2173 h h7 h5 _x15 h8 t _x27)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c2195 h h1 h5 t _x27 h6 h8)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c969 h t h3 h6 h7 h5 _x17)
  have h12 : ¬ p 4 5 := fun t => c1130 h h11 _x3 h9 t _x10 h2
  have h13 : ¬ p 2 7 := fun t => c1864 h h11 _x3 _x22 t h10 h4
  exact c2207 h h1 h5 h13 _x27 h12 h8
theorem c5153 (_x15 : ¬ p 2 4) (_x10 : p 1 4) (_x5 : p 0 5) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c5147 h t _x17 _x27 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h2 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 3 7 := fun t => c5152 h t _x15 _x10 _x5 _x17 _x27 _x3 _x2
  have h5 : p 5 6 := Classical.byContradiction (fun t => c5123 h t h4 _x10 _x15 _x17 _x27 _x3 _x2)
  have h6 : ¬ p 1 2 := fun t => c724 h _x5 _x2 t _x10 h0 h5
  have h7 : p 0 7 := Classical.byContradiction (fun t => c353 h t h3 _x15 h6 h1 h4)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c2179 h h1 h6 _x15 t _x27 h4)
  have h9 : ¬ p 4 7 := fun t => c1494 h h7 _x5 h5 h2 _x10 t
  have h10 : ¬ p 1 7 := fun t => c1496 h h7 _x5 h5 h0 _x10 t
  have h11 : ¬ p 3 6 := fun t => c1134 h _x5 _x3 t h2 _x10 h8
  exact c2313 h h10 h1 h11 _x17 _x15 h9
theorem c5154 (_x22 : p 3 7) (_x18 : p 2 7) (_x26 : ¬ p 5 6) (_x21 : ¬ p 3 6) (_x15 : p 2 4) (_x10 : p 1 4) (_x5 : p 0 5) (_x9 : ¬ p 1 3) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 4 5 := fun t => c1710 h _x5 _x3 _x22 _x18 _x15 t
  have h1 : ¬ p 0 1 := fun t => c268 h _x3 t _x10 _x15 _x18 _x22
  exact c1067 h _x4 h1 _x9 _x21 _x26 h0
theorem c5155 (_x10 : p 1 4) (_x5 : p 0 5) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c5147 h t _x17 _x27 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h2 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : p 2 4 := Classical.byContradiction (fun t => c5153 h t _x10 _x5 _x17 _x27 _x3 _x2)
  have h5 : ¬ p 1 5 := fun t => c740 h _x5 _x2 h4 h0 h2 t
  have h6 : ¬ p 3 6 := fun t => c192 h _x3 _x2 h4 _x10 h2 t
  have h7 : ¬ p 5 6 := fun t => c736 h _x5 _x2 h4 _x10 h2 t
  have h8 : p 2 7 := Classical.byContradiction (fun t => c2387 h h5 h1 h6 _x17 t _x27)
  have h9 : ¬ p 3 7 := fun t => c5154 h t h8 h7 h6 h4 _x10 _x5 h1 h3 _x3
  have h10 : ¬ p 3 4 := fun t => c4299 h _x17 h9 _x2 h7 h4 t h1 _x10 _x5 _x3
  have h11 : p 1 2 := Classical.byContradiction (fun t => c2367 h h1 t _x17 h7 _x27 h9)
  have h12 : p 0 6 := Classical.byContradiction (fun t => c4258 h h7 _x27 _x2 _x17 h9 h4 h10 h1 _x10 t _x5 _x3)
  have h13 : p 0 7 := Classical.byContradiction (fun t => c1993 h t h3 h10 h6 h7 _x27)
  exact c982 h h13 h12 h0 _x10 h11 h8
theorem c5156 (_x7 : p 0 7) (_x6 : p 0 6) (_x26 : p 5 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x24 : p 4 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h1 : p 3 4 := Classical.byContradiction (fun t => c3810 h _x26 _x10 _x27 _x15 _x22 t h0 _x7 _x6 _x5 _x3 _x2)
  exact c2024 h _x7 _x5 _x26 _x24 h1 _x22
theorem c5157 (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5155 h t _x5 _x17 _x27 _x3 _x2
  have h1 : p 4 6 := Classical.byContradiction (fun t => c5147 h t _x17 _x27 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h3 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 5 6 := Classical.byContradiction (fun t => c5126 h t _x22 h0 _x5 _x15 _x17 h2 h3 _x27 h4 _x2)
  have h6 : ¬ p 4 7 := fun t => c1988 h _x5 _x3 _x22 t h1 h5
  have h7 : ¬ p 1 7 := fun t => c1410 h _x5 _x3 _x22 t h3 h5
  have h8 : p 3 6 := Classical.byContradiction (fun t => c2313 h h7 h2 t _x17 _x15 h6)
  have h9 : ¬ p 2 7 := fun t => c1844 h _x5 _x2 t _x22 h8 h5
  have h10 : p 3 5 := Classical.byContradiction (fun t => c2235 h h0 h2 t _x27 h9 _x15)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c959 h t h4 h0 h7 h9 _x17)
  have h12 : ¬ p 1 2 := fun t => c420 h _x3 _x2 t h3 h5 h10
  have h13 : ¬ p 0 7 := fun t => c5156 h t h11 h5 _x22 _x15 h0 _x5 h1 _x27 _x3 _x2
  have h14 : p 2 3 := Classical.byContradiction (fun t => c351 h h13 h4 h0 h2 t h9)
  have h15 : p 1 5 := Classical.byContradiction (fun t => c885 h h13 h4 _x15 h12 t _x27)
  exact c426 h h11 _x2 h14 h10 h15 h3
theorem c5158 (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x24 : p 4 6) (_x17 : ¬ p 2 6) (_x12 : p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c2449 h t _x10 _x15 _x17 _x26 _x27)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1921 h t _x4 _x15 _x17 _x26 _x27)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c2595 h _x17 _x15 t _x22 _x27 _x26)
  exact c1326 h h1 _x3 h2 _x24 _x12 h0
theorem c5159 (_x13 : p 1 7) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c5147 h t _x17 _x27 _x3 _x2)
  have h3 : ¬ p 1 4 := fun t => c5155 h t _x5 _x17 _x27 _x3 _x2
  have h4 : ¬ p 3 7 := fun t => c5157 h t _x15 _x5 _x17 _x27 _x3 _x2
  have h5 : p 5 6 := Classical.byContradiction (fun t => c5158 h t h4 _x15 h3 h2 _x17 h1 _x27 h0 _x3)
  have h6 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h7 : p 2 5 := Classical.byContradiction (fun t => c2243 h h3 h6 h4 _x27 t _x15)
  have h8 : ¬ p 2 7 := fun t => c1026 h _x5 _x2 t _x13 h1 h5
  have h9 : ¬ p 0 7 := fun t => c1014 h t _x2 h7 h5 h1 _x13
  have h10 : p 0 1 := Classical.byContradiction (fun t => c261 h h0 t h6 h4 h8 _x15)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c1797 h h9 h0 _x15 _x17 t h4)
  exact c3327 h h9 h10 _x2 h4 h6 h11 _x3 h1 _x15 h0 h5
theorem c5160 (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5155 h t _x5 _x17 _x27 _x3 _x2
  have h1 : p 4 6 := Classical.byContradiction (fun t => c5147 h t _x17 _x27 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h3 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 3 7 := fun t => c5157 h t _x15 _x5 _x17 _x27 _x3 _x2
  have h6 : p 2 5 := Classical.byContradiction (fun t => c2243 h h0 h2 h5 _x27 t _x15)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c5158 h t h5 _x15 h0 h1 _x17 h3 _x27 h4 _x3)
  have h8 : ¬ p 3 4 := fun t => c1548 h _x3 _x2 h6 h7 h1 t
  have h9 : ¬ p 1 7 := fun t => c5159 h t _x15 _x5 _x17 _x27 _x3 _x2
  have h10 : p 3 6 := Classical.byContradiction (fun t => c2325 h h9 h0 _x15 _x17 t h5)
  have h11 : ¬ p 1 5 := fun t => c3852 h h9 h6 _x17 h8 t h5 _x15 h0 _x3 _x2
  have h12 : ¬ p 1 2 := fun t => c466 h _x5 _x3 h10 h3 t h6
  exact c2175 h h11 h12 _x15 h8 h5 _x27
theorem c5161 (_x22 : p 3 7) (_x5 : p 0 5) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c5147 h t _x17 _x27 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c5160 h t _x5 _x17 _x27 _x3 _x2)
  have h3 : ¬ p 1 5 := fun t => c740 h _x5 _x2 h2 h1 h0 t
  have h4 : ¬ p 1 4 := fun t => c5155 h t _x5 _x17 _x27 _x3 _x2
  have h5 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h6 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h7 : ¬ p 3 6 := fun t => c4864 h t h1 h5 h4 _x22 h2 _x5 _x27 h6 _x2
  have h8 : p 2 7 := Classical.byContradiction (fun t => c2387 h h3 h5 h7 _x17 t _x27)
  have h9 : ¬ p 0 6 := fun t => c1792 h t _x3 _x22 h8 h2 h1
  have h10 : ¬ p 4 5 := fun t => c1710 h _x5 _x3 _x22 h8 h2 t
  exact c1157 h h9 h6 h10 h3 h5 h7
theorem c5162 (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x15 : p 2 4) (_x5 : p 0 5) (_x24 : p 4 6) (_x17 : ¬ p 2 6) (_x9 : ¬ p 1 3) (_x12 : p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 5 := fun t => c740 h _x5 _x2 _x15 _x24 _x12 t
  have h1 : p 1 2 := Classical.byContradiction (fun t => c2367 h _x9 t _x17 _x26 _x27 _x22)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c2393 h h0 _x9 _x22 t _x17 _x26)
  have h3 : ¬ p 4 5 := fun t => c730 h _x5 _x2 h1 _x12 _x24 t
  have h4 : p 0 1 := Classical.byContradiction (fun t => c1187 h _x4 t _x9 _x22 _x27 h3)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1277 h t _x4 h3 h0 _x9 _x22)
  exact c926 h h5 h4 _x12 _x24 _x15 h2
theorem c5163 (_x5 : p 0 5) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c5147 h t _x17 _x27 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h2 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 1 4 := fun t => c5155 h t _x5 _x17 _x27 _x3 _x2
  have h5 : p 2 4 := Classical.byContradiction (fun t => c5160 h t _x5 _x17 _x27 _x3 _x2)
  have h6 : ¬ p 1 5 := fun t => c740 h _x5 _x2 h5 h0 h2 t
  have h7 : ¬ p 3 7 := fun t => c5161 h t _x5 _x17 _x27 _x3 _x2
  have h8 : p 5 6 := Classical.byContradiction (fun t => c5162 h t h7 h5 _x5 h0 _x17 h1 h2 _x27 h3 _x2)
  have h9 : ¬ p 2 3 := fun t => c1564 h _x5 _x3 t h5 h0 h8
  have h10 : ¬ p 3 5 := fun t => c1536 h _x3 _x2 h5 h0 h8 t
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1261 h t h3 h4 h1 h10 _x27)
  have h12 : ¬ p 2 7 := fun t => c1952 h h11 _x5 h8 h0 h5 t
  have h13 : p 3 4 := Classical.byContradiction (fun t => c2255 h h6 h4 t h9 h12 _x27)
  have h14 : p 3 6 := Classical.byContradiction (fun t => c2387 h h6 h1 t _x17 h12 _x27)
  exact c1528 h _x5 _x2 h5 h13 h14 h8
theorem c5164 (_x18 : ¬ p 2 7) (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x17 : ¬ p 2 6) (_x12 : p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c1937 h _x5 _x4 t _x18 _x17 _x26)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c1923 h t _x4 _x15 _x18 _x27 _x26)
  exact c1340 h h1 _x3 _x22 h0 _x10 _x12
theorem c5165 (_x18 : p 2 7) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5163 h t _x17 _x27 _x3 _x2
  have h1 : p 4 6 := Classical.byContradiction (fun t => c5147 h t _x17 _x27 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h3 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 4 7 := fun t => c4937 h t h2 h0 _x22 h1 _x10 _x15 _x18 _x27 _x3 _x2
  have h6 : p 0 6 := Classical.byContradiction (fun t => c1955 h t h0 _x27 h5 _x15 _x17)
  have h7 : ¬ p 1 2 := fun t => c660 h h6 _x3 _x22 _x18 t h3
  have h8 : ¬ p 1 7 := fun t => c1336 h h6 _x3 _x22 t _x10 h1
  exact c887 h h0 h4 _x15 h7 h8 _x27
theorem c5166 (_x13 : p 1 7) (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h2 : ¬ p 0 5 := fun t => c5163 h t _x17 _x27 _x3 _x2
  have h3 : ¬ p 2 7 := fun t => c5165 h t _x10 _x22 _x15 _x17 _x27 _x3 _x2
  have h4 : p 5 6 := Classical.byContradiction (fun t => c5164 h h3 t _x10 _x22 _x15 h2 _x17 h1 _x27 h0 _x3)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c5147 h t _x17 _x27 _x3 _x2)
  have h6 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h7 : ¬ p 0 6 := fun t => c1336 h t _x3 _x22 _x13 _x10 h5
  have h8 : ¬ p 3 5 := fun t => c2534 h _x13 _x10 h5 h4 t _x22
  have h9 : p 4 7 := Classical.byContradiction (fun t => c1955 h h7 h2 _x27 t _x15 _x17)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c113 h h2 h0 _x15 t h6 h8)
  exact c296 h _x3 _x2 h10 _x10 h9 _x22
theorem c5167 (_x13 : ¬ p 1 7) (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5163 h t _x17 _x27 _x3 _x2
  have h1 : p 4 6 := Classical.byContradiction (fun t => c5147 h t _x17 _x27 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h3 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 3 4 := Classical.byContradiction (fun t => c1271 h h0 h4 t h2 _x13 _x27)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c887 h h0 h4 _x15 t _x13 _x27)
  exact c180 h _x3 _x2 h6 h3 h1 h5
theorem c5168 (_x18 : ¬ p 2 7) (_x26 : p 5 6) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h1 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 1 2 := Classical.byContradiction (fun t => c879 h _x5 h2 _x10 t _x18 _x27)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c2235 h _x10 h0 t _x27 _x18 _x15)
  exact c420 h _x3 _x2 h3 h1 _x26 h4
theorem c5169 (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c5167 h t _x15 _x17 _x27 _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c5163 h t _x17 _x27 _x3 _x2
  have h2 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h3 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 1 4 := fun t => c5166 h h0 t _x22 _x15 _x17 _x27 _x3 _x2
  have h6 : p 5 6 := Classical.byContradiction (fun t => c5134 h t h5 h1 _x15 _x17 h2 h3 _x27 h4 _x2)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c5168 h t h6 h5 _x15 h1 _x27 _x3 _x2)
  have h8 : ¬ p 3 6 := fun t => c642 h _x3 _x2 h7 h0 h3 t
  have h9 : p 0 1 := Classical.byContradiction (fun t => c141 h h4 t h2 h8 _x17 _x15)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c5065 h _x15 h8 h0 t h7 h5 _x17 h1 _x3 _x2)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c1603 h h1 h4 _x15 _x17 h8 t)
  exact c1386 h h10 h9 h0 _x22 h11 h6
theorem c5170 (_x18 : ¬ p 2 7) (_x26 : p 5 6) (_x10 : p 1 4) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x24 : p 4 6) (_x9 : ¬ p 1 3) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c1723 h _x5 _x4 _x15 _x18 _x22 t)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c261 h _x4 t _x9 _x22 _x18 _x15)
  exact c1080 h _x3 h1 _x10 _x24 _x26 h0
theorem c5171 (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5163 h t _x17 _x27 _x3 _x2
  have h1 : p 4 6 := Classical.byContradiction (fun t => c5147 h t _x17 _x27 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h3 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 1 7 := Classical.byContradiction (fun t => c5167 h t _x15 _x17 _x27 _x3 _x2)
  have h6 : ¬ p 3 7 := fun t => c5169 h t _x15 _x17 _x27 _x3 _x2
  have h7 : p 1 4 := Classical.byContradiction (fun t => c1263 h h0 h4 t h2 h6 _x27)
  have h8 : p 5 6 := Classical.byContradiction (fun t => c5123 h t h6 h7 _x15 _x17 _x27 _x3 _x2)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c5170 h t h8 h7 h6 _x15 h0 h1 h2 h4 _x3)
  have h10 : ¬ p 3 4 := fun t => c320 h _x3 _x2 h9 h5 h7 t
  have h11 : ¬ p 2 5 := fun t => c2462 h h5 h7 h1 h8 t h9
  have h12 : ¬ p 3 6 := fun t => c642 h _x3 _x2 h9 h5 h3 t
  exact c1611 h h0 h4 h10 h12 _x17 h11
theorem c5172 (_x10 : p 1 4) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c5171 h t _x17 _x27 _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c5163 h t _x17 _x27 _x3 _x2
  have h2 : p 4 6 := Classical.byContradiction (fun t => c5147 h t _x17 _x27 _x3 _x2)
  have h3 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h4 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h0 _x10 t _x22
  have h7 : ¬ p 3 6 := fun t => c192 h _x3 _x2 h0 _x10 h4 t
  have h8 : p 3 4 := Classical.byContradiction (fun t => c1271 h h1 h5 t h3 h6 _x27)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c1425 h t h1 _x27 h6 h3 h7)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c2385 h h6 h3 h7 _x17 t _x27)
  have h11 : ¬ p 1 2 := fun t => c180 h _x3 _x2 t h4 h2 h8
  have h12 : ¬ p 1 5 := fun t => c80 h _x3 _x2 h10 t _x10 h8
  have h13 : ¬ p 2 7 := fun t => c1792 h h9 _x3 _x22 t h0 h2
  have h14 : ¬ p 4 7 := fun t => c1340 h h9 _x3 _x22 t _x10 h4
  exact c899 h h1 h5 h14 h13 h11 h12
theorem c5173 (_x26 : ¬ p 5 6) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5172 h t _x22 _x17 _x27 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5171 h t _x17 _x27 _x3 _x2)
  have h2 : ¬ p 0 5 := fun t => c5163 h t _x17 _x27 _x3 _x2
  have h3 : p 4 6 := Classical.byContradiction (fun t => c5147 h t _x17 _x27 _x3 _x2)
  have h4 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h5 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h6 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h7 : p 1 2 := Classical.byContradiction (fun t => c759 h h2 h6 h0 t _x17 _x26)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1143 h h2 h6 h0 h4 t _x26)
  have h9 : ¬ p 3 4 := fun t => c180 h _x3 _x2 h7 h5 h3 t
  have h10 : ¬ p 1 7 := fun t => c2286 h t h7 h1 h3 h8 _x22
  exact c1271 h h2 h6 h9 h4 h10 _x27
theorem c5174 (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c5171 h t _x17 _x27 _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c5163 h t _x17 _x27 _x3 _x2
  have h2 : p 4 6 := Classical.byContradiction (fun t => c5147 h t _x17 _x27 _x3 _x2)
  have h3 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h4 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : ¬ p 1 4 := fun t => c5172 h t _x22 _x17 _x27 _x3 _x2
  have h7 : p 5 6 := Classical.byContradiction (fun t => c5173 h t _x22 _x17 _x27 _x3 _x2)
  have h8 : ¬ p 3 5 := fun t => c1536 h _x3 _x2 h0 h2 h7 t
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1261 h t h5 h6 h3 h8 _x27)
  have h10 : ¬ p 3 6 := fun t => c1758 h h9 _x2 h0 h2 t _x22
  have h11 : ¬ p 1 7 := fun t => c942 h h9 _x2 h0 h2 h4 t
  have h12 : p 0 6 := Classical.byContradiction (fun t => c1425 h t h1 _x27 h11 h3 h10)
  have h13 : p 1 2 := Classical.byContradiction (fun t => c2361 h h11 t _x17 h10 h8 _x27)
  have h14 : p 4 7 := Classical.byContradiction (fun t => c1281 h h1 h5 t h11 h3 h8)
  exact c974 h h9 h12 h4 h13 h0 h14
theorem c5175 (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5171 h t _x17 _x27 _x3 _x2)
  have h2 : ¬ p 0 5 := fun t => c5163 h t _x17 _x27 _x3 _x2
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h5 : ¬ p 3 7 := fun t => c5174 h t _x17 _x27 _x3 _x2
  have h6 : p 1 4 := Classical.byContradiction (fun t => c1263 h h2 h3 t h4 h5 _x27)
  have h7 : ¬ p 3 6 := fun t => c192 h _x3 _x2 h1 h6 h0 t
  have h8 : p 4 6 := Classical.byContradiction (fun t => c5147 h t _x17 _x27 _x3 _x2)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c2367 h h4 t _x17 _x26 _x27 h5)
  have h10 : p 4 7 := Classical.byContradiction (fun t => c2009 h h2 h3 t h5 h7 _x26)
  have h11 : ¬ p 3 4 := fun t => c180 h _x3 _x2 h9 h0 h8 t
  have h12 : ¬ p 0 7 := fun t => c938 h t _x2 h9 h0 h8 h10
  exact c1993 h h12 h3 h11 h7 _x26 _x27
theorem c5176 (_x13 : p 1 7) (_x20 : ¬ p 3 5) (_x26 : p 5 6) (_x21 : ¬ p 3 6) (_x10 : p 1 4) (_x22 : ¬ p 3 7) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x24 : p 4 6) (_x17 : ¬ p 2 6) (_x12 : p 1 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 7 := fun t => c942 h t _x2 _x15 _x24 _x12 _x13
  have h1 : p 2 5 := Classical.byContradiction (fun t => c1869 h h0 _x5 t _x17 _x21 _x22)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c1873 h h0 _x5 _x20 _x21 _x17 t)
  exact c2462 h _x13 _x10 _x24 _x26 h1 h2
theorem c5177 (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h1 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 4 6 := Classical.byContradiction (fun t => c5147 h t _x17 _x27 _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c5163 h t _x17 _x27 _x3 _x2
  have h5 : p 2 4 := Classical.byContradiction (fun t => c5171 h t _x17 _x27 _x3 _x2)
  have h6 : ¬ p 3 7 := fun t => c5174 h t _x17 _x27 _x3 _x2
  have h7 : p 1 4 := Classical.byContradiction (fun t => c1263 h h4 h2 t h0 h6 _x27)
  have h8 : ¬ p 3 6 := fun t => c192 h _x3 _x2 h5 h7 h1 t
  have h9 : p 5 6 := Classical.byContradiction (fun t => c5175 h t _x17 _x27 _x3 _x2)
  have h10 : ¬ p 3 5 := fun t => c1536 h _x3 _x2 h5 h3 h9 t
  have h11 : ¬ p 1 7 := fun t => c5176 h t h10 h9 h8 h7 h6 h5 h4 h3 _x17 h1 _x2
  have h12 : p 3 4 := Classical.byContradiction (fun t => c1271 h h4 h2 t h0 h11 _x27)
  have h13 : p 1 2 := Classical.byContradiction (fun t => c2361 h h11 t _x17 h8 h10 _x27)
  exact c180 h _x3 _x2 h13 h1 h3 h12
theorem c5178 (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5177 h t _x27 _x3 _x2)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h2 : ¬ p 1 7 := fun t => c636 h _x3 _x2 h0 h1 t _x22
  have h3 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 3 4 := fun t => c200 h _x3 _x2 h0 h1 _x10 t
  have h6 : ¬ p 4 5 := fun t => c750 h _x5 _x2 h0 h1 _x10 t
  have h7 : p 2 5 := Classical.byContradiction (fun t => c2221 h h2 h3 h5 _x15 t _x27)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c2209 h h2 h3 t _x15 h6 _x27)
  have h9 : ¬ p 1 5 := fun t => c460 h _x5 _x3 h8 h0 h1 t
  have h10 : p 2 7 := Classical.byContradiction (fun t => c2223 h h9 h3 h5 _x15 t _x27)
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1269 h t h4 h5 h3 h9 _x27)
  have h12 : ¬ p 0 1 := fun t => c612 h _x3 t h1 h0 h10 _x22
  have h13 : ¬ p 5 6 := fun t => c1866 h _x5 _x3 _x22 h10 h0 t
  have h14 : ¬ p 3 6 := fun t => c1870 h h11 _x5 h7 h0 t _x22
  exact c1089 h h4 h12 h9 h13 h14 h5
theorem c5179 (_x24 : ¬ p 4 6) (_x26 : ¬ p 5 6) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5177 h t _x27 _x3 _x2)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h3 : ¬ p 1 7 := fun t => c636 h _x3 _x2 h1 h2 t _x22
  have h4 : p 0 6 := Classical.byContradiction (fun t => c1467 h t h0 _x10 h3 _x27 _x26)
  have h5 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h6 : p 1 2 := Classical.byContradiction (fun t => c2425 h h3 t _x15 _x24 _x26 _x27)
  have h7 : ¬ p 2 7 := fun t => c660 h h4 _x3 _x22 t h6 h2
  have h8 : p 3 5 := Classical.byContradiction (fun t => c2235 h _x10 h5 t _x27 h7 _x15)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c2479 h h3 t _x26 _x24 _x15 h7)
  exact c440 h _x3 _x2 h1 h2 h9 h8
theorem c5180 (_x18 : ¬ p 2 7) (_x24 : p 4 6) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5177 h t _x27 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h2 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c2235 h _x10 h1 t _x27 _x18 _x15)
  have h4 : ¬ p 1 5 := fun t => c440 h _x3 _x2 h0 h2 t h3
  have h5 : ¬ p 3 4 := fun t => c1554 h _x5 _x2 h0 _x24 t h3
  exact c2223 h h4 h1 h5 _x15 _x18 _x27
theorem c5181 (_x26 : ¬ p 5 6) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5178 h t _x15 _x22 _x5 _x27 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5177 h t _x27 _x3 _x2)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h3 : ¬ p 1 7 := fun t => c636 h _x3 _x2 h1 h2 t _x22
  have h4 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : p 0 6 := Classical.byContradiction (fun t => c1467 h t h5 h0 h3 _x27 _x26)
  have h7 : p 4 6 := Classical.byContradiction (fun t => c5179 h t _x26 h0 _x15 _x22 _x27 _x3 _x2)
  have h8 : ¬ p 4 7 := fun t => c1768 h _x3 _x2 h1 h7 t _x22
  have h9 : p 3 6 := Classical.byContradiction (fun t => c2511 h h0 h4 t _x26 _x27 h8)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c5180 h t h7 h0 _x15 _x5 _x27 _x3 _x2)
  have h11 : ¬ p 0 1 := fun t => c612 h _x3 t h2 h1 h10 _x22
  have h12 : ¬ p 2 5 := fun t => c1872 h h6 _x5 t h10 _x22 h9
  exact c837 h h5 h11 h3 _x27 h12 _x15
theorem c5182 (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5177 h t _x27 _x3 _x2)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h2 : ¬ p 1 7 := fun t => c636 h _x3 _x2 h0 h1 t _x22
  have h3 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 1 4 := fun t => c5178 h t _x15 _x22 _x5 _x27 _x3 _x2
  have h6 : p 5 6 := Classical.byContradiction (fun t => c5181 h t _x15 _x22 _x5 _x27 _x3 _x2)
  have h7 : ¬ p 0 7 := fun t => c3808 h h0 h6 h5 _x27 _x15 _x22 h3 t _x5 _x3 _x2
  have h8 : ¬ p 2 7 := fun t => c1866 h _x5 _x3 _x22 t h0 h6
  have h9 : p 3 5 := Classical.byContradiction (fun t => c1261 h h7 h4 h5 h3 t _x27)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c355 h h7 h4 _x15 t h3 h2)
  have h11 : ¬ p 1 5 := fun t => c440 h _x3 _x2 h0 h1 t h9
  have h12 : ¬ p 0 1 := fun t => c408 h _x2 t h1 h6 h9 h10
  exact c825 h h4 h12 h11 _x27 h8 _x15
theorem c5183 (_x10 : p 1 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c5182 h t _x22 _x5 _x27 _x3 _x2)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5177 h t _x27 _x3 _x2)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h3 : ¬ p 1 7 := fun t => c636 h _x3 _x2 h1 h2 t _x22
  have h4 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : ¬ p 3 6 := fun t => c192 h _x3 _x2 h0 _x10 h2 t
  have h7 : ¬ p 5 6 := fun t => c736 h _x5 _x2 h0 _x10 h2 t
  have h8 : ¬ p 3 4 := fun t => c200 h _x3 _x2 h1 h2 _x10 t
  have h9 : ¬ p 4 5 := fun t => c750 h _x5 _x2 h1 h2 _x10 t
  have h10 : p 0 1 := Classical.byContradiction (fun t => c1067 h h5 t h4 h6 h7 h9)
  have h11 : ¬ p 2 7 := fun t => c5154 h _x22 t h7 h6 h0 _x10 _x5 h4 h5 _x3
  have h12 : p 2 5 := Classical.byContradiction (fun t => c2389 h h3 h4 h6 h7 t h11)
  have h13 : p 4 6 := Classical.byContradiction (fun t => c2497 h h3 h4 h8 t h7 _x27)
  exact c714 h _x5 h10 h2 h13 h0 h12
theorem c5184 (_x26 : ¬ p 5 6) (_x22 : p 3 7) (_x5 : p 0 5) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5183 h t _x22 _x5 _x27 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5182 h t _x22 _x5 _x27 _x3 _x2)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c5177 h t _x27 _x3 _x2)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h4 : ¬ p 1 7 := fun t => c636 h _x3 _x2 h2 h3 t _x22
  have h5 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h6 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h7 : p 0 6 := Classical.byContradiction (fun t => c1467 h t h6 h0 h4 _x27 _x26)
  have h8 : ¬ p 4 7 := fun t => c1796 h h7 _x3 _x22 t h1 h2
  have h9 : p 3 6 := Classical.byContradiction (fun t => c2511 h h0 h5 t _x26 _x27 h8)
  have h10 : ¬ p 4 6 := fun t => c4864 h h9 t h5 h0 _x22 h1 _x5 _x27 h6 _x2
  have h11 : p 3 4 := Classical.byContradiction (fun t => c2497 h h4 h5 t h10 _x26 _x27)
  have h12 : p 0 1 := Classical.byContradiction (fun t => c1463 h h6 t h4 _x27 _x26 h10)
  exact c160 h _x3 h12 h3 h2 h1 h11
theorem c5185 (_x23 : ¬ p 4 5) (_x19 : ¬ p 3 4) (_x18 : ¬ p 2 7) (_x26 : p 5 6) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x9 : ¬ p 1 3) (_x12 : p 1 6) (_x27 : ¬ p 5 7) (_x3 : p 0 3) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2219 h _x10 _x9 t _x18 _x27 _x23)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c2207 h _x9 t _x18 _x27 _x23 _x19)
  exact c456 h _x5 _x3 h0 h1 _x12 _x26
theorem c5186 (_x24 : ¬ p 4 6) (_x21 : ¬ p 3 6) (_x26 : p 5 6) (_x10 : ¬ p 1 4) (_x13 : ¬ p 1 7) (_x22 : p 3 7) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1351 h t _x4 _x24 _x21 _x9 _x13)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2529 h _x13 _x10 _x24 _x21 t _x27)
  exact c1838 h h0 _x2 _x17 _x26 h1 _x22
theorem c5187 (_x22 : p 3 7) (_x5 : p 0 5) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5177 h t _x27 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h2 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 1 7 := fun t => c636 h _x3 _x2 h0 h2 t _x22
  have h5 : p 2 4 := Classical.byContradiction (fun t => c5182 h t _x22 _x5 _x27 _x3 _x2)
  have h6 : ¬ p 1 4 := fun t => c5183 h t _x22 _x5 _x27 _x3 _x2
  have h7 : p 5 6 := Classical.byContradiction (fun t => c5184 h t _x22 _x5 _x27 _x3 _x2)
  have h8 : ¬ p 2 7 := fun t => c1866 h _x5 _x3 _x22 t h0 h7
  have h9 : ¬ p 3 4 := fun t => c1576 h _x5 _x3 t h5 h0 h7
  have h10 : p 4 5 := Classical.byContradiction (fun t => c5185 h t h9 h8 h7 h6 _x5 h1 h2 _x27 _x3)
  have h11 : ¬ p 3 6 := fun t => c1590 h _x5 _x3 t h0 h5 h10
  have h12 : ¬ p 0 1 := fun t => c710 h _x5 t h2 h0 h5 h10
  have h13 : p 4 6 := Classical.byContradiction (fun t => c5186 h t h11 h7 h6 h4 _x22 h0 h1 _x27 h3 _x2)
  have h14 : ¬ p 3 5 := fun t => c1556 h _x3 _x2 h0 h13 h10 t
  exact c1221 h h3 h12 h4 _x27 h14 h9
theorem c5188 (_x24 : ¬ p 4 6) (_x26 : ¬ p 5 6) (_x1 : p 0 1) (_x19 : ¬ p 3 4) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x5 : p 0 5) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x12 : p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c2497 h t _x9 _x19 _x24 _x26 _x27)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2591 h _x15 t _x22 _x27 _x26 _x24)
  have h2 : ¬ p 0 7 := fun t => c650 h t _x3 h1 _x17 _x12 h0
  have h3 : ¬ p 3 5 := fun t => c398 h _x5 _x1 _x12 _x17 h1 t
  exact c2005 h h2 _x4 _x24 _x26 h3 _x22
theorem c5189 (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5187 h t _x5 _x27 _x3 _x2
  have h1 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c5177 h t _x27 _x3 _x2)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h4 : ¬ p 4 5 := fun t => c750 h _x5 _x2 h2 h3 _x10 t
  have h5 : p 1 2 := Classical.byContradiction (fun t => c2179 h h1 t _x15 h4 _x27 h0)
  have h6 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h7 : p 0 1 := Classical.byContradiction (fun t => c1187 h h6 t h1 h0 _x27 h4)
  have h8 : ¬ p 3 4 := fun t => c200 h _x3 _x2 h2 h3 _x10 t
  have h9 : p 4 6 := Classical.byContradiction (fun t => c5188 h t _x26 h7 h8 _x15 h0 _x5 h2 h1 h3 _x27 h6 _x3)
  have h10 : ¬ p 1 5 := fun t => c754 h _x5 _x2 h2 h9 _x10 t
  have h11 : ¬ p 2 5 := fun t => c694 h _x5 h7 _x10 h9 h2 t
  have h12 : ¬ p 3 6 := fun t => c176 h _x3 _x2 h5 _x10 h9 t
  have h13 : p 2 7 := Classical.byContradiction (fun t => c2223 h h10 h1 h8 _x15 t _x27)
  have h14 : p 1 7 := Classical.byContradiction (fun t => c2221 h t h1 h8 _x15 h11 _x27)
  exact c4942 h h14 h12 _x26 h2 _x5 h0 h9 _x10 h13 h6 _x2
theorem c5190 (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5187 h t _x5 _x27 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5177 h t _x27 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h3 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 4 5 := fun t => c750 h _x5 _x2 h1 h3 _x10 t
  have h6 : p 0 1 := Classical.byContradiction (fun t => c1187 h h4 t h2 h0 _x27 h5)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c2179 h h2 t _x15 h5 _x27 h0)
  have h8 : p 5 6 := Classical.byContradiction (fun t => c5189 h t _x10 _x15 _x5 _x27 _x3 _x2)
  have h9 : ¬ p 3 5 := fun t => c372 h _x3 h6 h7 h1 h8 t
  have h10 : ¬ p 2 3 := fun t => c456 h _x5 _x3 t h7 h3 h8
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1717 h t h4 _x15 h10 h9 _x27)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c2209 h t h2 h10 _x15 h5 _x27)
  exact c1040 h h11 _x5 h8 h1 h7 h12
theorem c5191 (_x26 : ¬ p 5 6) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5187 h t _x5 _x27 _x3 _x2
  have h1 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h2 : ¬ p 1 4 := fun t => c5190 h t _x15 _x5 _x27 _x3 _x2
  have h3 : p 2 5 := Classical.byContradiction (fun t => c2243 h h2 h1 h0 _x27 t _x15)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c5177 h t _x27 _x3 _x2)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h6 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h7 : p 4 6 := Classical.byContradiction (fun t => c2519 h h2 h1 h0 _x27 _x26 t)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c5180 h t h7 h2 _x15 _x5 _x27 _x3 _x2)
  have h9 : ¬ p 3 4 := fun t => c1580 h _x5 _x3 t h7 h4 h3
  have h10 : p 0 6 := Classical.byContradiction (fun t => c1995 h t h6 h9 h0 _x27 _x26)
  have h11 : ¬ p 1 7 := fun t => c1036 h h10 _x5 h3 h8 t h5
  have h12 : p 3 6 := Classical.byContradiction (fun t => c2521 h h11 h2 h9 t _x26 _x27)
  have h13 : ¬ p 1 2 := fun t => c466 h _x5 _x3 h12 h5 t h3
  have h14 : ¬ p 4 5 := fun t => c1544 h _x3 _x2 h3 t h7 h12
  exact c2179 h h1 h13 _x15 h14 _x27 h0
theorem c5192 (_x13 : p 1 7) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c5191 h t _x15 _x5 _x27 _x3 _x2)
  have h1 : ¬ p 3 7 := fun t => c5187 h t _x5 _x27 _x3 _x2
  have h2 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h3 : ¬ p 1 4 := fun t => c5190 h t _x15 _x5 _x27 _x3 _x2
  have h4 : p 2 5 := Classical.byContradiction (fun t => c2243 h h3 h2 h1 _x27 t _x15)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c5177 h t _x27 _x3 _x2)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h7 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h8 : ¬ p 2 7 := fun t => c1026 h _x5 _x2 t _x13 h6 h0
  have h9 : ¬ p 0 7 := fun t => c1034 h t _x5 h4 h5 h6 _x13
  have h10 : p 3 5 := Classical.byContradiction (fun t => c2235 h h3 h2 t _x27 h8 _x15)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c353 h h9 h7 _x15 t h2 h1)
  exact c420 h _x3 _x2 h11 h6 h0 h10
theorem c5193 (_x18 : ¬ p 2 7) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x12 : p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2243 h _x10 _x9 _x22 _x27 t _x15)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2235 h _x10 _x9 t _x27 _x18 _x15)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c261 h _x4 t _x9 _x22 _x18 _x15)
  exact c400 h _x3 h2 _x12 _x17 h0 h1
theorem c5194 (_x21 : p 3 6) (_x18 : p 2 7) (_x26 : p 5 6) (_x16 : p 2 5) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x5 : p 0 5) (_x9 : ¬ p 1 3) (_x12 : p 1 6) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 0 7 := fun t => c1862 h t _x3 _x21 _x26 _x16 _x18
  have h1 : ¬ p 1 2 := fun t => c466 h _x5 _x3 _x21 _x12 t _x16
  exact c353 h h0 _x4 _x15 h1 _x9 _x22
theorem c5195 (_x24 : ¬ p 4 6) (_x21 : ¬ p 3 6) (_x13 : ¬ p 1 7) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5177 h t _x27 _x3 _x2)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c2531 h t _x10 _x24 _x21 _x22 _x27)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c2529 h _x13 _x10 _x24 _x21 t _x27)
  exact c440 h _x3 _x2 h0 h1 h2 h3
theorem c5196 (_x20 : ¬ p 3 5) (_x19 : ¬ p 3 4) (_x18 : p 2 7) (_x13 : ¬ p 1 7) (_x26 : p 5 6) (_x16 : p 2 5) (_x10 : ¬ p 1 4) (_x9 : ¬ p 1 3) (_x12 : p 1 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1261 h t _x4 _x10 _x9 _x20 _x27)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c1221 h _x4 t _x13 _x27 _x20 _x19)
  exact c998 h h0 h1 _x12 _x26 _x16 _x18
theorem c5197 (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5187 h t _x5 _x27 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5177 h t _x27 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h3 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 1 4 := fun t => c5190 h t _x15 _x5 _x27 _x3 _x2
  have h6 : p 2 5 := Classical.byContradiction (fun t => c2243 h h5 h2 h0 _x27 t _x15)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c5191 h t _x15 _x5 _x27 _x3 _x2)
  have h8 : ¬ p 1 7 := fun t => c5192 h t _x15 _x5 _x27 _x3 _x2
  have h9 : p 2 7 := Classical.byContradiction (fun t => c5193 h t h5 _x15 h0 h1 h2 h3 _x27 h4 _x3)
  have h10 : ¬ p 3 6 := fun t => c5194 h t h9 h7 h6 _x15 h0 _x5 h2 h3 h4 _x3
  have h11 : p 4 6 := Classical.byContradiction (fun t => c5195 h t h10 h8 h5 h0 _x27 _x3 _x2)
  have h12 : ¬ p 3 4 := fun t => c1580 h _x5 _x3 t h11 h1 h6
  have h13 : p 3 5 := Classical.byContradiction (fun t => c5196 h t h12 h9 h8 h7 h6 h5 h2 h3 _x27 h4)
  have h14 : ¬ p 1 5 := fun t => c440 h _x3 _x2 h1 h3 t h13
  have h15 : ¬ p 1 2 := fun t => c420 h _x3 _x2 t h3 h7 h13
  exact c4943 h h15 h14 h1 h0 h11 _x15 h9 _x27 h4 _x3
theorem c5198 (_x10 : p 1 4) (_x5 : p 0 5) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c5197 h t _x5 _x27 _x3 _x2)
  have h1 : ¬ p 3 7 := fun t => c5187 h t _x5 _x27 _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c5177 h t _x27 _x3 _x2)
  have h3 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h4 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : ¬ p 3 6 := fun t => c192 h _x3 _x2 h0 _x10 h4 t
  have h7 : ¬ p 5 6 := fun t => c736 h _x5 _x2 h0 _x10 h4 t
  have h8 : ¬ p 3 4 := fun t => c200 h _x3 _x2 h2 h4 _x10 t
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1993 h t h5 h8 h6 h7 _x27)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c1995 h t h5 h8 h1 _x27 h7)
  have h11 : ¬ p 4 7 := fun t => c946 h h9 _x2 h2 h4 _x10 t
  have h12 : p 1 5 := Classical.byContradiction (fun t => c4249 h h11 h9 t h6 h7 h2 h1 h8 h3 _x10 _x2)
  exact c784 h h10 _x5 h12 _x10 h0 h2
theorem c5199 (_x18 : ¬ p 2 7) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5197 h t _x5 _x27 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c5198 h t _x5 _x27 _x3 _x2
  have h3 : ¬ p 3 7 := fun t => c5187 h t _x5 _x27 _x3 _x2
  have h4 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h5 : p 4 6 := Classical.byContradiction (fun t => c2519 h h2 h4 h3 _x27 _x26 t)
  have h6 : ¬ p 1 5 := fun t => c740 h _x5 _x2 h1 h5 h0 t
  have h7 : p 2 6 := Classical.byContradiction (fun t => c5177 h t _x27 _x3 _x2)
  have h8 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h9 : ¬ p 3 6 := fun t => c4879 h t h2 h5 h4 h3 h7 h1 _x5 _x18 _x3
  have h10 : p 1 2 := Classical.byContradiction (fun t => c2375 h h4 t _x18 _x27 _x26 h9)
  have h11 : p 4 7 := Classical.byContradiction (fun t => c2511 h h2 h4 h9 _x26 _x27 t)
  have h12 : ¬ p 4 5 := fun t => c730 h _x5 _x2 h10 h0 h5 t
  have h13 : ¬ p 0 7 := fun t => c938 h t _x2 h10 h0 h5 h11
  exact c1277 h h13 h8 h12 h6 h4 h3
theorem c5200 (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c5199 h t _x26 _x5 _x27 _x3 _x2)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c5197 h t _x5 _x27 _x3 _x2)
  have h3 : ¬ p 1 4 := fun t => c5198 h t _x5 _x27 _x3 _x2
  have h4 : ¬ p 3 7 := fun t => c5187 h t _x5 _x27 _x3 _x2
  have h5 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h6 : p 4 6 := Classical.byContradiction (fun t => c2519 h h3 h5 h4 _x27 _x26 t)
  have h7 : ¬ p 1 5 := fun t => c740 h _x5 _x2 h2 h6 h1 t
  have h8 : p 2 6 := Classical.byContradiction (fun t => c5177 h t _x27 _x3 _x2)
  have h9 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h10 : ¬ p 0 7 := fun t => c942 h t _x2 h2 h6 h1 _x13
  have h11 : ¬ p 3 6 := fun t => c642 h _x3 _x2 h0 _x13 h1 t
  have h12 : p 3 4 := Classical.byContradiction (fun t => c1993 h h10 h9 t h11 _x26 _x27)
  have h13 : p 0 6 := Classical.byContradiction (fun t => c1437 h h10 t _x26 h7 h5 h4)
  exact c3944 h h8 _x27 h12 h2 h4 h3 _x26 h10 h13 _x5 _x3 _x2
theorem c5201 (_x21 : p 3 6) (_x18 : p 2 7) (_x11 : ¬ p 1 5) (_x24 : p 4 6) (_x15 : p 2 4) (_x22 : ¬ p 3 7) (_x5 : p 0 5) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 4 5 := fun t => c1590 h _x5 _x3 _x21 _x17 _x15 t
  have h1 : ¬ p 0 7 := fun t => c1790 h t _x3 _x21 _x24 _x15 _x18
  exact c1277 h h1 _x4 h0 _x11 _x9 _x22
theorem c5202 (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5198 h t _x5 _x27 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5197 h t _x5 _x27 _x3 _x2)
  have h2 : ¬ p 3 7 := fun t => c5187 h t _x5 _x27 _x3 _x2
  have h3 : p 2 6 := Classical.byContradiction (fun t => c5177 h t _x27 _x3 _x2)
  have h4 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h5 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h6 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h7 : p 4 6 := Classical.byContradiction (fun t => c2519 h h0 h4 h2 _x27 _x26 t)
  have h8 : ¬ p 1 5 := fun t => c740 h _x5 _x2 h1 h7 h5 t
  have h9 : p 2 7 := Classical.byContradiction (fun t => c5199 h t _x26 _x5 _x27 _x3 _x2)
  have h10 : ¬ p 1 7 := fun t => c5200 h t _x26 _x5 _x27 _x3 _x2
  have h11 : p 0 6 := Classical.byContradiction (fun t => c1467 h t h6 h0 h10 _x27 _x26)
  have h12 : ¬ p 3 6 := fun t => c5201 h t h9 h8 h7 h1 h2 _x5 h3 h4 h6 _x3
  have h13 : p 4 7 := Classical.byContradiction (fun t => c2511 h h0 h4 h12 _x26 _x27 t)
  have h14 : p 3 4 := Classical.byContradiction (fun t => c2521 h h10 h0 t h12 _x26 _x27)
  exact c1784 h h11 _x3 h14 h13 h9 h3
theorem c5203 (_x18 : ¬ p 2 7) (_x5 : p 0 5) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c5197 h t _x5 _x27 _x3 _x2)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5177 h t _x27 _x3 _x2)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c5202 h t _x5 _x27 _x3 _x2)
  have h3 : ¬ p 3 4 := fun t => c1576 h _x5 _x3 t h0 h1 h2
  have h4 : ¬ p 1 4 := fun t => c5198 h t _x5 _x27 _x3 _x2
  have h5 : ¬ p 3 7 := fun t => c5187 h t _x5 _x27 _x3 _x2
  have h6 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h7 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h8 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h9 : p 4 5 := Classical.byContradiction (fun t => c5185 h t h3 _x18 h2 h4 _x5 h6 h7 _x27 _x3)
  have h10 : ¬ p 3 6 := fun t => c1590 h _x5 _x3 t h1 h0 h9
  have h11 : ¬ p 0 1 := fun t => c710 h _x5 t h7 h1 h0 h9
  have h12 : p 1 2 := Classical.byContradiction (fun t => c249 h h8 h11 t _x18 h5 h3)
  have h13 : ¬ p 4 6 := fun t => c730 h _x5 _x2 h12 h7 t h9
  have h14 : p 1 7 := Classical.byContradiction (fun t => c5195 h h13 h10 t h4 h5 _x27 _x3 _x2)
  have h15 : p 0 7 := Classical.byContradiction (fun t => c1301 h t h11 h4 h13 h10 h5)
  exact c1040 h h15 _x5 h2 h1 h12 h14
theorem c5205 (_x7 : ¬ p 0 7) (_x5 : p 0 5) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c5197 h t _x5 _x27 _x3 _x2)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5177 h t _x27 _x3 _x2)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c5202 h t _x5 _x27 _x3 _x2)
  have h3 : ¬ p 3 4 := fun t => c1576 h _x5 _x3 t h0 h1 h2
  have h4 : ¬ p 1 4 := fun t => c5198 h t _x5 _x27 _x3 _x2
  have h5 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h6 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h7 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h8 : p 3 5 := Classical.byContradiction (fun t => c1261 h _x7 h7 h4 h5 t _x27)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c1269 h _x7 h7 h3 h5 t _x27)
  exact c440 h _x3 _x2 h1 h6 h9 h8
theorem c5206 (_x5 : p 0 5) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5177 h t _x27 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h2 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 3 7 := fun t => c5187 h t _x5 _x27 _x3 _x2
  have h5 : p 2 4 := Classical.byContradiction (fun t => c5197 h t _x5 _x27 _x3 _x2)
  have h6 : ¬ p 1 4 := fun t => c5198 h t _x5 _x27 _x3 _x2
  have h7 : p 5 6 := Classical.byContradiction (fun t => c5202 h t _x5 _x27 _x3 _x2)
  have h8 : ¬ p 3 4 := fun t => c1576 h _x5 _x3 t h5 h0 h7
  have h9 : p 2 7 := Classical.byContradiction (fun t => c5203 h t _x5 _x27 _x3 _x2)
  have h10 : ¬ p 1 7 := fun t => c1026 h _x5 _x2 h9 t h2 h7
  have h11 : p 0 7 := Classical.byContradiction (fun t => c5205 h t _x5 _x27 _x3 _x2)
  have h12 : ¬ p 1 2 := fun t => c1038 h h11 _x5 h7 h2 t h9
  have h13 : ¬ p 3 5 := fun t => c1854 h h11 _x3 t h7 h0 h9
  have h14 : p 2 5 := Classical.byContradiction (fun t => c2193 h h6 h12 t _x27 h4 h8)
  exact c5196 h h13 h8 h9 h10 h7 h14 h6 h1 h2 _x27 h3
theorem c5207 (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5177 h t _x27 _x3 _x2)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h4 : ¬ p 0 5 := fun t => c5206 h t _x27 _x3 _x2
  have h5 : ¬ p 1 7 := fun t => c636 h _x3 _x2 h0 h1 t _x22
  have h6 : p 3 4 := Classical.byContradiction (fun t => c1271 h h4 h2 t h3 h5 _x27)
  have h7 : ¬ p 1 4 := fun t => c200 h _x3 _x2 h0 h1 t h6
  have h8 : p 1 2 := Classical.byContradiction (fun t => c887 h h4 h2 _x15 t h5 _x27)
  have h9 : ¬ p 4 6 := fun t => c180 h _x3 _x2 h8 h1 t h6
  have h10 : p 0 6 := Classical.byContradiction (fun t => c1497 h t h4 _x27 h5 h7 h9)
  have h11 : p 5 6 := Classical.byContradiction (fun t => c5179 h h9 t h7 _x15 _x22 _x27 _x3 _x2)
  have h12 : ¬ p 2 7 := fun t => c660 h h10 _x3 _x22 t h8 h1
  exact c5168 h h12 h11 h7 _x15 h4 _x27 _x3 _x2
theorem c5208 (_x26 : ¬ p 5 6) (_x22 : p 3 7) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h3 : ¬ p 0 5 := fun t => c5206 h t _x27 _x3 _x2
  have h4 : p 2 6 := Classical.byContradiction (fun t => c5177 h t _x27 _x3 _x2)
  have h5 : ¬ p 1 7 := fun t => c636 h _x3 _x2 h4 h0 t _x22
  have h6 : p 3 4 := Classical.byContradiction (fun t => c1271 h h3 h1 t h2 h5 _x27)
  have h7 : p 2 4 := Classical.byContradiction (fun t => c5207 h t _x22 _x27 _x3 _x2)
  have h8 : ¬ p 0 1 := fun t => c160 h _x3 t h0 h4 h7 h6
  have h9 : ¬ p 1 4 := fun t => c200 h _x3 _x2 h4 h0 t h6
  have h10 : p 0 6 := Classical.byContradiction (fun t => c1467 h t h1 h9 h5 _x27 _x26)
  have h11 : p 4 6 := Classical.byContradiction (fun t => c1463 h h1 h8 h5 _x27 _x26 t)
  have h12 : ¬ p 2 7 := fun t => c1770 h h10 _x2 t _x22 h6 h11
  have h13 : ¬ p 1 2 := fun t => c224 h h10 _x3 h6 h7 t h0
  exact c879 h h3 h1 h9 h13 h12 _x27
theorem c5210 (_x6 : p 0 6) (_x22 : p 3 7) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c5208 h t _x22 _x27 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5207 h t _x22 _x27 _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h4 : ¬ p 0 5 := fun t => c5206 h t _x27 _x3 _x2
  have h5 : p 2 6 := Classical.byContradiction (fun t => c5177 h t _x27 _x3 _x2)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h7 : ¬ p 1 7 := fun t => c636 h _x3 _x2 h5 h6 t _x22
  have h8 : p 3 4 := Classical.byContradiction (fun t => c1271 h h4 h2 t h3 h7 _x27)
  have h9 : ¬ p 4 7 := fun t => c1796 h _x6 _x3 _x22 t h1 h5
  have h10 : ¬ p 3 5 := fun t => c1526 h _x6 _x2 h1 h8 t h0
  exact c1281 h h4 h2 h9 h7 h3 h10
theorem c5211 (_x22 : p 3 7) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5206 h t _x27 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5177 h t _x27 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h3 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 1 7 := fun t => c636 h _x3 _x2 h1 h3 t _x22
  have h6 : p 3 4 := Classical.byContradiction (fun t => c1271 h h0 h4 t h2 h5 _x27)
  have h7 : ¬ p 1 4 := fun t => c200 h _x3 _x2 h1 h3 t h6
  have h8 : p 2 4 := Classical.byContradiction (fun t => c5207 h t _x22 _x27 _x3 _x2)
  have h9 : p 5 6 := Classical.byContradiction (fun t => c5208 h t _x22 _x27 _x3 _x2)
  have h10 : ¬ p 0 6 := fun t => c5210 h t _x22 _x27 _x3 _x2
  have h11 : p 4 6 := Classical.byContradiction (fun t => c1497 h h10 h0 _x27 h5 h7 t)
  have h12 : ¬ p 4 7 := fun t => c1768 h _x3 _x2 h1 h11 t _x22
  have h13 : ¬ p 3 5 := fun t => c1536 h _x3 _x2 h8 h11 h9 t
  exact c1281 h h0 h4 h12 h5 h2 h13
theorem c5212 (_x15 : ¬ p 2 4) (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h2 : ¬ p 0 5 := fun t => c5206 h t _x27 _x3 _x2
  have h3 : p 2 6 := Classical.byContradiction (fun t => c5177 h t _x27 _x3 _x2)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h5 : ¬ p 3 7 := fun t => c5211 h t _x27 _x3 _x2
  have h6 : p 1 4 := Classical.byContradiction (fun t => c1263 h h2 h0 t h1 h5 _x27)
  have h7 : ¬ p 3 4 := fun t => c200 h _x3 _x2 h3 h4 h6 t
  have h8 : p 1 7 := Classical.byContradiction (fun t => c1271 h h2 h0 h7 h1 t _x27)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c1719 h h2 h0 _x15 t h5 _x27)
  have h10 : ¬ p 0 7 := fun t => c650 h t _x3 h9 h3 h4 h8
  have h11 : p 2 5 := Classical.byContradiction (fun t => c1743 h h10 h2 t _x15 h7 h5)
  have h12 : p 1 5 := Classical.byContradiction (fun t => c1269 h h10 h0 h7 h1 t _x27)
  have h13 : ¬ p 3 5 := fun t => c440 h _x3 _x2 h3 h4 h12 t
  have h14 : ¬ p 3 6 := fun t => c432 h _x3 _x2 h11 h12 h4 t
  have h15 : p 2 7 := Classical.byContradiction (fun t => c1723 h h2 h0 _x15 t h5 h13)
  have h16 : p 4 6 := Classical.byContradiction (fun t => c2003 h h2 h0 t h14 h5 _x27)
  have h17 : p 5 6 := Classical.byContradiction (fun t => c1993 h h10 h0 h7 h14 t _x27)
  exact c2462 h h8 h6 h16 h17 h11 h15
theorem c5213 (_x27 : ¬ p 5 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : p 1 6 := Classical.byContradiction (fun t => c5043 h t _x27 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c5117 h t _x27 _x3 _x2
  have h3 : p 2 6 := Classical.byContradiction (fun t => c5177 h t _x27 _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c5206 h t _x27 _x3 _x2
  have h5 : ¬ p 3 7 := fun t => c5211 h t _x27 _x3 _x2
  have h6 : p 1 4 := Classical.byContradiction (fun t => c1263 h h4 h0 t h2 h5 _x27)
  have h7 : ¬ p 3 4 := fun t => c200 h _x3 _x2 h3 h1 h6 t
  have h8 : p 1 7 := Classical.byContradiction (fun t => c1271 h h4 h0 h7 h2 t _x27)
  have h9 : p 2 4 := Classical.byContradiction (fun t => c5212 h t _x27 _x3 _x2)
  have h10 : ¬ p 3 6 := fun t => c192 h _x3 _x2 h9 h6 h1 t
  have h11 : p 4 6 := Classical.byContradiction (fun t => c2003 h h4 h0 t h10 h5 _x27)
  have h12 : ¬ p 0 7 := fun t => c942 h t _x2 h9 h11 h1 h8
  have h13 : p 1 5 := Classical.byContradiction (fun t => c1269 h h12 h0 h7 h2 t _x27)
  have h14 : p 5 6 := Classical.byContradiction (fun t => c1993 h h12 h0 h7 h10 t _x27)
  have h15 : ¬ p 0 6 := fun t => c734 h t _x2 h9 h6 h13 h14
  have h16 : ¬ p 4 7 := fun t => c2478 h h8 h13 h14 h3 h9 t
  exact c2027 h h15 h4 _x27 h16 h7 h10
theorem c5214 (_x13 : p 1 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x12 : ¬ p 1 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 1 2 := fun t => c532 h _x5 _x2 t _x9 _x22 h0
  have h2 : ¬ p 4 5 := fun t => c1254 h _x5 _x3 _x22 _x13 _x10 t
  have h3 : ¬ p 2 3 := fun t => c544 h _x5 _x2 t _x9 _x13 h0
  have h4 : ¬ p 3 4 := fun t => c1240 h _x5 _x3 t _x10 _x13 h0
  exact c2041 h _x12 h1 h3 h4 h2 _x26
theorem c5215 (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x26 : ¬ p 5 6) (_x12 : ¬ p 1 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 4 7 := fun t => c1228 h _x5 _x3 _x9 _x10 t h0
  have h3 : ¬ p 1 2 := fun t => c532 h _x5 _x2 t _x9 _x22 h0
  have h4 : ¬ p 1 7 := fun t => c5214 h t _x9 _x26 _x12 _x10 _x22 _x5 _x3 _x2
  have h5 : p 0 7 := Classical.byContradiction (fun t => c961 h t h1 _x15 _x17 _x12 h4)
  have h6 : p 4 5 := Classical.byContradiction (fun t => c2437 h h4 h3 _x17 _x26 t h2)
  exact c1226 h h5 _x3 _x9 _x10 h6 h0
theorem c5216 (_x13 : p 1 7) (_x17 : ¬ p 2 6) (_x26 : ¬ p 5 6) (_x12 : ¬ p 1 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5215 h t _x17 _x26 _x12 _x10 _x15 _x22 _x5 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : ¬ p 4 5 := fun t => c1254 h _x5 _x3 _x22 _x13 _x10 t
  have h3 : ¬ p 3 4 := fun t => c1240 h _x5 _x3 t _x10 _x13 h1
  have h4 : p 3 5 := Classical.byContradiction (fun t => c2113 h _x12 h0 t h2 _x15 _x17)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c2087 h h0 t _x17 _x26 h2 h3)
  exact c540 h _x3 _x2 h5 _x13 h1 h4
theorem c5217 (_x19 : p 3 4) (_x7 : p 0 7) (_x17 : ¬ p 2 6) (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x27 : p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 0 1 := fun t => c1192 h _x5 t _x10 _x19 _x22 _x27
  have h1 : ¬ p 1 5 := fun t => c1238 h _x7 _x3 _x19 _x10 t _x27
  exact c705 h _x4 h0 h1 _x26 _x17 _x15
theorem c5218 (_x17 : ¬ p 2 6) (_x26 : ¬ p 5 6) (_x12 : ¬ p 1 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 1 3 := fun t => c5215 h t _x17 _x26 _x12 _x10 _x15 _x22 _x5 _x3 _x2
  have h3 : ¬ p 1 7 := fun t => c5216 h t _x17 _x26 _x12 _x10 _x15 _x22 _x5 _x3 _x2
  have h4 : p 0 7 := Classical.byContradiction (fun t => c961 h t h1 _x15 _x17 _x12 h3)
  have h5 : ¬ p 3 4 := fun t => c5217 h t h4 _x17 _x26 _x10 _x15 _x22 _x5 h0 h1 _x3
  have h6 : p 2 5 := Classical.byContradiction (fun t => c2101 h _x12 h2 h5 _x15 t _x26)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c2103 h t h2 h5 _x15 _x17 _x26)
  have h8 : ¬ p 4 7 := fun t => c1258 h _x5 _x3 _x22 t _x10 h7
  have h9 : ¬ p 1 2 := fun t => c536 h _x3 _x2 t h7 h0 _x22
  have h10 : p 2 7 := Classical.byContradiction (fun t => c2311 h _x12 h2 h5 h8 t _x17)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c2313 h h3 h2 t _x17 _x15 h8)
  have h12 : p 0 6 := Classical.byContradiction (fun t => c969 h t h1 h8 h3 h9 _x17)
  exact c1872 h h12 _x5 h6 h10 _x22 h11
theorem c5219 (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x12 : ¬ p 1 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5218 h t _x26 _x12 _x10 _x15 _x22 _x5 _x3 _x2)
  have h2 : ¬ p 3 6 := fun t => c1836 h _x5 _x2 h1 t _x22 h0
  have h3 : ¬ p 4 5 := fun t => c1254 h _x5 _x3 _x22 _x13 _x10 t
  have h4 : ¬ p 1 3 := fun t => c5214 h _x13 t _x26 _x12 _x10 _x22 _x5 _x3 _x2
  have h5 : p 2 3 := Classical.byContradiction (fun t => c2089 h _x12 h4 t _x15 h3 _x26)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c2059 h h4 t _x15 h3 _x26 h2)
  exact c576 h _x5 _x3 h5 h6 _x13 h0
theorem c5220 (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x12 : ¬ p 1 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c5219 h t _x26 _x12 _x10 _x15 _x22 _x5 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5218 h t _x26 _x12 _x10 _x15 _x22 _x5 _x3 _x2)
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : ¬ p 4 7 := fun t => c1228 h _x5 _x3 _x9 _x10 t h2
  have h4 : p 2 5 := Classical.byContradiction (fun t => c2493 h h0 _x12 _x26 t _x15 h3)
  have h5 : ¬ p 0 6 := fun t => c1868 h t _x3 _x22 h2 h4 h1
  have h6 : ¬ p 4 5 := fun t => c84 h _x3 _x2 h4 t _x10 _x9
  have h7 : ¬ p 0 1 := fun t => c504 h _x2 t _x9 _x22 h2 h4
  exact c1457 h h5 h7 h0 h3 h6 _x26
theorem c5221 (_x19 : p 3 4) (_x26 : ¬ p 5 6) (_x12 : ¬ p 1 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5220 h t _x26 _x12 _x10 _x15 _x22 _x5 _x3 _x2
  have h1 : ¬ p 1 7 := fun t => c5219 h t _x26 _x12 _x10 _x15 _x22 _x5 _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c5218 h t _x26 _x12 _x10 _x15 _x22 _x5 _x3 _x2)
  have h4 : ¬ p 3 6 := fun t => c1836 h _x5 _x2 h3 t _x22 h2
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : ¬ p 0 1 := fun t => c1192 h _x5 t _x10 _x19 _x22 h2
  have h7 : p 2 5 := Classical.byContradiction (fun t => c717 h h5 h6 _x12 _x26 t _x15)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c1067 h h5 h6 h0 h4 _x26 t)
  have h9 : ¬ p 0 6 := fun t => c1868 h t _x3 _x22 h2 h7 h3
  have h10 : ¬ p 2 7 := fun t => c1670 h _x5 _x2 t _x22 _x19 h8
  exact c963 h h9 h5 _x15 h10 h1 _x12
theorem c5222 (_x26 : ¬ p 5 6) (_x12 : ¬ p 1 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c5218 h t _x26 _x12 _x10 _x15 _x22 _x5 _x3 _x2)
  have h3 : ¬ p 3 6 := fun t => c1836 h _x5 _x2 h2 t _x22 h0
  have h4 : ¬ p 1 7 := fun t => c5219 h t _x26 _x12 _x10 _x15 _x22 _x5 _x3 _x2
  have h5 : ¬ p 1 3 := fun t => c5220 h t _x26 _x12 _x10 _x15 _x22 _x5 _x3 _x2
  have h6 : ¬ p 3 4 := fun t => c5221 h t _x26 _x12 _x10 _x15 _x22 _x5 _x3 _x2
  have h7 : p 2 5 := Classical.byContradiction (fun t => c2101 h _x12 h5 h6 _x15 t _x26)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1345 h t h1 h6 h3 _x12 h4)
  have h9 : ¬ p 0 6 := fun t => c1868 h t _x3 _x22 h0 h7 h2
  have h10 : p 2 3 := Classical.byContradiction (fun t => c235 h h9 h1 _x15 t h5 _x12)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c233 h h9 h1 _x15 t h5 h3)
  have h12 : p 1 5 := Classical.byContradiction (fun t => c1149 h h9 h1 h6 h5 t _x26)
  exact c574 h h8 _x3 h10 h11 h12 h0
theorem c5223 (_x9 : p 1 3) (_x19 : ¬ p 3 4) (_x13 : p 1 7) (_x26 : p 5 6) (_x12 : ¬ p 1 6) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 1 2 := fun t => c532 h _x5 _x2 t _x9 _x22 h0
  have h3 : ¬ p 2 3 := fun t => c544 h _x5 _x2 t _x9 _x13 h0
  have h4 : ¬ p 0 6 := fun t => c1396 h t _x3 _x9 _x13 h0 _x26
  exact c239 h h4 h1 _x19 h3 h2 _x12
theorem c5224 (_x13 : p 1 7) (_x12 : ¬ p 1 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : p 5 6 := Classical.byContradiction (fun t => c5222 h t _x12 _x10 _x15 _x22 _x5 _x3 _x2)
  have h2 : ¬ p 2 6 := fun t => c1840 h _x3 _x2 t h1 h0 _x22
  have h3 : ¬ p 4 7 := fun t => c3393 h t h1 h0
  have h4 : ¬ p 4 5 := fun t => c1254 h _x5 _x3 _x22 _x13 _x10 t
  have h5 : ¬ p 3 4 := fun t => c1240 h _x5 _x3 t _x10 _x13 h0
  have h6 : ¬ p 1 3 := fun t => c5223 h t h5 _x13 h1 _x12 _x22 _x5 _x3 _x2
  have h7 : ¬ p 1 5 := fun t => c3592 h t h6 h1 h0
  have h8 : p 2 7 := Classical.byContradiction (fun t => c2311 h _x12 h6 h5 h3 t h2)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c2117 h h7 h6 t h2 _x15 h4)
  exact c1844 h _x5 _x2 h8 _x22 h9 h1
theorem c5225 (_x9 : p 1 3) (_x7 : p 0 7) (_x13 : ¬ p 1 7) (_x26 : p 5 6) (_x12 : ¬ p 1 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 2 6 := fun t => c1840 h _x3 _x2 t _x26 h0 _x22
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 h0
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 1 2 := fun t => c532 h _x5 _x2 t _x9 _x22 h0
  have h5 : ¬ p 4 5 := fun t => c1226 h _x7 _x3 _x9 _x10 t h0
  have h6 : p 0 6 := Classical.byContradiction (fun t => c969 h t h3 h2 _x13 h4 h1)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c2487 h _x13 _x12 h1 t h5 h2)
  have h8 : ¬ p 1 5 := fun t => c1438 h _x7 h6 _x26 t _x9 _x22
  have h9 : ¬ p 2 7 := fun t => c1864 h h6 _x3 _x22 t h7 _x26
  exact c2475 h _x12 h8 h5 h2 h9 h1
theorem c5226 (_x12 : ¬ p 1 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : p 5 6 := Classical.byContradiction (fun t => c5222 h t _x12 _x10 _x15 _x22 _x5 _x3 _x2)
  have h3 : ¬ p 4 7 := fun t => c3393 h t h2 h0
  have h4 : ¬ p 2 6 := fun t => c1840 h _x3 _x2 t h2 h0 _x22
  have h5 : ¬ p 1 7 := fun t => c5224 h t _x12 _x10 _x15 _x22 _x5 _x3 _x2
  have h6 : p 0 7 := Classical.byContradiction (fun t => c961 h t h1 _x15 h4 _x12 h5)
  have h7 : ¬ p 1 3 := fun t => c5225 h t h6 h5 h2 _x12 _x10 _x22 _x5 _x3 _x2
  have h8 : p 3 6 := Classical.byContradiction (fun t => c2313 h h5 h7 t h4 _x15 h3)
  have h9 : ¬ p 2 7 := fun t => c1848 h _x3 _x2 t h0 h2 h8
  have h10 : p 3 4 := Classical.byContradiction (fun t => c2311 h _x12 h7 t h3 h9 h4)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c923 h h1 t _x12 h4 h9 h3)
  exact c1192 h _x5 h11 _x10 h10 _x22 h0
theorem c5227 (_x9 : p 1 3) (_x19 : ¬ p 3 4) (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x12 : p 1 6) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 0 6 := fun t => c1428 h t _x5 h0 _x22 _x9 _x12
  have h3 : ¬ p 2 3 := fun t => c544 h _x5 _x2 t _x9 _x13 h0
  have h4 : ¬ p 2 5 := fun t => c556 h _x3 _x2 t h0 _x13 _x9
  exact c1605 h h2 h1 _x19 h3 h4 _x26
theorem c5228 (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c5226 h t _x10 _x15 _x22 _x5 _x3 _x2)
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : ¬ p 4 5 := fun t => c1254 h _x5 _x3 _x22 _x13 _x10 t
  have h3 : ¬ p 2 6 := fun t => c636 h _x3 _x2 t h0 _x13 _x22
  have h4 : ¬ p 3 4 := fun t => c1240 h _x5 _x3 t _x10 _x13 h1
  have h5 : ¬ p 1 3 := fun t => c5227 h t h4 _x13 _x26 h0 _x22 _x5 _x3 _x2
  have h6 : p 1 2 := Classical.byContradiction (fun t => c2087 h h5 t h3 _x26 h2 h4)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c2103 h t h5 h4 _x15 h3 _x26)
  exact c536 h _x3 _x2 h6 h7 h1 _x22
theorem c5229 (_x9 : p 1 3) (_x13 : ¬ p 1 7) (_x26 : ¬ p 5 6) (_x12 : p 1 6) (_x10 : p 1 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 4 7 := fun t => c1228 h _x5 _x3 _x9 _x10 t h0
  have h3 : ¬ p 0 6 := fun t => c1428 h t _x5 h0 _x22 _x9 _x12
  have h4 : ¬ p 1 2 := fun t => c532 h _x5 _x2 t _x9 _x22 h0
  have h5 : p 1 5 := Classical.byContradiction (fun t => c1479 h h3 h1 h2 _x13 t _x26)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c969 h h3 h1 h2 _x13 h4 t)
  have h7 : ¬ p 4 6 := fun t => c754 h _x5 _x2 h6 t _x10 h5
  have h8 : ¬ p 2 5 := fun t => c452 h _x5 _x3 _x9 _x12 h6 t
  exact c2429 h _x13 h4 h8 _x26 h7 h2
end A5.SixCert
