import A5Cert25
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c5230 (_x19 : p 3 4) (_x17 : ¬ p 2 6) (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c5226 h t _x10 _x15 _x22 _x5 _x3 _x2)
  have h1 : ¬ p 1 7 := fun t => c5228 h t _x26 _x10 _x15 _x22 _x5 _x3 _x2
  have h2 : ¬ p 1 3 := fun t => c5229 h t h1 _x26 h0 _x10 _x22 _x5 _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 0 1 := fun t => c1192 h _x5 t _x10 _x19 _x22 h3
  have h6 : ¬ p 0 7 := fun t => c5217 h _x19 t _x17 _x26 _x10 _x15 _x22 _x5 h3 h4 _x3
  have h7 : p 1 5 := Classical.byContradiction (fun t => c705 h h4 h5 t _x26 _x17 _x15)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c355 h h6 h4 _x15 t h2 h1)
  exact c66 h _x5 _x2 h8 _x19 _x10 h7
theorem c5231 (_x17 : ¬ p 2 6) (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c5226 h t _x10 _x15 _x22 _x5 _x3 _x2)
  have h1 : ¬ p 1 7 := fun t => c5228 h t _x26 _x10 _x15 _x22 _x5 _x3 _x2
  have h2 : ¬ p 1 3 := fun t => c5229 h t h1 _x26 h0 _x10 _x22 _x5 _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 3 4 := fun t => c5230 h t _x17 _x26 _x10 _x15 _x22 _x5 _x3 _x2
  have h6 : p 1 5 := Classical.byContradiction (fun t => c2103 h t h2 h5 _x15 _x17 _x26)
  have h7 : ¬ p 4 7 := fun t => c1258 h _x5 _x3 _x22 t _x10 h6
  have h8 : ¬ p 1 2 := fun t => c536 h _x3 _x2 t h6 h3 _x22
  have h9 : ¬ p 0 6 := fun t => c1412 h t _x3 _x22 h3 h6 h0
  exact c969 h h9 h4 h7 h1 h8 _x17
theorem c5232 (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c5226 h t _x10 _x15 _x22 _x5 _x3 _x2)
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : ¬ p 1 7 := fun t => c5228 h t _x26 _x10 _x15 _x22 _x5 _x3 _x2
  have h3 : ¬ p 1 3 := fun t => c5229 h t h2 _x26 h0 _x10 _x22 _x5 _x3 _x2
  have h4 : p 2 6 := Classical.byContradiction (fun t => c5231 h t _x26 _x10 _x15 _x22 _x5 _x3 _x2)
  have h5 : ¬ p 3 6 := fun t => c1836 h _x5 _x2 h4 t _x22 h1
  have h6 : ¬ p 4 5 := fun t => c750 h _x5 _x2 h4 h0 _x10 t
  have h7 : p 4 7 := Classical.byContradiction (fun t => c2509 h h2 h3 h5 _x26 h6 t)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c2059 h h3 t _x15 h6 _x26 h5)
  exact c844 h _x5 _x2 h8 _x10 h7 h1
theorem c5233 (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : p 1 6 := Classical.byContradiction (fun t => c5226 h t _x10 _x15 _x22 _x5 _x3 _x2)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c5232 h t _x10 _x15 _x22 _x5 _x3 _x2)
  have h4 : ¬ p 4 7 := fun t => c3393 h t h3 h0
  have h5 : ¬ p 2 6 := fun t => c1840 h _x3 _x2 t h3 h0 _x22
  have h6 : ¬ p 0 1 := fun t => c1384 h _x3 t h2 h3 h0 _x22
  have h7 : ¬ p 1 7 := fun t => c1410 h _x5 _x3 _x22 t h2 h3
  have h8 : p 0 6 := Classical.byContradiction (fun t => c933 h t h6 h7 h4 _x15 h5)
  have h9 : ¬ p 1 3 := fun t => c1428 h h8 _x5 h0 _x22 t h2
  have h10 : ¬ p 2 3 := fun t => c1828 h h8 _x2 t _x22 h0 h3
  have h11 : p 3 6 := Classical.byContradiction (fun t => c2313 h h7 h9 t h5 _x15 h4)
  have h12 : p 2 7 := Classical.byContradiction (fun t => c255 h h1 h6 h9 h10 t h4)
  exact c1848 h _x3 _x2 h12 h0 h3 h11
theorem c5234 (_x9 : p 1 3) (_x13 : p 1 7) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5233 h t _x15 _x22 _x5 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : ¬ p 1 2 := fun t => c532 h _x5 _x2 t _x9 _x22 h1
  have h4 : ¬ p 2 3 := fun t => c544 h _x5 _x2 t _x9 _x13 h1
  have h5 : ¬ p 2 5 := fun t => c556 h _x3 _x2 t h1 _x13 _x9
  have h6 : p 3 5 := Classical.byContradiction (fun t => c2125 h _x12 h0 _x15 h4 t _x26)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c717 h h2 t _x12 _x26 h5 _x15)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c2133 h _x12 h0 t h4 h5 _x26)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c757 h t h2 h0 h3 h5 _x26)
  have h10 : ¬ p 2 7 := fun t => c558 h _x5 _x2 t _x13 _x9 h6
  have h11 : ¬ p 4 7 := fun t => c1218 h _x5 h7 _x13 t h8 h6
  have h12 : ¬ p 3 6 := fun t => c1390 h h9 h7 _x13 h1 h6 t
  have h13 : ¬ p 4 5 := fun t => c1214 h _x5 h7 _x13 _x22 h8 t
  exact c2581 h h10 h4 h12 _x26 h13 h11
theorem c5235 (_x6 : ¬ p 0 6) (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x9 : ¬ p 1 3) (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x4 : ¬ p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c231 h _x6 _x4 _x10 _x9 t _x17)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c765 h _x6 _x4 _x15 _x8 t _x26)
  exact c548 h _x5 _x2 h0 _x22 _x13 h1
theorem c5236 (_x21 : p 3 6) (_x19 : p 3 4) (_x6 : p 0 6) (_x20 : p 3 5) (_x17 : ¬ p 2 6) (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x27 : p 5 7) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 5 := fun t => c1416 h _x6 _x5 t _x13 _x22 _x21
  have h1 : ¬ p 4 7 := fun t => c2028 h _x6 _x5 _x27 t _x19 _x21
  have h2 : ¬ p 2 7 := fun t => c1846 h _x6 _x2 t _x27 _x20 _x21
  exact c2465 h h0 _x10 h1 h2 _x17 _x26
theorem c5237 (_x21 : ¬ p 3 6) (_x17 : ¬ p 2 6) (_x9 : ¬ p 1 3) (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x4 : ¬ p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c2115 h _x10 _x9 t _x26 _x17 _x15)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2123 h _x10 _x9 _x21 _x26 t _x15)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c141 h _x4 t _x9 _x21 _x17 _x15)
  exact c524 h _x2 h2 _x13 _x22 h0 h1
theorem c5238 (_x17 : ¬ p 2 6) (_x9 : ¬ p 1 3) (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5233 h t _x15 _x22 _x5 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 3 5 := Classical.byContradiction (fun t => c2115 h h0 _x9 t _x26 _x17 _x15)
  have h4 : ¬ p 1 2 := fun t => c540 h _x3 _x2 t _x13 h1 h3
  have h5 : p 0 6 := Classical.byContradiction (fun t => c5235 h t h4 _x17 _x9 _x13 _x26 h0 _x15 _x22 _x5 h2 _x2)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c5237 h t _x17 _x9 _x13 _x26 h0 _x15 _x22 h2 _x2)
  have h7 : ¬ p 1 5 := fun t => c1416 h h5 _x5 t _x13 _x22 h6
  have h8 : ¬ p 3 4 := fun t => c5236 h h6 t h5 h3 _x17 _x13 _x26 h0 _x22 _x5 h1 _x2
  exact c2103 h h7 _x9 h8 _x15 _x17 _x26
theorem c5239 (_x13 : p 1 7) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5233 h t _x15 _x22 _x5 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : ¬ p 1 3 := fun t => c5234 h t _x13 _x12 _x26 _x15 _x22 _x5 _x3 _x2
  have h4 : p 2 6 := Classical.byContradiction (fun t => c5238 h t h3 _x13 _x26 _x15 _x22 _x5 _x3 _x2)
  have h5 : ¬ p 3 6 := fun t => c1836 h _x5 _x2 h4 t _x22 h1
  have h6 : ¬ p 0 6 := fun t => c3804 h h4 _x26 h0 h1 _x15 _x22 h3 t _x5 _x3 _x2
  have h7 : p 2 5 := Classical.byContradiction (fun t => c2123 h h0 h3 h5 _x26 t _x15)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c233 h h6 h2 _x15 t h3 h5)
  exact c586 h _x5 _x3 _x22 _x13 h8 h7
theorem c5240 (_x6 : ¬ p 0 6) (_x8 : ¬ p 1 2) (_x9 : p 1 3) (_x13 : ¬ p 1 7) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x4 : ¬ p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c963 h _x6 _x4 _x15 t _x13 _x12)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c765 h _x6 _x4 _x15 _x8 t _x26)
  exact c562 h _x5 _x2 h0 _x22 _x9 h1
theorem c5241 (_x21 : p 3 6) (_x19 : p 3 4) (_x6 : p 0 6) (_x13 : ¬ p 1 7) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x27 : p 5 7) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 5 := fun t => c1832 h _x6 _x2 t _x27 _x22 _x21
  have h1 : ¬ p 4 7 := fun t => c2028 h _x6 _x5 _x27 t _x19 _x21
  exact c2493 h _x13 _x12 _x26 h0 _x15 h1
theorem c5242 (_x11 : ¬ p 1 5) (_x19 : p 3 4) (_x17 : ¬ p 2 6) (_x6 : p 0 6) (_x13 : ¬ p 1 7) (_x26 : ¬ p 5 6) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x27 : p 5 7) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 7 := fun t => c3718 h t _x15 _x27 _x11 _x26 _x10 _x19 _x6 _x5 _x2
  exact c2477 h _x13 _x11 _x26 _x17 _x15 h0
theorem c5243 (_x19 : p 3 4) (_x7 : p 0 7) (_x17 : ¬ p 2 6) (_x6 : p 0 6) (_x9 : p 1 3) (_x13 : ¬ p 1 7) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x27 : p 5 7) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c5241 h t _x19 _x6 _x13 _x12 _x26 _x15 _x22 _x5 _x27 _x2
  have h1 : p 1 5 := Classical.byContradiction (fun t => c5242 h t _x19 _x17 _x6 _x13 _x26 _x10 _x15 _x5 _x27 _x2)
  have h2 : ¬ p 2 7 := fun t => c562 h _x5 _x2 t _x22 _x9 h1
  have h3 : ¬ p 4 7 := fun t => c1286 h _x7 _x5 h1 _x9 _x19 t
  have h4 : ¬ p 2 3 := fun t => c542 h _x7 _x2 t _x9 h1 _x27
  exact c2337 h _x12 _x10 h3 h2 h4 h0
theorem c5244 (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 1 2 := fun t => c532 h _x5 _x2 t _x9 _x22 h0
  have h2 : ¬ p 1 4 := fun t => c5233 h t _x15 _x22 _x5 _x3 _x2
  have h3 : ¬ p 1 7 := fun t => c5239 h t _x12 _x26 _x15 _x22 _x5 _x3 _x2
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 0 6 := Classical.byContradiction (fun t => c5240 h t h1 _x9 h3 _x12 _x26 _x15 _x22 _x5 h4 _x2)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c961 h t h4 _x15 _x17 _x12 h3)
  have h7 : ¬ p 3 4 := fun t => c5243 h t h6 _x17 h5 _x9 h3 _x12 _x26 h2 _x15 _x22 _x5 h0 _x2
  have h8 : p 3 5 := Classical.byContradiction (fun t => c2085 h h2 h1 _x17 _x26 t h7)
  have h9 : ¬ p 2 5 := fun t => c1832 h h5 _x2 t h0 _x22 _x21
  have h10 : ¬ p 1 5 := fun t => c1434 h h6 h5 _x21 _x9 t h0
  have h11 : ¬ p 2 7 := fun t => c1846 h h5 _x2 t h0 h8 _x21
  have h12 : p 4 7 := Classical.byContradiction (fun t => c2493 h h3 _x12 _x26 h9 _x15 t)
  have h13 : p 4 6 := Classical.byContradiction (fun t => c2479 h h3 h10 _x26 t _x15 h11)
  exact c1980 h _x5 _x3 _x21 h13 h12 h0
theorem c5245 (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : ¬ p 1 7 := fun t => c5239 h t _x12 _x26 _x15 _x22 _x5 _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : ¬ p 1 2 := fun t => c532 h _x5 _x2 t _x9 _x22 h2
  have h4 : p 0 6 := Classical.byContradiction (fun t => c5240 h t h3 _x9 h1 _x12 _x26 _x15 _x22 _x5 h0 _x2)
  have h5 : ¬ p 1 4 := fun t => c5233 h t _x15 _x22 _x5 _x3 _x2
  have h6 : p 0 7 := Classical.byContradiction (fun t => c961 h t h0 _x15 _x17 _x12 h1)
  have h7 : ¬ p 3 4 := fun t => c5243 h t h6 _x17 h4 _x9 h1 _x12 _x26 h5 _x15 _x22 _x5 h2 _x2
  have h8 : ¬ p 3 6 := fun t => c5244 h t _x17 _x9 _x12 _x26 _x15 _x22 _x5 _x3 _x2
  have h9 : p 2 7 := Classical.byContradiction (fun t => c2347 h h1 _x12 h8 h7 _x15 t)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c2055 h t h3 _x15 h7 h8 _x26)
  exact c562 h _x5 _x2 h9 _x22 _x9 h10
theorem c5246 (_x9 : p 1 3) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c5239 h t _x12 _x26 _x15 _x22 _x5 _x3 _x2
  have h1 : ¬ p 1 4 := fun t => c5233 h t _x15 _x22 _x5 _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 1 2 := fun t => c532 h _x5 _x2 t _x9 _x22 h2
  have h5 : p 0 6 := Classical.byContradiction (fun t => c5240 h t h4 _x9 h0 _x12 _x26 _x15 _x22 _x5 h3 _x2)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c5245 h t _x9 _x12 _x26 _x15 _x22 _x5 _x3 _x2)
  have h7 : ¬ p 2 5 := fun t => c1868 h h5 _x3 _x22 h2 t h6
  have h8 : p 3 4 := Classical.byContradiction (fun t => c3949 h h6 h2 t _x15 _x22 h1 _x26 h5 _x5 _x3 _x2)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c2493 h h0 _x12 _x26 h7 _x15 t)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c717 h h3 t _x12 _x26 h7 _x15)
  exact c1180 h _x5 h10 _x9 h8 h9 h2
theorem c5247 (_x8 : ¬ p 1 2) (_x18 : p 2 7) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x9 : ¬ p 1 3) (_x13 : ¬ p 1 7) (_x26 : ¬ p 5 6) (_x10 : ¬ p 1 4) (_x5 : p 0 5) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c237 h _x6 _x4 t _x9 _x8 _x17)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c757 h _x6 _x4 _x10 _x8 t _x26)
  have h2 : p 4 7 := Classical.byContradiction (fun t => c969 h _x6 _x4 t _x13 _x8 _x17)
  exact c1700 h _x5 _x3 h0 h2 _x18 h1
theorem c5248 (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5246 h t _x12 _x26 _x15 _x22 _x5 _x3 _x2
  have h1 : ¬ p 1 7 := fun t => c5239 h t _x12 _x26 _x15 _x22 _x5 _x3 _x2
  have h2 : ¬ p 1 4 := fun t => c5233 h t _x15 _x22 _x5 _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 2 7 := Classical.byContradiction (fun t => c963 h _x6 h4 _x15 t h1 _x12)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c231 h _x6 h4 h2 h0 t _x17)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c5247 h t h5 _x6 _x17 h0 h1 _x26 h2 _x5 h4 _x3)
  have h8 : ¬ p 1 5 := fun t => c536 h _x3 _x2 h7 t h3 _x22
  have h9 : ¬ p 0 1 := fun t => c484 h _x5 t h7 h6 _x22 h3
  exact c705 h h4 h9 h8 _x26 _x17 _x15
theorem c5249 (_x19 : p 3 4) (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c5248 h t _x17 _x12 _x26 _x15 _x22 _x5 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c5246 h t _x12 _x26 _x15 _x22 _x5 _x3 _x2
  have h2 : ¬ p 1 4 := fun t => c5233 h t _x15 _x22 _x5 _x3 _x2
  have h3 : p 3 5 := Classical.byContradiction (fun t => c2115 h h2 h1 t _x26 _x17 _x15)
  have h4 : ¬ p 1 7 := fun t => c5239 h t _x12 _x26 _x15 _x22 _x5 _x3 _x2
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : p 0 7 := Classical.byContradiction (fun t => c961 h t h5 _x15 _x17 _x12 h4)
  have h7 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h8 : ¬ p 3 6 := fun t => c5241 h t _x19 h0 h4 _x12 _x26 _x15 _x22 _x5 h7 _x2
  have h9 : p 1 5 := Classical.byContradiction (fun t => c5242 h t _x19 _x17 h0 h4 _x26 h2 _x15 _x5 h7 _x2)
  have h10 : p 4 7 := Classical.byContradiction (fun t => c2313 h h4 h1 h8 _x17 _x15 t)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c141 h h5 t h1 h8 _x17 _x15)
  exact c1202 h h6 h11 h9 h3 _x19 h10
theorem c5250 (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5246 h t _x12 _x26 _x15 _x22 _x5 _x3 _x2
  have h1 : ¬ p 1 7 := fun t => c5239 h t _x12 _x26 _x15 _x22 _x5 _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : p 0 6 := Classical.byContradiction (fun t => c5248 h t _x17 _x12 _x26 _x15 _x22 _x5 _x3 _x2)
  have h5 : ¬ p 3 4 := fun t => c5249 h t _x17 _x12 _x26 _x15 _x22 _x5 _x3 _x2
  have h6 : p 1 5 := Classical.byContradiction (fun t => c2103 h t h0 h5 _x15 _x17 _x26)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c2101 h _x12 h0 h5 _x15 t _x26)
  have h8 : ¬ p 3 6 := fun t => c1832 h h4 _x2 h7 h2 _x22 t
  have h9 : p 4 7 := Classical.byContradiction (fun t => c2313 h h1 h0 h8 _x17 _x15 t)
  have h10 : ¬ p 1 2 := fun t => c536 h _x3 _x2 t h6 h2 _x22
  have h11 : p 0 1 := Classical.byContradiction (fun t => c141 h h3 t h0 h8 _x17 _x15)
  have h12 : p 2 7 := Classical.byContradiction (fun t => c2347 h h1 _x12 h8 h5 _x15 t)
  have h13 : p 4 5 := Classical.byContradiction (fun t => c2059 h h0 h10 _x15 t _x26 h8)
  exact c824 h _x2 h11 h6 h13 h9 h12
theorem c5251 (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5233 h t _x15 _x22 _x5 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : ¬ p 1 7 := fun t => c5239 h t _x12 _x26 _x15 _x22 _x5 _x3 _x2
  have h4 : ¬ p 1 3 := fun t => c5246 h t _x12 _x26 _x15 _x22 _x5 _x3 _x2
  have h5 : p 2 6 := Classical.byContradiction (fun t => c5250 h t _x12 _x26 _x15 _x22 _x5 _x3 _x2)
  have h6 : ¬ p 3 6 := fun t => c1836 h _x5 _x2 h5 t _x22 h1
  have h7 : ¬ p 0 6 := fun t => c3804 h h5 _x26 h0 h1 _x15 _x22 h4 t _x5 _x3 _x2
  have h8 : p 2 5 := Classical.byContradiction (fun t => c2123 h h0 h4 h6 _x26 t _x15)
  have h9 : p 4 7 := Classical.byContradiction (fun t => c1353 h h7 h2 t h3 h4 h6)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c233 h h7 h2 _x15 t h4 h6)
  have h11 : ¬ p 3 4 := fun t => c1668 h _x3 _x2 h8 h1 h9 t
  have h12 : ¬ p 1 5 := fun t => c536 h _x3 _x2 h10 t h1 _x22
  exact c1149 h h7 h2 h11 h4 h12 _x26
theorem c5252 (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c5251 h t _x26 _x15 _x22 _x5 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c5233 h t _x15 _x22 _x5 _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 2 6 := fun t => c636 h _x3 _x2 t h0 _x13 _x22
  have h5 : p 1 3 := Classical.byContradiction (fun t => c5238 h h4 t _x13 _x26 _x15 _x22 _x5 _x3 _x2)
  have h6 : ¬ p 0 6 := fun t => c1428 h t _x5 h2 _x22 h5 h0
  have h7 : ¬ p 1 2 := fun t => c532 h _x5 _x2 t h5 _x22 h2
  have h8 : ¬ p 2 5 := fun t => c556 h _x3 _x2 t h2 _x13 h5
  exact c757 h h6 h3 h1 h7 h8 _x26
theorem c5253 (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c5252 h t _x26 _x15 _x22 _x5 _x3 _x2
  have h1 : p 1 6 := Classical.byContradiction (fun t => c5251 h t _x26 _x15 _x22 _x5 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c5233 h t _x15 _x22 _x5 _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 0 6 := fun t => c1428 h t _x5 h3 _x22 _x9 h1
  have h6 : ¬ p 1 2 := fun t => c532 h _x5 _x2 t _x9 _x22 h3
  have h7 : p 1 5 := Classical.byContradiction (fun t => c765 h h5 h4 _x15 h6 t _x26)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c757 h h5 h4 h2 h6 t _x26)
  have h9 : ¬ p 2 7 := fun t => c562 h _x5 _x2 t _x22 _x9 h7
  have h10 : ¬ p 2 6 := fun t => c452 h _x5 _x3 _x9 h1 t h8
  exact c959 h h5 h4 h2 h0 h9 h10
theorem c5254 (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x26 : ¬ p 5 6) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5253 h t _x26 _x15 _x22 _x5 _x3 _x2
  have h1 : ¬ p 1 7 := fun t => c5252 h t _x26 _x15 _x22 _x5 _x3 _x2
  have h2 : ¬ p 1 4 := fun t => c5233 h t _x15 _x22 _x5 _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 2 3 := Classical.byContradiction (fun t => c231 h _x6 h4 h2 h0 t _x17)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c959 h _x6 h4 h2 h1 t _x17)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c5247 h t h6 _x6 _x17 h0 h1 _x26 h2 _x5 h4 _x3)
  have h8 : ¬ p 1 5 := fun t => c536 h _x3 _x2 h7 t h3 _x22
  have h9 : ¬ p 0 1 := fun t => c484 h _x5 t h7 h5 _x22 h3
  exact c705 h h4 h9 h8 _x26 _x17 _x15
theorem c5255 (_x17 : ¬ p 2 6) (_x26 : ¬ p 5 6) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5253 h t _x26 _x15 _x22 _x5 _x3 _x2
  have h1 : ¬ p 1 7 := fun t => c5252 h t _x26 _x15 _x22 _x5 _x3 _x2
  have h2 : p 1 6 := Classical.byContradiction (fun t => c5251 h t _x26 _x15 _x22 _x5 _x3 _x2)
  have h3 : ¬ p 1 4 := fun t => c5233 h t _x15 _x22 _x5 _x3 _x2
  have h4 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c5254 h t _x17 _x26 _x15 _x22 _x5 _x3 _x2)
  have h6 : ¬ p 1 5 := fun t => c1412 h h5 _x3 _x22 h4 t h2
  have h7 : p 3 4 := Classical.byContradiction (fun t => c2103 h h6 h0 t _x15 _x17 _x26)
  exact c5242 h h6 h7 _x17 h5 h1 _x26 h3 _x15 _x5 h4 _x2
theorem c5256 (_x26 : ¬ p 5 6) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5233 h t _x15 _x22 _x5 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 1 6 := Classical.byContradiction (fun t => c5251 h t _x26 _x15 _x22 _x5 _x3 _x2)
  have h4 : ¬ p 1 7 := fun t => c5252 h t _x26 _x15 _x22 _x5 _x3 _x2
  have h5 : ¬ p 1 3 := fun t => c5253 h t _x26 _x15 _x22 _x5 _x3 _x2
  have h6 : p 2 6 := Classical.byContradiction (fun t => c5255 h t _x26 _x15 _x22 _x5 _x3 _x2)
  have h7 : ¬ p 3 6 := fun t => c1836 h _x5 _x2 h6 t _x22 h1
  have h8 : ¬ p 0 6 := fun t => c3804 h h6 _x26 h0 h1 _x15 _x22 h5 t _x5 _x3 _x2
  have h9 : p 2 5 := Classical.byContradiction (fun t => c2123 h h0 h5 h7 _x26 t _x15)
  have h10 : p 4 7 := Classical.byContradiction (fun t => c1353 h h8 h2 t h4 h5 h7)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c1141 h h8 h2 h0 h5 t _x26)
  have h12 : ¬ p 0 1 := fun t => c400 h _x3 t h3 h6 h9 h11
  have h13 : ¬ p 4 5 := fun t => c1664 h _x3 _x2 h9 t h10 _x22
  exact c1067 h h2 h12 h5 h7 _x26 h13
theorem c5257 (_x9 : p 1 3) (_x13 : p 1 7) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c5256 h t _x15 _x22 _x5 _x3 _x2)
  have h1 : ¬ p 1 6 := fun t => c1410 h _x5 _x3 _x22 _x13 t h0
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : ¬ p 2 6 := fun t => c1840 h _x3 _x2 t h0 h2 _x22
  have h4 : ¬ p 4 7 := fun t => c3393 h t h0 h2
  have h5 : ¬ p 1 4 := fun t => c5233 h t _x15 _x22 _x5 _x3 _x2
  have h6 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h7 : ¬ p 1 2 := fun t => c532 h _x5 _x2 t _x9 _x22 h2
  have h8 : ¬ p 2 5 := fun t => c556 h _x3 _x2 t h2 _x13 _x9
  have h9 : ¬ p 0 6 := fun t => c1396 h t _x3 _x9 _x13 h2 h0
  have h10 : p 3 4 := Classical.byContradiction (fun t => c5223 h _x9 t _x13 h0 h1 _x22 _x5 _x3 _x2)
  have h11 : p 4 5 := Classical.byContradiction (fun t => c775 h h9 h6 t h8 h7 h1)
  have h12 : p 0 7 := Classical.byContradiction (fun t => c977 h t h9 h3 h7 h5 h4)
  exact c1296 h h12 _x5 h11 h10 _x9 _x13
theorem c5258 (_x6 : ¬ p 0 6) (_x9 : ¬ p 1 3) (_x12 : ¬ p 1 6) (_x13 : p 1 7) (_x17 : ¬ p 2 6) (_x26 : p 5 6) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 h0
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 2 3 := Classical.byContradiction (fun t => c231 h _x6 h2 _x10 _x9 t _x17)
  have h4 : ¬ p 1 2 := fun t => c576 h _x5 _x3 h3 t _x13 h0
  have h5 : p 3 6 := Classical.byContradiction (fun t => c233 h _x6 h2 _x15 h4 _x9 t)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c971 h _x6 h2 h1 t h4 _x12)
  exact c1848 h _x3 _x2 h6 h0 _x26 h5
theorem c5259 (_x24 : ¬ p 4 6) (_x14 : ¬ p 2 3) (_x6 : p 0 6) (_x11 : ¬ p 1 5) (_x9 : ¬ p 1 3) (_x13 : p 1 7) (_x17 : ¬ p 2 6) (_x26 : p 5 6) (_x10 : ¬ p 1 4) (_x22 : p 3 7) (_x4 : ¬ p 0 4) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c2145 h _x11 _x10 _x24 _x17 _x14 t)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c135 h _x4 t _x9 _x14 _x17 _x24)
  exact c1386 h _x6 h1 _x13 _x22 h0 _x26
theorem c5260 (_x13 : p 1 7) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : p 5 6 := Classical.byContradiction (fun t => c5256 h t _x15 _x22 _x5 _x3 _x2)
  have h2 : ¬ p 2 6 := fun t => c1840 h _x3 _x2 t h1 h0 _x22
  have h3 : ¬ p 1 4 := fun t => c5233 h t _x15 _x22 _x5 _x3 _x2
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 1 6 := fun t => c1410 h _x5 _x3 _x22 _x13 t h1
  have h6 : ¬ p 1 3 := fun t => c5257 h t _x13 _x15 _x22 _x5 _x3 _x2
  have h7 : ¬ p 1 5 := fun t => c3592 h t h6 h1 h0
  have h8 : p 0 6 := Classical.byContradiction (fun t => c5258 h t h6 h5 _x13 h2 h1 h3 _x15 _x5 _x3 _x2)
  have h9 : ¬ p 2 3 := fun t => c1828 h h8 _x2 t _x22 h0 h1
  have h10 : p 4 6 := Classical.byContradiction (fun t => c5259 h t h9 h8 h7 h6 _x13 h2 h1 h3 _x22 h4)
  have h11 : ¬ p 4 5 := fun t => c1990 h h8 _x3 _x22 h0 t h10
  have h12 : ¬ p 3 4 := fun t => c2026 h h8 _x5 h0 _x22 t h10
  exact c2159 h h5 h7 h11 h12 h9 h2
theorem c5261 (_x9 : p 1 3) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c5260 h t _x15 _x22 _x5 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c5256 h t _x15 _x22 _x5 _x3 _x2)
  have h3 : ¬ p 2 6 := fun t => c1840 h _x3 _x2 t h2 h1 _x22
  have h4 : ¬ p 4 7 := fun t => c3393 h t h2 h1
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : ¬ p 1 2 := fun t => c532 h _x5 _x2 t _x9 _x22 h1
  have h7 : p 0 6 := Classical.byContradiction (fun t => c969 h t h5 h4 h0 h6 h3)
  have h8 : ¬ p 1 6 := fun t => c1428 h h7 _x5 h1 _x22 _x9 t
  have h9 : ¬ p 2 3 := fun t => c1828 h h7 _x2 t _x22 h1 h2
  have h10 : ¬ p 0 1 := fun t => c1372 h h7 t _x9 _x22 h1 h2
  have h11 : p 3 6 := Classical.byContradiction (fun t => c2345 h h0 h8 t h9 _x15 h4)
  have h12 : p 2 7 := Classical.byContradiction (fun t => c923 h h5 h10 h8 h3 t h4)
  exact c1848 h _x3 _x2 h12 h1 h2 h11
theorem c5262 (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 1 4 := fun t => c5233 h t _x15 _x22 _x5 _x3 _x2
  have h3 : p 5 6 := Classical.byContradiction (fun t => c5256 h t _x15 _x22 _x5 _x3 _x2)
  have h4 : ¬ p 4 7 := fun t => c3393 h t h3 h0
  have h5 : ¬ p 2 6 := fun t => c1840 h _x3 _x2 t h3 h0 _x22
  have h6 : ¬ p 1 7 := fun t => c5260 h t _x15 _x22 _x5 _x3 _x2
  have h7 : ¬ p 1 3 := fun t => c5261 h t _x15 _x22 _x5 _x3 _x2
  have h8 : ¬ p 1 5 := fun t => c3592 h t h7 h3 h0
  have h9 : p 3 6 := Classical.byContradiction (fun t => c2313 h h6 h7 t h5 _x15 h4)
  have h10 : ¬ p 2 7 := fun t => c1848 h _x3 _x2 t h0 h3 h9
  have h11 : p 0 6 := Classical.byContradiction (fun t => c959 h t h1 h2 h6 h10 h5)
  have h12 : ¬ p 2 3 := fun t => c1828 h h11 _x2 t _x22 h0 h3
  have h13 : p 4 6 := Classical.byContradiction (fun t => c2305 h h6 h7 h12 h5 t h4)
  have h14 : p 4 5 := Classical.byContradiction (fun t => c2217 h h8 h7 h12 h10 h4 t)
  exact c1990 h h11 _x3 _x22 h0 h14 h13
theorem c5263 (_x9 : p 1 3) (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5262 h t _x22 _x5 _x3 _x2)
  have h2 : ¬ p 3 4 := fun t => c1648 h _x5 _x2 h1 t _x22 h0
  have h3 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h1 t h0 _x22
  have h4 : ¬ p 1 2 := fun t => c532 h _x5 _x2 t _x9 _x22 h0
  have h5 : ¬ p 2 3 := fun t => c544 h _x5 _x2 t _x9 _x13 h0
  have h6 : ¬ p 1 6 := fun t => c5227 h _x9 h2 _x13 _x26 t _x22 _x5 _x3 _x2
  exact c2041 h h6 h4 h5 h2 h3 _x26
theorem c5264 (_x17 : ¬ p 2 6) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x19 : ¬ p 3 4) (_x23 : ¬ p 4 5) (_x5 : p 0 5) (_x27 : p 5 7) (_x3 : p 0 3) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2099 h _x10 _x9 t _x17 _x26 _x23)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c2087 h _x9 t _x17 _x26 _x23 _x19)
  exact c576 h _x5 _x3 h0 h1 _x13 _x27
theorem c5265 (_x6 : ¬ p 0 6) (_x12 : ¬ p 1 6) (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5262 h t _x22 _x5 _x3 _x2)
  have h2 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h1 t h0 _x22
  have h3 : ¬ p 1 3 := fun t => c5263 h t _x13 _x26 _x22 _x5 _x3 _x2
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 3 4 := fun t => c1648 h _x5 _x2 h1 t _x22 h0
  have h6 : ¬ p 1 4 := fun t => c856 h _x5 _x2 h1 t _x13 h0
  have h7 : p 2 6 := Classical.byContradiction (fun t => c5264 h t h3 h6 _x13 _x26 h5 h2 _x5 h0 _x3)
  have h8 : ¬ p 3 6 := fun t => c1836 h _x5 _x2 h7 t _x22 h0
  have h9 : p 0 1 := Classical.byContradiction (fun t => c1067 h h4 t h3 h8 _x26 h2)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c1141 h _x6 h4 h6 h3 t _x26)
  have h11 : p 1 5 := Classical.byContradiction (fun t => c1149 h _x6 h4 h5 h3 t _x26)
  have h12 : ¬ p 4 7 := fun t => c1654 h _x5 _x2 h1 t _x22 h10
  have h13 : ¬ p 2 5 := fun t => c524 h _x2 h9 _x13 _x22 h10 t
  have h14 : ¬ p 2 7 := fun t => c560 h _x3 _x2 t _x13 h11 h10
  exact c2463 h _x12 h6 h12 h14 h13 _x26
theorem c5266 (_x6 : p 0 6) (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5262 h t _x22 _x5 _x3 _x2)
  have h2 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h1 t h0 _x22
  have h3 : ¬ p 3 4 := fun t => c1648 h _x5 _x2 h1 t _x22 h0
  have h4 : ¬ p 1 4 := fun t => c856 h _x5 _x2 h1 t _x13 h0
  have h5 : ¬ p 1 3 := fun t => c5263 h t _x13 _x26 _x22 _x5 _x3 _x2
  have h6 : p 2 6 := Classical.byContradiction (fun t => c5264 h t h5 h4 _x13 _x26 h3 h2 _x5 h0 _x3)
  have h7 : ¬ p 2 5 := fun t => c1868 h _x6 _x3 _x22 h0 t h6
  have h8 : ¬ p 2 3 := fun t => c1884 h _x6 _x5 h0 _x22 t h6
  exact c3821 h h4 _x26 h8 h7 h0 h1 _x22 h3 h5 _x6 _x3 _x2
theorem c5267 (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5262 h t _x22 _x5 _x3 _x2)
  have h2 : ¬ p 3 4 := fun t => c1648 h _x5 _x2 h1 t _x22 h0
  have h3 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h1 t h0 _x22
  have h4 : ¬ p 1 4 := fun t => c856 h _x5 _x2 h1 t _x13 h0
  have h5 : ¬ p 1 3 := fun t => c5263 h t _x13 _x26 _x22 _x5 _x3 _x2
  have h6 : p 2 6 := Classical.byContradiction (fun t => c5264 h t h5 h4 _x13 _x26 h2 h3 _x5 h0 _x3)
  have h7 : ¬ p 0 6 := fun t => c5266 h t _x13 _x26 _x22 _x5 _x3 _x2
  have h8 : ¬ p 1 6 := fun t => c1020 h _x5 _x2 h6 t _x13 h0
  exact c5265 h h7 h8 _x13 _x26 _x22 _x5 _x3 _x2
theorem c5268 (_x12 : ¬ p 1 6) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 1 2 := fun t => c532 h _x5 _x2 t _x9 _x22 h0
  have h2 : ¬ p 1 7 := fun t => c5267 h t _x26 _x22 _x5 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c5262 h t _x22 _x5 _x3 _x2)
  have h4 : ¬ p 3 4 := fun t => c1648 h _x5 _x2 h3 t _x22 h0
  have h5 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h3 t h0 _x22
  have h6 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1469 h t h6 h5 _x26 _x12 h2)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c2041 h _x12 h1 t h4 h5 _x26)
  have h9 : ¬ p 4 7 := fun t => c1684 h _x5 _x3 h8 h3 t h0
  have h10 : ¬ p 1 5 := fun t => c542 h h7 _x2 h8 _x9 t h0
  have h11 : p 3 5 := Classical.byContradiction (fun t => c2565 h h2 _x12 _x26 t h4 h9)
  have h12 : p 2 6 := Classical.byContradiction (fun t => c2437 h h2 h1 t _x26 h5 h9)
  have h13 : p 2 7 := Classical.byContradiction (fun t => c2441 h _x12 h1 t h9 h5 _x26)
  have h14 : p 0 6 := Classical.byContradiction (fun t => c1479 h t h6 h9 h2 h10 _x26)
  exact c1876 h h14 _x5 h11 _x22 h13 h12
theorem c5269 (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c5267 h t _x26 _x22 _x5 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c5262 h t _x22 _x5 _x3 _x2)
  have h3 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h2 t h1 _x22
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 1 2 := fun t => c532 h _x5 _x2 t _x9 _x22 h1
  have h6 : p 1 6 := Classical.byContradiction (fun t => c5268 h t _x9 _x26 _x22 _x5 _x3 _x2)
  have h7 : ¬ p 0 6 := fun t => c1428 h t _x5 h1 _x22 _x9 h6
  have h8 : ¬ p 1 4 := fun t => c5229 h _x9 h0 _x26 h6 t _x22 _x5 _x3 _x2
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1511 h t h7 _x26 h3 h8 h0)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c757 h h7 h4 h8 h5 t _x26)
  have h11 : ¬ p 2 6 := fun t => c634 h h9 _x2 t h6 _x9 _x22
  have h12 : ¬ p 0 1 := fun t => c504 h _x2 t _x9 _x22 h1 h10
  exact c683 h h4 h12 h5 h11 _x26 h3
theorem c5270 (_x17 : ¬ p 2 6) (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5262 h t _x22 _x5 _x3 _x2)
  have h2 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h1 t h0 _x22
  have h3 : ¬ p 1 7 := fun t => c5267 h t _x26 _x22 _x5 _x3 _x2
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1469 h t h4 h2 _x26 _x12 h3)
  have h6 : ¬ p 1 3 := fun t => c5269 h t _x26 _x22 _x5 _x3 _x2
  have h7 : ¬ p 3 4 := fun t => c1648 h _x5 _x2 h1 t _x22 h0
  have h8 : p 1 2 := Classical.byContradiction (fun t => c2087 h h6 t _x17 _x26 h2 h7)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c2105 h _x12 h6 h7 h2 t _x17)
  have h10 : ¬ p 1 5 := fun t => c536 h _x3 _x2 h8 t h0 _x22
  have h11 : ¬ p 4 7 := fun t => c1714 h _x5 _x3 _x22 t h1 h9
  have h12 : p 3 6 := Classical.byContradiction (fun t => c2549 h h3 h10 _x26 t h7 h11)
  have h13 : p 0 6 := Classical.byContradiction (fun t => c1149 h t h4 h7 h6 h10 _x26)
  have h14 : p 2 7 := Classical.byContradiction (fun t => c2475 h _x12 h10 h2 h11 t _x17)
  have h15 : p 3 5 := Classical.byContradiction (fun t => c2565 h h3 _x12 _x26 t h7 h11)
  exact c1892 h h5 h13 h12 h15 h9 h14
theorem c5271 (_x12 : ¬ p 1 6) (_x26 : ¬ p 5 6) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5269 h t _x26 _x22 _x5 _x3 _x2
  have h1 : ¬ p 1 7 := fun t => c5267 h t _x26 _x22 _x5 _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c5262 h t _x22 _x5 _x3 _x2)
  have h4 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h3 t h2 _x22
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : p 2 6 := Classical.byContradiction (fun t => c5270 h t _x12 _x26 _x22 _x5 _x3 _x2)
  have h7 : ¬ p 3 6 := fun t => c1836 h _x5 _x2 h6 t _x22 h2
  have h8 : p 4 7 := Classical.byContradiction (fun t => c2509 h h1 h0 h7 _x26 h4 t)
  have h9 : ¬ p 3 5 := fun t => c1656 h _x3 _x2 h3 h8 h2 t
  have h10 : ¬ p 0 6 := fun t => c1956 h t _x5 h2 h8 h3 h6
  exact c1159 h h10 h5 h4 h9 h0 _x12
theorem c5272 (_x17 : ¬ p 2 6) (_x26 : ¬ p 5 6) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c5271 h t _x26 _x22 _x5 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c5269 h t _x26 _x22 _x5 _x3 _x2
  have h2 : ¬ p 1 7 := fun t => c5267 h t _x26 _x22 _x5 _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c5262 h t _x22 _x5 _x3 _x2)
  have h5 : ¬ p 3 4 := fun t => c1648 h _x5 _x2 h4 t _x22 h3
  have h6 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h4 t h3 _x22
  have h7 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h8 : p 1 2 := Classical.byContradiction (fun t => c2087 h h1 t _x17 _x26 h6 h5)
  have h9 : ¬ p 1 5 := fun t => c536 h _x3 _x2 h8 t h3 _x22
  have h10 : p 0 6 := Classical.byContradiction (fun t => c1149 h t h7 h5 h1 h9 _x26)
  have h11 : ¬ p 2 7 := fun t => c1044 h h10 _x5 h3 t h8 h0
  have h12 : p 1 4 := Classical.byContradiction (fun t => c2453 h h2 t h6 _x26 _x17 h11)
  exact c4008 h h0 h2 h11 h9 h4 h12 _x26 h10 _x3 _x2
theorem c5273 (_x26 : ¬ p 5 6) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5262 h t _x22 _x5 _x3 _x2)
  have h2 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h1 t h0 _x22
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 1 7 := fun t => c5267 h t _x26 _x22 _x5 _x3 _x2
  have h5 : ¬ p 1 3 := fun t => c5269 h t _x26 _x22 _x5 _x3 _x2
  have h6 : p 1 6 := Classical.byContradiction (fun t => c5271 h t _x26 _x22 _x5 _x3 _x2)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c5272 h t _x26 _x22 _x5 _x3 _x2)
  have h8 : ¬ p 3 6 := fun t => c1836 h _x5 _x2 h7 t _x22 h0
  have h9 : p 4 7 := Classical.byContradiction (fun t => c2509 h h4 h5 h8 _x26 h2 t)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c1067 h h3 t h5 h8 _x26 h2)
  have h11 : ¬ p 3 5 := fun t => c1656 h _x3 _x2 h1 h9 h0 t
  have h12 : ¬ p 0 6 := fun t => c1956 h t _x5 h0 h9 h1 h7
  have h13 : ¬ p 0 7 := fun t => c922 h t h10 h6 h7 h1 h9
  exact c1439 h h13 h12 _x26 h11 h5 h4
theorem c5274 (_x13 : p 1 7) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : p 5 6 := Classical.byContradiction (fun t => c5273 h t _x22 _x5 _x3 _x2)
  have h2 : ¬ p 2 6 := fun t => c1840 h _x3 _x2 t h1 h0 _x22
  have h3 : ¬ p 4 7 := fun t => c3393 h t h1 h0
  have h4 : p 2 4 := Classical.byContradiction (fun t => c5262 h t _x22 _x5 _x3 _x2)
  have h5 : ¬ p 3 4 := fun t => c1648 h _x5 _x2 h4 t _x22 h0
  have h6 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h4 t h0 _x22
  have h7 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h8 : ¬ p 1 4 := fun t => c856 h _x5 _x2 h4 t _x13 h0
  have h9 : ¬ p 1 6 := fun t => c1410 h _x5 _x3 _x22 _x13 t h1
  have h10 : ¬ p 1 3 := fun t => c5223 h t h5 _x13 h1 h9 _x22 _x5 _x3 _x2
  have h11 : p 2 5 := Classical.byContradiction (fun t => c2105 h h9 h10 h5 h6 t h2)
  have h12 : ¬ p 1 5 := fun t => c3592 h t h10 h1 h0
  have h13 : p 2 7 := Classical.byContradiction (fun t => c2311 h h9 h10 h5 h3 t h2)
  have h14 : ¬ p 1 2 := fun t => c586 h _x5 _x3 _x22 _x13 t h11
  have h15 : p 0 6 := Classical.byContradiction (fun t => c773 h t h7 h6 h12 h14 h2)
  exact c3823 h h13 h2 h12 h8 h1 _x22 h5 h15 _x5 _x3 _x2
theorem c5275 (_x9 : p 1 3) (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c5274 h t _x22 _x5 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c5273 h t _x22 _x5 _x3 _x2)
  have h3 : ¬ p 2 6 := fun t => c1840 h _x3 _x2 t h2 h1 _x22
  have h4 : ¬ p 4 7 := fun t => c3393 h t h2 h1
  have h5 : p 2 4 := Classical.byContradiction (fun t => c5262 h t _x22 _x5 _x3 _x2)
  have h6 : ¬ p 3 4 := fun t => c1648 h _x5 _x2 h5 t _x22 h1
  have h7 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h5 t h1 _x22
  have h8 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h9 : ¬ p 1 2 := fun t => c532 h _x5 _x2 t _x9 _x22 h1
  have h10 : p 3 6 := Classical.byContradiction (fun t => c2289 h h0 h9 h3 t h6 h4)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c969 h t h8 h4 h0 h9 h3)
  have h12 : ¬ p 2 7 := fun t => c1848 h _x3 _x2 t h1 h2 h10
  have h13 : ¬ p 0 1 := fun t => c1372 h h11 t _x9 _x22 h1 h2
  have h14 : ¬ p 2 5 := fun t => c1832 h h11 _x2 t h1 _x22 h10
  exact c831 h h8 h13 h0 h12 h14 h7
theorem c5276 (_x6 : ¬ p 0 6) (_x9 : ¬ p 1 3) (_x13 : ¬ p 1 7) (_x17 : ¬ p 2 6) (_x26 : p 5 6) (_x15 : p 2 4) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 h0
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 h0
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : p 3 6 := Classical.byContradiction (fun t => c1353 h _x6 h3 h2 _x13 _x9 t)
  have h5 : ¬ p 2 7 := fun t => c1848 h _x3 _x2 t h0 _x26 h4
  have h6 : ¬ p 1 4 := fun t => c3600 h _x15 _x17 t _x3 _x2 h4 h5 h1 h2 _x26
  exact c959 h _x6 h3 h6 _x13 h5 _x17
theorem c5277 (_x22 : p 3 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5262 h t _x22 _x5 _x3 _x2)
  have h2 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h1 t h0 _x22
  have h3 : p 5 6 := Classical.byContradiction (fun t => c5273 h t _x22 _x5 _x3 _x2)
  have h4 : ¬ p 4 7 := fun t => c3393 h t h3 h0
  have h5 : ¬ p 2 6 := fun t => c1840 h _x3 _x2 t h3 h0 _x22
  have h6 : ¬ p 1 7 := fun t => c5274 h t _x22 _x5 _x3 _x2
  have h7 : ¬ p 1 3 := fun t => c5275 h t _x22 _x5 _x3 _x2
  have h8 : ¬ p 1 5 := fun t => c3592 h t h7 h3 h0
  have h9 : p 0 6 := Classical.byContradiction (fun t => c5276 h t h7 h6 h5 h3 h1 _x3 _x2)
  have h10 : ¬ p 2 3 := fun t => c1828 h h9 _x2 t _x22 h0 h3
  have h11 : p 4 6 := Classical.byContradiction (fun t => c2305 h h6 h7 h10 h5 t h4)
  have h12 : p 2 7 := Classical.byContradiction (fun t => c2217 h h8 h7 h10 t h4 h2)
  exact c1954 h h9 _x5 h0 h12 h1 h11
theorem c5278 (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x16 : ¬ p 2 5) (_x14 : ¬ p 2 3) (_x9 : p 1 3) (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x5 : p 0 5) (_x27 : p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 4 7 := Classical.byContradiction (fun t => c1811 h _x6 _x4 t _x22 _x14 _x17)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c1605 h _x6 _x4 t _x14 _x16 _x26)
  have h2 : ¬ p 1 4 := fun t => c1228 h _x5 _x3 _x9 t h0 _x27
  have h3 : ¬ p 1 5 := fun t => c1244 h _x5 _x3 h1 h0 _x13 t
  exact c761 h _x6 _x4 h2 h3 _x16 _x17
theorem c5279 (_x15 : ¬ p 2 4) (_x21 : ¬ p 3 6) (_x9 : p 1 3) (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 2 5 := fun t => c556 h _x3 _x2 t h0 _x13 _x9
  have h2 : ¬ p 2 3 := fun t => c544 h _x5 _x2 t _x9 _x13 h0
  have h3 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h4 : p 4 7 := Classical.byContradiction (fun t => c2609 h h1 _x15 t h3 _x21 _x26)
  have h5 : ¬ p 1 4 := fun t => c1228 h _x5 _x3 _x9 t h4 h0
  have h6 : ¬ p 4 5 := fun t => c1234 h _x5 _x3 _x9 _x13 h4 t
  have h7 : p 1 5 := Classical.byContradiction (fun t => c2127 h t h5 _x15 h2 _x21 _x26)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c2597 h t _x15 h6 _x26 _x21 h3)
  exact c564 h _x3 _x2 h8 h0 h7 _x9
theorem c5280 (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 2 5 := fun t => c556 h _x3 _x2 t h0 _x13 _x9
  have h2 : ¬ p 2 3 := fun t => c544 h _x5 _x2 t _x9 _x13 h0
  have h3 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 0 6 := Classical.byContradiction (fun t => c5278 h t _x17 h1 h2 _x9 _x13 _x26 h3 _x5 h0 h4 _x3)
  have h6 : ¬ p 3 6 := fun t => c1426 h h5 _x5 h0 _x13 _x9 t
  have h7 : p 2 4 := Classical.byContradiction (fun t => c5279 h t h6 _x9 _x13 _x26 _x5 _x3 _x2)
  have h8 : ¬ p 1 4 := fun t => c856 h _x5 _x2 h7 t _x13 h0
  have h9 : ¬ p 4 7 := fun t => c316 h _x3 _x2 h7 t _x13 _x9
  have h10 : p 1 2 := Classical.byContradiction (fun t => c2291 h h8 t _x17 h6 h3 h9)
  have h11 : p 4 6 := Classical.byContradiction (fun t => c2587 h h1 h2 h3 h9 t _x26)
  exact c206 h h5 _x3 _x9 h10 h7 h11
theorem c5281 (_x6 : ¬ p 0 6) (_x17 : p 2 6) (_x16 : ¬ p 2 5) (_x14 : ¬ p 2 3) (_x9 : p 1 3) (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x5 : p 0 5) (_x4 : ¬ p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1893 h t _x6 _x26 _x16 _x14 _x22)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c1605 h _x6 _x4 t _x14 _x16 _x26)
  have h2 : ¬ p 3 6 := fun t => c638 h h0 _x2 _x17 t _x9 _x13
  have h3 : ¬ p 4 5 := fun t => c1296 h h0 _x5 t h1 _x9 _x13
  exact c1613 h _x6 _x4 h3 _x16 _x14 h2
theorem c5282 (_x9 : p 1 3) (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : ¬ p 2 3 := fun t => c544 h _x5 _x2 t _x9 _x13 h1
  have h4 : ¬ p 2 5 := fun t => c556 h _x3 _x2 t h1 _x13 _x9
  have h5 : p 2 6 := Classical.byContradiction (fun t => c5280 h t _x9 _x13 _x26 _x5 _x3 _x2)
  have h6 : ¬ p 1 6 := fun t => c1020 h _x5 _x2 h5 t _x13 h1
  have h7 : p 0 6 := Classical.byContradiction (fun t => c5281 h t h5 h4 h3 _x9 _x13 _x26 h0 _x5 h2 _x2)
  have h8 : ¬ p 3 6 := fun t => c1426 h h7 _x5 h1 _x13 _x9 t
  have h9 : ¬ p 1 2 := fun t => c1042 h h7 _x5 h1 _x13 t h5
  have h10 : ¬ p 2 7 := fun t => c648 h h7 _x3 _x9 _x13 t h5
  have h11 : p 2 4 := Classical.byContradiction (fun t => c5279 h t h8 _x9 _x13 _x26 _x5 _x3 _x2)
  have h12 : p 1 5 := Classical.byContradiction (fun t => c2371 h t h9 h10 h0 h8 _x26)
  have h13 : ¬ p 1 4 := fun t => c856 h _x5 _x2 h11 t _x13 h1
  have h14 : ¬ p 3 4 := fun t => c74 h _x5 _x2 h11 t _x9 h12
  exact c2133 h h6 h13 h14 h3 h4 _x26
theorem c5283 (_x10 : p 1 4) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5282 h t _x13 _x26 _x5 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 3 4 := fun t => c1240 h _x5 _x3 t _x10 _x13 h2
  have h5 : p 2 7 := Classical.byContradiction (fun t => c1803 h _x6 h3 h4 h1 t _x17)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c237 h _x6 h3 h4 h0 t _x17)
  have h7 : ¬ p 4 5 := fun t => c870 h _x5 _x2 h5 _x13 _x10 t
  have h8 : ¬ p 2 3 := fun t => c576 h _x5 _x3 t h6 _x13 h2
  have h9 : ¬ p 4 7 := fun t => c844 h _x5 _x2 h6 _x10 t h2
  exact c2585 h _x17 h8 h1 h9 h7 _x26
theorem c5284 (_x15 : ¬ p 2 4) (_x16 : p 2 5) (_x8 : ¬ p 1 2) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x9 : ¬ p 1 3) (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c353 h t _x4 _x15 _x8 _x9 _x22)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c765 h _x6 _x4 _x15 _x8 t _x26)
  exact c578 h h0 _x3 _x14 _x16 h1 _x13
theorem c5285 (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5282 h t _x13 _x26 _x5 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 1 4 := fun t => c5283 h t _x6 _x17 _x13 _x26 _x5 _x3 _x2
  have h5 : p 3 5 := Classical.byContradiction (fun t => c1141 h _x6 h3 h4 h0 t _x26)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c231 h _x6 h3 h4 h0 t _x17)
  have h7 : ¬ p 1 2 := fun t => c540 h _x3 _x2 t _x13 h2 h5
  have h8 : p 3 4 := Classical.byContradiction (fun t => c237 h _x6 h3 t h0 h7 _x17)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c757 h _x6 h3 h4 h7 t _x26)
  have h10 : p 2 4 := Classical.byContradiction (fun t => c5284 h t h9 h7 h6 _x6 h0 _x13 _x26 h1 h3 _x3)
  have h11 : ¬ p 4 7 := fun t => c1684 h _x5 _x3 h6 h10 t h2
  have h12 : p 0 7 := Classical.byContradiction (fun t => c977 h t _x6 _x17 h7 h4 h11)
  exact c1694 h h12 _x3 h8 h10 h9 h2
theorem c5286 (_x25 : p 4 7) (_x11 : p 1 5) (_x24 : ¬ p 4 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x6 : p 0 6) (_x9 : ¬ p 1 3) (_x22 : ¬ p 3 7) (_x5 : p 0 5) (_x27 : p 5 7) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 6 := fun t => c1500 h _x6 _x5 _x27 _x25 _x10 t
  have h1 : ¬ p 2 7 := fun t => c874 h _x5 _x2 t _x25 _x10 _x11
  exact c2319 h h0 _x9 _x22 h1 _x15 _x24
theorem c5287 (_x25 : ¬ p 4 7) (_x15 : ¬ p 2 4) (_x6 : p 0 6) (_x17 : ¬ p 2 6) (_x9 : ¬ p 1 3) (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x27 : p 5 7) (_x3 : p 0 3) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c2323 h t _x9 _x22 _x25 _x15 _x17)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2607 h _x17 _x15 _x25 _x22 t _x26)
  exact c1400 h _x6 _x3 h1 _x27 _x13 h0
theorem c5288 (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h2 : ¬ p 1 3 := fun t => c5282 h t _x13 _x26 _x5 _x3 _x2
  have h3 : p 0 6 := Classical.byContradiction (fun t => c5285 h t _x17 _x13 _x26 _x5 _x3 _x2)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c5287 h t _x15 h3 _x17 h2 _x13 _x26 h1 h0 _x3)
  have h5 : ¬ p 4 6 := fun t => c1498 h h3 _x5 h0 _x13 _x10 t
  have h6 : ¬ p 3 4 := fun t => c1240 h _x5 _x3 t _x10 _x13 h0
  have h7 : ¬ p 1 5 := fun t => c5286 h h4 t h5 _x10 _x15 h3 h2 h1 _x5 h0 _x2
  exact c2103 h h7 h2 h6 _x15 _x17 _x26
theorem c5289 (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c5285 h t _x17 _x13 _x26 _x5 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c5282 h t _x13 _x26 _x5 _x3 _x2
  have h2 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c5287 h t _x15 h0 _x17 h1 _x13 _x26 h2 h3 _x3)
  have h5 : ¬ p 1 4 := fun t => c5288 h t _x15 _x17 _x13 _x26 _x5 _x3 _x2
  have h6 : p 3 5 := Classical.byContradiction (fun t => c2115 h h5 h1 t _x26 _x17 _x15)
  have h7 : ¬ p 1 6 := fun t => c1400 h h0 _x3 h6 h3 _x13 t
  have h8 : ¬ p 4 6 := fun t => c1976 h h0 _x3 h6 h3 h4 t
  have h9 : p 2 7 := Classical.byContradiction (fun t => c2319 h h7 h1 h2 t _x15 h8)
  have h10 : ¬ p 1 5 := fun t => c4407 h _x13 t h9 h0 h1 _x17 h5 _x15 _x3 _x2
  have h11 : ¬ p 3 4 := fun t => c1674 h _x5 _x2 h9 h4 t h6
  exact c2103 h h10 h1 h11 _x15 _x17 _x26
theorem c5290 (_x25 : p 4 7) (_x17 : ¬ p 2 6) (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5289 h t _x17 _x13 _x26 _x5 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c856 h _x5 _x2 h1 t _x13 h0
  have h3 : p 0 6 := Classical.byContradiction (fun t => c5285 h t _x17 _x13 _x26 _x5 _x3 _x2)
  have h4 : ¬ p 1 3 := fun t => c5282 h t _x13 _x26 _x5 _x3 _x2
  have h5 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h6 : ¬ p 2 3 := fun t => c1684 h _x5 _x3 t h1 _x25 h0
  have h7 : ¬ p 1 5 := fun t => c860 h _x5 _x2 h1 _x25 _x13 t
  have h8 : p 4 5 := Classical.byContradiction (fun t => c2099 h h2 h4 h6 _x17 _x26 t)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c3933 h h7 _x17 h0 t h1 h5 h2 _x26 h3 _x5 _x3)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c2393 h h7 h4 h5 t _x17 _x26)
  exact c1680 h _x3 _x2 h10 h0 h8 h9
theorem c5291 (_x18 : ¬ p 2 7) (_x25 : ¬ p 4 7) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x17 : ¬ p 2 6) (_x9 : ¬ p 1 3) (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x5 : p 0 5) (_x2 : p 0 2) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c2321 h _x10 _x9 _x22 _x18 _x17 t)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2393 h t _x9 _x22 _x18 _x17 _x26)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c2315 h _x10 _x9 t _x17 _x18 _x25)
  have h3 : ¬ p 1 6 := fun t => c740 h _x5 _x2 _x15 h0 t h1
  have h4 : ¬ p 3 5 := fun t => c1534 h _x5 _x2 _x15 h0 h2 t
  exact c2535 h h3 _x10 _x25 _x22 h4 _x26
theorem c5292 (_x17 : ¬ p 2 6) (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5282 h t _x13 _x26 _x5 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c5285 h t _x17 _x13 _x26 _x5 _x3 _x2)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c5289 h t _x17 _x13 _x26 _x5 _x3 _x2)
  have h5 : ¬ p 1 4 := fun t => c856 h _x5 _x2 h4 t _x13 h2
  have h6 : ¬ p 4 7 := fun t => c5290 h t _x17 _x13 _x26 _x5 _x3 _x2
  have h7 : p 2 7 := Classical.byContradiction (fun t => c5291 h t h6 h5 h4 _x17 h0 _x26 h1 _x5 _x2)
  have h8 : ¬ p 3 4 := fun t => c1696 h _x5 _x3 t h4 h7 h2
  have h9 : p 1 5 := Classical.byContradiction (fun t => c3933 h t _x17 h2 h8 h4 h1 h5 _x26 h3 _x5 _x3)
  have h10 : ¬ p 3 5 := fun t => c560 h _x3 _x2 h7 _x13 h9 t
  have h11 : ¬ p 1 6 := fun t => c1028 h h3 _x2 h7 h2 h9 t
  exact c2535 h h11 h5 h6 h1 h10 _x26
theorem c5293 (_x15 : ¬ p 2 4) (_x24 : ¬ p 4 6) (_x6 : ¬ p 0 6) (_x12 : ¬ p 1 6) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x13 : p 1 7) (_x22 : ¬ p 3 7) (_x5 : p 0 5) (_x27 : p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c235 h _x6 _x4 _x15 t _x9 _x12)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c2319 h _x12 _x9 _x22 t _x15 _x24)
  have h2 : ¬ p 1 2 := fun t => c576 h _x5 _x3 h0 t _x13 _x27
  have h3 : ¬ p 3 6 := fun t => c1860 h _x5 _x3 t _x17 h1 _x27
  exact c233 h _x6 _x4 _x15 h2 _x9 h3
theorem c5294 (_x6 : ¬ p 0 6) (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5292 h t _x13 _x26 _x5 _x3 _x2)
  have h2 : ¬ p 1 6 := fun t => c1020 h _x5 _x2 h1 t _x13 h0
  have h3 : ¬ p 1 3 := fun t => c5282 h t _x13 _x26 _x5 _x3 _x2
  have h4 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : p 4 7 := Classical.byContradiction (fun t => c1355 h _x6 h5 t h4 h3 h2)
  have h7 : ¬ p 4 6 := fun t => c1908 h _x5 _x2 h1 t h6 h0
  have h8 : p 2 4 := Classical.byContradiction (fun t => c5293 h t h7 _x6 h2 h1 h3 _x13 h4 _x5 h0 h5 _x3)
  have h9 : ¬ p 1 4 := fun t => c856 h _x5 _x2 h8 t _x13 h0
  have h10 : ¬ p 3 5 := fun t => c1656 h _x3 _x2 h8 h6 h0 t
  exact c1141 h _x6 h5 h9 h3 h10 _x26
theorem c5295 (_x24 : ¬ p 4 6) (_x15 : ¬ p 2 4) (_x8 : ¬ p 1 2) (_x6 : p 0 6) (_x12 : ¬ p 1 6) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x27 : p 5 7) (_x3 : p 0 3) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c2063 h _x9 _x8 _x15 _x24 _x26 t)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c2319 h _x12 _x9 _x22 t _x15 _x24)
  exact c1856 h _x6 _x3 h0 _x27 h1 _x17
theorem c5296 (_x15 : ¬ p 2 4) (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5292 h t _x13 _x26 _x5 _x3 _x2)
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c5294 h t _x13 _x26 _x5 _x3 _x2)
  have h3 : ¬ p 1 2 := fun t => c1042 h h2 _x5 h1 _x13 t h0
  have h4 : ¬ p 1 6 := fun t => c1020 h _x5 _x2 h0 t _x13 h1
  have h5 : ¬ p 1 3 := fun t => c5282 h t _x13 _x26 _x5 _x3 _x2
  have h6 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h7 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h8 : p 0 7 := Classical.byContradiction (fun t => c353 h t h7 _x15 h3 h5 h6)
  have h9 : p 4 6 := Classical.byContradiction (fun t => c5295 h t _x15 h3 h2 h4 h0 h5 _x26 h6 h1 _x3)
  have h10 : ¬ p 4 7 := fun t => c1908 h _x5 _x2 h0 h9 t h1
  have h11 : ¬ p 4 5 := fun t => c1906 h h8 _x2 h0 h9 t h1
  exact c2513 h h4 h5 h6 h10 h11 _x26
theorem c5297 (_x13 : p 1 7) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c5282 h t _x13 _x26 _x5 _x3 _x2
  have h3 : p 2 6 := Classical.byContradiction (fun t => c5292 h t _x13 _x26 _x5 _x3 _x2)
  have h4 : ¬ p 1 6 := fun t => c1020 h _x5 _x2 h3 t _x13 h1
  have h5 : p 0 6 := Classical.byContradiction (fun t => c5294 h t _x13 _x26 _x5 _x3 _x2)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c5296 h t _x13 _x26 _x5 _x3 _x2)
  have h7 : ¬ p 1 4 := fun t => c856 h _x5 _x2 h6 t _x13 h1
  have h8 : ¬ p 4 7 := fun t => c1956 h h5 _x5 h1 t h6 h3
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2513 h h4 h2 h0 h8 t _x26)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c2535 h h4 h7 h8 h0 t _x26)
  exact c1586 h h5 _x3 h10 h9 h6 h3
theorem c5298 (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 4 7 := fun t => c1228 h _x5 _x3 _x9 _x10 t h2
  have h5 : p 1 5 := Classical.byContradiction (fun t => c2477 h h0 t _x26 _x17 _x15 h4)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c1811 h _x6 h3 h4 h1 t _x17)
  have h7 : ¬ p 2 7 := fun t => c564 h _x3 _x2 t h2 h5 _x9
  have h8 : ¬ p 3 4 := fun t => c66 h _x5 _x2 h6 t _x10 h5
  exact c1803 h _x6 h3 h8 h1 h7 _x17
theorem c5299 (_x15 : ¬ p 2 4) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : ¬ p 1 4 := fun t => c5298 h t _x15 _x6 _x17 _x9 _x26 _x5 _x3 _x2
  have h4 : p 2 7 := Classical.byContradiction (fun t => c959 h _x6 h2 h3 h0 t _x17)
  have h5 : ¬ p 1 5 := fun t => c564 h _x3 _x2 h4 h1 t _x9
  have h6 : ¬ p 1 2 := fun t => c568 h _x5 _x3 _x9 t h4 h1
  exact c765 h _x6 h2 _x15 h6 h5 _x26
theorem c5300 (_x10 : p 1 4) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : ¬ p 4 7 := fun t => c1228 h _x5 _x3 _x9 _x10 t h1
  have h4 : ¬ p 3 5 := fun t => c70 h _x5 _x2 _x15 _x10 _x9 t
  exact c2007 h _x6 h2 h3 h0 h4 _x26
theorem c5301 (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : p 2 4 := Classical.byContradiction (fun t => c5299 h t _x6 _x17 _x9 _x26 _x5 _x3 _x2)
  have h5 : ¬ p 1 4 := fun t => c5300 h t h4 _x6 _x9 _x26 _x5 _x3 _x2
  have h6 : p 2 7 := Classical.byContradiction (fun t => c959 h _x6 h3 h5 h0 t _x17)
  have h7 : ¬ p 3 4 := fun t => c1696 h _x5 _x3 t h4 h6 h2
  have h8 : ¬ p 1 5 := fun t => c564 h _x3 _x2 h6 h2 t _x9
  have h9 : p 1 6 := Classical.byContradiction (fun t => c1347 h _x6 h3 h7 h1 h0 t)
  have h10 : p 4 6 := Classical.byContradiction (fun t => c2551 h h0 h8 _x26 t h7 h1)
  exact c196 h _x3 _x2 h4 h10 h9 _x9
theorem c5302 (_x12 : ¬ p 1 6) (_x1 : p 0 1) (_x20 : p 3 5) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x13 : ¬ p 1 7) (_x22 : ¬ p 3 7) (_x27 : p 5 7) (_x4 : ¬ p 0 4) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c961 h t _x4 _x15 _x17 _x12 _x13)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2343 h _x13 _x12 _x17 _x15 t _x22)
  exact c1190 h h0 _x1 _x10 h1 _x20 _x27
theorem c5303 (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c5301 h t _x17 _x9 _x26 _x5 _x3 _x2)
  have h1 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h2 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 4 7 := fun t => c1228 h _x5 _x3 _x9 _x10 t h3
  have h6 : p 3 5 := Classical.byContradiction (fun t => c2607 h _x17 _x15 h5 h2 t _x26)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c2477 h h1 t _x26 _x17 _x15 h5)
  have h8 : ¬ p 4 6 := fun t => c1170 h h0 _x5 h6 _x9 _x10 t
  have h9 : ¬ p 2 7 := fun t => c564 h _x3 _x2 t h3 h7 _x9
  have h10 : p 0 1 := Classical.byContradiction (fun t => c931 h h4 t h1 h9 _x17 h8)
  have h11 : p 1 6 := Classical.byContradiction (fun t => c5302 h t h10 h6 _x10 _x15 _x17 h1 h2 h3 h4)
  have h12 : ¬ p 0 7 := fun t => c1430 h t h0 h11 _x9 h6 h3
  have h13 : ¬ p 2 3 := fun t => c426 h h0 _x2 t h6 h7 h11
  exact c1805 h h12 h4 h8 _x17 h13 h2
theorem c5304 (_x25 : p 4 7) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x6 : p 0 6) (_x17 : ¬ p 2 6) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h2 : p 3 6 := Classical.byContradiction (fun t => c2325 h h0 _x10 _x15 _x17 t h1)
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : ¬ p 3 4 := fun t => c2028 h _x6 _x5 h3 _x25 t h2
  have h5 : ¬ p 4 6 := fun t => c1980 h _x5 _x3 h2 t _x25 h3
  have h6 : p 1 6 := Classical.byContradiction (fun t => c2343 h h0 t _x17 _x15 h4 h1)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c2333 h h0 _x10 h5 _x17 t h1)
  have h8 : p 3 5 := Classical.byContradiction (fun t => c2533 h h0 _x10 h5 _x26 t h1)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c2551 h h0 t _x26 h5 h4 h1)
  exact c426 h _x6 _x2 h7 h8 h9 h6
theorem c5305 (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c5301 h t _x17 _x9 _x26 _x5 _x3 _x2)
  have h1 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h2 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 1 4 := fun t => c5303 h t _x15 _x17 _x9 _x26 _x5 _x3 _x2
  have h6 : p 3 6 := Classical.byContradiction (fun t => c2325 h h1 h5 _x15 _x17 t h2)
  have h7 : ¬ p 4 7 := fun t => c5304 h t h5 _x15 h0 _x17 _x26 _x5 _x3 _x2
  have h8 : p 3 5 := Classical.byContradiction (fun t => c2607 h _x17 _x15 h7 h2 t _x26)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c2477 h h1 t _x26 _x17 _x15 h7)
  have h10 : ¬ p 2 7 := fun t => c1846 h h0 _x2 t h3 h8 h6
  have h11 : ¬ p 1 2 := fun t => c414 h h0 _x2 t h9 h8 h6
  have h12 : ¬ p 0 7 := fun t => c1434 h t h0 h6 _x9 h9 h3
  have h13 : p 4 5 := Classical.byContradiction (fun t => c2453 h h1 h5 t _x26 _x17 h10)
  have h14 : p 1 6 := Classical.byContradiction (fun t => c961 h h12 h4 _x15 _x17 t h1)
  have h15 : p 4 6 := Classical.byContradiction (fun t => c967 h h12 h4 t _x17 h11 h1)
  exact c1114 h _x5 _x3 _x9 h14 h15 h13
theorem c5306 (_x10 : p 1 4) (_x15 : p 2 4) (_x6 : p 0 6) (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x13 : ¬ p 1 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : ¬ p 4 7 := fun t => c1228 h _x5 _x3 _x9 _x10 t h1
  have h3 : ¬ p 2 5 := fun t => c90 h _x5 _x3 _x9 _x10 _x15 t
  have h4 : ¬ p 3 5 := fun t => c70 h _x5 _x2 _x15 _x10 _x9 t
  have h5 : ¬ p 3 6 := fun t => c190 h _x6 _x2 _x15 _x10 _x9 t
  have h6 : p 4 5 := Classical.byContradiction (fun t => c2619 h _x17 h3 t h2 h0 h5)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c2415 h _x13 t _x17 h3 h4 h0)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c2615 h _x17 h3 h4 h0 h2 t)
  exact c1114 h _x5 _x3 _x9 h7 h8 h6
theorem c5307 (_x25 : p 4 7) (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h1 : p 0 6 := Classical.byContradiction (fun t => c5301 h t _x17 _x9 _x26 _x5 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c5305 h t _x17 _x9 _x26 _x5 _x3 _x2)
  have h3 : ¬ p 1 4 := fun t => c5306 h t h2 h1 _x17 _x9 h0 _x5 _x3 _x2
  have h4 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h5 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h6 : ¬ p 2 3 := fun t => c1684 h _x5 _x3 t h2 _x25 h5
  have h7 : ¬ p 3 5 := fun t => c1656 h _x3 _x2 h2 _x25 h5 t
  have h8 : p 4 6 := Classical.byContradiction (fun t => c2333 h h0 h3 t _x17 h6 h4)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c2365 h h0 t _x17 _x26 h7 h4)
  exact c206 h h1 _x3 _x9 h9 h2 h8
theorem c5309 (_x11 : p 1 5) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x13 : ¬ p 1 7) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 2 7 := fun t => c564 h _x3 _x2 t h0 _x11 _x9
  have h2 : ¬ p 4 5 := fun t => c76 h _x3 _x2 _x15 t _x11 _x9
  exact c2453 h _x13 _x10 h2 _x26 _x17 h1
theorem c5310 (_x17 : ¬ p 2 6) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : p 0 6 := Classical.byContradiction (fun t => c5301 h t _x17 _x9 _x26 _x5 _x3 _x2)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c5305 h t _x17 _x9 _x26 _x5 _x3 _x2)
  have h5 : ¬ p 1 4 := fun t => c5306 h t h4 h3 _x17 _x9 h0 _x5 _x3 _x2
  have h6 : ¬ p 4 7 := fun t => c5307 h t _x17 _x9 _x26 _x5 _x3 _x2
  have h7 : ¬ p 1 5 := fun t => c5309 h t h5 h4 _x17 _x9 h0 _x26 _x3 _x2
  have h8 : p 3 4 := Classical.byContradiction (fun t => c3933 h h7 _x17 h2 t h4 h1 h5 _x26 h3 _x5 _x3)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c2465 h h7 h5 h6 t _x17 _x26)
  exact c1696 h _x5 _x3 h8 h4 h9 h2
theorem c5311 (_x25 : ¬ p 4 7) (_x15 : ¬ p 2 4) (_x6 : ¬ p 0 6) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5310 h t _x9 _x26 _x5 _x3 _x2)
  have h1 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h2 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 3 5 := Classical.byContradiction (fun t => c2007 h _x6 h4 _x25 h2 t _x26)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c1479 h _x6 h4 _x25 h1 t _x26)
  have h7 : ¬ p 1 6 := fun t => c438 h _x5 _x2 h0 t _x9 h5
  have h8 : ¬ p 2 7 := fun t => c564 h _x3 _x2 t h3 h6 _x9
  exact c963 h _x6 h4 _x15 h8 h1 h7
theorem c5312 (_x15 : ¬ p 2 4) (_x6 : ¬ p 0 6) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5310 h t _x9 _x26 _x5 _x3 _x2)
  have h1 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h2 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 4 7 := Classical.byContradiction (fun t => c5311 h t _x15 _x6 _x9 _x26 _x5 _x3 _x2)
  have h6 : ¬ p 1 4 := fun t => c1228 h _x5 _x3 _x9 t h5 h3
  have h7 : ¬ p 4 6 := fun t => c1908 h _x5 _x2 h0 t h5 h3
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1343 h _x6 h4 h6 h1 h2 t)
  have h9 : ¬ p 2 7 := fun t => c1860 h _x5 _x3 h8 h0 t h3
  have h10 : ¬ p 1 5 := fun t => c442 h _x5 _x2 h0 h8 _x9 t
  exact c2479 h h1 h10 _x26 h7 _x15 h9
theorem c5313 (_x6 : ¬ p 0 6) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5310 h t _x9 _x26 _x5 _x3 _x2)
  have h1 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h2 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 2 4 := Classical.byContradiction (fun t => c5312 h t _x6 _x9 _x26 _x5 _x3 _x2)
  have h6 : ¬ p 1 4 := fun t => c5300 h t h5 _x6 _x9 _x26 _x5 _x3 _x2
  have h7 : p 3 6 := Classical.byContradiction (fun t => c1343 h _x6 h4 h6 h1 h2 t)
  have h8 : ¬ p 2 7 := fun t => c1860 h _x5 _x3 h7 h0 t h3
  have h9 : ¬ p 1 5 := fun t => c442 h _x5 _x2 h0 h7 _x9 t
  have h10 : ¬ p 4 6 := fun t => c4871 h h7 h9 t _x9 h2 h0 h5 _x5 h8 _x3 _x2
  have h11 : p 4 7 := Classical.byContradiction (fun t => c1479 h _x6 h4 t h1 h9 _x26)
  have h12 : p 3 5 := Classical.byContradiction (fun t => c2533 h h1 h6 h10 _x26 t h2)
  exact c1656 h _x3 _x2 h5 h11 h3 h12
theorem c5314 (_x11 : ¬ p 1 5) (_x24 : ¬ p 4 6) (_x15 : ¬ p 2 4) (_x6 : p 0 6) (_x17 : p 2 6) (_x9 : p 1 3) (_x13 : ¬ p 1 7) (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : p 2 7 := Classical.byContradiction (fun t => c2479 h _x13 _x11 _x26 _x24 _x15 t)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c2551 h _x13 _x11 _x26 _x24 t _x22)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c1477 h t h1 _x24 _x26 _x11 _x13)
  have h5 : ¬ p 1 6 := fun t => c646 h h4 _x3 _x9 t _x17 h2
  have h6 : ¬ p 3 5 := fun t => c1856 h _x6 _x3 t h0 h2 _x17
  have h7 : ¬ p 4 5 := fun t => c1680 h _x3 _x2 h2 h0 t h3
  exact c2563 h _x13 h5 _x24 h7 h6 _x22
theorem c5315 (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c5313 h t _x9 _x26 _x5 _x3 _x2)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5310 h t _x9 _x26 _x5 _x3 _x2)
  have h2 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h3 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h4 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h5 : ¬ p 4 7 := fun t => c1228 h _x5 _x3 _x9 _x10 t h4
  have h6 : ¬ p 4 6 := fun t => c204 h _x3 _x2 h1 t _x10 _x9
  have h7 : p 1 5 := Classical.byContradiction (fun t => c5314 h t h6 _x15 h0 h1 _x9 h2 _x26 h3 _x3 _x2)
  have h8 : ¬ p 2 5 := fun t => c450 h h0 _x3 _x9 h7 t h1
  have h9 : ¬ p 3 6 := fun t => c442 h _x5 _x2 h1 t _x9 h7
  exact c2609 h h8 _x15 h5 h3 h9 _x26
theorem c5316 (_x24 : ¬ p 4 6) (_x15 : ¬ p 2 4) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5315 h t _x15 _x9 _x26 _x5 _x3 _x2
  have h1 : p 0 6 := Classical.byContradiction (fun t => c5313 h t _x9 _x26 _x5 _x3 _x2)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c5310 h t _x9 _x26 _x5 _x3 _x2)
  have h3 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h4 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h5 : p 3 5 := Classical.byContradiction (fun t => c2533 h h3 h0 _x24 _x26 t h4)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c5314 h t _x24 _x15 h1 h2 _x9 h3 _x26 h4 _x3 _x2)
  have h7 : ¬ p 1 6 := fun t => c438 h _x5 _x2 h2 t _x9 h5
  have h8 : ¬ p 2 5 := fun t => c450 h h1 _x3 _x9 h6 t h2
  have h9 : ¬ p 2 3 := fun t => c472 h h1 _x5 h6 _x9 t h2
  exact c2421 h h3 h7 _x26 h8 h9 h4
theorem c5317 (_x11 : ¬ p 1 5) (_x15 : ¬ p 2 4) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5310 h t _x9 _x26 _x5 _x3 _x2)
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : p 4 6 := Classical.byContradiction (fun t => c5316 h t _x15 _x9 _x26 _x5 _x3 _x2)
  have h3 : ¬ p 4 7 := fun t => c1908 h _x5 _x2 h0 h2 t h1
  have h4 : ¬ p 1 4 := fun t => c5315 h t _x15 _x9 _x26 _x5 _x3 _x2
  have h5 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h6 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h7 : p 3 6 := Classical.byContradiction (fun t => c2537 h _x11 h4 h3 h6 t _x26)
  have h8 : ¬ p 2 7 := fun t => c1860 h _x5 _x3 h7 h0 t h1
  have h9 : p 3 5 := Classical.byContradiction (fun t => c2251 h _x11 h4 _x15 h8 h6 t)
  have h10 : ¬ p 1 6 := fun t => c438 h _x5 _x2 h0 t _x9 h9
  have h11 : ¬ p 4 5 := fun t => c1556 h _x3 _x2 h0 h2 t h9
  exact c2495 h h5 h10 _x26 h11 _x15 h8
theorem c5318 (_x15 : ¬ p 2 4) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c5313 h t _x9 _x26 _x5 _x3 _x2)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5310 h t _x9 _x26 _x5 _x3 _x2)
  have h2 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h3 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h4 : ¬ p 1 4 := fun t => c5315 h t _x15 _x9 _x26 _x5 _x3 _x2
  have h5 : p 4 6 := Classical.byContradiction (fun t => c5316 h t _x15 _x9 _x26 _x5 _x3 _x2)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c5317 h t _x15 _x9 _x26 _x5 _x3 _x2)
  have h7 : ¬ p 2 5 := fun t => c450 h h0 _x3 _x9 h6 t h1
  have h8 : ¬ p 2 3 := fun t => c472 h h0 _x5 h6 _x9 t h1
  have h9 : ¬ p 4 5 := fun t => c1110 h h0 _x3 _x9 h6 t h5
  exact c2261 h h2 h4 h9 h7 h8 h3
theorem c5319 (_x11 : ¬ p 1 5) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5310 h t _x9 _x26 _x5 _x3 _x2)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c5313 h t _x9 _x26 _x5 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c5318 h t _x9 _x26 _x5 _x3 _x2)
  have h3 : ¬ p 1 4 := fun t => c210 h h1 _x3 _x9 t h2 h0
  have h4 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h5 : ¬ p 4 7 := fun t => c1956 h h1 _x5 h4 t h2 h0
  have h6 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h7 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h8 : p 3 6 := Classical.byContradiction (fun t => c2537 h _x11 h3 h5 h7 t _x26)
  have h9 : ¬ p 2 7 := fun t => c1860 h _x5 _x3 h8 h0 t h4
  have h10 : ¬ p 4 6 := fun t => c4871 h h8 _x11 t _x9 h7 h0 h2 _x5 h9 _x3 _x2
  have h11 : p 3 5 := Classical.byContradiction (fun t => c2533 h h6 h3 h10 _x26 t h7)
  have h12 : p 3 4 := Classical.byContradiction (fun t => c2551 h h6 _x11 _x26 h10 t h7)
  exact c1628 h h1 _x5 h11 h12 h2 h0
theorem c5320 (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5310 h t _x9 _x26 _x5 _x3 _x2)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c5313 h t _x9 _x26 _x5 _x3 _x2)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c5318 h t _x9 _x26 _x5 _x3 _x2)
  have h4 : ¬ p 4 7 := fun t => c1956 h h2 _x5 h0 t h3 h1
  have h5 : p 1 5 := Classical.byContradiction (fun t => c5319 h t _x9 _x26 _x5 _x3 _x2)
  have h6 : ¬ p 2 7 := fun t => c564 h _x3 _x2 t h0 h5 _x9
  have h7 : ¬ p 3 4 := fun t => c74 h _x5 _x2 h3 t _x9 h5
  have h8 : ¬ p 2 5 := fun t => c450 h h2 _x3 _x9 h5 t h1
  have h9 : ¬ p 3 6 := fun t => c442 h _x5 _x2 h1 t _x9 h5
  exact c2621 h h6 h8 _x26 h9 h7 h4
theorem c5321 (_x10 : p 1 4) (_x6 : ¬ p 0 6) (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5320 h t _x26 _x5 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 3 4 := fun t => c4284 h h2 h1 _x26 _x17 _x15 t h0 _x10 _x6 _x5 _x3 _x2
  have h5 : p 2 7 := Classical.byContradiction (fun t => c1803 h _x6 h3 h4 h1 t _x17)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c237 h _x6 h3 h4 h0 t _x17)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c1149 h _x6 h3 h4 h0 t _x26)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c137 h _x6 t h0 h4 _x15 _x17)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1815 h t _x6 _x17 _x15 h4 h1)
  have h10 : ¬ p 4 5 := fun t => c842 h h9 _x2 h6 _x10 t h2
  have h11 : ¬ p 4 7 := fun t => c844 h _x5 _x2 h6 _x10 t h2
  have h12 : ¬ p 2 3 := fun t => c514 h _x3 h8 h7 h2 h5 t
  exact c2585 h _x17 h12 h1 h11 h10 _x26
theorem c5322 (_x6 : ¬ p 0 6) (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5320 h t _x26 _x5 _x3 _x2
  have h1 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 1 4 := fun t => c5321 h t _x6 _x15 _x17 _x26 _x5 _x3 _x2
  have h5 : p 3 5 := Classical.byContradiction (fun t => c1141 h _x6 h3 h4 h0 t _x26)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c959 h _x6 h3 h4 h1 t _x17)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c979 h t _x6 _x17 _x15 h4 h1)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c5247 h t h6 _x6 _x17 h0 h1 _x26 h4 _x5 h3 _x3)
  have h9 : ¬ p 1 5 := fun t => c582 h h7 _x3 h5 t h8 h6
  have h10 : ¬ p 0 1 := fun t => c492 h _x3 t h8 h6 h2 h5
  exact c705 h h3 h10 h9 _x26 _x17 _x15
theorem c5323 (_x11 : ¬ p 1 5) (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x9 : ¬ p 1 3) (_x13 : ¬ p 1 7) (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x5 : p 0 5) (_x27 : p 5 7) (_x2 : p 0 2) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c2103 h _x11 _x9 t _x15 _x17 _x26)
  exact c3712 h _x17 _x15 _x13 _x27 _x11 _x26 _x22 h0 _x5 _x2
theorem c5324 (_x25 : p 4 7) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h2 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h3 : ¬ p 1 3 := fun t => c5320 h t _x26 _x5 _x3 _x2
  have h4 : p 1 5 := Classical.byContradiction (fun t => c5323 h t _x15 _x17 h3 h2 _x26 h1 _x5 h0 _x2)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c5322 h t _x15 _x17 _x26 _x5 _x3 _x2)
  have h6 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h7 : p 4 6 := Classical.byContradiction (fun t => c5286 h _x25 h4 t _x10 _x15 h5 h3 h1 _x5 h0 _x2)
  have h8 : ¬ p 1 6 := fun t => c1500 h h5 _x5 h0 _x25 _x10 t
  have h9 : ¬ p 0 7 := fun t => c1506 h t h5 h7 _x10 h4 h0
  exact c961 h h9 h6 _x15 _x17 h8 h2
theorem c5325 (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h2 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h3 : ¬ p 1 3 := fun t => c5320 h t _x26 _x5 _x3 _x2
  have h4 : p 1 5 := Classical.byContradiction (fun t => c5323 h t _x15 _x17 h3 h2 _x26 h1 _x5 h0 _x2)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c5322 h t _x15 _x17 _x26 _x5 _x3 _x2)
  have h6 : ¬ p 4 7 := fun t => c5324 h t _x10 _x15 _x17 _x26 _x5 _x3 _x2
  have h7 : p 1 6 := Classical.byContradiction (fun t => c2323 h t h3 h1 h6 _x15 _x17)
  have h8 : p 3 5 := Classical.byContradiction (fun t => c2607 h _x17 _x15 h6 h1 t _x26)
  have h9 : ¬ p 4 5 := fun t => c3986 h h7 t _x17 h0 _x15 h1 _x10 _x26 h5 _x5 _x3
  have h10 : ¬ p 2 3 := fun t => c426 h h5 _x2 t h8 h4 h7
  exact c2585 h _x17 h10 h1 h6 h9 _x26
theorem c5326 (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5320 h t _x26 _x5 _x3 _x2
  have h1 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h2 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 0 6 := Classical.byContradiction (fun t => c5322 h t _x15 _x17 _x26 _x5 _x3 _x2)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c5323 h t _x15 _x17 h0 h1 _x26 h2 _x5 h3 _x2)
  have h7 : ¬ p 1 4 := fun t => c5325 h t _x15 _x17 _x26 _x5 _x3 _x2
  have h8 : p 3 5 := Classical.byContradiction (fun t => c2115 h h7 h0 t _x26 _x17 _x15)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c2325 h h1 h7 _x15 _x17 t h2)
  have h10 : ¬ p 4 7 := fun t => c5304 h t h7 _x15 h5 _x17 _x26 _x5 _x3 _x2
  have h11 : ¬ p 1 2 := fun t => c414 h h5 _x2 t h6 h8 h9
  have h12 : p 1 6 := Classical.byContradiction (fun t => c2323 h t h0 h2 h10 _x15 _x17)
  have h13 : p 0 7 := Classical.byContradiction (fun t => c353 h t h4 _x15 h11 h0 h2)
  exact c1402 h h13 _x3 h9 h12 h6 h3
theorem c5327 (_x10 : p 1 4) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c5326 h t _x17 _x26 _x5 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c5320 h t _x26 _x5 _x3 _x2
  have h2 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h3 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h4 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : ¬ p 3 4 := fun t => c4300 h h3 _x26 _x2 h0 t h1 _x10 _x6 _x5 _x3
  have h7 : p 2 7 := Classical.byContradiction (fun t => c4002 h h1 t _x17 h2 h0 h3 _x10 _x26 _x3 _x2)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c1347 h _x6 h5 h6 h3 h2 t)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c1149 h _x6 h5 h6 h1 t _x26)
  have h10 : ¬ p 0 1 := fun t => c808 h _x5 t _x10 h0 h7 h4
  have h11 : ¬ p 4 6 := fun t => c2482 h h8 h9 h4 h7 h0 t
  have h12 : ¬ p 3 6 := fun t => c192 h _x3 _x2 h0 _x10 h8 t
  exact c1315 h h5 h10 h2 h3 h12 h11
theorem c5328 (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c5326 h t _x17 _x26 _x5 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c5320 h t _x26 _x5 _x3 _x2
  have h2 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h3 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h4 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : ¬ p 1 4 := fun t => c5327 h t _x6 _x17 _x26 _x5 _x3 _x2
  have h7 : p 3 5 := Classical.byContradiction (fun t => c1141 h _x6 h5 h6 h1 t _x26)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c959 h _x6 h5 h6 h2 t _x17)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c1343 h _x6 h5 h6 h2 h3 t)
  have h10 : ¬ p 4 7 := fun t => c1656 h _x3 _x2 h0 t h4 h7
  have h11 : ¬ p 4 6 := fun t => c2602 h h8 h0 t h9 h7 h4
  have h12 : p 1 2 := Classical.byContradiction (fun t => c5247 h t h8 _x6 _x17 h1 h2 _x26 h6 _x5 h5 _x3)
  have h13 : p 0 1 := Classical.byContradiction (fun t => c1299 h _x6 t h1 h3 h10 h11)
  exact c492 h _x3 h13 h12 h8 h4 h7
theorem c5329 (_x10 : p 1 4) (_x17 : ¬ p 2 6) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c5328 h t _x17 _x26 _x5 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5326 h t _x17 _x26 _x5 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c5320 h t _x26 _x5 _x3 _x2
  have h3 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h4 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h5 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h6 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h7 : ¬ p 3 4 := fun t => c4016 h h5 _x17 t h1 h4 _x10 _x26 h0 _x5 _x3 _x2
  have h8 : p 2 7 := Classical.byContradiction (fun t => c4002 h h2 t _x17 h3 h1 h4 _x10 _x26 _x3 _x2)
  have h9 : ¬ p 4 6 := fun t => c1954 h h0 _x5 h5 h8 h1 t
  have h10 : ¬ p 0 1 := fun t => c808 h _x5 t _x10 h1 h8 h5
  have h11 : p 1 5 := Classical.byContradiction (fun t => c2551 h h3 t _x26 h9 h7 h4)
  have h12 : p 3 5 := Classical.byContradiction (fun t => c1063 h h6 h10 h2 t _x26 h9)
  exact c72 h _x3 _x2 h1 _x10 h11 h12
theorem c5330 (_x11 : ¬ p 1 5) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x15 : p 2 4) (_x17 : ¬ p 2 6) (_x9 : ¬ p 1 3) (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x5 : p 0 5) (_x27 : p 5 7) (_x3 : p 0 3) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c3933 h _x11 _x17 _x27 t _x15 _x22 _x10 _x26 _x6 _x5 _x3)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c2393 h _x11 _x9 _x22 t _x17 _x26)
  exact c1696 h _x5 _x3 h0 _x15 h1 _x27
theorem c5331 (_x25 : p 4 7) (_x17 : ¬ p 2 6) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5329 h t _x17 _x26 _x5 _x3 _x2
  have h1 : p 0 6 := Classical.byContradiction (fun t => c5328 h t _x17 _x26 _x5 _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c5326 h t _x17 _x26 _x5 _x3 _x2)
  have h3 : ¬ p 1 3 := fun t => c5320 h t _x26 _x5 _x3 _x2
  have h4 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h5 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h6 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h7 : ¬ p 2 3 := fun t => c1684 h _x5 _x3 t h2 _x25 h6
  have h8 : ¬ p 3 5 := fun t => c1656 h _x3 _x2 h2 _x25 h6 t
  have h9 : p 4 6 := Classical.byContradiction (fun t => c2333 h h4 h0 t _x17 h7 h5)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c2381 h h4 h3 h8 _x26 _x17 t)
  exact c1954 h h1 _x5 h6 h10 h2 h9
theorem c5332 (_x17 : ¬ p 2 6) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5320 h t _x26 _x5 _x3 _x2
  have h1 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h2 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 2 4 := Classical.byContradiction (fun t => c5326 h t _x17 _x26 _x5 _x3 _x2)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c5328 h t _x17 _x26 _x5 _x3 _x2)
  have h7 : ¬ p 1 4 := fun t => c5329 h t _x17 _x26 _x5 _x3 _x2
  have h8 : p 1 5 := Classical.byContradiction (fun t => c5330 h t h7 h6 h5 _x17 h0 _x26 h2 _x5 h3 _x3)
  have h9 : ¬ p 4 7 := fun t => c5331 h t _x17 _x26 _x5 _x3 _x2
  have h10 : p 2 7 := Classical.byContradiction (fun t => c5291 h t h9 h7 h5 _x17 h0 _x26 h2 _x5 _x2)
  have h11 : ¬ p 3 4 := fun t => c1696 h _x5 _x3 t h5 h10 h3
  have h12 : ¬ p 4 6 := fun t => c1954 h h6 _x5 h3 h10 h5 t
  have h13 : ¬ p 1 6 := fun t => c1028 h h6 _x2 h10 h3 h8 t
  have h14 : p 3 5 := Classical.byContradiction (fun t => c2533 h h1 h7 h12 _x26 t h2)
  have h15 : p 1 2 := Classical.byContradiction (fun t => c2293 h h1 t _x17 h12 h11 h2)
  have h16 : p 0 7 := Classical.byContradiction (fun t => c1349 h t h4 h12 h13 h0 h2)
  exact c582 h h16 _x3 h14 h8 h15 h10
theorem c5333 (_x11 : ¬ p 1 5) (_x10 : p 1 4) (_x6 : ¬ p 0 6) (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 1 2 := Classical.byContradiction (fun t => c765 h _x6 h2 _x15 t _x11 _x26)
  have h4 : p 4 7 := Classical.byContradiction (fun t => c1479 h _x6 h2 t h0 _x11 _x26)
  exact c844 h _x5 _x2 h3 _x10 h4 h1
theorem c5334 (_x25 : p 4 7) (_x11 : p 1 5) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5332 h t _x26 _x5 _x3 _x2)
  have h1 : ¬ p 4 6 := fun t => c754 h _x5 _x2 h0 t _x10 _x11
  have h2 : ¬ p 1 3 := fun t => c5320 h t _x26 _x5 _x3 _x2
  have h3 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h4 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h5 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h6 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h7 : ¬ p 1 2 := fun t => c844 h _x5 _x2 t _x10 _x25 h5
  have h8 : ¬ p 2 7 := fun t => c874 h _x5 _x2 t _x25 _x10 _x11
  have h9 : p 3 6 := Classical.byContradiction (fun t => c2285 h h3 h7 _x15 h1 t h4)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c2063 h h2 h7 _x15 h1 _x26 t)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c261 h h6 t h2 h4 h8 _x15)
  exact c392 h _x2 h11 _x11 h10 h9 h0
theorem c5335 (_x10 : p 1 4) (_x6 : ¬ p 0 6) (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5332 h t _x26 _x5 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c5320 h t _x26 _x5 _x3 _x2
  have h2 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : p 1 5 := Classical.byContradiction (fun t => c5333 h t _x10 _x6 _x15 _x26 _x5 _x3 _x2)
  have h5 : ¬ p 4 7 := fun t => c5334 h t h4 _x10 _x15 _x26 _x5 _x3 _x2
  have h6 : p 1 6 := Classical.byContradiction (fun t => c1355 h _x6 h3 h5 h2 h1 t)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c2007 h _x6 h3 h5 h2 t _x26)
  exact c440 h _x3 _x2 h0 h6 h4 h7
theorem c5336 (_x6 : ¬ p 0 6) (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5332 h t _x26 _x5 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c5320 h t _x26 _x5 _x3 _x2
  have h2 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h3 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h4 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : ¬ p 1 4 := fun t => c5335 h t _x6 _x15 _x26 _x5 _x3 _x2
  have h7 : p 3 5 := Classical.byContradiction (fun t => c1141 h _x6 h5 h6 h1 t _x26)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1343 h _x6 h5 h6 h2 h3 t)
  have h9 : ¬ p 0 7 := fun t => c1834 h t _x2 h0 h8 h7 h4
  have h10 : ¬ p 2 7 := fun t => c1860 h _x5 _x3 h8 h0 t h4
  have h11 : p 1 6 := Classical.byContradiction (fun t => c975 h h9 _x6 t h6 _x15 h10)
  have h12 : p 1 5 := Classical.byContradiction (fun t => c1437 h h9 _x6 _x26 t h1 h3)
  exact c440 h _x3 _x2 h0 h11 h12 h7
theorem c5337 (_x25 : p 4 7) (_x11 : ¬ p 1 5) (_x6 : p 0 6) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5332 h t _x26 _x5 _x3 _x2)
  have h1 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h2 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : ¬ p 4 6 := fun t => c1908 h _x5 _x2 h0 t _x25 h3
  have h5 : ¬ p 3 4 := fun t => c3714 h _x25 h0 h1 h3 _x11 _x26 t _x6 _x5 _x3 _x2
  exact c2551 h h1 _x11 _x26 h4 h5 h2
theorem c5338 (_x11 : ¬ p 1 5) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c5336 h t _x15 _x26 _x5 _x3 _x2)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5332 h t _x26 _x5 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c5320 h t _x26 _x5 _x3 _x2
  have h3 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h4 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : ¬ p 4 7 := fun t => c5337 h t _x11 h0 _x26 _x5 _x3 _x2
  have h7 : p 4 6 := Classical.byContradiction (fun t => c2515 h _x11 h2 h3 h6 t _x26)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c2241 h _x11 h2 h3 h6 _x15 t)
  have h9 : ¬ p 3 4 := fun t => c1580 h _x5 _x3 t h7 h1 h8
  have h10 : ¬ p 1 2 := fun t => c786 h h0 _x5 h8 t _x10 h7
  have h11 : ¬ p 0 1 := fun t => c694 h _x5 t _x10 h7 h1 h8
  have h12 : p 3 6 := Classical.byContradiction (fun t => c2055 h _x11 h10 _x15 h9 t _x26)
  have h13 : p 2 7 := Classical.byContradiction (fun t => c261 h h5 h11 h2 h3 t _x15)
  exact c1860 h _x5 _x3 h12 h1 h13 h4
theorem c5339 (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c5336 h t _x15 _x26 _x5 _x3 _x2)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5332 h t _x26 _x5 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c5320 h t _x26 _x5 _x3 _x2
  have h3 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h4 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h5 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c5338 h t _x10 _x15 _x26 _x5 _x3 _x2)
  have h7 : ¬ p 4 6 := fun t => c754 h _x5 _x2 h1 t _x10 h6
  have h8 : ¬ p 4 7 := fun t => c5334 h t h6 _x10 _x15 _x26 _x5 _x3 _x2
  have h9 : p 3 5 := Classical.byContradiction (fun t => c2501 h h3 h2 t _x26 h7 h8)
  have h10 : ¬ p 1 2 := fun t => c462 h h0 _x3 h9 h6 t h1
  have h11 : ¬ p 1 6 := fun t => c440 h _x3 _x2 h1 t h6 h9
  exact c5295 h h7 _x15 h10 h0 h11 h1 h2 _x26 h4 h5 _x3
theorem c5340 (_x11 : ¬ p 1 5) (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5339 h t _x15 _x26 _x5 _x3 _x2
  have h1 : p 0 6 := Classical.byContradiction (fun t => c5336 h t _x15 _x26 _x5 _x3 _x2)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c5332 h t _x26 _x5 _x3 _x2)
  have h3 : ¬ p 1 3 := fun t => c5320 h t _x26 _x5 _x3 _x2
  have h4 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h5 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h6 : ¬ p 4 7 := fun t => c5337 h t _x11 h1 _x26 _x5 _x3 _x2
  have h7 : p 4 6 := Classical.byContradiction (fun t => c2515 h _x11 h3 h4 h6 t _x26)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c2537 h _x11 h0 h6 h4 t _x26)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c2241 h _x11 h3 h4 h6 _x15 t)
  have h10 : ¬ p 2 7 := fun t => c1860 h _x5 _x3 h8 h2 t h5
  have h11 : ¬ p 4 5 := fun t => c1544 h _x3 _x2 h9 t h7 h8
  exact c2237 h _x11 h3 h4 h10 _x15 h11
theorem c5341 (_x24 : ¬ p 4 6) (_x11 : p 1 5) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x15 : ¬ p 2 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x13 : ¬ p 1 7) (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2533 h _x13 _x10 _x24 _x26 t _x22)
  have h2 : ¬ p 1 2 := fun t => c462 h _x6 _x3 h1 _x11 t _x17
  have h3 : ¬ p 1 6 := fun t => c440 h _x3 _x2 _x17 t _x11 h1
  exact c5295 h _x24 _x15 h2 _x6 h3 _x17 _x9 _x26 _x22 h0 _x3
theorem c5342 (_x12 : p 1 6) (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c5340 h t _x15 _x26 _x5 _x3 _x2)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5332 h t _x26 _x5 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c5320 h t _x26 _x5 _x3 _x2
  have h3 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h4 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : ¬ p 0 7 := fun t => c1018 h t _x2 h1 _x12 h0 h4
  have h7 : ¬ p 2 3 := fun t => c460 h _x5 _x3 t h1 _x12 h0
  exact c355 h h6 h5 _x15 h7 h2 h3
theorem c5343 (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5332 h t _x26 _x5 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c5320 h t _x26 _x5 _x3 _x2
  have h2 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h3 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h4 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c5336 h t _x15 _x26 _x5 _x3 _x2)
  have h6 : ¬ p 1 4 := fun t => c5339 h t _x15 _x26 _x5 _x3 _x2
  have h7 : p 1 5 := Classical.byContradiction (fun t => c5340 h t _x15 _x26 _x5 _x3 _x2)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c5341 h t h7 h6 h5 _x15 h0 h1 h2 _x26 h3 _x3 _x2)
  have h9 : ¬ p 4 7 := fun t => c1908 h _x5 _x2 h0 h8 t h4
  have h10 : ¬ p 1 6 := fun t => c5342 h t _x15 _x26 _x5 _x3 _x2
  have h11 : p 4 5 := Classical.byContradiction (fun t => c2513 h h10 h1 h3 h9 t _x26)
  have h12 : p 3 5 := Classical.byContradiction (fun t => c2535 h h10 h6 h9 h3 t _x26)
  exact c1556 h _x3 _x2 h0 h8 h11 h12
theorem c5344 (_x10 : p 1 4) (_x6 : ¬ p 0 6) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c5343 h t _x26 _x5 _x3 _x2)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5332 h t _x26 _x5 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c5320 h t _x26 _x5 _x3 _x2
  have h3 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h4 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h5 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h6 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h7 : ¬ p 3 4 := fun t => c4300 h h4 _x26 _x2 h0 t h2 _x10 _x6 _x5 _x3
  have h8 : p 1 5 := Classical.byContradiction (fun t => c4246 h t _x26 h3 h5 h1 h4 h0 h7 h2 _x10 _x6 _x3 _x2)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c1347 h _x6 h6 h7 h4 h3 t)
  have h10 : ¬ p 0 7 := fun t => c854 h t _x2 h0 _x10 h8 h5
  have h11 : ¬ p 4 5 := fun t => c750 h _x5 _x2 h1 h9 _x10 t
  exact c2039 h h10 _x6 _x26 h11 h7 h4
theorem c5345 (_x6 : ¬ p 0 6) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c5343 h t _x26 _x5 _x3 _x2)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5332 h t _x26 _x5 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c5320 h t _x26 _x5 _x3 _x2
  have h3 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h4 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h5 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h6 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h7 : ¬ p 1 4 := fun t => c5344 h t _x6 _x26 _x5 _x3 _x2
  have h8 : p 3 5 := Classical.byContradiction (fun t => c1141 h _x6 h6 h7 h2 t _x26)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c1343 h _x6 h6 h7 h3 h4 t)
  have h10 : ¬ p 4 6 := fun t => c1534 h _x5 _x2 h0 t h9 h8
  have h11 : ¬ p 0 7 := fun t => c1834 h t _x2 h1 h9 h8 h5
  exact c1365 h h11 _x6 h10 h7 h2 h4
theorem c5346 (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c5345 h t _x26 _x5 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5343 h t _x26 _x5 _x3 _x2)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c5332 h t _x26 _x5 _x3 _x2)
  have h3 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h4 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h5 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c4000 h h2 h3 h5 t h1 h4 _x10 _x26 h0 _x5 _x3)
  have h7 : ¬ p 1 6 := fun t => c200 h _x3 _x2 h2 t _x10 h6
  have h8 : ¬ p 2 7 := fun t => c1696 h _x5 _x3 h6 h1 t h5
  have h9 : ¬ p 1 2 := fun t => c222 h h0 _x3 h6 _x10 t h2
  have h10 : ¬ p 3 5 := fun t => c1628 h h0 _x5 t h6 h1 h2
  exact c2369 h h7 h9 h8 h4 h10 _x26
theorem c5347 (_x11 : ¬ p 1 5) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x15 : p 2 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x5 : p 0 5) (_x27 : p 5 7) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 4 7 := fun t => c1956 h _x6 _x5 _x27 t _x15 _x17
  have h1 : p 4 6 := Classical.byContradiction (fun t => c2515 h _x11 _x9 _x22 h0 t _x26)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c2537 h _x11 _x10 h0 _x22 t _x26)
  have h3 : ¬ p 2 7 := fun t => c1954 h _x6 _x5 _x27 t _x15 h1
  exact c4879 h h2 _x10 h1 _x9 _x22 _x17 _x15 _x5 h3 _x3
theorem c5348 (_x24 : ¬ p 4 6) (_x7 : ¬ p 0 7) (_x11 : p 1 5) (_x10 : ¬ p 1 4) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x13 : ¬ p 1 7) (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2533 h _x13 _x10 _x24 _x26 t _x22)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c1349 h _x7 h0 _x24 t _x9 _x22)
  exact c440 h _x3 _x2 _x17 h2 _x11 h1
theorem c5349 (_x26 : ¬ p 5 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : ¬ p 1 7 := fun t => c5297 h t _x26 _x5 _x3 _x2
  have h4 : ¬ p 1 3 := fun t => c5320 h t _x26 _x5 _x3 _x2
  have h5 : p 2 6 := Classical.byContradiction (fun t => c5332 h t _x26 _x5 _x3 _x2)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c5343 h t _x26 _x5 _x3 _x2)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c5345 h t _x26 _x5 _x3 _x2)
  have h8 : ¬ p 1 4 := fun t => c5346 h t _x26 _x5 _x3 _x2
  have h9 : p 1 5 := Classical.byContradiction (fun t => c5347 h t h8 h7 h6 h5 h4 _x26 h0 _x5 h1 _x3)
  have h10 : ¬ p 0 7 := fun t => c3782 h h5 h9 _x26 h1 h6 h0 h4 t h7 _x5 _x2
  have h11 : p 4 6 := Classical.byContradiction (fun t => c5348 h t h10 h9 h8 h5 h4 h3 _x26 h0 _x3 _x2)
  have h12 : ¬ p 2 7 := fun t => c1954 h h7 _x5 h1 t h6 h11
  have h13 : ¬ p 1 6 := fun t => c740 h _x5 _x2 h6 h11 t h9
  have h14 : ¬ p 3 6 := fun t => c4879 h t h8 h11 h4 h0 h5 h6 _x5 h12 _x3
  exact c1341 h h10 h2 h8 h13 h14 h0
theorem c5350 (_x9 : p 1 3) (_x10 : p 1 4) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h3 : ¬ p 4 7 := fun t => c3393 h t h2 h1
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 2 3 := Classical.byContradiction (fun t => c1811 h _x6 h4 h3 h0 t _x17)
  have h6 : ¬ p 1 7 := fun t => c544 h _x5 _x2 h5 _x9 t h1
  have h7 : ¬ p 1 6 := fun t => c424 h _x5 _x2 h5 _x9 t h2
  have h8 : ¬ p 4 6 := fun t => c1108 h _x5 _x3 _x9 _x10 t h2
  have h9 : ¬ p 4 5 := fun t => c62 h _x5 _x2 h5 _x9 _x10 t
  have h10 : p 0 1 := Classical.byContradiction (fun t => c933 h _x6 t h6 h3 _x15 _x17)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c2563 h h6 h7 h8 h9 t h0)
  exact c5302 h h7 h10 h11 _x10 _x15 _x17 h6 h0 h1 h4
theorem c5351 (_x10 : p 1 4) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h3 : ¬ p 4 7 := fun t => c3393 h t h2 h1
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 2 3 := Classical.byContradiction (fun t => c1811 h _x6 h4 h3 h0 t _x17)
  have h6 : ¬ p 1 3 := fun t => c5350 h t _x10 _x6 _x17 _x15 _x5 _x3 _x2
  have h7 : p 1 6 := Classical.byContradiction (fun t => c2323 h t h6 h0 h3 _x15 _x17)
  have h8 : ¬ p 3 4 := fun t => c1120 h _x5 _x3 t _x10 h7 h2
  have h9 : ¬ p 1 2 := fun t => c456 h _x5 _x3 h5 t h7 h2
  exact c237 h _x6 h4 h8 h6 h9 _x17
theorem c5352 (_x9 : p 1 3) (_x10 : ¬ p 1 4) (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h3 : ¬ p 4 7 := fun t => c3393 h t h2 h1
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 2 3 := Classical.byContradiction (fun t => c1811 h _x6 h4 h3 h0 t _x17)
  have h6 : ¬ p 1 7 := fun t => c544 h _x5 _x2 h5 _x9 t h1
  have h7 : p 1 2 := Classical.byContradiction (fun t => c969 h _x6 h4 h3 h6 t _x17)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c959 h _x6 h4 _x10 h6 t _x17)
  exact c568 h _x5 _x3 _x9 h7 h8 h1
theorem c5353 (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h2 : ¬ p 4 7 := fun t => c3393 h t h1 h0
  have h3 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 2 3 := Classical.byContradiction (fun t => c1811 h _x6 h4 h2 h3 t _x17)
  have h6 : ¬ p 1 4 := fun t => c5351 h t _x6 _x17 _x15 _x5 _x3 _x2
  have h7 : ¬ p 1 3 := fun t => c5352 h t h6 _x6 _x17 _x5 _x3 _x2
  have h8 : p 1 6 := Classical.byContradiction (fun t => c2323 h t h7 h3 h2 _x15 _x17)
  have h9 : ¬ p 1 2 := fun t => c456 h _x5 _x3 h5 t h8 h1
  have h10 : p 3 4 := Classical.byContradiction (fun t => c237 h _x6 h4 t h7 h9 _x17)
  have h11 : p 0 7 := Classical.byContradiction (fun t => c977 h t _x6 _x17 h9 h6 h2)
  have h12 : p 4 6 := Classical.byContradiction (fun t => c2295 h h7 h9 _x17 t h2 h3)
  exact c1970 h h11 _x3 h10 h12 h1 h0
theorem c5354 (_x11 : ¬ p 1 5) (_x23 : ¬ p 4 5) (_x24 : ¬ p 4 6) (_x13 : ¬ p 1 7) (_x6 : p 0 6) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x26 : p 5 6) (_x22 : ¬ p 3 7) (_x27 : p 5 7) (_x3 : p 0 3) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2277 h _x13 _x11 _x23 _x15 t _x22)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c2473 h _x13 _x11 _x23 _x24 _x17 t)
  exact c1852 h _x6 _x3 h0 h1 _x27 _x26
theorem c5355 (_x9 : p 1 3) (_x10 : p 1 4) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c5353 h t _x17 _x15 _x5 _x3 _x2)
  have h1 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h2 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : ¬ p 1 7 := fun t => c1396 h h0 _x3 _x9 t h3 h1
  have h5 : ¬ p 4 6 := fun t => c1108 h _x5 _x3 _x9 _x10 t h1
  have h6 : ¬ p 4 5 := fun t => c1106 h h0 _x3 _x9 _x10 t h1
  have h7 : p 1 5 := Classical.byContradiction (fun t => c5354 h t h6 h5 h4 h0 _x17 _x15 h1 h2 h3 _x3)
  have h8 : ¬ p 2 7 := fun t => c564 h _x3 _x2 t h3 h7 _x9
  have h9 : ¬ p 3 4 := fun t => c1118 h h0 _x3 t _x10 h7 h1
  have h10 : p 3 5 := Classical.byContradiction (fun t => c2635 h h8 _x17 h5 h6 t h2)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c2293 h h4 t _x17 h5 h9 h2)
  exact c410 h h0 _x2 h11 _x9 h10 h1
theorem c5356 (_x10 : p 1 4) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c5353 h t _x17 _x15 _x5 _x3 _x2)
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h3 : ¬ p 4 7 := fun t => c3393 h t h2 h1
  have h4 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h5 : ¬ p 1 3 := fun t => c5355 h t _x10 _x17 _x15 _x5 _x3 _x2
  have h6 : ¬ p 1 5 := fun t => c3592 h t h5 h2 h1
  have h7 : p 1 6 := Classical.byContradiction (fun t => c2323 h t h5 h4 h3 _x15 _x17)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c2241 h h6 h5 h4 h3 _x15 t)
  have h9 : ¬ p 4 5 := fun t => c746 h h0 _x2 h8 t _x10 h7
  have h10 : p 2 7 := Classical.byContradiction (fun t => c2237 h h6 h5 h4 t _x15 h9)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c2117 h h6 h5 t _x17 _x15 h9)
  exact c1848 h _x3 _x2 h10 h1 h2 h11
theorem c5357 (_x24 : ¬ p 4 6) (_x11 : ¬ p 1 5) (_x8 : ¬ p 1 2) (_x18 : ¬ p 2 7) (_x13 : ¬ p 1 7) (_x9 : p 1 3) (_x10 : ¬ p 1 4) (_x17 : ¬ p 2 6) (_x25 : ¬ p 4 7) (_x22 : ¬ p 3 7) (_x27 : p 5 7) (_x4 : ¬ p 0 4) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2333 h _x13 _x10 _x24 _x17 t _x22)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c931 h _x4 t _x13 _x18 _x17 _x24)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c967 h t _x4 _x24 _x17 _x8 _x13)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c2469 h _x13 _x11 t _x17 _x24 _x25)
  exact c494 h h2 h1 _x9 h0 h3 _x27
theorem c5358 (_x12 : ¬ p 1 6) (_x24 : p 4 6) (_x11 : ¬ p 1 5) (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x13 : ¬ p 1 7) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x25 : ¬ p 4 7) (_x27 : p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c961 h t _x4 _x15 _x17 _x12 _x13)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c2475 h _x12 _x11 t _x25 _x18 _x17)
  exact c1978 h h0 _x3 _x21 _x24 h1 _x27
theorem c5359 (_x11 : ¬ p 1 5) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c5356 h t _x17 _x15 _x5 _x3 _x2
  have h2 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c5353 h t _x17 _x15 _x5 _x3 _x2)
  have h5 : ¬ p 1 7 := fun t => c1396 h h4 _x3 _x9 t h3 h0
  have h6 : p 3 6 := Classical.byContradiction (fun t => c2325 h h5 h1 _x15 _x17 t h2)
  have h7 : ¬ p 1 2 := fun t => c412 h _x5 _x2 t _x9 h6 h0
  have h8 : ¬ p 2 7 := fun t => c1848 h _x3 _x2 t h3 h0 h6
  have h9 : ¬ p 4 7 := fun t => c3393 h t h0 h3
  have h10 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h11 : p 4 6 := Classical.byContradiction (fun t => c5357 h t _x11 h7 h8 h5 _x9 h1 _x17 h9 h2 h3 h10)
  have h12 : p 1 6 := Classical.byContradiction (fun t => c5358 h t h11 _x11 h8 h6 h5 _x17 _x15 h9 h3 h10 _x3)
  have h13 : ¬ p 2 3 := fun t => c424 h _x5 _x2 t _x9 h12 h0
  have h14 : ¬ p 4 5 := fun t => c1114 h _x5 _x3 _x9 h12 h11 t
  exact c2277 h h5 _x11 h14 _x15 h13 h2
theorem c5360 (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5356 h t _x17 _x15 _x5 _x3 _x2
  have h1 : p 0 6 := Classical.byContradiction (fun t => c5353 h t _x17 _x15 _x5 _x3 _x2)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h3 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h4 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : ¬ p 1 7 := fun t => c1396 h h1 _x3 _x9 t h4 h2
  have h7 : p 3 6 := Classical.byContradiction (fun t => c2325 h h6 h0 _x15 _x17 t h3)
  have h8 : ¬ p 1 2 := fun t => c412 h _x5 _x2 t _x9 h7 h2
  have h9 : p 1 5 := Classical.byContradiction (fun t => c5359 h t _x9 _x17 _x15 _x5 _x3 _x2)
  have h10 : ¬ p 2 3 := fun t => c422 h h1 _x2 t _x9 h9 h2
  have h11 : ¬ p 0 7 := fun t => c1434 h t h1 h7 _x9 h9 h4
  exact c349 h h11 h5 h0 h8 h10 h3
theorem c5361 (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h2 : ¬ p 4 7 := fun t => c3393 h t h1 h0
  have h3 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 0 6 := Classical.byContradiction (fun t => c5353 h t _x17 _x15 _x5 _x3 _x2)
  have h6 : ¬ p 1 4 := fun t => c5356 h t _x17 _x15 _x5 _x3 _x2
  have h7 : ¬ p 1 3 := fun t => c5360 h t _x17 _x15 _x5 _x3 _x2
  have h8 : ¬ p 1 5 := fun t => c3592 h t h7 h1 h0
  have h9 : p 1 6 := Classical.byContradiction (fun t => c2323 h t h7 h3 h2 _x15 _x17)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c2241 h h8 h7 h3 h2 _x15 t)
  have h11 : ¬ p 1 7 := fun t => c1016 h h5 _x2 h10 h0 t h9
  have h12 : p 3 6 := Classical.byContradiction (fun t => c2313 h h11 h7 t _x17 _x15 h2)
  have h13 : ¬ p 2 7 := fun t => c1848 h _x3 _x2 t h0 h1 h12
  have h14 : p 0 1 := Classical.byContradiction (fun t => c261 h h4 t h7 h3 h13 _x15)
  have h15 : p 4 6 := Classical.byContradiction (fun t => c2321 h h6 h7 h3 h13 _x17 t)
  have h16 : p 4 5 := Classical.byContradiction (fun t => c2237 h h8 h7 h3 h13 _x15 t)
  exact c716 h _x2 h14 h9 h15 h16 h10
theorem c5362 (_x9 : p 1 3) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5361 h t _x15 _x5 _x3 _x2)
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h3 : ¬ p 4 7 := fun t => c3393 h t h2 h1
  have h4 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : ¬ p 1 2 := fun t => c448 h _x5 _x3 _x9 t h0 h2
  have h7 : ¬ p 4 6 := fun t => c1108 h _x5 _x3 _x9 _x10 t h2
  have h8 : ¬ p 1 5 := fun t => c444 h _x3 _x2 h0 h2 t _x9
  have h9 : p 3 5 := Classical.byContradiction (fun t => c2181 h h8 h6 _x15 h3 h4 t)
  have h10 : ¬ p 1 6 := fun t => c438 h _x5 _x2 h0 t _x9 h9
  have h11 : p 2 3 := Classical.byContradiction (fun t => c2283 h h10 h6 t h4 h3 h7)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c2287 h h10 h6 _x15 h3 h4 t)
  have h13 : ¬ p 4 5 := fun t => c2100 h _x10 _x9 h11 h0 h2 t
  have h14 : ¬ p 0 7 := fun t => c1826 h t _x2 h11 h12 h2 h1
  have h15 : ¬ p 2 7 := fun t => c1860 h _x5 _x3 h12 h0 t h1
  exact c893 h h14 h5 h13 h8 h6 h15
theorem c5363 (_x6 : ¬ p 0 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c5362 h t _x10 _x15 _x5 _x3 _x2
  have h3 : ¬ p 1 5 := fun t => c3592 h t h2 h1 h0
  have h4 : p 2 6 := Classical.byContradiction (fun t => c5361 h t _x15 _x5 _x3 _x2)
  have h5 : ¬ p 4 7 := fun t => c3393 h t h1 h0
  have h6 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h7 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h8 : p 1 6 := Classical.byContradiction (fun t => c1355 h _x6 h7 h5 h6 h2 t)
  have h9 : ¬ p 1 7 := fun t => c1020 h _x5 _x2 h4 h8 t h0
  have h10 : ¬ p 4 5 := fun t => c750 h _x5 _x2 h4 h8 _x10 t
  have h11 : p 3 6 := Classical.byContradiction (fun t => c1353 h _x6 h7 h5 h9 h2 t)
  have h12 : p 2 7 := Classical.byContradiction (fun t => c2237 h h3 h2 h6 t _x15 h10)
  exact c1860 h _x5 _x3 h11 h4 h12 h0
theorem c5364 (_x13 : p 1 7) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c5363 h t _x10 _x15 _x5 _x3 _x2)
  have h1 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h4 : ¬ p 4 7 := fun t => c3393 h t h3 h2
  have h5 : ¬ p 1 3 := fun t => c5362 h t _x10 _x15 _x5 _x3 _x2
  have h6 : ¬ p 1 5 := fun t => c3592 h t h5 h3 h2
  have h7 : p 2 5 := Classical.byContradiction (fun t => c2241 h h6 h5 h1 h4 _x15 t)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c5361 h t _x15 _x5 _x3 _x2)
  have h9 : ¬ p 4 6 := fun t => c1498 h h0 _x5 h2 _x13 _x10 t
  have h10 : ¬ p 3 4 := fun t => c1240 h _x5 _x3 t _x10 _x13 h2
  have h11 : ¬ p 1 6 := fun t => c1016 h h0 _x2 h7 h2 _x13 t
  have h12 : ¬ p 1 2 := fun t => c1042 h h0 _x5 h2 _x13 t h8
  have h13 : p 2 7 := Classical.byContradiction (fun t => c2297 h h11 h12 t h1 h10 h9)
  have h14 : p 3 6 := Classical.byContradiction (fun t => c2287 h h11 h12 _x15 h4 h1 t)
  exact c1860 h _x5 _x3 h14 h8 h13 h2
theorem c5365 (_x18 : ¬ p 2 7) (_x11 : ¬ p 1 5) (_x9 : ¬ p 1 3) (_x10 : p 1 4) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x26 : p 5 6) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c261 h _x4 t _x9 _x22 _x18 _x15)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c2237 h _x11 _x9 _x22 _x18 _x15 t)
  exact c692 h _x2 h0 _x10 h1 _x26 _x17
theorem c5366 (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5361 h t _x15 _x5 _x3 _x2)
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h3 : ¬ p 4 7 := fun t => c3393 h t h2 h1
  have h4 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : ¬ p 1 3 := fun t => c5362 h t _x10 _x15 _x5 _x3 _x2
  have h7 : ¬ p 1 5 := fun t => c3592 h t h6 h2 h1
  have h8 : p 0 6 := Classical.byContradiction (fun t => c5363 h t _x10 _x15 _x5 _x3 _x2)
  have h9 : ¬ p 1 7 := fun t => c5364 h t _x10 _x15 _x5 _x3 _x2
  have h10 : p 2 7 := Classical.byContradiction (fun t => c5365 h t h7 h6 _x10 h0 _x15 h2 h4 h5 _x2)
  have h11 : ¬ p 3 5 := fun t => c1856 h h8 _x3 t h1 h10 h0
  have h12 : ¬ p 2 3 := fun t => c1852 h h8 _x3 t h10 h1 h2
  exact c2273 h h9 h7 h11 h12 _x15 h3
theorem c5367 (_x9 : p 1 3) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5361 h t _x15 _x5 _x3 _x2)
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h3 : ¬ p 4 7 := fun t => c3393 h t h2 h1
  have h4 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : ¬ p 1 2 := fun t => c448 h _x5 _x3 _x9 t h0 h2
  have h7 : ¬ p 1 5 := fun t => c444 h _x3 _x2 h0 h2 t _x9
  have h8 : p 3 5 := Classical.byContradiction (fun t => c2181 h h7 h6 _x15 h3 h4 t)
  have h9 : ¬ p 1 6 := fun t => c438 h _x5 _x2 h0 t _x9 h8
  have h10 : ¬ p 0 1 := fun t => c380 h _x2 t _x9 h8 h2 h0
  have h11 : p 3 6 := Classical.byContradiction (fun t => c2287 h h9 h6 _x15 h3 h4 t)
  have h12 : p 2 3 := Classical.byContradiction (fun t => c243 h h5 h10 h6 t h4 h3)
  have h13 : ¬ p 2 7 := fun t => c1860 h _x5 _x3 h11 h0 t h1
  have h14 : ¬ p 0 7 := fun t => c1834 h t _x2 h0 h11 h8 h1
  have h15 : ¬ p 1 7 := fun t => c2378 h t _x9 h12 h0 h2 h1
  have h16 : p 0 6 := Classical.byContradiction (fun t => c963 h t h5 _x15 h13 h15 h9)
  have h17 : p 4 5 := Classical.byContradiction (fun t => c821 h h14 h10 h7 t _x15 h13)
  have h18 : p 4 6 := Classical.byContradiction (fun t => c965 h h14 h5 t h9 h6 h13)
  exact c1518 h h16 _x2 h12 h8 h17 h18
theorem c5368 (_x6 : ¬ p 0 6) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h3 : ¬ p 4 7 := fun t => c3393 h t h2 h1
  have h4 : ¬ p 1 3 := fun t => c5367 h t _x15 _x5 _x3 _x2
  have h5 : ¬ p 1 5 := fun t => c3592 h t h4 h2 h1
  have h6 : p 2 5 := Classical.byContradiction (fun t => c2241 h h5 h4 h0 h3 _x15 t)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c5361 h t _x15 _x5 _x3 _x2)
  have h8 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h9 : p 1 6 := Classical.byContradiction (fun t => c1355 h _x6 h8 h3 h0 h4 t)
  have h10 : ¬ p 1 7 := fun t => c1020 h _x5 _x2 h7 h9 t h1
  have h11 : p 3 6 := Classical.byContradiction (fun t => c1353 h _x6 h8 h3 h10 h4 t)
  have h12 : ¬ p 1 2 := fun t => c466 h _x5 _x3 h11 h9 t h6
  have h13 : ¬ p 0 7 := fun t => c1858 h t _x3 h11 h7 h6 h1
  exact c353 h h13 h8 _x15 h12 h4 h0
theorem c5369 (_x13 : p 1 7) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c5368 h t _x15 _x5 _x3 _x2)
  have h1 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h4 : ¬ p 4 7 := fun t => c3393 h t h3 h2
  have h5 : ¬ p 1 3 := fun t => c5367 h t _x15 _x5 _x3 _x2
  have h6 : ¬ p 1 5 := fun t => c3592 h t h5 h3 h2
  have h7 : p 2 5 := Classical.byContradiction (fun t => c2241 h h6 h5 h1 h4 _x15 t)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c5361 h t _x15 _x5 _x3 _x2)
  have h9 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h10 : ¬ p 1 6 := fun t => c1016 h h0 _x2 h7 h2 _x13 t
  have h11 : ¬ p 0 1 := fun t => c1006 h h0 t _x13 h2 h7 h8
  have h12 : ¬ p 1 2 := fun t => c1042 h h0 _x5 h2 _x13 t h8
  have h13 : p 3 6 := Classical.byContradiction (fun t => c2287 h h10 h12 _x15 h4 h1 t)
  have h14 : p 2 7 := Classical.byContradiction (fun t => c261 h h9 h11 h5 h1 t _x15)
  exact c1860 h _x5 _x3 h13 h8 h14 h2
theorem c5370 (_x18 : ¬ p 2 7) (_x16 : p 2 5) (_x11 : ¬ p 1 5) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : p 0 1 := Classical.byContradiction (fun t => c261 h h0 t _x9 _x22 _x18 _x15)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c2251 h _x11 _x10 _x15 _x18 _x22 t)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c2237 h _x11 _x9 _x22 _x18 _x15 t)
  have h4 : ¬ p 1 6 := fun t => c400 h _x3 h1 t _x17 _x16 h2
  have h5 : ¬ p 4 6 := fun t => c1556 h _x3 _x2 _x17 t h3 h2
  exact c2319 h h4 _x9 _x22 _x18 _x15 h5
theorem c5371 (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h2 : ¬ p 4 7 := fun t => c3393 h t h1 h0
  have h3 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h4 : p 2 6 := Classical.byContradiction (fun t => c5361 h t _x15 _x5 _x3 _x2)
  have h5 : ¬ p 1 4 := fun t => c5366 h t _x15 _x5 _x3 _x2
  have h6 : ¬ p 1 3 := fun t => c5367 h t _x15 _x5 _x3 _x2
  have h7 : ¬ p 1 5 := fun t => c3592 h t h6 h1 h0
  have h8 : p 2 5 := Classical.byContradiction (fun t => c2241 h h7 h6 h3 h2 _x15 t)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c5368 h t _x15 _x5 _x3 _x2)
  have h10 : ¬ p 1 7 := fun t => c5369 h t _x15 _x5 _x3 _x2
  have h11 : p 2 7 := Classical.byContradiction (fun t => c5370 h t h8 h7 h6 h5 h4 _x15 h3 _x3 _x2)
  have h12 : ¬ p 3 5 := fun t => c1856 h h9 _x3 t h0 h11 h4
  have h13 : ¬ p 2 3 := fun t => c1852 h h9 _x3 t h11 h0 h1
  exact c2273 h h10 h7 h12 h13 _x15 h2
theorem c5372 (_x10 : p 1 4) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c5371 h t _x5 _x3 _x2)
  have h1 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h2 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : ¬ p 1 7 := fun t => c856 h _x5 _x2 h0 _x10 t h3
  have h5 : ¬ p 1 6 := fun t => c736 h _x5 _x2 h0 _x10 t h1
  have h6 : ¬ p 2 5 := fun t => c90 h _x5 _x3 _x9 _x10 h0 t
  have h7 : ¬ p 3 5 := fun t => c70 h _x5 _x2 h0 _x10 _x9 t
  exact c2415 h h4 h5 _x17 h6 h7 h2
theorem c5374 (_x12 : p 1 6) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c5372 h t _x9 _x17 _x5 _x3 _x2
  have h3 : p 0 6 := Classical.byContradiction (fun t => c5352 h _x9 h2 t _x17 _x5 _x3 _x2)
  have h4 : ¬ p 1 7 := fun t => c1396 h h3 _x3 _x9 t h0 h1
  have h5 : p 2 4 := Classical.byContradiction (fun t => c5371 h t _x5 _x3 _x2)
  have h6 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h7 : ¬ p 2 3 := fun t => c424 h _x5 _x2 t _x9 _x12 h1
  have h8 : ¬ p 4 6 := fun t => c196 h _x3 _x2 h5 t _x12 _x9
  exact c2333 h h4 h2 h8 _x17 h7 h6
theorem c5375 (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c5371 h t _x5 _x3 _x2)
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h3 : ¬ p 4 7 := fun t => c3393 h t h2 h1
  have h4 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h5 : ¬ p 1 4 := fun t => c5372 h t _x9 _x17 _x5 _x3 _x2
  have h6 : p 0 6 := Classical.byContradiction (fun t => c5352 h _x9 h5 t _x17 _x5 _x3 _x2)
  have h7 : ¬ p 1 7 := fun t => c1396 h h6 _x3 _x9 t h1 h2
  have h8 : ¬ p 1 6 := fun t => c5374 h t _x9 _x17 _x5 _x3 _x2
  have h9 : p 2 3 := Classical.byContradiction (fun t => c2339 h h8 h5 h3 h4 t _x17)
  have h10 : ¬ p 4 6 := fun t => c1564 h _x5 _x3 h9 h0 t h2
  have h11 : ¬ p 4 5 := fun t => c1562 h h6 _x3 h9 h0 t h2
  have h12 : ¬ p 2 7 := fun t => c1852 h h6 _x3 h9 t h1 h2
  have h13 : ¬ p 1 5 := fun t => c422 h h6 _x2 h9 _x9 t h2
  exact c2473 h h7 h13 h11 h10 _x17 h12
theorem c5376 (_x18 : ¬ p 2 7) (_x10 : p 1 4) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5371 h t _x5 _x3 _x2)
  have h2 : ¬ p 1 6 := fun t => c736 h _x5 _x2 h1 _x10 t h0
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : ¬ p 1 3 := fun t => c5375 h t _x17 _x5 _x3 _x2
  have h5 : ¬ p 1 5 := fun t => c3592 h t h4 h0 h3
  have h6 : ¬ p 4 7 := fun t => c3393 h t h0 h3
  have h7 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h8 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h9 : ¬ p 3 6 := fun t => c3600 h h1 _x17 _x10 _x3 _x2 t _x18 h5 h6 h0
  have h10 : p 0 1 := Classical.byContradiction (fun t => c923 h h8 t h2 _x17 _x18 h6)
  exact c4904 h h5 h9 _x10 h10 _x17 h7 h1 _x18 h2 _x3
theorem c5377 (_x10 : p 1 4) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5375 h t _x17 _x5 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5371 h t _x5 _x3 _x2)
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h4 : ¬ p 4 7 := fun t => c3393 h t h3 h2
  have h5 : ¬ p 1 7 := fun t => c856 h _x5 _x2 h1 _x10 t h2
  have h6 : ¬ p 1 6 := fun t => c736 h _x5 _x2 h1 _x10 t h3
  have h7 : p 0 6 := Classical.byContradiction (fun t => c5276 h t h0 h5 _x17 h3 h1 _x3 _x2)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c5376 h t _x10 _x17 _x5 _x3 _x2)
  have h9 : ¬ p 3 4 := fun t => c1696 h _x5 _x3 t h1 h8 h2
  have h10 : ¬ p 2 3 := fun t => c1852 h h7 _x3 t h8 h2 h3
  exact c2341 h h5 h6 _x17 h10 h9 h4
theorem c5378 (_x6 : ¬ p 0 6) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5377 h t _x17 _x5 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h3 : ¬ p 1 3 := fun t => c5375 h t _x17 _x5 _x3 _x2
  have h4 : ¬ p 1 5 := fun t => c3592 h t h3 h2 h1
  have h5 : p 2 4 := Classical.byContradiction (fun t => c5371 h t _x5 _x3 _x2)
  have h6 : ¬ p 4 7 := fun t => c3393 h t h2 h1
  have h7 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h8 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h9 : p 1 7 := Classical.byContradiction (fun t => c5276 h _x6 h3 t _x17 h2 h5 _x3 _x2)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c1811 h _x6 h8 h6 h7 t _x17)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c761 h _x6 h8 h0 h4 t _x17)
  have h12 : p 1 6 := Classical.byContradiction (fun t => c1355 h _x6 h8 h6 h7 h3 t)
  have h13 : ¬ p 3 6 := fun t => c2418 h h9 h12 t h10 h11 h1
  have h14 : ¬ p 0 7 := fun t => c1014 h t _x2 h11 h2 h12 h9
  exact c1361 h h14 _x6 h13 h3 h0 h6
theorem c5379 (_x8 : ¬ p 1 2) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c5378 h t _x17 _x5 _x3 _x2)
  have h1 : ¬ p 1 4 := fun t => c5377 h t _x17 _x5 _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h4 : ¬ p 1 3 := fun t => c5375 h t _x17 _x5 _x3 _x2
  have h5 : ¬ p 1 5 := fun t => c3592 h t h4 h3 h2
  have h6 : p 2 4 := Classical.byContradiction (fun t => c5371 h t _x5 _x3 _x2)
  have h7 : ¬ p 4 7 := fun t => c3393 h t h3 h2
  have h8 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h9 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h10 : p 4 6 := Classical.byContradiction (fun t => c2295 h h4 _x8 _x17 t h7 h8)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c2291 h h1 _x8 _x17 t h8 h7)
  have h12 : ¬ p 0 7 := fun t => c1898 h t _x2 h6 h10 h3 h2
  have h13 : ¬ p 2 7 := fun t => c1954 h h0 _x5 h2 t h6 h10
  have h14 : ¬ p 2 5 := fun t => c1594 h _x5 _x3 h11 h10 h6 t
  exact c881 h h12 h9 h1 h5 h14 h13
theorem c5380 (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5377 h t _x17 _x5 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h3 : ¬ p 1 3 := fun t => c5375 h t _x17 _x5 _x3 _x2
  have h4 : ¬ p 1 5 := fun t => c3592 h t h3 h2 h1
  have h5 : p 2 4 := Classical.byContradiction (fun t => c5371 h t _x5 _x3 _x2)
  have h6 : ¬ p 4 7 := fun t => c3393 h t h2 h1
  have h7 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h8 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h9 : p 4 6 := Classical.byContradiction (fun t => c2321 h h0 h3 h7 _x18 _x17 t)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c2315 h h0 h3 t _x17 _x18 h6)
  have h11 : ¬ p 0 7 := fun t => c1898 h t _x2 h5 h9 h2 h1
  have h12 : ¬ p 2 5 := fun t => c1594 h _x5 _x3 h10 h9 h5 t
  exact c881 h h11 h8 h0 h4 h12 _x18
theorem c5381 (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c5371 h t _x5 _x3 _x2)
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h3 : ¬ p 4 7 := fun t => c3393 h t h2 h1
  have h4 : p 0 6 := Classical.byContradiction (fun t => c5378 h t _x17 _x5 _x3 _x2)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c5379 h t _x17 _x5 _x3 _x2)
  have h6 : ¬ p 1 7 := fun t => c1012 h h4 _x2 h5 t h1 h2
  have h7 : p 2 7 := Classical.byContradiction (fun t => c5380 h t _x17 _x5 _x3 _x2)
  have h8 : ¬ p 3 4 := fun t => c1696 h _x5 _x3 t h0 h7 h1
  have h9 : ¬ p 2 3 := fun t => c1852 h h4 _x3 t h7 h1 h2
  have h10 : ¬ p 1 6 := fun t => c1044 h h4 _x5 h1 h7 h5 t
  exact c2341 h h6 h10 _x17 h9 h8 h3
theorem c5382 (_x10 : p 1 4) (_x9 : p 1 3) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5381 h t _x5 _x3 _x2)
  have h1 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h2 : ¬ p 1 2 := fun t => c448 h _x5 _x3 _x9 t h0 h1
  have h3 : p 2 4 := Classical.byContradiction (fun t => c5371 h t _x5 _x3 _x2)
  have h4 : ¬ p 3 4 := fun t => c1576 h _x5 _x3 t h3 h0 h1
  have h5 : ¬ p 1 6 := fun t => c736 h _x5 _x2 h3 _x10 t h1
  have h6 : ¬ p 3 5 := fun t => c2116 h _x10 _x9 t h1 h0 h3
  have h7 : ¬ p 2 5 := fun t => c90 h _x5 _x3 _x9 _x10 h3 t
  have h8 : ¬ p 4 6 := fun t => c1108 h _x5 _x3 _x9 _x10 t h1
  exact c2065 h h5 h2 h7 h6 h4 h8
theorem c5383 (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x9 : p 1 3) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5382 h t _x9 _x5 _x3 _x2
  have h1 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c5381 h t _x5 _x3 _x2)
  have h3 : ¬ p 1 5 := fun t => c444 h _x3 _x2 h2 h1 t _x9
  have h4 : ¬ p 1 2 := fun t => c448 h _x5 _x3 _x9 t h2 h1
  have h5 : p 2 4 := Classical.byContradiction (fun t => c5371 h t _x5 _x3 _x2)
  have h6 : ¬ p 3 4 := fun t => c1576 h _x5 _x3 t h5 h2 h1
  have h7 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h8 : ¬ p 4 7 := fun t => c3393 h t h1 h7
  have h9 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h10 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h11 : p 1 6 := Classical.byContradiction (fun t => c971 h _x6 h10 h8 _x18 h4 t)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c2259 h h3 h0 h6 h9 _x18 t)
  exact c436 h _x3 _x2 h12 h1 h11 _x9
theorem c5384 (_x6 : ¬ p 0 6) (_x9 : p 1 3) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5382 h t _x9 _x5 _x3 _x2
  have h1 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c5381 h t _x5 _x3 _x2)
  have h3 : ¬ p 1 5 := fun t => c444 h _x3 _x2 h2 h1 t _x9
  have h4 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h5 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h6 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h7 : p 2 7 := Classical.byContradiction (fun t => c5383 h t _x6 _x9 _x5 _x3 _x2)
  have h8 : ¬ p 3 6 := fun t => c1860 h _x5 _x3 t h2 h7 h5
  exact c2907 h h6 h4 h2 _x9 h8 h3 h0 h7 _x6 h1
theorem c5385 (_x18 : ¬ p 2 7) (_x11 : ¬ p 1 5) (_x8 : ¬ p 1 2) (_x9 : p 1 3) (_x19 : ¬ p 3 4) (_x17 : p 2 6) (_x25 : ¬ p 4 7) (_x26 : p 5 6) (_x22 : ¬ p 3 7) (_x4 : ¬ p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c249 h _x4 t _x8 _x18 _x22 _x19)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2201 h _x11 _x8 _x18 _x25 _x19 t)
  exact c380 h _x2 h0 _x9 h1 _x26 _x17
theorem c5386 (_x9 : p 1 3) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5371 h t _x5 _x3 _x2)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c5381 h t _x5 _x3 _x2)
  have h3 : ¬ p 3 4 := fun t => c1576 h _x5 _x3 t h1 h2 h0
  have h4 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h5 : ¬ p 4 7 := fun t => c3393 h t h0 h4
  have h6 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h7 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h8 : ¬ p 1 2 := fun t => c448 h _x5 _x3 _x9 t h2 h0
  have h9 : ¬ p 1 5 := fun t => c444 h _x3 _x2 h2 h0 t _x9
  have h10 : p 0 6 := Classical.byContradiction (fun t => c5384 h t _x9 _x5 _x3 _x2)
  have h11 : ¬ p 1 7 := fun t => c1396 h h10 _x3 _x9 t h4 h0
  have h12 : p 2 7 := Classical.byContradiction (fun t => c5385 h t h9 h8 _x9 h3 h2 h5 h0 h6 h7 _x2)
  have h13 : ¬ p 4 6 := fun t => c1954 h h10 _x5 h4 h12 h1 t
  have h14 : ¬ p 3 6 := fun t => c1860 h _x5 _x3 t h2 h12 h4
  have h15 : ¬ p 3 5 := fun t => c1856 h h10 _x3 t h4 h12 h2
  exact c2541 h h11 h9 h15 h14 h13 h5
theorem c5387 (_x10 : p 1 4) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c5386 h t _x5 _x3 _x2
  have h3 : ¬ p 1 5 := fun t => c3592 h t h2 h1 h0
  have h4 : p 2 6 := Classical.byContradiction (fun t => c5381 h t _x5 _x3 _x2)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c5371 h t _x5 _x3 _x2)
  have h6 : ¬ p 4 7 := fun t => c3393 h t h1 h0
  have h7 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h8 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h9 : ¬ p 1 6 := fun t => c736 h _x5 _x2 h5 _x10 t h1
  have h10 : ¬ p 0 1 := fun t => c688 h _x5 t _x10 h5 h4 h1
  have h11 : p 3 5 := Classical.byContradiction (fun t => c1203 h h8 h10 h3 t h7 h6)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c1307 h h8 h10 h9 t h7 h6)
  have h13 : ¬ p 4 6 := fun t => c1536 h _x3 _x2 h5 t h1 h11
  have h14 : ¬ p 0 7 := fun t => c1834 h t _x2 h4 h12 h11 h0
  exact c1349 h h14 h8 h13 h9 h2 h7
theorem c5388 (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5387 h t _x5 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h3 : ¬ p 1 3 := fun t => c5386 h t _x5 _x3 _x2
  have h4 : ¬ p 1 5 := fun t => c3592 h t h3 h2 h1
  have h5 : p 2 6 := Classical.byContradiction (fun t => c5381 h t _x5 _x3 _x2)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c5371 h t _x5 _x3 _x2)
  have h7 : ¬ p 4 7 := fun t => c3393 h t h2 h1
  have h8 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h9 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h10 : ¬ p 4 5 := fun t => c1590 h _x5 _x3 _x21 h5 h6 t
  have h11 : ¬ p 0 7 := fun t => c4451 h t h7 _x21 h3 _x18 h1 h5 h0 _x3 _x2
  exact c1277 h h11 h9 h10 h4 h3 h8
theorem c5389 (_x6 : ¬ p 0 6) (_x21 : ¬ p 3 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5386 h t _x5 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5381 h t _x5 _x3 _x2)
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h4 : ¬ p 4 7 := fun t => c3393 h t h3 h2
  have h5 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h6 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h7 : p 1 6 := Classical.byContradiction (fun t => c1355 h _x6 h6 h4 h5 h0 t)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c1353 h _x6 h6 h4 t h0 _x21)
  exact c1020 h _x5 _x2 h1 h7 h8 h2
theorem c5391 (_x24 : ¬ p 4 6) (_x13 : ¬ p 1 7) (_x6 : p 0 6) (_x21 : ¬ p 3 6) (_x11 : ¬ p 1 5) (_x17 : p 2 6) (_x15 : p 2 4) (_x25 : ¬ p 4 7) (_x22 : ¬ p 3 7) (_x3 : p 0 3) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c2541 h _x13 _x11 t _x21 _x24 _x25)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c2545 h _x13 _x11 t _x24 _x21 _x22)
  exact c1586 h _x6 _x3 h0 h1 _x15 _x17
theorem c5392 (_x24 : p 4 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5387 h t _x5 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h3 : ¬ p 1 3 := fun t => c5386 h t _x5 _x3 _x2
  have h4 : ¬ p 1 5 := fun t => c3592 h t h3 h2 h1
  have h5 : p 2 4 := Classical.byContradiction (fun t => c5371 h t _x5 _x3 _x2)
  have h6 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h7 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h8 : ¬ p 0 7 := fun t => c1898 h t _x2 h5 _x24 h2 h1
  have h9 : ¬ p 3 5 := fun t => c1536 h _x3 _x2 h5 _x24 h2 t
  exact c1265 h h8 h7 h0 h4 h9 h6
theorem c5393 (_x6 : ¬ p 0 6) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 6 := fun t => c5392 h t _x5 _x3 _x2
  have h1 : ¬ p 1 4 := fun t => c5387 h t _x5 _x3 _x2
  have h2 : ¬ p 1 3 := fun t => c5386 h t _x5 _x3 _x2
  have h3 : p 2 6 := Classical.byContradiction (fun t => c5381 h t _x5 _x3 _x2)
  have h4 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h6 : ¬ p 4 7 := fun t => c3393 h t h5 h4
  have h7 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h8 : p 3 6 := Classical.byContradiction (fun t => c5389 h _x6 t _x5 _x3 _x2)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1365 h t _x6 h0 h1 h2 h7)
  have h10 : ¬ p 2 7 := fun t => c1860 h _x5 _x3 h8 h3 t h4
  exact c4451 h h9 h6 h8 h2 h10 h4 h3 h1 _x3 _x2
theorem c5394 (_x18 : ¬ p 2 7) (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c5393 h t _x5 _x3 _x2)
  have h1 : ¬ p 4 6 := fun t => c5392 h t _x5 _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h4 : ¬ p 1 3 := fun t => c5386 h t _x5 _x3 _x2
  have h5 : ¬ p 1 5 := fun t => c3592 h t h4 h3 h2
  have h6 : p 2 6 := Classical.byContradiction (fun t => c5381 h t _x5 _x3 _x2)
  have h7 : p 2 4 := Classical.byContradiction (fun t => c5371 h t _x5 _x3 _x2)
  have h8 : ¬ p 4 7 := fun t => c3393 h t h3 h2
  have h9 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h10 : ¬ p 3 6 := fun t => c5388 h t _x18 _x5 _x3 _x2
  have h11 : p 1 2 := Classical.byContradiction (fun t => c2303 h h4 t _x18 h8 h1 h10)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c5391 h h1 t h0 h10 h5 h6 h7 h8 h9 _x3)
  exact c1042 h h0 _x5 h2 h12 h11 h6
theorem c5395 (_x5 : p 0 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 3 7 := fun t => c5277 h t _x5 _x3 _x2
  have h3 : p 5 6 := Classical.byContradiction (fun t => c5349 h t _x5 _x3 _x2)
  have h4 : ¬ p 4 7 := fun t => c3393 h t h3 h0
  have h5 : p 2 4 := Classical.byContradiction (fun t => c5371 h t _x5 _x3 _x2)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c5381 h t _x5 _x3 _x2)
  have h7 : ¬ p 1 3 := fun t => c5386 h t _x5 _x3 _x2
  have h8 : ¬ p 1 5 := fun t => c3592 h t h7 h3 h0
  have h9 : ¬ p 1 4 := fun t => c5387 h t _x5 _x3 _x2
  have h10 : ¬ p 4 6 := fun t => c5392 h t _x5 _x3 _x2
  have h11 : p 0 6 := Classical.byContradiction (fun t => c5393 h t _x5 _x3 _x2)
  have h12 : p 2 7 := Classical.byContradiction (fun t => c5394 h t _x5 _x3 _x2)
  have h13 : ¬ p 3 6 := fun t => c1860 h _x5 _x3 t h6 h12 h0
  have h14 : ¬ p 3 5 := fun t => c1856 h h11 _x3 t h0 h12 h6
  have h15 : ¬ p 2 3 := fun t => c1852 h h11 _x3 t h12 h0 h3
  have h16 : p 2 5 := Classical.byContradiction (fun t => c2147 h h8 h9 h10 h13 h15 t)
  have h17 : p 1 7 := Classical.byContradiction (fun t => c5391 h h10 t h11 h13 h8 h6 h5 h4 h2 _x3)
  have h18 : p 1 6 := Classical.byContradiction (fun t => c2543 h t h8 h14 h2 h4 h10)
  have h19 : p 0 7 := Classical.byContradiction (fun t => c1265 h t h1 h9 h8 h14 h2)
  exact c1034 h h19 _x5 h16 h6 h18 h17
theorem c5396 (_x21 : p 3 6) (_x11 : p 1 5) (_x12 : p 1 6) (_x18 : ¬ p 2 7) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x22 : p 3 7) (_x5 : ¬ p 0 5) (_x27 : p 5 7) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c3393 h _x25 t _x27
  have h1 : ¬ p 4 6 := fun t => c2532 h _x11 _x10 t _x21 _x22 _x27
  have h2 : ¬ p 0 7 := fun t => c1330 h t _x3 _x21 _x12 _x10 _x25
  exact c1951 h h2 _x5 h0 h1 _x15 _x18
theorem c5397 (_x10 : p 1 4) (_x6 : ¬ p 0 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x9 : p 1 3) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 5 6 := fun t => c3393 h _x25 t h0
  have h2 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 2 7 := fun t => c324 h _x3 _x2 t _x25 _x10 _x9
  have h5 : ¬ p 1 2 := fun t => c296 h _x3 _x2 t _x10 _x25 _x22
  have h6 : p 1 6 := Classical.byContradiction (fun t => c767 h h2 h3 _x15 h5 t h1)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c765 h _x6 h3 _x15 h5 t h1)
  have h8 : ¬ p 3 6 := fun t => c5396 h t h7 h6 h4 _x10 _x15 _x25 _x22 h2 h0 _x3
  have h9 : p 3 5 := Classical.byContradiction (fun t => c1603 h h2 h3 _x15 _x17 h8 t)
  have h10 : ¬ p 0 7 := fun t => c1246 h t _x3 h9 h7 _x10 _x25
  have h11 : ¬ p 4 6 := fun t => c2504 h h6 _x9 h9 h0 _x25 t
  exact c1951 h h10 h2 h1 h11 _x15 h4
theorem c5398 (_x6 : ¬ p 0 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x9 : p 1 3) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 5 6 := fun t => c3393 h _x25 t h0
  have h2 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 1 4 := fun t => c5397 h t _x6 _x15 _x25 _x9 _x22 _x17 _x3 _x2
  have h5 : p 1 2 := Classical.byContradiction (fun t => c759 h h2 h3 h4 t _x17 h1)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c783 h _x6 h2 t h4 _x15 _x17)
  exact c536 h _x3 _x2 h5 h6 h0 _x22
theorem c5399 (_x10 : p 1 4) (_x6 : p 0 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x22 : p 3 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 5 6 := fun t => c3393 h _x25 t h0
  have h2 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 1 2 := fun t => c296 h _x3 _x2 t _x10 _x25 _x22
  have h5 : ¬ p 1 6 := fun t => c1340 h _x6 _x3 _x22 _x25 _x10 t
  exact c767 h h2 h3 _x15 h4 h5 h1
theorem c5400 (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x9 : p 1 3) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 5 6 := fun t => c3393 h _x25 t h0
  have h2 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : p 0 6 := Classical.byContradiction (fun t => c5398 h t _x15 _x25 _x9 _x22 _x17 _x3 _x2)
  have h5 : ¬ p 1 4 := fun t => c5399 h t h4 _x15 _x25 _x22 _x3 _x2
  have h6 : p 1 2 := Classical.byContradiction (fun t => c759 h h2 h3 h5 t _x17 h1)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c687 h h2 t h5 _x15 _x17 h1)
  have h8 : ¬ p 1 5 := fun t => c536 h _x3 _x2 h6 t h0 _x22
  have h9 : ¬ p 2 5 := fun t => c504 h _x2 h7 _x9 _x22 h0 t
  have h10 : ¬ p 4 6 := fun t => c1300 h h4 h7 _x9 _x22 _x25 t
  have h11 : p 1 6 := Classical.byContradiction (fun t => c771 h h2 h3 _x15 _x17 t h8)
  have h12 : ¬ p 2 7 := fun t => c644 h h4 _x2 t _x22 _x9 h11
  have h13 : p 1 7 := Classical.byContradiction (fun t => c883 h h2 h3 h5 t h12 h9)
  have h14 : ¬ p 3 5 := fun t => c540 h _x3 _x2 h6 h13 h0 t
  have h15 : ¬ p 2 3 := fun t => c632 h h4 _x2 t _x22 h13 h11
  exact c1617 h h2 h3 h10 _x17 h15 h14
theorem c5401 (_x25 : p 4 7) (_x9 : p 1 3) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : ¬ p 5 6 := fun t => c3393 h _x25 t h1
  have h4 : p 2 4 := Classical.byContradiction (fun t => c5400 h t _x25 _x9 _x22 _x17 _x3 _x2)
  have h5 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h4 t h1 _x22
  have h6 : ¬ p 1 7 := fun t => c316 h _x3 _x2 h4 _x25 t _x9
  have h7 : ¬ p 0 1 := fun t => c264 h _x2 t _x9 _x22 _x25 h4
  have h8 : p 1 2 := Classical.byContradiction (fun t => c683 h h2 h7 t _x17 h3 h5)
  have h9 : ¬ p 0 7 := fun t => c326 h t _x3 _x9 h8 h4 _x25
  have h10 : ¬ p 1 4 := fun t => c296 h _x3 _x2 h8 t _x25 _x22
  have h11 : p 4 6 := Classical.byContradiction (fun t => c1495 h h9 h0 h3 t h10 h6)
  have h12 : p 1 6 := Classical.byContradiction (fun t => c1469 h h9 h2 h5 h3 t h6)
  exact c196 h _x3 _x2 h4 h11 h12 _x9
theorem c5402 (_x26 : ¬ p 5 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x9 : p 1 3) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 7 := fun t => c5401 h t _x9 _x22 _x17 _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : p 2 7 := Classical.byContradiction (fun t => c1937 h h1 h3 h0 t _x17 _x26)
  have h5 : ¬ p 1 5 := fun t => c564 h _x3 _x2 h4 h2 t _x9
  have h6 : p 1 6 := Classical.byContradiction (fun t => c771 h h1 h3 _x15 _x17 t h5)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c705 h h3 t h5 _x26 _x17 _x15)
  have h8 : ¬ p 0 6 := fun t => c644 h t _x2 h4 _x22 _x9 h6
  have h9 : ¬ p 3 4 := fun t => c272 h _x2 h7 _x10 t _x22 h4
  have h10 : ¬ p 3 5 := fun t => c500 h _x2 h7 _x9 t h2 h4
  exact c1627 h h8 h1 h10 h9 _x15 _x17
theorem c5403 (_x11 : ¬ p 1 5) (_x6 : ¬ p 0 6) (_x24 : ¬ p 4 6) (_x26 : p 5 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 1 6 := Classical.byContradiction (fun t => c771 h h0 h2 _x15 _x17 t _x11)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c781 h _x6 h0 _x11 t _x15 _x24)
  have h5 : ¬ p 3 4 := fun t => c2524 h h3 _x10 t _x22 h1 _x26
  have h6 : ¬ p 3 5 := fun t => c420 h _x3 _x2 h4 h3 _x26 t
  exact c1627 h _x6 h0 h6 h5 _x15 _x17
theorem c5404 (_x6 : ¬ p 0 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x9 : p 1 3) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : p 5 6 := Classical.byContradiction (fun t => c5402 h t _x10 _x15 _x9 _x22 _x17 _x3 _x2)
  have h2 : ¬ p 4 6 := fun t => c2520 h _x10 _x9 _x22 h0 h1 t
  have h3 : ¬ p 4 7 := fun t => c5401 h t _x9 _x22 _x17 _x3 _x2
  have h4 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h5 : p 1 5 := Classical.byContradiction (fun t => c5403 h t _x6 h2 h1 _x10 _x15 _x22 _x17 _x3 _x2)
  have h6 : ¬ p 2 7 := fun t => c564 h _x3 _x2 t h0 h5 _x9
  have h7 : ¬ p 1 2 := fun t => c536 h _x3 _x2 t h5 h0 _x22
  have h8 : p 4 5 := Classical.byContradiction (fun t => c1947 h _x6 h4 t h3 h6 _x17)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c915 h _x6 t h7 h6 h3 h2)
  exact c1196 h _x3 h9 _x10 h8 h0 _x22
theorem c5405 (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x9 : p 1 3) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 5 6 := Classical.byContradiction (fun t => c5402 h t _x10 _x15 _x9 _x22 _x17 _x3 _x2)
  have h4 : ¬ p 4 6 := fun t => c2520 h _x10 _x9 _x22 h1 h3 t
  have h5 : p 0 6 := Classical.byContradiction (fun t => c5404 h t _x10 _x15 _x9 _x22 _x17 _x3 _x2)
  have h6 : ¬ p 2 3 := fun t => c1828 h h5 _x2 t _x22 h1 h3
  have h7 : ¬ p 0 1 := fun t => c1372 h h5 t _x9 _x22 h1 h3
  have h8 : ¬ p 4 5 := fun t => c1106 h h5 _x3 _x9 _x10 t h3
  have h9 : p 3 5 := Classical.byContradiction (fun t => c1617 h h0 h2 h4 _x17 h6 t)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c681 h h0 h7 t _x17 h4 h8)
  exact c410 h h5 _x2 h10 _x9 h9 h3
theorem c5406 (_x18 : p 2 7) (_x15 : ¬ p 2 4) (_x9 : p 1 3) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5405 h t _x15 _x9 _x22 _x17 _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 1 5 := fun t => c564 h _x3 _x2 _x18 h2 t _x9
  have h5 : p 1 6 := Classical.byContradiction (fun t => c771 h h1 h3 _x15 _x17 t h4)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c783 h t h1 h4 h0 _x15 _x17)
  exact c644 h h6 _x2 _x18 _x22 _x9 h5
theorem c5407 (_x6 : ¬ p 0 6) (_x18 : ¬ p 2 7) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x25 : ¬ p 4 7) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : p 5 6 := Classical.byContradiction (fun t => c1937 h h0 h1 _x25 _x18 _x17 t)
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c783 h _x6 h0 t _x10 _x15 _x17)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c1947 h _x6 h0 t _x25 _x18 _x17)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c959 h _x6 h1 _x10 t _x18 _x17)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c919 h _x6 t _x10 _x25 _x18 _x17)
  have h8 : ¬ p 1 2 := fun t => c536 h _x3 _x2 t h4 h3 _x22
  have h9 : ¬ p 3 4 := fun t => c1224 h _x3 h7 h6 h3 h5 t
  have h10 : ¬ p 3 6 := fun t => c1392 h _x3 h7 h6 h3 h2 t
  have h11 : ¬ p 1 6 := fun t => c1384 h _x3 h7 t h2 h3 _x22
  exact c2301 h h11 h8 _x18 _x25 h9 h10
theorem c5408 (_x15 : ¬ p 2 4) (_x9 : p 1 3) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 7 := fun t => c5401 h t _x9 _x22 _x17 _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 1 4 := fun t => c5405 h t _x15 _x9 _x22 _x17 _x3 _x2
  have h5 : ¬ p 2 7 := fun t => c5406 h t _x15 _x9 _x22 _x17 _x3 _x2
  have h6 : p 5 6 := Classical.byContradiction (fun t => c1937 h h1 h3 h0 h5 _x17 t)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c5407 h t h5 h4 _x15 h0 _x22 _x17 _x3 _x2)
  have h8 : ¬ p 0 1 := fun t => c1372 h h7 t _x9 _x22 h2 h6
  have h9 : ¬ p 1 7 := fun t => c1396 h h7 _x3 _x9 t h2 h6
  have h10 : p 2 5 := Classical.byContradiction (fun t => c833 h h1 h8 h9 h0 _x15 t)
  have h11 : p 1 6 := Classical.byContradiction (fun t => c923 h h3 h8 t _x17 h5 h0)
  exact c436 h _x3 _x2 h10 h6 h11 _x9
theorem c5409 (_x10 : p 1 4) (_x9 : p 1 3) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5408 h t _x9 _x22 _x17 _x3 _x2)
  have h2 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h1 t h0 _x22
  have h3 : ¬ p 4 7 := fun t => c5401 h t _x9 _x22 _x17 _x3 _x2
  have h4 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h5 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h1 _x10 t _x22
  have h6 : ¬ p 0 7 := fun t => c310 h t _x2 h1 _x10 _x9 _x22
  have h7 : ¬ p 2 5 := fun t => c2244 h _x10 _x9 _x22 h0 t h1
  have h8 : p 4 6 := Classical.byContradiction (fun t => c1941 h h6 h4 h7 _x17 t h3)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c2487 h h5 t _x17 h7 h2 h3)
  exact c196 h _x3 _x2 h1 h8 h9 _x9
theorem c5410 (_x6 : ¬ p 0 6) (_x26 : ¬ p 5 6) (_x10 : ¬ p 1 4) (_x25 : ¬ p 4 7) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 2 7 := Classical.byContradiction (fun t => c1937 h h1 h2 _x25 t _x17 _x26)
  have h4 : ¬ p 1 5 := fun t => c564 h _x3 _x2 h3 h0 t _x9
  have h5 : p 2 5 := Classical.byContradiction (fun t => c761 h _x6 h2 _x10 h4 t _x17)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c1479 h _x6 h2 _x25 t h4 _x26)
  exact c556 h _x3 _x2 h5 h0 h6 _x9
theorem c5411 (_x26 : ¬ p 5 6) (_x9 : p 1 3) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5409 h t _x9 _x22 _x17 _x3 _x2
  have h1 : ¬ p 4 7 := fun t => c5401 h t _x9 _x22 _x17 _x3 _x2
  have h2 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 2 7 := Classical.byContradiction (fun t => c1937 h h2 h4 h1 t _x17 _x26)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c5410 h t _x26 h0 h1 _x9 _x17 _x3 _x2)
  have h7 : ¬ p 1 6 := fun t => c644 h h6 _x2 h5 _x22 _x9 t
  have h8 : p 2 5 := Classical.byContradiction (fun t => c763 h h2 h4 h0 h7 _x17 t)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c1481 h h2 h4 h1 t h7 _x26)
  exact c556 h _x3 _x2 h8 h3 h9 _x9
theorem c5412 (_x6 : ¬ p 0 6) (_x26 : p 5 6) (_x10 : ¬ p 1 4) (_x23 : ¬ p 4 5) (_x25 : ¬ p 4 7) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 2 7 := Classical.byContradiction (fun t => c1947 h _x6 h0 _x23 _x25 t _x17)
  have h4 : ¬ p 1 5 := fun t => c564 h _x3 _x2 h3 h1 t _x9
  have h5 : p 2 5 := Classical.byContradiction (fun t => c761 h _x6 h2 _x10 h4 t _x17)
  have h6 : ¬ p 1 6 := fun t => c436 h _x3 _x2 h5 _x26 t _x9
  have h7 : ¬ p 1 7 := fun t => c556 h _x3 _x2 h5 h1 t _x9
  exact c1491 h _x6 h0 _x23 _x25 h7 h6
theorem c5413 (_x12 : ¬ p 1 6) (_x9 : p 1 3) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c5411 h t _x9 _x22 _x17 _x3 _x2)
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : ¬ p 4 7 := fun t => c5401 h t _x9 _x22 _x17 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c5408 h t _x9 _x22 _x17 _x3 _x2)
  have h4 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h3 t h1 _x22
  have h5 : ¬ p 1 4 := fun t => c5409 h t _x9 _x22 _x17 _x3 _x2
  have h6 : p 0 6 := Classical.byContradiction (fun t => c5412 h t h0 h5 h4 h2 _x9 _x17 _x3 _x2)
  have h7 : ¬ p 0 1 := fun t => c1372 h h6 t _x9 _x22 h1 h0
  have h8 : ¬ p 2 3 := fun t => c1828 h h6 _x2 t _x22 h1 h0
  have h9 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h10 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h11 : p 2 7 := Classical.byContradiction (fun t => c923 h h10 h7 _x12 _x17 t h2)
  have h12 : p 3 5 := Classical.byContradiction (fun t => c397 h h9 h7 _x12 _x17 h8 t)
  exact c1842 h h6 _x2 h11 _x22 h12 h0
theorem c5414 (_x9 : p 1 3) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : ¬ p 4 7 := fun t => c5401 h t _x9 _x22 _x17 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c5408 h t _x9 _x22 _x17 _x3 _x2)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c5411 h t _x9 _x22 _x17 _x3 _x2)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c5413 h t _x9 _x22 _x17 _x3 _x2)
  have h6 : ¬ p 2 5 := fun t => c436 h _x3 _x2 t h4 h5 _x9
  have h7 : ¬ p 0 7 := fun t => c1394 h t _x3 _x9 h5 h4 h1
  have h8 : ¬ p 4 6 := fun t => c196 h _x3 _x2 h3 t h5 _x9
  exact c1941 h h7 h0 h6 _x17 h8 h2
theorem c5415 (_x15 : ¬ p 2 4) (_x10 : p 1 4) (_x25 : p 4 7) (_x9 : ¬ p 1 3) (_x22 : p 3 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 2 := fun t => c296 h _x3 _x2 t _x10 _x25 _x22
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : ¬ p 5 6 := fun t => c3393 h _x25 t h1
  have h3 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 0 6 := fun t => c5399 h _x10 t _x15 _x25 _x22 _x3 _x2
  have h6 : p 1 6 := Classical.byContradiction (fun t => c767 h h3 h4 _x15 h0 t h2)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c113 h h3 h4 _x15 h0 _x9 t)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c233 h h5 h4 _x15 h0 _x9 t)
  exact c2540 h h6 _x10 _x25 h1 h7 h8
theorem c5416 (_x10 : p 1 4) (_x25 : p 4 7) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 5 6 := fun t => c3393 h _x25 t h0
  have h2 : ¬ p 1 3 := fun t => c5414 h t _x22 _x17 _x3 _x2
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 1 2 := fun t => c296 h _x3 _x2 t _x10 _x25 _x22
  have h5 : p 2 4 := Classical.byContradiction (fun t => c5415 h t _x10 _x25 h2 _x22 _x3 _x2)
  have h6 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h5 t h0 _x22
  have h7 : ¬ p 3 5 := fun t => c1656 h _x3 _x2 h5 _x25 h0 t
  have h8 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h5 _x10 t _x22
  have h9 : p 3 4 := Classical.byContradiction (fun t => c2087 h h2 h4 _x17 h1 h6 t)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c683 h h3 t h4 _x17 h1 h6)
  have h11 : p 2 7 := Classical.byContradiction (fun t => c2381 h h8 h2 h7 h1 _x17 t)
  exact c272 h _x2 h10 _x10 h9 _x22 h11
theorem c5417 (_x15 : ¬ p 2 4) (_x11 : ¬ p 1 5) (_x10 : ¬ p 1 4) (_x25 : p 4 7) (_x9 : ¬ p 1 3) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x5 : ¬ p 0 5) (_x27 : p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c3393 h _x25 t _x27
  have h1 : p 1 2 := Classical.byContradiction (fun t => c759 h _x5 _x4 _x10 t _x17 h0)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c687 h _x5 t _x10 _x15 _x17 h0)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c2115 h _x10 _x9 t h0 _x17 _x15)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c771 h _x5 _x4 _x15 _x17 t _x11)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c783 h t _x5 _x11 _x10 _x15 _x17)
  have h6 : ¬ p 2 5 := fun t => c488 h _x3 h2 h1 t _x27 _x22
  have h7 : ¬ p 4 6 := fun t => c1312 h _x3 h2 h4 t _x25 _x22
  have h8 : ¬ p 1 7 := fun t => c1400 h h5 _x3 h3 _x27 t h4
  have h9 : ¬ p 2 7 := fun t => c492 h _x3 h2 h1 t _x27 h3
  exact c2461 h h8 _x10 h7 h0 h6 h9
theorem c5418 (_x25 : p 4 7) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5414 h t _x22 _x17 _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 5 6 := fun t => c3393 h _x25 t h2
  have h5 : ¬ p 1 4 := fun t => c5416 h t _x25 _x22 _x17 _x3 _x2
  have h6 : p 3 6 := Classical.byContradiction (fun t => c1143 h h1 h3 h5 h0 t h4)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c759 h h1 h3 h5 t _x17 h4)
  have h8 : ¬ p 1 5 := fun t => c536 h _x3 _x2 h7 t h2 _x22
  have h9 : p 2 4 := Classical.byContradiction (fun t => c5417 h t h8 h5 _x25 h0 _x22 _x17 h1 h2 h3 _x3)
  have h10 : ¬ p 3 5 := fun t => c1656 h _x3 _x2 h9 _x25 h2 t
  have h11 : ¬ p 0 6 := fun t => c1760 h t _x2 h9 _x25 _x22 h6
  exact c1141 h h11 h3 h5 h0 h10 h4
theorem c5419 (_x12 : ¬ p 1 6) (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 1 5 := Classical.byContradiction (fun t => c771 h h0 h2 _x15 _x17 _x12 t)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c767 h h0 h2 _x15 t _x12 _x26)
  exact c536 h _x3 _x2 h4 h3 h1 _x22
theorem c5420 (_x11 : ¬ p 1 5) (_x6 : ¬ p 0 6) (_x7 : p 0 7) (_x15 : ¬ p 2 4) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x9 : ¬ p 1 3) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x4 : ¬ p 0 4) (_x2 : p 0 2) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c765 h _x6 _x4 _x15 t _x11 _x26)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2103 h _x11 _x9 t _x15 _x17 _x26)
  exact c294 h _x7 _x2 h0 _x10 h1 _x22
theorem c5421 (_x6 : ¬ p 0 6) (_x15 : ¬ p 2 4) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 7 := fun t => c5418 h t _x22 _x17 _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1949 h t h1 _x26 _x17 _x15 h0)
  have h3 : ¬ p 1 3 := fun t => c5414 h t _x22 _x17 _x3 _x2
  have h4 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : p 1 5 := Classical.byContradiction (fun t => c5420 h t _x6 h2 _x15 _x10 _x26 h3 _x22 _x17 h5 _x2)
  have h7 : ¬ p 1 2 := fun t => c536 h _x3 _x2 t h6 h4 _x22
  have h8 : ¬ p 3 4 := fun t => c1238 h h2 _x3 t _x10 h6 h4
  exact c237 h _x6 h5 h8 h3 h7 _x17
theorem c5422 (_x15 : ¬ p 2 4) (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 7 := fun t => c5418 h t _x22 _x17 _x3 _x2
  have h1 : ¬ p 1 3 := fun t => c5414 h t _x22 _x17 _x3 _x2
  have h2 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c1949 h t h2 _x26 _x17 _x15 h0)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c5419 h t _x15 _x26 _x22 _x17 _x3 _x2)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c5421 h t _x15 _x10 _x26 _x22 _x17 _x3 _x2)
  have h7 : ¬ p 1 5 := fun t => c1412 h h6 _x3 _x22 h3 t h5
  have h8 : ¬ p 3 4 := fun t => c1360 h h4 h6 h5 _x10 t _x22
  exact c2103 h h7 h1 h8 _x15 _x17 _x26
theorem c5423 (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h1 : ¬ p 4 7 := fun t => c5418 h t _x22 _x17 _x3 _x2
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 2 7 := Classical.byContradiction (fun t => c1937 h h0 h2 h1 t _x17 _x26)
  have h4 : ¬ p 1 3 := fun t => c5414 h t _x22 _x17 _x3 _x2
  have h5 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c5422 h t _x10 _x26 _x22 _x17 _x3 _x2)
  have h7 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h6 t h5 _x22
  have h8 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h6 _x10 t _x22
  have h9 : ¬ p 0 1 := fun t => c268 h _x3 t _x10 h6 h3 _x22
  have h10 : p 3 6 := Classical.byContradiction (fun t => c2509 h h8 h4 t _x26 h7 h1)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c2437 h h8 t _x17 _x26 h7 h1)
  have h12 : p 4 6 := Classical.byContradiction (fun t => c1459 h h0 h9 h8 h1 t _x26)
  exact c176 h _x3 _x2 h11 _x10 h12 h10
theorem c5424 (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 1 4 := fun t => c5423 h t _x26 _x22 _x17 _x3 _x2
  have h3 : p 1 2 := Classical.byContradiction (fun t => c759 h h0 h1 h2 t _x17 _x26)
  have h4 : ¬ p 1 3 := fun t => c5414 h t _x22 _x17 _x3 _x2
  have h5 : p 3 6 := Classical.byContradiction (fun t => c1143 h h0 h1 h2 h4 t _x26)
  have h6 : ¬ p 4 7 := fun t => c5418 h t _x22 _x17 _x3 _x2
  have h7 : p 2 7 := Classical.byContradiction (fun t => c1937 h h0 h1 h6 t _x17 _x26)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1949 h t h0 _x26 _x17 _x15 h6)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c5419 h t _x15 _x26 _x22 _x17 _x3 _x2)
  exact c654 h h8 _x3 h5 h9 h3 h7
theorem c5425 (_x6 : ¬ p 0 6) (_x11 : ¬ p 1 5) (_x8 : p 1 2) (_x10 : ¬ p 1 4) (_x26 : ¬ p 5 6) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : p 3 5 := Classical.byContradiction (fun t => c1141 h _x6 h1 _x10 _x9 t _x26)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c1479 h _x6 h1 _x25 t _x11 _x26)
  exact c540 h _x3 _x2 _x8 h3 h0 h2
theorem c5426 (_x26 : ¬ p 5 6) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 7 := fun t => c5418 h t _x22 _x17 _x3 _x2
  have h1 : ¬ p 1 3 := fun t => c5414 h t _x22 _x17 _x3 _x2
  have h2 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 2 7 := Classical.byContradiction (fun t => c1937 h h2 h4 h0 t _x17 _x26)
  have h6 : ¬ p 1 4 := fun t => c5423 h t _x26 _x22 _x17 _x3 _x2
  have h7 : p 3 6 := Classical.byContradiction (fun t => c1143 h h2 h4 h6 h1 t _x26)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c759 h h2 h4 h6 t _x17 _x26)
  have h9 : ¬ p 1 5 := fun t => c536 h _x3 _x2 h8 t h3 _x22
  have h10 : p 2 4 := Classical.byContradiction (fun t => c5424 h t _x26 _x22 _x17 _x3 _x2)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c5425 h t h9 h8 h6 _x26 h0 h1 _x3 _x2)
  have h12 : ¬ p 4 6 := fun t => c1792 h h11 _x3 _x22 h5 h10 t
  have h13 : ¬ p 3 5 := fun t => c1846 h h11 _x2 h5 h3 t h7
  have h14 : ¬ p 0 1 := fun t => c604 h h11 t h8 h5 _x22 h7
  exact c1063 h h4 h14 h1 h13 _x26 h12
theorem c5427 (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c5414 h t _x22 _x17 _x3 _x2
  have h2 : p 5 6 := Classical.byContradiction (fun t => c5426 h t _x22 _x17 _x3 _x2)
  have h3 : ¬ p 1 5 := fun t => c3592 h t h1 h2 h0
  have h4 : ¬ p 4 7 := fun t => c5418 h t _x22 _x17 _x3 _x2
  have h5 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h6 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h7 : p 1 6 := Classical.byContradiction (fun t => c771 h h5 h6 _x15 _x17 t h3)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c115 h h5 h6 _x15 t h1 h3)
  have h9 : ¬ p 0 1 := fun t => c1384 h _x3 t h7 h2 h0 _x22
  have h10 : ¬ p 1 2 := fun t => c2356 h h7 t h8 _x22 h0 h2
  have h11 : p 3 6 := Classical.byContradiction (fun t => c141 h h6 h9 h1 t _x17 _x15)
  have h12 : p 2 7 := Classical.byContradiction (fun t => c899 h h5 h6 h4 t h10 h3)
  exact c1848 h _x3 _x2 h12 h0 h2 h11
theorem c5428 (_x13 : ¬ p 1 7) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c5427 h t _x22 _x17 _x3 _x2)
  have h1 : p 5 6 := Classical.byContradiction (fun t => c5426 h t _x22 _x17 _x3 _x2)
  have h2 : ¬ p 4 7 := fun t => c5418 h t _x22 _x17 _x3 _x2
  have h3 : ¬ p 1 3 := fun t => c5414 h t _x22 _x17 _x3 _x2
  have h4 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h5 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h6 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h7 : p 3 5 := Classical.byContradiction (fun t => c1281 h h4 h6 h2 _x13 h3 t)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c5276 h t h3 _x13 _x17 h1 h0 _x3 _x2)
  have h9 : ¬ p 4 6 := fun t => c1536 h _x3 _x2 h0 t h1 h7
  have h10 : ¬ p 2 3 := fun t => c1828 h h8 _x2 t _x22 h5 h1
  exact c2305 h _x13 h3 h10 _x17 h9 h2
theorem c5429 (_x6 : ¬ p 0 6) (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c5427 h t _x22 _x17 _x3 _x2)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c5428 h t _x22 _x17 _x3 _x2)
  have h2 : ¬ p 1 4 := fun t => c312 h _x3 _x2 h0 t h1 _x22
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h0 t h3 _x22
  have h5 : p 5 6 := Classical.byContradiction (fun t => c5426 h t _x22 _x17 _x3 _x2)
  have h6 : ¬ p 4 7 := fun t => c5418 h t _x22 _x17 _x3 _x2
  have h7 : ¬ p 1 3 := fun t => c5414 h t _x22 _x17 _x3 _x2
  have h8 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h9 : p 3 6 := Classical.byContradiction (fun t => c1173 h _x6 h8 h4 h2 h7 t)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c1947 h _x6 h8 h4 h6 t _x17)
  exact c1848 h _x3 _x2 h10 h3 h5 h9
theorem c5430 (_x22 : p 3 7) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : ¬ p 1 3 := fun t => c5414 h t _x22 _x17 _x3 _x2
  have h4 : p 5 6 := Classical.byContradiction (fun t => c5426 h t _x22 _x17 _x3 _x2)
  have h5 : ¬ p 1 5 := fun t => c3592 h t h3 h4 h1
  have h6 : p 2 4 := Classical.byContradiction (fun t => c5427 h t _x22 _x17 _x3 _x2)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c5428 h t _x22 _x17 _x3 _x2)
  have h8 : ¬ p 1 4 := fun t => c312 h _x3 _x2 h6 t h7 _x22
  have h9 : p 0 6 := Classical.byContradiction (fun t => c5429 h t _x22 _x17 _x3 _x2)
  have h10 : ¬ p 2 3 := fun t => c1828 h h9 _x2 t _x22 h1 h4
  have h11 : ¬ p 1 2 := fun t => c1012 h h9 _x2 t h7 h1 h4
  have h12 : p 2 5 := Classical.byContradiction (fun t => c111 h h0 h2 h8 h3 h10 t)
  have h13 : p 3 4 := Classical.byContradiction (fun t => c119 h h0 h2 t h10 h11 h5)
  exact c1574 h h9 _x3 h13 h6 h12 h4
theorem c5431 (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5430 h t _x17 _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 2 7 := fun t => c324 h _x3 _x2 t _x25 _x10 _x9
  have h5 : p 3 5 := Classical.byContradiction (fun t => c1723 h h1 h3 _x15 h4 h0 t)
  have h6 : ¬ p 0 1 := fun t => c1200 h _x3 t _x10 _x25 h2 h5
  have h7 : p 1 5 := Classical.byContradiction (fun t => c705 h h3 h6 t _x26 _x17 _x15)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c1003 h h1 h6 t h4 _x17 _x26)
  have h9 : ¬ p 0 7 := fun t => c1246 h t _x3 h5 h7 _x10 _x25
  have h10 : ¬ p 2 5 := fun t => c556 h _x3 _x2 t h2 h8 _x9
  have h11 : p 3 6 := Classical.byContradiction (fun t => c1797 h h9 h3 _x15 _x17 t h0)
  have h12 : p 1 6 := Classical.byContradiction (fun t => c997 h h9 h6 t _x26 h10 h4)
  exact c2540 h h12 _x10 _x25 h2 h5 h11
theorem c5432 (_x6 : ¬ p 0 6) (_x1 : p 0 1) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5430 h t _x17 _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : p 1 5 := Classical.byContradiction (fun t => c783 h _x6 h1 t _x10 _x15 _x17)
  have h5 : ¬ p 2 7 := fun t => c564 h _x3 _x2 t h2 h4 _x9
  have h6 : ¬ p 3 4 := fun t => c1212 h _x3 _x1 h4 h2 _x25 t
  exact c1803 h _x6 h3 h6 h0 h5 _x17
end A5.SixCert
