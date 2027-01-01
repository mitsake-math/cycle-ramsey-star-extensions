import A5SevenCircS08
namespace A5.SevenCirc
variable {p:P} (h:Bad p)
include h
theorem c2328 (_x6 : p 0 6) (_x14 : p 2 5) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 6) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2327 h t _x14 _x3 _x15 _x1 _x21)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h2 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h3 : ¬ p 1 2 := fun t => c121 h _x6 _x1 t _x14 _x21
  have h4 : ¬ p 1 3 := fun t => c757 h _x6 _x1 t h0 _x14 _x21
  have h5 : ¬ p 0 4 := fun t => c1197 h _x6 t h1 h0 _x14 _x21
  exact c712 h h5 _x3 h4 h3 _x15 h2
theorem c2329 (_x7 : ¬ p 1 2) (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 6) (_x10 : ¬ p 1 5) (_x16 : p 3 4) (_x1 : p 0 1) (_x20 : ¬ p 4 6) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c442 h _x10 _x7 _x15 _x20 t)
  have h1 : p 0 5 := Classical.byContradiction (fun t => c142 h _x6 t _x10 _x7 _x15)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c70 h _x6 _x3 t _x7 _x15)
  exact c145 h h1 _x1 h2 _x16 h0
theorem c2330 (_x8 : p 1 3) (_x7 : p 1 2) (_x12 : p 2 3) (_x14 : p 2 5) (_x3 : ¬ p 0 3) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : ¬ p 4 5 := fun t => c371 h _x8 _x7 _x14 t h0
  have h3 : ¬ p 3 6 := fun t => c415 h _x8 _x7 _x14 _x21 t
  have h4 : ¬ p 0 5 := fun t => c29 h t _x1 _x8 _x12 _x14
  exact c346 h h4 _x3 h3 h1 h2
theorem c2331 (_x14 : p 2 5) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 6) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 1 5 := fun t => c2325 h t _x1 _x21
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h2 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2327 h t _x14 _x3 _x15 _x1 _x21)
  have h4 : ¬ p 0 6 := fun t => c2328 h t _x14 _x3 _x15 _x1 _x21
  have h5 : p 1 2 := Classical.byContradiction (fun t => c2329 h t h4 _x3 _x15 h0 h1 _x1 h2)
  have h6 : ¬ p 1 3 := fun t => c2330 h t h5 h3 _x14 _x3 _x1 _x21
  have h7 : p 1 4 := Classical.byContradiction (fun t => c182 h h4 _x3 h6 t h2)
  have h8 : ¬ p 1 6 := fun t => c1317 h t h7 h1 h3 _x14 _x21
  have h9 : ¬ p 0 4 := fun t => c1 h t _x1 h5 h3 h1
  exact c184 h h9 _x3 h6 h8 h2
theorem c2332 (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 6) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 1 5 := fun t => c2325 h t _x1 _x21
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : ¬ p 2 5 := fun t => c2331 h t _x3 _x15 _x1 _x21
  have h3 : p 1 4 := Classical.byContradiction (fun t => c452 h h0 t h1 _x15 h2)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c2329 h t _x6 _x3 _x15 h0 h4 _x1 h1)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c306 h _x6 _x3 t h2 _x15)
  have h7 : ¬ p 0 5 := fun t => c149 h t _x1 h3 h4 h6
  have h8 : ¬ p 1 6 := fun t => c469 h t h3 h4 h6 _x21
  have h9 : p 0 4 := Classical.byContradiction (fun t => c332 h h7 t h1 _x15 h2)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c842 h _x6 _x3 t h2 h0 h8)
  exact c1 h h9 _x1 h5 h10 h4
theorem c2333 (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 6) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 1 5 := fun t => c2325 h t _x1 _x21
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h2 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h3 : ¬ p 2 5 := fun t => c2331 h t _x3 _x15 _x1 _x21
  have h4 : p 1 4 := Classical.byContradiction (fun t => c452 h h0 t h2 _x15 h3)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c2332 h t _x3 _x15 _x1 _x21)
  have h6 : ¬ p 4 5 := fun t => c217 h h5 _x1 h4 t _x21
  have h7 : ¬ p 3 6 := fun t => c173 h h5 _x1 h4 h1 t
  have h8 : p 2 3 := Classical.byContradiction (fun t => c490 h h3 t h7 h2 h6)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c1136 h _x3 t h3 h6 h2 h7)
  exact c11 h h9 _x1 h4 h1 h8
theorem c2334 (_x6 : p 0 6) (_x14 : ¬ p 2 5) (_x15 : ¬ p 2 6) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 1 5 := fun t => c2325 h t _x1 _x21
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : p 1 4 := Classical.byContradiction (fun t => c452 h h0 t h1 _x15 _x14)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c2333 h t _x15 _x1 _x21)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h5 : ¬ p 1 6 := fun t => c185 h _x6 h3 h4 h2 t
  have h6 : ¬ p 4 5 := fun t => c217 h _x6 _x1 h2 t _x21
  have h7 : p 2 4 := Classical.byContradiction (fun t => c454 h h5 h0 _x14 t h1)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c442 h h0 t _x15 h1 h6)
  exact c3 h h3 _x1 h8 h7 h4
theorem c2335 (_x19 : ¬ p 4 5) (_x6 : ¬ p 0 6) (_x14 : ¬ p 2 5) (_x3 : p 0 3) (_x15 : ¬ p 2 6) (_x10 : ¬ p 1 5) (_x16 : p 3 4) (_x20 : ¬ p 4 6) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c452 h _x10 t _x20 _x15 _x14)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c442 h _x10 t _x15 _x20 _x19)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c318 h _x6 t _x14 _x19 _x20)
  exact c15 h _x3 h2 h1 h0 _x16
theorem c2336 (_x14 : ¬ p 2 5) (_x15 : ¬ p 2 6) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c2333 h t _x15 _x1 _x21)
  have h1 : ¬ p 1 5 := fun t => c2325 h t _x1 _x21
  have h2 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h3 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h4 : p 1 4 := Classical.byContradiction (fun t => c452 h h1 t h3 _x15 _x14)
  have h5 : ¬ p 0 6 := fun t => c2334 h t _x14 _x15 _x1 _x21
  have h6 : p 4 5 := Classical.byContradiction (fun t => c2335 h t h5 _x14 h0 _x15 h1 h2 h3)
  have h7 : ¬ p 1 6 := fun t => c1031 h h0 _x1 t _x21 h6 h2
  have h8 : ¬ p 3 5 := fun t => c151 h h0 _x1 h4 h6 t
  have h9 : ¬ p 3 6 := fun t => c1003 h h0 _x1 h4 h6 _x21 t
  have h10 : p 2 4 := Classical.byContradiction (fun t => c454 h h7 h1 _x14 t h3)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c414 h h7 t _x14 h8 h9)
  exact c3 h h0 _x1 h11 h10 h2
theorem c2337 (_x19 : p 4 5) (_x9 : p 1 4) (_x15 : ¬ p 2 6) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2336 h t _x15 _x1 _x21)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c2333 h t _x15 _x1 _x21)
  have h2 : ¬ p 1 5 := fun t => c2325 h t _x1 _x21
  have h3 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h4 : ¬ p 1 2 := fun t => c515 h h1 _x1 t h0 _x19 h3
  have h5 : ¬ p 3 5 := fun t => c151 h h1 _x1 _x9 _x19 t
  have h6 : ¬ p 3 6 := fun t => c1003 h h1 _x1 _x9 _x19 _x21 t
  exact c418 h h2 h4 _x15 h6 h5
theorem c2338 (_x9 : p 1 4) (_x15 : ¬ p 2 6) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2336 h t _x15 _x1 _x21)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c2333 h t _x15 _x1 _x21)
  have h2 : ¬ p 1 5 := fun t => c2325 h t _x1 _x21
  have h3 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h4 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h5 : ¬ p 4 5 := fun t => c2337 h t _x9 _x15 _x1 _x21
  have h6 : p 1 2 := Classical.byContradiction (fun t => c442 h h2 t _x15 h4 h5)
  have h7 : ¬ p 0 2 := fun t => c15 h h1 t h6 _x9 h3
  have h8 : ¬ p 0 5 := fun t => c605 h t h1 h3 _x9 h6 h0
  exact c322 h h8 h7 _x15 h4 h5
theorem c2339 (_x19 : ¬ p 4 5) (_x13 : ¬ p 2 4) (_x15 : ¬ p 2 6) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2336 h t _x15 _x1 _x21)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c2333 h t _x15 _x1 _x21)
  have h2 : ¬ p 1 5 := fun t => c2325 h t _x1 _x21
  have h3 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h4 : p 1 2 := Classical.byContradiction (fun t => c442 h h2 t _x15 h3 _x19)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c456 h t h2 _x19 _x13 _x15)
  have h6 : ¬ p 3 5 := fun t => c27 h h1 _x1 h4 h0 t
  have h7 : ¬ p 2 3 := fun t => c789 h h1 _x1 h5 _x21 h0 t
  exact c486 h _x15 h7 h6 _x19 h3
theorem c2340 (_x6 : ¬ p 0 6) (_x15 : ¬ p 2 6) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 1 4 := fun t => c2338 h t _x15 _x1 _x21
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2336 h t _x15 _x1 _x21)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c2333 h t _x15 _x1 _x21)
  have h3 : ¬ p 1 5 := fun t => c2325 h t _x1 _x21
  have h4 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h5 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h6 : p 0 5 := Classical.byContradiction (fun t => c238 h _x6 t h3 h0 h5)
  have h7 : ¬ p 2 4 := fun t => c257 h h6 h2 h4 t h1
  have h8 : p 4 5 := Classical.byContradiction (fun t => c2339 h t h7 _x15 _x1 _x21)
  have h9 : ¬ p 1 2 := fun t => c515 h h2 _x1 t h1 h8 h4
  have h10 : ¬ p 0 2 := fun t => c251 h h2 t h1 h8 h4
  exact c110 h _x6 h10 h9 h0 h5
theorem c2341 (_x15 : ¬ p 2 6) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 1 5 := fun t => c2325 h t _x1 _x21
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h2 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h3 : p 0 3 := Classical.byContradiction (fun t => c2333 h t _x15 _x1 _x21)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c2336 h t _x15 _x1 _x21)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c2340 h t _x15 _x1 _x21)
  have h6 : ¬ p 1 2 := fun t => c121 h h5 _x1 t h4 _x21
  have h7 : ¬ p 4 5 := fun t => c337 h h5 h3 h1 t _x21
  exact c442 h h0 h6 _x15 h2 h7
theorem c2342 (_x6 : p 0 6) (_x7 : ¬ p 1 2) (_x19 : ¬ p 4 5) (_x14 : p 2 5) (_x3 : p 0 3) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c2341 h t _x1 _x21)
  have h1 : ¬ p 1 5 := fun t => c2325 h t _x1 _x21
  have h2 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h3 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h4 : ¬ p 2 4 := fun t => c281 h _x6 _x3 h2 t h0
  have h5 : ¬ p 2 3 := fun t => c301 h _x6 _x3 t _x14 _x21
  have h6 : ¬ p 3 5 := fun t => c305 h _x6 _x3 t _x14 h0
  have h7 : p 3 6 := Classical.byContradiction (fun t => c1246 h h1 _x7 h4 h3 t h6)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c364 h t _x7 h5 h6 _x19)
  exact c173 h _x6 _x1 h8 h2 h7
theorem c2343 (_x7 : ¬ p 1 2) (_x19 : ¬ p 4 5) (_x14 : p 2 5) (_x3 : p 0 3) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c2341 h t _x1 _x21)
  have h1 : ¬ p 1 5 := fun t => c2325 h t _x1 _x21
  have h2 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h3 : ¬ p 0 6 := fun t => c2342 h t _x7 _x19 _x14 _x3 _x1 _x21
  have h4 : p 0 2 := Classical.byContradiction (fun t => c918 h h3 t _x7 h1 _x19 h2)
  have h5 : ¬ p 3 5 := fun t => c299 h _x3 h4 h0 _x21 t
  have h6 : ¬ p 1 6 := fun t => c131 h h4 _x1 t _x21 _x14
  have h7 : ¬ p 3 6 := fun t => c295 h _x3 h4 _x14 _x21 t
  have h8 : p 0 4 := Classical.byContradiction (fun t => c354 h h3 t _x19 h5 h7)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c462 h h6 t h5 _x19 h2)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c474 h h6 t _x19 h5 h7)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c1230 h h6 _x7 t h5 _x19 h2)
  exact c17 h h8 h4 h11 h9 h10
theorem c2344 (_x19 : ¬ p 4 5) (_x14 : p 2 5) (_x3 : p 0 3) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c2341 h t _x1 _x21)
  have h1 : ¬ p 1 5 := fun t => c2325 h t _x1 _x21
  have h2 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h3 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h4 : p 1 2 := Classical.byContradiction (fun t => c2343 h t _x19 _x14 _x3 _x1 _x21)
  have h5 : ¬ p 0 5 := fun t => c123 h t _x1 h4 h0 _x21
  have h6 : ¬ p 3 5 := fun t => c27 h _x3 _x1 h4 _x14 t
  have h7 : ¬ p 3 6 := fun t => c51 h _x3 _x1 h4 h0 t
  have h8 : ¬ p 2 4 := fun t => c3 h _x3 _x1 h4 t h2
  have h9 : ¬ p 0 6 := fun t => c121 h t _x1 h4 _x14 _x21
  have h10 : p 1 4 := Classical.byContradiction (fun t => c238 h h9 h5 h1 t h3)
  have h11 : p 0 2 := Classical.byContradiction (fun t => c1126 h h5 t h8 h3 h7 h6)
  have h12 : p 2 3 := Classical.byContradiction (fun t => c1222 h h9 h5 _x19 h8 t h7)
  exact c11 h h11 _x1 h10 h2 h12
theorem c2345 (_x14 : p 2 5) (_x3 : p 0 3) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c2341 h t _x1 _x21)
  have h1 : ¬ p 1 5 := fun t => c2325 h t _x1 _x21
  have h2 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h3 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h4 : p 4 5 := Classical.byContradiction (fun t => c2344 h t _x14 _x3 _x1 _x21)
  have h5 : ¬ p 1 6 := fun t => c1547 h _x3 _x1 t h0 _x14 h4 h2
  have h6 : ¬ p 3 6 := fun t => c503 h h0 _x14 h4 h2 t
  have h7 : ¬ p 0 2 := fun t => c1151 h _x3 t h0 _x21 h4 h2
  have h8 : ¬ p 0 6 := fun t => c1169 h t _x3 h2 h4 _x14 h0
  have h9 : ¬ p 1 2 := fun t => c1391 h _x3 _x1 t h0 _x21 h4 h2
  have h10 : ¬ p 2 3 := fun t => c481 h h0 t h2 h4 _x21
  have h11 : p 0 4 := Classical.byContradiction (fun t => c268 h t h7 h10 h6 h3)
  have h12 : p 3 5 := Classical.byContradiction (fun t => c798 h h8 h7 h9 h1 t h6)
  have h13 : p 1 4 := Classical.byContradiction (fun t => c110 h h8 h7 h9 t h3)
  have h14 : p 1 3 := Classical.byContradiction (fun t => c66 h h8 h7 h10 t h5)
  have h15 : p 0 5 := Classical.byContradiction (fun t => c812 h t h7 h10 h6 h5 h1)
  exact c165 h h15 h11 h13 h14 h12
theorem c2346 (_x19 : p 4 5) (_x3 : p 0 3) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 2 5 := fun t => c2345 h t _x3 _x1 _x21
  have h1 : p 2 6 := Classical.byContradiction (fun t => c2341 h t _x1 _x21)
  have h2 : ¬ p 1 5 := fun t => c2325 h t _x1 _x21
  have h3 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h4 : ¬ p 0 2 := fun t => c1151 h _x3 t h1 _x21 _x19 h3
  have h5 : ¬ p 0 6 := fun t => c337 h t _x3 h3 _x19 _x21
  have h6 : ¬ p 1 6 := fun t => c1031 h _x3 _x1 t _x21 _x19 h3
  exact c138 h h5 h4 h0 h2 h6
theorem c2347 (_x11 : ¬ p 1 6) (_x19 : ¬ p 4 5) (_x14 : ¬ p 2 5) (_x3 : p 0 3) (_x10 : ¬ p 1 5) (_x16 : p 3 4) (_x1 : p 0 1) (_x20 : ¬ p 4 6) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c454 h _x11 _x10 _x14 t _x20)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c438 h _x11 t _x14 _x19 _x20)
  exact c3 h _x3 _x1 h1 h0 _x16
theorem c2348 (_x2 : p 0 2) (_x12 : ¬ p 2 3) (_x11 : p 1 6) (_x19 : ¬ p 4 5) (_x14 : ¬ p 2 5) (_x3 : p 0 3) (_x15 : p 2 6) (_x16 : p 3 4) : False := by
  have h0 : ¬ p 1 4 := fun t => c703 h _x3 _x2 _x15 _x11 t _x16
  have h1 : ¬ p 1 3 := fun t => c67 h _x3 _x2 _x15 _x11 t
  exact c376 h h0 h1 _x12 _x14 _x19
theorem c2349 (_x3 : p 0 3) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c2341 h t _x1 _x21)
  have h1 : ¬ p 1 5 := fun t => c2325 h t _x1 _x21
  have h2 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h3 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h4 : ¬ p 2 5 := fun t => c2345 h t _x3 _x1 _x21
  have h5 : ¬ p 4 5 := fun t => c2346 h t _x3 _x1 _x21
  have h6 : p 1 6 := Classical.byContradiction (fun t => c2347 h t h5 h4 _x3 h1 h2 _x1 h3)
  have h7 : ¬ p 2 3 := fun t => c57 h _x3 _x1 h6 h0 t
  have h8 : ¬ p 2 4 := fun t => c663 h _x3 _x1 h6 h0 t h2
  have h9 : ¬ p 0 2 := fun t => c2348 h t h7 h6 h5 h4 _x3 h0 h2
  have h10 : ¬ p 3 5 := fun t => c203 h _x3 _x1 h6 _x21 t
  have h11 : p 3 6 := Classical.byContradiction (fun t => c490 h h4 h7 t h3 h5)
  have h12 : p 1 4 := Classical.byContradiction (fun t => c382 h h1 t h8 h7 h10)
  have h13 : p 0 6 := Classical.byContradiction (fun t => c318 h t h9 h4 h5 h3)
  exact c173 h h13 _x1 h12 h2 h11
theorem c2350 (_x2 : ¬ p 0 2) (_x6 : p 0 6) (_x11 : p 1 6) (_x19 : ¬ p 4 5) (_x14 : ¬ p 2 5) (_x3 : ¬ p 0 3) (_x10 : ¬ p 1 5) (_x16 : p 3 4) (_x1 : p 0 1) (_x20 : ¬ p 4 6) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c1136 h _x3 _x2 _x14 _x19 _x20 t)
  have h1 : ¬ p 1 4 := fun t => c173 h _x6 _x1 t _x16 h0
  have h2 : ¬ p 0 4 := fun t => c177 h t _x1 _x11 h0 _x16
  exact c92 h h2 _x2 _x14 _x10 h1
theorem c2351 (_x18 : p 3 6) (_x2 : p 0 2) (_x11 : p 1 6) (_x19 : ¬ p 4 5) (_x14 : ¬ p 2 5) (_x3 : ¬ p 0 3) (_x15 : p 2 6) (_x16 : p 3 4) (_x1 : p 0 1) : False := by
  have h0 : ¬ p 2 3 := fun t => c59 h _x2 _x1 _x11 _x18 t
  have h1 : ¬ p 0 4 := fun t => c273 h t _x2 _x15 _x18 _x16
  exact c256 h h1 _x3 h0 _x14 _x19
theorem c2352 (_x6 : p 0 6) (_x11 : p 1 6) (_x19 : ¬ p 4 5) (_x14 : ¬ p 2 5) (_x3 : ¬ p 0 3) (_x15 : p 2 6) (_x10 : ¬ p 1 5) (_x16 : p 3 4) (_x1 : p 0 1) (_x20 : ¬ p 4 6) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c2350 h t _x6 _x11 _x19 _x14 _x3 _x10 _x16 _x1 _x20)
  have h1 : ¬ p 3 6 := fun t => c2351 h t h0 _x11 _x19 _x14 _x3 _x15 _x16 _x1
  have h2 : p 1 3 := Classical.byContradiction (fun t => c466 h _x10 t h1 _x20 _x19)
  have h3 : ¬ p 2 3 := fun t => c53 h _x6 _x1 h2 t _x15
  exact c490 h _x14 h3 h1 _x20 _x19
theorem c2353 (_x6 : ¬ p 0 6) (_x19 : ¬ p 4 5) (_x14 : ¬ p 2 5) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 3 := fun t => c2349 h t _x1 _x21
  have h1 : p 2 6 := Classical.byContradiction (fun t => c2341 h t _x1 _x21)
  have h2 : ¬ p 1 5 := fun t => c2325 h t _x1 _x21
  have h3 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h4 : p 0 2 := Classical.byContradiction (fun t => c318 h _x6 t _x14 _x19 h3)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c1038 h _x6 h0 t h2 _x19 h3)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c342 h _x6 h0 t _x19 h3)
  exact c763 h h4 _x1 h5 h6 _x21 h1
theorem c2354 (_x19 : ¬ p 4 5) (_x14 : ¬ p 2 5) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 3 := fun t => c2349 h t _x1 _x21
  have h1 : p 2 6 := Classical.byContradiction (fun t => c2341 h t _x1 _x21)
  have h2 : ¬ p 1 5 := fun t => c2325 h t _x1 _x21
  have h3 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h4 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h5 : p 0 6 := Classical.byContradiction (fun t => c2353 h t _x19 _x14 _x1 _x21)
  have h6 : ¬ p 1 6 := fun t => c2352 h h5 t _x19 _x14 h0 h1 h2 h3 _x1 h4
  have h7 : p 2 4 := Classical.byContradiction (fun t => c454 h h6 h2 _x14 t h4)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c438 h h6 t _x14 _x19 h4)
  have h9 : ¬ p 1 3 := fun t => c641 h h5 _x1 t h3 h7 h1
  have h10 : ¬ p 1 4 := fun t => c101 h h5 _x1 t h7 h1
  have h11 : ¬ p 0 5 := fun t => c123 h t _x1 h8 h1 _x21
  exact c158 h h11 h0 h9 h10 _x19
theorem c2355 (_x11 : ¬ p 1 6) (_x14 : ¬ p 2 5) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c2341 h t _x1 _x21)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c2354 h t _x14 _x1 _x21)
  have h3 : ¬ p 2 3 := fun t => c481 h h1 t h0 h2 _x21
  have h4 : ¬ p 0 3 := fun t => c2349 h t _x1 _x21
  have h5 : ¬ p 1 5 := fun t => c2325 h t _x1 _x21
  have h6 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h7 : p 2 4 := Classical.byContradiction (fun t => c454 h _x11 h5 _x14 t h6)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c842 h t h4 h3 _x14 h5 _x11)
  have h9 : ¬ p 1 3 := fun t => c641 h h8 _x1 t h0 h7 h1
  have h10 : ¬ p 0 2 := fun t => c313 h h8 t h7 h2 _x21
  exact c44 h h4 h10 _x14 h5 h9
theorem c2356 (_x14 : ¬ p 2 5) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 3 := fun t => c2349 h t _x1 _x21
  have h1 : p 2 6 := Classical.byContradiction (fun t => c2341 h t _x1 _x21)
  have h2 : ¬ p 1 5 := fun t => c2325 h t _x1 _x21
  have h3 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c2354 h t _x14 _x1 _x21)
  have h5 : ¬ p 2 3 := fun t => c481 h h1 t h3 h4 _x21
  have h6 : p 1 6 := Classical.byContradiction (fun t => c2355 h t _x14 _x1 _x21)
  have h7 : ¬ p 0 4 := fun t => c227 h t _x1 h6 _x21 h4
  have h8 : ¬ p 1 3 := fun t => c457 h h6 t h3 h4 _x21
  have h9 : p 1 4 := Classical.byContradiction (fun t => c604 h h7 h0 h5 _x14 h2 t)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c44 h h0 t _x14 h2 h8)
  exact c883 h h10 _x1 h9 h4 _x21 h1
theorem c2357 (_x11 : p 1 6) (_x19 : p 4 5) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c2341 h t _x1 _x21)
  have h2 : ¬ p 2 3 := fun t => c481 h h1 t h0 _x19 _x21
  have h3 : p 2 5 := Classical.byContradiction (fun t => c2356 h t _x1 _x21)
  have h4 : ¬ p 1 5 := fun t => c2325 h t _x1 _x21
  have h5 : ¬ p 0 2 := fun t => c131 h t _x1 _x11 _x21 h3
  have h6 : ¬ p 0 5 := fun t => c129 h t _x1 _x11 h1 h3
  have h7 : ¬ p 1 3 := fun t => c457 h _x11 t h0 _x19 _x21
  exact c42 h h6 h5 h2 h7 h4
theorem c2358 (_x19 : p 4 5) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2356 h t _x1 _x21)
  have h1 : ¬ p 0 3 := fun t => c2349 h t _x1 _x21
  have h2 : p 2 6 := Classical.byContradiction (fun t => c2341 h t _x1 _x21)
  have h3 : ¬ p 1 5 := fun t => c2325 h t _x1 _x21
  have h4 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h5 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h6 : ¬ p 3 6 := fun t => c503 h h2 h0 _x19 h4 t
  have h7 : ¬ p 2 3 := fun t => c481 h h2 t h4 _x19 _x21
  have h8 : ¬ p 1 6 := fun t => c2357 h t _x19 _x1 _x21
  have h9 : p 0 5 := Classical.byContradiction (fun t => c212 h t h1 h6 h8 h3)
  have h10 : ¬ p 1 2 := fun t => c123 h h9 _x1 t h2 _x21
  have h11 : p 0 6 := Classical.byContradiction (fun t => c72 h t h1 h7 h10 h8)
  have h12 : p 1 4 := Classical.byContradiction (fun t => c388 h t h10 h7 h6 h5)
  exact c217 h h11 _x1 h12 _x19 _x21
theorem c2359 (_x7 : ¬ p 1 2) (_x12 : ¬ p 2 3) (_x11 : ¬ p 1 6) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 5 := fun t => c2358 h t _x1 _x21
  have h1 : ¬ p 0 3 := fun t => c2349 h t _x1 _x21
  have h2 : ¬ p 1 5 := fun t => c2325 h t _x1 _x21
  have h3 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h4 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h5 : p 0 6 := Classical.byContradiction (fun t => c72 h t h1 _x12 _x7 _x11)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c600 h t h1 _x12 _x7 h2 h0)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c1230 h _x11 _x7 _x12 t h0 h4)
  exact c349 h h5 h6 h3 h7 _x21
theorem c2360 (_x12 : ¬ p 2 3) (_x11 : ¬ p 1 6) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 5 := fun t => c2358 h t _x1 _x21
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2356 h t _x1 _x21)
  have h2 : ¬ p 0 3 := fun t => c2349 h t _x1 _x21
  have h3 : p 2 6 := Classical.byContradiction (fun t => c2341 h t _x1 _x21)
  have h4 : ¬ p 1 5 := fun t => c2325 h t _x1 _x21
  have h5 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h6 : p 1 2 := Classical.byContradiction (fun t => c2359 h t _x12 _x11 _x1 _x21)
  have h7 : ¬ p 0 5 := fun t => c123 h t _x1 h6 h3 _x21
  have h8 : ¬ p 0 6 := fun t => c121 h t _x1 h6 h1 _x21
  have h9 : p 1 4 := Classical.byContradiction (fun t => c238 h h8 h7 h4 t h5)
  have h10 : p 2 4 := Classical.byContradiction (fun t => c1832 h h7 h2 _x12 t h5 _x11 h4)
  have h11 : p 1 3 := Classical.byContradiction (fun t => c1042 h h7 h2 t _x11 h5 h0)
  have h12 : p 3 5 := Classical.byContradiction (fun t => c342 h h8 h2 t h0 h5)
  exact c1299 h h9 h11 h12 _x21 h3 h10
theorem c2361 (_x5 : ¬ p 0 5) (_x11 : ¬ p 1 6) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2360 h t _x11 _x1 _x21)
  have h1 : ¬ p 4 5 := fun t => c2358 h t _x1 _x21
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2356 h t _x1 _x21)
  have h3 : ¬ p 0 3 := fun t => c2349 h t _x1 _x21
  have h4 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h5 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h6 : p 3 6 := Classical.byContradiction (fun t => c346 h _x5 h3 t h5 h1)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c1042 h _x5 h3 t _x11 h5 h1)
  have h8 : ¬ p 2 4 := fun t => c495 h h2 t h4 h6 _x21
  have h9 : ¬ p 1 2 := fun t => c415 h h7 t h2 _x21 h6
  have h10 : ¬ p 0 6 := fun t => c757 h t _x1 h7 h0 h2 _x21
  exact c984 h h10 _x5 h1 h8 h9 _x11
theorem c2362 (_x11 : ¬ p 1 6) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 5 := fun t => c2358 h t _x1 _x21
  have h1 : ¬ p 0 3 := fun t => c2349 h t _x1 _x21
  have h2 : p 2 6 := Classical.byContradiction (fun t => c2341 h t _x1 _x21)
  have h3 : ¬ p 1 5 := fun t => c2325 h t _x1 _x21
  have h4 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c2360 h t _x11 _x1 _x21)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c2361 h t _x11 _x1 _x21)
  have h7 : ¬ p 0 4 := fun t => c1199 h h6 t h4 h5 h2 _x21
  have h8 : ¬ p 1 3 := fun t => c759 h h6 _x1 t h5 h2 _x21
  exact c160 h h7 h1 h8 h3 h0
theorem c2363 (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h2 : ¬ p 1 5 := fun t => c2325 h t _x1 _x21
  have h3 : p 2 6 := Classical.byContradiction (fun t => c2341 h t _x1 _x21)
  have h4 : ¬ p 0 3 := fun t => c2349 h t _x1 _x21
  have h5 : p 2 5 := Classical.byContradiction (fun t => c2356 h t _x1 _x21)
  have h6 : ¬ p 4 5 := fun t => c2358 h t _x1 _x21
  have h7 : p 1 6 := Classical.byContradiction (fun t => c2362 h t _x1 _x21)
  have h8 : ¬ p 0 2 := fun t => c131 h t _x1 h7 _x21 h5
  have h9 : ¬ p 0 5 := fun t => c129 h t _x1 h7 h3 h5
  have h10 : p 3 6 := Classical.byContradiction (fun t => c346 h h9 h4 t h0 h6)
  have h11 : ¬ p 2 4 := fun t => c495 h h5 t h1 h10 _x21
  have h12 : p 2 3 := Classical.byContradiction (fun t => c254 h h9 h4 t h11 h6)
  have h13 : p 1 4 := Classical.byContradiction (fun t => c90 h h9 h8 h11 t h2)
  exact c407 h h7 h13 h1 h12 h3
theorem c2364 (_x15 : p 2 6) (_x6 : p 0 6) (_x10 : ¬ p 1 5) (_x16 : p 3 4) (_x3 : ¬ p 0 3) (_x5 : ¬ p 0 5) (_x12 : p 2 3) (_x11 : p 1 6) (_x19 : ¬ p 4 5) (_x1 : ¬ p 0 1) : False := by
  have h0 : ¬ p 1 4 := fun t => c407 h _x11 t _x16 _x12 _x15
  have h1 : p 1 3 := Classical.byContradiction (fun t => c158 h _x5 _x3 t h0 _x19)
  have h2 : ¬ p 2 4 := fun t => c401 h _x11 h1 _x16 t _x15
  have h3 : ¬ p 0 2 := fun t => c65 h _x6 t _x12 h1 _x11
  exact c84 h h3 _x1 _x10 _x19 h2
theorem c2365 (_x10 : ¬ p 1 5) (_x16 : p 3 4) (_x3 : ¬ p 0 3) (_x5 : ¬ p 0 5) (_x12 : p 2 3) (_x11 : p 1 6) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h1 : p 3 6 := Classical.byContradiction (fun t => c346 h _x5 _x3 t h0 _x19)
  have h2 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h3 : p 0 6 := Classical.byContradiction (fun t => c222 h t h2 _x10 _x19 h0)
  have h4 : ¬ p 2 6 := fun t => c2364 h t h3 _x10 _x16 _x3 _x5 _x12 _x11 _x19 h2
  have h5 : p 0 2 := Classical.byContradiction (fun t => c896 h t h2 _x10 _x19 h0 h4)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c442 h _x10 t h4 h0 _x19)
  have h7 : ¬ p 3 5 := fun t => c289 h h3 h5 _x12 t _x21
  have h8 : ¬ p 0 4 := fun t => c681 h t h5 h6 _x11 h1 _x16
  have h9 : ¬ p 1 3 := fun t => c65 h h3 h5 _x12 t _x11
  exact c148 h h8 h2 h9 h7 _x19
theorem c2366 (_x16 : p 3 4) (_x3 : ¬ p 0 3) (_x5 : ¬ p 0 5) (_x12 : p 2 3) (_x11 : p 1 6) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h1 : p 3 6 := Classical.byContradiction (fun t => c346 h _x5 _x3 t h0 _x19)
  have h2 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h3 : p 1 5 := Classical.byContradiction (fun t => c2365 h t _x16 _x3 _x5 _x12 _x11 _x19 _x21)
  have h4 : ¬ p 2 5 := fun t => c429 h _x11 h3 t _x12 h1
  have h5 : ¬ p 1 2 := fun t => c411 h h3 t _x12 h1 _x21
  have h6 : ¬ p 1 4 := fun t => c471 h h3 t _x16 h1 _x21
  have h7 : p 0 2 := Classical.byContradiction (fun t => c80 h t h2 h6 _x19 h4)
  have h8 : p 2 4 := Classical.byContradiction (fun t => c78 h _x5 h2 h6 t h4)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c870 h t h2 h5 h4 _x19 h0)
  exact c269 h h9 h7 h8 _x16 h1
theorem c2367 (_x3 : ¬ p 0 3) (_x5 : ¬ p 0 5) (_x12 : p 2 3) (_x11 : p 1 6) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : p 3 6 := Classical.byContradiction (fun t => c346 h _x5 _x3 t h1 _x19)
  have h3 : ¬ p 3 4 := fun t => c2366 h t _x3 _x5 _x12 _x11 _x19 _x21
  have h4 : p 1 3 := Classical.byContradiction (fun t => c146 h _x5 h0 t h3 _x19)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c156 h _x3 h0 t _x19 h3)
  have h6 : ¬ p 2 6 := fun t => c423 h h5 h4 _x12 t _x21
  have h7 : ¬ p 1 2 := fun t => c411 h h5 t _x12 h2 _x21
  exact c874 h _x5 h0 h7 h6 h1 _x19
theorem c2368 (_x10 : p 1 5) (_x14 : ¬ p 2 5) (_x8 : p 1 3) (_x3 : p 0 3) (_x5 : ¬ p 0 5) (_x12 : p 2 3) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : ¬ p 2 6 := fun t => c423 h _x10 _x8 _x12 t _x21
  have h3 : ¬ p 0 6 := fun t => c205 h t _x3 _x8 _x10 _x21
  have h4 : p 1 2 := Classical.byContradiction (fun t => c874 h _x5 h0 t h2 h1 _x19)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c336 h h3 _x5 _x19 t h2)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c332 h _x5 t h1 h2 _x14)
  exact c21 h h6 _x3 _x8 h4 h5
theorem c2369 (_x8 : p 1 3) (_x5 : ¬ p 0 5) (_x12 : p 2 3) (_x11 : p 1 6) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c2367 h t _x5 _x12 _x11 _x19 _x21)
  have h1 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h2 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h3 : ¬ p 2 5 := fun t => c421 h _x11 _x8 _x12 t _x21
  have h4 : ¬ p 1 5 := fun t => c2368 h t h3 _x8 h0 _x5 _x12 _x19 _x21
  have h5 : p 0 6 := Classical.byContradiction (fun t => c222 h t h1 h4 _x19 h2)
  have h6 : ¬ p 0 2 := fun t => c65 h h5 t _x12 _x8 _x11
  have h7 : ¬ p 1 2 := fun t => c71 h h5 h0 _x12 t _x11
  have h8 : p 2 6 := Classical.byContradiction (fun t => c322 h _x5 h6 t h2 _x19)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c80 h h6 h1 t _x19 h3)
  have h10 : p 0 4 := Classical.byContradiction (fun t => c76 h t h1 h7 h3 _x19)
  exact c735 h h5 h10 h9 _x8 _x12 h8
theorem c2370 (_x10 : ¬ p 1 5) (_x5 : ¬ p 0 5) (_x12 : p 2 3) (_x11 : p 1 6) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h1 : ¬ p 1 3 := fun t => c2369 h t _x5 _x12 _x11 _x19 _x21
  have h2 : p 3 4 := Classical.byContradiction (fun t => c146 h _x5 h0 h1 t _x19)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c2367 h t _x5 _x12 _x11 _x19 _x21)
  have h4 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h5 : p 0 6 := Classical.byContradiction (fun t => c222 h t h0 _x10 _x19 h4)
  have h6 : ¬ p 2 5 := fun t => c301 h h5 h3 _x12 t _x21
  have h7 : ¬ p 1 4 := fun t => c185 h h5 h3 h2 t _x11
  have h8 : ¬ p 1 2 := fun t => c71 h h5 h3 _x12 t _x11
  have h9 : p 2 6 := Classical.byContradiction (fun t => c452 h _x10 h7 h4 t h6)
  have h10 : p 0 4 := Classical.byContradiction (fun t => c76 h t h0 h8 h6 _x19)
  exact c287 h h5 h10 h2 _x12 h9
theorem c2371 (_x5 : ¬ p 0 5) (_x12 : p 2 3) (_x11 : p 1 6) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : ¬ p 1 3 := fun t => c2369 h t _x5 _x12 _x11 _x19 _x21
  have h3 : p 3 6 := Classical.byContradiction (fun t => c994 h _x5 h0 h2 t h1 _x19)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c146 h _x5 h0 h2 t _x19)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c2370 h t _x5 _x12 _x11 _x19 _x21)
  have h6 : ¬ p 2 5 := fun t => c429 h _x11 h5 t _x12 h3
  have h7 : ¬ p 1 4 := fun t => c471 h h5 t h4 h3 _x21
  have h8 : ¬ p 1 2 := fun t => c411 h h5 t _x12 h3 _x21
  have h9 : p 2 6 := Classical.byContradiction (fun t => c886 h _x5 h0 h7 h1 t h6)
  have h10 : p 0 4 := Classical.byContradiction (fun t => c76 h t h0 h8 h6 _x19)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c870 h t h0 h8 h6 _x19 h1)
  exact c287 h h11 h10 h4 _x12 h9
theorem c2372 (_x15 : p 2 6) (_x10 : p 1 5) (_x16 : p 3 4) (_x12 : p 2 3) (_x11 : p 1 6) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c2371 h t _x12 _x11 _x19 _x21)
  have h1 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h2 : ¬ p 1 4 := fun t => c407 h _x11 t _x16 _x12 _x15
  have h3 : ¬ p 3 5 := fun t => c431 h _x11 _x10 t _x12 _x15
  have h4 : ¬ p 0 3 := fun t => c303 h h0 t _x12 _x15 _x21
  exact c152 h h4 h1 h2 _x19 h3
theorem c2373 (_x4 : p 0 4) (_x10 : p 1 5) (_x16 : p 3 4) (_x12 : p 2 3) (_x11 : p 1 6) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 2 6 := fun t => c2372 h t _x10 _x16 _x12 _x11 _x19 _x21
  have h1 : p 0 5 := Classical.byContradiction (fun t => c2371 h t _x12 _x11 _x19 _x21)
  have h2 : ¬ p 1 3 := fun t => c167 h h1 _x4 _x16 t _x10
  have h3 : ¬ p 3 6 := fun t => c351 h h1 _x4 _x16 t _x21
  have h4 : ¬ p 1 4 := fun t => c231 h h1 _x4 t _x11 _x21
  have h5 : ¬ p 2 5 := fun t => c263 h h1 _x4 _x16 _x12 t
  exact c1304 h h4 h2 h3 h0 h5 _x19
theorem c2374 (_x10 : p 1 5) (_x16 : p 3 4) (_x12 : p 2 3) (_x11 : p 1 6) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c2371 h t _x12 _x11 _x19 _x21)
  have h1 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h2 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h3 : ¬ p 2 6 := fun t => c2372 h t _x10 _x16 _x12 _x11 _x19 _x21
  have h4 : ¬ p 0 4 := fun t => c2373 h t _x10 _x16 _x12 _x11 _x19 _x21
  have h5 : p 1 2 := Classical.byContradiction (fun t => c100 h h4 h1 t h3 h2)
  have h6 : ¬ p 3 6 := fun t => c411 h _x10 h5 _x12 t _x21
  have h7 : ¬ p 0 2 := fun t => c135 h h0 t h5 _x11 _x21
  have h8 : ¬ p 3 5 := fun t => c409 h _x11 h5 _x12 t _x21
  exact c1144 h h4 h7 h3 h6 h8 _x19
theorem c2375 (_x15 : ¬ p 2 6) (_x10 : ¬ p 1 5) (_x5 : p 0 5) (_x11 : p 1 6) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : p 0 2 := Classical.byContradiction (fun t => c896 h t h0 _x10 _x19 h1 _x15)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c442 h _x10 t _x15 h1 _x19)
  exact c135 h _x5 h2 h3 _x11 _x21
theorem c2376 (_x16 : p 3 4) (_x12 : p 2 3) (_x11 : p 1 6) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c2371 h t _x12 _x11 _x19 _x21)
  have h1 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h2 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h3 : ¬ p 1 5 := fun t => c2374 h t _x16 _x12 _x11 _x19 _x21
  have h4 : p 0 6 := Classical.byContradiction (fun t => c222 h t h1 h3 _x19 h2)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c2375 h t h3 h0 _x11 _x19 _x21)
  have h6 : ¬ p 1 4 := fun t => c407 h _x11 t _x16 _x12 h5
  have h7 : ¬ p 0 3 := fun t => c303 h h0 t _x12 h5 _x21
  have h8 : ¬ p 3 5 := fun t => c311 h h4 h0 t _x12 h5
  exact c152 h h7 h1 h6 _x19 h8
theorem c2377 (_x10 : ¬ p 1 5) (_x12 : p 2 3) (_x11 : p 1 6) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 4 := fun t => c2376 h t _x12 _x11 _x19 _x21
  have h1 : p 0 5 := Classical.byContradiction (fun t => c2371 h t _x12 _x11 _x19 _x21)
  have h2 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h3 : p 0 3 := Classical.byContradiction (fun t => c156 h t h2 _x10 _x19 h0)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c2375 h t _x10 h1 _x11 _x19 _x21)
  exact c303 h h1 h3 _x12 h4 _x21
theorem c2378 (_x15 : p 2 6) (_x12 : p 2 3) (_x11 : p 1 6) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c2377 h t _x12 _x11 _x19 _x21)
  have h1 : ¬ p 3 4 := fun t => c2376 h t _x12 _x11 _x19 _x21
  have h2 : p 0 5 := Classical.byContradiction (fun t => c2371 h t _x12 _x11 _x19 _x21)
  have h3 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h4 : ¬ p 1 3 := fun t => c423 h h0 t _x12 _x15 _x21
  have h5 : ¬ p 3 5 := fun t => c431 h _x11 h0 t _x12 _x15
  have h6 : ¬ p 0 2 := fun t => c139 h h2 t _x15 _x11 h0
  have h7 : p 2 4 := Classical.byContradiction (fun t => c8 h h6 h3 h4 h1 t)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c148 h t h3 h4 h5 _x19)
  exact c963 h h2 h8 h7 _x15 _x11 h0
theorem c2379 (_x17 : ¬ p 3 5) (_x12 : p 2 3) (_x11 : p 1 6) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 2 6 := fun t => c2378 h t _x12 _x11 _x19 _x21
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2377 h t _x12 _x11 _x19 _x21)
  have h2 : ¬ p 3 4 := fun t => c2376 h t _x12 _x11 _x19 _x21
  have h3 : p 0 5 := Classical.byContradiction (fun t => c2371 h t _x12 _x11 _x19 _x21)
  have h4 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h5 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h6 : p 2 5 := Classical.byContradiction (fun t => c502 h h0 t _x17 h2 h5)
  have h7 : ¬ p 1 3 := fun t => c421 h _x11 t _x12 h6 _x21
  have h8 : ¬ p 3 6 := fun t => c429 h _x11 h1 h6 _x12 t
  have h9 : p 1 2 := Classical.byContradiction (fun t => c1268 h h7 t h0 h5 _x19 _x17)
  have h10 : p 0 4 := Classical.byContradiction (fun t => c148 h t h4 h7 _x17 _x19)
  have h11 : p 2 4 := Classical.byContradiction (fun t => c498 h h0 t _x19 _x17 h8)
  exact c95 h h3 h10 h11 h9 h1
theorem c2380 (_x12 : p 2 3) (_x11 : p 1 6) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : p 0 5 := Classical.byContradiction (fun t => c2371 h t _x12 _x11 _x19 _x21)
  have h3 : ¬ p 3 4 := fun t => c2376 h t _x12 _x11 _x19 _x21
  have h4 : ¬ p 2 6 := fun t => c2378 h t _x12 _x11 _x19 _x21
  have h5 : p 3 5 := Classical.byContradiction (fun t => c2379 h t _x12 _x11 _x19 _x21)
  have h6 : ¬ p 1 2 := fun t => c409 h _x11 t _x12 h5 _x21
  have h7 : p 1 3 := Classical.byContradiction (fun t => c396 h t h6 h4 h1 h3)
  have h8 : p 0 3 := Classical.byContradiction (fun t => c636 h t h0 h6 h4 h1 h3)
  exact c207 h h2 h8 h7 _x11 _x21
theorem c2381 (_x8 : p 1 3) (_x17 : p 3 5) (_x16 : ¬ p 3 4) (_x5 : p 0 5) (_x12 : ¬ p 2 3) (_x11 : p 1 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : ¬ p 0 6 := fun t => c215 h t _x5 _x17 _x8 _x11
  have h3 : p 0 2 := Classical.byContradiction (fun t => c266 h h2 t _x12 _x16 h1)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c626 h h2 h0 t _x12 _x16 h1)
  exact c37 h _x5 h3 h4 _x8 _x17
theorem c2382 (_x15 : ¬ p 2 6) (_x16 : ¬ p 3 4) (_x5 : p 0 5) (_x11 : p 1 6) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 2 3 := fun t => c2380 h t _x11 _x19 _x21
  have h1 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h2 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h3 : p 3 5 := Classical.byContradiction (fun t => c486 h _x15 h0 t _x19 h2)
  have h4 : ¬ p 1 3 := fun t => c2381 h t h3 _x16 _x5 h0 _x11 _x21
  have h5 : p 0 4 := Classical.byContradiction (fun t => c640 h t h1 h4 h0 _x15 h2)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c400 h t h4 h0 _x15 h2)
  exact c231 h _x5 h5 h6 _x11 _x21
theorem c2383 (_x4 : p 0 4) (_x8 : ¬ p 1 3) (_x16 : ¬ p 3 4) (_x5 : p 0 5) (_x11 : p 1 6) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c2382 h t _x16 _x5 _x11 _x19 _x21)
  have h1 : ¬ p 2 3 := fun t => c2380 h t _x11 _x19 _x21
  have h2 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h3 : ¬ p 1 4 := fun t => c231 h _x5 _x4 t _x11 _x21
  have h4 : ¬ p 2 4 := fun t => c327 h _x5 _x4 t h0 _x21
  have h5 : p 0 2 := Classical.byContradiction (fun t => c12 h t h2 h3 _x16 h1)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c374 h t _x8 h1 h4 _x19)
  exact c139 h _x5 h5 h0 _x11 h6
theorem c2384 (_x8 : ¬ p 1 3) (_x16 : ¬ p 3 4) (_x5 : p 0 5) (_x11 : p 1 6) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 2 3 := fun t => c2380 h t _x11 _x19 _x21
  have h1 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h2 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h3 : p 0 6 := Classical.byContradiction (fun t => c170 h t h1 _x8 _x16 h2)
  have h4 : ¬ p 0 4 := fun t => c2383 h t _x8 _x16 _x5 _x11 _x19 _x21
  have h5 : p 2 5 := Classical.byContradiction (fun t => c520 h h4 h1 _x8 h0 t _x19)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c2 h h4 h1 t h0 _x16)
  exact c143 h h3 _x5 h5 h6 _x11
theorem c2385 (_x16 : ¬ p 3 4) (_x5 : p 0 5) (_x11 : p 1 6) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 2 3 := fun t => c2380 h t _x11 _x19 _x21
  have h1 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h2 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h3 : p 2 6 := Classical.byContradiction (fun t => c2382 h t _x16 _x5 _x11 _x19 _x21)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c2384 h t _x16 _x5 _x11 _x19 _x21)
  have h5 : ¬ p 0 3 := fun t => c207 h _x5 t h4 _x11 _x21
  have h6 : ¬ p 3 5 := fun t => c2381 h h4 t _x16 _x5 h0 _x11 _x21
  have h7 : p 1 5 := Classical.byContradiction (fun t => c156 h h5 h1 t _x19 _x16)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c152 h h5 h1 t _x19 h6)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c342 h t h5 h6 _x19 h2)
  have h10 : ¬ p 0 2 := fun t => c139 h _x5 t h3 _x11 h7
  have h11 : ¬ p 0 4 := fun t => c229 h h9 t h8 h7 _x21
  have h12 : ¬ p 3 6 := fun t => c213 h h9 _x5 h7 h4 t
  exact c268 h h11 h10 h0 h12 h2
theorem c2386 (_x8 : p 1 3) (_x17 : ¬ p 3 5) (_x5 : p 0 5) (_x11 : p 1 6) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h1 : ¬ p 2 3 := fun t => c2380 h t _x11 _x19 _x21
  have h2 : p 2 6 := Classical.byContradiction (fun t => c486 h t h1 _x17 _x19 h0)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c2385 h t _x5 _x11 _x19 _x21)
  have h4 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h5 : ¬ p 2 4 := fun t => c401 h _x11 _x8 h3 t h2
  have h6 : ¬ p 0 3 := fun t => c207 h _x5 t _x8 _x11 _x21
  have h7 : p 0 6 := Classical.byContradiction (fun t => c278 h t h6 h1 h5 h0)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c512 h h6 h4 t h5 _x19 _x17)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c550 h h6 h4 t _x19 h5 h1)
  exact c141 h h7 _x5 h9 h8 h2
theorem c2387 (_x17 : ¬ p 3 5) (_x5 : p 0 5) (_x11 : p 1 6) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c2385 h t _x5 _x11 _x19 _x21)
  have h1 : ¬ p 2 3 := fun t => c2380 h t _x11 _x19 _x21
  have h2 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h3 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h4 : p 2 6 := Classical.byContradiction (fun t => c486 h t h1 _x17 _x19 h3)
  have h5 : ¬ p 1 3 := fun t => c2386 h t _x17 _x5 _x11 _x19 _x21
  have h6 : p 0 4 := Classical.byContradiction (fun t => c148 h t h2 h5 _x17 _x19)
  have h7 : ¬ p 3 6 := fun t => c351 h _x5 h6 h0 t _x21
  have h8 : ¬ p 1 4 := fun t => c231 h _x5 h6 t _x11 _x21
  have h9 : p 1 5 := Classical.byContradiction (fun t => c466 h t h5 h7 h3 _x19)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c660 h t h2 h8 h3 h7 h1)
  exact c139 h _x5 h10 h4 _x11 h9
theorem c2388 (_x8 : ¬ p 1 3) (_x9 : ¬ p 1 4) (_x17 : p 3 5) (_x16 : p 3 4) (_x12 : ¬ p 2 3) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : p 2 6 := Classical.byContradiction (fun t => c400 h _x9 _x8 _x12 t h1)
  have h3 : ¬ p 2 4 := fun t => c493 h h2 t _x16 _x17 _x21
  have h4 : p 0 4 := Classical.byContradiction (fun t => c6 h t h0 _x8 _x12 h3)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c638 h t h0 _x8 _x12 h3 h1)
  exact c349 h h5 h4 _x16 _x17 _x21
theorem c2389 (_x5 : p 0 5) (_x11 : p 1 6) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 2 3 := fun t => c2380 h t _x11 _x19 _x21
  have h1 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h2 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h3 : p 3 4 := Classical.byContradiction (fun t => c2385 h t _x5 _x11 _x19 _x21)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c2387 h t _x5 _x11 _x19 _x21)
  have h5 : ¬ p 1 4 := fun t => c469 h _x11 t h3 h4 _x21
  have h6 : p 1 3 := Classical.byContradiction (fun t => c2388 h t h5 h4 h3 h0 _x21)
  have h7 : ¬ p 0 3 := fun t => c207 h _x5 t h6 _x11 _x21
  have h8 : p 3 6 := Classical.byContradiction (fun t => c176 h h7 h1 h5 h2 t)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c538 h h7 h1 h5 _x19 t h0)
  have h10 : p 2 4 := Classical.byContradiction (fun t => c10 h h7 h1 h5 t h0)
  exact c495 h h9 h10 h3 h8 _x21
theorem c2390 (_x13 : p 2 4) (_x17 : p 3 5) (_x16 : p 3 4) (_x11 : p 1 6) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 2 3 := fun t => c2380 h t _x11 _x19 _x21
  have h1 : ¬ p 1 4 := fun t => c469 h _x11 t _x16 _x17 _x21
  have h2 : p 1 3 := Classical.byContradiction (fun t => c2388 h t h1 _x17 _x16 h0 _x21)
  have h3 : ¬ p 0 5 := fun t => c2389 h t _x11 _x19 _x21
  have h4 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h5 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h6 : ¬ p 2 6 := fun t => c401 h _x11 h2 _x16 _x13 t
  have h7 : ¬ p 1 2 := fun t => c1237 h _x11 t _x13 _x16 _x17 _x21
  exact c874 h h3 h4 h7 h6 h5 _x19
theorem c2391 (_x17 : p 3 5) (_x16 : p 3 4) (_x11 : p 1 6) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 5 := fun t => c2389 h t _x11 _x19 _x21
  have h1 : ¬ p 2 3 := fun t => c2380 h t _x11 _x19 _x21
  have h2 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h3 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h4 : ¬ p 1 4 := fun t => c469 h _x11 t _x16 _x17 _x21
  have h5 : p 1 3 := Classical.byContradiction (fun t => c2388 h t h4 _x17 _x16 h1 _x21)
  have h6 : ¬ p 2 4 := fun t => c2390 h t _x17 _x16 _x11 _x19 _x21
  have h7 : p 0 3 := Classical.byContradiction (fun t => c10 h t h2 h4 h6 h1)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c74 h h0 h2 t h6 _x19)
  have h9 : ¬ p 0 2 := fun t => c803 h h7 t h8 _x11 _x21 _x17
  have h10 : ¬ p 2 6 := fun t => c419 h h5 h8 t _x21 _x17
  exact c322 h h0 h9 h10 h3 _x19
theorem c2392 (_x13 : ¬ p 2 4) (_x16 : p 3 4) (_x11 : p 1 6) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 5 := fun t => c2391 h t _x16 _x11 _x19 _x21
  have h1 : ¬ p 0 5 := fun t => c2389 h t _x11 _x19 _x21
  have h2 : ¬ p 2 3 := fun t => c2380 h t _x11 _x19 _x21
  have h3 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h4 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h5 : p 0 3 := Classical.byContradiction (fun t => c254 h h1 t h2 _x13 _x19)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c1218 h t h1 h0 h2 _x13 h4)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c530 h h1 h3 t _x13 h2 h0)
  exact c185 h h6 h5 _x16 h7 _x11
theorem c2393 (_x16 : p 3 4) (_x11 : p 1 6) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 5 := fun t => c2389 h t _x11 _x19 _x21
  have h1 : ¬ p 2 3 := fun t => c2380 h t _x11 _x19 _x21
  have h2 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h3 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h4 : ¬ p 3 5 := fun t => c2391 h t _x16 _x11 _x19 _x21
  have h5 : p 1 2 := Classical.byContradiction (fun t => c26 h h0 h2 t h1 h4)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c486 h t h1 h4 _x19 h3)
  have h7 : p 2 4 := Classical.byContradiction (fun t => c2392 h t _x16 _x11 _x19 _x21)
  have h8 : ¬ p 1 3 := fun t => c401 h _x11 t _x16 h7 h6
  have h9 : ¬ p 3 6 := fun t => c389 h _x11 h5 h7 _x16 t
  exact c994 h h0 h2 h8 h9 h3 _x19
theorem c2394 (_x17 : ¬ p 3 5) (_x11 : p 1 6) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h1 : ¬ p 0 5 := fun t => c2389 h t _x11 _x19 _x21
  have h2 : ¬ p 2 3 := fun t => c2380 h t _x11 _x19 _x21
  have h3 : ¬ p 3 4 := fun t => c2393 h t _x11 _x19 _x21
  have h4 : p 1 2 := Classical.byContradiction (fun t => c506 h h1 h0 t h2 h3 _x19)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c146 h h1 h0 t h3 _x19)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c242 h h1 t h2 h3 _x19)
  have h7 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h8 : p 1 4 := Classical.byContradiction (fun t => c150 h h1 h0 t h3 _x17)
  have h9 : p 2 6 := Classical.byContradiction (fun t => c486 h t h2 _x17 _x19 h7)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c358 h t h1 _x17 h3 h7)
  have h11 : ¬ p 0 4 := fun t => c115 h t h6 h9 _x11 h8
  have h12 : ¬ p 1 5 := fun t => c133 h h10 h6 h4 t _x21
  have h13 : ¬ p 3 6 := fun t => c61 h h10 h6 h4 h5 t
  exact c1012 h h11 h0 h12 _x17 h13 h7
theorem c2395 (_x11 : p 1 6) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : ¬ p 2 3 := fun t => c2380 h t _x11 _x19 _x21
  have h3 : ¬ p 0 5 := fun t => c2389 h t _x11 _x19 _x21
  have h4 : ¬ p 3 4 := fun t => c2393 h t _x11 _x19 _x21
  have h5 : p 0 2 := Classical.byContradiction (fun t => c242 h h3 t h2 h4 _x19)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c146 h h3 h0 t h4 _x19)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c506 h h3 h0 t h2 h4 _x19)
  have h8 : p 3 5 := Classical.byContradiction (fun t => c2394 h t _x11 _x19 _x21)
  have h9 : ¬ p 0 3 := fun t => c803 h t h5 h7 _x11 _x21 h8
  have h10 : ¬ p 2 6 := fun t => c419 h h6 h7 t _x21 h8
  exact c1162 h h3 h9 h2 h10 h1 _x19
theorem c2396 (_x12 : ¬ p 2 3) (_x15 : ¬ p 2 6) (_x17 : p 3 5) (_x3 : p 0 3) (_x16 : ¬ p 3 4) (_x11 : ¬ p 1 6) (_x19 : ¬ p 4 5) (_x1 : ¬ p 0 1) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c662 h t _x1 _x11 _x15 _x12 _x16)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c1344 h _x11 t _x19 _x16 _x12 _x15)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c408 h _x11 t _x16 _x12 _x15)
  exact c163 h h0 _x3 _x17 h1 h2
theorem c2397 (_x4 : ¬ p 0 4) (_x15 : ¬ p 2 6) (_x8 : p 1 3) (_x3 : p 0 3) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : ¬ p 1 6 := fun t => c2395 h t _x19 _x21
  have h3 : p 0 5 := Classical.byContradiction (fun t => c226 h t h0 h2 h1 _x19)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c100 h _x4 h0 t _x15 h1)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c904 h _x4 h0 h2 _x15 t _x19)
  exact c45 h h3 _x3 _x8 h4 h5
theorem c2398 (_x15 : ¬ p 2 6) (_x8 : p 1 3) (_x17 : p 3 5) (_x16 : ¬ p 3 4) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : ¬ p 1 6 := fun t => c2395 h t _x19 _x21
  have h3 : p 0 3 := Classical.byContradiction (fun t => c180 h t h0 h2 h1 _x16)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c226 h t h0 h2 h1 _x19)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c2396 h t _x15 _x17 h3 _x16 h2 _x19 h0)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c2397 h t _x15 _x8 h3 _x19 _x21)
  have h7 : ¬ p 1 4 := fun t => c165 h h4 h6 t _x8 _x17
  have h8 : ¬ p 2 4 := fun t => c261 h h4 h6 t h5 _x17
  have h9 : p 2 5 := Classical.byContradiction (fun t => c450 h h2 h7 _x19 t _x15)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c104 h t h0 h7 h1 _x15)
  have h11 : p 1 5 := Classical.byContradiction (fun t => c456 h h2 t _x19 h8 _x15)
  exact c43 h h3 h10 h9 h11 _x8
theorem c2399 (_x15 : p 2 6) (_x17 : p 3 5) (_x16 : ¬ p 3 4) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : ¬ p 1 6 := fun t => c2395 h t _x19 _x21
  have h3 : p 0 3 := Classical.byContradiction (fun t => c180 h t h0 h2 h1 _x16)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c226 h t h0 h2 h1 _x19)
  have h5 : ¬ p 2 3 := fun t => c303 h h4 h3 t _x15 _x21
  have h6 : ¬ p 0 2 := fun t => c299 h h3 t _x15 _x21 _x17
  exact c672 h h6 h0 h2 h1 _x16 h5
theorem c2400 (_x17 : p 3 5) (_x16 : ¬ p 3 4) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : ¬ p 1 6 := fun t => c2395 h t _x19 _x21
  have h3 : p 0 3 := Classical.byContradiction (fun t => c180 h t h0 h2 h1 _x16)
  have h4 : ¬ p 2 6 := fun t => c2399 h t _x17 _x16 _x19 _x21
  have h5 : p 2 3 := Classical.byContradiction (fun t => c2396 h t h4 _x17 h3 _x16 h2 _x19 h0)
  have h6 : ¬ p 1 3 := fun t => c2398 h h4 t _x17 _x16 _x19 _x21
  have h7 : p 0 6 := Classical.byContradiction (fun t => c170 h t h0 h6 _x16 h1)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c644 h t h0 h6 _x16 h1 h4)
  exact c289 h h7 h8 h5 _x17 _x21
theorem c2401 (_x15 : ¬ p 2 6) (_x16 : ¬ p 3 4) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : ¬ p 1 6 := fun t => c2395 h t _x19 _x21
  have h3 : p 0 3 := Classical.byContradiction (fun t => c180 h t h0 h2 h1 _x16)
  have h4 : ¬ p 3 5 := fun t => c2400 h t _x16 _x19 _x21
  have h5 : p 1 3 := Classical.byContradiction (fun t => c462 h h2 t h4 _x19 h1)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c478 h h2 t h4 _x16 h1)
  have h7 : ¬ p 0 6 := fun t => c205 h t h3 h5 h6 _x21
  have h8 : p 0 5 := Classical.byContradiction (fun t => c226 h t h0 h2 h1 _x19)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c486 h _x15 t h4 _x19 h1)
  have h10 : p 0 4 := Classical.byContradiction (fun t => c2397 h t _x15 h5 h3 _x19 _x21)
  have h11 : ¬ p 1 2 := fun t => c47 h h8 h3 h9 t h6
  have h12 : ¬ p 2 4 := fun t => c619 h h8 h10 t h9 h5 h6
  exact c98 h h7 h0 h11 h12 h1
theorem c2402 (_x16 : ¬ p 3 4) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : ¬ p 1 6 := fun t => c2395 h t _x19 _x21
  have h3 : p 0 5 := Classical.byContradiction (fun t => c226 h t h0 h2 h1 _x19)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c180 h t h0 h2 h1 _x16)
  have h5 : ¬ p 3 5 := fun t => c2400 h t _x16 _x19 _x21
  have h6 : p 1 5 := Classical.byContradiction (fun t => c478 h h2 t h5 _x16 h1)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c462 h h2 t h5 _x19 h1)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c2401 h t _x16 _x19 _x21)
  have h9 : ¬ p 2 3 := fun t => c303 h h3 h4 t h8 _x21
  have h10 : ¬ p 0 2 := fun t => c827 h h4 t h8 _x21 h6 h7
  exact c672 h h10 h0 h2 h1 _x16 h9
theorem c2403 (_x15 : p 2 6) (_x17 : ¬ p 3 5) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : ¬ p 1 6 := fun t => c2395 h t _x19 _x21
  have h3 : p 0 3 := Classical.byContradiction (fun t => c1028 h t h0 h2 h1 _x19 _x17)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c462 h h2 t _x17 _x19 h1)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c226 h t h0 h2 h1 _x19)
  have h6 : ¬ p 2 3 := fun t => c303 h h5 h3 t _x15 _x21
  have h7 : ¬ p 1 2 := fun t => c831 h h5 h3 h4 t _x15 _x21
  exact c1230 h h2 h7 h6 _x17 _x19 h1
theorem c2404 (_x17 : ¬ p 3 5) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c2402 h t _x19 _x21)
  have h1 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h2 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h3 : ¬ p 1 6 := fun t => c2395 h t _x19 _x21
  have h4 : p 0 5 := Classical.byContradiction (fun t => c226 h t h1 h3 h2 _x19)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c462 h h3 t _x17 _x19 h2)
  have h6 : p 0 3 := Classical.byContradiction (fun t => c1028 h t h1 h3 h2 _x19 _x17)
  have h7 : ¬ p 2 6 := fun t => c2403 h t _x17 _x19 _x21
  have h8 : p 2 3 := Classical.byContradiction (fun t => c486 h h7 t _x17 _x19 h2)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c2397 h t h7 h5 h6 _x19 _x21)
  have h10 : ¬ p 1 5 := fun t => c167 h h4 h9 h0 h5 t
  have h11 : ¬ p 3 6 := fun t => c351 h h4 h9 h0 t _x21
  have h12 : p 0 2 := Classical.byContradiction (fun t => c896 h t h1 h10 _x19 h2 h7)
  have h13 : p 1 4 := Classical.byContradiction (fun t => c476 h h10 t h2 h11 _x17)
  exact c17 h h9 h12 h8 h5 h13
theorem c2405 (_x8 : p 1 3) (_x3 : p 0 3) (_x15 : ¬ p 2 6) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c2404 h t _x19 _x21)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2402 h t _x19 _x21)
  have h2 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h3 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h4 : ¬ p 1 6 := fun t => c2395 h t _x19 _x21
  have h5 : p 0 5 := Classical.byContradiction (fun t => c226 h t h2 h4 h3 _x19)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c2397 h t _x15 _x8 _x3 _x19 _x21)
  have h7 : ¬ p 1 5 := fun t => c167 h h5 h6 h1 _x8 t
  have h8 : ¬ p 0 6 := fun t => c349 h t h6 h1 h0 _x21
  exact c222 h h8 h2 h7 _x19 h3
theorem c2406 (_x10 : ¬ p 1 5) (_x8 : ¬ p 1 3) (_x15 : ¬ p 2 6) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c2404 h t _x19 _x21)
  have h1 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h2 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h3 : p 0 6 := Classical.byContradiction (fun t => c222 h t h1 _x10 _x19 h2)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c896 h t h1 _x10 _x19 h2 _x15)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c1282 h _x10 _x8 t _x15 h2 _x19)
  exact c289 h h3 h4 h5 h0 _x21
theorem c2407 (_x3 : p 0 3) (_x15 : ¬ p 2 6) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c2404 h t _x19 _x21)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2402 h t _x19 _x21)
  have h2 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h3 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h4 : ¬ p 1 6 := fun t => c2395 h t _x19 _x21
  have h5 : p 0 5 := Classical.byContradiction (fun t => c226 h t h2 h4 h3 _x19)
  have h6 : ¬ p 1 3 := fun t => c2405 h t _x3 _x15 _x19 _x21
  have h7 : p 1 5 := Classical.byContradiction (fun t => c2406 h t h6 _x15 _x19 _x21)
  have h8 : ¬ p 1 4 := fun t => c161 h h5 _x3 h1 t h7
  have h9 : p 2 5 := Classical.byContradiction (fun t => c450 h h4 h8 _x19 t _x15)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c2388 h h6 h8 h0 h1 t _x21)
  have h11 : p 0 2 := Classical.byContradiction (fun t => c104 h t h2 h8 h3 _x15)
  have h12 : ¬ p 3 6 := fun t => c295 h _x3 h11 h9 _x21 t
  have h13 : ¬ p 0 4 := fun t => c263 h h5 t h1 h10 h9
  exact c172 h h13 h2 h6 h12 h3
theorem c2408 (_x8 : ¬ p 1 3) (_x15 : ¬ p 2 6) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 1 6 := fun t => c2395 h t _x19 _x21
  have h1 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h2 : ¬ p 0 3 := fun t => c2407 h t _x15 _x19 _x21
  have h3 : p 2 3 := Classical.byContradiction (fun t => c58 h h2 h1 h0 _x15 t)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c2402 h t _x19 _x21)
  have h5 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h6 : p 0 5 := Classical.byContradiction (fun t => c226 h t h1 h0 h5 _x19)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c184 h t h2 _x8 h0 h5)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c2406 h t _x8 _x15 _x19 _x21)
  have h9 : ¬ p 1 2 := fun t => c623 h h6 h7 h4 h3 t h8
  have h10 : ¬ p 2 5 := fun t => c263 h h6 h7 h4 h3 t
  exact c438 h h0 h9 h10 _x19 h5
theorem c2409 (_x10 : p 1 5) (_x15 : ¬ p 2 6) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c2408 h t _x15 _x19 _x21)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2404 h t _x19 _x21)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c2402 h t _x19 _x21)
  have h3 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h4 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h5 : ¬ p 1 6 := fun t => c2395 h t _x19 _x21
  have h6 : p 0 5 := Classical.byContradiction (fun t => c226 h t h3 h5 h4 _x19)
  have h7 : ¬ p 0 4 := fun t => c167 h h6 t h2 h0 _x10
  have h8 : p 1 2 := Classical.byContradiction (fun t => c100 h h7 h3 t _x15 h4)
  have h9 : p 2 4 := Classical.byContradiction (fun t => c106 h h7 h3 h5 _x15 t)
  exact c365 h _x10 h8 h9 h2 h1
theorem c2410 (_x15 : ¬ p 2 6) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c2404 h t _x19 _x21)
  have h1 : ¬ p 1 6 := fun t => c2395 h t _x19 _x21
  have h2 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h3 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h4 : ¬ p 0 3 := fun t => c2407 h t _x15 _x19 _x21
  have h5 : p 2 3 := Classical.byContradiction (fun t => c58 h h4 h2 h1 _x15 t)
  have h6 : ¬ p 1 5 := fun t => c2409 h t _x15 _x19 _x21
  have h7 : p 0 6 := Classical.byContradiction (fun t => c222 h t h2 h6 _x19 h3)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c896 h t h2 h6 _x19 h3 _x15)
  exact c289 h h7 h8 h5 h0 _x21
theorem c2411 (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : ¬ p 1 6 := fun t => c2395 h t _x19 _x21
  have h3 : p 0 5 := Classical.byContradiction (fun t => c226 h t h0 h2 h1 _x19)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c2402 h t _x19 _x21)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c2404 h t _x19 _x21)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c2410 h t _x19 _x21)
  have h7 : ¬ p 2 4 := fun t => c493 h h6 t h4 h5 _x21
  have h8 : p 0 2 := Classical.byContradiction (fun t => c108 h t h0 h2 h1 h7)
  have h9 : ¬ p 0 3 := fun t => c299 h t h8 h6 _x21 h5
  have h10 : ¬ p 3 6 := fun t => c297 h h3 h8 h6 t h5
  have h11 : ¬ p 0 4 := fun t => c1149 h t h8 h6 _x21 h5 h4
  have h12 : p 2 3 := Classical.byContradiction (fun t => c670 h h9 h0 h2 h1 h7 t)
  have h13 : p 1 5 := Classical.byContradiction (fun t => c1064 h h11 h9 h10 h2 t _x19)
  have h14 : p 1 3 := Classical.byContradiction (fun t => c184 h h11 h9 t h2 h1)
  exact c423 h h13 h14 h12 h6 _x21
theorem c2412 (_x3 : ¬ p 0 3) (_x17 : p 3 5) (_x11 : ¬ p 1 6) (_x15 : p 2 6) (_x21 : p 5 6) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h1 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h2 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h3 : p 3 4 := Classical.byContradiction (fun t => c180 h _x3 h1 _x11 h2 t)
  have h4 : ¬ p 2 3 := fun t => c481 h _x15 t h3 h0 _x21
  have h5 : ¬ p 2 4 := fun t => c493 h _x15 t h3 _x17 _x21
  exact c670 h _x3 h1 _x11 h2 h5 h4
theorem c2413 (_x17 : p 3 5) (_x11 : ¬ p 1 6) (_x10 : p 1 5) (_x15 : p 2 6) (_x21 : p 5 6) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h1 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h2 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h3 : p 0 3 := Classical.byContradiction (fun t => c2412 h t _x17 _x11 _x15 _x21)
  have h4 : ¬ p 0 2 := fun t => c299 h h3 t _x15 _x21 _x17
  have h5 : p 2 4 := Classical.byContradiction (fun t => c108 h h4 h1 _x11 h2 t)
  have h6 : ¬ p 3 4 := fun t => c493 h _x15 h5 t _x17 _x21
  have h7 : ¬ p 3 6 := fun t => c497 h _x15 h5 h0 _x17 t
  have h8 : ¬ p 0 6 := fun t => c1177 h t h3 _x17 h0 h5 _x15
  have h9 : ¬ p 1 4 := fun t => c447 h _x10 t h5 _x15 _x21
  exact c174 h h8 h1 h9 h6 h7
theorem c2414 (_x16 : ¬ p 3 4) (_x3 : p 0 3) (_x11 : ¬ p 1 6) (_x10 : p 1 5) (_x15 : p 2 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 5 := fun t => c2413 h t _x11 _x10 _x15 _x21
  have h1 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h2 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h3 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1026 h t h2 _x11 h3 _x16 h0)
  have h5 : ¬ p 2 3 := fun t => c303 h h4 _x3 t _x15 _x21
  have h6 : p 0 2 := Classical.byContradiction (fun t => c672 h t h2 _x11 h3 _x16 h5)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c386 h _x11 t h5 _x16 h3)
  have h8 : ¬ p 0 4 := fun t => c323 h t h6 _x15 _x21 h1
  have h9 : ¬ p 1 3 := fun t => c827 h _x3 h6 _x15 _x21 _x10 t
  have h10 : ¬ p 0 6 := fun t => c133 h t h6 h7 _x10 _x21
  exact c192 h h10 h8 _x16 h9 _x11
theorem c2415 (_x3 : p 0 3) (_x11 : ¬ p 1 6) (_x10 : p 1 5) (_x15 : p 2 6) (_x21 : p 5 6) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h1 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h2 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h3 : p 3 4 := Classical.byContradiction (fun t => c2414 h t _x3 _x11 _x10 _x15 _x21)
  have h4 : ¬ p 2 3 := fun t => c481 h _x15 t h3 h0 _x21
  have h5 : ¬ p 0 6 := fun t => c337 h t _x3 h3 h0 _x21
  have h6 : ¬ p 0 2 := fun t => c1151 h _x3 t _x15 _x21 h0 h3
  have h7 : p 3 6 := Classical.byContradiction (fun t => c60 h h6 h1 _x11 t h4)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c66 h h5 h6 h4 t _x11)
  have h9 : p 2 4 := Classical.byContradiction (fun t => c108 h h6 h1 _x11 h2 t)
  exact c1301 h _x10 h8 h7 _x15 h9 h0
theorem c2416 (_x11 : ¬ p 1 6) (_x10 : p 1 5) (_x15 : p 2 6) (_x21 : p 5 6) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h1 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h2 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h3 : ¬ p 3 5 := fun t => c2413 h t _x11 _x10 _x15 _x21
  have h4 : ¬ p 0 3 := fun t => c2415 h t _x11 _x10 _x15 _x21
  have h5 : p 3 4 := Classical.byContradiction (fun t => c180 h h4 h1 _x11 h2 t)
  have h6 : ¬ p 2 3 := fun t => c481 h _x15 t h5 h0 _x21
  have h7 : p 2 4 := Classical.byContradiction (fun t => c670 h h4 h1 _x11 h2 t h6)
  have h8 : ¬ p 1 3 := fun t => c1287 h _x10 t h5 h7 _x15 _x21
  have h9 : ¬ p 1 4 := fun t => c447 h _x10 t h7 _x15 _x21
  have h10 : p 0 4 := Classical.byContradiction (fun t => c184 h t h4 h8 _x11 h2)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c176 h h4 h1 h9 h2 t)
  have h12 : p 0 6 := Classical.byContradiction (fun t => c182 h t h4 h8 h9 h2)
  have h13 : ¬ p 1 2 := fun t => c965 h h12 h10 h0 _x10 t _x15
  have h14 : ¬ p 2 5 := fun t => c503 h _x15 t h0 h5 h11
  exact c28 h h4 h1 h13 h14 h3
theorem c2417 (_x16 : p 3 4) (_x3 : ¬ p 0 3) (_x10 : p 1 5) (_x15 : p 2 6) (_x21 : p 5 6) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c2416 h t _x10 _x15 _x21)
  have h2 : ¬ p 2 4 := fun t => c455 h h1 _x10 h0 t _x15
  have h3 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h4 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h5 : ¬ p 2 3 := fun t => c481 h _x15 t _x16 h0 _x21
  have h6 : ¬ p 3 6 := fun t => c479 h h1 _x10 h0 _x16 t
  have h7 : ¬ p 1 3 := fun t => c457 h h1 t _x16 h0 _x21
  have h8 : p 0 6 := Classical.byContradiction (fun t => c278 h t _x3 h5 h2 h4)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c632 h _x3 h3 t h2 h4 h6)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c648 h t h3 h7 h6 h4 h2)
  exact c133 h h8 h10 h9 _x10 _x21
theorem c2418 (_x3 : ¬ p 0 3) (_x10 : p 1 5) (_x15 : p 2 6) (_x21 : p 5 6) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c2416 h t _x10 _x15 _x21)
  have h2 : ¬ p 2 4 := fun t => c455 h h1 _x10 h0 t _x15
  have h3 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h4 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h5 : ¬ p 3 4 := fun t => c2417 h t _x3 _x10 _x15 _x21
  have h6 : p 1 2 := Classical.byContradiction (fun t => c4 h _x3 h3 t h2 h5)
  have h7 : ¬ p 1 4 := fun t => c443 h t h6 _x15 _x21 h0
  have h8 : p 2 3 := Classical.byContradiction (fun t => c10 h _x3 h3 h7 h2 t)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c176 h _x3 h3 h7 h4 t)
  exact c411 h _x10 h6 h8 h9 _x21
theorem c2419 (_x12 : p 2 3) (_x16 : ¬ p 3 4) (_x10 : p 1 5) (_x15 : p 2 6) (_x21 : p 5 6) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c2418 h t _x10 _x15 _x21)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c2416 h t _x10 _x15 _x21)
  have h3 : ¬ p 2 4 := fun t => c455 h h2 _x10 h1 t _x15
  have h4 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h5 : ¬ p 0 4 := fun t => c1163 h t h0 _x12 _x15 _x21 h1
  have h6 : ¬ p 0 5 := fun t => c303 h t h0 _x12 _x15 _x21
  have h7 : ¬ p 3 5 := fun t => c431 h h2 _x10 t _x12 _x15
  have h8 : ¬ p 1 3 := fun t => c423 h _x10 t _x12 _x15 _x21
  have h9 : p 1 2 := Classical.byContradiction (fun t => c618 h h6 h5 h3 t h8 h7)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c358 h t h6 h7 _x16 h4)
  exact c837 h h10 h0 _x12 h9 _x10 _x21
theorem c2420 (_x7 : p 1 2) (_x16 : ¬ p 3 4) (_x10 : p 1 5) (_x15 : p 2 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 2 3 := fun t => c2419 h t _x16 _x10 _x15 _x21
  have h1 : p 0 3 := Classical.byContradiction (fun t => c2418 h t _x10 _x15 _x21)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c2416 h t _x10 _x15 _x21)
  have h4 : ¬ p 2 4 := fun t => c455 h h3 _x10 h2 t _x15
  have h5 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h6 : ¬ p 1 4 := fun t => c443 h t _x7 _x15 _x21 h2
  have h7 : p 0 2 := Classical.byContradiction (fun t => c12 h t h5 h6 _x16 h0)
  have h8 : ¬ p 0 4 := fun t => c323 h t h7 _x15 _x21 h2
  have h9 : ¬ p 0 5 := fun t => c135 h t h7 _x7 h3 _x21
  have h10 : ¬ p 3 5 := fun t => c803 h h1 h7 _x7 h3 _x21 t
  exact c262 h h9 h8 h4 h0 h10
theorem c2421 (_x16 : ¬ p 3 4) (_x10 : p 1 5) (_x15 : p 2 6) (_x21 : p 5 6) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c2416 h t _x10 _x15 _x21)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h2 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h3 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h4 : ¬ p 2 3 := fun t => c2419 h t _x16 _x10 _x15 _x21
  have h5 : ¬ p 1 2 := fun t => c2420 h t _x16 _x10 _x15 _x21
  have h6 : p 0 6 := Classical.byContradiction (fun t => c626 h t h2 h5 h4 _x16 h3)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c2 h t h2 h5 h4 _x16)
  exact c233 h h6 h7 h1 _x10 h0
theorem c2422 (_x10 : p 1 5) (_x15 : p 2 6) (_x21 : p 5 6) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h1 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h2 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h3 : p 1 6 := Classical.byContradiction (fun t => c2416 h t _x10 _x15 _x21)
  have h4 : ¬ p 2 4 := fun t => c455 h h3 _x10 h0 t _x15
  have h5 : p 0 3 := Classical.byContradiction (fun t => c2418 h t _x10 _x15 _x21)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c2421 h t _x10 _x15 _x21)
  have h7 : ¬ p 3 6 := fun t => c479 h h3 _x10 h0 h6 t
  have h8 : ¬ p 0 2 := fun t => c1751 h h5 t _x15 h3 _x10 h0 h6
  have h9 : ¬ p 1 3 := fun t => c457 h h3 t h6 h0 _x21
  exact c648 h h8 h1 h9 h7 h2 h4
theorem c2423 (_x3 : p 0 3) (_x11 : p 1 6) (_x16 : p 3 4) (_x15 : p 2 6) (_x21 : p 5 6) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h1 : ¬ p 1 3 := fun t => c457 h _x11 t _x16 h0 _x21
  have h2 : ¬ p 2 3 := fun t => c481 h _x15 t _x16 h0 _x21
  have h3 : ¬ p 1 5 := fun t => c2422 h t _x15 _x21
  have h4 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h5 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h6 : ¬ p 0 6 := fun t => c337 h t _x3 _x16 h0 _x21
  have h7 : ¬ p 0 2 := fun t => c1151 h _x3 t _x15 _x21 h0 _x16
  have h8 : p 1 4 := Classical.byContradiction (fun t => c686 h h6 h7 h2 h1 t h5)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c36 h h7 h4 h3 t h2)
  exact c469 h _x11 h8 _x16 h9 _x21
theorem c2424 (_x11 : p 1 6) (_x16 : p 3 4) (_x15 : p 2 6) (_x21 : p 5 6) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h1 : ¬ p 2 3 := fun t => c481 h _x15 t _x16 h0 _x21
  have h2 : ¬ p 1 5 := fun t => c2422 h t _x15 _x21
  have h3 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h4 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h5 : ¬ p 0 3 := fun t => c2423 h t _x11 _x16 _x15 _x21
  have h6 : p 2 5 := Classical.byContradiction (fun t => c34 h h5 h3 h2 t h1)
  have h7 : ¬ p 3 6 := fun t => c503 h _x15 h6 h0 _x16 t
  have h8 : ¬ p 1 4 := fun t => c449 h _x11 t h0 h6 _x15
  exact c176 h h5 h3 h8 h4 h7
theorem c2425 (_x3 : ¬ p 0 3) (_x16 : p 3 4) (_x15 : p 2 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 1 6 := fun t => c2424 h t _x16 _x15 _x21
  have h1 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h2 : ¬ p 2 3 := fun t => c481 h _x15 t _x16 h1 _x21
  have h3 : ¬ p 1 5 := fun t => c2422 h t _x15 _x21
  have h4 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h5 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h6 : ¬ p 3 5 := fun t => c2412 h _x3 t h0 _x15 _x21
  have h7 : p 2 4 := Classical.byContradiction (fun t => c670 h _x3 h4 h0 h5 t h2)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c34 h _x3 h4 h3 t h2)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c1056 h t _x3 h6 h3 h0 h5)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c210 h t _x3 h6 h3 h0)
  exact c325 h h10 h9 h7 h8 _x21
theorem c2426 (_x16 : p 3 4) (_x15 : p 2 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 1 5 := fun t => c2422 h t _x15 _x21
  have h1 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h2 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h3 : ¬ p 2 3 := fun t => c481 h _x15 t _x16 h1 _x21
  have h4 : ¬ p 1 6 := fun t => c2424 h t _x16 _x15 _x21
  have h5 : p 0 3 := Classical.byContradiction (fun t => c2425 h t _x16 _x15 _x21)
  have h6 : ¬ p 0 6 := fun t => c337 h t h5 _x16 h1 _x21
  have h7 : ¬ p 0 2 := fun t => c1151 h h5 t _x15 _x21 h1 _x16
  have h8 : p 2 5 := Classical.byContradiction (fun t => c138 h h6 h7 t h0 h4)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c60 h h7 h2 h4 t h3)
  exact c503 h _x15 h8 h1 _x16 h9
theorem c2427 (_x11 : ¬ p 1 6) (_x15 : p 2 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 4 := fun t => c2426 h t _x15 _x21
  have h1 : ¬ p 1 5 := fun t => c2422 h t _x15 _x21
  have h2 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h3 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h4 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h5 : p 0 3 := Classical.byContradiction (fun t => c180 h t h3 _x11 h4 h0)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c478 h _x11 h1 t h0 h4)
  have h7 : ¬ p 0 2 := fun t => c299 h h5 t _x15 _x21 h6
  have h8 : p 2 4 := Classical.byContradiction (fun t => c108 h h7 h3 _x11 h4 t)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c672 h h7 h3 _x11 h4 h0 t)
  have h10 : ¬ p 3 6 := fun t => c497 h _x15 h8 h2 h6 t
  have h11 : ¬ p 0 4 := fun t => c1179 h t h5 h6 _x21 _x15 h8
  have h12 : ¬ p 0 5 := fun t => c303 h t h5 h9 _x15 _x21
  exact c1084 h h12 h11 h0 h10 _x11 h1
theorem c2428 (_x12 : p 2 3) (_x3 : p 0 3) (_x15 : p 2 6) (_x21 : p 5 6) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c2427 h t _x15 _x21)
  have h1 : ¬ p 3 4 := fun t => c2426 h t _x15 _x21
  have h2 : ¬ p 1 5 := fun t => c2422 h t _x15 _x21
  have h3 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h4 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h5 : ¬ p 0 4 := fun t => c1163 h t _x3 _x12 _x15 _x21 h3
  have h6 : ¬ p 0 5 := fun t => c303 h t _x3 _x12 _x15 _x21
  have h7 : p 3 5 := Classical.byContradiction (fun t => c154 h h5 h4 h2 t h1)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c168 h h6 h5 h1 t h2)
  have h9 : ¬ p 0 2 := fun t => c299 h _x3 t _x15 _x21 h7
  have h10 : ¬ p 1 4 := fun t => c1327 h h0 t h3 h7 _x12 _x15
  have h11 : ¬ p 2 4 := fun t => c1273 h h0 h8 _x12 t h3 _x21
  exact c90 h h6 h9 h11 h10 h2
theorem c2429 (_x2 : ¬ p 0 2) (_x3 : p 0 3) (_x15 : p 2 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 2 3 := fun t => c2428 h t _x3 _x15 _x21
  have h1 : p 1 6 := Classical.byContradiction (fun t => c2427 h t _x15 _x21)
  have h2 : ¬ p 3 4 := fun t => c2426 h t _x15 _x21
  have h3 : ¬ p 1 5 := fun t => c2422 h t _x15 _x21
  have h4 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h5 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h6 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h7 : p 3 5 := Classical.byContradiction (fun t => c36 h _x2 h5 h3 t h0)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c12 h _x2 h5 t h2 h0)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c266 h t _x2 h0 h2 h6)
  exact c1057 h h9 _x3 h7 h4 h8 h1
theorem c2430 (_x3 : p 0 3) (_x15 : p 2 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 4 := fun t => c2426 h t _x15 _x21
  have h1 : ¬ p 1 5 := fun t => c2422 h t _x15 _x21
  have h2 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h3 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h4 : p 0 2 := Classical.byContradiction (fun t => c2429 h t _x3 _x15 _x21)
  have h5 : ¬ p 0 4 := fun t => c323 h t h4 _x15 _x21 h2
  have h6 : ¬ p 3 5 := fun t => c299 h _x3 h4 _x15 _x21 t
  exact c154 h h5 h3 h1 h6 h0
theorem c2431 (_x12 : ¬ p 2 3) (_x2 : p 0 2) (_x15 : p 2 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 1 5 := fun t => c2422 h t _x15 _x21
  have h1 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h2 : ¬ p 3 4 := fun t => c2426 h t _x15 _x21
  have h3 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h4 : ¬ p 0 4 := fun t => c323 h t _x2 _x15 _x21 h3
  have h5 : p 3 5 := Classical.byContradiction (fun t => c154 h h4 h1 h0 t h2)
  have h6 : ¬ p 0 3 := fun t => c2430 h t _x15 _x21
  have h7 : p 1 6 := Classical.byContradiction (fun t => c2427 h t _x15 _x21)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c34 h h6 h1 h0 t _x12)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c2 h h4 h1 t _x12 h2)
  have h10 : ¬ p 1 3 := fun t => c425 h h7 t h5 h8 _x15
  have h11 : ¬ p 0 5 := fun t => c135 h t _x2 h9 h7 _x21
  exact c168 h h11 h4 h2 h10 h0
theorem c2432 (_x2 : p 0 2) (_x15 : p 2 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 3 := fun t => c2430 h t _x15 _x21
  have h1 : p 1 6 := Classical.byContradiction (fun t => c2427 h t _x15 _x21)
  have h2 : ¬ p 3 4 := fun t => c2426 h t _x15 _x21
  have h3 : ¬ p 1 5 := fun t => c2422 h t _x15 _x21
  have h4 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h5 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h6 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h7 : ¬ p 0 4 := fun t => c323 h t _x2 _x15 _x21 h4
  have h8 : p 3 5 := Classical.byContradiction (fun t => c154 h h7 h5 h3 t h2)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c2431 h t _x2 _x15 _x21)
  have h10 : ¬ p 0 6 := fun t => c289 h t _x2 h9 h8 _x21
  have h11 : ¬ p 1 2 := fun t => c409 h h1 t h9 h8 _x21
  have h12 : p 1 3 := Classical.byContradiction (fun t => c170 h h10 h5 t h2 h6)
  have h13 : p 2 4 := Classical.byContradiction (fun t => c4 h h0 h5 h11 t h2)
  exact c1273 h h1 h12 h9 h13 h4 _x21
theorem c2433 (_x12 : p 2 3) (_x17 : p 3 5) (_x15 : p 2 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c2432 h t _x15 _x21
  have h1 : ¬ p 0 3 := fun t => c2430 h t _x15 _x21
  have h2 : p 1 6 := Classical.byContradiction (fun t => c2427 h t _x15 _x21)
  have h3 : ¬ p 3 4 := fun t => c2426 h t _x15 _x21
  have h4 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h5 : ¬ p 1 4 := fun t => c1327 h h2 t h4 _x17 _x12 _x15
  have h6 : ¬ p 1 2 := fun t => c409 h h2 t _x12 _x17 _x21
  exact c16 h h1 h0 h6 h5 h3
theorem c2434 (_x12 : ¬ p 2 3) (_x15 : p 2 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c2432 h t _x15 _x21
  have h1 : ¬ p 0 3 := fun t => c2430 h t _x15 _x21
  have h2 : p 1 6 := Classical.byContradiction (fun t => c2427 h t _x15 _x21)
  have h3 : ¬ p 3 4 := fun t => c2426 h t _x15 _x21
  have h4 : ¬ p 1 5 := fun t => c2422 h t _x15 _x21
  have h5 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h6 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h7 : p 2 5 := Classical.byContradiction (fun t => c34 h h1 h6 h4 t _x12)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c12 h h0 h6 t h3 _x12)
  exact c449 h h2 h8 h5 h7 _x15
theorem c2435 (_x15 : p 2 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : ¬ p 1 5 := fun t => c2422 h t _x15 _x21
  have h3 : ¬ p 3 4 := fun t => c2426 h t _x15 _x21
  have h4 : p 1 6 := Classical.byContradiction (fun t => c2427 h t _x15 _x21)
  have h5 : ¬ p 0 3 := fun t => c2430 h t _x15 _x21
  have h6 : ¬ p 0 2 := fun t => c2432 h t _x15 _x21
  have h7 : p 2 3 := Classical.byContradiction (fun t => c2434 h t _x15 _x21)
  have h8 : ¬ p 3 5 := fun t => c2433 h h7 t _x15 _x21
  have h9 : p 0 4 := Classical.byContradiction (fun t => c154 h t h0 h2 h8 h3)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c1010 h t h0 h2 h8 h3 h1)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c40 h h5 h6 t h2 h8)
  have h12 : p 2 4 := Classical.byContradiction (fun t => c548 h h6 h0 h2 h8 h3 t)
  exact c119 h h10 h9 h12 h11 h4
theorem c2436 (_x3 : ¬ p 0 3) (_x16 : ¬ p 3 4) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 2 6 := fun t => c2435 h t _x21
  have h1 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h2 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h3 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h4 : p 1 6 := Classical.byContradiction (fun t => c180 h _x3 h2 t h3 _x16)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c636 h _x3 h2 t h0 h3 _x16)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c276 h _x3 t h0 h3 _x16)
  have h7 : ¬ p 2 4 := fun t => c433 h h4 h5 t h1 _x21
  have h8 : ¬ p 0 5 := fun t => c135 h t h6 h5 h4 _x21
  have h9 : ¬ p 0 4 := fun t => c923 h t h6 h5 h4 _x21 h1
  have h10 : p 0 6 := Classical.byContradiction (fun t => c282 h t _x3 _x16 h7 h0)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c1172 h h8 _x3 _x16 h3 h0 t)
  have h12 : p 2 3 := Classical.byContradiction (fun t => c280 h h9 _x3 t h0 h3)
  have h13 : ¬ p 1 4 := fun t => c937 h h10 h6 h11 h1 t h4
  have h14 : ¬ p 3 5 := fun t => c289 h h10 h6 h12 t _x21
  exact c150 h h8 h2 h13 _x16 h14
theorem c2437 (_x11 : p 1 6) (_x14 : p 2 5) (_x2 : p 0 2) (_x16 : ¬ p 3 4) (_x21 : p 5 6) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c2436 h t _x16 _x21)
  have h1 : ¬ p 3 6 := fun t => c295 h h0 _x2 _x14 _x21 t
  have h2 : ¬ p 2 6 := fun t => c2435 h t _x21
  have h3 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h4 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h5 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h6 : ¬ p 1 3 := fun t => c819 h h0 _x2 _x14 _x21 _x11 t
  have h7 : p 1 2 := Classical.byContradiction (fun t => c396 h h6 t h2 h5 _x16)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c172 h t h4 h6 h1 h5)
  exact c923 h h8 _x2 h7 _x11 _x21 h3
theorem c2438 (_x17 : ¬ p 3 5) (_x2 : p 0 2) (_x16 : ¬ p 3 4) (_x21 : p 5 6) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c2436 h t _x16 _x21)
  have h1 : ¬ p 2 6 := fun t => c2435 h t _x21
  have h2 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h3 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h4 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h5 : p 2 5 := Classical.byContradiction (fun t => c502 h h1 t _x17 _x16 h4)
  have h6 : ¬ p 3 6 := fun t => c295 h h0 _x2 h5 _x21 t
  have h7 : ¬ p 1 6 := fun t => c2437 h t h5 _x2 _x16 _x21
  have h8 : p 1 5 := Classical.byContradiction (fun t => c478 h h7 t _x17 _x16 h4)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c178 h t h3 h7 h6 _x16)
  have h10 : ¬ p 2 3 := fun t => c255 h h9 h0 t h5 h2
  exact c2134 h _x2 h3 h9 h8 h10 h6 h2 _x21
theorem c2439 (_x11 : ¬ p 1 6) (_x2 : p 0 2) (_x16 : ¬ p 3 4) (_x21 : p 5 6) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c2436 h t _x16 _x21)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c2438 h t _x2 _x16 _x21)
  have h3 : ¬ p 2 4 := fun t => c247 h h1 _x2 t h0 h2
  have h4 : ¬ p 2 6 := fun t => c2435 h t _x21
  have h5 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h6 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h7 : p 0 4 := Classical.byContradiction (fun t => c106 h t h5 _x11 h4 h3)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c402 h _x11 t _x16 h3 h4)
  have h9 : ¬ p 2 3 := fun t => c243 h h7 _x2 t h2 h0
  have h10 : ¬ p 1 2 := fun t => c555 h h7 _x2 t h8 h2 h0
  exact c386 h _x11 h10 h9 _x16 h6
theorem c2440 (_x2 : p 0 2) (_x16 : ¬ p 3 4) (_x21 : p 5 6) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c2436 h t _x16 _x21)
  have h1 : ¬ p 2 6 := fun t => c2435 h t _x21
  have h2 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h3 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h4 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h5 : p 3 5 := Classical.byContradiction (fun t => c2438 h t _x2 _x16 _x21)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c2439 h t _x2 _x16 _x21)
  have h7 : ¬ p 1 2 := fun t => c803 h h0 _x2 t h6 _x21 h5
  have h8 : p 1 3 := Classical.byContradiction (fun t => c396 h t h7 h1 h4 _x16)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c100 h t h3 h7 h1 h4)
  exact c1043 h h9 h0 h8 h6 _x21 h2
theorem c2441 (_x16 : ¬ p 3 4) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 2 6 := fun t => c2435 h t _x21
  have h1 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h2 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h3 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h4 : p 0 3 := Classical.byContradiction (fun t => c2436 h t _x16 _x21)
  have h5 : ¬ p 0 2 := fun t => c2440 h t _x16 _x21
  have h6 : p 1 4 := Classical.byContradiction (fun t => c104 h h5 h2 t h3 h0)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c644 h h5 h2 t _x16 h3 h0)
  have h8 : ¬ p 0 6 := fun t => c1033 h t h4 h7 h6 h1 _x21
  have h9 : ¬ p 3 6 := fun t => c467 h h6 h7 t _x21 h1
  have h10 : ¬ p 0 5 := fun t => c157 h t h4 h7 h6 h1
  have h11 : p 2 3 := Classical.byContradiction (fun t => c266 h h8 h5 t _x16 h3)
  have h12 : p 2 4 := Classical.byContradiction (fun t => c270 h h8 h5 t _x16 h9)
  have h13 : p 3 5 := Classical.byContradiction (fun t => c358 h h8 h10 t _x16 h3)
  have h14 : ¬ p 1 5 := fun t => c373 h t h7 h11 h12 h1
  have h15 : ¬ p 1 2 := fun t => c363 h h6 t h11 h13 h1
  exact c142 h h8 h10 h14 h15 h0
theorem c2442 (_x8 : p 1 3) (_x4 : p 0 4) (_x13 : p 2 4) (_x17 : p 3 5) (_x9 : p 1 4) (_x21 : p 5 6) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c2441 h t _x21)
  have h1 : ¬ p 1 6 := fun t => c469 h t _x9 h0 _x17 _x21
  have h2 : ¬ p 2 6 := fun t => c2435 h t _x21
  have h3 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h4 : ¬ p 2 5 := fun t => c379 h _x9 _x8 _x17 t _x13
  have h5 : ¬ p 0 5 := fun t => c165 h t _x4 _x9 _x8 _x17
  exact c130 h h5 h3 h1 h2 h4
theorem c2443 (_x4 : p 0 4) (_x17 : p 3 5) (_x2 : ¬ p 0 2) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : ¬ p 2 6 := fun t => c2435 h t _x21
  have h3 : p 1 4 := Classical.byContradiction (fun t => c104 h _x2 h0 t h1 h2)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c2441 h t _x21)
  have h5 : ¬ p 1 6 := fun t => c469 h t h3 h4 _x17 _x21
  have h6 : p 2 4 := Classical.byContradiction (fun t => c108 h _x2 h0 h5 h1 t)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h8 : ¬ p 1 3 := fun t => c2442 h t _x4 h6 _x17 h3 _x21
  have h9 : p 0 3 := Classical.byContradiction (fun t => c68 h t _x2 h2 h5 h8)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c56 h _x2 h0 h8 t h2)
  exact c347 h _x4 h9 h10 _x21 h7
theorem c2444 (_x17 : p 3 5) (_x2 : ¬ p 0 2) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h1 : ¬ p 2 6 := fun t => c2435 h t _x21
  have h2 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h3 : p 1 4 := Classical.byContradiction (fun t => c104 h _x2 h2 t h0 h1)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c2441 h t _x21)
  have h5 : ¬ p 1 6 := fun t => c469 h t h3 h4 _x17 _x21
  have h6 : p 2 4 := Classical.byContradiction (fun t => c108 h _x2 h2 h5 h0 t)
  have h7 : ¬ p 0 4 := fun t => c2443 h t _x17 _x2 _x21
  have h8 : p 1 2 := Classical.byContradiction (fun t => c100 h h7 h2 t h1 h0)
  have h9 : ¬ p 1 5 := fun t => c365 h t h8 h6 h4 _x17
  have h10 : ¬ p 2 5 := fun t => c369 h h3 h8 t _x17 h4
  exact c892 h h7 h2 h9 h10 h1 h0
theorem c2445 (_x14 : ¬ p 2 5) (_x4 : ¬ p 0 4) (_x11 : ¬ p 1 6) (_x2 : ¬ p 0 2) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 5 := fun t => c2444 h t _x2 _x21
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : ¬ p 2 6 := fun t => c2435 h t _x21
  have h3 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h4 : p 1 4 := Classical.byContradiction (fun t => c104 h _x2 h3 t h1 h2)
  have h5 : p 3 4 := Classical.byContradiction (fun t => c2441 h t _x21)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c130 h t h3 _x11 h2 _x14)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c1176 h _x4 t h0 _x14 h2 h1)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c936 h _x4 _x2 _x14 t _x11 h1)
  exact c161 h h6 h7 h5 h4 h8
theorem c2446 (_x14 : p 2 5) (_x7 : p 1 2) (_x2 : ¬ p 0 2) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h1 : ¬ p 2 6 := fun t => c2435 h t _x21
  have h2 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h3 : p 1 4 := Classical.byContradiction (fun t => c104 h _x2 h2 t h0 h1)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c2441 h t _x21)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h6 : ¬ p 1 3 := fun t => c371 h t _x7 _x14 h5 h4
  have h7 : ¬ p 3 6 := fun t => c1257 h h3 _x7 _x14 _x21 t h4
  exact c56 h _x2 h2 h6 h7 h1
theorem c2447 (_x11 : ¬ p 1 6) (_x14 : ¬ p 2 5) (_x2 : ¬ p 0 2) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 5 := fun t => c2444 h t _x2 _x21
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2441 h t _x21)
  have h2 : ¬ p 2 6 := fun t => c2435 h t _x21
  have h3 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h4 : p 0 5 := Classical.byContradiction (fun t => c130 h t h3 _x11 h2 _x14)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c788 h _x2 h3 _x11 t h0 _x14)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c2445 h _x14 t _x11 _x2 _x21)
  exact c351 h h4 h6 h1 h5 _x21
theorem c2448 (_x14 : ¬ p 2 5) (_x2 : ¬ p 0 2) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 5 := fun t => c2444 h t _x2 _x21
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2441 h t _x21)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h3 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h4 : p 1 3 := Classical.byContradiction (fun t => c32 h _x2 h3 t h0 _x14)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c2447 h t _x14 _x2 _x21)
  exact c457 h h5 h4 h1 h2 _x21
theorem c2449 (_x11 : p 1 6) (_x2 : ¬ p 0 2) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h1 : ¬ p 2 6 := fun t => c2435 h t _x21
  have h2 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h3 : p 2 5 := Classical.byContradiction (fun t => c2448 h t _x2 _x21)
  have h4 : ¬ p 1 2 := fun t => c2446 h h3 t _x2 _x21
  have h5 : p 0 4 := Classical.byContradiction (fun t => c100 h t h2 h4 h1 h0)
  have h6 : ¬ p 3 5 := fun t => c2444 h t _x2 _x21
  have h7 : p 1 4 := Classical.byContradiction (fun t => c104 h _x2 h2 t h0 h1)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c2441 h t _x21)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h10 : ¬ p 1 3 := fun t => c457 h _x11 t h8 h9 _x21
  have h11 : ¬ p 0 5 := fun t => c231 h t h5 h7 _x11 _x21
  exact c38 h h11 _x2 h4 h10 h6
theorem c2450 (_x2 : ¬ p 0 2) (_x21 : p 5 6) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c2441 h t _x21)
  have h1 : ¬ p 2 6 := fun t => c2435 h t _x21
  have h2 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h3 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h4 : ¬ p 3 5 := fun t => c2444 h t _x2 _x21
  have h5 : p 2 5 := Classical.byContradiction (fun t => c2448 h t _x2 _x21)
  have h6 : ¬ p 1 2 := fun t => c2446 h h5 t _x2 _x21
  have h7 : p 0 4 := Classical.byContradiction (fun t => c100 h t h2 h6 h1 h3)
  have h8 : ¬ p 1 6 := fun t => c2449 h t _x2 _x21
  have h9 : p 2 4 := Classical.byContradiction (fun t => c108 h _x2 h2 h8 h3 t)
  have h10 : ¬ p 3 6 := fun t => c495 h h5 h9 h0 t _x21
  have h11 : p 1 3 := Classical.byContradiction (fun t => c56 h _x2 h2 t h10 h1)
  have h12 : p 1 5 := Classical.byContradiction (fun t => c418 h t h6 h1 h10 h4)
  have h13 : p 0 5 := Classical.byContradiction (fun t => c298 h t _x2 h1 h10 h4)
  exact c167 h h13 h7 h0 h11 h12
theorem c2452 (_x5 : ¬ p 0 5) (_x17 : ¬ p 3 5) (_x11 : ¬ p 1 6) (_x7 : ¬ p 1 2) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h1 : ¬ p 2 6 := fun t => c2435 h t _x21
  have h2 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h3 : p 0 4 := Classical.byContradiction (fun t => c100 h t h2 _x7 h1 h0)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c2450 h t _x21)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c782 h _x5 h2 _x11 h1 t _x17)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c754 h _x5 h2 _x7 h1 t _x17)
  exact c1115 h h3 h4 h6 h7 _x21 h5
theorem c2453 (_x17 : ¬ p 3 5) (_x11 : ¬ p 1 6) (_x7 : ¬ p 1 2) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h1 : ¬ p 2 6 := fun t => c2435 h t _x21
  have h2 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h3 : p 0 4 := Classical.byContradiction (fun t => c100 h t h2 _x7 h1 h0)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c2450 h t _x21)
  have h5 : p 3 4 := Classical.byContradiction (fun t => c2441 h t _x21)
  have h6 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c2452 h t _x17 _x11 _x7 _x21)
  have h8 : ¬ p 3 6 := fun t => c351 h h7 h3 h5 t _x21
  have h9 : ¬ p 2 3 := fun t => c241 h h7 h4 t h5 h6
  have h10 : p 1 5 := Classical.byContradiction (fun t => c418 h t _x7 h1 h8 _x17)
  exact c2134 h h4 h2 h3 h10 h9 h8 h6 _x21
theorem c2454 (_x11 : ¬ p 1 6) (_x7 : ¬ p 1 2) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h1 : ¬ p 2 6 := fun t => c2435 h t _x21
  have h2 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h3 : p 0 4 := Classical.byContradiction (fun t => c100 h t h2 _x7 h1 h0)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c2450 h t _x21)
  have h5 : p 3 4 := Classical.byContradiction (fun t => c2441 h t _x21)
  have h6 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c2453 h t _x11 _x7 _x21)
  have h8 : ¬ p 2 3 := fun t => c243 h h3 h4 t h7 h6
  have h9 : ¬ p 0 6 := fun t => c349 h t h3 h5 h7 _x21
  have h10 : p 0 3 := Classical.byContradiction (fun t => c58 h t h2 _x11 h1 h8)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c50 h h9 h2 _x7 h8 t)
  exact c347 h h3 h10 h11 _x21 h6
theorem c2455 (_x17 : p 3 5) (_x7 : ¬ p 1 2) (_x21 : p 5 6) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c2441 h t _x21)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c2454 h t _x7 _x21)
  have h3 : ¬ p 1 3 := fun t => c457 h h2 t h0 h1 _x21
  have h4 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h5 : ¬ p 2 6 := fun t => c2435 h t _x21
  have h6 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h7 : p 0 4 := Classical.byContradiction (fun t => c100 h t h6 _x7 h5 h4)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c2450 h t _x21)
  have h9 : ¬ p 1 4 := fun t => c469 h h2 t h0 _x17 _x21
  have h10 : ¬ p 2 3 := fun t => c243 h h7 h8 t _x17 h1
  exact c400 h h9 h3 h10 h5 h4
theorem c2456 (_x12 : ¬ p 2 3) (_x7 : ¬ p 1 2) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 5 := fun t => c2455 h t _x7 _x21
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2441 h t _x21)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c2454 h t _x7 _x21)
  have h4 : ¬ p 1 3 := fun t => c457 h h3 t h1 h2 _x21
  have h5 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h6 : ¬ p 2 6 := fun t => c2435 h t _x21
  have h7 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h8 : p 0 4 := Classical.byContradiction (fun t => c100 h t h7 _x7 h6 h5)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c26 h t h7 _x7 _x12 h0)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c400 h t h4 _x12 h6 h5)
  exact c231 h h9 h8 h10 h3 _x21
theorem c2457 (_x7 : ¬ p 1 2) (_x21 : p 5 6) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c2450 h t _x21)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2441 h t _x21)
  have h2 : ¬ p 2 6 := fun t => c2435 h t _x21
  have h3 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h4 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h5 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h6 : p 0 4 := Classical.byContradiction (fun t => c100 h t h4 _x7 h2 h5)
  have h7 : ¬ p 3 5 := fun t => c2455 h t _x7 _x21
  have h8 : p 2 3 := Classical.byContradiction (fun t => c2456 h t _x7 _x21)
  have h9 : ¬ p 0 5 := fun t => c241 h t h0 h8 h1 h3
  have h10 : ¬ p 3 6 := fun t => c1115 h h6 h0 h8 t _x21 h3
  exact c754 h h9 h4 _x7 h2 h10 h7
theorem c2458 (_x4 : p 0 4) (_x17 : ¬ p 3 5) (_x21 : p 5 6) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c2457 h t _x21)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c2450 h t _x21)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c2441 h t _x21)
  have h3 : ¬ p 2 6 := fun t => c2435 h t _x21
  have h4 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h5 : ¬ p 1 6 := fun t => c923 h _x4 h1 h0 t _x21 h4
  have h6 : ¬ p 1 3 := fun t => c13 h _x4 h1 h0 t h2
  have h7 : ¬ p 1 5 := fun t => c87 h _x4 h1 h0 t h4
  have h8 : p 2 5 := Classical.byContradiction (fun t => c426 h h5 h6 _x17 t h3)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c432 h h5 h7 _x17 t h3)
  have h10 : ¬ p 0 3 := fun t => c251 h t h1 h8 h4 h2
  have h11 : ¬ p 3 6 := fun t => c1137 h _x4 h1 h8 _x21 t h2
  have h12 : ¬ p 0 5 := fun t => c241 h t h1 h9 h2 h4
  exact c212 h h12 h10 h11 h5 h7
theorem c2459 (_x12 : p 2 3) (_x4 : ¬ p 0 4) (_x21 : p 5 6) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c2457 h t _x21)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c2450 h t _x21)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c2441 h t _x21)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h4 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h5 : ¬ p 0 5 := fun t => c241 h t h1 _x12 h2 h3
  have h6 : ¬ p 1 6 := fun t => c1225 h t h0 _x12 h2 h3 _x21
  have h7 : ¬ p 1 5 := fun t => c361 h t h0 _x12 h2 h3
  exact c236 h h5 _x4 h4 h6 h7
theorem c2460 (_x17 : ¬ p 3 5) (_x21 : p 5 6) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c2457 h t _x21)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c2450 h t _x21)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c2441 h t _x21)
  have h3 : ¬ p 2 6 := fun t => c2435 h t _x21
  have h4 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h5 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h6 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h7 : ¬ p 0 4 := fun t => c2458 h t _x17 _x21
  have h8 : ¬ p 2 3 := fun t => c2459 h t h7 _x21
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1210 h t h7 h6 h3 h8 _x17)
  have h10 : p 1 3 := Classical.byContradiction (fun t => c640 h h7 h5 t h8 h3 h6)
  exact c553 h h9 h1 h0 h10 h2 h4
theorem c2461 (_x4 : ¬ p 0 4) (_x21 : p 5 6) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c2460 h t _x21)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c2457 h t _x21)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c2450 h t _x21)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c2441 h t _x21)
  have h4 : ¬ p 2 6 := fun t => c2435 h t _x21
  have h5 : p 4 5 := Classical.byContradiction (fun t => c2411 h t _x21)
  have h6 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h7 : ¬ p 2 3 := fun t => c2459 h t _x4 _x21
  have h8 : p 0 3 := Classical.byContradiction (fun t => c280 h _x4 t h7 h4 h6)
  have h9 : ¬ p 0 6 := fun t => c337 h t h8 h3 h5 _x21
  have h10 : ¬ p 1 6 := fun t => c1631 h h8 h2 h1 t _x21 h5 h3
  have h11 : ¬ p 2 5 := fun t => c251 h h8 h2 t h5 h3
  have h12 : ¬ p 1 5 := fun t => c563 h h8 h2 h1 t h5 h3
  have h13 : ¬ p 2 4 := fun t => c247 h h8 h2 t h5 h0
  exact c962 h h9 _x4 h13 h11 h12 h10
theorem c2462 (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c2363 h t _x21
  have h1 : ¬ p 2 6 := fun t => c2435 h t _x21
  have h2 : p 3 4 := Classical.byContradiction (fun t => c2441 h t _x21)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c2450 h t _x21)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c2457 h t _x21)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c2460 h t _x21)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c2461 h t _x21)
  have h7 : ¬ p 1 5 := fun t => c561 h h6 h3 h4 t h5 h2
  have h8 : ¬ p 0 6 := fun t => c349 h t h6 h2 h5 _x21
  have h9 : ¬ p 2 5 := fun t => c249 h h6 h3 t h5 h2
  exact c126 h h8 h0 h7 h9 h1
theorem c2463 (_x14 : ¬ p 2 5) (_x18 : ¬ p 3 6) (_x8 : ¬ p 1 3) (_x10 : ¬ p 1 5) (_x2 : p 0 2) (_x12 : ¬ p 2 3) (_x4 : p 0 4) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 2 6 := Classical.byContradiction (fun t => c424 h _x10 _x8 _x12 t h0)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c430 h t _x10 _x14 _x12 _x18)
  have h3 : ¬ p 4 6 := fun t => c111 h _x4 _x2 _x7 h2 t
  have h4 : ¬ p 1 4 := fun t => c115 h _x4 _x2 h1 h2 t
  exact c1280 h h4 _x8 _x12 _x14 h0 h3
theorem c2464 (_x19 : p 4 5) (_x2 : p 0 2) (_x12 : ¬ p 2 3) (_x4 : p 0 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 5 := fun t => c87 h _x4 _x2 _x7 t _x19
  have h2 : ¬ p 1 3 := fun t => c555 h _x4 _x2 _x7 t _x17 _x19
  have h3 : p 2 6 := Classical.byContradiction (fun t => c424 h h1 h2 _x12 t h0)
  have h4 : ¬ p 3 6 := fun t => c1143 h _x4 _x2 h3 t _x17 _x19
  have h5 : p 2 5 := Classical.byContradiction (fun t => c2463 h t h4 h2 h1 _x2 _x12 _x4 _x7)
  have h6 : ¬ p 3 4 := fun t => c249 h _x4 _x2 h5 _x17 t
  have h7 : ¬ p 0 1 := fun t => c75 h _x4 t _x7 h5 _x19
  have h8 : p 4 6 := Classical.byContradiction (fun t => c460 h h1 h2 h6 t h0)
  have h9 : p 0 3 := Classical.byContradiction (fun t => c200 h t h7 h1 h0 h4)
  exact c1175 h _x4 h9 _x17 h5 h3 h8
theorem c2465 (_x20 : p 4 6) (_x15 : p 2 6) (_x16 : ¬ p 3 4) (_x19 : ¬ p 4 5) (_x2 : p 0 2) (_x4 : p 0 4) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 1 := fun t => c99 h _x4 t _x7 _x15 _x20
  have h2 : ¬ p 1 6 := fun t => c111 h _x4 _x2 _x7 t _x20
  have h3 : p 1 3 := Classical.byContradiction (fun t => c458 h h2 t _x16 _x19 h0)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c1032 h t h1 h2 h0 _x19 _x16)
  exact c711 h _x4 h4 h3 _x7 _x15 _x20
theorem c2466 (_x8 : p 1 3) (_x14 : p 2 5) (_x20 : ¬ p 4 6) (_x15 : p 2 6) (_x19 : ¬ p 4 5) (_x2 : p 0 2) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 1 6 := fun t => c425 h t _x8 _x17 _x14 _x15
  have h1 : ¬ p 0 5 := fun t => c37 h t _x2 _x7 _x8 _x17
  have h2 : ¬ p 0 1 := fun t => c31 h _x2 t _x8 _x17 _x14
  exact c226 h h1 h2 h0 _x20 _x19
theorem c2467 (_x16 : ¬ p 3 4) (_x2 : p 0 2) (_x12 : ¬ p 2 3) (_x4 : p 0 4) (_x17 : p 3 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 4 5 := fun t => c2464 h t _x2 _x12 _x4 _x17 _x7
  have h2 : p 2 6 := Classical.byContradiction (fun t => c482 h t _x12 _x16 h1 h0)
  have h3 : ¬ p 4 6 := fun t => c2465 h t h2 _x16 h1 _x2 _x4 _x7
  have h4 : p 2 5 := Classical.byContradiction (fun t => c484 h t _x12 _x16 h3 h0)
  have h5 : ¬ p 1 3 := fun t => c2466 h t h4 h3 h2 h1 _x2 _x17 _x7
  have h6 : p 1 5 := Classical.byContradiction (fun t => c460 h t h5 _x16 h3 h0)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c458 h t h5 _x16 h1 h0)
  have h8 : ¬ p 0 3 := fun t => c39 h t _x2 _x7 h6 _x17
  have h9 : ¬ p 0 5 := fun t => c139 h t _x2 h2 h7 h6
  have h10 : ¬ p 0 6 := fun t => c137 h t _x2 h4 h6 h7
  exact c2306 h h1 h9 _x7 h10 h8 h2 h6 h3
theorem c2468 (_x2 : p 0 2) (_x12 : ¬ p 2 3) (_x7 : p 1 2) (_x4 : p 0 4) (_x17 : p 3 5) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 4 5 := fun t => c2464 h t _x2 _x12 _x4 _x17 _x7
  have h2 : p 3 4 := Classical.byContradiction (fun t => c2467 h t _x2 _x12 _x4 _x17 _x7)
  have h3 : ¬ p 1 5 := fun t => c561 h _x4 _x2 _x7 t _x17 h2
  have h4 : ¬ p 1 3 := fun t => c13 h _x4 _x2 _x7 t h2
  have h5 : ¬ p 2 5 := fun t => c249 h _x4 _x2 t _x17 h2
  have h6 : p 2 4 := Classical.byContradiction (fun t => c374 h h3 h4 _x12 t h1)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c422 h t h4 _x12 h5 h0)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c2463 h h5 t h4 h3 _x2 _x12 _x4 _x7)
  exact c389 h h7 _x7 h6 h2 h8
end A5.SevenCirc
