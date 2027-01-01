import A5SevenCircS07
namespace A5.SevenCirc
variable {p:P} (h:Bad p)
include h
theorem c2187 (_x11 : p 1 6) (_x4 : p 0 4) (_x12 : p 2 3) (_x2 : p 0 2) (_x17 : ¬ p 3 5) (_x10 : ¬ p 1 5) (_x18 : ¬ p 3 6) (_x19 : ¬ p 4 5) (_x20 : p 4 6) : False := by
  have h0 : ¬ p 1 2 := fun t => c111 h _x4 _x2 t _x11 _x20
  have h1 : ¬ p 1 3 := fun t => c687 h _x4 _x2 _x12 t _x11 _x20
  have h2 : p 2 6 := Classical.byContradiction (fun t => c418 h _x10 h0 t _x18 _x17)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c368 h h1 h0 t _x19 _x17)
  have h4 : ¬ p 1 4 := fun t => c115 h _x4 _x2 h2 _x11 t
  have h5 : ¬ p 0 3 := fun t => c279 h _x4 t _x12 h2 _x20
  have h6 : ¬ p 0 1 := fun t => c105 h _x4 t _x11 h2 h3
  exact c152 h h5 h6 h4 _x19 _x17
theorem c2188 (_x12 : p 2 3) (_x2 : p 0 2) (_x10 : ¬ p 1 5) (_x18 : ¬ p 3 6) (_x14 : ¬ p 2 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 5 := fun t => c2185 h t _x10 _x18 _x14 _x20 _x21
  have h1 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h2 : p 0 4 := Classical.byContradiction (fun t => c2186 h t _x12 _x2 h0 _x10 _x18 _x14 h1 _x20)
  have h3 : ¬ p 1 6 := fun t => c2187 h t h2 _x12 _x2 h0 _x10 _x18 h1 _x20
  have h4 : p 1 4 := Classical.byContradiction (fun t => c474 h h3 t h1 h0 _x18)
  have h5 : p 3 4 := Classical.byContradiction (fun t => c480 h h3 _x10 h1 t _x18)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c414 h h3 t _x14 h0 _x18)
  have h7 : ¬ p 0 3 := fun t => c23 h h2 t _x12 h6 h4
  have h8 : ¬ p 0 5 := fun t => c1107 h t _x2 _x12 h5 _x20 _x21
  exact c212 h h8 h7 _x18 h3 _x10
theorem c2189 (_x4 : p 0 4) (_x11 : p 1 6) (_x12 : ¬ p 2 3) (_x2 : p 0 2) (_x17 : ¬ p 3 5) (_x10 : ¬ p 1 5) (_x18 : ¬ p 3 6) (_x19 : ¬ p 4 5) (_x20 : p 4 6) : False := by
  have h0 : ¬ p 1 2 := fun t => c111 h _x4 _x2 t _x11 _x20
  have h1 : p 1 4 := Classical.byContradiction (fun t => c364 h t h0 _x12 _x17 _x19)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c418 h _x10 h0 t _x18 _x17)
  exact c115 h _x4 _x2 h2 _x11 h1
theorem c2190 (_x2 : p 0 2) (_x10 : ¬ p 1 5) (_x18 : ¬ p 3 6) (_x14 : ¬ p 2 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 5 := fun t => c2185 h t _x10 _x18 _x14 _x20 _x21
  have h1 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h2 : ¬ p 2 3 := fun t => c2188 h t _x2 _x10 _x18 _x14 _x20 _x21
  have h3 : p 1 6 := Classical.byContradiction (fun t => c430 h t _x10 _x14 h2 _x18)
  have h4 : ¬ p 0 4 := fun t => c2189 h t h3 h2 _x2 h0 _x10 _x18 h1 _x20
  have h5 : p 0 3 := Classical.byContradiction (fun t => c256 h h4 t h2 _x14 h1)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c2095 h t h4 _x10 h2 h0 _x20 _x21)
  have h7 : ¬ p 1 3 := fun t => c699 h h5 _x2 h6 _x20 h3 t
  have h8 : ¬ p 0 1 := fun t => c107 h _x2 t h3 _x20 h6
  exact c148 h h4 h8 h7 h0 h1
theorem c2191 (_x3 : p 0 3) (_x1 : p 0 1) (_x4 : p 0 4) (_x12 : ¬ p 2 3) (_x10 : ¬ p 1 5) (_x18 : ¬ p 3 6) (_x14 : ¬ p 2 5) (_x19 : ¬ p 4 5) (_x20 : p 4 6) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c430 h t _x10 _x14 _x12 _x18)
  have h1 : ¬ p 1 3 := fun t => c183 h _x4 _x3 t h0 _x20
  have h2 : ¬ p 3 4 := fun t => c179 h _x3 _x1 h0 _x20 t
  have h3 : p 2 6 := Classical.byContradiction (fun t => c428 h _x10 h1 _x18 t _x14)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c362 h _x10 t _x12 h2 _x19)
  exact c99 h _x4 _x1 h4 h3 _x20
theorem c2192 (_x12 : ¬ p 2 3) (_x2 : ¬ p 0 2) (_x17 : ¬ p 3 5) (_x10 : ¬ p 1 5) (_x18 : ¬ p 3 6) (_x14 : ¬ p 2 5) (_x19 : ¬ p 4 5) (_x20 : p 4 6) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c294 h t _x2 _x14 _x17 _x18)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c244 h t _x2 _x12 _x17 _x19)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c430 h t _x10 _x14 _x12 _x18)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c36 h _x2 t _x10 _x17 _x12)
  have h4 : ¬ p 0 3 := fun t => c2191 h t h3 h1 _x12 _x10 _x18 _x14 _x19 _x20
  have h5 : p 2 4 := Classical.byContradiction (fun t => c248 h h4 _x2 t _x19 _x17)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c40 h h4 _x2 t _x10 _x17)
  exact c119 h h0 h1 h5 h6 h2
theorem c2193 (_x3 : ¬ p 0 3) (_x11 : p 1 6) (_x4 : p 0 4) (_x6 : p 0 6) (_x2 : ¬ p 0 2) (_x17 : ¬ p 3 5) (_x10 : ¬ p 1 5) (_x19 : ¬ p 4 5) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c248 h _x3 _x2 t _x19 _x17)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c40 h _x3 _x2 t _x10 _x17)
  exact c119 h _x6 _x4 h0 h1 _x11
theorem c2194 (_x11 : p 1 6) (_x4 : p 0 4) (_x12 : p 2 3) (_x6 : p 0 6) (_x2 : ¬ p 0 2) (_x17 : ¬ p 3 5) (_x10 : ¬ p 1 5) (_x19 : ¬ p 4 5) (_x20 : p 4 6) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c2193 h t _x11 _x4 _x6 _x2 _x17 _x10 _x19)
  have h1 : ¬ p 2 4 := fun t => c277 h _x6 h0 _x12 t _x20
  have h2 : ¬ p 1 2 := fun t => c71 h _x6 h0 _x12 t _x11
  have h3 : ¬ p 1 3 := fun t => c183 h _x4 h0 t _x11 _x20
  exact c368 h h3 h2 h1 _x19 _x17
theorem c2195 (_x4 : p 0 4) (_x2 : ¬ p 0 2) (_x17 : ¬ p 3 5) (_x10 : ¬ p 1 5) (_x18 : ¬ p 3 6) (_x14 : ¬ p 2 5) (_x19 : ¬ p 4 5) (_x20 : p 4 6) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2192 h t _x2 _x17 _x10 _x18 _x14 _x19 _x20)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c294 h t _x2 _x14 _x17 _x18)
  have h2 : ¬ p 1 6 := fun t => c2194 h t _x4 h0 h1 _x2 _x17 _x10 _x19 _x20
  have h3 : p 1 4 := Classical.byContradiction (fun t => c474 h h2 t _x19 _x17 _x18)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c816 h t _x2 _x14 _x10 h2 _x18)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c414 h h2 t _x14 _x17 _x18)
  exact c23 h _x4 h4 h0 h5 h3
theorem c2196 (_x10 : ¬ p 1 5) (_x18 : ¬ p 3 6) (_x14 : ¬ p 2 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h1 : ¬ p 3 5 := fun t => c2185 h t _x10 _x18 _x14 _x20 _x21
  have h2 : ¬ p 0 2 := fun t => c2190 h t _x10 _x18 _x14 _x20 _x21
  have h3 : p 0 6 := Classical.byContradiction (fun t => c294 h t h2 _x14 h1 _x18)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c2192 h t h2 h1 _x10 _x18 _x14 h0 _x20)
  have h5 : ¬ p 0 4 := fun t => c2195 h t h2 h1 _x10 _x18 _x14 h0 _x20
  have h6 : p 1 4 := Classical.byContradiction (fun t => c92 h h5 h2 _x14 _x10 t)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c250 h h5 h2 _x14 h1 t)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c1144 h h5 h2 t _x18 h1 h0)
  have h9 : ¬ p 1 3 := fun t => c399 h h6 t h4 h8 _x20
  have h10 : ¬ p 0 1 := fun t => c653 h h3 t h6 h7 h4 h8
  exact c148 h h5 h10 h9 h1 h0
theorem c2197 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x17 : ¬ p 3 5) (_x10 : p 1 5) (_x14 : ¬ p 2 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h1 : p 2 3 := Classical.byContradiction (fun t => c244 h _x4 _x2 t _x17 h0)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c250 h _x4 _x2 _x14 _x17 t)
  have h3 : ¬ p 1 3 := fun t => c459 h _x10 t h2 _x20 _x21
  have h4 : ¬ p 1 2 := fun t => c1227 h _x10 t h1 h2 _x20 _x21
  exact c556 h _x4 _x2 h4 h3 _x17 h0
theorem c2198 (_x2 : ¬ p 0 2) (_x17 : ¬ p 3 5) (_x18 : ¬ p 3 6) (_x14 : ¬ p 2 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c2196 h t _x18 _x14 _x20 _x21)
  have h1 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h2 : p 0 6 := Classical.byContradiction (fun t => c294 h t _x2 _x14 _x17 _x18)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c2197 h t _x2 _x17 h0 _x14 _x20 _x21)
  have h4 : ¬ p 0 1 := fun t => c223 h h3 t h0 _x21 _x20
  have h5 : ¬ p 1 4 := fun t => c229 h h2 h3 t h0 _x21
  exact c80 h _x2 h4 h5 h1 _x14
theorem c2199 (_x4 : p 0 4) (_x17 : ¬ p 3 5) (_x18 : ¬ p 3 6) (_x14 : ¬ p 2 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c2198 h t _x17 _x18 _x14 _x20 _x21)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2196 h t _x18 _x14 _x20 _x21)
  have h2 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h3 : ¬ p 0 1 := fun t => c223 h _x4 t h1 _x21 _x20
  have h4 : ¬ p 1 2 := fun t => c919 h _x4 h0 t h1 _x21 _x20
  have h5 : p 0 6 := Classical.byContradiction (fun t => c750 h t h3 h4 _x14 _x17 _x18)
  have h6 : ¬ p 1 4 := fun t => c229 h h5 _x4 t h1 _x21
  have h7 : p 2 3 := Classical.byContradiction (fun t => c364 h h6 h4 t _x17 h2)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c370 h h6 h4 _x14 _x17 t)
  exact c265 h h5 h0 h7 h8 _x20
theorem c2200 (_x17 : ¬ p 3 5) (_x18 : ¬ p 3 6) (_x14 : ¬ p 2 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c2196 h t _x18 _x14 _x20 _x21)
  have h1 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h2 : p 0 2 := Classical.byContradiction (fun t => c2198 h t _x17 _x18 _x14 _x20 _x21)
  have h3 : ¬ p 0 4 := fun t => c2199 h t _x17 _x18 _x14 _x20 _x21
  have h4 : p 0 6 := Classical.byContradiction (fun t => c354 h t h3 h1 _x17 _x18)
  have h5 : ¬ p 1 2 := fun t => c133 h h4 h2 t h0 _x21
  have h6 : p 0 1 := Classical.byContradiction (fun t => c76 h h3 t h5 _x14 h1)
  have h7 : ¬ p 2 4 := fun t => c899 h h2 h6 h0 _x21 _x20 t
  have h8 : ¬ p 2 6 := fun t => c127 h h2 h6 h0 _x21 t
  exact c498 h h8 h7 h1 _x17 _x18
theorem c2201 (_x6 : p 0 6) (_x4 : ¬ p 0 4) (_x2 : p 0 2) (_x18 : ¬ p 3 6) (_x14 : ¬ p 2 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c2200 h t _x18 _x14 _x20 _x21)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2196 h t _x18 _x14 _x20 _x21)
  have h2 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h3 : ¬ p 2 3 := fun t => c289 h _x6 _x2 t h0 _x21
  have h4 : ¬ p 1 2 := fun t => c133 h _x6 _x2 t h1 _x21
  have h5 : p 0 3 := Classical.byContradiction (fun t => c256 h _x4 t h3 _x14 h2)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c76 h _x4 t h4 _x14 h2)
  have h7 : ¬ p 3 4 := fun t => c1019 h h5 h6 h1 _x21 _x20 t
  have h8 : ¬ p 1 4 := fun t => c1053 h _x6 h5 h0 h1 t _x20
  have h9 : ¬ p 1 6 := fun t => c209 h _x6 h5 h0 h1 t
  have h10 : ¬ p 2 6 := fun t => c299 h h5 _x2 t _x21 h0
  exact c408 h h9 h8 h7 h3 h10
theorem c2202 (_x4 : ¬ p 0 4) (_x2 : p 0 2) (_x18 : ¬ p 3 6) (_x14 : ¬ p 2 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c2200 h t _x18 _x14 _x20 _x21)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2196 h t _x18 _x14 _x20 _x21)
  have h2 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h3 : ¬ p 0 6 := fun t => c2201 h t _x4 _x2 _x18 _x14 _x20 _x21
  have h4 : p 2 6 := Classical.byContradiction (fun t => c330 h h3 _x4 h2 _x14 t)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c1206 h h3 _x4 h2 _x14 t _x18)
  have h6 : ¬ p 0 3 := fun t => c299 h t _x2 h4 _x21 h0
  have h7 : ¬ p 1 4 := fun t => c1329 h h1 t _x20 h4 h5 h0
  have h8 : ¬ p 1 6 := fun t => c431 h t h1 h0 h5 h4
  exact c188 h _x4 h6 _x18 h8 h7
theorem c2203 (_x2 : p 0 2) (_x18 : ¬ p 3 6) (_x14 : ¬ p 2 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c2200 h t _x18 _x14 _x20 _x21)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2196 h t _x18 _x14 _x20 _x21)
  have h2 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h3 : p 0 4 := Classical.byContradiction (fun t => c2202 h t _x2 _x18 _x14 _x20 _x21)
  have h4 : ¬ p 0 1 := fun t => c223 h h3 t h1 _x21 _x20
  have h5 : ¬ p 0 3 := fun t => c343 h h3 t h0 _x21 _x20
  have h6 : ¬ p 2 3 := fun t => c1111 h h3 _x2 t h0 _x21 _x20
  have h7 : ¬ p 1 2 := fun t => c919 h h3 _x2 t h1 _x21 _x20
  have h8 : p 0 6 := Classical.byContradiction (fun t => c50 h t h4 h7 h6 _x18)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c516 h h5 h4 h7 _x14 h2 t)
  exact c349 h h8 h3 h9 h0 _x21
theorem c2204 (_x4 : p 0 4) (_x18 : ¬ p 3 6) (_x14 : ¬ p 2 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c2203 h t _x18 _x14 _x20 _x21
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2200 h t _x18 _x14 _x20 _x21)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c2196 h t _x18 _x14 _x20 _x21)
  have h3 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h4 : ¬ p 0 1 := fun t => c223 h _x4 t h2 _x21 _x20
  have h5 : ¬ p 0 3 := fun t => c343 h _x4 t h1 _x21 _x20
  have h6 : p 1 4 := Classical.byContradiction (fun t => c80 h h0 h4 t h3 _x14)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c252 h h5 h0 _x14 h3 t)
  have h8 : ¬ p 0 6 := fun t => c229 h t _x4 h6 h2 _x21
  have h9 : ¬ p 1 3 := fun t => c463 h h6 t h1 _x21 _x20
  have h10 : ¬ p 1 6 := fun t => c477 h t h2 h1 h7 _x20
  have h11 : p 1 2 := Classical.byContradiction (fun t => c62 h h8 h0 t h9 _x18)
  have h12 : p 2 3 := Classical.byContradiction (fun t => c60 h h0 h4 h10 _x18 t)
  exact c1227 h h2 h11 h12 h7 _x20 _x21
theorem c2205 (_x6 : ¬ p 0 6) (_x18 : ¬ p 3 6) (_x14 : ¬ p 2 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 4 := fun t => c2204 h t _x18 _x14 _x20 _x21
  have h1 : ¬ p 0 2 := fun t => c2203 h t _x18 _x14 _x20 _x21
  have h2 : p 3 5 := Classical.byContradiction (fun t => c2200 h t _x18 _x14 _x20 _x21)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c2196 h t _x18 _x14 _x20 _x21)
  have h4 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h5 : p 2 6 := Classical.byContradiction (fun t => c330 h _x6 h0 h4 _x14 t)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c1206 h _x6 h0 h4 _x14 t _x18)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c1134 h _x6 h1 _x14 h4 t _x18)
  have h8 : ¬ p 1 3 := fun t => c423 h h3 t h6 h5 _x21
  have h9 : ¬ p 1 2 := fun t => c1265 h h3 t h5 _x20 h7 h2
  have h10 : ¬ p 2 4 := fun t => c493 h h5 t h7 h2 _x21
  exact c738 h _x6 h0 h10 h9 h8 _x18
theorem c2206 (_x1 : p 0 1) (_x12 : p 2 3) (_x6 : p 0 6) (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x17 : p 3 5) (_x10 : p 1 5) (_x18 : ¬ p 3 6) (_x20 : p 4 6) : False := by
  have h0 : ¬ p 3 4 := fun t => c1009 h _x6 _x1 _x10 _x17 t _x20
  have h1 : ¬ p 2 6 := fun t => c773 h _x6 _x1 _x10 _x17 _x12 t
  exact c274 h _x4 _x2 h1 _x18 h0
theorem c2207 (_x12 : p 2 3) (_x18 : ¬ p 3 6) (_x14 : ¬ p 2 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c2205 h t _x18 _x14 _x20 _x21)
  have h1 : ¬ p 0 4 := fun t => c2204 h t _x18 _x14 _x20 _x21
  have h2 : ¬ p 0 2 := fun t => c2203 h t _x18 _x14 _x20 _x21
  have h3 : p 3 5 := Classical.byContradiction (fun t => c2200 h t _x18 _x14 _x20 _x21)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c2196 h t _x18 _x14 _x20 _x21)
  have h5 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h6 : ¬ p 0 1 := fun t => c2206 h t _x12 h0 h1 h2 h3 h4 _x18 _x20
  have h7 : p 1 2 := Classical.byContradiction (fun t => c76 h h1 h6 t _x14 h5)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c80 h h2 h6 t h5 _x14)
  exact c1231 h h8 h7 _x12 h3 _x21 _x20
theorem c2208 (_x18 : ¬ p 3 6) (_x14 : ¬ p 2 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2196 h t _x18 _x14 _x20 _x21)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c2200 h t _x18 _x14 _x20 _x21)
  have h3 : ¬ p 0 4 := fun t => c2204 h t _x18 _x14 _x20 _x21
  have h4 : p 0 6 := Classical.byContradiction (fun t => c2205 h t _x18 _x14 _x20 _x21)
  have h5 : ¬ p 2 3 := fun t => c2207 h t _x18 _x14 _x20 _x21
  have h6 : p 0 3 := Classical.byContradiction (fun t => c256 h h3 t h5 _x14 h0)
  have h7 : ¬ p 1 4 := fun t => c1053 h h4 h6 h2 h1 t _x20
  have h8 : ¬ p 1 3 := fun t => c205 h h4 h6 t h1 _x21
  exact c376 h h7 h8 h5 _x14 h0
theorem c2209 (_x6 : p 0 6) (_x4 : ¬ p 0 4) (_x9 : ¬ p 1 4) (_x17 : p 3 5) (_x10 : p 1 5) (_x18 : p 3 6) (_x14 : ¬ p 2 5) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c197 h _x6 t _x10 _x17 _x18
  have h1 : p 1 2 := Classical.byContradiction (fun t => c76 h _x4 h0 t _x14 _x19)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c80 h t h0 _x9 _x19 _x14)
  exact c133 h _x6 h2 h1 _x10 _x21
theorem c2210 (_x4 : ¬ p 0 4) (_x9 : ¬ p 1 4) (_x21 : p 5 6) (_x17 : p 3 5) (_x10 : p 1 5) (_x18 : p 3 6) (_x14 : ¬ p 2 5) (_x19 : ¬ p 4 5) : False := by
  have h0 : ¬ p 0 6 := fun t => c2209 h t _x4 _x9 _x17 _x10 _x18 _x14 _x19 _x21
  have h1 : p 2 6 := Classical.byContradiction (fun t => c330 h h0 _x4 _x19 _x14 t)
  have h2 : ¬ p 1 2 := fun t => c417 h _x10 t h1 _x18 _x17
  have h3 : p 0 1 := Classical.byContradiction (fun t => c76 h _x4 t h2 _x14 _x19)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c968 h h0 _x4 _x19 _x14 h2 t)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c94 h t _x4 _x9 h2 _x14)
  exact c201 h h5 h3 h4 _x18 _x17
theorem c2211 (_x17 : p 3 5) (_x10 : p 1 5) (_x14 : ¬ p 2 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c2208 h t _x14 _x20 _x21)
  have h1 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h2 : ¬ p 1 4 := fun t => c475 h _x10 t _x20 h0 _x17
  have h3 : p 0 4 := Classical.byContradiction (fun t => c2210 h t h2 _x21 _x17 _x10 h0 _x14 h1)
  have h4 : ¬ p 0 1 := fun t => c223 h h3 t _x10 _x21 _x20
  have h5 : ¬ p 0 3 := fun t => c343 h h3 t _x17 _x21 _x20
  have h6 : p 0 2 := Classical.byContradiction (fun t => c80 h t h4 h2 h1 _x14)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c538 h h5 h4 h2 h1 _x14 t)
  exact c267 h h3 h6 h7 h0 _x20
theorem c2212 (_x9 : ¬ p 1 4) (_x4 : p 0 4) (_x10 : p 1 5) (_x14 : ¬ p 2 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c223 h _x4 t _x10 _x21 _x20
  have h1 : ¬ p 3 5 := fun t => c2211 h t _x10 _x14 _x20 _x21
  have h2 : p 3 6 := Classical.byContradiction (fun t => c2208 h t _x14 _x20 _x21)
  have h3 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h4 : p 0 2 := Classical.byContradiction (fun t => c80 h t h0 _x9 h3 _x14)
  have h5 : ¬ p 2 3 := fun t => c267 h _x4 h4 t h2 _x20
  have h6 : ¬ p 1 2 := fun t => c919 h _x4 h4 t _x10 _x21 _x20
  exact c364 h _x9 h6 h5 h1 h3
theorem c2213 (_x4 : p 0 4) (_x10 : p 1 5) (_x14 : ¬ p 2 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c2208 h t _x14 _x20 _x21)
  have h1 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h2 : ¬ p 0 1 := fun t => c223 h _x4 t _x10 _x21 _x20
  have h3 : p 1 4 := Classical.byContradiction (fun t => c2212 h t _x4 _x10 _x14 _x20 _x21)
  have h4 : ¬ p 3 4 := fun t => c471 h _x10 h3 t h0 _x21
  have h5 : ¬ p 0 3 := fun t => c1067 h _x4 t h0 _x21 _x10 h3
  have h6 : p 1 2 := Classical.byContradiction (fun t => c516 h h5 h2 t _x14 h1 h4)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c252 h h5 t _x14 h1 h4)
  exact c919 h _x4 h7 h6 _x10 _x21 _x20
theorem c2214 (_x1 : ¬ p 0 1) (_x10 : p 1 5) (_x14 : ¬ p 2 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 5 := fun t => c2211 h t _x10 _x14 _x20 _x21
  have h1 : ¬ p 0 4 := fun t => c2213 h t _x10 _x14 _x20 _x21
  have h2 : p 0 2 := Classical.byContradiction (fun t => c2197 h h1 t h0 _x10 _x14 _x20 _x21)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c2208 h t _x14 _x20 _x21)
  have h4 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h5 : p 1 3 := Classical.byContradiction (fun t => c148 h h1 _x1 t h0 h4)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c76 h h1 _x1 t _x14 h4)
  have h7 : ¬ p 2 4 := fun t => c391 h h5 h6 t _x20 h3
  have h8 : ¬ p 0 3 := fun t => c799 h t h2 h6 _x10 _x21 h3
  exact c260 h h1 h8 h0 _x14 h7
theorem c2215 (_x10 : p 1 5) (_x14 : ¬ p 2 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c2208 h t _x14 _x20 _x21)
  have h1 : ¬ p 3 5 := fun t => c2211 h t _x10 _x14 _x20 _x21
  have h2 : ¬ p 0 4 := fun t => c2213 h t _x10 _x14 _x20 _x21
  have h3 : p 0 2 := Classical.byContradiction (fun t => c2197 h h2 t h1 _x10 _x14 _x20 _x21)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c2214 h t _x10 _x14 _x20 _x21)
  have h5 : ¬ p 0 3 := fun t => c199 h t h4 _x10 _x21 h0
  have h6 : ¬ p 2 4 := fun t => c899 h h3 h4 _x10 _x21 _x20 t
  exact c260 h h2 h5 h1 _x14 h6
theorem c2216 (_x3 : ¬ p 0 3) (_x2 : p 0 2) (_x1 : p 0 1) (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 5) (_x18 : p 3 6) (_x14 : ¬ p 2 5) (_x19 : ¬ p 4 5) (_x20 : p 4 6) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c160 h _x4 _x3 t _x10 _x19)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c256 h _x4 _x3 t _x14 _x19)
  have h2 : ¬ p 2 6 := fun t => c55 h _x2 _x1 h0 _x18 t
  have h3 : ¬ p 2 4 := fun t => c647 h _x2 _x1 h0 _x18 _x20 t
  have h4 : ¬ p 1 6 := fun t => c59 h _x2 _x1 t _x18 h1
  exact c456 h h4 _x10 _x19 h3 h2
theorem c2217 (_x8 : p 1 3) (_x9 : ¬ p 1 4) (_x2 : p 0 2) (_x1 : p 0 1) (_x4 : ¬ p 0 4) (_x18 : p 3 6) (_x14 : ¬ p 2 5) (_x19 : ¬ p 4 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 2 6 := fun t => c55 h _x2 _x1 _x8 _x18 t
  have h1 : ¬ p 0 5 := fun t => c195 h t _x1 _x8 _x18 _x21
  have h2 : p 0 6 := Classical.byContradiction (fun t => c330 h t _x4 _x19 _x14 h0)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c94 h h1 _x4 _x9 t _x14)
  exact c61 h h2 _x2 h3 _x8 _x18
theorem c2218 (_x2 : p 0 2) (_x1 : p 0 1) (_x4 : ¬ p 0 4) (_x14 : ¬ p 2 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 1 5 := fun t => c2215 h t _x14 _x20 _x21
  have h1 : p 3 6 := Classical.byContradiction (fun t => c2208 h t _x14 _x20 _x21)
  have h2 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h3 : p 0 3 := Classical.byContradiction (fun t => c2216 h t _x2 _x1 _x4 h0 h1 _x14 h2 _x20)
  have h4 : ¬ p 1 4 := fun t => c175 h h3 _x1 t _x20 h1
  have h5 : ¬ p 2 4 := fun t => c271 h h3 _x2 t _x20 h1
  have h6 : ¬ p 1 3 := fun t => c2217 h t h4 _x2 _x1 _x4 h1 _x14 h2 _x21
  have h7 : p 2 3 := Classical.byContradiction (fun t => c376 h h4 h6 t _x14 h2)
  have h8 : p 3 5 := Classical.byContradiction (fun t => c380 h h4 h6 t _x14 h5)
  have h9 : ¬ p 0 5 := fun t => c291 h t _x2 h7 h1 _x21
  have h10 : ¬ p 1 6 := fun t => c59 h _x2 _x1 t h1 h7
  have h11 : ¬ p 2 6 := fun t => c299 h h3 _x2 t _x21 h8
  exact c956 h h9 _x4 h4 h10 h11 _x14
theorem c2219 (_x1 : p 0 1) (_x4 : ¬ p 0 4) (_x14 : ¬ p 2 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 1 5 := fun t => c2215 h t _x14 _x20 _x21
  have h1 : p 3 6 := Classical.byContradiction (fun t => c2208 h t _x14 _x20 _x21)
  have h2 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h3 : ¬ p 0 2 := fun t => c2218 h t _x1 _x4 _x14 _x20 _x21
  have h4 : p 1 4 := Classical.byContradiction (fun t => c92 h _x4 h3 _x14 h0 t)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c88 h _x4 h3 t h0 h2)
  have h6 : ¬ p 0 3 := fun t => c175 h t _x1 h4 _x20 h1
  have h7 : ¬ p 2 3 := fun t => c387 h h4 h5 t h1 _x20
  exact c256 h _x4 h6 h7 _x14 h2
theorem c2220 (_x4 : ¬ p 0 4) (_x14 : ¬ p 2 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 1 5 := fun t => c2215 h t _x14 _x20 _x21
  have h1 : p 3 6 := Classical.byContradiction (fun t => c2208 h t _x14 _x20 _x21)
  have h2 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h3 : ¬ p 0 1 := fun t => c2219 h t _x4 _x14 _x20 _x21
  have h4 : p 2 4 := Classical.byContradiction (fun t => c82 h _x4 h3 h0 _x14 t)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c76 h _x4 h3 t _x14 h2)
  have h6 : ¬ p 1 3 := fun t => c391 h t h5 h4 _x20 h1
  have h7 : p 3 5 := Classical.byContradiction (fun t => c148 h _x4 h3 h6 t h2)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c520 h _x4 h3 h6 t _x14 h2)
  exact c487 h h4 h8 h7 _x21 _x20
theorem c2221 (_x12 : p 2 3) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x10 : ¬ p 1 5) (_x18 : p 3 6) (_x14 : ¬ p 2 5) (_x19 : ¬ p 4 5) (_x20 : p 4 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c267 h _x4 t _x12 _x18 _x20
  have h1 : p 1 4 := Classical.byContradiction (fun t => c80 h h0 _x1 t _x19 _x14)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c84 h h0 _x1 _x10 _x19 t)
  have h3 : ¬ p 1 6 := fun t => c405 h t h1 h2 _x12 _x18
  have h4 : ¬ p 0 6 := fun t => c285 h t _x4 h2 _x12 _x18
  exact c138 h h4 h0 _x14 _x10 h3
theorem c2222 (_x1 : ¬ p 0 1) (_x14 : ¬ p 2 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c2220 h t _x14 _x20 _x21)
  have h1 : ¬ p 1 5 := fun t => c2215 h t _x14 _x20 _x21
  have h2 : p 3 6 := Classical.byContradiction (fun t => c2208 h t _x14 _x20 _x21)
  have h3 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h4 : ¬ p 2 3 := fun t => c2221 h t _x1 h0 h1 h2 _x14 h3 _x20
  have h5 : p 0 3 := Classical.byContradiction (fun t => c34 h t _x1 h1 _x14 h4)
  have h6 : ¬ p 3 5 := fun t => c343 h h0 h5 t _x21 _x20
  have h7 : p 0 2 := Classical.byContradiction (fun t => c36 h t _x1 h1 h6 h4)
  have h8 : ¬ p 2 4 := fun t => c271 h h5 h7 t _x20 h2
  have h9 : p 1 4 := Classical.byContradiction (fun t => c382 h h1 t h8 h4 h6)
  have h10 : p 1 3 := Classical.byContradiction (fun t => c374 h h1 t h4 h8 h3)
  have h11 : ¬ p 1 2 := fun t => c679 h h5 h7 t h9 _x20 h2
  have h12 : ¬ p 1 6 := fun t => c187 h h0 h5 h2 t h9
  have h13 : ¬ p 0 5 := fun t => c1071 h t h0 h9 h10 h2 _x21
  have h14 : ¬ p 0 6 := fun t => c189 h t h0 h9 h10 h2
  exact c864 h h14 h13 h6 h4 h11 h12
theorem c2223 (_x12 : ¬ p 2 3) (_x14 : ¬ p 2 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c2220 h t _x14 _x20 _x21)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c2208 h t _x14 _x20 _x21)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c2222 h t _x14 _x20 _x21)
  have h3 : ¬ p 1 3 := fun t => c171 h h0 h2 t h1 _x20
  have h4 : ¬ p 1 5 := fun t => c2215 h t _x14 _x20 _x21
  have h5 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h6 : p 1 4 := Classical.byContradiction (fun t => c376 h t h3 _x12 _x14 h5)
  have h7 : ¬ p 0 3 := fun t => c175 h t h2 h6 _x20 h1
  have h8 : ¬ p 0 5 := fun t => c219 h t h2 h6 _x20 _x21
  have h9 : p 0 2 := Classical.byContradiction (fun t => c44 h h7 t _x14 h4 h3)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c48 h h8 h7 _x12 t h4)
  have h11 : ¬ p 2 6 := fun t => c103 h h9 h2 h6 _x20 t
  have h12 : ¬ p 0 6 := fun t => c109 h t h9 h10 h6 _x20
  exact c834 h h12 h7 h3 h4 _x14 h11
theorem c2224 (_x14 : ¬ p 2 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h1 : p 3 6 := Classical.byContradiction (fun t => c2208 h t _x14 _x20 _x21)
  have h2 : ¬ p 1 5 := fun t => c2215 h t _x14 _x20 _x21
  have h3 : p 0 4 := Classical.byContradiction (fun t => c2220 h t _x14 _x20 _x21)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c2222 h t _x14 _x20 _x21)
  have h5 : ¬ p 1 3 := fun t => c171 h h3 h4 t h1 _x20
  have h6 : p 2 3 := Classical.byContradiction (fun t => c2223 h t _x14 _x20 _x21)
  have h7 : ¬ p 0 2 := fun t => c267 h h3 t h6 h1 _x20
  have h8 : ¬ p 1 2 := fun t => c627 h h3 h4 t h6 h1 _x20
  have h9 : ¬ p 3 5 := fun t => c2180 h h6 h7 t h2 _x14 _x20 _x21
  have h10 : p 0 5 := Classical.byContradiction (fun t => c38 h t h7 h8 h5 h9)
  have h11 : p 2 4 := Classical.byContradiction (fun t => c368 h h5 h8 t h0 h9)
  exact c1191 h h10 h3 h11 h6 h1 _x21
theorem c2225 (_x7 : ¬ p 1 2) (_x2 : ¬ p 0 2) (_x12 : p 2 3) (_x10 : ¬ p 1 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h1 : ¬ p 3 4 := fun t => c483 h h0 _x12 t _x20 _x21
  have h2 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h3 : p 0 4 := Classical.byContradiction (fun t => c88 h t _x2 _x7 _x10 h2)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c564 h t _x2 _x7 _x10 h2 h1)
  exact c1159 h h3 h4 _x12 h0 _x21 _x20
theorem c2226 (_x7 : p 1 2) (_x10 : ¬ p 1 5) (_x1 : p 0 1) (_x18 : p 3 6) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h1 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h2 : ¬ p 0 3 := fun t => c751 h t _x1 _x7 h0 _x21 _x18
  have h3 : ¬ p 0 4 := fun t => c871 h t _x1 _x7 h0 _x21 _x20
  have h4 : ¬ p 1 3 := fun t => c415 h t _x7 h0 _x21 _x18
  exact c160 h h3 h2 h4 _x10 h1
theorem c2227 (_x12 : p 2 3) (_x10 : ¬ p 1 5) (_x1 : p 0 1) (_x18 : p 3 6) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 1 2 := fun t => c2226 h t _x10 _x1 _x18 _x20 _x21
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h2 : ¬ p 3 4 := fun t => c483 h h1 _x12 t _x20 _x21
  have h3 : p 0 2 := Classical.byContradiction (fun t => c2225 h h0 t _x12 _x10 _x20 _x21)
  have h4 : ¬ p 0 4 := fun t => c319 h t h3 h1 _x21 _x20
  have h5 : ¬ p 1 3 := fun t => c767 h h3 _x1 t _x18 _x21 h1
  have h6 : ¬ p 0 5 := fun t => c291 h t h3 _x12 _x18 _x21
  exact c168 h h6 h4 h2 h5 _x10
theorem c2228 (_x10 : ¬ p 1 5) (_x1 : p 0 1) (_x18 : p 3 6) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h1 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h2 : ¬ p 1 2 := fun t => c2226 h t _x10 _x1 _x18 _x20 _x21
  have h3 : ¬ p 2 3 := fun t => c2227 h t _x10 _x1 _x18 _x20 _x21
  have h4 : p 3 4 := Classical.byContradiction (fun t => c362 h _x10 h2 h3 t h1)
  have h5 : ¬ p 2 4 := fun t => c495 h h0 t h4 _x18 _x21
  have h6 : p 1 3 := Classical.byContradiction (fun t => c374 h _x10 t h3 h5 h1)
  have h7 : ¬ p 0 5 := fun t => c195 h t _x1 h6 _x18 _x21
  have h8 : ¬ p 0 4 := fun t => c171 h t _x1 h6 _x18 _x20
  exact c96 h h7 h8 h5 h2 _x10
theorem c2229 (_x9 : p 1 4) (_x12 : ¬ p 2 3) (_x1 : p 0 1) (_x18 : p 3 6) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c2228 h t _x1 _x18 _x20 _x21)
  have h1 : ¬ p 0 4 := fun t => c223 h t _x1 h0 _x21 _x20
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h3 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h4 : ¬ p 3 5 := fun t => c475 h h0 _x9 _x20 _x18 t
  have h5 : ¬ p 0 2 := fun t => c887 h t _x1 _x9 _x20 _x21 h2
  exact c244 h h1 h5 _x12 h4 h3
theorem c2230 (_x12 : ¬ p 2 3) (_x1 : p 0 1) (_x18 : p 3 6) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c2228 h t _x1 _x18 _x20 _x21)
  have h1 : ¬ p 0 4 := fun t => c223 h t _x1 h0 _x21 _x20
  have h2 : ¬ p 0 3 := fun t => c199 h t _x1 h0 _x21 _x18
  have h3 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h4 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h5 : ¬ p 1 4 := fun t => c2229 h t _x12 _x1 _x18 _x20 _x21
  have h6 : p 1 2 := Classical.byContradiction (fun t => c24 h h1 h2 _x12 t h5)
  have h7 : ¬ p 2 4 := fun t => c435 h h0 h6 t _x20 _x21
  have h8 : ¬ p 1 3 := fun t => c415 h t h6 h3 _x21 _x18
  have h9 : ¬ p 0 6 := fun t => c121 h t _x1 h6 h3 _x21
  have h10 : p 2 6 := Classical.byContradiction (fun t => c714 h h9 h2 h8 h5 h7 t)
  have h11 : p 0 5 := Classical.byContradiction (fun t => c254 h t h2 _x12 h7 h4)
  have h12 : p 1 6 := Classical.byContradiction (fun t => c740 h h9 h1 h7 _x12 h8 t)
  exact c129 h h11 _x1 h12 h10 h3
theorem c2231 (_x1 : p 0 1) (_x18 : p 3 6) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2228 h t _x1 _x18 _x20 _x21)
  have h2 : ¬ p 0 3 := fun t => c199 h t _x1 h1 _x21 _x18
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2230 h t _x1 _x18 _x20 _x21)
  have h4 : ¬ p 1 2 := fun t => c411 h h1 t h3 _x18 _x21
  have h5 : ¬ p 0 2 := fun t => c779 h t _x1 h1 _x21 _x18 h3
  have h6 : ¬ p 3 4 := fun t => c483 h h0 h3 t _x20 _x21
  have h7 : ¬ p 1 4 := fun t => c1331 h h1 t _x20 _x18 h3 h0
  exact c16 h h2 h5 h4 h7 h6
theorem c2232 (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 4) (_x7 : ¬ p 1 2) (_x12 : p 2 3) (_x1 : ¬ p 0 1) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h1 : ¬ p 3 4 := fun t => c483 h h0 _x12 t _x20 _x21
  have h2 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h3 : p 3 5 := Classical.byContradiction (fun t => c152 h _x3 _x1 _x9 h2 t)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c4 h _x3 _x1 _x7 t h1)
  exact c487 h h4 _x12 h3 _x21 _x20
theorem c2233 (_x12 : p 2 3) (_x10 : p 1 5) (_x18 : p 3 6) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c2231 h t _x18 _x20 _x21
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h2 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h3 : ¬ p 1 2 := fun t => c411 h _x10 t _x12 _x18 _x21
  have h4 : ¬ p 1 4 := fun t => c1331 h _x10 t _x20 _x18 _x12 h1
  have h5 : ¬ p 1 6 := fun t => c429 h t _x10 h1 _x12 _x18
  have h6 : p 0 3 := Classical.byContradiction (fun t => c2232 h t h4 h3 _x12 h0 _x20 _x21)
  have h7 : ¬ p 0 6 := fun t => c301 h t h6 _x12 h1 _x21
  have h8 : ¬ p 0 4 := fun t => c1159 h t h6 _x12 h1 _x21 _x20
  have h9 : p 2 6 := Classical.byContradiction (fun t => c118 h h7 h8 h4 h3 t)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c240 h h7 t h2 h4 h5)
  exact c303 h h10 h6 _x12 h9 _x21
theorem c2234 (_x9 : ¬ p 1 4) (_x2 : ¬ p 0 2) (_x3 : p 0 3) (_x7 : ¬ p 1 2) (_x12 : ¬ p 2 3) (_x1 : ¬ p 0 1) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h1 : p 3 4 := Classical.byContradiction (fun t => c12 h _x2 _x1 _x9 t _x12)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c86 h t _x2 _x7 _x9 h0)
  exact c339 h h2 _x3 h1 _x20 _x21
theorem c2235 (_x3 : p 0 3) (_x7 : ¬ p 1 2) (_x10 : p 1 5) (_x18 : p 3 6) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 2 3 := fun t => c2233 h t _x10 _x18 _x20 _x21
  have h1 : ¬ p 0 1 := fun t => c2231 h t _x18 _x20 _x21
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h3 : ¬ p 0 2 := fun t => c295 h _x3 t h2 _x21 _x18
  have h4 : p 1 4 := Classical.byContradiction (fun t => c2234 h t h3 _x3 _x7 h0 h1 _x20 _x21)
  have h5 : ¬ p 3 4 := fun t => c471 h _x10 h4 t _x18 _x21
  have h6 : ¬ p 0 4 := fun t => c1067 h t _x3 _x18 _x21 _x10 h4
  exact c2 h h6 h1 _x7 h0 h5
theorem c2236 (_x9 : p 1 4) (_x7 : ¬ p 1 2) (_x10 : p 1 5) (_x18 : p 3 6) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 3 := fun t => c2235 h t _x7 _x10 _x18 _x20 _x21
  have h1 : ¬ p 2 3 := fun t => c2233 h t _x10 _x18 _x20 _x21
  have h2 : ¬ p 0 1 := fun t => c2231 h t _x18 _x20 _x21
  have h3 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h4 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h5 : ¬ p 3 4 := fun t => c471 h _x10 _x9 t _x18 _x21
  have h6 : ¬ p 2 6 := fun t => c451 h _x10 _x9 _x20 t h3
  have h7 : p 0 4 := Classical.byContradiction (fun t => c2 h t h2 _x7 h1 h5)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c506 h t h2 _x7 h1 h5 h4)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c58 h h0 h2 t h6 h1)
  exact c235 h h8 h7 _x20 h9 _x10
theorem c2237 (_x7 : ¬ p 1 2) (_x10 : p 1 5) (_x18 : p 3 6) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 2 3 := fun t => c2233 h t _x10 _x18 _x20 _x21
  have h1 : ¬ p 0 1 := fun t => c2231 h t _x18 _x20 _x21
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h3 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h4 : ¬ p 0 3 := fun t => c2235 h t _x7 _x10 _x18 _x20 _x21
  have h5 : ¬ p 1 4 := fun t => c2236 h t _x7 _x10 _x18 _x20 _x21
  have h6 : p 2 4 := Classical.byContradiction (fun t => c10 h h4 h1 h5 t h0)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c364 h h5 _x7 h0 t h3)
  exact c499 h h2 h6 _x20 _x18 h7
theorem c2238 (_x10 : p 1 5) (_x18 : p 3 6) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c2231 h t _x18 _x20 _x21
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h2 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h3 : ¬ p 2 3 := fun t => c2233 h t _x10 _x18 _x20 _x21
  have h4 : p 1 2 := Classical.byContradiction (fun t => c2237 h t _x10 _x18 _x20 _x21)
  have h5 : ¬ p 2 4 := fun t => c435 h _x10 h4 t _x20 _x21
  have h6 : ¬ p 1 3 := fun t => c415 h t h4 h1 _x21 _x18
  have h7 : ¬ p 1 4 := fun t => c439 h t h4 h1 _x21 _x20
  have h8 : p 0 5 := Classical.byContradiction (fun t => c518 h t h0 h6 h3 h5 h2)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c2111 h h0 h1 t h6 _x10 h3 _x18 _x20 _x21)
  have h10 : ¬ p 1 6 := fun t => c235 h h8 h9 _x20 t _x10
  have h11 : ¬ p 3 4 := fun t => c351 h h8 h9 t _x18 _x21
  have h12 : ¬ p 2 6 := fun t => c331 h h8 h9 _x20 t h1
  exact c408 h h10 h7 h11 h3 h12
theorem c2239 (_x8 : ¬ p 1 3) (_x12 : ¬ p 2 3) (_x18 : p 3 6) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 1 5 := fun t => c2238 h t _x18 _x20 _x21
  have h1 : ¬ p 0 1 := fun t => c2231 h t _x18 _x20 _x21
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h3 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h4 : p 2 4 := Classical.byContradiction (fun t => c374 h h0 _x8 _x12 t h3)
  have h5 : ¬ p 3 5 := fun t => c499 h h2 h4 _x20 _x18 t
  have h6 : p 0 4 := Classical.byContradiction (fun t => c148 h t h1 _x8 h5 h3)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c36 h t h1 h0 h5 _x12)
  exact c319 h h6 h7 h2 _x21 _x20
theorem c2240 (_x12 : ¬ p 2 3) (_x18 : p 3 6) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 1 5 := fun t => c2238 h t _x18 _x20 _x21
  have h1 : ¬ p 0 1 := fun t => c2231 h t _x18 _x20 _x21
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h3 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h4 : p 1 3 := Classical.byContradiction (fun t => c2239 h t _x12 _x18 _x20 _x21)
  have h5 : ¬ p 1 2 := fun t => c415 h h4 t h2 _x21 _x18
  have h6 : p 3 4 := Classical.byContradiction (fun t => c362 h h0 h5 _x12 t h3)
  have h7 : ¬ p 2 4 := fun t => c495 h h2 t h6 _x18 _x21
  have h8 : p 0 2 := Classical.byContradiction (fun t => c84 h t h1 h0 h3 h7)
  have h9 : p 0 3 := Classical.byContradiction (fun t => c550 h t h1 h0 h3 h7 _x12)
  exact c295 h h9 h8 h2 _x21 _x18
theorem c2241 (_x18 : p 3 6) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h1 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h2 : ¬ p 0 1 := fun t => c2231 h t _x18 _x20 _x21
  have h3 : ¬ p 1 5 := fun t => c2238 h t _x18 _x20 _x21
  have h4 : p 2 3 := Classical.byContradiction (fun t => c2240 h t _x18 _x20 _x21)
  have h5 : ¬ p 3 4 := fun t => c483 h h0 h4 t _x20 _x21
  have h6 : p 0 3 := Classical.byContradiction (fun t => c156 h t h2 h3 h1 h5)
  have h7 : ¬ p 0 6 := fun t => c301 h t h6 h4 h0 _x21
  have h8 : ¬ p 0 4 := fun t => c1159 h t h6 h4 h0 _x21 _x20
  have h9 : ¬ p 0 2 := fun t => c295 h h6 t h0 _x21 _x18
  have h10 : p 1 6 := Classical.byContradiction (fun t => c234 h h7 h8 h1 h3 t)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c154 h h8 h2 h3 t h5)
  have h12 : p 1 2 := Classical.byContradiction (fun t => c2225 h t h9 h4 h3 _x20 _x21)
  exact c409 h h10 h12 h4 h11 _x21
theorem c2242 (_x1 : ¬ p 0 1) (_x12 : p 2 3) (_x10 : ¬ p 1 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h1 : ¬ p 3 4 := fun t => c483 h h0 _x12 t _x20 _x21
  have h2 : ¬ p 3 6 := fun t => c2241 h t _x20 _x21
  have h3 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h4 : p 0 6 := Classical.byContradiction (fun t => c1014 h t _x1 _x10 h3 h1 h2)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c156 h t _x1 _x10 h3 h1)
  exact c301 h h4 h5 _x12 h0 _x21
theorem c2243 (_x12 : p 2 3) (_x10 : ¬ p 1 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 6 := fun t => c2241 h t _x20 _x21
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h2 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h3 : ¬ p 3 4 := fun t => c483 h h1 _x12 t _x20 _x21
  have h4 : p 1 6 := Classical.byContradiction (fun t => c480 h t _x10 h2 h3 h0)
  have h5 : ¬ p 1 3 := fun t => c421 h h4 t _x12 h1 _x21
  have h6 : p 0 1 := Classical.byContradiction (fun t => c2242 h t _x12 _x10 _x20 _x21)
  have h7 : ¬ p 0 2 := fun t => c131 h t h6 h4 _x21 h1
  have h8 : ¬ p 0 3 := fun t => c789 h t h6 h4 _x21 h1 _x12
  have h9 : p 0 4 := Classical.byContradiction (fun t => c160 h t h8 h5 _x10 h2)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c2225 h t h7 _x12 _x10 _x20 _x21)
  exact c871 h h9 h6 h10 h1 _x21 _x20
theorem c2244 (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x10 : ¬ p 1 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 2 3 := fun t => c2243 h t _x10 _x20 _x21
  have h1 : ¬ p 3 6 := fun t => c2241 h t _x20 _x21
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h3 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h4 : p 1 6 := Classical.byContradiction (fun t => c480 h t _x10 h3 _x16 h1)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c362 h _x10 t h0 _x16 h3)
  have h6 : ¬ p 0 2 := fun t => c131 h t _x1 h4 _x21 h2
  have h7 : ¬ p 0 4 := fun t => c871 h t _x1 h5 h2 _x21 _x20
  have h8 : ¬ p 0 6 := fun t => c121 h t _x1 h5 h2 _x21
  have h9 : p 1 3 := Classical.byContradiction (fun t => c568 h h7 h6 h0 t _x10 h3)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c244 h h7 h6 h0 t h3)
  have h11 : p 2 4 := Classical.byContradiction (fun t => c270 h h8 h6 t _x16 h1)
  exact c1293 h h4 h9 h10 h2 h11 _x20
theorem c2245 (_x7 : p 1 2) (_x1 : p 0 1) (_x10 : ¬ p 1 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c2244 h t _x1 _x10 _x20 _x21)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h2 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h3 : ¬ p 1 3 := fun t => c1259 h t _x7 h1 _x21 _x20 h0
  have h4 : ¬ p 0 4 := fun t => c871 h t _x1 _x7 h1 _x21 _x20
  have h5 : ¬ p 0 3 := fun t => c1379 h t _x1 _x7 h1 _x21 _x20 h0
  exact c160 h h4 h5 h3 _x10 h2
theorem c2246 (_x4 : ¬ p 0 4) (_x1 : p 0 1) (_x10 : ¬ p 1 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 1 2 := fun t => c2245 h t _x1 _x10 _x20 _x21
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2244 h t _x1 _x10 _x20 _x21)
  have h2 : ¬ p 2 3 := fun t => c2243 h t _x10 _x20 _x21
  have h3 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h4 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h5 : p 0 3 := Classical.byContradiction (fun t => c600 h _x4 t h2 h0 _x10 h4)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c88 h _x4 t h0 _x10 h4)
  exact c1139 h h5 h6 h3 _x21 _x20 h1
theorem c2247 (_x3 : p 0 3) (_x4 : p 0 4) (_x7 : ¬ p 1 2) (_x16 : p 3 4) (_x1 : p 0 1) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h1 : ¬ p 0 2 := fun t => c319 h _x4 t h0 _x21 _x20
  have h2 : ¬ p 3 6 := fun t => c2241 h t _x20 _x21
  have h3 : ¬ p 1 6 := fun t => c179 h _x3 _x1 t _x20 _x16
  have h4 : ¬ p 0 5 := fun t => c339 h t _x3 _x16 _x20 _x21
  have h5 : ¬ p 3 5 := fun t => c343 h _x4 _x3 t _x21 _x20
  exact c802 h h4 h1 _x7 h3 h2 h5
theorem c2248 (_x1 : p 0 1) (_x10 : ¬ p 1 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 2 3 := fun t => c2243 h t _x10 _x20 _x21
  have h1 : ¬ p 3 6 := fun t => c2241 h t _x20 _x21
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c2244 h t _x1 _x10 _x20 _x21)
  have h4 : ¬ p 1 2 := fun t => c2245 h t _x1 _x10 _x20 _x21
  have h5 : p 0 4 := Classical.byContradiction (fun t => c2246 h t _x1 _x10 _x20 _x21)
  have h6 : ¬ p 0 2 := fun t => c319 h h5 t h2 _x21 _x20
  have h7 : ¬ p 0 3 := fun t => c2247 h t h5 h4 h3 _x1 _x20 _x21
  have h8 : p 0 5 := Classical.byContradiction (fun t => c48 h t h7 h0 h4 _x10)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c40 h h7 h6 h4 _x10 t)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c64 h h7 h6 h4 t h1)
  exact c1025 h h8 _x1 h10 _x20 h3 h9
theorem c2249 (_x4 : p 0 4) (_x6 : p 0 6) (_x16 : p 3 4) (_x10 : ¬ p 1 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c2248 h t _x10 _x20 _x21
  have h1 : ¬ p 2 3 := fun t => c2243 h t _x10 _x20 _x21
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h3 : ¬ p 0 2 := fun t => c319 h _x4 t h2 _x21 _x20
  have h4 : ¬ p 3 5 := fun t => c349 h _x6 _x4 _x16 t _x21
  exact c36 h h3 h0 _x10 h4 h1
theorem c2250 (_x7 : ¬ p 1 2) (_x16 : p 3 4) (_x10 : ¬ p 1 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c2248 h t _x10 _x20 _x21
  have h1 : ¬ p 2 3 := fun t => c2243 h t _x10 _x20 _x21
  have h2 : ¬ p 3 6 := fun t => c2241 h t _x20 _x21
  have h3 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h4 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h5 : p 0 6 := Classical.byContradiction (fun t => c50 h t h0 _x7 h1 h2)
  have h6 : ¬ p 0 4 := fun t => c2249 h t h5 _x16 _x10 _x20 _x21
  have h7 : p 3 5 := Classical.byContradiction (fun t => c508 h h6 h0 _x7 h1 t h4)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c88 h h6 t _x7 _x10 h4)
  exact c1129 h h5 h8 h3 h7 _x16 _x20
theorem c2251 (_x4 : ¬ p 0 4) (_x16 : p 3 4) (_x10 : ¬ p 1 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h1 : ¬ p 2 3 := fun t => c2243 h t _x10 _x20 _x21
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c2250 h t _x16 _x10 _x20 _x21)
  have h4 : ¬ p 1 3 := fun t => c1259 h t h3 h2 _x21 _x20 _x16
  have h5 : p 2 4 := Classical.byContradiction (fun t => c374 h _x10 h4 h1 t h0)
  have h6 : ¬ p 1 4 := fun t => c439 h t h3 h2 _x21 _x20
  have h7 : ¬ p 0 1 := fun t => c2248 h t _x10 _x20 _x21
  have h8 : p 3 5 := Classical.byContradiction (fun t => c148 h _x4 h7 h4 t h0)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c18 h _x4 t h1 h4 h6)
  have h10 : p 0 3 := Classical.byContradiction (fun t => c160 h _x4 t h4 _x10 h0)
  exact c1127 h h10 h9 h5 _x20 _x21 h8
theorem c2252 (_x16 : p 3 4) (_x10 : ¬ p 1 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c2248 h t _x10 _x20 _x21
  have h1 : ¬ p 2 3 := fun t => c2243 h t _x10 _x20 _x21
  have h2 : ¬ p 3 6 := fun t => c2241 h t _x20 _x21
  have h3 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c2250 h t _x16 _x10 _x20 _x21)
  have h5 : ¬ p 1 3 := fun t => c1259 h t h4 h3 _x21 _x20 _x16
  have h6 : p 0 4 := Classical.byContradiction (fun t => c2251 h t _x16 _x10 _x20 _x21)
  have h7 : ¬ p 0 2 := fun t => c319 h h6 t h3 _x21 _x20
  have h8 : p 3 5 := Classical.byContradiction (fun t => c36 h h7 h0 _x10 t h1)
  have h9 : p 2 6 := Classical.byContradiction (fun t => c56 h h7 h0 h5 h2 t)
  exact c501 h h9 h3 h8 _x16 _x20
theorem c2253 (_x10 : ¬ p 1 5) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 6 := fun t => c2241 h t _x20 _x21
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h2 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h3 : ¬ p 2 3 := fun t => c2243 h t _x10 _x20 _x21
  have h4 : ¬ p 0 1 := fun t => c2248 h t _x10 _x20 _x21
  have h5 : ¬ p 3 4 := fun t => c2252 h t _x10 _x20 _x21
  have h6 : p 1 6 := Classical.byContradiction (fun t => c480 h t _x10 h2 h5 h0)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c552 h t h4 _x10 h2 h5 h3)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c362 h _x10 t h3 h5 h2)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c1014 h t h4 _x10 h2 h5 h0)
  have h10 : p 0 3 := Classical.byContradiction (fun t => c156 h t h4 _x10 h2 h5)
  have h11 : ¬ p 0 4 := fun t => c319 h t h7 h1 _x21 _x20
  have h12 : ¬ p 3 5 := fun t => c847 h h9 h10 t h1 h8 h6
  exact c154 h h11 h4 _x10 h12 h5
theorem c2254 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x16 : ¬ p 3 4) (_x1 : ¬ p 0 1) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2253 h t _x20 _x21)
  have h2 : ¬ p 3 6 := fun t => c2241 h t _x20 _x21
  have h3 : p 1 6 := Classical.byContradiction (fun t => c178 h _x4 _x1 t h2 _x16)
  have h4 : ¬ p 2 4 := fun t => c453 h h3 h1 h0 t _x20
  have h5 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h6 : p 3 5 := Classical.byContradiction (fun t => c354 h _x6 _x4 h5 t h2)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c630 h _x6 _x1 t h4 _x16 h2)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c286 h _x6 _x4 h4 t h2)
  exact c409 h h3 h7 h8 h6 _x21
theorem c2255 (_x4 : ¬ p 0 4) (_x16 : ¬ p 3 4) (_x1 : ¬ p 0 1) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c2253 h t _x20 _x21)
  have h1 : ¬ p 3 6 := fun t => c2241 h t _x20 _x21
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c178 h _x4 _x1 t h1 _x16)
  have h4 : ¬ p 2 4 := fun t => c453 h h3 h0 h2 t _x20
  have h5 : p 0 6 := Classical.byContradiction (fun t => c2254 h t _x4 _x16 _x1 _x20 _x21)
  have h6 : ¬ p 0 2 := fun t => c137 h h5 t h2 h0 h3
  have h7 : p 2 6 := Classical.byContradiction (fun t => c274 h _x4 h6 t h1 _x16)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c8 h h6 _x1 t _x16 h4)
  have h9 : ¬ p 1 4 := fun t => c451 h h0 t _x20 h7 h2
  have h10 : ¬ p 2 3 := fun t => c421 h h3 h8 t h2 _x21
  exact c12 h h6 _x1 h9 _x16 h10
theorem c2256 (_x12 : ¬ p 2 3) (_x16 : ¬ p 3 4) (_x1 : ¬ p 0 1) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c2255 h t _x16 _x1 _x20 _x21)
  have h2 : ¬ p 0 2 := fun t => c319 h h1 t h0 _x21 _x20
  have h3 : ¬ p 3 6 := fun t => c2241 h t _x20 _x21
  have h4 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h5 : p 1 4 := Classical.byContradiction (fun t => c12 h h2 _x1 t _x16 _x12)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c242 h t h2 _x12 _x16 h4)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c60 h h2 _x1 t h3 _x12)
  exact c231 h h6 h1 h5 h7 _x21
theorem c2257 (_x11 : p 1 6) (_x16 : ¬ p 3 4) (_x1 : ¬ p 0 1) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2256 h t _x16 _x1 _x20 _x21)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c2255 h t _x16 _x1 _x20 _x21)
  have h3 : ¬ p 0 2 := fun t => c319 h h2 t h1 _x21 _x20
  have h4 : p 1 5 := Classical.byContradiction (fun t => c2253 h t _x20 _x21)
  have h5 : ¬ p 2 4 := fun t => c453 h _x11 h4 h1 t _x20
  have h6 : ¬ p 1 3 := fun t => c421 h _x11 t h0 h1 _x21
  exact c8 h h3 _x1 h6 _x16 h5
theorem c2258 (_x16 : ¬ p 3 4) (_x1 : ¬ p 0 1) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c2253 h t _x20 _x21)
  have h1 : ¬ p 3 6 := fun t => c2241 h t _x20 _x21
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h3 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h4 : p 0 4 := Classical.byContradiction (fun t => c2255 h t _x16 _x1 _x20 _x21)
  have h5 : ¬ p 0 2 := fun t => c319 h h4 t h2 _x21 _x20
  have h6 : p 2 3 := Classical.byContradiction (fun t => c2256 h t _x16 _x1 _x20 _x21)
  have h7 : ¬ p 0 3 := fun t => c1159 h h4 t h6 h2 _x21 _x20
  have h8 : ¬ p 1 6 := fun t => c2257 h t _x16 _x1 _x20 _x21
  have h9 : p 0 5 := Classical.byContradiction (fun t => c1022 h t _x1 h8 h1 _x16 h3)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c64 h h7 h5 t h8 h1)
  have h11 : p 2 4 := Classical.byContradiction (fun t => c668 h h5 _x1 h8 h1 _x16 t)
  exact c95 h h9 h4 h11 h10 h0
theorem c2259 (_x2 : ¬ p 0 2) (_x12 : ¬ p 2 3) (_x8 : ¬ p 1 3) (_x16 : p 3 4) (_x1 : ¬ p 0 1) (_x10 : p 1 5) (_x18 : ¬ p 3 6) (_x14 : p 2 5) (_x19 : ¬ p 4 5) (_x20 : p 4 6) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c56 h _x2 _x1 _x8 _x18 t)
  have h1 : ¬ p 1 4 := fun t => c451 h _x10 t _x20 h0 _x14
  have h2 : ¬ p 3 5 := fun t => c501 h h0 _x14 t _x16 _x20
  exact c540 h _x2 _x1 h1 _x19 h2 _x12
theorem c2260 (_x1 : ¬ p 0 1) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c2253 h t _x20 _x21)
  have h1 : ¬ p 3 6 := fun t => c2241 h t _x20 _x21
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h3 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h4 : p 3 4 := Classical.byContradiction (fun t => c2258 h t _x1 _x20 _x21)
  have h5 : ¬ p 1 3 := fun t => c459 h h0 t h4 _x20 _x21
  have h6 : ¬ p 2 3 := fun t => c483 h h2 t h4 _x20 _x21
  have h7 : p 0 2 := Classical.byContradiction (fun t => c2259 h t h6 h5 h4 _x1 h0 h1 h2 h3 _x20)
  have h8 : ¬ p 0 4 := fun t => c319 h t h7 h2 _x21 _x20
  have h9 : p 2 4 := Classical.byContradiction (fun t => c6 h h8 _x1 h5 h6 t)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c148 h h8 _x1 h5 t h3)
  have h11 : ¬ p 1 2 := fun t => c435 h h0 t h9 _x20 _x21
  have h12 : ¬ p 0 6 := fun t => c1129 h t h7 h2 h10 h4 _x20
  exact c50 h h12 _x1 h11 h6 h1
theorem c2261 (_x2 : p 0 2) (_x3 : ¬ p 0 3) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c2253 h t _x20 _x21)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c2260 h t _x20 _x21)
  have h2 : ¬ p 0 4 := fun t => c223 h t h1 h0 _x21 _x20
  have h3 : ¬ p 3 6 := fun t => c2241 h t _x20 _x21
  have h4 : ¬ p 2 6 := fun t => c127 h _x2 h1 h0 _x21 t
  have h5 : ¬ p 2 4 := fun t => c899 h _x2 h1 h0 _x21 _x20 t
  exact c284 h h2 _x3 h3 h4 h5
theorem c2262 (_x16 : p 3 4) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c2253 h t _x20 _x21)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c2260 h t _x20 _x21)
  have h2 : ¬ p 0 4 := fun t => c223 h t h1 h0 _x21 _x20
  have h3 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h4 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h5 : ¬ p 1 3 := fun t => c459 h h0 t _x16 _x20 _x21
  have h6 : ¬ p 2 3 := fun t => c483 h h3 t _x16 _x20 _x21
  have h7 : ¬ p 0 3 := fun t => c1019 h t h1 h0 _x21 _x20 _x16
  have h8 : ¬ p 0 2 := fun t => c2261 h t h7 _x20 _x21
  have h9 : p 1 4 := Classical.byContradiction (fun t => c18 h h2 h8 h6 h5 t)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c244 h h2 h8 h6 t h4)
  have h11 : ¬ p 2 6 := fun t => c451 h h0 h9 _x20 t h3
  have h12 : ¬ p 1 6 := fun t => c469 h t h9 _x16 h10 _x21
  exact c68 h h7 h8 h11 h12 h5
theorem c2263 (_x2 : ¬ p 0 2) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 3 4 := fun t => c2262 h t _x20 _x21
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2253 h t _x20 _x21)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c2260 h t _x20 _x21)
  have h3 : ¬ p 0 4 := fun t => c223 h t h2 h1 _x21 _x20
  have h4 : ¬ p 3 6 := fun t => c2241 h t _x20 _x21
  have h5 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h6 : ¬ p 4 5 := fun t => c2178 h t _x20 _x21
  have h7 : p 2 6 := Classical.byContradiction (fun t => c274 h h3 _x2 t h4 h0)
  have h8 : ¬ p 0 6 := fun t => c125 h t h2 h1 h5 h7
  have h9 : ¬ p 1 4 := fun t => c451 h h1 t _x20 h7 h5
  have h10 : p 3 5 := Classical.byContradiction (fun t => c354 h h8 h3 h6 t h4)
  have h11 : p 1 3 := Classical.byContradiction (fun t => c190 h h8 h3 h9 t h4)
  have h12 : p 1 2 := Classical.byContradiction (fun t => c678 h h8 _x2 t h9 h0 h4)
  exact c419 h h11 h12 h7 _x21 h10
theorem c2264 (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2224 h t _x20 _x21)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2253 h t _x20 _x21)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c2260 h t _x20 _x21)
  have h3 : ¬ p 3 4 := fun t => c2262 h t _x20 _x21
  have h4 : p 0 2 := Classical.byContradiction (fun t => c2263 h t _x20 _x21)
  have h5 : ¬ p 2 6 := fun t => c127 h h4 h2 h1 _x21 t
  have h6 : ¬ p 1 6 := fun t => c131 h h4 h2 t _x21 h0
  have h7 : ¬ p 1 4 := fun t => c887 h h4 h2 t _x20 _x21 h0
  have h8 : p 0 3 := Classical.byContradiction (fun t => c2261 h h4 t _x20 _x21)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c408 h h6 h7 h3 t h5)
  exact c33 h h8 h2 h1 h0 h9
theorem c2265 (_x9 : ¬ p 1 4) (_x14 : p 2 5) (_x10 : p 1 5) (_x2 : p 0 2) (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 1 6 := fun t => c131 h _x2 _x1 t _x21 _x14
  have h1 : ¬ p 2 6 := fun t => c127 h _x2 _x1 _x10 _x21 t
  have h2 : p 2 3 := Classical.byContradiction (fun t => c408 h h0 _x9 _x16 t h1)
  have h3 : ¬ p 3 5 := fun t => c35 h _x2 _x1 _x10 t h2
  have h4 : ¬ p 0 3 := fun t => c33 h t _x1 _x10 _x14 h2
  have h5 : ¬ p 3 6 := fun t => c779 h _x2 _x1 _x10 _x21 t h2
  have h6 : p 0 4 := Classical.byContradiction (fun t => c188 h t h4 h5 h0 _x9)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c394 h _x9 t h1 h5 _x16)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c474 h h0 _x9 t h3 h5)
  exact c87 h h6 _x2 h7 _x10 h8
theorem c2266 (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x19 : ¬ p 4 5) (_x14 : p 2 5) (_x15 : ¬ p 2 6) (_x2 : p 0 2) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 1 6 := fun t => c131 h _x2 _x1 t _x21 _x14
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : p 1 3 := Classical.byContradiction (fun t => c184 h _x4 _x3 t h0 h1)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c280 h _x4 _x3 t _x15 h1)
  have h4 : ¬ p 0 6 := fun t => c757 h t _x1 h2 h3 _x14 _x21
  have h5 : ¬ p 3 6 := fun t => c767 h _x2 _x1 h2 t _x21 _x14
  have h6 : ¬ p 3 5 := fun t => c31 h _x2 _x1 h2 t _x14
  exact c354 h h4 _x4 _x19 h6 h5
theorem c2267 (_x14 : p 2 5) (_x10 : p 1 5) (_x2 : p 0 2) (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 2 6 := fun t => c127 h _x2 _x1 _x10 _x21 t
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : ¬ p 1 6 := fun t => c131 h _x2 _x1 t _x21 _x14
  have h3 : p 1 4 := Classical.byContradiction (fun t => c2265 h t _x14 _x10 _x2 _x16 _x1 _x21)
  have h4 : ¬ p 4 5 := fun t => c79 h _x2 _x1 h3 t _x14
  have h5 : ¬ p 0 4 := fun t => c91 h t _x2 _x14 _x10 h3
  have h6 : p 0 3 := Classical.byContradiction (fun t => c2266 h t h5 h4 _x14 h0 _x2 _x1 _x21)
  have h7 : ¬ p 2 3 := fun t => c33 h h6 _x1 _x10 _x14 t
  have h8 : p 3 5 := Classical.byContradiction (fun t => c486 h h0 h7 t h4 h1)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c386 h h2 t h7 _x16 h1)
  exact c39 h h6 _x2 h9 _x10 h8
theorem c2268 (_x3 : p 0 3) (_x9 : p 1 4) (_x14 : ¬ p 2 5) (_x15 : ¬ p 2 6) (_x10 : p 1 5) (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h1 : p 3 5 := Classical.byContradiction (fun t => c502 h _x15 _x14 t _x16 h0)
  have h2 : ¬ p 3 6 := fun t => c199 h _x3 _x1 _x10 _x21 t
  have h3 : ¬ p 4 5 := fun t => c151 h _x3 _x1 _x9 t h1
  exact c504 h _x15 _x14 h3 _x16 h2
theorem c2269 (_x9 : p 1 4) (_x10 : p 1 5) (_x2 : p 0 2) (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h1 : ¬ p 2 6 := fun t => c127 h _x2 _x1 _x10 _x21 t
  have h2 : ¬ p 2 5 := fun t => c2267 h t _x10 _x2 _x16 _x1 _x21
  have h3 : p 3 5 := Classical.byContradiction (fun t => c502 h h1 h2 t _x16 h0)
  have h4 : ¬ p 2 3 := fun t => c35 h _x2 _x1 _x10 h3 t
  have h5 : ¬ p 0 3 := fun t => c2268 h t _x9 h2 h1 _x10 _x16 _x1 _x21
  have h6 : p 0 5 := Classical.byContradiction (fun t => c1172 h t h5 _x16 h0 h1 h2)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c280 h t h5 h4 h1 h0)
  have h8 : ¬ p 1 6 := fun t => c231 h h6 h7 _x9 t _x21
  have h9 : ¬ p 2 4 := fun t => c89 h h6 _x2 t _x9 _x10
  have h10 : ¬ p 1 3 := fun t => c165 h h6 h7 _x9 t h3
  exact c402 h h8 h10 _x16 h9 h1
theorem c2270 (_x10 : p 1 5) (_x2 : p 0 2) (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h1 : ¬ p 2 6 := fun t => c127 h _x2 _x1 _x10 _x21 t
  have h2 : ¬ p 2 5 := fun t => c2267 h t _x10 _x2 _x16 _x1 _x21
  have h3 : p 3 5 := Classical.byContradiction (fun t => c502 h h1 h2 t _x16 h0)
  have h4 : ¬ p 2 3 := fun t => c35 h _x2 _x1 _x10 h3 t
  have h5 : ¬ p 1 4 := fun t => c2269 h t _x10 _x2 _x16 _x1 _x21
  have h6 : p 1 6 := Classical.byContradiction (fun t => c408 h t h5 _x16 h4 h1)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c400 h h5 t h4 h1 h0)
  have h8 : ¬ p 0 3 := fun t => c203 h t _x1 h6 _x21 h3
  have h9 : ¬ p 0 6 := fun t => c193 h t _x1 h7 h3 _x21
  have h10 : p 0 5 := Classical.byContradiction (fun t => c1172 h t h8 _x16 h0 h1 h2)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c726 h h9 h8 _x16 h5 t h1)
  exact c135 h h10 _x2 h11 h6 _x21
theorem c2271 (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x8 : p 1 3) (_x9 : p 1 4) (_x14 : ¬ p 2 5) (_x15 : ¬ p 2 6) (_x2 : p 0 2) (_x16 : ¬ p 3 4) (_x20 : ¬ p 4 6) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c502 h _x15 _x14 t _x16 _x20)
  have h1 : p 0 5 := Classical.byContradiction (fun t => c1172 h t _x3 _x16 _x20 _x15 _x14)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c282 h _x6 _x3 _x16 t _x15)
  exact c573 h h1 _x2 h2 _x9 _x8 h0
theorem c2272 (_x14 : ¬ p 2 5) (_x15 : ¬ p 2 6) (_x2 : p 0 2) (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 1 5 := fun t => c2270 h t _x2 _x16 _x1 _x21
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : p 3 5 := Classical.byContradiction (fun t => c502 h _x15 _x14 t _x16 h1)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c452 h h0 t h1 _x15 _x14)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c1292 h h0 t _x16 h1 _x15 _x14)
  have h5 : ¬ p 0 6 := fun t => c193 h t _x1 h4 h2 _x21
  have h6 : p 0 3 := Classical.byContradiction (fun t => c2271 h t h5 h4 h3 _x14 _x15 _x2 _x16 h1)
  have h7 : ¬ p 1 6 := fun t => c203 h h6 _x1 t _x21 h2
  have h8 : ¬ p 2 4 := fun t => c19 h h6 _x2 t h3 h4
  exact c454 h h7 h0 _x14 h8 h1
theorem c2273 (_x15 : ¬ p 2 6) (_x2 : p 0 2) (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 1 5 := fun t => c2270 h t _x2 _x16 _x1 _x21
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2272 h t _x15 _x2 _x16 _x1 _x21)
  have h3 : ¬ p 1 6 := fun t => c131 h _x2 _x1 t _x21 h2
  have h4 : p 3 5 := Classical.byContradiction (fun t => c478 h h3 h0 t _x16 h1)
  have h5 : ¬ p 1 3 := fun t => c31 h _x2 _x1 t h4 h2
  have h6 : p 1 2 := Classical.byContradiction (fun t => c396 h h5 t _x15 h1 _x16)
  have h7 : ¬ p 0 6 := fun t => c121 h t _x1 h6 h2 _x21
  have h8 : ¬ p 0 3 := fun t => c27 h t _x1 h6 h2 h4
  have h9 : p 0 4 := Classical.byContradiction (fun t => c192 h h7 t _x16 h5 h3)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c1094 h h7 t h0 h5 _x16 h1)
  have h11 : p 1 4 := Classical.byContradiction (fun t => c186 h h7 h8 _x16 t h3)
  exact c93 h h10 h9 h11 h6 h2
theorem c2274 (_x14 : p 2 5) (_x2 : p 0 2) (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c2273 h t _x2 _x16 _x1 _x21)
  have h1 : ¬ p 1 5 := fun t => c2270 h t _x2 _x16 _x1 _x21
  have h2 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h3 : ¬ p 1 6 := fun t => c131 h _x2 _x1 t _x21 _x14
  have h4 : p 3 5 := Classical.byContradiction (fun t => c478 h h3 h1 t _x16 h2)
  have h5 : ¬ p 1 3 := fun t => c31 h _x2 _x1 t h4 _x14
  have h6 : ¬ p 0 3 := fun t => c299 h t _x2 h0 _x21 h4
  have h7 : p 0 5 := Classical.byContradiction (fun t => c1052 h t h6 _x16 h2 h3 h1)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c184 h t h6 h5 h3 h2)
  have h9 : ¬ p 2 4 := fun t => c327 h h7 h8 t h0 _x21
  have h10 : ¬ p 1 2 := fun t => c123 h h7 _x1 t h0 _x21
  have h11 : ¬ p 3 6 := fun t => c297 h h7 _x2 h0 t h4
  exact c392 h h5 h10 h9 h2 h11
theorem c2275 (_x11 : ¬ p 1 6) (_x8 : ¬ p 1 3) (_x17 : p 3 5) (_x3 : ¬ p 0 3) (_x14 : ¬ p 2 5) (_x10 : ¬ p 1 5) (_x16 : ¬ p 3 4) (_x20 : ¬ p 4 6) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c378 h _x10 _x8 _x16 t _x14)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c1334 h _x11 _x10 _x14 t _x16 _x20)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c1052 h t _x3 _x16 _x20 _x11 _x10)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c184 h t _x3 _x8 _x11 _x20)
  exact c261 h h2 h3 h0 h1 _x17
theorem c2276 (_x17 : p 3 5) (_x3 : ¬ p 0 3) (_x2 : p 0 2) (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 2 5 := fun t => c2274 h t _x2 _x16 _x1 _x21
  have h1 : p 2 6 := Classical.byContradiction (fun t => c2273 h t _x2 _x16 _x1 _x21)
  have h2 : ¬ p 1 5 := fun t => c2270 h t _x2 _x16 _x1 _x21
  have h3 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h4 : ¬ p 1 3 := fun t => c763 h _x2 _x1 t _x17 _x21 h1
  have h5 : p 2 4 := Classical.byContradiction (fun t => c378 h h2 h4 _x16 t h0)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c2275 h t h4 _x17 _x3 h0 h2 _x16 h3)
  have h7 : ¬ p 0 4 := fun t => c105 h t _x1 h6 h1 h5
  have h8 : ¬ p 2 3 := fun t => c791 h _x2 _x1 h6 _x21 _x17 t
  have h9 : ¬ p 4 5 := fun t => c911 h _x2 _x1 h6 _x21 t h5
  exact c256 h h7 _x3 h8 h0 h9
theorem c2277 (_x8 : ¬ p 1 3) (_x3 : ¬ p 0 3) (_x2 : p 0 2) (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h1 : ¬ p 1 5 := fun t => c2270 h t _x2 _x16 _x1 _x21
  have h2 : ¬ p 3 5 := fun t => c2276 h t _x3 _x2 _x16 _x1 _x21
  have h3 : p 1 6 := Classical.byContradiction (fun t => c478 h t h1 h2 _x16 h0)
  have h4 : ¬ p 2 5 := fun t => c2274 h t _x2 _x16 _x1 _x21
  have h5 : p 2 6 := Classical.byContradiction (fun t => c2273 h t _x2 _x16 _x1 _x21)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c378 h h1 _x8 _x16 t h4)
  have h7 : ¬ p 0 4 := fun t => c105 h t _x1 h3 h5 h6
  have h8 : ¬ p 4 5 := fun t => c911 h _x2 _x1 h3 _x21 t h6
  exact c160 h h7 _x3 _x8 h1 h8
theorem c2278 (_x3 : ¬ p 0 3) (_x2 : p 0 2) (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 2 5 := fun t => c2274 h t _x2 _x16 _x1 _x21
  have h1 : p 2 6 := Classical.byContradiction (fun t => c2273 h t _x2 _x16 _x1 _x21)
  have h2 : ¬ p 1 5 := fun t => c2270 h t _x2 _x16 _x1 _x21
  have h3 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h4 : ¬ p 3 5 := fun t => c2276 h t _x3 _x2 _x16 _x1 _x21
  have h5 : p 1 6 := Classical.byContradiction (fun t => c478 h t h2 h4 _x16 h3)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c2277 h t _x3 _x2 _x16 _x1 _x21)
  have h7 : ¬ p 3 6 := fun t => c55 h _x2 _x1 h6 t h1
  have h8 : p 2 4 := Classical.byContradiction (fun t => c500 h h0 t h3 h7 h4)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c476 h h2 t h3 h7 h4)
  have h10 : ¬ p 0 4 := fun t => c105 h t _x1 h5 h1 h8
  have h11 : ¬ p 4 5 := fun t => c911 h _x2 _x1 h5 _x21 t h8
  have h12 : ¬ p 0 6 := fun t => c113 h t _x2 h8 h9 h5
  exact c354 h h12 h10 h11 h4 h7
theorem c2279 (_x2 : p 0 2) (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h1 : ¬ p 1 5 := fun t => c2270 h t _x2 _x16 _x1 _x21
  have h2 : p 2 6 := Classical.byContradiction (fun t => c2273 h t _x2 _x16 _x1 _x21)
  have h3 : ¬ p 2 5 := fun t => c2274 h t _x2 _x16 _x1 _x21
  have h4 : p 0 3 := Classical.byContradiction (fun t => c2278 h t _x2 _x16 _x1 _x21)
  have h5 : ¬ p 3 5 := fun t => c299 h h4 _x2 h2 _x21 t
  have h6 : p 1 6 := Classical.byContradiction (fun t => c478 h t h1 h5 _x16 h0)
  have h7 : ¬ p 2 3 := fun t => c57 h h4 _x1 h6 h2 t
  have h8 : ¬ p 1 3 := fun t => c67 h h4 _x2 h2 h6 t
  have h9 : p 1 4 := Classical.byContradiction (fun t => c384 h h1 t _x16 h7 h3)
  have h10 : p 2 4 := Classical.byContradiction (fun t => c378 h h1 h8 _x16 t h3)
  have h11 : ¬ p 4 5 := fun t => c883 h _x2 _x1 h9 t _x21 h2
  have h12 : ¬ p 3 6 := fun t => c695 h h4 _x2 h10 h9 h6 t
  exact c490 h h3 h7 h12 h0 h11
theorem c2280 (_x8 : ¬ p 1 3) (_x3 : p 0 3) (_x14 : ¬ p 2 5) (_x15 : p 2 6) (_x10 : ¬ p 1 5) (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c2279 h t _x16 _x1 _x21
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : p 2 4 := Classical.byContradiction (fun t => c378 h _x10 _x8 _x16 t _x14)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c582 h t h0 _x14 _x10 _x8 _x16)
  have h4 : ¬ p 1 6 := fun t => c105 h h3 _x1 t _x15 h2
  have h5 : ¬ p 3 5 := fun t => c1179 h h3 _x3 t _x21 _x15 h2
  exact c478 h h4 _x10 h5 _x16 h1
theorem c2281 (_x11 : ¬ p 1 6) (_x8 : p 1 3) (_x14 : ¬ p 2 5) (_x15 : p 2 6) (_x10 : ¬ p 1 5) (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c2279 h t _x16 _x1 _x21
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : p 2 4 := Classical.byContradiction (fun t => c454 h _x11 _x10 _x14 t h1)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c478 h _x11 _x10 t _x16 h1)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c936 h t h0 _x14 _x10 _x11 h1)
  exact c1425 h h4 _x1 _x8 h3 _x21 _x15 h2
theorem c2282 (_x3 : p 0 3) (_x14 : ¬ p 2 5) (_x15 : p 2 6) (_x10 : ¬ p 1 5) (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c2279 h t _x16 _x1 _x21
  have h1 : p 1 3 := Classical.byContradiction (fun t => c2280 h t _x3 _x14 _x15 _x10 _x16 _x1 _x21)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c2281 h t h1 _x14 _x15 _x10 _x16 _x1 _x21)
  have h3 : ¬ p 3 5 := fun t => c203 h _x3 _x1 h2 _x21 t
  have h4 : ¬ p 0 5 := fun t => c207 h t _x3 h1 h2 _x21
  have h5 : p 0 4 := Classical.byContradiction (fun t => c250 h t h0 _x14 h3 _x16)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c246 h h4 h0 t _x16 h3)
  exact c105 h h5 _x1 h2 _x15 h6
theorem c2283 (_x14 : ¬ p 2 5) (_x15 : p 2 6) (_x10 : ¬ p 1 5) (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c2279 h t _x16 _x1 _x21
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : ¬ p 0 3 := fun t => c2282 h t _x14 _x15 _x10 _x16 _x1 _x21
  have h3 : p 1 3 := Classical.byContradiction (fun t => c44 h h2 h0 _x14 _x10 t)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c252 h h2 h0 _x14 t _x16)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c584 h h2 h0 _x14 _x10 t _x16)
  have h6 : ¬ p 0 6 := fun t => c217 h t _x1 h5 h4 _x21
  have h7 : ¬ p 2 3 := fun t => c1283 h h5 h3 t _x15 _x21 h4
  exact c266 h h6 h0 h7 _x16 h1
theorem c2284 (_x9 : p 1 4) (_x19 : p 4 5) (_x8 : p 1 3) (_x14 : p 2 5) (_x15 : p 2 6) (_x2 : ¬ p 0 2) (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x20 : ¬ p 4 6) : False := by
  have h0 : ¬ p 0 6 := fun t => c881 h t _x1 _x9 _x19 _x14 _x15
  have h1 : ¬ p 2 3 := fun t => c375 h _x9 _x8 t _x14 _x19
  exact c266 h h0 _x2 h1 _x16 _x20
theorem c2285 (_x9 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x15 : p 2 6) (_x10 : ¬ p 1 5) (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c2279 h t _x16 _x1 _x21
  have h1 : p 0 5 := Classical.byContradiction (fun t => c162 h t _x3 _x16 _x9 _x10)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c16 h _x3 h0 t _x9 _x16)
  exact c123 h h1 _x1 h2 _x15 _x21
theorem c2286 (_x8 : p 1 3) (_x3 : ¬ p 0 3) (_x15 : p 2 6) (_x10 : ¬ p 1 5) (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c2285 h t _x3 _x15 _x10 _x16 _x1 _x21)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2283 h t _x15 _x10 _x16 _x1 _x21)
  have h2 : ¬ p 0 2 := fun t => c2279 h t _x16 _x1 _x21
  have h3 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h4 : ¬ p 4 5 := fun t => c2284 h h0 t _x8 h1 _x15 h2 _x16 _x1 h3
  have h5 : p 1 2 := Classical.byContradiction (fun t => c564 h _x3 h2 t _x10 h4 _x16)
  have h6 : ¬ p 3 6 := fun t => c415 h _x8 h5 h1 _x21 t
  have h7 : ¬ p 0 5 := fun t => c123 h t _x1 h5 _x15 _x21
  exact c346 h h7 _x3 h6 h3 h4
theorem c2287 (_x19 : ¬ p 4 5) (_x8 : ¬ p 1 3) (_x3 : ¬ p 0 3) (_x14 : p 2 5) (_x10 : ¬ p 1 5) (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c2279 h t _x16 _x1 _x21
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : p 0 6 := Classical.byContradiction (fun t => c1038 h t _x3 _x8 _x10 _x19 h1)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c564 h _x3 h0 t _x10 _x19 _x16)
  exact c121 h h2 _x1 h3 _x14 _x21
theorem c2288 (_x3 : ¬ p 0 3) (_x15 : p 2 6) (_x10 : ¬ p 1 5) (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2283 h t _x15 _x10 _x16 _x1 _x21)
  have h1 : ¬ p 0 2 := fun t => c2279 h t _x16 _x1 _x21
  have h2 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h3 : p 1 4 := Classical.byContradiction (fun t => c2285 h t _x3 _x15 _x10 _x16 _x1 _x21)
  have h4 : ¬ p 1 3 := fun t => c2286 h t _x3 _x15 _x10 _x16 _x1 _x21
  have h5 : p 4 5 := Classical.byContradiction (fun t => c2287 h t h4 _x3 h0 _x10 _x16 _x1 _x21)
  have h6 : ¬ p 0 6 := fun t => c881 h t _x1 h3 h5 h0 _x15
  have h7 : ¬ p 1 2 := fun t => c443 h h3 t _x15 _x21 h5
  exact c674 h h6 h1 h7 h4 _x16 h2
theorem c2289 (_x7 : ¬ p 1 2) (_x19 : p 4 5) (_x8 : ¬ p 1 3) (_x14 : p 2 5) (_x15 : p 2 6) (_x2 : ¬ p 0 2) (_x16 : ¬ p 3 4) (_x20 : ¬ p 4 6) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c674 h t _x2 _x7 _x8 _x16 _x20)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c14 h t _x2 _x7 _x8 _x16)
  exact c329 h h0 h1 _x19 _x14 _x15
theorem c2290 (_x19 : p 4 5) (_x8 : ¬ p 1 3) (_x3 : p 0 3) (_x14 : p 2 5) (_x15 : p 2 6) (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c2279 h t _x16 _x1 _x21
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : p 1 2 := Classical.byContradiction (fun t => c2289 h t _x19 _x8 _x14 _x15 h0 _x16 h1)
  have h3 : ¬ p 1 4 := fun t => c443 h t h2 _x15 _x21 _x19
  have h4 : ¬ p 0 6 := fun t => c121 h t _x1 h2 _x14 _x21
  have h5 : ¬ p 3 6 := fun t => c51 h _x3 _x1 h2 _x15 t
  have h6 : ¬ p 0 4 := fun t => c875 h t _x1 h2 _x15 _x21 _x19
  exact c190 h h4 h6 h3 _x8 h5
theorem c2291 (_x8 : ¬ p 1 3) (_x15 : p 2 6) (_x10 : ¬ p 1 5) (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c2288 h t _x15 _x10 _x16 _x1 _x21)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2283 h t _x15 _x10 _x16 _x1 _x21)
  have h2 : ¬ p 0 2 := fun t => c2279 h t _x16 _x1 _x21
  have h3 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h4 : ¬ p 4 5 := fun t => c2290 h t _x8 h0 h1 _x15 _x16 _x1 _x21
  have h5 : p 3 6 := Classical.byContradiction (fun t => c466 h _x10 _x8 t h3 h4)
  have h6 : ¬ p 1 2 := fun t => c751 h h0 _x1 t h1 _x21 h5
  have h7 : ¬ p 0 5 := fun t => c307 h t h0 h5 _x15 h1
  exact c554 h h7 h2 h6 _x8 _x16 h4
theorem c2292 (_x7 : ¬ p 1 2) (_x19 : ¬ p 4 5) (_x3 : p 0 3) (_x14 : p 2 5) (_x10 : ¬ p 1 5) (_x2 : ¬ p 0 2) (_x16 : ¬ p 3 4) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h1 : p 0 6 := Classical.byContradiction (fun t => c918 h t _x2 _x7 _x10 _x19 h0)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c362 h _x10 _x7 t _x16 _x19)
  exact c301 h h1 _x3 h2 _x14 _x21
theorem c2293 (_x19 : ¬ p 4 5) (_x15 : p 2 6) (_x10 : ¬ p 1 5) (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c2291 h t _x15 _x10 _x16 _x1 _x21)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c2288 h t _x15 _x10 _x16 _x1 _x21)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2283 h t _x15 _x10 _x16 _x1 _x21)
  have h3 : ¬ p 0 2 := fun t => c2279 h t _x16 _x1 _x21
  have h4 : p 1 2 := Classical.byContradiction (fun t => c2292 h t _x19 h1 h2 _x10 h3 _x16 _x21)
  have h5 : ¬ p 3 6 := fun t => c415 h h0 h4 h2 _x21 t
  have h6 : ¬ p 0 6 := fun t => c121 h t _x1 h4 h2 _x21
  have h7 : ¬ p 0 5 := fun t => c123 h t _x1 h4 _x15 _x21
  exact c360 h h6 h7 _x19 _x16 h5
theorem c2294 (_x7 : p 1 2) (_x9 : ¬ p 1 4) (_x8 : p 1 3) (_x14 : p 2 5) (_x15 : p 2 6) (_x10 : ¬ p 1 5) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h1 : ¬ p 3 6 := fun t => c415 h _x8 _x7 _x14 _x21 t
  have h2 : ¬ p 3 5 := fun t => c419 h _x8 _x7 _x15 _x21 t
  exact c476 h _x10 _x9 h0 h1 h2
theorem c2295 (_x15 : p 2 6) (_x10 : ¬ p 1 5) (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c2279 h t _x16 _x1 _x21
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2283 h t _x15 _x10 _x16 _x1 _x21)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c2288 h t _x15 _x10 _x16 _x1 _x21)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c2291 h t _x15 _x10 _x16 _x1 _x21)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c2293 h t _x15 _x10 _x16 _x1 _x21)
  have h6 : ¬ p 1 4 := fun t => c2284 h t h5 h4 h2 _x15 h0 _x16 _x1 h1
  have h7 : ¬ p 1 2 := fun t => c2294 h t h6 h4 h2 _x15 _x10 _x21
  have h8 : p 0 6 := Classical.byContradiction (fun t => c110 h t h0 h7 h6 h1)
  have h9 : ¬ p 0 4 := fun t => c329 h h8 t h5 h2 _x15
  have h10 : ¬ p 3 5 := fun t => c193 h h8 _x1 h4 t _x21
  have h11 : ¬ p 2 3 := fun t => c301 h h8 h3 t h2 _x21
  exact c572 h h9 h0 h11 h10 _x10 h6
theorem c2296 (_x7 : ¬ p 1 2) (_x19 : p 4 5) (_x10 : ¬ p 1 5) (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h1 : ¬ p 0 2 := fun t => c2279 h t _x16 _x1 _x21
  have h2 : ¬ p 2 6 := fun t => c2295 h t _x10 _x16 _x1 _x21
  have h3 : p 0 3 := Classical.byContradiction (fun t => c276 h t h1 h2 h0 _x16)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c396 h t _x7 h2 h0 _x16)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c1266 h _x10 _x7 h2 h0 _x16 t)
  have h6 : ¬ p 1 6 := fun t => c203 h h3 _x1 t _x21 h5
  have h7 : ¬ p 1 4 := fun t => c151 h h3 _x1 t _x19 h5
  have h8 : ¬ p 0 4 := fun t => c147 h t _x1 h4 h5 _x19
  exact c116 h h8 h1 h2 h6 h7
theorem c2297 (_x19 : p 4 5) (_x14 : p 2 5) (_x10 : ¬ p 1 5) (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h1 : ¬ p 0 2 := fun t => c2279 h t _x16 _x1 _x21
  have h2 : ¬ p 2 6 := fun t => c2295 h t _x10 _x16 _x1 _x21
  have h3 : p 0 3 := Classical.byContradiction (fun t => c276 h t h1 h2 h0 _x16)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c2296 h t _x19 _x10 _x16 _x1 _x21)
  have h5 : ¬ p 3 6 := fun t => c751 h h3 _x1 h4 _x14 _x21 t
  have h6 : ¬ p 0 4 := fun t => c75 h t _x1 h4 _x14 _x19
  exact c274 h h6 h1 h2 h5 _x16
theorem c2298 (_x14 : p 2 5) (_x10 : ¬ p 1 5) (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h1 : ¬ p 0 2 := fun t => c2279 h t _x16 _x1 _x21
  have h2 : ¬ p 2 6 := fun t => c2295 h t _x10 _x16 _x1 _x21
  have h3 : p 0 3 := Classical.byContradiction (fun t => c276 h t h1 h2 h0 _x16)
  have h4 : ¬ p 4 5 := fun t => c2297 h t _x14 _x10 _x16 _x1 _x21
  have h5 : p 1 2 := Classical.byContradiction (fun t => c442 h _x10 t h2 h0 h4)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c322 h t h1 h2 h0 h4)
  have h7 : ¬ p 3 6 := fun t => c751 h h3 _x1 h5 _x14 _x21 t
  have h8 : ¬ p 1 3 := fun t => c45 h h6 h3 t h5 _x14
  exact c466 h _x10 h8 h7 h0 h4
theorem c2299 (_x10 : ¬ p 1 5) (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c2279 h t _x16 _x1 _x21
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : ¬ p 2 6 := fun t => c2295 h t _x10 _x16 _x1 _x21
  have h3 : p 0 3 := Classical.byContradiction (fun t => c276 h t h0 h2 h1 _x16)
  have h4 : ¬ p 2 5 := fun t => c2298 h t _x10 _x16 _x1 _x21
  have h5 : p 3 5 := Classical.byContradiction (fun t => c502 h h2 h4 t _x16 h1)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c1292 h _x10 t _x16 h1 h2 h4)
  have h7 : ¬ p 1 6 := fun t => c203 h h3 _x1 t _x21 h5
  have h8 : ¬ p 0 6 := fun t => c193 h t _x1 h6 h5 _x21
  exact c138 h h8 h0 h4 _x10 h7
theorem c2300 (_x14 : ¬ p 2 5) (_x15 : ¬ p 2 6) (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c2279 h t _x16 _x1 _x21
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2299 h t _x16 _x1 _x21)
  have h2 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h3 : p 0 3 := Classical.byContradiction (fun t => c276 h t h0 _x15 h2 _x16)
  have h4 : ¬ p 3 6 := fun t => c199 h h3 _x1 h1 _x21 t
  have h5 : p 0 4 := Classical.byContradiction (fun t => c274 h t h0 _x15 h4 _x16)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c502 h _x15 _x14 t _x16 h2)
  have h7 : ¬ p 1 4 := fun t => c2268 h h3 t _x14 _x15 h1 _x16 _x1 _x21
  have h8 : p 4 5 := Classical.byContradiction (fun t => c504 h _x15 _x14 t _x16 h4)
  have h9 : ¬ p 1 6 := fun t => c203 h h3 _x1 t _x21 h6
  have h10 : p 1 2 := Classical.byContradiction (fun t => c394 h h7 t _x15 h4 _x16)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c408 h h9 h7 _x16 t _x15)
  exact c599 h h5 h3 h11 h10 h1 h8
theorem c2301 (_x15 : ¬ p 2 6) (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c2299 h t _x16 _x1 _x21)
  have h1 : ¬ p 0 2 := fun t => c2279 h t _x16 _x1 _x21
  have h2 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h3 : p 0 3 := Classical.byContradiction (fun t => c276 h t h1 _x15 h2 _x16)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c2300 h t _x15 _x16 _x1 _x21)
  have h5 : ¬ p 2 3 := fun t => c33 h h3 _x1 h0 h4 t
  have h6 : p 0 6 := Classical.byContradiction (fun t => c266 h t h1 h5 _x16 h2)
  have h7 : ¬ p 1 2 := fun t => c121 h h6 _x1 t h4 _x21
  have h8 : ¬ p 1 3 := fun t => c205 h h6 h3 t h0 _x21
  exact c396 h h8 h7 _x15 h2 _x16
theorem c2302 (_x3 : p 0 3) (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c2301 h t _x16 _x1 _x21)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2299 h t _x16 _x1 _x21)
  have h2 : ¬ p 0 2 := fun t => c2279 h t _x16 _x1 _x21
  have h3 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h4 : ¬ p 3 6 := fun t => c199 h _x3 _x1 h1 _x21 t
  have h5 : ¬ p 2 3 := fun t => c777 h _x3 _x1 h1 _x21 h0 t
  have h6 : p 0 6 := Classical.byContradiction (fun t => c266 h t h2 h5 _x16 h3)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c268 h t h2 h5 h4 h3)
  have h8 : ¬ p 2 5 := fun t => c125 h h6 _x1 h1 t h0
  have h9 : ¬ p 1 4 := fun t => c229 h h6 h7 t h1 _x21
  have h10 : p 4 5 := Classical.byContradiction (fun t => c490 h h8 h5 h4 h3 t)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c388 h h9 t h5 h4 h3)
  exact c965 h h6 h7 h10 h1 h11 h0
theorem c2303 (_x7 : p 1 2) (_x14 : ¬ p 2 5) (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c2279 h t _x16 _x1 _x21
  have h1 : ¬ p 0 3 := fun t => c2302 h t _x16 _x1 _x21
  have h2 : p 4 5 := Classical.byContradiction (fun t => c252 h h1 h0 _x14 t _x16)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c2301 h t _x16 _x1 _x21)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c2299 h t _x16 _x1 _x21)
  have h5 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h6 : ¬ p 0 5 := fun t => c123 h t _x1 _x7 h3 _x21
  have h7 : ¬ p 0 4 := fun t => c875 h t _x1 _x7 h3 _x21 h2
  have h8 : p 2 4 := Classical.byContradiction (fun t => c258 h h6 h1 _x16 t _x14)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c250 h h7 h0 _x14 t _x16)
  have h10 : ¬ p 1 6 := fun t => c455 h t h4 h2 h8 h3
  have h11 : ¬ p 1 3 := fun t => c367 h t _x7 h8 h2 h9
  exact c184 h h7 h1 h11 h10 h5
theorem c2304 (_x14 : ¬ p 2 5) (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 3 := fun t => c2302 h t _x16 _x1 _x21
  have h1 : p 2 6 := Classical.byContradiction (fun t => c2301 h t _x16 _x1 _x21)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c2299 h t _x16 _x1 _x21)
  have h3 : ¬ p 0 2 := fun t => c2279 h t _x16 _x1 _x21
  have h4 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h5 : p 4 5 := Classical.byContradiction (fun t => c252 h h0 h3 _x14 t _x16)
  have h6 : ¬ p 1 2 := fun t => c2303 h t _x14 _x16 _x1 _x21
  have h7 : p 1 4 := Classical.byContradiction (fun t => c16 h h0 h3 h6 t _x16)
  have h8 : ¬ p 2 4 := fun t => c447 h h2 h7 t h1 _x21
  have h9 : ¬ p 0 6 := fun t => c217 h t _x1 h7 h5 _x21
  have h10 : p 3 6 := Classical.byContradiction (fun t => c272 h h0 h3 h8 h4 t)
  have h11 : p 0 5 := Classical.byContradiction (fun t => c258 h t h0 _x16 h8 _x14)
  have h12 : p 1 3 := Classical.byContradiction (fun t => c710 h h9 h0 t h6 h8 h4)
  exact c195 h h11 _x1 h12 h10 _x21
theorem c2305 (_x16 : ¬ p 3 4) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h1 : ¬ p 0 2 := fun t => c2279 h t _x16 _x1 _x21
  have h2 : p 1 5 := Classical.byContradiction (fun t => c2299 h t _x16 _x1 _x21)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c2301 h t _x16 _x1 _x21)
  have h4 : ¬ p 0 3 := fun t => c2302 h t _x16 _x1 _x21
  have h5 : p 2 5 := Classical.byContradiction (fun t => c2304 h t _x16 _x1 _x21)
  have h6 : ¬ p 0 6 := fun t => c125 h t _x1 h2 h5 h3
  have h7 : p 2 3 := Classical.byContradiction (fun t => c266 h h6 h1 t _x16 h0)
  have h8 : ¬ p 1 3 := fun t => c423 h h2 t h7 h3 _x21
  have h9 : p 1 2 := Classical.byContradiction (fun t => c674 h h6 h1 t h8 _x16 h0)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c182 h h6 h4 h8 t h0)
  have h11 : ¬ p 0 5 := fun t => c123 h t _x1 h9 h3 _x21
  have h12 : ¬ p 3 6 := fun t => c411 h h2 h9 h7 t _x21
  have h13 : ¬ p 4 5 := fun t => c443 h h10 h9 h3 _x21 t
  exact c360 h h6 h11 h13 _x16 h12
theorem c2306 (_x19 : ¬ p 4 5) (_x5 : ¬ p 0 5) (_x7 : p 1 2) (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x15 : p 2 6) (_x10 : p 1 5) (_x20 : ¬ p 4 6) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c342 h _x6 _x3 t _x19 _x20)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c346 h _x5 _x3 t _x20 _x19)
  exact c417 h _x10 _x7 _x15 h1 h0
theorem c2307 (_x7 : p 1 2) (_x14 : p 2 5) (_x3 : ¬ p 0 3) (_x15 : p 2 6) (_x10 : p 1 5) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 6 := fun t => c125 h t _x1 _x10 _x14 _x15
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h2 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h3 : ¬ p 0 5 := fun t => c123 h t _x1 _x7 _x15 _x21
  have h4 : p 4 5 := Classical.byContradiction (fun t => c2306 h t h3 _x7 h0 _x3 _x15 _x10 h2)
  have h5 : ¬ p 3 6 := fun t => c503 h _x15 _x14 h4 h1 t
  have h6 : ¬ p 1 3 := fun t => c1271 h t _x7 _x15 _x21 h4 h1
  have h7 : ¬ p 0 4 := fun t => c75 h t _x1 _x7 _x14 h4
  have h8 : ¬ p 1 4 := fun t => c443 h t _x7 _x15 _x21 h4
  exact c190 h h0 h7 h8 h6 h5
theorem c2308 (_x9 : p 1 4) (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x15 : p 2 6) (_x10 : p 1 5) (_x16 : p 3 4) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h1 : ¬ p 3 6 := fun t => c471 h _x10 _x9 _x16 t _x21
  have h2 : ¬ p 2 4 := fun t => c447 h _x10 _x9 t _x15 _x21
  exact c272 h _x3 _x2 h2 h0 h1
theorem c2309 (_x7 : ¬ p 1 2) (_x9 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x10 : p 1 5) (_x16 : p 3 4) (_x1 : p 0 1) (_x20 : ¬ p 4 6) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c110 h t _x2 _x7 _x9 _x20)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c680 h _x3 _x2 _x7 _x9 _x20 t)
  have h2 : ¬ p 4 5 := fun t => c1013 h h0 _x1 _x10 t _x16 h1
  have h3 : ¬ p 3 5 := fun t => c197 h h0 _x1 _x10 t h1
  exact c560 h _x3 _x2 _x7 _x9 h2 h3
theorem c2310 (_x18 : p 3 6) (_x6 : p 0 6) (_x3 : ¬ p 0 3) (_x15 : p 2 6) (_x10 : p 1 5) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h2 : ¬ p 0 2 := fun t => c127 h t _x1 _x10 _x21 _x15
  have h3 : ¬ p 1 4 := fun t => c2308 h t _x3 h2 _x15 _x10 h1 _x21
  have h4 : p 1 2 := Classical.byContradiction (fun t => c2309 h t h3 _x3 h2 _x10 h1 _x1 h0)
  have h5 : ¬ p 2 5 := fun t => c2307 h h4 t _x3 _x15 _x10 _x1 _x21
  have h6 : ¬ p 0 4 := fun t => c1017 h t _x1 _x10 _x21 _x18 h1
  have h7 : ¬ p 3 5 := fun t => c417 h _x10 h4 _x15 _x18 t
  have h8 : ¬ p 2 4 := fun t => c629 h _x6 _x1 h4 t h1 _x18
  exact c260 h h6 _x3 h7 h5 h8
theorem c2311 (_x6 : p 0 6) (_x3 : ¬ p 0 3) (_x15 : p 2 6) (_x10 : p 1 5) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h2 : ¬ p 0 2 := fun t => c127 h t _x1 _x10 _x21 _x15
  have h3 : ¬ p 1 4 := fun t => c2308 h t _x3 h2 _x15 _x10 h1 _x21
  have h4 : p 1 2 := Classical.byContradiction (fun t => c2309 h t h3 _x3 h2 _x10 h1 _x1 h0)
  have h5 : ¬ p 2 5 := fun t => c2307 h h4 t _x3 _x15 _x10 _x1 _x21
  have h6 : ¬ p 3 6 := fun t => c2310 h t _x6 _x3 _x15 _x10 _x1 _x21
  have h7 : p 2 4 := Classical.byContradiction (fun t => c272 h _x3 h2 t h0 h6)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c1136 h _x3 h2 h5 t h0 h6)
  exact c893 h _x6 _x1 _x10 h8 h7 _x15
theorem c2312 (_x3 : ¬ p 0 3) (_x15 : p 2 6) (_x10 : p 1 5) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c127 h t _x1 _x10 _x21 _x15
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h2 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h3 : ¬ p 1 4 := fun t => c2308 h t _x3 h0 _x15 _x10 h1 _x21
  have h4 : p 1 2 := Classical.byContradiction (fun t => c2309 h t h3 _x3 h0 _x10 h1 _x1 h2)
  have h5 : ¬ p 2 5 := fun t => c2307 h h4 t _x3 _x15 _x10 _x1 _x21
  have h6 : ¬ p 0 6 := fun t => c2311 h t _x3 _x15 _x10 _x1 _x21
  have h7 : p 4 5 := Classical.byContradiction (fun t => c318 h h6 h0 h5 t h2)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c182 h h6 _x3 t h3 h2)
  exact c1271 h h8 h4 _x15 _x21 h7 h1
theorem c2313 (_x15 : p 2 6) (_x10 : p 1 5) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : ¬ p 0 2 := fun t => c127 h t _x1 _x10 _x21 _x15
  have h3 : p 0 3 := Classical.byContradiction (fun t => c2312 h t _x15 _x10 _x1 _x21)
  have h4 : ¬ p 4 5 := fun t => c155 h h3 _x1 _x10 t h0
  have h5 : ¬ p 3 6 := fun t => c199 h h3 _x1 _x10 _x21 t
  have h6 : ¬ p 2 3 := fun t => c777 h h3 _x1 _x10 _x21 _x15 t
  have h7 : ¬ p 2 4 := fun t => c1527 h h3 _x1 _x10 _x21 _x15 t h0
  have h8 : p 0 4 := Classical.byContradiction (fun t => c268 h t h2 h6 h5 h1)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c490 h t h6 h5 h1 h4)
  have h10 : ¬ p 3 5 := fun t => c153 h h8 _x1 _x10 t h0
  have h11 : ¬ p 0 6 := fun t => c125 h t _x1 _x10 h9 _x15
  exact c1122 h h11 h2 h7 h4 h10 h5
theorem c2314 (_x14 : p 2 5) (_x6 : ¬ p 0 6) (_x18 : ¬ p 3 6) (_x3 : p 0 3) (_x15 : ¬ p 2 6) (_x10 : p 1 5) (_x16 : p 3 4) (_x1 : p 0 1) (_x20 : ¬ p 4 6) : False := by
  have h0 : ¬ p 4 5 := fun t => c155 h _x3 _x1 _x10 t _x16
  have h1 : ¬ p 2 3 := fun t => c33 h _x3 _x1 _x10 _x14 t
  have h2 : ¬ p 2 4 := fun t => c543 h _x3 _x1 _x10 _x14 t _x16
  have h3 : p 3 5 := Classical.byContradiction (fun t => c486 h _x15 h1 t h0 _x20)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c286 h _x6 t h2 h1 _x18)
  exact c153 h h4 _x1 _x10 h3 _x16
theorem c2315 (_x6 : ¬ p 0 6) (_x18 : ¬ p 3 6) (_x3 : p 0 3) (_x15 : ¬ p 2 6) (_x10 : p 1 5) (_x16 : p 3 4) (_x1 : p 0 1) (_x20 : ¬ p 4 6) : False := by
  have h0 : ¬ p 4 5 := fun t => c155 h _x3 _x1 _x10 t _x16
  have h1 : ¬ p 2 5 := fun t => c2314 h t _x6 _x18 _x3 _x15 _x10 _x16 _x1 _x20
  have h2 : p 2 3 := Classical.byContradiction (fun t => c490 h h1 t _x18 _x20 h0)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c318 h _x6 t h1 h0 _x20)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c330 h _x6 t h0 h1 _x15)
  have h5 : ¬ p 3 5 := fun t => c35 h h3 _x1 _x10 t h2
  have h6 : ¬ p 1 4 := fun t => c11 h h3 _x1 t _x16 h2
  have h7 : ¬ p 1 2 := fun t => c1 h h4 _x1 t h2 _x16
  exact c1252 h h6 h7 h1 h5 _x18 _x20
theorem c2316 (_x3 : p 0 3) (_x10 : p 1 5) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 2 6 := fun t => c2313 h t _x10 _x1 _x21
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h2 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h3 : ¬ p 4 5 := fun t => c155 h _x3 _x1 _x10 t h1
  have h4 : ¬ p 3 6 := fun t => c199 h _x3 _x1 _x10 _x21 t
  have h5 : p 0 6 := Classical.byContradiction (fun t => c2315 h t h4 _x3 h0 _x10 h1 _x1 h2)
  have h6 : ¬ p 1 4 := fun t => c1045 h h5 _x3 h1 t _x10 _x21
  have h7 : ¬ p 1 3 := fun t => c205 h h5 _x3 t _x10 _x21
  have h8 : p 2 5 := Classical.byContradiction (fun t => c1304 h h6 h7 h4 h0 t h3)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c400 h h6 h7 t h0 h2)
  exact c33 h _x3 _x1 _x10 h8 h9
theorem c2317 (_x12 : p 2 3) (_x18 : ¬ p 3 6) (_x7 : ¬ p 1 2) (_x14 : p 2 5) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 6) (_x10 : p 1 5) (_x16 : p 3 4) (_x1 : p 0 1) : False := by
  have h0 : ¬ p 1 4 := fun t => c383 h _x10 t _x16 _x12 _x14
  have h1 : ¬ p 0 4 := fun t => c541 h t _x1 _x10 _x14 _x12 _x16
  exact c732 h h1 _x3 _x18 _x15 _x7 h0
theorem c2319 (_x12 : p 2 3) (_x7 : ¬ p 1 2) (_x14 : p 2 5) (_x6 : p 0 6) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 6) (_x10 : p 1 5) (_x16 : p 3 4) (_x1 : p 0 1) : False := by
  have h0 : ¬ p 3 6 := fun t => c769 h _x6 _x1 _x10 _x14 _x12 t
  exact c2317 h _x12 h0 _x7 _x14 _x3 _x15 _x10 _x16 _x1
theorem c2320 (_x14 : p 2 5) (_x6 : p 0 6) (_x10 : p 1 5) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 3 := fun t => c2316 h t _x10 _x1 _x21
  have h1 : ¬ p 2 6 := fun t => c2313 h t _x10 _x1 _x21
  have h2 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h3 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h4 : ¬ p 1 2 := fun t => c121 h _x6 _x1 t _x14 _x21
  have h5 : ¬ p 2 3 := fun t => c2319 h t h4 _x14 _x6 h0 h1 _x10 h2 _x1
  have h6 : p 0 4 := Classical.byContradiction (fun t => c280 h t h0 h5 h1 h3)
  have h7 : ¬ p 3 6 := fun t => c1017 h h6 _x1 _x10 _x21 t h2
  have h8 : ¬ p 1 4 := fun t => c229 h _x6 h6 t _x10 _x21
  exact c388 h h8 h4 h5 h7 h3
theorem c2321 (_x4 : p 0 4) (_x6 : p 0 6) (_x10 : p 1 5) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 2 5 := fun t => c2320 h t _x6 _x10 _x1 _x21
  have h1 : ¬ p 2 6 := fun t => c2313 h t _x10 _x1 _x21
  have h2 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h3 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h4 : ¬ p 3 5 := fun t => c153 h _x4 _x1 _x10 t h2
  have h5 : ¬ p 1 4 := fun t => c229 h _x6 _x4 t _x10 _x21
  have h6 : ¬ p 1 3 := fun t => c1077 h _x6 _x4 h2 t _x10 _x21
  exact c1296 h h5 h6 h4 h0 h1 h3
theorem c2322 (_x6 : p 0 6) (_x10 : p 1 5) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 0 3 := fun t => c2316 h t _x10 _x1 _x21
  have h1 : ¬ p 2 6 := fun t => c2313 h t _x10 _x1 _x21
  have h2 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h3 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h4 : ¬ p 2 5 := fun t => c2320 h t _x6 _x10 _x1 _x21
  have h5 : ¬ p 0 4 := fun t => c2321 h t _x6 _x10 _x1 _x21
  have h6 : p 3 5 := Classical.byContradiction (fun t => c1176 h h5 h0 t h4 h1 h3)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c280 h h5 h0 t h1 h3)
  have h8 : ¬ p 1 4 := fun t => c997 h _x6 _x1 t h2 h6 _x21
  have h9 : ¬ p 0 2 := fun t => c35 h t _x1 _x10 h6 h7
  have h10 : ¬ p 1 2 := fun t => c745 h _x6 _x1 t h7 h6 _x21
  exact c2309 h h10 h8 h0 h9 _x10 h2 _x1 h3
theorem c2323 (_x14 : ¬ p 2 5) (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 6) (_x10 : p 1 5) (_x16 : p 3 4) (_x1 : p 0 1) (_x20 : ¬ p 4 6) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c306 h _x6 _x3 t _x14 _x15)
  have h1 : ¬ p 0 4 := fun t => c153 h t _x1 _x10 h0 _x16
  have h2 : p 0 5 := Classical.byContradiction (fun t => c332 h t h1 _x20 _x15 _x14)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c330 h _x6 h1 t _x14 _x15)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c280 h h1 _x3 t _x15 _x20)
  have h5 : ¬ p 1 4 := fun t => c149 h h2 _x1 t _x16 h0
  have h6 : ¬ p 0 2 := fun t => c551 h t _x1 _x10 h3 _x16 h4
  have h7 : ¬ p 1 2 := fun t => c505 h h2 _x1 t h4 _x16 h3
  exact c2309 h h7 h5 _x3 h6 _x10 _x16 _x1 _x20
theorem c2324 (_x12 : p 2 3) (_x10 : p 1 5) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h2 : ¬ p 2 6 := fun t => c2313 h t _x10 _x1 _x21
  have h3 : ¬ p 0 3 := fun t => c2316 h t _x10 _x1 _x21
  have h4 : ¬ p 0 6 := fun t => c2322 h t _x10 _x1 _x21
  have h5 : p 2 5 := Classical.byContradiction (fun t => c2323 h t h4 h3 h2 _x10 h1 _x1 h0)
  have h6 : ¬ p 1 4 := fun t => c383 h _x10 t h1 _x12 h5
  have h7 : ¬ p 0 4 := fun t => c541 h t _x1 _x10 h5 _x12 h1
  have h8 : p 1 3 := Classical.byContradiction (fun t => c182 h h4 h3 t h6 h0)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c118 h h4 h7 h6 t h2)
  have h10 : ¬ p 4 5 := fun t => c371 h h8 h9 h5 t h1
  have h11 : ¬ p 3 6 := fun t => c415 h h8 h9 h5 _x21 t
  have h12 : ¬ p 0 5 := fun t => c29 h t _x1 h8 _x12 h5
  exact c346 h h12 h3 h11 h0 h10
theorem c2325 (_x10 : p 1 5) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h1 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h2 : ¬ p 2 6 := fun t => c2313 h t _x10 _x1 _x21
  have h3 : ¬ p 0 3 := fun t => c2316 h t _x10 _x1 _x21
  have h4 : ¬ p 0 6 := fun t => c2322 h t _x10 _x1 _x21
  have h5 : p 2 5 := Classical.byContradiction (fun t => c2323 h t h4 h3 h2 _x10 h0 _x1 h1)
  have h6 : ¬ p 2 3 := fun t => c2324 h t _x10 _x1 _x21
  have h7 : p 0 4 := Classical.byContradiction (fun t => c280 h t h3 h6 h2 h1)
  have h8 : p 2 4 := Classical.byContradiction (fun t => c278 h h4 h3 h6 t h1)
  exact c81 h h7 _x1 _x10 h5 h8
theorem c2326 (_x6 : ¬ p 0 6) (_x12 : ¬ p 2 3) (_x14 : p 2 5) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 6) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h1 : p 0 4 := Classical.byContradiction (fun t => c280 h t _x3 _x12 _x15 h0)
  have h2 : ¬ p 1 5 := fun t => c2325 h t _x1 _x21
  have h3 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c278 h _x6 _x3 _x12 t h0)
  have h5 : ¬ p 1 6 := fun t => c909 h h1 _x1 t _x21 _x14 h4
  have h6 : p 3 5 := Classical.byContradiction (fun t => c432 h h5 h2 t _x12 _x15)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c72 h _x6 _x3 _x12 t h5)
  exact c513 h h1 _x1 h7 _x14 h6 h3
theorem c2327 (_x12 : ¬ p 2 3) (_x14 : p 2 5) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 6) (_x1 : p 0 1) (_x21 : p 5 6) : False := by
  have h0 : ¬ p 1 5 := fun t => c2325 h t _x1 _x21
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2305 h t _x1 _x21)
  have h2 : ¬ p 4 6 := fun t => c2264 h t _x21
  have h3 : p 0 4 := Classical.byContradiction (fun t => c280 h t _x3 _x12 _x15 h2)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c2326 h t _x12 _x14 _x3 _x15 _x1 _x21)
  have h5 : ¬ p 1 2 := fun t => c121 h h4 _x1 t _x14 _x21
  have h6 : ¬ p 3 5 := fun t => c349 h h4 h3 h1 t _x21
  have h7 : p 4 5 := Classical.byContradiction (fun t => c442 h h0 h5 _x15 h2 t)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c40 h _x3 t h5 h0 h6)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c1330 h h0 t h2 _x15 _x12 h6)
  exact c79 h h8 _x1 h9 h7 _x14
end A5.SevenCirc
