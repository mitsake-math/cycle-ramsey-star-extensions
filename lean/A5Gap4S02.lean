import A5Gap4S01
namespace A5.Gap4
variable {p : P} (h : Bad p)
include h
theorem c375 (_x15 : p 2 2) (_x8 : ¬ p 1 1) (_x7 : ¬ p 1 0) (_x1 : ¬ p 0 0) (_x13 : p 2 0) (_x22 : ¬ p 3 3) : False := by
  have h0 : ¬ p 2 3 := fun t => c45 h _x13 _x15 t
  have h1 : ¬ p 2 1 := fun t => c41 h _x13 t _x15
  exact c82 h _x1 _x7 _x8 h1 h0 _x22
theorem c376 (_x12 : p 1 5) (_x1 : ¬ p 0 0) (_x9 : ¬ p 1 2) (_x11 : p 1 4) (_x13 : p 2 0) (_x22 : ¬ p 3 3) (_x21 : ¬ p 3 2) : False := by
  have h0 : ¬ p 1 0 := fun t => c30 h t _x11 _x12
  have h1 : ¬ p 1 1 := fun t => c36 h t _x11 _x12
  have h2 : ¬ p 2 2 := fun t => c375 h t h1 h0 _x1 _x13 _x22
  have h3 : p 2 1 := Classical.byContradiction (fun t => c81 h _x1 h0 h1 t h2 _x21)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c86 h _x1 h0 _x9 h2 t _x22)
  exact c42 h _x13 h3 h4
theorem c377 (_x1 : ¬ p 0 0) (_x11 : p 1 4) (_x13 : p 2 0) (_x17 : ¬ p 2 4) (_x18 : ¬ p 2 5) (_x22 : ¬ p 3 3) (_x21 : ¬ p 3 2) (_x20 : ¬ p 3 1) : False := by
  have h0 : ¬ p 1 2 := fun t => c372 h t _x11 _x13 _x17 _x18 _x22 _x21 _x20
  have h1 : ¬ p 1 5 := fun t => c376 h t _x1 h0 _x11 _x13 _x22 _x21
  have h2 : p 0 4 := Classical.byContradiction (fun t => c299 h t _x17 _x18 h1 h0 _x21)
  exact c374 h h1 h2 _x1 h0 _x11 _x13 _x18 _x22 _x21 _x20
theorem c378 (_x12 : ¬ p 1 5) (_x11 : p 1 4) (_x17 : ¬ p 2 4) (_x22 : ¬ p 3 3) (_x21 : ¬ p 3 2) (_x20 : ¬ p 3 1) (_x19 : ¬ p 3 0) : False := by
  have h0 : ¬ p 2 5 := fun t => c356 h t _x19 _x22 _x21 _x20
  have h1 : p 2 0 := Classical.byContradiction (fun t => c370 h t _x17 _x22 _x21 _x20 _x19)
  have h2 : p 0 0 := Classical.byContradiction (fun t => c377 h t _x11 h1 _x17 h0 _x22 _x21 _x20)
  have h3 : ¬ p 1 2 := fun t => c372 h t _x11 h1 _x17 h0 _x22 _x21 _x20
  have h4 : p 0 4 := Classical.byContradiction (fun t => c299 h t _x17 h0 _x12 h3 _x21)
  have h5 : p 1 1 := Classical.byContradiction (fun t => c373 h t _x12 h4 h3 h1 h0 _x22 _x21 _x20)
  have h6 : ¬ p 0 1 := fun t => c3 h h2 t h4
  have h7 : ¬ p 0 2 := fun t => c6 h h2 t h4
  have h8 : ¬ p 1 0 := fun t => c23 h t h5 _x11
  have h9 : ¬ p 1 3 := fun t => c34 h h5 t _x11
  have h10 : p 2 1 := Classical.byContradiction (fun t => c239 h h6 t h0 _x12 h9 _x22)
  have h11 : p 2 2 := Classical.byContradiction (fun t => c257 h h7 t h0 _x12 h8 _x19)
  exact c41 h h1 h10 h11
theorem c379 (_x6 : ¬ p 0 5) (_x8 : ¬ p 1 1) (_x7 : ¬ p 1 0) (_x9 : ¬ p 1 2) (_x13 : p 2 0) (_x18 : ¬ p 2 5) (_x19 : ¬ p 3 0) : False := by
  have h0 : p 2 1 := Classical.byContradiction (fun t => c305 h _x6 _x18 t _x8 _x7 _x19)
  have h1 : p 2 2 := Classical.byContradiction (fun t => c309 h _x6 _x18 t _x9 _x7 _x19)
  exact c41 h _x13 h0 h1
theorem c380 (_x11 : p 1 4) (_x17 : ¬ p 2 4) (_x22 : ¬ p 3 3) (_x21 : ¬ p 3 2) (_x20 : ¬ p 3 1) (_x19 : ¬ p 3 0) : False := by
  have h0 : p 2 0 := Classical.byContradiction (fun t => c370 h t _x17 _x22 _x21 _x20 _x19)
  have h1 : ¬ p 2 5 := fun t => c356 h t _x19 _x22 _x21 _x20
  have h2 : ¬ p 1 2 := fun t => c372 h t _x11 h0 _x17 h1 _x22 _x21 _x20
  have h3 : p 0 0 := Classical.byContradiction (fun t => c377 h t _x11 h0 _x17 h1 _x22 _x21 _x20)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c378 h t _x11 _x17 _x22 _x21 _x20 _x19)
  have h5 : ¬ p 1 0 := fun t => c30 h t _x11 h4
  have h6 : ¬ p 1 1 := fun t => c36 h t _x11 h4
  have h7 : p 0 5 := Classical.byContradiction (fun t => c379 h t h6 h5 h2 h0 h1 _x19)
  have h8 : ¬ p 0 4 := fun t => c10 h h3 t h7
  have h9 : p 2 1 := Classical.byContradiction (fun t => c286 h h8 _x17 t h6 h2 _x21)
  have h10 : p 2 2 := Classical.byContradiction (fun t => c289 h h8 _x17 t h2 h5 _x19)
  exact c41 h h0 h9 h10
theorem c381 (_x9 : ¬ p 1 2) (_x1 : p 0 0) (_x11 : ¬ p 1 4) (_x13 : p 2 0) (_x17 : ¬ p 2 4) (_x18 : ¬ p 2 5) (_x21 : ¬ p 3 2) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c319 h t _x18 _x17 _x11 _x9 _x21)
  have h1 : ¬ p 0 3 := fun t => c9 h _x1 t h0
  have h2 : ¬ p 0 1 := fun t => c4 h _x1 t h0
  have h3 : p 2 3 := Classical.byContradiction (fun t => c275 h h1 t _x17 _x11 _x9 _x21)
  have h4 : p 2 1 := Classical.byContradiction (fun t => c234 h h2 t _x17 _x11 _x9 _x21)
  exact c42 h _x13 h4 h3
theorem c382 (_x1 : p 0 0) (_x12 : p 1 5) (_x11 : ¬ p 1 4) (_x13 : p 2 0) (_x17 : ¬ p 2 4) (_x18 : ¬ p 2 5) (_x22 : ¬ p 3 3) (_x21 : ¬ p 3 2) (_x20 : ¬ p 3 1) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c381 h t _x1 _x11 _x13 _x17 _x18 _x21)
  have h1 : ¬ p 1 1 := fun t => c33 h t h0 _x12
  have h2 : ¬ p 1 3 := fun t => c38 h h0 t _x12
  have h3 : p 0 5 := Classical.byContradiction (fun t => c318 h t _x18 _x17 _x11 h1 _x20)
  have h4 : ¬ p 0 4 := fun t => c10 h _x1 t h3
  have h5 : ¬ p 0 3 := fun t => c9 h _x1 t h3
  have h6 : p 2 1 := Classical.byContradiction (fun t => c287 h h4 _x17 t h1 h2 _x22)
  have h7 : p 2 2 := Classical.byContradiction (fun t => c155 h h5 h2 _x11 _x17 t _x21)
  exact c41 h _x13 h6 h7
theorem c383 (_x9 : p 1 2) (_x1 : ¬ p 0 0) (_x12 : p 1 5) (_x11 : ¬ p 1 4) (_x13 : p 2 0) (_x17 : ¬ p 2 4) (_x22 : ¬ p 3 3) (_x21 : ¬ p 3 2) : False := by
  have h0 : ¬ p 1 1 := fun t => c33 h t _x9 _x12
  have h1 : ¬ p 1 0 := fun t => c27 h t _x9 _x12
  have h2 : ¬ p 2 2 := fun t => c375 h t h0 h1 _x1 _x13 _x22
  exact c94 h _x1 h1 _x11 _x17 h2 _x21
theorem c384 (_x15 : ¬ p 2 2) (_x8 : ¬ p 1 1) (_x9 : ¬ p 1 2) (_x11 : ¬ p 1 4) (_x17 : ¬ p 2 4) (_x21 : ¬ p 3 2) (_x20 : ¬ p 3 1) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c254 h t _x15 _x17 _x11 _x8 _x20)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c114 h t _x8 _x11 _x17 _x15 _x21)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c290 h t _x17 _x15 _x9 _x8 _x20)
  exact c12 h h1 h0 h2
theorem c385 (_x8 : ¬ p 1 1) (_x9 : ¬ p 1 2) (_x11 : ¬ p 1 4) (_x13 : p 2 0) (_x17 : ¬ p 2 4) (_x22 : ¬ p 3 3) (_x21 : ¬ p 3 2) (_x20 : ¬ p 3 1) : False := by
  have h0 : p 2 2 := Classical.byContradiction (fun t => c384 h t _x8 _x9 _x11 _x17 _x21 _x20)
  have h1 : ¬ p 2 3 := fun t => c45 h _x13 h0 t
  have h2 : ¬ p 2 1 := fun t => c41 h _x13 t h0
  have h3 : p 0 1 := Classical.byContradiction (fun t => c115 h t _x8 _x11 _x17 h1 _x22)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c135 h t _x9 _x11 _x17 h1 _x22)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c167 h t _x11 _x8 h2 h1 _x22)
  exact c12 h h3 h4 h5
theorem c386 (_x12 : p 1 5) (_x11 : ¬ p 1 4) (_x20 : ¬ p 3 1) (_x13 : p 2 0) (_x17 : ¬ p 2 4) (_x18 : ¬ p 2 5) (_x22 : ¬ p 3 3) (_x21 : ¬ p 3 2) : False := by
  have h0 : ¬ p 0 0 := fun t => c382 h t _x12 _x11 _x13 _x17 _x18 _x22 _x21 _x20
  have h1 : ¬ p 1 2 := fun t => c383 h t h0 _x12 _x11 _x13 _x17 _x22 _x21
  have h2 : p 1 1 := Classical.byContradiction (fun t => c385 h t h1 _x11 _x13 _x17 _x22 _x21 _x20)
  have h3 : ¬ p 1 0 := fun t => c24 h t h2 _x12
  have h4 : p 2 3 := Classical.byContradiction (fun t => c95 h h0 h3 _x11 _x17 t _x22)
  have h5 : p 2 1 := Classical.byContradiction (fun t => c93 h h0 h3 _x11 _x17 t _x20)
  exact c42 h _x13 h5 h4
theorem c387 (_x9 : ¬ p 1 2) (_x12 : ¬ p 1 5) (_x11 : ¬ p 1 4) (_x13 : p 2 0) (_x17 : ¬ p 2 4) (_x18 : ¬ p 2 5) (_x22 : ¬ p 3 3) (_x21 : ¬ p 3 2) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c319 h t _x18 _x17 _x11 _x9 _x21)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c299 h t _x17 _x18 _x12 _x9 _x21)
  have h2 : ¬ p 0 1 := fun t => c16 h t h1 h0
  have h3 : ¬ p 0 2 := fun t => c19 h t h1 h0
  have h4 : p 2 1 := Classical.byContradiction (fun t => c234 h h2 t _x17 _x11 _x9 _x21)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c135 h h3 _x9 _x11 _x17 t _x22)
  exact c42 h _x13 h4 h5
theorem c388 (_x14 : p 2 1) (_x1 : ¬ p 0 0) (_x12 : ¬ p 1 5) (_x11 : ¬ p 1 4) (_x13 : p 2 0) (_x17 : ¬ p 2 4) (_x18 : ¬ p 2 5) (_x22 : ¬ p 3 3) (_x21 : ¬ p 3 2) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c387 h t _x12 _x11 _x13 _x17 _x18 _x22 _x21)
  have h1 : ¬ p 2 2 := fun t => c41 h _x13 _x14 t
  have h2 : ¬ p 2 3 := fun t => c42 h _x13 _x14 t
  have h3 : p 0 4 := Classical.byContradiction (fun t => c179 h t _x11 _x12 _x18 h1 _x21)
  have h4 : p 1 0 := Classical.byContradiction (fun t => c98 h _x1 t _x12 _x18 h1 _x21)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c199 h t _x12 _x11 _x17 h1 _x21)
  have h6 : ¬ p 0 1 := fun t => c16 h t h3 h5
  have h7 : ¬ p 1 1 := fun t => c21 h h4 t h0
  exact c115 h h6 h7 _x11 _x17 h2 _x22
theorem c389 (_x1 : ¬ p 0 0) (_x11 : ¬ p 1 4) (_x13 : p 2 0) (_x17 : ¬ p 2 4) (_x18 : ¬ p 2 5) (_x22 : ¬ p 3 3) (_x21 : ¬ p 3 2) (_x20 : ¬ p 3 1) : False := by
  have h0 : ¬ p 1 5 := fun t => c386 h t _x11 _x20 _x13 _x17 _x18 _x22 _x21
  have h1 : p 1 2 := Classical.byContradiction (fun t => c387 h t h0 _x11 _x13 _x17 _x18 _x22 _x21)
  have h2 : ¬ p 2 1 := fun t => c388 h t _x1 h0 _x11 _x13 _x17 _x18 _x22 _x21
  have h3 : p 1 0 := Classical.byContradiction (fun t => c93 h _x1 t _x11 _x17 h2 _x20)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c178 h t _x11 h0 _x18 h2 _x20)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c198 h t h0 _x11 _x17 h2 _x20)
  have h6 : ¬ p 1 3 := fun t => c25 h h3 h1 t
  have h7 : ¬ p 0 1 := fun t => c16 h t h4 h5
  exact c239 h h7 h2 _x18 h0 h6 _x22
theorem c390 (_x14 : ¬ p 2 1) (_x1 : p 0 0) (_x12 : ¬ p 1 5) (_x11 : ¬ p 1 4) (_x17 : ¬ p 2 4) (_x18 : ¬ p 2 5) (_x20 : ¬ p 3 1) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c178 h t _x11 _x12 _x18 _x14 _x20)
  have h1 : p 0 5 := Classical.byContradiction (fun t => c198 h t _x12 _x11 _x17 _x14 _x20)
  exact c10 h _x1 h0 h1
theorem c391 (_x11 : ¬ p 1 4) (_x13 : p 2 0) (_x20 : ¬ p 3 1) (_x21 : ¬ p 3 2) (_x17 : ¬ p 2 4) (_x18 : ¬ p 2 5) (_x22 : ¬ p 3 3) : False := by
  have h0 : ¬ p 1 5 := fun t => c386 h t _x11 _x20 _x13 _x17 _x18 _x22 _x21
  have h1 : p 0 0 := Classical.byContradiction (fun t => c389 h t _x11 _x13 _x17 _x18 _x22 _x21 _x20)
  have h2 : p 2 1 := Classical.byContradiction (fun t => c390 h t h1 h0 _x11 _x17 _x18 _x20)
  have h3 : ¬ p 2 2 := fun t => c41 h _x13 h2 t
  have h4 : p 0 4 := Classical.byContradiction (fun t => c179 h t _x11 h0 _x18 h3 _x21)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c199 h t h0 _x11 _x17 h3 _x21)
  exact c10 h h1 h4 h5
theorem c392 (_x17 : ¬ p 2 4) (_x22 : ¬ p 3 3) (_x21 : ¬ p 3 2) (_x20 : ¬ p 3 1) (_x19 : ¬ p 3 0) : False := by
  have h0 : ¬ p 2 5 := fun t => c356 h t _x19 _x22 _x21 _x20
  have h1 : p 2 0 := Classical.byContradiction (fun t => c370 h t _x17 _x22 _x21 _x20 _x19)
  have h2 : ¬ p 1 4 := fun t => c380 h t _x17 _x22 _x21 _x20 _x19
  exact c391 h h2 h1 _x20 _x21 _x17 h0 _x22
theorem c393 (_x6 : p 0 5) (_x5 : p 0 4) (_x12 : ¬ p 1 5) (_x14 : ¬ p 2 1) (_x18 : ¬ p 2 5) (_x22 : ¬ p 3 3) (_x21 : ¬ p 3 2) (_x20 : ¬ p 3 1) : False := by
  have h0 : ¬ p 0 0 := fun t => c10 h t _x5 _x6
  have h1 : ¬ p 0 1 := fun t => c16 h t _x5 _x6
  have h2 : p 1 0 := Classical.byContradiction (fun t => c97 h h0 t _x12 _x18 _x14 _x20)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c239 h h1 _x14 _x18 _x12 t _x22)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c238 h h1 _x14 _x18 _x12 t _x21)
  exact c25 h h2 h4 h3
theorem c394 (_x12 : ¬ p 1 5) (_x11 : ¬ p 1 4) (_x16 : ¬ p 2 3) (_x15 : ¬ p 2 2) (_x14 : ¬ p 2 1) (_x18 : ¬ p 2 5) (_x22 : ¬ p 3 3) (_x21 : ¬ p 3 2) (_x20 : ¬ p 3 1) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c178 h t _x11 _x12 _x18 _x14 _x20)
  have h1 : ¬ p 0 5 := fun t => c393 h t h0 _x12 _x14 _x18 _x22 _x21 _x20
  have h2 : p 1 3 := Classical.byContradiction (fun t => c194 h h1 _x12 t _x16 _x14 _x20)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c191 h h1 _x12 t _x15 _x16 _x22)
  have h4 : p 1 1 := Classical.byContradiction (fun t => c187 h h1 _x12 t _x14 _x16 _x22)
  exact c31 h h4 h3 h2
theorem c395 (_x9 : p 1 2) (_x6 : ¬ p 0 5) (_x12 : p 1 5) (_x14 : ¬ p 2 1) (_x18 : ¬ p 2 5) (_x22 : ¬ p 3 3) : False := by
  have h0 : ¬ p 1 1 := fun t => c33 h t _x9 _x12
  have h1 : ¬ p 1 3 := fun t => c38 h _x9 t _x12
  exact c307 h _x6 _x18 _x14 h0 h1 _x22
theorem c396 (_x6 : ¬ p 0 5) (_x12 : p 1 5) (_x13 : p 2 0) (_x22 : ¬ p 3 3) (_x21 : ¬ p 3 2) (_x20 : ¬ p 3 1) (_x19 : ¬ p 3 0) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c392 h t _x22 _x21 _x20 _x19)
  have h1 : ¬ p 2 3 := fun t => c48 h _x13 t h0
  have h2 : ¬ p 2 2 := fun t => c46 h _x13 t h0
  have h3 : ¬ p 2 1 := fun t => c43 h _x13 t h0
  have h4 : ¬ p 2 5 := fun t => c356 h t _x19 _x22 _x21 _x20
  have h5 : ¬ p 1 2 := fun t => c395 h t _x6 _x12 h3 h4 _x22
  have h6 : p 1 3 := Classical.byContradiction (fun t => c333 h h5 t h3 h2 h1 _x22 _x20)
  have h7 : p 1 1 := Classical.byContradiction (fun t => c306 h _x6 h4 h3 t h5 _x21)
  have h8 : p 1 0 := Classical.byContradiction (fun t => c309 h _x6 h4 h2 h5 t _x19)
  exact c22 h h8 h7 h6
theorem c397 (_x9 : ¬ p 1 2) (_x2 : ¬ p 0 1) (_x1 : ¬ p 0 0) (_x16 : ¬ p 2 3) (_x15 : ¬ p 2 2) (_x14 : ¬ p 2 1) (_x22 : ¬ p 3 3) (_x20 : ¬ p 3 1) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c333 h _x9 t _x14 _x15 _x16 _x22 _x20)
  have h1 : p 1 0 := Classical.byContradiction (fun t => c85 h _x1 t _x9 _x15 _x14 _x20)
  have h2 : p 1 1 := Classical.byContradiction (fun t => c106 h _x2 t _x9 _x15 _x16 _x22)
  exact c22 h h1 h2 h0
theorem c398 (_x5 : p 0 4) (_x6 : p 0 5) (_x12 : p 1 5) (_x16 : ¬ p 2 3) (_x15 : ¬ p 2 2) (_x14 : ¬ p 2 1) (_x22 : ¬ p 3 3) (_x20 : ¬ p 3 1) (_x19 : ¬ p 3 0) : False := by
  have h0 : ¬ p 0 0 := fun t => c10 h t _x5 _x6
  have h1 : ¬ p 0 1 := fun t => c16 h t _x5 _x6
  have h2 : ¬ p 0 2 := fun t => c19 h t _x5 _x6
  have h3 : p 1 2 := Classical.byContradiction (fun t => c397 h t h1 h0 _x16 _x15 _x14 _x22 _x20)
  have h4 : ¬ p 1 1 := fun t => c33 h t h3 _x12
  have h5 : ¬ p 1 0 := fun t => c27 h t h3 _x12
  exact c245 h h2 _x15 _x14 h4 h5 _x19
theorem c399 (_x11 : ¬ p 1 4) (_x13 : p 2 0) (_x22 : ¬ p 3 3) (_x21 : ¬ p 3 2) (_x20 : ¬ p 3 1) (_x19 : ¬ p 3 0) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c392 h t _x22 _x21 _x20 _x19)
  have h1 : ¬ p 2 3 := fun t => c48 h _x13 t h0
  have h2 : ¬ p 2 2 := fun t => c46 h _x13 t h0
  have h3 : ¬ p 2 1 := fun t => c43 h _x13 t h0
  have h4 : ¬ p 2 5 := fun t => c356 h t _x19 _x22 _x21 _x20
  have h5 : p 1 5 := Classical.byContradiction (fun t => c394 h t _x11 h1 h2 h3 h4 _x22 _x21 _x20)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c396 h t h5 _x13 _x22 _x21 _x20 _x19)
  have h7 : ¬ p 0 4 := fun t => c398 h t h6 h5 h1 h2 h3 _x22 _x20 _x19
  have h8 : p 1 1 := Classical.byContradiction (fun t => c166 h h7 _x11 t h3 h2 _x21)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c174 h h7 _x11 t h1 h3 _x20)
  exact c35 h h8 h9 h5
theorem c400 (_x8 : p 1 1) (_x11 : p 1 4) (_x16 : ¬ p 2 3) (_x15 : ¬ p 2 2) (_x14 : ¬ p 2 1) (_x22 : ¬ p 3 3) (_x20 : ¬ p 3 1) : False := by
  have h0 : ¬ p 1 2 := fun t => c32 h _x8 t _x11
  have h1 : ¬ p 1 3 := fun t => c34 h _x8 t _x11
  exact c333 h h0 h1 _x14 _x15 _x16 _x22 _x20
theorem c401 (_x10 : ¬ p 1 3) (_x6 : p 0 5) (_x8 : ¬ p 1 1) (_x16 : ¬ p 2 3) (_x15 : ¬ p 2 2) (_x21 : ¬ p 3 2) (_x20 : ¬ p 3 1) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c110 h t _x8 _x10 _x16 _x15 _x21)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c250 h t _x15 _x16 _x10 _x8 _x20)
  exact c13 h h0 h1 _x6
theorem c402 (_x6 : p 0 5) (_x8 : ¬ p 1 1) (_x11 : p 1 4) (_x16 : ¬ p 2 3) (_x15 : ¬ p 2 2) (_x18 : ¬ p 2 5) (_x21 : ¬ p 3 2) (_x20 : ¬ p 3 1) (_x19 : ¬ p 3 0) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c401 h t _x6 _x8 _x16 _x15 _x21 _x20)
  have h1 : ¬ p 1 0 := fun t => c28 h t h0 _x11
  have h2 : ¬ p 1 5 := fun t => c40 h h0 _x11 t
  have h3 : p 0 0 := Classical.byContradiction (fun t => c98 h t h1 h2 _x18 _x15 _x21)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c277 h t _x16 _x18 h2 h1 _x19)
  exact c9 h h3 h4 _x6
theorem c403 (_x13 : p 2 0) (_x22 : ¬ p 3 3) (_x21 : ¬ p 3 2) (_x20 : ¬ p 3 1) (_x19 : ¬ p 3 0) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c392 h t _x22 _x21 _x20 _x19)
  have h1 : ¬ p 2 5 := fun t => c356 h t _x19 _x22 _x21 _x20
  have h2 : ¬ p 2 1 := fun t => c43 h _x13 t h0
  have h3 : ¬ p 2 2 := fun t => c46 h _x13 t h0
  have h4 : ¬ p 2 3 := fun t => c48 h _x13 t h0
  have h5 : p 1 4 := Classical.byContradiction (fun t => c399 h t _x13 _x22 _x21 _x20 _x19)
  have h6 : ¬ p 1 1 := fun t => c400 h t h5 h4 h3 h2 _x22 _x20
  have h7 : ¬ p 0 5 := fun t => c402 h t h6 h5 h4 h3 h1 _x21 _x20 _x19
  have h8 : p 1 2 := Classical.byContradiction (fun t => c310 h h7 h1 h3 t h6 _x20)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c187 h h7 t h6 h2 h4 _x22)
  exact c395 h h8 h7 h9 h2 h1 _x22
theorem c405 (_x10 : p 1 3) (_x6 : p 0 5) (_x11 : p 1 4) (_x15 : ¬ p 2 2) (_x14 : ¬ p 2 1) (_x18 : ¬ p 2 5) (_x21 : ¬ p 3 2) (_x19 : ¬ p 3 0) : False := by
  have h0 : ¬ p 1 0 := fun t => c28 h t _x10 _x11
  have h1 : ¬ p 1 5 := fun t => c40 h _x10 _x11 t
  have h2 : p 0 0 := Classical.byContradiction (fun t => c98 h t h0 h1 _x18 _x15 _x21)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c237 h t _x14 _x18 h1 h0 _x19)
  exact c4 h h2 h3 _x6
theorem c406 (_x6 : p 0 5) (_x11 : p 1 4) (_x8 : ¬ p 1 1) (_x15 : ¬ p 2 2) (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) (_x18 : ¬ p 2 5) (_x22 : ¬ p 3 3) (_x21 : ¬ p 3 2) (_x19 : ¬ p 3 0) : False := by
  have h0 : ¬ p 1 3 := fun t => c405 h t _x6 _x11 _x15 _x14 _x18 _x21 _x19
  have h1 : p 0 2 := Classical.byContradiction (fun t => c246 h t _x15 _x14 _x8 h0 _x22)
  have h2 : p 0 0 := Classical.byContradiction (fun t => c202 h t _x13 _x14 _x8 h0 _x22)
  exact c7 h h2 h1 _x6
theorem c407 (_x6 : ¬ p 0 5) (_x8 : ¬ p 1 1) (_x15 : ¬ p 2 2) (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) (_x18 : ¬ p 2 5) (_x22 : ¬ p 3 3) (_x20 : ¬ p 3 1) (_x19 : ¬ p 3 0) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c185 h _x6 t _x8 _x14 _x13 _x19)
  have h1 : ¬ p 1 2 := fun t => c395 h t _x6 h0 _x14 _x18 _x22
  exact c310 h _x6 _x18 _x15 h1 _x8 _x20
theorem c408 (_x8 : ¬ p 1 1) (_x15 : ¬ p 2 2) (_x14 : ¬ p 2 1) (_x22 : ¬ p 3 3) (_x21 : ¬ p 3 2) (_x20 : ¬ p 3 1) (_x19 : ¬ p 3 0) : False := by
  have h0 : ¬ p 2 0 := fun t => c403 h t _x22 _x21 _x20 _x19
  have h1 : ¬ p 2 5 := fun t => c356 h t _x19 _x22 _x21 _x20
  have h2 : p 0 5 := Classical.byContradiction (fun t => c407 h t _x8 _x15 _x14 h0 h1 _x22 _x20 _x19)
  have h3 : ¬ p 1 4 := fun t => c406 h h2 t _x8 _x15 _x14 h0 h1 _x22 _x21 _x19
  have h4 : p 0 4 := Classical.byContradiction (fun t => c166 h t h3 _x8 _x14 _x15 _x21)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c393 h h2 h4 t _x14 h1 _x22 _x21 _x20)
  have h6 : ¬ p 0 0 := fun t => c10 h t h4 h2
  have h7 : p 1 2 := Classical.byContradiction (fun t => c201 h h6 h0 _x14 _x8 t _x21)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c202 h h6 h0 _x14 _x8 t _x22)
  exact c38 h h7 h8 h5
theorem c409 (_x12 : p 1 5) (_x11 : ¬ p 1 4) (_x8 : p 1 1) (_x15 : ¬ p 2 2) (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) (_x22 : ¬ p 3 3) (_x20 : ¬ p 3 1) : False := by
  have h0 : ¬ p 1 3 := fun t => c35 h _x8 t _x12
  have h1 : ¬ p 1 2 := fun t => c33 h _x8 t _x12
  have h2 : p 0 4 := Classical.byContradiction (fun t => c170 h t _x11 h1 _x15 _x14 _x20)
  exact c322 h h1 h2 h0 _x15 _x14 _x13 _x22
theorem c410 (_x11 : ¬ p 1 4) (_x15 : ¬ p 2 2) (_x14 : ¬ p 2 1) (_x22 : ¬ p 3 3) (_x21 : ¬ p 3 2) (_x20 : ¬ p 3 1) (_x19 : ¬ p 3 0) : False := by
  have h0 : p 1 1 := Classical.byContradiction (fun t => c408 h t _x15 _x14 _x22 _x21 _x20 _x19)
  have h1 : ¬ p 2 0 := fun t => c403 h t _x22 _x21 _x20 _x19
  have h2 : ¬ p 2 5 := fun t => c356 h t _x19 _x22 _x21 _x20
  have h3 : ¬ p 1 5 := fun t => c409 h t _x11 h0 _x15 _x14 h1 _x22 _x20
  have h4 : p 0 4 := Classical.byContradiction (fun t => c177 h t _x11 h3 h2 h1 _x19)
  have h5 : ¬ p 0 5 := fun t => c393 h t h4 h3 _x14 h2 _x22 _x21 _x20
  have h6 : p 1 2 := Classical.byContradiction (fun t => c189 h h5 h3 t _x15 h1 _x19)
  have h7 : p 1 0 := Classical.byContradiction (fun t => c182 h h5 h3 t h1 _x15 _x21)
  exact c21 h h7 h0 h6
theorem c411 (_x15 : ¬ p 2 2) (_x14 : ¬ p 2 1) (_x22 : ¬ p 3 3) (_x21 : ¬ p 3 2) (_x20 : ¬ p 3 1) (_x19 : ¬ p 3 0) : False := by
  have h0 : ¬ p 2 0 := fun t => c403 h t _x22 _x21 _x20 _x19
  have h1 : ¬ p 2 5 := fun t => c356 h t _x19 _x22 _x21 _x20
  have h2 : p 1 1 := Classical.byContradiction (fun t => c408 h t _x15 _x14 _x22 _x21 _x20 _x19)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c410 h t _x15 _x14 _x22 _x21 _x20 _x19)
  have h4 : ¬ p 1 0 := fun t => c23 h t h2 h3
  have h5 : ¬ p 1 2 := fun t => c32 h h2 t h3
  have h6 : ¬ p 1 3 := fun t => c34 h h2 t h3
  have h7 : ¬ p 1 5 := fun t => c36 h h2 h3 t
  have h8 : p 0 0 := Classical.byContradiction (fun t => c98 h t h4 h7 h1 _x15 _x21)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c181 h t h7 h4 h0 _x14 _x20)
  have h10 : p 0 3 := Classical.byContradiction (fun t => c150 h t h6 h5 _x15 _x14 _x20)
  exact c9 h h8 h10 h9
theorem c412 (_x8 : p 1 1) (_x11 : p 1 4) (_x16 : ¬ p 2 3) (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) (_x22 : ¬ p 3 3) (_x21 : ¬ p 3 2) : False := by
  have h0 : ¬ p 1 0 := fun t => c23 h t _x8 _x11
  have h1 : ¬ p 1 2 := fun t => c32 h _x8 t _x11
  exact c347 h h0 h1 _x14 _x13 _x16 _x22 _x21
theorem c413 (_x9 : ¬ p 1 2) (_x8 : ¬ p 1 1) (_x16 : ¬ p 2 3) (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) (_x18 : ¬ p 2 5) (_x22 : ¬ p 3 3) (_x21 : ¬ p 3 2) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c306 h t _x18 _x14 _x8 _x9 _x21)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c126 h t _x9 _x8 _x14 _x16 _x22)
  have h2 : p 0 0 := Classical.byContradiction (fun t => c201 h t _x13 _x14 _x8 _x9 _x21)
  exact c7 h h2 h1 h0
theorem c414 (_x11 : p 1 4) (_x16 : ¬ p 2 3) (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) (_x18 : ¬ p 2 5) (_x22 : ¬ p 3 3) (_x21 : ¬ p 3 2) (_x19 : ¬ p 3 0) : False := by
  have h0 : ¬ p 1 1 := fun t => c412 h t _x11 _x16 _x14 _x13 _x22 _x21
  have h1 : p 1 2 := Classical.byContradiction (fun t => c413 h t h0 _x16 _x14 _x13 _x18 _x22 _x21)
  have h2 : ¬ p 1 0 := fun t => c26 h t h1 _x11
  have h3 : ¬ p 1 5 := fun t => c39 h h1 _x11 t
  have h4 : p 0 0 := Classical.byContradiction (fun t => c99 h t h2 h3 _x18 _x16 _x22)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c277 h t _x16 _x18 h3 h2 _x19)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c305 h t _x18 _x14 h0 h2 _x19)
  exact c9 h h4 h5 h6
theorem c415 (_x6 : p 0 5) (_x5 : p 0 4) (_x9 : p 1 2) (_x8 : ¬ p 1 1) (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) (_x18 : ¬ p 2 5) (_x22 : ¬ p 3 3) (_x21 : ¬ p 3 2) (_x20 : ¬ p 3 1) : False := by
  have h0 : ¬ p 0 0 := fun t => c10 h t _x5 _x6
  have h1 : p 1 5 := Classical.byContradiction (fun t => c393 h _x6 _x5 t _x14 _x18 _x22 _x21 _x20)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c202 h h0 _x13 _x14 _x8 t _x22)
  exact c38 h _x9 h2 h1
theorem c416 (_x8 : ¬ p 1 1) (_x11 : ¬ p 1 4) (_x16 : ¬ p 2 3) (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) (_x18 : ¬ p 2 5) (_x22 : ¬ p 3 3) (_x21 : ¬ p 3 2) (_x20 : ¬ p 3 1) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c413 h t _x8 _x16 _x14 _x13 _x18 _x22 _x21)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c167 h t _x11 _x8 _x14 _x16 _x22)
  have h2 : ¬ p 0 5 := fun t => c415 h t h1 h0 _x8 _x14 _x13 _x18 _x22 _x21 _x20
  have h3 : p 1 5 := Classical.byContradiction (fun t => c187 h h2 t _x8 _x14 _x16 _x22)
  exact c395 h h0 h2 h3 _x14 _x18 _x22
theorem c417 (_x9 : p 1 2) (_x14 : ¬ p 2 1) (_x22 : ¬ p 3 3) (_x21 : ¬ p 3 2) (_x20 : ¬ p 3 1) (_x19 : ¬ p 3 0) : False := by
  have h0 : ¬ p 2 5 := fun t => c356 h t _x19 _x22 _x21 _x20
  have h1 : ¬ p 2 0 := fun t => c403 h t _x22 _x21 _x20 _x19
  have h2 : p 2 4 := Classical.byContradiction (fun t => c392 h t _x22 _x21 _x20 _x19)
  have h3 : p 2 2 := Classical.byContradiction (fun t => c411 h t _x14 _x22 _x21 _x20 _x19)
  have h4 : ¬ p 2 3 := fun t => c57 h h3 t h2
  have h5 : ¬ p 1 4 := fun t => c414 h t h4 _x14 h1 h0 _x22 _x21 _x19
  have h6 : p 1 1 := Classical.byContradiction (fun t => c416 h t h5 h4 _x14 h1 h0 _x22 _x21 _x20)
  have h7 : ¬ p 1 5 := fun t => c33 h h6 _x9 t
  have h8 : p 0 4 := Classical.byContradiction (fun t => c350 h t _x9 h5 _x14 h1 _x20 _x19)
  have h9 : ¬ p 1 3 := fun t => c31 h h6 _x9 t
  have h10 : ¬ p 0 5 := fun t => c393 h t h8 h7 _x14 h0 _x22 _x21 _x20
  exact c194 h h10 h7 h9 h4 _x14 _x20
theorem c418 (_x14 : ¬ p 2 1) (_x22 : ¬ p 3 3) (_x21 : ¬ p 3 2) (_x20 : ¬ p 3 1) (_x19 : ¬ p 3 0) : False := by
  have h0 : ¬ p 2 0 := fun t => c403 h t _x22 _x21 _x20 _x19
  have h1 : p 2 4 := Classical.byContradiction (fun t => c392 h t _x22 _x21 _x20 _x19)
  have h2 : ¬ p 2 5 := fun t => c356 h t _x19 _x22 _x21 _x20
  have h3 : p 2 2 := Classical.byContradiction (fun t => c411 h t _x14 _x22 _x21 _x20 _x19)
  have h4 : ¬ p 2 3 := fun t => c57 h h3 t h1
  have h5 : ¬ p 1 4 := fun t => c414 h t h4 _x14 h0 h2 _x22 _x21 _x19
  have h6 : p 1 1 := Classical.byContradiction (fun t => c416 h t h5 h4 _x14 h0 h2 _x22 _x21 _x20)
  have h7 : ¬ p 1 2 := fun t => c417 h t _x14 _x22 _x21 _x20 _x19
  have h8 : p 1 0 := Classical.byContradiction (fun t => c347 h t h7 _x14 h0 h4 _x22 _x21)
  have h9 : ¬ p 1 3 := fun t => c22 h h8 h6 t
  have h10 : ¬ p 1 5 := fun t => c24 h h8 h6 t
  have h11 : p 0 4 := Classical.byContradiction (fun t => c174 h t h5 h9 h4 _x14 _x20)
  have h12 : p 0 5 := Classical.byContradiction (fun t => c315 h t h2 h4 h9 h7 _x21)
  exact c393 h h12 h11 h10 _x14 h2 _x22 _x21 _x20
theorem c419 (_x1 : ¬ p 0 0) (_x9 : ¬ p 1 2) (_x8 : p 1 1) (_x15 : ¬ p 2 2) (_x13 : ¬ p 2 0) (_x18 : ¬ p 2 5) (_x22 : ¬ p 3 3) (_x21 : ¬ p 3 2) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c218 h _x1 _x13 _x18 t _x9 _x21)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c206 h _x1 _x13 _x15 _x9 t _x22)
  exact c35 h _x8 h1 h0
theorem c420 (_x9 : ¬ p 1 2) (_x8 : p 1 1) (_x5 : p 0 4) (_x16 : ¬ p 2 3) (_x15 : ¬ p 2 2) (_x13 : ¬ p 2 0) (_x18 : ¬ p 2 5) (_x22 : ¬ p 3 3) (_x21 : ¬ p 3 2) (_x19 : ¬ p 3 0) : False := by
  have h0 : p 0 0 := Classical.byContradiction (fun t => c419 h t _x9 _x8 _x15 _x13 _x18 _x22 _x21)
  have h1 : ¬ p 0 2 := fun t => c6 h h0 t _x5
  have h2 : p 1 5 := Classical.byContradiction (fun t => c137 h h1 _x9 t _x18 _x13 _x19)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c129 h h1 _x9 t _x16 _x13 _x19)
  exact c35 h _x8 h3 h2
theorem c421 (_x8 : p 1 1) (_x5 : p 0 4) (_x19 : ¬ p 3 0) (_x16 : ¬ p 2 3) (_x15 : ¬ p 2 2) (_x13 : ¬ p 2 0) (_x18 : ¬ p 2 5) (_x22 : ¬ p 3 3) (_x21 : ¬ p 3 2) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c420 h t _x8 _x5 _x16 _x15 _x13 _x18 _x22 _x21 _x19)
  have h1 : ¬ p 1 5 := fun t => c33 h _x8 h0 t
  have h2 : ¬ p 1 0 := fun t => c21 h t _x8 h0
  have h3 : ¬ p 1 3 := fun t => c31 h _x8 h0 t
  have h4 : p 0 5 := Classical.byContradiction (fun t => c195 h t h1 h3 _x16 _x15 _x21)
  have h5 : p 0 0 := Classical.byContradiction (fun t => c98 h t h2 h1 _x18 _x15 _x21)
  exact c10 h h5 _x5 h4
theorem c422 (_x12 : ¬ p 1 5) (_x8 : ¬ p 1 1) (_x15 : ¬ p 2 2) (_x13 : ¬ p 2 0) (_x18 : ¬ p 2 5) (_x20 : ¬ p 3 1) (_x19 : ¬ p 3 0) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c117 h t _x8 _x12 _x18 _x13 _x19)
  have h1 : p 0 0 := Classical.byContradiction (fun t => c217 h t _x13 _x18 _x12 _x8 _x20)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c258 h t _x15 _x18 _x12 _x8 _x20)
  exact c1 h h1 h0 h2
theorem c423 (_x9 : p 1 2) (_x12 : p 1 5) (_x8 : ¬ p 1 1) (_x16 : ¬ p 2 3) (_x15 : ¬ p 2 2) (_x18 : ¬ p 2 5) (_x21 : ¬ p 3 2) (_x20 : ¬ p 3 1) (_x19 : ¬ p 3 0) : False := by
  have h0 : ¬ p 1 3 := fun t => c38 h _x9 t _x12
  have h1 : ¬ p 1 0 := fun t => c27 h t _x9 _x12
  have h2 : p 0 5 := Classical.byContradiction (fun t => c313 h t _x18 _x16 h0 h1 _x19)
  exact c401 h h0 h2 _x8 _x16 _x15 _x21 _x20
theorem c424 (_x5 : p 0 4) (_x22 : ¬ p 3 3) (_x21 : ¬ p 3 2) (_x20 : ¬ p 3 1) (_x19 : ¬ p 3 0) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c392 h t _x22 _x21 _x20 _x19)
  have h1 : p 2 1 := Classical.byContradiction (fun t => c418 h t _x22 _x21 _x20 _x19)
  have h2 : ¬ p 2 3 := fun t => c54 h h1 t h0
  have h3 : ¬ p 2 2 := fun t => c52 h h1 t h0
  have h4 : ¬ p 2 0 := fun t => c403 h t _x22 _x21 _x20 _x19
  have h5 : ¬ p 2 5 := fun t => c356 h t _x19 _x22 _x21 _x20
  have h6 : ¬ p 1 1 := fun t => c421 h t _x5 _x19 h2 h3 h4 h5 _x22 _x21
  have h7 : p 1 5 := Classical.byContradiction (fun t => c422 h t h6 h3 h4 h5 _x20 _x19)
  have h8 : ¬ p 1 2 := fun t => c423 h t h7 h6 h2 h3 h5 _x21 _x20 _x19
  have h9 : p 0 5 := Classical.byContradiction (fun t => c310 h t h5 h3 h8 h6 _x20)
  have h10 : p 0 0 := Classical.byContradiction (fun t => c205 h t h4 h3 h8 h6 _x20)
  exact c10 h h10 _x5 h9
theorem c425 (_x8 : ¬ p 1 1) (_x11 : p 1 4) (_x16 : ¬ p 2 3) (_x15 : ¬ p 2 2) (_x13 : ¬ p 2 0) (_x18 : ¬ p 2 5) (_x21 : ¬ p 3 2) (_x20 : ¬ p 3 1) (_x19 : ¬ p 3 0) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c422 h t _x8 _x15 _x13 _x18 _x20 _x19)
  have h1 : ¬ p 0 5 := fun t => c402 h t _x8 _x11 _x16 _x15 _x18 _x21 _x20 _x19
  have h2 : ¬ p 1 0 := fun t => c30 h t _x11 h0
  exact c301 h h1 _x18 _x13 h2 _x8 _x20
theorem c426 (_x11 : p 1 4) (_x19 : ¬ p 3 0) (_x16 : ¬ p 2 3) (_x15 : ¬ p 2 2) (_x13 : ¬ p 2 0) (_x18 : ¬ p 2 5) (_x21 : ¬ p 3 2) (_x20 : ¬ p 3 1) : False := by
  have h0 : p 1 1 := Classical.byContradiction (fun t => c425 h t _x11 _x16 _x15 _x13 _x18 _x21 _x20 _x19)
  have h1 : ¬ p 1 0 := fun t => c23 h t h0 _x11
  have h2 : ¬ p 1 5 := fun t => c36 h h0 _x11 t
  have h3 : p 0 0 := Classical.byContradiction (fun t => c98 h t h1 h2 _x18 _x15 _x21)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c277 h t _x16 _x18 h2 h1 _x19)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c182 h t h2 h1 _x13 _x15 _x21)
  exact c9 h h3 h4 h5
theorem c427 (_x19 : ¬ p 3 0) (_x20 : ¬ p 3 1) (_x22 : ¬ p 3 3) (_x21 : ¬ p 3 2) : False := by
  have h0 : ¬ p 2 5 := fun t => c356 h t _x19 _x22 _x21 _x20
  have h1 : p 2 4 := Classical.byContradiction (fun t => c392 h t _x22 _x21 _x20 _x19)
  have h2 : ¬ p 2 0 := fun t => c403 h t _x22 _x21 _x20 _x19
  have h3 : p 2 1 := Classical.byContradiction (fun t => c418 h t _x22 _x21 _x20 _x19)
  have h4 : ¬ p 2 2 := fun t => c52 h h3 t h1
  have h5 : ¬ p 2 3 := fun t => c54 h h3 t h1
  have h6 : ¬ p 0 4 := fun t => c424 h t _x22 _x21 _x20 _x19
  have h7 : p 1 4 := Classical.byContradiction (fun t => c339 h h6 t h2 h4 h5 _x21 _x19)
  exact c426 h h7 _x19 h5 h4 h2 h0 _x21 _x20
theorem c428 (_x23 : p 3 4) (_x24 : p 3 5) : False := by
  have h0 : ¬ p 3 0 := fun t => c70 h t _x23 _x24
  have h1 : ¬ p 3 1 := fun t => c76 h t _x23 _x24
  have h2 : ¬ p 3 2 := fun t => c79 h t _x23 _x24
  have h3 : ¬ p 3 3 := fun t => c80 h t _x23 _x24
  exact c427 h h0 h1 h3 h2
theorem c429 (_x12 : ¬ p 1 5) (_x5 : p 0 4) (_x11 : ¬ p 1 4) (_x16 : ¬ p 2 3) (_x15 : ¬ p 2 2) (_x18 : ¬ p 2 5) (_x23 : ¬ p 3 4) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c260 h t _x15 _x18 _x12 _x11 _x23)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c280 h t _x16 _x18 _x12 _x11 _x23)
  exact c17 h h0 h1 _x5
theorem c430 (_x8 : p 1 1) (_x12 : p 1 5) (_x5 : p 0 4) (_x11 : ¬ p 1 4) (_x16 : ¬ p 2 3) (_x13 : ¬ p 2 0) (_x19 : ¬ p 3 0) (_x23 : ¬ p 3 4) : False := by
  have h0 : ¬ p 1 3 := fun t => c35 h _x8 t _x12
  have h1 : ¬ p 1 2 := fun t => c33 h _x8 t _x12
  have h2 : p 0 0 := Classical.byContradiction (fun t => c211 h t _x13 _x16 h0 _x11 _x23)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c129 h t h1 h0 _x16 _x13 _x19)
  exact c6 h h2 h3 _x5
theorem c431 (_x16 : ¬ p 2 3) (_x15 : ¬ p 2 2) (_x18 : ¬ p 2 5) (_x13 : ¬ p 2 0) (_x19 : ¬ p 3 0) (_x21 : ¬ p 3 2) (_x20 : ¬ p 3 1) (_x23 : ¬ p 3 4) : False := by
  have h0 : ¬ p 1 4 := fun t => c426 h t _x19 _x16 _x15 _x13 _x18 _x21 _x20
  have h1 : p 0 4 := Classical.byContradiction (fun t => c339 h t h0 _x13 _x15 _x16 _x21 _x19)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c429 h t h1 h0 _x16 _x15 _x18 _x23)
  have h3 : ¬ p 1 1 := fun t => c430 h t h2 h1 h0 _x16 _x13 _x19 _x23
  have h4 : ¬ p 1 2 := fun t => c423 h t h2 h3 _x16 _x15 _x18 _x21 _x20 _x19
  have h5 : p 0 0 := Classical.byContradiction (fun t => c207 h t _x13 _x15 h4 h0 _x23)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c105 h t h3 h4 _x15 _x13 _x19)
  exact c3 h h5 h6 h1
theorem c432 (_x8 : ¬ p 1 1) (_x5 : p 0 4) (_x11 : ¬ p 1 4) (_x16 : p 2 3) (_x15 : ¬ p 2 2) (_x18 : ¬ p 2 5) (_x13 : ¬ p 2 0) (_x19 : ¬ p 3 0) (_x20 : ¬ p 3 1) (_x23 : ¬ p 3 4) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c365 h _x8 _x11 _x13 t _x18 _x20 _x19)
  have h1 : ¬ p 2 1 := fun t => c54 h t _x16 h0
  have h2 : p 0 2 := Classical.byContradiction (fun t => c247 h t _x15 h1 _x8 _x11 _x23)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c308 h t _x18 h1 _x8 _x11 _x23)
  exact c19 h h2 _x5 h3
theorem c433 (_x12 : p 1 5) (_x8 : p 1 1) (_x5 : p 0 4) (_x11 : ¬ p 1 4) (_x15 : ¬ p 2 2) (_x13 : ¬ p 2 0) (_x21 : ¬ p 3 2) (_x23 : ¬ p 3 4) : False := by
  have h0 : ¬ p 1 3 := fun t => c35 h _x8 t _x12
  have h1 : ¬ p 1 0 := fun t => c24 h t _x8 _x12
  have h2 : p 0 3 := Classical.byContradiction (fun t => c142 h t h0 h1 _x13 _x15 _x21)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c243 h t _x15 _x13 h1 _x11 _x23)
  exact c17 h h3 h2 _x5
theorem c434 (_x5 : p 0 4) (_x11 : ¬ p 1 4) (_x15 : ¬ p 2 2) (_x18 : ¬ p 2 5) (_x13 : ¬ p 2 0) (_x19 : ¬ p 3 0) (_x21 : ¬ p 3 2) (_x20 : ¬ p 3 1) (_x23 : ¬ p 3 4) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c431 h t _x15 _x18 _x13 _x19 _x21 _x20 _x23)
  have h1 : p 1 1 := Classical.byContradiction (fun t => c432 h t _x5 _x11 h0 _x15 _x18 _x13 _x19 _x20 _x23)
  have h2 : ¬ p 1 5 := fun t => c433 h t h1 _x5 _x11 _x15 _x13 _x21 _x23
  have h3 : p 0 2 := Classical.byContradiction (fun t => c260 h t _x15 _x18 h2 _x11 _x23)
  have h4 : p 0 0 := Classical.byContradiction (fun t => c220 h t _x13 _x18 h2 _x11 _x23)
  exact c6 h h4 h3 _x5
theorem c435 (_x11 : ¬ p 1 4) (_x15 : ¬ p 2 2) (_x23 : ¬ p 3 4) (_x18 : ¬ p 2 5) (_x13 : ¬ p 2 0) (_x19 : ¬ p 3 0) (_x21 : ¬ p 3 2) (_x20 : ¬ p 3 1) : False := by
  have h0 : ¬ p 0 4 := fun t => c434 h t _x11 _x15 _x18 _x13 _x19 _x21 _x20 _x23
  have h1 : p 1 5 := Classical.byContradiction (fun t => c177 h h0 _x11 t _x18 _x13 _x19)
  have h2 : p 1 0 := Classical.byContradiction (fun t => c162 h h0 _x11 t _x13 _x15 _x21)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c169 h h0 _x11 t _x15 _x13 _x19)
  exact c27 h h2 h3 h1
theorem c436 (_x12 : p 1 5) (_x11 : p 1 4) (_x15 : ¬ p 2 2) (_x18 : ¬ p 2 5) (_x13 : ¬ p 2 0) (_x21 : ¬ p 3 2) (_x20 : ¬ p 3 1) : False := by
  have h0 : ¬ p 1 0 := fun t => c30 h t _x11 _x12
  have h1 : ¬ p 1 1 := fun t => c36 h t _x11 _x12
  have h2 : ¬ p 1 2 := fun t => c39 h t _x11 _x12
  have h3 : p 0 1 := Classical.byContradiction (fun t => c101 h t h1 h0 _x13 _x15 _x21)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c301 h t _x18 _x13 h0 h1 _x20)
  have h5 : p 0 0 := Classical.byContradiction (fun t => c205 h t _x13 _x15 h2 h1 _x20)
  exact c4 h h5 h3 h4
theorem c437 (_x15 : ¬ p 2 2) (_x18 : ¬ p 2 5) (_x23 : ¬ p 3 4) (_x20 : ¬ p 3 1) (_x13 : ¬ p 2 0) (_x19 : ¬ p 3 0) (_x21 : ¬ p 3 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c435 h t _x15 _x23 _x18 _x13 _x19 _x21 _x20)
  have h1 : ¬ p 1 5 := fun t => c436 h t h0 _x15 _x18 _x13 _x21 _x20
  have h2 : p 1 1 := Classical.byContradiction (fun t => c422 h h1 t _x15 _x13 _x18 _x20 _x19)
  have h3 : ¬ p 1 0 := fun t => c23 h t h2 h0
  have h4 : ¬ p 1 3 := fun t => c34 h h2 t h0
  have h5 : p 0 0 := Classical.byContradiction (fun t => c98 h t h3 h1 _x18 _x15 _x21)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c182 h t h1 h3 _x13 _x15 _x21)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c142 h t h4 h3 _x13 _x15 _x21)
  exact c9 h h5 h7 h6
theorem c438 (_x8 : p 1 1) (_x7 : ¬ p 1 0) (_x12 : ¬ p 1 5) (_x11 : p 1 4) (_x18 : ¬ p 2 5) (_x13 : ¬ p 2 0) (_x19 : ¬ p 3 0) (_x21 : ¬ p 3 2) : False := by
  have h0 : ¬ p 1 2 := fun t => c32 h _x8 t _x11
  have h1 : ¬ p 1 3 := fun t => c34 h _x8 t _x11
  have h2 : p 0 0 := Classical.byContradiction (fun t => c218 h t _x13 _x18 _x12 h0 _x21)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c302 h t _x18 _x13 _x7 h0 _x21)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c157 h t h1 _x12 _x18 _x13 _x19)
  exact c9 h h2 h4 h3
theorem c439 (_x7 : ¬ p 1 0) (_x12 : ¬ p 1 5) (_x11 : p 1 4) (_x18 : ¬ p 2 5) (_x13 : ¬ p 2 0) (_x19 : ¬ p 3 0) (_x21 : ¬ p 3 2) (_x20 : ¬ p 3 1) : False := by
  have h0 : ¬ p 1 1 := fun t => c438 h t _x7 _x12 _x11 _x18 _x13 _x19 _x21
  have h1 : p 0 1 := Classical.byContradiction (fun t => c117 h t h0 _x12 _x18 _x13 _x19)
  have h2 : p 0 0 := Classical.byContradiction (fun t => c217 h t _x13 _x18 _x12 h0 _x20)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c301 h t _x18 _x13 _x7 h0 _x20)
  exact c4 h h2 h1 h3
theorem c440 (_x12 : ¬ p 1 5) (_x11 : p 1 4) (_x20 : ¬ p 3 1) (_x18 : ¬ p 2 5) (_x13 : ¬ p 2 0) (_x19 : ¬ p 3 0) (_x21 : ¬ p 3 2) : False := by
  have h0 : p 1 0 := Classical.byContradiction (fun t => c439 h t _x12 _x11 _x18 _x13 _x19 _x21 _x20)
  have h1 : ¬ p 1 1 := fun t => c23 h h0 t _x11
  have h2 : ¬ p 1 2 := fun t => c26 h h0 t _x11
  have h3 : p 0 1 := Classical.byContradiction (fun t => c117 h t h1 _x12 _x18 _x13 _x19)
  have h4 : p 0 0 := Classical.byContradiction (fun t => c217 h t _x13 _x18 _x12 h1 _x20)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c137 h t h2 _x12 _x18 _x13 _x19)
  exact c1 h h4 h3 h5
theorem c441 (_x11 : p 1 4) (_x15 : p 2 2) (_x18 : ¬ p 2 5) (_x13 : ¬ p 2 0) (_x19 : ¬ p 3 0) (_x21 : ¬ p 3 2) (_x20 : ¬ p 3 1) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c440 h t _x11 _x20 _x18 _x13 _x19 _x21)
  have h1 : ¬ p 1 0 := fun t => c30 h t _x11 h0
  have h2 : ¬ p 1 1 := fun t => c36 h t _x11 h0
  have h3 : ¬ p 1 2 := fun t => c39 h t _x11 h0
  have h4 : ¬ p 1 3 := fun t => c40 h t _x11 h0
  have h5 : p 0 5 := Classical.byContradiction (fun t => c301 h t _x18 _x13 h1 h2 _x20)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c369 h h3 _x11 _x13 t _x18 _x21 _x20 _x19)
  have h7 : ¬ p 2 1 := fun t => c52 h t _x15 h6
  have h8 : ¬ p 2 3 := fun t => c57 h _x15 t h6
  have h9 : p 0 3 := Classical.byContradiction (fun t => c141 h t h4 h1 _x13 h7 _x20)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c230 h t h7 h8 h4 h3 _x21)
  exact c15 h h10 h9 h5
theorem c442 (_x8 : ¬ p 1 1) (_x7 : ¬ p 1 0) (_x11 : ¬ p 1 4) (_x15 : p 2 2) (_x18 : ¬ p 2 5) (_x13 : ¬ p 2 0) (_x19 : ¬ p 3 0) (_x20 : ¬ p 3 1) (_x23 : ¬ p 3 4) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c365 h _x8 _x11 _x13 t _x18 _x20 _x19)
  have h1 : ¬ p 2 1 := fun t => c52 h t _x15 h0
  have h2 : ¬ p 2 3 := fun t => c57 h _x15 t h0
  have h3 : p 0 3 := Classical.byContradiction (fun t => c267 h t h2 h1 _x8 _x11 _x23)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c223 h t h1 _x13 _x7 _x11 _x23)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c165 h t _x11 _x8 h1 _x13 _x19)
  exact c14 h h4 h3 h5
theorem c443 (_x3 : ¬ p 0 2) (_x9 : ¬ p 1 2) (_x7 : ¬ p 1 0) (_x15 : p 2 2) (_x13 : ¬ p 2 0) (_x20 : ¬ p 3 1) (_x23 : ¬ p 3 4) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c123 h _x3 _x9 _x7 _x13 t _x23)
  have h1 : p 2 1 := Classical.byContradiction (fun t => c121 h _x3 _x9 _x7 _x13 t _x20)
  exact c52 h h1 _x15 h0
theorem c444 (_x7 : ¬ p 1 0) (_x12 : p 1 5) (_x18 : ¬ p 2 5) (_x13 : ¬ p 2 0) (_x19 : ¬ p 3 0) (_x21 : ¬ p 3 2) (_x20 : ¬ p 3 1) (_x23 : ¬ p 3 4) : False := by
  have h0 : p 2 2 := Classical.byContradiction (fun t => c437 h t _x18 _x23 _x20 _x13 _x19 _x21)
  have h1 : ¬ p 1 4 := fun t => c441 h t h0 _x18 _x13 _x19 _x21 _x20
  have h2 : p 0 5 := Classical.byContradiction (fun t => c304 h t _x18 _x13 _x7 h1 _x23)
  have h3 : p 1 1 := Classical.byContradiction (fun t => c442 h t _x7 h1 h0 _x18 _x13 _x19 _x20 _x23)
  have h4 : ¬ p 1 3 := fun t => c35 h h3 t _x12
  have h5 : ¬ p 1 2 := fun t => c33 h h3 t _x12
  have h6 : p 0 2 := Classical.byContradiction (fun t => c443 h t h5 _x7 h0 _x13 _x20 _x23)
  have h7 : ¬ p 0 1 := fun t => c13 h t h6 h2
  have h8 : ¬ p 0 3 := fun t => c18 h h6 t h2
  have h9 : p 2 1 := Classical.byContradiction (fun t => c221 h h7 t _x13 _x7 h5 _x21)
  have h10 : p 2 4 := Classical.byContradiction (fun t => c143 h h8 h4 _x7 _x13 t _x23)
  exact c52 h h9 h0 h10
theorem c445 (_x12 : p 1 5) (_x18 : ¬ p 2 5) (_x13 : ¬ p 2 0) (_x19 : ¬ p 3 0) (_x21 : ¬ p 3 2) (_x20 : ¬ p 3 1) (_x23 : ¬ p 3 4) : False := by
  have h0 : p 2 2 := Classical.byContradiction (fun t => c437 h t _x18 _x23 _x20 _x13 _x19 _x21)
  have h1 : ¬ p 1 4 := fun t => c441 h t h0 _x18 _x13 _x19 _x21 _x20
  have h2 : p 1 0 := Classical.byContradiction (fun t => c444 h t _x12 _x18 _x13 _x19 _x21 _x20 _x23)
  have h3 : ¬ p 1 1 := fun t => c24 h h2 t _x12
  have h4 : ¬ p 1 3 := fun t => c29 h h2 t _x12
  have h5 : p 2 4 := Classical.byContradiction (fun t => c365 h h3 h1 _x13 t _x18 _x20 _x19)
  have h6 : ¬ p 2 1 := fun t => c52 h t h0 h5
  have h7 : ¬ p 2 3 := fun t => c57 h h0 t h5
  have h8 : p 0 3 := Classical.byContradiction (fun t => c267 h t h7 h6 h3 h1 _x23)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c165 h t h1 h3 h6 _x13 _x19)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c231 h t h6 h7 h4 h1 _x23)
  exact c14 h h10 h8 h9
theorem c446 (_x18 : ¬ p 2 5) (_x13 : ¬ p 2 0) (_x23 : ¬ p 3 4) (_x20 : ¬ p 3 1) (_x21 : ¬ p 3 2) (_x19 : ¬ p 3 0) : False := by
  have h0 : p 2 2 := Classical.byContradiction (fun t => c437 h t _x18 _x23 _x20 _x13 _x19 _x21)
  have h1 : ¬ p 1 4 := fun t => c441 h t h0 _x18 _x13 _x19 _x21 _x20
  have h2 : ¬ p 1 5 := fun t => c445 h t _x18 _x13 _x19 _x21 _x20 _x23
  have h3 : p 0 4 := Classical.byContradiction (fun t => c177 h t h1 h2 _x18 _x13 _x19)
  have h4 : p 0 0 := Classical.byContradiction (fun t => c220 h t _x13 _x18 h2 h1 _x23)
  have h5 : ¬ p 0 1 := fun t => c3 h h4 t h3
  have h6 : ¬ p 0 2 := fun t => c6 h h4 t h3
  have h7 : ¬ p 0 5 := fun t => c10 h h4 h3 t
  have h8 : p 1 1 := Classical.byContradiction (fun t => c117 h h5 t h2 _x18 _x13 _x19)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c137 h h6 t h2 _x18 _x13 _x19)
  have h10 : p 1 0 := Classical.byContradiction (fun t => c304 h h7 _x18 _x13 t h1 _x23)
  exact c21 h h10 h8 h9
theorem c450 (_x9 : ¬ p 1 2) (_x11 : ¬ p 1 4) (_x17 : ¬ p 2 4) (_x16 : ¬ p 2 3) (_x14 : ¬ p 2 1) (_x8 : ¬ p 1 1) (_x21 : ¬ p 3 2) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c266 h t _x16 _x14 _x8 _x9 _x21)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c286 h t _x17 _x14 _x8 _x9 _x21)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c234 h t _x14 _x17 _x11 _x9 _x21)
  exact c14 h h2 h0 h1
theorem c451 (_x2 : p 0 1) (_x5 : p 0 4) (_x10 : ¬ p 1 3) (_x12 : ¬ p 1 5) (_x11 : ¬ p 1 4) (_x17 : ¬ p 2 4) (_x16 : ¬ p 2 3) (_x14 : ¬ p 2 1) (_x8 : ¬ p 1 1) (_x13 : ¬ p 2 0) : False := by
  have h0 : ¬ p 0 3 := fun t => c14 h _x2 t _x5
  have h1 : ¬ p 0 5 := fun t => c16 h _x2 _x5 t
  have h2 : p 3 0 := Classical.byContradiction (fun t => c145 h h0 _x10 _x8 _x14 _x13 t)
  have h3 : p 3 1 := Classical.byContradiction (fun t => c274 h h0 _x16 _x17 _x11 _x8 t)
  have h4 : p 3 3 := Classical.byContradiction (fun t => c200 h h1 _x12 _x11 _x17 _x16 t)
  exact c62 h h2 h3 h4
theorem c452 (_x2 : ¬ p 0 1) (_x10 : ¬ p 1 3) (_x11 : ¬ p 1 4) (_x17 : ¬ p 2 4) (_x16 : ¬ p 2 3) (_x14 : ¬ p 2 1) (_x8 : ¬ p 1 1) (_x13 : ¬ p 2 0) : False := by
  have h0 : p 3 0 := Classical.byContradiction (fun t => c109 h _x2 _x8 _x10 _x16 _x13 t)
  have h1 : p 3 3 := Classical.byContradiction (fun t => c235 h _x2 _x14 _x17 _x11 _x10 t)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c111 h _x2 _x8 _x10 _x16 _x17 t)
  exact c68 h h0 h1 h2
theorem c453 (_x2 : p 0 1) (_x10 : ¬ p 1 3) (_x13 : ¬ p 2 0) (_x12 : ¬ p 1 5) (_x11 : ¬ p 1 4) (_x17 : ¬ p 2 4) (_x16 : ¬ p 2 3) (_x14 : ¬ p 2 1) (_x8 : ¬ p 1 1) : False := by
  have h0 : ¬ p 0 4 := fun t => c451 h _x2 t _x10 _x12 _x11 _x17 _x16 _x14 _x8 _x13
  have h1 : p 3 0 := Classical.byContradiction (fun t => c173 h h0 _x11 _x10 _x16 _x13 t)
  have h2 : p 3 3 := Classical.byContradiction (fun t => c287 h h0 _x17 _x14 _x8 _x10 t)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c296 h h0 _x17 _x16 _x10 _x12 t)
  exact c69 h h1 h2 h3
theorem c454 (_x11 : ¬ p 1 4) (_x17 : ¬ p 2 4) (_x16 : ¬ p 2 3) (_x14 : ¬ p 2 1) (_x8 : ¬ p 1 1) (_x7 : p 1 0) (_x13 : ¬ p 2 0) (_x21 : ¬ p 3 2) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c450 h t _x11 _x17 _x16 _x14 _x8 _x21)
  have h1 : ¬ p 1 5 := fun t => c27 h _x7 h0 t
  have h2 : ¬ p 1 3 := fun t => c25 h _x7 h0 t
  have h3 : p 0 1 := Classical.byContradiction (fun t => c452 h t h2 _x11 _x17 _x16 _x14 _x8 _x13)
  exact c453 h h3 h2 _x13 h1 _x11 _x17 _x16 _x14 _x8
theorem c455 (_x17 : ¬ p 2 4) (_x16 : ¬ p 2 3) (_x21 : ¬ p 3 2) (_x14 : ¬ p 2 1) (_x8 : ¬ p 1 1) (_x7 : p 1 0) (_x13 : ¬ p 2 0) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c454 h t _x17 _x16 _x14 _x8 _x7 _x13 _x21)
  have h1 : ¬ p 1 2 := fun t => c26 h _x7 t h0
  have h2 : ¬ p 1 3 := fun t => c28 h _x7 t h0
  have h3 : p 0 3 := Classical.byContradiction (fun t => c266 h t _x16 _x14 _x8 h1 _x21)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c286 h t _x17 _x14 _x8 h1 _x21)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c230 h t _x14 _x16 h2 h1 _x21)
  exact c14 h h5 h3 h4
theorem c456 (_x15 : p 2 2) (_x8 : ¬ p 1 1) (_x7 : p 1 0) (_x18 : p 2 5) (_x13 : ¬ p 2 0) (_x21 : ¬ p 3 2) : False := by
  have h0 : ¬ p 2 1 := fun t => c53 h t _x15 _x18
  have h1 : ¬ p 2 3 := fun t => c58 h _x15 t _x18
  have h2 : ¬ p 2 4 := fun t => c59 h _x15 t _x18
  exact c455 h h2 h1 _x21 h0 _x8 _x7 _x13
theorem c462 (_x2 : ¬ p 0 1) (_x11 : ¬ p 1 4) (_x21 : p 3 2) (_x13 : ¬ p 2 0) (_x17 : ¬ p 2 4) (_x16 : ¬ p 2 3) (_x8 : ¬ p 1 1) : False := by
  have h0 : p 3 0 := Classical.byContradiction (fun t => c113 h _x2 _x8 _x11 _x17 _x13 t)
  have h1 : p 3 3 := Classical.byContradiction (fun t => c115 h _x2 _x8 _x11 _x17 _x16 t)
  exact c65 h h0 _x21 h1
theorem c463 (_x22 : p 3 3) (_x2 : p 0 1) (_x11 : ¬ p 1 4) (_x21 : p 3 2) (_x13 : ¬ p 2 0) (_x16 : ¬ p 2 3) (_x14 : ¬ p 2 1) (_x8 : ¬ p 1 1) : False := by
  have h0 : ¬ p 3 4 := fun t => c77 h _x21 _x22 t
  have h1 : ¬ p 3 0 := fun t => c65 h t _x21 _x22
  have h2 : p 0 3 := Classical.byContradiction (fun t => c267 h t _x16 _x14 _x8 _x11 h0)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c165 h t _x11 _x8 _x14 _x13 h1)
  exact c14 h _x2 h2 h3
theorem c464 (_x11 : ¬ p 1 4) (_x7 : p 1 0) (_x13 : ¬ p 2 0) (_x17 : ¬ p 2 4) (_x16 : ¬ p 2 3) (_x14 : ¬ p 2 1) (_x8 : ¬ p 1 1) : False := by
  have h0 : p 3 2 := Classical.byContradiction (fun t => c455 h _x17 _x16 t _x14 _x8 _x7 _x13)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c462 h t _x11 h0 _x13 _x17 _x16 _x8)
  have h2 : ¬ p 3 3 := fun t => c463 h t h1 _x11 h0 _x13 _x16 _x14 _x8
  have h3 : p 0 4 := Classical.byContradiction (fun t => c167 h t _x11 _x8 _x14 _x16 h2)
  have h4 : ¬ p 0 2 := fun t => c12 h h1 t h3
  have h5 : ¬ p 0 5 := fun t => c16 h h1 h3 t
  have h6 : p 1 2 := Classical.byContradiction (fun t => c126 h h4 t _x8 _x14 _x16 h2)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c200 h h5 t _x11 _x17 _x16 h2)
  exact c27 h _x7 h6 h7
theorem c465 (_x22 : ¬ p 3 3) (_x2 : p 0 1) (_x10 : ¬ p 1 3) (_x9 : ¬ p 1 2) (_x17 : ¬ p 2 4) (_x16 : ¬ p 2 3) (_x14 : ¬ p 2 1) (_x8 : ¬ p 1 1) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c287 h t _x17 _x14 _x8 _x10 _x22)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c126 h t _x9 _x8 _x14 _x16 _x22)
  exact c12 h _x2 h1 h0
theorem c466 (_x2 : p 0 1) (_x10 : ¬ p 1 3) (_x9 : ¬ p 1 2) (_x12 : ¬ p 1 5) (_x21 : p 3 2) (_x17 : ¬ p 2 4) (_x16 : ¬ p 2 3) (_x14 : ¬ p 2 1) (_x8 : ¬ p 1 1) : False := by
  have h0 : p 3 3 := Classical.byContradiction (fun t => c465 h t _x2 _x10 _x9 _x17 _x16 _x14 _x8)
  have h1 : ¬ p 3 4 := fun t => c77 h _x21 h0 t
  have h2 : ¬ p 3 5 := fun t => c78 h _x21 h0 t
  have h3 : p 0 5 := Classical.byContradiction (fun t => c188 h t _x12 _x8 _x14 _x17 h1)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c288 h t _x17 _x14 _x8 _x12 h2)
  exact c16 h _x2 h4 h3
theorem c467 (_x7 : p 1 0) (_x13 : ¬ p 2 0) (_x16 : ¬ p 2 3) (_x14 : ¬ p 2 1) (_x8 : ¬ p 1 1) (_x17 : ¬ p 2 4) : False := by
  have h0 : p 3 2 := Classical.byContradiction (fun t => c455 h _x17 _x16 t _x14 _x8 _x7 _x13)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c464 h t _x7 _x13 _x17 _x16 _x14 _x8)
  have h2 : ¬ p 1 5 := fun t => c30 h _x7 h1 t
  have h3 : ¬ p 1 2 := fun t => c26 h _x7 t h1
  have h4 : ¬ p 1 3 := fun t => c28 h _x7 t h1
  have h5 : ¬ p 0 1 := fun t => c466 h t h4 h3 h2 h0 _x17 _x16 _x14 _x8
  have h6 : p 3 0 := Classical.byContradiction (fun t => c109 h h5 _x8 h4 _x16 _x13 t)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c111 h h5 _x8 h4 _x16 _x17 t)
  exact c66 h h6 h0 h7
theorem c468 (_x10 : ¬ p 1 3) (_x9 : ¬ p 1 2) (_x2 : ¬ p 0 1) (_x7 : ¬ p 1 0) (_x17 : ¬ p 2 4) (_x16 : ¬ p 2 3) (_x14 : ¬ p 2 1) (_x8 : ¬ p 1 1) : False := by
  have h0 : p 3 2 := Classical.byContradiction (fun t => c230 h _x2 _x14 _x16 _x10 _x9 t)
  have h1 : p 3 0 := Classical.byContradiction (fun t => c229 h _x2 _x14 _x16 _x10 _x7 t)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c111 h _x2 _x8 _x10 _x16 _x17 t)
  exact c66 h h1 h0 h2
theorem c470 (_x23 : ¬ p 3 4) (_x12 : ¬ p 1 5) (_x9 : ¬ p 1 2) (_x2 : ¬ p 0 1) (_x7 : ¬ p 1 0) (_x17 : ¬ p 2 4) (_x8 : ¬ p 1 1) : False := by
  have h0 : p 2 0 := Classical.byContradiction (fun t => c103 h _x2 _x8 _x7 t _x17 _x23)
  have h1 : p 2 2 := Classical.byContradiction (fun t => c107 h _x2 _x8 _x9 t _x17 _x23)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c120 h _x2 _x8 _x12 t _x17 _x23)
  exact c47 h h0 h1 h2
theorem c473 (_x5 : p 0 4) (_x12 : ¬ p 1 5) (_x8 : ¬ p 1 1) (_x24 : ¬ p 3 5) (_x2 : p 0 1) (_x14 : ¬ p 2 1) : False := by
  have h0 : ¬ p 0 2 := fun t => c12 h _x2 t _x5
  have h1 : ¬ p 0 3 := fun t => c14 h _x2 t _x5
  have h2 : ¬ p 0 0 := fun t => c3 h t _x2 _x5
  have h3 : p 2 2 := Classical.byContradiction (fun t => c248 h h0 t _x14 _x8 _x12 _x24)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c268 h h1 t _x14 _x8 _x12 _x24)
  have h5 : p 2 0 := Classical.byContradiction (fun t => c204 h h2 t _x14 _x8 _x12 _x24)
  exact c45 h h5 h3 h4
theorem c474 (_x16 : p 2 3) (_x12 : ¬ p 1 5) (_x8 : ¬ p 1 1) (_x24 : ¬ p 3 5) (_x2 : p 0 1) (_x14 : ¬ p 2 1) : False := by
  have h0 : ¬ p 0 4 := fun t => c473 h t _x12 _x8 _x24 _x2 _x14
  have h1 : p 2 4 := Classical.byContradiction (fun t => c288 h h0 t _x14 _x8 _x12 _x24)
  have h2 : ¬ p 2 0 := fun t => c48 h t _x16 h1
  have h3 : ¬ p 2 2 := fun t => c57 h t _x16 h1
  have h4 : p 0 0 := Classical.byContradiction (fun t => c204 h t h2 _x14 _x8 _x12 _x24)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c248 h t h3 _x14 _x8 _x12 _x24)
  exact c1 h h4 _x2 h5
theorem c479 (_x5 : p 0 4) (_x15 : ¬ p 2 2) (_x13 : ¬ p 2 0) (_x8 : p 1 1) (_x12 : ¬ p 1 5) (_x24 : ¬ p 3 5) (_x2 : p 0 1) : False := by
  have h0 : ¬ p 0 2 := fun t => c12 h _x2 t _x5
  have h1 : ¬ p 0 0 := fun t => c3 h t _x2 _x5
  have h2 : p 1 0 := Classical.byContradiction (fun t => c244 h h0 _x15 _x13 t _x12 _x24)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c208 h h1 _x13 _x15 t _x12 _x24)
  exact c21 h h2 _x8 h3
theorem c480 (_x17 : p 2 4) (_x16 : p 2 3) (_x8 : p 1 1) (_x12 : ¬ p 1 5) (_x11 : ¬ p 1 4) (_x24 : ¬ p 3 5) (_x2 : p 0 1) : False := by
  have h0 : ¬ p 2 0 := fun t => c48 h t _x16 _x17
  have h1 : ¬ p 2 2 := fun t => c57 h t _x16 _x17
  have h2 : ¬ p 2 5 := fun t => c60 h _x16 _x17 t
  have h3 : ¬ p 0 4 := fun t => c479 h t h1 h0 _x8 _x12 _x24 _x2
  have h4 : p 1 0 := Classical.byContradiction (fun t => c164 h h3 _x11 t h0 h2 _x24)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c172 h h3 _x11 t h1 h2 _x24)
  exact c21 h h4 _x8 h5
theorem c481 (_x9 : p 1 2) (_x5 : ¬ p 0 4) (_x4 : ¬ p 0 3) (_x17 : ¬ p 2 4) (_x16 : p 2 3) (_x8 : p 1 1) (_x12 : ¬ p 1 5) (_x11 : ¬ p 1 4) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 1 0 := fun t => c21 h t _x8 _x9
  have h1 : ¬ p 1 3 := fun t => c31 h _x8 _x9 t
  have h2 : p 2 0 := Classical.byContradiction (fun t => c284 h _x5 _x17 t h0 _x12 _x24)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c156 h _x4 h1 _x11 _x17 t _x24)
  exact c49 h h2 _x16 h3
theorem c482 (_x5 : ¬ p 0 4) (_x4 : ¬ p 0 3) (_x24 : ¬ p 3 5) (_x17 : ¬ p 2 4) (_x16 : p 2 3) (_x8 : p 1 1) (_x12 : ¬ p 1 5) (_x11 : ¬ p 1 4) : False := by
  have h0 : ¬ p 1 2 := fun t => c481 h t _x5 _x4 _x17 _x16 _x8 _x12 _x11 _x24
  have h1 : p 2 2 := Classical.byContradiction (fun t => c292 h _x5 _x17 t h0 _x12 _x24)
  have h2 : ¬ p 2 0 := fun t => c45 h t h1 _x16
  have h3 : ¬ p 2 5 := fun t => c58 h h1 _x16 t
  have h4 : p 1 0 := Classical.byContradiction (fun t => c284 h _x5 _x17 h2 t _x12 _x24)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c156 h _x4 t _x11 _x17 h3 _x24)
  exact c22 h h4 _x8 h5
theorem c483 (_x5 : p 0 4) (_x17 : ¬ p 2 4) (_x16 : p 2 3) (_x12 : ¬ p 1 5) (_x11 : ¬ p 1 4) (_x24 : ¬ p 3 5) (_x2 : p 0 1) : False := by
  have h0 : ¬ p 0 2 := fun t => c12 h _x2 t _x5
  have h1 : ¬ p 0 0 := fun t => c3 h t _x2 _x5
  have h2 : p 2 2 := Classical.byContradiction (fun t => c256 h h0 t _x17 _x11 _x12 _x24)
  have h3 : p 2 0 := Classical.byContradiction (fun t => c216 h h1 t _x17 _x11 _x12 _x24)
  exact c45 h h3 h2 _x16
theorem c484 (_x16 : p 2 3) (_x8 : p 1 1) (_x2 : p 0 1) (_x12 : ¬ p 1 5) (_x11 : ¬ p 1 4) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c480 h t _x16 _x8 _x12 _x11 _x24 _x2
  have h1 : ¬ p 0 4 := fun t => c483 h t h0 _x16 _x12 _x11 _x24 _x2
  have h2 : p 0 3 := Classical.byContradiction (fun t => c482 h h1 t _x24 h0 _x16 _x8 _x12 _x11)
  have h3 : ¬ p 0 0 := fun t => c2 h t _x2 h2
  have h4 : ¬ p 0 2 := fun t => c11 h _x2 t h2
  have h5 : p 2 0 := Classical.byContradiction (fun t => c216 h h3 t h0 _x11 _x12 _x24)
  have h6 : p 2 2 := Classical.byContradiction (fun t => c256 h h4 t h0 _x11 _x12 _x24)
  exact c45 h h5 h6 _x16
theorem c485 (_x5 : ¬ p 0 4) (_x17 : ¬ p 2 4) (_x16 : ¬ p 2 3) (_x8 : p 1 1) (_x12 : ¬ p 1 5) (_x24 : ¬ p 3 5) (_x2 : p 0 1) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c296 h _x5 _x17 _x16 t _x12 _x24)
  have h1 : ¬ p 1 4 := fun t => c34 h _x8 h0 t
  have h2 : ¬ p 1 2 := fun t => c31 h _x8 t h0
  have h3 : ¬ p 1 0 := fun t => c22 h t _x8 h0
  have h4 : p 0 3 := Classical.byContradiction (fun t => c276 h t _x16 _x17 h1 _x12 _x24)
  have h5 : p 2 2 := Classical.byContradiction (fun t => c292 h _x5 _x17 t h2 _x12 _x24)
  have h6 : p 2 0 := Classical.byContradiction (fun t => c284 h _x5 _x17 t h3 _x12 _x24)
  have h7 : ¬ p 0 0 := fun t => c2 h t _x2 h4
  have h8 : ¬ p 2 5 := fun t => c47 h h6 h5 t
  exact c96 h h7 h3 h1 _x17 h8 _x24
theorem c486 (_x17 : ¬ p 2 4) (_x16 : ¬ p 2 3) (_x2 : p 0 1) (_x8 : p 1 1) (_x12 : ¬ p 1 5) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c485 h t _x17 _x16 _x8 _x12 _x24 _x2)
  have h1 : ¬ p 0 3 := fun t => c14 h _x2 t h0
  have h2 : ¬ p 0 0 := fun t => c3 h t _x2 h0
  have h3 : p 1 4 := Classical.byContradiction (fun t => c276 h h1 _x16 _x17 t _x12 _x24)
  have h4 : ¬ p 1 0 := fun t => c23 h t _x8 h3
  have h5 : ¬ p 1 2 := fun t => c32 h _x8 t h3
  have h6 : ¬ p 1 3 := fun t => c34 h _x8 t h3
  have h7 : p 2 0 := Classical.byContradiction (fun t => c264 h h1 _x16 t h4 _x12 _x24)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c92 h h2 h4 h6 _x16 t _x24)
  have h9 : p 2 2 := Classical.byContradiction (fun t => c272 h h1 _x16 t h5 _x12 _x24)
  exact c47 h h7 h9 h8
theorem c487 (_x15 : ¬ p 2 2) (_x4 : ¬ p 0 3) (_x3 : ¬ p 0 2) (_x16 : ¬ p 2 3) (_x8 : p 1 1) (_x12 : ¬ p 1 5) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c252 h _x3 _x15 _x16 t _x12 _x24)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c272 h _x4 _x16 _x15 t _x12 _x24)
  exact c31 h _x8 h1 h0
theorem c488 (_x5 : p 0 4) (_x16 : ¬ p 2 3) (_x8 : p 1 1) (_x12 : ¬ p 1 5) (_x24 : ¬ p 3 5) (_x2 : p 0 1) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c486 h t _x16 _x2 _x8 _x12 _x24)
  have h1 : ¬ p 0 2 := fun t => c12 h _x2 t _x5
  have h2 : ¬ p 0 3 := fun t => c14 h _x2 t _x5
  have h3 : ¬ p 0 0 := fun t => c3 h t _x2 _x5
  have h4 : p 2 2 := Classical.byContradiction (fun t => c487 h t h2 h1 _x16 _x8 _x12 _x24)
  have h5 : ¬ p 2 0 := fun t => c46 h t h4 h0
  have h6 : p 1 0 := Classical.byContradiction (fun t => c264 h h2 _x16 h5 t _x12 _x24)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c212 h h3 h5 _x16 t _x12 _x24)
  exact c22 h h6 _x8 h7
theorem c489 (_x4 : ¬ p 0 3) (_x13 : ¬ p 2 0) (_x5 : ¬ p 0 4) (_x17 : p 2 4) (_x16 : ¬ p 2 3) (_x8 : p 1 1) (_x12 : ¬ p 1 5) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 1 0 := Classical.byContradiction (fun t => c264 h _x4 _x16 _x13 t _x12 _x24)
  have h1 : ¬ p 1 2 := fun t => c21 h h0 _x8 t
  have h2 : ¬ p 1 3 := fun t => c22 h h0 _x8 t
  have h3 : ¬ p 1 4 := fun t => c23 h h0 _x8 t
  have h4 : p 2 2 := Classical.byContradiction (fun t => c272 h _x4 _x16 t h1 _x12 _x24)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c176 h _x5 h3 h2 _x16 t _x24)
  exact c59 h h4 _x17 h5
theorem c490 (_x13 : ¬ p 2 0) (_x16 : ¬ p 2 3) (_x8 : p 1 1) (_x12 : ¬ p 1 5) (_x24 : ¬ p 3 5) (_x2 : p 0 1) : False := by
  have h0 : ¬ p 0 4 := fun t => c488 h t _x16 _x8 _x12 _x24 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c486 h t _x16 _x2 _x8 _x12 _x24)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c489 h t _x13 h0 h1 _x16 _x8 _x12 _x24)
  have h3 : ¬ p 0 0 := fun t => c2 h t _x2 h2
  have h4 : p 1 3 := Classical.byContradiction (fun t => c212 h h3 _x13 _x16 t _x12 _x24)
  have h5 : ¬ p 1 4 := fun t => c34 h _x8 h4 t
  have h6 : ¬ p 1 2 := fun t => c31 h _x8 t h4
  have h7 : ¬ p 1 0 := fun t => c22 h t _x8 h4
  have h8 : p 2 2 := Classical.byContradiction (fun t => c208 h h3 _x13 t h6 _x12 _x24)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c164 h h0 h5 h7 _x13 t _x24)
  exact c59 h h8 h1 h9
theorem c491 (_x10 : p 1 3) (_x15 : ¬ p 2 2) (_x18 : ¬ p 2 5) (_x5 : ¬ p 0 4) (_x8 : p 1 1) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 1 4 := fun t => c34 h _x8 _x10 t
  have h1 : ¬ p 1 2 := fun t => c31 h _x8 t _x10
  exact c172 h _x5 h0 h1 _x15 _x18 _x24
theorem c492 (_x16 : ¬ p 2 3) (_x8 : p 1 1) (_x2 : p 0 1) (_x24 : ¬ p 3 5) (_x12 : ¬ p 1 5) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c486 h t _x16 _x2 _x8 _x12 _x24)
  have h1 : ¬ p 0 4 := fun t => c488 h t _x16 _x8 _x12 _x24 _x2
  have h2 : p 2 0 := Classical.byContradiction (fun t => c490 h t _x16 _x8 _x12 _x24 _x2)
  have h3 : ¬ p 2 5 := fun t => c50 h h2 h0 t
  have h4 : ¬ p 2 2 := fun t => c46 h h2 t h0
  have h5 : ¬ p 1 3 := fun t => c491 h t h4 h3 h1 _x8 _x24
  have h6 : p 1 4 := Classical.byContradiction (fun t => c176 h h1 t h5 _x16 h3 _x24)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c252 h t h4 _x16 h5 _x12 _x24)
  have h8 : ¬ p 1 0 := fun t => c23 h t _x8 h6
  have h9 : ¬ p 0 0 := fun t => c1 h t _x2 h7
  exact c92 h h9 h8 h5 _x16 h3 _x24
theorem c493 (_x17 : p 2 4) (_x8 : p 1 1) (_x12 : ¬ p 1 5) (_x24 : ¬ p 3 5) (_x2 : p 0 1) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c492 h t _x8 _x2 _x24 _x12)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c484 h h0 _x8 _x2 _x12 t _x24)
  have h2 : ¬ p 1 3 := fun t => c34 h _x8 t h1
  have h3 : ¬ p 1 2 := fun t => c32 h _x8 t h1
  have h4 : ¬ p 1 0 := fun t => c23 h t _x8 h1
  have h5 : ¬ p 2 0 := fun t => c48 h t h0 _x17
  have h6 : ¬ p 2 2 := fun t => c57 h t h0 _x17
  have h7 : ¬ p 2 5 := fun t => c60 h h0 _x17 t
  have h8 : p 0 3 := Classical.byContradiction (fun t => c144 h t h2 h4 h5 h7 _x24)
  have h9 : p 0 0 := Classical.byContradiction (fun t => c208 h t h5 h6 h3 _x12 _x24)
  exact c2 h h9 _x2 h8
theorem c494 (_x13 : ¬ p 2 0) (_x8 : p 1 1) (_x12 : ¬ p 1 5) (_x24 : ¬ p 3 5) (_x2 : p 0 1) : False := by
  have h0 : ¬ p 2 4 := fun t => c493 h t _x8 _x12 _x24 _x2
  have h1 : p 2 3 := Classical.byContradiction (fun t => c492 h t _x8 _x2 _x24 _x12)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c484 h h1 _x8 _x2 _x12 t _x24)
  have h3 : ¬ p 1 2 := fun t => c32 h _x8 t h2
  have h4 : ¬ p 1 0 := fun t => c23 h t _x8 h2
  have h5 : p 0 4 := Classical.byContradiction (fun t => c284 h t h0 _x13 h4 _x12 _x24)
  have h6 : ¬ p 0 2 := fun t => c12 h _x2 t h5
  have h7 : p 2 2 := Classical.byContradiction (fun t => c479 h h5 t _x13 _x8 _x12 _x24 _x2)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c124 h h6 h3 h4 _x13 t _x24)
  exact c58 h h7 h1 h8
theorem c495 (_x16 : p 2 3) (_x8 : p 1 1) (_x2 : p 0 1) (_x12 : ¬ p 1 5) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c484 h _x16 _x8 _x2 _x12 t _x24)
  have h1 : ¬ p 1 2 := fun t => c32 h _x8 t h0
  have h2 : ¬ p 1 3 := fun t => c34 h _x8 t h0
  have h3 : ¬ p 2 4 := fun t => c493 h t _x8 _x12 _x24 _x2
  have h4 : p 2 0 := Classical.byContradiction (fun t => c494 h t _x8 _x12 _x24 _x2)
  have h5 : ¬ p 2 5 := fun t => c49 h h4 _x16 t
  have h6 : ¬ p 2 2 := fun t => c45 h h4 t _x16
  have h7 : p 0 4 := Classical.byContradiction (fun t => c292 h t h3 h6 h1 _x12 _x24)
  have h8 : p 0 3 := Classical.byContradiction (fun t => c152 h t h2 h1 h6 h5 _x24)
  exact c14 h _x2 h8 h7
theorem c496 (_x8 : p 1 1) (_x12 : ¬ p 1 5) (_x2 : p 0 1) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c492 h t _x8 _x2 _x24 _x12)
  exact c495 h h0 _x8 _x2 _x12 _x24
theorem c497 (_x9 : ¬ p 1 2) (_x16 : p 2 3) (_x12 : ¬ p 1 5) (_x24 : ¬ p 3 5) (_x2 : p 0 1) : False := by
  have h0 : ¬ p 1 1 := fun t => c496 h t _x12 _x2 _x24
  have h1 : p 2 1 := Classical.byContradiction (fun t => c474 h _x16 _x12 h0 _x24 _x2 t)
  have h2 : ¬ p 2 2 := fun t => c51 h h1 t _x16
  have h3 : ¬ p 2 4 := fun t => c54 h h1 _x16 t
  have h4 : ¬ p 2 0 := fun t => c42 h t h1 _x16
  have h5 : p 0 4 := Classical.byContradiction (fun t => c292 h t h3 h2 _x9 _x12 _x24)
  have h6 : p 0 0 := Classical.byContradiction (fun t => c208 h t h4 h2 _x9 _x12 _x24)
  exact c3 h h6 _x2 h5
theorem c498 (_x5 : p 0 4) (_x16 : p 2 3) (_x12 : ¬ p 1 5) (_x24 : ¬ p 3 5) (_x2 : p 0 1) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c497 h t _x16 _x12 _x24 _x2)
  have h1 : ¬ p 1 1 := fun t => c496 h t _x12 _x2 _x24
  have h2 : p 2 1 := Classical.byContradiction (fun t => c474 h _x16 _x12 h1 _x24 _x2 t)
  have h3 : ¬ p 2 2 := fun t => c51 h h2 t _x16
  have h4 : ¬ p 2 4 := fun t => c54 h h2 _x16 t
  have h5 : ¬ p 2 0 := fun t => c42 h t h2 _x16
  have h6 : ¬ p 0 2 := fun t => c12 h _x2 t _x5
  have h7 : p 1 4 := Classical.byContradiction (fun t => c483 h _x5 h4 _x16 _x12 t _x24 _x2)
  have h8 : p 1 0 := Classical.byContradiction (fun t => c244 h h6 h3 h5 t _x12 _x24)
  exact c26 h h8 h0 h7
theorem c499 (_x16 : p 2 3) (_x12 : ¬ p 1 5) (_x23 : p 3 4) (_x2 : p 0 1) : False := by
  have h0 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h1 : ¬ p 1 1 := fun t => c496 h t _x12 _x2 h0
  have h2 : p 2 1 := Classical.byContradiction (fun t => c474 h _x16 _x12 h1 h0 _x2 t)
  have h3 : ¬ p 2 0 := fun t => c42 h t h2 _x16
  have h4 : ¬ p 2 4 := fun t => c54 h h2 _x16 t
  have h5 : ¬ p 2 5 := fun t => c55 h h2 _x16 t
  have h6 : p 1 2 := Classical.byContradiction (fun t => c497 h t _x16 _x12 h0 _x2)
  have h7 : ¬ p 0 4 := fun t => c498 h t _x16 _x12 h0 _x2
  have h8 : p 1 0 := Classical.byContradiction (fun t => c284 h h7 h4 h3 t _x12 h0)
  have h9 : p 3 1 := Classical.byContradiction (fun t => c298 h h7 h4 h5 _x12 h1 t)
  have h10 : ¬ p 1 3 := fun t => c25 h h8 h6 t
  have h11 : ¬ p 3 3 := fun t => c74 h h9 t _x23
  exact c300 h h7 h4 h5 _x12 h10 h11
theorem c502 (_x5 : p 0 4) (_x13 : ¬ p 2 0) (_x17 : ¬ p 2 4) (_x16 : ¬ p 2 3) (_x12 : ¬ p 1 5) (_x24 : ¬ p 3 5) (_x2 : p 0 1) : False := by
  have h0 : ¬ p 0 3 := fun t => c14 h _x2 t _x5
  have h1 : ¬ p 0 0 := fun t => c3 h t _x2 _x5
  have h2 : p 1 4 := Classical.byContradiction (fun t => c276 h h0 _x16 _x17 t _x12 _x24)
  have h3 : p 1 0 := Classical.byContradiction (fun t => c264 h h0 _x16 _x13 t _x12 _x24)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c212 h h1 _x13 _x16 t _x12 _x24)
  exact c28 h h3 h4 h2
theorem c503 (_x13 : ¬ p 2 0) (_x17 : ¬ p 2 4) (_x2 : p 0 1) (_x16 : ¬ p 2 3) (_x12 : ¬ p 1 5) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 0 4 := fun t => c502 h t _x13 _x17 _x16 _x12 _x24 _x2
  have h1 : p 1 3 := Classical.byContradiction (fun t => c296 h h0 _x17 _x16 t _x12 _x24)
  have h2 : p 1 0 := Classical.byContradiction (fun t => c284 h h0 _x17 _x13 t _x12 _x24)
  have h3 : ¬ p 1 4 := fun t => c28 h h2 h1 t
  have h4 : p 0 3 := Classical.byContradiction (fun t => c276 h t _x16 _x17 h3 _x12 _x24)
  have h5 : p 0 0 := Classical.byContradiction (fun t => c216 h t _x13 _x17 h3 _x12 _x24)
  exact c2 h h5 _x2 h4
theorem c504 (_x5 : ¬ p 0 4) (_x13 : p 2 0) (_x17 : ¬ p 2 4) (_x16 : ¬ p 2 3) (_x8 : ¬ p 1 1) (_x12 : ¬ p 1 5) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h1 : p 2 1 := Classical.byContradiction (fun t => c288 h _x5 _x17 t _x8 _x12 h0)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c296 h _x5 _x17 _x16 t _x12 h0)
  have h3 : ¬ p 2 5 := fun t => c44 h _x13 h1 t
  have h4 : ¬ p 2 2 := fun t => c41 h _x13 h1 t
  have h5 : p 3 1 := Classical.byContradiction (fun t => c298 h _x5 _x17 h3 _x12 _x8 t)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c292 h _x5 _x17 h4 t _x12 h0)
  have h7 : ¬ p 3 2 := fun t => c72 h h5 t _x23
  have h8 : ¬ p 3 0 := fun t => c63 h t h5 _x23
  have h9 : ¬ p 1 4 := fun t => c37 h h6 h2 t
  have h10 : ¬ p 1 0 := fun t => c25 h t h6 h2
  exact c340 h h10 h9 h4 _x16 _x17 h7 h8
theorem c505 (_x17 : ¬ p 2 4) (_x12 : ¬ p 1 5) (_x23 : p 3 4) (_x2 : p 0 1) : False := by
  have h0 : ¬ p 2 3 := fun t => c499 h t _x12 _x23 _x2
  have h1 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h2 : ¬ p 1 1 := fun t => c496 h t _x12 _x2 h1
  have h3 : p 2 0 := Classical.byContradiction (fun t => c503 h t _x17 _x2 h0 _x12 h1)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c504 h t h3 _x17 h0 h2 _x12 _x23)
  have h5 : ¬ p 0 2 := fun t => c12 h _x2 t h4
  have h6 : ¬ p 0 3 := fun t => c14 h _x2 t h4
  have h7 : p 2 1 := Classical.byContradiction (fun t => c473 h h4 _x12 h2 h1 _x2 t)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c276 h h6 h0 _x17 t _x12 h1)
  have h9 : ¬ p 2 2 := fun t => c41 h h3 h7 t
  have h10 : p 1 3 := Classical.byContradiction (fun t => c252 h h5 h9 h0 t _x12 h1)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c272 h h6 h0 h9 t _x12 h1)
  exact c37 h h11 h10 h8
theorem c506 (_x13 : p 2 0) (_x17 : p 2 4) (_x16 : ¬ p 2 3) (_x12 : ¬ p 1 5) (_x24 : ¬ p 3 5) (_x2 : p 0 1) : False := by
  have h0 : ¬ p 1 1 := fun t => c496 h t _x12 _x2 _x24
  have h1 : ¬ p 2 1 := fun t => c43 h _x13 t _x17
  have h2 : ¬ p 2 2 := fun t => c46 h _x13 t _x17
  have h3 : p 0 3 := Classical.byContradiction (fun t => c268 h t _x16 h1 h0 _x12 _x24)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c248 h t h2 h1 h0 _x12 _x24)
  exact c11 h _x2 h4 h3
theorem c507 (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) (_x16 : ¬ p 2 3) (_x12 : ¬ p 1 5) (_x24 : ¬ p 3 5) (_x2 : p 0 1) : False := by
  have h0 : ¬ p 1 1 := fun t => c496 h t _x12 _x2 _x24
  have h1 : p 0 3 := Classical.byContradiction (fun t => c268 h t _x16 _x14 h0 _x12 _x24)
  have h2 : p 0 0 := Classical.byContradiction (fun t => c204 h t _x13 _x14 h0 _x12 _x24)
  exact c2 h h2 _x2 h1
theorem c508 (_x4 : p 0 3) (_x15 : ¬ p 2 2) (_x13 : ¬ p 2 0) (_x16 : ¬ p 2 3) (_x12 : ¬ p 1 5) (_x24 : ¬ p 3 5) (_x2 : p 0 1) : False := by
  have h0 : ¬ p 0 0 := fun t => c2 h t _x2 _x4
  have h1 : ¬ p 0 2 := fun t => c11 h _x2 t _x4
  have h2 : p 1 3 := Classical.byContradiction (fun t => c212 h h0 _x13 _x16 t _x12 _x24)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c208 h h0 _x13 _x15 t _x12 _x24)
  have h4 : p 1 0 := Classical.byContradiction (fun t => c244 h h1 _x15 _x13 t _x12 _x24)
  exact c25 h h4 h3 h2
theorem c509 (_x12 : ¬ p 1 5) (_x23 : p 3 4) (_x2 : p 0 1) : False := by
  have h0 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h1 : ¬ p 1 1 := fun t => c496 h t _x12 _x2 h0
  have h2 : ¬ p 2 3 := fun t => c499 h t _x12 _x23 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c505 h t _x12 _x23 _x2)
  have h4 : ¬ p 2 0 := fun t => c506 h t h3 h2 _x12 h0 _x2
  have h5 : p 2 1 := Classical.byContradiction (fun t => c507 h t h4 h2 _x12 h0 _x2)
  have h6 : ¬ p 2 5 := fun t => c56 h h5 h3 t
  have h7 : ¬ p 2 2 := fun t => c52 h h5 t h3
  have h8 : ¬ p 0 3 := fun t => c508 h t h7 h4 h2 _x12 h0 _x2
  have h9 : p 1 0 := Classical.byContradiction (fun t => c264 h h8 h2 h4 t _x12 h0)
  have h10 : p 3 1 := Classical.byContradiction (fun t => c278 h h8 h2 h6 _x12 h1 t)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c272 h h8 h2 h7 t _x12 h0)
  have h12 : ¬ p 3 2 := fun t => c72 h h10 t _x23
  have h13 : ¬ p 1 3 := fun t => c25 h h9 h11 t
  exact c159 h h8 h13 _x12 h6 h7 h12
theorem c510 (_x10 : ¬ p 1 3) (_x4 : ¬ p 0 3) (_x15 : ¬ p 2 2) (_x18 : ¬ p 2 5) (_x13 : ¬ p 2 0) (_x12 : p 1 5) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 1 0 := Classical.byContradiction (fun t => c144 h _x4 _x10 t _x13 _x18 _x24)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c152 h _x4 _x10 t _x15 _x18 _x24)
  exact c27 h h0 h1 _x12
theorem c511 (_x10 : p 1 3) (_x15 : ¬ p 2 2) (_x18 : ¬ p 2 5) (_x13 : ¬ p 2 0) (_x23 : p 3 4) (_x2 : p 0 1) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c509 h t _x23 _x2)
  have h1 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h2 : ¬ p 1 4 := fun t => c40 h _x10 t h0
  have h3 : ¬ p 1 2 := fun t => c38 h t _x10 h0
  have h4 : ¬ p 1 0 := fun t => c29 h t _x10 h0
  have h5 : p 0 4 := Classical.byContradiction (fun t => c172 h t h2 h3 _x15 _x18 h1)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c124 h t h3 h4 _x13 _x18 h1)
  exact c12 h _x2 h6 h5
theorem c512 (_x14 : p 2 1) (_x13 : ¬ p 2 0) (_x17 : p 2 4) (_x16 : ¬ p 2 3) (_x23 : p 3 4) (_x2 : p 0 1) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c509 h t _x23 _x2)
  have h1 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h2 : ¬ p 2 5 := fun t => c56 h _x14 _x17 t
  have h3 : ¬ p 2 2 := fun t => c52 h _x14 t _x17
  have h4 : ¬ p 1 3 := fun t => c511 h t h3 h2 _x13 _x23 _x2
  have h5 : p 0 3 := Classical.byContradiction (fun t => c510 h h4 t h3 h2 _x13 h0 h1)
  have h6 : ¬ p 0 4 := fun t => c14 h _x2 h5 t
  have h7 : ¬ p 0 0 := fun t => c2 h t _x2 h5
  have h8 : p 1 4 := Classical.byContradiction (fun t => c176 h h6 t h4 _x16 h2 h1)
  have h9 : p 1 0 := Classical.byContradiction (fun t => c92 h h7 t h4 _x16 h2 h1)
  exact c30 h h9 h8 h0
theorem c513 (_x7 : p 1 0) (_x3 : ¬ p 0 2) (_x1 : ¬ p 0 0) (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) (_x12 : p 1 5) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 1 2 := fun t => c27 h _x7 t _x12
  have h1 : ¬ p 1 1 := fun t => c24 h _x7 t _x12
  have h2 : p 3 0 := Classical.byContradiction (fun t => c125 h _x3 h0 h1 _x14 _x13 t)
  have h3 : p 3 2 := Classical.byContradiction (fun t => c201 h _x1 _x13 _x14 h1 h0 t)
  exact c66 h h2 h3 _x23
theorem c514 (_x22 : p 3 3) (_x15 : ¬ p 2 2) (_x7 : ¬ p 1 0) (_x3 : ¬ p 0 2) (_x1 : ¬ p 0 0) (_x5 : ¬ p 0 4) (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 3 2 := fun t => c77 h t _x22 _x23
  have h1 : ¬ p 3 1 := fun t => c74 h t _x22 _x23
  have h2 : p 1 4 := Classical.byContradiction (fun t => c162 h _x5 t _x7 _x13 _x15 h0)
  have h3 : p 1 1 := Classical.byContradiction (fun t => c81 h _x1 _x7 t _x14 _x15 h0)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c121 h _x3 t _x7 _x13 _x14 h1)
  exact c32 h h3 h4 h2
theorem c515 (_x15 : ¬ p 2 2) (_x4 : p 0 3) (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) (_x17 : p 2 4) (_x23 : p 3 4) (_x2 : p 0 1) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c509 h t _x23 _x2)
  have h1 : ¬ p 0 0 := fun t => c2 h t _x2 _x4
  have h2 : ¬ p 0 2 := fun t => c11 h _x2 t _x4
  have h3 : ¬ p 1 0 := fun t => c513 h t h2 h1 _x14 _x13 h0 _x23
  have h4 : ¬ p 0 4 := fun t => c14 h _x2 _x4 t
  have h5 : ¬ p 3 3 := fun t => c514 h t _x15 h3 h2 h1 h4 _x14 _x13 _x23
  have h6 : p 1 3 := Classical.byContradiction (fun t => c242 h h2 _x15 _x13 h3 t h5)
  have h7 : ¬ p 1 4 := fun t => c40 h h6 t h0
  have h8 : ¬ p 1 1 := fun t => c35 h t h6 h0
  have h9 : p 2 5 := Classical.byContradiction (fun t => c511 h h6 _x15 t _x13 _x23 _x2)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c167 h h4 h7 h8 _x14 t h5)
  exact c60 h h10 _x17 h9
theorem c516 (_x4 : p 0 3) (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) (_x17 : p 2 4) (_x23 : p 3 4) (_x2 : p 0 1) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c509 h t _x23 _x2)
  have h1 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h2 : ¬ p 0 4 := fun t => c14 h _x2 _x4 t
  have h3 : ¬ p 0 0 := fun t => c2 h t _x2 _x4
  have h4 : ¬ p 0 2 := fun t => c11 h _x2 t _x4
  have h5 : ¬ p 1 0 := fun t => c513 h t h4 h3 _x14 _x13 h0 _x23
  have h6 : p 2 2 := Classical.byContradiction (fun t => c515 h t _x4 _x14 _x13 _x17 _x23 _x2)
  have h7 : ¬ p 2 5 := fun t => c59 h h6 _x17 t
  have h8 : p 1 1 := Classical.byContradiction (fun t => c84 h h3 h5 t _x14 h7 h1)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c164 h h2 t h5 _x13 h7 h1)
  exact c36 h h8 h9 h0
theorem c518 (_x16 : ¬ p 2 3) (_x8 : ¬ p 1 1) (_x1 : ¬ p 0 0) (_x7 : ¬ p 1 0) (_x4 : ¬ p 0 3) (_x14 : ¬ p 2 1) (_x23 : p 3 4) : False := by
  have h0 : p 3 0 := Classical.byContradiction (fun t => c265 h _x4 _x16 _x14 _x8 _x7 t)
  have h1 : p 3 3 := Classical.byContradiction (fun t => c82 h _x1 _x7 _x8 _x14 _x16 t)
  exact c68 h h0 h1 _x23
theorem c520 (_x8 : ¬ p 1 1) (_x1 : ¬ p 0 0) (_x7 : ¬ p 1 0) (_x4 : ¬ p 0 3) (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) (_x12 : p 1 5) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h1 : p 2 5 := Classical.byContradiction (fun t => c84 h _x1 _x7 _x8 _x14 t h0)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c518 h t _x8 _x1 _x7 _x4 _x14 _x23)
  have h3 : ¬ p 2 4 := fun t => c60 h h2 t h1
  have h4 : ¬ p 2 2 := fun t => c58 h t h2 h1
  have h5 : p 3 2 := Classical.byContradiction (fun t => c81 h _x1 _x7 _x8 _x14 h4 t)
  have h6 : ¬ p 3 0 := fun t => c66 h t h5 _x23
  have h7 : ¬ p 3 1 := fun t => c72 h t h5 _x23
  have h8 : p 1 3 := Classical.byContradiction (fun t => c145 h _x4 t _x8 _x14 _x13 h6)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c213 h _x1 _x13 h3 t _x8 h7)
  exact c40 h h8 h9 _x12
theorem c521 (_x1 : ¬ p 0 0) (_x7 : ¬ p 1 0) (_x4 : ¬ p 0 3) (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) (_x12 : p 1 5) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h1 : p 1 1 := Classical.byContradiction (fun t => c520 h t _x1 _x7 _x4 _x14 _x13 _x12 _x23)
  have h2 : ¬ p 1 4 := fun t => c36 h h1 t _x12
  have h3 : ¬ p 1 2 := fun t => c33 h h1 t _x12
  have h4 : ¬ p 1 3 := fun t => c35 h h1 t _x12
  have h5 : p 3 1 := Classical.byContradiction (fun t => c141 h _x4 h4 _x7 _x13 _x14 t)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c144 h _x4 h4 _x7 _x13 t h0)
  have h7 : ¬ p 3 2 := fun t => c72 h h5 t _x23
  have h8 : p 2 3 := Classical.byContradiction (fun t => c262 h _x4 t _x13 _x7 h3 h7)
  have h9 : p 2 4 := Classical.byContradiction (fun t => c214 h _x1 _x13 t h2 h3 h7)
  exact c60 h h8 h9 h6
theorem c522 (_x8 : p 1 1) (_x7 : ¬ p 1 0) (_x4 : ¬ p 0 3) (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) (_x12 : p 1 5) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h1 : ¬ p 1 4 := fun t => c36 h _x8 t _x12
  have h2 : ¬ p 1 2 := fun t => c33 h _x8 t _x12
  have h3 : ¬ p 1 3 := fun t => c35 h _x8 t _x12
  have h4 : p 3 1 := Classical.byContradiction (fun t => c141 h _x4 h3 _x7 _x13 _x14 t)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c144 h _x4 h3 _x7 _x13 t h0)
  have h6 : ¬ p 3 2 := fun t => c72 h h4 t _x23
  have h7 : ¬ p 3 0 := fun t => c63 h t h4 _x23
  have h8 : p 2 3 := Classical.byContradiction (fun t => c262 h _x4 t _x13 _x7 h2 h6)
  have h9 : p 2 4 := Classical.byContradiction (fun t => c153 h _x4 h3 h1 t _x13 h7)
  exact c60 h h8 h9 h5
theorem c523 (_x21 : ¬ p 3 2) (_x15 : ¬ p 2 2) (_x8 : ¬ p 1 1) (_x1 : p 0 0) (_x7 : ¬ p 1 0) (_x4 : ¬ p 0 3) (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) (_x12 : p 1 5) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c142 h _x4 t _x7 _x13 _x15 _x21)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c101 h t _x8 _x7 _x13 _x15 _x21)
  have h2 : ¬ p 1 4 := fun t => c40 h h0 t _x12
  have h3 : ¬ p 0 4 := fun t => c3 h _x1 h1 t
  exact c166 h h3 h2 _x8 _x14 _x15 _x21
theorem c524 (_x18 : p 2 5) (_x16 : p 2 3) (_x7 : ¬ p 1 0) (_x4 : ¬ p 0 3) (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) (_x12 : p 1 5) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 1 1 := fun t => c522 h t _x7 _x4 _x14 _x13 _x12 _x23
  have h1 : p 0 0 := Classical.byContradiction (fun t => c521 h t _x7 _x4 _x14 _x13 _x12 _x23)
  have h2 : ¬ p 2 4 := fun t => c60 h _x16 t _x18
  have h3 : ¬ p 2 2 := fun t => c58 h t _x16 _x18
  have h4 : p 3 2 := Classical.byContradiction (fun t => c523 h t h3 h0 h1 _x7 _x4 _x14 _x13 _x12)
  have h5 : ¬ p 3 0 := fun t => c66 h t h4 _x23
  have h6 : p 0 2 := Classical.byContradiction (fun t => c245 h t h3 _x14 h0 _x7 h5)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c285 h t h2 _x14 h0 _x7 h5)
  exact c6 h h1 h6 h7
theorem c525 (_x18 : ¬ p 2 5) (_x8 : ¬ p 1 1) (_x1 : p 0 0) (_x7 : ¬ p 1 0) (_x4 : ¬ p 0 3) (_x13 : ¬ p 2 0) (_x12 : p 1 5) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c104 h t _x8 _x7 _x13 _x18 _x24)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c144 h _x4 t _x7 _x13 _x18 _x24)
  have h2 : ¬ p 0 4 := fun t => c3 h _x1 h0 t
  have h3 : ¬ p 1 4 := fun t => c40 h h1 t _x12
  exact c164 h h2 h3 _x7 _x13 _x18 _x24
theorem c526 (_x7 : ¬ p 1 0) (_x4 : ¬ p 0 3) (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) (_x12 : p 1 5) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h1 : p 0 0 := Classical.byContradiction (fun t => c521 h t _x7 _x4 _x14 _x13 _x12 _x23)
  have h2 : ¬ p 1 1 := fun t => c522 h t _x7 _x4 _x14 _x13 _x12 _x23
  have h3 : p 2 5 := Classical.byContradiction (fun t => c525 h t h2 h1 _x7 _x4 _x13 _x12 h0)
  have h4 : ¬ p 2 3 := fun t => c524 h h3 t _x7 _x4 _x14 _x13 _x12 _x23
  have h5 : p 3 0 := Classical.byContradiction (fun t => c265 h _x4 h4 _x14 h2 _x7 t)
  have h6 : p 3 1 := Classical.byContradiction (fun t => c261 h _x4 h4 _x13 _x7 h2 t)
  exact c63 h h5 h6 _x23
theorem c527 (_x4 : ¬ p 0 3) (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) (_x12 : p 1 5) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h1 : p 1 0 := Classical.byContradiction (fun t => c526 h t _x4 _x14 _x13 _x12 _x23)
  have h2 : ¬ p 1 1 := fun t => c24 h h1 t _x12
  have h3 : ¬ p 1 3 := fun t => c29 h h1 t _x12
  have h4 : p 2 5 := Classical.byContradiction (fun t => c148 h _x4 h3 h2 _x14 t h0)
  have h5 : p 3 0 := Classical.byContradiction (fun t => c145 h _x4 h3 h2 _x14 _x13 t)
  have h6 : ¬ p 3 2 := fun t => c66 h h5 t _x23
  have h7 : p 2 2 := Classical.byContradiction (fun t => c146 h _x4 h3 h2 _x14 t h6)
  exact c456 h h7 h2 h1 h4 _x13 h6
theorem c528 (_x19 : p 3 0) (_x18 : p 2 5) (_x10 : ¬ p 1 3) (_x8 : ¬ p 1 1) (_x11 : ¬ p 1 4) (_x9 : ¬ p 1 2) (_x7 : p 1 0) (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 3 2 := fun t => c66 h _x19 t _x23
  have h1 : ¬ p 3 3 := fun t => c68 h _x19 t _x23
  have h2 : ¬ p 2 2 := fun t => c456 h t _x8 _x7 _x18 _x13 h0
  have h3 : p 0 4 := Classical.byContradiction (fun t => c166 h t _x11 _x8 _x14 h2 h0)
  exact c322 h _x9 h3 _x10 h2 _x14 _x13 h1
theorem c529 (_x19 : ¬ p 3 0) (_x8 : ¬ p 1 1) (_x11 : ¬ p 1 4) (_x9 : ¬ p 1 2) (_x4 : p 0 3) (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c165 h t _x11 _x8 _x14 _x13 _x19)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c125 h t _x9 _x8 _x14 _x13 _x19)
  exact c17 h h1 _x4 h0
theorem c530 (_x7 : p 1 0) (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) (_x12 : p 1 5) (_x23 : p 3 4) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c527 h t _x14 _x13 _x12 _x23)
  have h1 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h2 : ¬ p 1 2 := fun t => c27 h _x7 t _x12
  have h3 : ¬ p 1 4 := fun t => c30 h _x7 t _x12
  have h4 : ¬ p 1 1 := fun t => c24 h _x7 t _x12
  have h5 : ¬ p 1 3 := fun t => c29 h _x7 t _x12
  have h6 : p 3 0 := Classical.byContradiction (fun t => c529 h t h4 h3 h2 h0 _x14 _x13)
  have h7 : ¬ p 3 2 := fun t => c66 h h6 t _x23
  have h8 : ¬ p 2 5 := fun t => c528 h h6 t h5 h4 h3 h2 _x7 _x14 _x13 _x23
  have h9 : p 0 0 := Classical.byContradiction (fun t => c201 h t _x13 _x14 h4 h2 h7)
  have h10 : p 0 4 := Classical.byContradiction (fun t => c168 h t h3 h4 _x14 h8 h1)
  exact c8 h h9 h0 h10
theorem c531 (_x18 : ¬ p 2 5) (_x8 : ¬ p 1 1) (_x7 : ¬ p 1 0) (_x4 : p 0 3) (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c104 h t _x8 _x7 _x13 _x18 _x24)
  have h1 : p 0 0 := Classical.byContradiction (fun t => c84 h t _x7 _x8 _x14 _x18 _x24)
  exact c2 h h1 h0 _x4
theorem c532 (_x19 : p 3 0) (_x2 : ¬ p 0 1) (_x5 : ¬ p 0 4) (_x18 : p 2 5) (_x8 : ¬ p 1 1) (_x7 : ¬ p 1 0) (_x13 : ¬ p 2 0) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 3 2 := fun t => c66 h _x19 t _x23
  have h1 : ¬ p 3 1 := fun t => c63 h _x19 t _x23
  have h2 : p 2 2 := Classical.byContradiction (fun t => c101 h _x2 _x8 _x7 _x13 t h0)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c281 h _x5 t _x13 _x7 _x8 h1)
  exact c59 h h2 h3 _x18
theorem c533 (_x1 : p 0 0) (_x8 : ¬ p 1 1) (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) (_x12 : p 1 5) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c527 h t _x14 _x13 _x12 _x23)
  have h2 : ¬ p 1 0 := fun t => c530 h t _x14 _x13 _x12 _x23
  have h3 : p 2 5 := Classical.byContradiction (fun t => c531 h t _x8 h2 h1 _x14 _x13 h0)
  have h4 : ¬ p 0 4 := fun t => c8 h _x1 h1 t
  have h5 : ¬ p 0 1 := fun t => c2 h _x1 t h1
  have h6 : ¬ p 0 2 := fun t => c5 h _x1 t h1
  have h7 : ¬ p 3 0 := fun t => c532 h t h5 h4 h3 _x8 h2 _x13 _x23
  have h8 : p 1 4 := Classical.byContradiction (fun t => c165 h h4 t _x8 _x14 _x13 h7)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c125 h h6 t _x8 _x14 _x13 h7)
  exact c39 h h9 h8 _x12
theorem c534 (_x5 : ¬ p 0 4) (_x19 : ¬ p 3 0) (_x2 : ¬ p 0 1) (_x18 : p 2 5) (_x8 : ¬ p 1 1) (_x7 : ¬ p 1 0) (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) (_x12 : p 1 5) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c165 h _x5 t _x8 _x14 _x13 _x19)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c285 h _x5 t _x14 _x8 _x7 _x19)
  have h2 : ¬ p 1 2 := fun t => c39 h t h0 _x12
  have h3 : ¬ p 2 2 := fun t => c59 h t h1 _x18
  exact c225 h _x2 _x14 h3 h2 _x7 _x19
theorem c535 (_x19 : ¬ p 3 0) (_x2 : ¬ p 0 1) (_x18 : p 2 5) (_x8 : ¬ p 1 1) (_x7 : ¬ p 1 0) (_x4 : p 0 3) (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) (_x12 : p 1 5) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c534 h t _x19 _x2 _x18 _x8 _x7 _x14 _x13 _x12)
  have h1 : ¬ p 0 2 := fun t => c17 h t _x4 h0
  have h2 : p 1 2 := Classical.byContradiction (fun t => c125 h h1 t _x8 _x14 _x13 _x19)
  have h3 : p 2 2 := Classical.byContradiction (fun t => c245 h h1 t _x14 _x8 _x7 _x19)
  have h4 : ¬ p 1 4 := fun t => c39 h h2 t _x12
  have h5 : ¬ p 2 4 := fun t => c59 h h3 t _x18
  exact c233 h _x2 _x14 h5 h4 _x7 _x19
theorem c536 (_x2 : ¬ p 0 1) (_x8 : ¬ p 1 1) (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) (_x12 : p 1 5) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 0 0 := fun t => c533 h t _x8 _x14 _x13 _x12 _x23
  have h1 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h2 : p 0 3 := Classical.byContradiction (fun t => c527 h t _x14 _x13 _x12 _x23)
  have h3 : ¬ p 1 0 := fun t => c530 h t _x14 _x13 _x12 _x23
  have h4 : p 2 5 := Classical.byContradiction (fun t => c531 h t _x8 h3 h2 _x14 _x13 h1)
  have h5 : p 3 0 := Classical.byContradiction (fun t => c535 h t _x2 h4 _x8 h3 h2 _x14 _x13 _x12)
  have h6 : ¬ p 3 2 := fun t => c66 h h5 t _x23
  have h7 : ¬ p 3 3 := fun t => c68 h h5 t _x23
  have h8 : p 1 2 := Classical.byContradiction (fun t => c201 h h0 _x13 _x14 _x8 t h6)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c222 h _x2 _x14 _x13 h3 t h7)
  exact c38 h h8 h9 _x12
theorem c537 (_x8 : ¬ p 1 1) (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) (_x12 : p 1 5) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 1 0 := fun t => c530 h t _x14 _x13 _x12 _x23
  have h1 : p 0 3 := Classical.byContradiction (fun t => c527 h t _x14 _x13 _x12 _x23)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c536 h t _x8 _x14 _x13 _x12 _x23)
  have h3 : ¬ p 0 4 := fun t => c14 h h2 h1 t
  have h4 : ¬ p 2 4 := fun t => c516 h h1 _x14 _x13 t _x23 h2
  have h5 : p 3 1 := Classical.byContradiction (fun t => c281 h h3 h4 _x13 h0 _x8 t)
  have h6 : p 3 0 := Classical.byContradiction (fun t => c285 h h3 h4 _x14 _x8 h0 t)
  exact c63 h h6 h5 _x23
theorem c538 (_x2 : p 0 1) (_x9 : ¬ p 1 2) (_x11 : ¬ p 1 4) (_x7 : ¬ p 1 0) (_x4 : p 0 3) (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 0 4 := fun t => c14 h _x2 _x4 t
  have h1 : ¬ p 0 0 := fun t => c2 h t _x2 _x4
  have h2 : ¬ p 2 4 := fun t => c516 h _x4 _x14 _x13 t _x23 _x2
  have h3 : p 3 1 := Classical.byContradiction (fun t => c161 h h0 _x11 _x7 _x13 _x14 t)
  have h4 : p 3 2 := Classical.byContradiction (fun t => c214 h h1 _x13 h2 _x11 _x9 t)
  exact c72 h h3 h4 _x23
theorem c539 (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) (_x23 : p 3 4) (_x12 : p 1 5) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c527 h t _x14 _x13 _x12 _x23)
  have h1 : ¬ p 1 0 := fun t => c530 h t _x14 _x13 _x12 _x23
  have h2 : p 1 1 := Classical.byContradiction (fun t => c537 h t _x14 _x13 _x12 _x23)
  have h3 : ¬ p 1 4 := fun t => c36 h h2 t _x12
  have h4 : ¬ p 1 2 := fun t => c33 h h2 t _x12
  have h5 : ¬ p 1 3 := fun t => c35 h h2 t _x12
  have h6 : ¬ p 0 1 := fun t => c538 h t h4 h3 h1 h0 _x14 _x13 _x23
  have h7 : p 3 2 := Classical.byContradiction (fun t => c221 h h6 _x14 _x13 h1 h4 t)
  have h8 : p 3 3 := Classical.byContradiction (fun t => c222 h h6 _x14 _x13 h1 h5 t)
  exact c77 h h7 h8 _x23
theorem c540 (_x5 : ¬ p 0 4) (_x19 : ¬ p 3 0) (_x10 : ¬ p 1 3) (_x11 : ¬ p 1 4) (_x7 : ¬ p 1 0) (_x14 : p 2 1) (_x13 : ¬ p 2 0) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c164 h _x5 _x11 _x7 _x13 t _x24)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c173 h _x5 _x11 _x10 t _x13 _x19)
  exact c55 h _x14 h1 h0
theorem c541 (_x19 : ¬ p 3 0) (_x4 : p 0 3) (_x10 : ¬ p 1 3) (_x9 : ¬ p 1 2) (_x11 : ¬ p 1 4) (_x7 : ¬ p 1 0) (_x14 : p 2 1) (_x13 : ¬ p 2 0) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c540 h t _x19 _x10 _x11 _x7 _x14 _x13 _x24)
  have h1 : ¬ p 0 2 := fun t => c17 h t _x4 h0
  have h2 : p 2 5 := Classical.byContradiction (fun t => c124 h h1 _x9 _x7 _x13 t _x24)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c129 h h1 _x9 _x10 t _x13 _x19)
  exact c55 h _x14 h3 h2
theorem c542 (_x16 : ¬ p 2 3) (_x22 : ¬ p 3 3) (_x21 : ¬ p 3 2) (_x10 : ¬ p 1 3) (_x9 : ¬ p 1 2) (_x7 : ¬ p 1 0) (_x13 : ¬ p 2 0) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c122 h t _x9 _x7 _x13 _x16 _x22)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c262 h t _x16 _x13 _x7 _x9 _x21)
  have h2 : p 0 0 := Classical.byContradiction (fun t => c210 h t _x13 _x16 _x10 _x9 _x21)
  exact c5 h h2 h0 h1
theorem c543 (_x22 : ¬ p 3 3) (_x5 : p 0 4) (_x21 : ¬ p 3 2) (_x10 : ¬ p 1 3) (_x9 : ¬ p 1 2) (_x11 : ¬ p 1 4) (_x7 : ¬ p 1 0) (_x14 : p 2 1) (_x13 : ¬ p 2 0) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c542 h t _x22 _x21 _x10 _x9 _x7 _x13)
  have h1 : ¬ p 2 4 := fun t => c54 h _x14 h0 t
  have h2 : ¬ p 2 5 := fun t => c55 h _x14 h0 t
  have h3 : p 0 0 := Classical.byContradiction (fun t => c215 h t _x13 h1 _x11 _x10 _x22)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c144 h t _x10 _x7 _x13 h2 _x24)
  exact c8 h h3 h4 _x5
theorem c544 (_x4 : ¬ p 0 3) (_x21 : ¬ p 3 2) (_x10 : ¬ p 1 3) (_x9 : ¬ p 1 2) (_x7 : ¬ p 1 0) (_x14 : p 2 1) (_x13 : ¬ p 2 0) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c144 h _x4 _x10 _x7 _x13 t _x24)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c262 h _x4 t _x13 _x7 _x9 _x21)
  exact c55 h _x14 h1 h0
theorem c545 (_x21 : ¬ p 3 2) (_x10 : ¬ p 1 3) (_x9 : ¬ p 1 2) (_x11 : ¬ p 1 4) (_x7 : ¬ p 1 0) (_x14 : p 2 1) (_x13 : ¬ p 2 0) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c544 h t _x21 _x10 _x9 _x7 _x14 _x13 h0)
  have h2 : p 3 0 := Classical.byContradiction (fun t => c541 h t h1 _x10 _x9 _x11 _x7 _x14 _x13 h0)
  have h3 : ¬ p 3 3 := fun t => c68 h h2 t _x23
  have h4 : p 2 3 := Classical.byContradiction (fun t => c542 h t h3 _x21 _x10 _x9 _x7 _x13)
  have h5 : ¬ p 0 4 := fun t => c543 h h3 t _x21 _x10 _x9 _x11 _x7 _x14 _x13 h0
  have h6 : ¬ p 2 5 := fun t => c55 h _x14 h4 t
  exact c164 h h5 _x11 _x7 _x13 h6 h0
theorem c546 (_x19 : ¬ p 3 0) (_x10 : ¬ p 1 3) (_x24 : ¬ p 3 5) (_x9 : ¬ p 1 2) (_x11 : ¬ p 1 4) (_x7 : ¬ p 1 0) (_x14 : p 2 1) (_x13 : ¬ p 2 0) : False := by
  have h0 : ¬ p 0 3 := fun t => c541 h _x19 t _x10 _x9 _x11 _x7 _x14 _x13 _x24
  have h1 : p 2 5 := Classical.byContradiction (fun t => c144 h h0 _x10 _x7 _x13 t _x24)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c153 h h0 _x10 _x11 t _x13 _x19)
  exact c56 h _x14 h2 h1
theorem c547 (_x8 : p 1 1) (_x7 : ¬ p 1 0) (_x13 : ¬ p 2 0) (_x12 : p 1 5) (_x23 : p 3 4) : False := by
  have h0 : p 2 1 := Classical.byContradiction (fun t => c539 h t _x13 _x23 _x12)
  have h1 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h2 : ¬ p 1 4 := fun t => c36 h _x8 t _x12
  have h3 : ¬ p 1 2 := fun t => c33 h _x8 t _x12
  have h4 : ¬ p 1 3 := fun t => c35 h _x8 t _x12
  have h5 : p 3 2 := Classical.byContradiction (fun t => c545 h t h4 h3 h2 _x7 h0 _x13 _x23)
  have h6 : ¬ p 3 0 := fun t => c66 h t h5 _x23
  exact c546 h h6 h4 h1 h3 h2 _x7 h0 _x13
theorem c548 (_x16 : ¬ p 2 3) (_x20 : ¬ p 3 1) (_x9 : ¬ p 1 2) (_x19 : ¬ p 3 0) (_x10 : ¬ p 1 3) (_x8 : ¬ p 1 1) (_x7 : ¬ p 1 0) (_x13 : ¬ p 2 0) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c129 h t _x9 _x10 _x16 _x13 _x19)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c261 h t _x16 _x13 _x7 _x8 _x20)
  have h2 : p 0 0 := Classical.byContradiction (fun t => c209 h t _x13 _x16 _x10 _x8 _x20)
  exact c5 h h2 h0 h1
theorem c549 (_x20 : ¬ p 3 1) (_x9 : ¬ p 1 2) (_x19 : ¬ p 3 0) (_x10 : ¬ p 1 3) (_x8 : ¬ p 1 1) (_x7 : ¬ p 1 0) (_x14 : p 2 1) (_x13 : ¬ p 2 0) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c548 h t _x20 _x9 _x19 _x10 _x8 _x7 _x13)
  have h1 : ¬ p 2 4 := fun t => c54 h _x14 h0 t
  have h2 : ¬ p 2 5 := fun t => c55 h _x14 h0 t
  have h3 : p 0 4 := Classical.byContradiction (fun t => c281 h t h1 _x13 _x7 _x8 _x20)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c104 h t _x8 _x7 _x13 h2 _x24)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c144 h t _x10 _x7 _x13 h2 _x24)
  exact c14 h h4 h5 h3
theorem c550 (_x9 : ¬ p 1 2) (_x19 : ¬ p 3 0) (_x10 : ¬ p 1 3) (_x8 : ¬ p 1 1) (_x7 : ¬ p 1 0) (_x14 : p 2 1) (_x13 : ¬ p 2 0) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c546 h _x19 _x10 h0 _x9 t _x7 _x14 _x13)
  have h2 : p 3 1 := Classical.byContradiction (fun t => c549 h t _x9 _x19 _x10 _x8 _x7 _x14 _x13 h0)
  have h3 : ¬ p 3 2 := fun t => c72 h h2 t _x23
  have h4 : ¬ p 3 3 := fun t => c74 h h2 t _x23
  have h5 : p 2 3 := Classical.byContradiction (fun t => c542 h t h4 h3 _x10 _x9 _x7 _x13)
  have h6 : ¬ p 2 4 := fun t => c54 h _x14 h5 t
  have h7 : ¬ p 2 5 := fun t => c55 h _x14 h5 t
  have h8 : ¬ p 2 2 := fun t => c51 h _x14 t h5
  have h9 : p 0 4 := Classical.byContradiction (fun t => c282 h t h6 _x13 _x7 _x9 h3)
  have h10 : ¬ p 0 0 := fun t => c368 h t h9 _x9 h1 _x13 h7 h3 _x19
  exact c88 h h10 _x7 _x9 h8 h7 h0
theorem c551 (_x18 : ¬ p 2 5) (_x5 : p 0 4) (_x10 : ¬ p 1 3) (_x8 : ¬ p 1 1) (_x7 : ¬ p 1 0) (_x13 : ¬ p 2 0) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c104 h t _x8 _x7 _x13 _x18 _x24)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c144 h t _x10 _x7 _x13 _x18 _x24)
  exact c14 h h0 h1 _x5
theorem c552 (_x19 : ¬ p 3 0) (_x10 : ¬ p 1 3) (_x7 : ¬ p 1 0) (_x13 : ¬ p 2 0) (_x12 : p 1 5) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 1 1 := fun t => c547 h t _x7 _x13 _x12 _x23
  have h1 : p 2 1 := Classical.byContradiction (fun t => c539 h t _x13 _x23 _x12)
  have h2 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h3 : p 1 2 := Classical.byContradiction (fun t => c550 h t _x19 _x10 h0 _x7 h1 _x13 _x23)
  have h4 : ¬ p 1 4 := fun t => c39 h h3 t _x12
  have h5 : p 0 4 := Classical.byContradiction (fun t => c540 h t _x19 _x10 h4 _x7 h1 _x13 h2)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c551 h t h5 _x10 h0 _x7 _x13 h2)
  have h7 : ¬ p 2 3 := fun t => c55 h h1 t h6
  have h8 : ¬ p 2 4 := fun t => c56 h h1 t h6
  have h9 : p 0 1 := Classical.byContradiction (fun t => c109 h t h0 _x10 h7 _x13 _x19)
  have h10 : p 0 3 := Classical.byContradiction (fun t => c153 h t _x10 h4 h8 _x13 _x19)
  exact c14 h h9 h10 h5
theorem c553 (_x18 : p 2 5) (_x20 : ¬ p 3 1) (_x22 : ¬ p 3 3) (_x8 : ¬ p 1 1) (_x7 : ¬ p 1 0) (_x14 : p 2 1) (_x13 : ¬ p 2 0) : False := by
  have h0 : ¬ p 2 3 := fun t => c55 h _x14 t _x18
  have h1 : ¬ p 2 4 := fun t => c56 h _x14 t _x18
  have h2 : p 0 1 := Classical.byContradiction (fun t => c102 h t _x8 _x7 _x13 h0 _x22)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c261 h t h0 _x13 _x7 _x8 _x20)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c281 h t h1 _x13 _x7 _x8 _x20)
  exact c14 h h2 h3 h4
theorem c554 (_x10 : ¬ p 1 3) (_x7 : ¬ p 1 0) (_x13 : ¬ p 2 0) (_x12 : p 1 5) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 1 1 := fun t => c547 h t _x7 _x13 _x12 _x23
  have h1 : p 2 1 := Classical.byContradiction (fun t => c539 h t _x13 _x23 _x12)
  have h2 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h3 : p 3 0 := Classical.byContradiction (fun t => c552 h t _x10 _x7 _x13 _x12 _x23)
  have h4 : ¬ p 3 3 := fun t => c68 h h3 t _x23
  have h5 : ¬ p 3 1 := fun t => c63 h h3 t _x23
  have h6 : ¬ p 2 5 := fun t => c553 h t h5 h4 h0 _x7 h1 _x13
  have h7 : p 0 1 := Classical.byContradiction (fun t => c104 h t h0 _x7 _x13 h6 h2)
  have h8 : p 0 3 := Classical.byContradiction (fun t => c144 h t _x10 _x7 _x13 h6 h2)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c303 h t h6 _x13 _x7 _x10 h4)
  exact c15 h h7 h8 h9
theorem c555 (_x18 : ¬ p 2 5) (_x9 : ¬ p 1 2) (_x11 : ¬ p 1 4) (_x8 : ¬ p 1 1) (_x7 : ¬ p 1 0) (_x13 : ¬ p 2 0) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c104 h t _x8 _x7 _x13 _x18 _x24)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c164 h t _x11 _x7 _x13 _x18 _x24)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c124 h t _x9 _x7 _x13 _x18 _x24)
  exact c12 h h0 h2 h1
theorem c556 (_x20 : ¬ p 3 1) (_x9 : ¬ p 1 2) (_x11 : ¬ p 1 4) (_x8 : ¬ p 1 1) (_x7 : ¬ p 1 0) (_x14 : p 2 1) (_x13 : ¬ p 2 0) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h1 : p 2 5 := Classical.byContradiction (fun t => c555 h t _x9 _x11 _x8 _x7 _x13 h0)
  have h2 : ¬ p 2 2 := fun t => c53 h _x14 t h1
  have h3 : ¬ p 2 4 := fun t => c56 h _x14 t h1
  have h4 : p 3 3 := Classical.byContradiction (fun t => c553 h h1 _x20 t _x8 _x7 _x14 _x13)
  have h5 : p 3 2 := Classical.byContradiction (fun t => c384 h h2 _x8 _x9 _x11 h3 t _x20)
  exact c77 h h5 h4 _x23
theorem c557 (_x7 : ¬ p 1 0) (_x13 : ¬ p 2 0) (_x12 : p 1 5) (_x23 : p 3 4) : False := by
  have h0 : p 2 1 := Classical.byContradiction (fun t => c539 h t _x13 _x23 _x12)
  have h1 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h2 : ¬ p 1 1 := fun t => c547 h t _x7 _x13 _x12 _x23
  have h3 : p 1 3 := Classical.byContradiction (fun t => c554 h t _x7 _x13 _x12 _x23)
  have h4 : ¬ p 1 4 := fun t => c40 h h3 t _x12
  have h5 : ¬ p 1 2 := fun t => c38 h t h3 _x12
  have h6 : p 2 5 := Classical.byContradiction (fun t => c555 h t h5 h4 h2 _x7 _x13 h1)
  have h7 : ¬ p 2 3 := fun t => c55 h h0 t h6
  have h8 : ¬ p 2 4 := fun t => c56 h h0 t h6
  have h9 : ¬ p 2 2 := fun t => c53 h h0 t h6
  have h10 : p 3 1 := Classical.byContradiction (fun t => c556 h t h5 h4 h2 _x7 h0 _x13 _x23)
  have h11 : ¬ p 3 2 := fun t => c72 h h10 t _x23
  have h12 : ¬ p 3 0 := fun t => c63 h t h10 _x23
  exact c340 h _x7 h4 h9 h7 h8 h11 h12
theorem c558 (_x20 : p 3 1) (_x15 : ¬ p 2 2) (_x17 : ¬ p 2 4) (_x16 : ¬ p 2 3) (_x11 : ¬ p 1 4) (_x13 : ¬ p 2 0) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 3 2 := fun t => c72 h _x20 t _x23
  have h1 : ¬ p 3 0 := fun t => c63 h t _x20 _x23
  have h2 : ¬ p 3 3 := fun t => c74 h _x20 t _x23
  exact c342 h _x11 _x13 _x15 _x16 _x17 h2 h0 h1
theorem c559 (_x18 : p 2 5) (_x8 : ¬ p 1 1) (_x11 : ¬ p 1 4) (_x9 : ¬ p 1 2) (_x14 : p 2 1) (_x13 : ¬ p 2 0) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 2 3 := fun t => c55 h _x14 t _x18
  have h1 : ¬ p 2 4 := fun t => c56 h _x14 t _x18
  have h2 : ¬ p 2 2 := fun t => c53 h _x14 t _x18
  have h3 : ¬ p 3 1 := fun t => c558 h t h2 h1 h0 _x11 _x13 _x23
  have h4 : p 0 3 := Classical.byContradiction (fun t => c274 h t h0 h1 _x11 _x8 h3)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c254 h t h2 h1 _x11 _x8 h3)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c290 h t h1 h2 _x9 _x8 h3)
  exact c17 h h5 h4 h6
theorem c560 (_x17 : ¬ p 2 4) (_x20 : ¬ p 3 1) (_x18 : ¬ p 2 5) (_x10 : ¬ p 1 3) (_x8 : ¬ p 1 1) (_x11 : ¬ p 1 4) (_x9 : ¬ p 1 2) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c136 h t _x9 _x11 _x17 _x18 _x24)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c156 h t _x10 _x11 _x17 _x18 _x24)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c318 h t _x18 _x17 _x11 _x8 _x20)
  exact c18 h h0 h1 h2
theorem c561 (_x17 : p 2 4) (_x18 : ¬ p 2 5) (_x10 : ¬ p 1 3) (_x8 : ¬ p 1 1) (_x14 : p 2 1) (_x13 : ¬ p 2 0) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h1 : ¬ p 2 3 := fun t => c54 h _x14 t _x17
  have h2 : p 0 1 := Classical.byContradiction (fun t => c112 h t _x8 _x10 h1 _x18 h0)
  exact c512 h _x14 _x13 _x17 h1 _x23 h2
theorem c562 (_x13 : ¬ p 2 0) (_x12 : p 1 5) (_x23 : p 3 4) : False := by
  have h0 : ¬ p 3 5 := fun t => c428 h _x23 t
  have h1 : p 2 1 := Classical.byContradiction (fun t => c539 h t _x13 _x23 _x12)
  have h2 : p 1 0 := Classical.byContradiction (fun t => c557 h t _x13 _x12 _x23)
  have h3 : ¬ p 1 2 := fun t => c27 h h2 t _x12
  have h4 : ¬ p 1 4 := fun t => c30 h h2 t _x12
  have h5 : ¬ p 1 1 := fun t => c24 h h2 t _x12
  have h6 : ¬ p 1 3 := fun t => c29 h h2 t _x12
  have h7 : ¬ p 2 5 := fun t => c559 h t h5 h4 h3 h1 _x13 _x23
  have h8 : ¬ p 2 4 := fun t => c561 h t h7 h6 h5 h1 _x13 _x23
  have h9 : p 0 2 := Classical.byContradiction (fun t => c136 h t h3 h4 h8 h7 h0)
  have h10 : p 0 3 := Classical.byContradiction (fun t => c156 h t h6 h4 h8 h7 h0)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c116 h t h5 h4 h8 h7 h0)
  exact c11 h h11 h9 h10
theorem c563 (_x7 : p 1 0) (_x15 : ¬ p 2 2) (_x18 : ¬ p 2 5) (_x17 : ¬ p 2 4) (_x12 : p 1 5) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 1 2 := fun t => c27 h _x7 t _x12
  have h1 : ¬ p 1 4 := fun t => c30 h _x7 t _x12
  have h2 : ¬ p 1 3 := fun t => c29 h _x7 t _x12
  have h3 : p 0 3 := Classical.byContradiction (fun t => c152 h t h2 h0 _x15 _x18 _x24)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c136 h t h0 h1 _x17 _x18 _x24)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c172 h t h1 h0 _x15 _x18 _x24)
  exact c17 h h4 h3 h5
theorem c564 (_x9 : ¬ p 1 2) (_x1 : p 0 0) (_x11 : ¬ p 1 4) (_x15 : ¬ p 2 2) (_x18 : ¬ p 2 5) (_x17 : ¬ p 2 4) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c136 h t _x9 _x11 _x17 _x18 _x24)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c172 h t _x11 _x9 _x15 _x18 _x24)
  exact c6 h _x1 h0 h1
theorem c565 (_x11 : ¬ p 1 4) (_x15 : ¬ p 2 2) (_x18 : ¬ p 2 5) (_x17 : ¬ p 2 4) (_x16 : ¬ p 2 3) (_x12 : p 1 5) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 1 0 := fun t => c563 h t _x15 _x18 _x17 _x12 _x24
  have h1 : p 0 0 := Classical.byContradiction (fun t => c96 h t h0 _x11 _x17 _x18 _x24)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c564 h t h1 _x11 _x15 _x18 _x17 _x24)
  have h3 : ¬ p 1 1 := fun t => c33 h t h2 _x12
  have h4 : ¬ p 1 3 := fun t => c38 h h2 t _x12
  have h5 : p 0 1 := Classical.byContradiction (fun t => c116 h t h3 _x11 _x17 _x18 _x24)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c176 h t _x11 h4 _x16 _x18 _x24)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c156 h t h4 _x11 _x17 _x18 _x24)
  exact c14 h h5 h7 h6
theorem c566 (_x14 : p 2 1) (_x13 : p 2 0) (_x12 : p 1 5) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 2 3 := fun t => c42 h _x13 _x14 t
  have h1 : ¬ p 2 4 := fun t => c43 h _x13 _x14 t
  have h2 : ¬ p 2 5 := fun t => c44 h _x13 _x14 t
  have h3 : ¬ p 2 2 := fun t => c41 h _x13 _x14 t
  have h4 : ¬ p 1 0 := fun t => c563 h t h3 h2 h1 _x12 _x24
  have h5 : p 1 4 := Classical.byContradiction (fun t => c565 h t h3 h2 h1 h0 _x12 _x24)
  have h6 : ¬ p 1 2 := fun t => c39 h t h5 _x12
  have h7 : ¬ p 1 1 := fun t => c36 h t h5 _x12
  have h8 : ¬ p 1 3 := fun t => c40 h t h5 _x12
  have h9 : p 0 0 := Classical.byContradiction (fun t => c88 h t h4 h6 h3 h2 _x24)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c108 h t h7 h6 h3 h2 _x24)
  have h11 : p 0 3 := Classical.byContradiction (fun t => c152 h t h8 h6 h3 h2 _x24)
  exact c2 h h9 h10 h11
theorem c567 (_x11 : p 1 4) (_x18 : ¬ p 2 5) (_x7 : ¬ p 1 0) (_x14 : ¬ p 2 1) (_x12 : p 1 5) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 1 2 := fun t => c39 h t _x11 _x12
  have h1 : ¬ p 1 1 := fun t => c36 h t _x11 _x12
  have h2 : ¬ p 1 3 := fun t => c40 h t _x11 _x12
  have h3 : p 0 2 := Classical.byContradiction (fun t => c128 h t h0 h1 _x14 _x18 _x24)
  have h4 : p 0 0 := Classical.byContradiction (fun t => c84 h t _x7 h1 _x14 _x18 _x24)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c148 h t h2 h1 _x14 _x18 _x24)
  exact c5 h h4 h3 h5
theorem c568 (_x5 : ¬ p 0 4) (_x10 : ¬ p 1 3) (_x9 : ¬ p 1 2) (_x11 : ¬ p 1 4) (_x18 : ¬ p 2 5) (_x13 : p 2 0) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 2 2 := Classical.byContradiction (fun t => c172 h _x5 _x11 _x9 t _x18 _x24)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c176 h _x5 _x11 _x10 t _x18 _x24)
  exact c45 h _x13 h0 h1
theorem c569 (_x10 : ¬ p 1 3) (_x1 : p 0 0) (_x9 : ¬ p 1 2) (_x11 : ¬ p 1 4) (_x18 : ¬ p 2 5) (_x13 : p 2 0) (_x24 : ¬ p 3 5) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c568 h t _x10 _x9 _x11 _x18 _x13 _x24)
  have h1 : ¬ p 0 3 := fun t => c8 h _x1 t h0
  have h2 : p 2 4 := Classical.byContradiction (fun t => c156 h h1 _x10 _x11 t _x18 _x24)
  have h3 : p 2 2 := Classical.byContradiction (fun t => c152 h h1 _x10 _x9 t _x18 _x24)
  exact c46 h _x13 h3 h2
theorem c570 (_x1 : p 0 0) (_x9 : ¬ p 1 2) (_x11 : ¬ p 1 4) (_x18 : ¬ p 2 5) (_x13 : p 2 0) (_x12 : p 1 5) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 2 1 := fun t => c566 h t _x13 _x12 _x24
  have h1 : p 1 3 := Classical.byContradiction (fun t => c569 h t _x1 _x9 _x11 _x18 _x13 _x24)
  have h2 : ¬ p 1 1 := fun t => c35 h t h1 _x12
  have h3 : p 0 4 := Classical.byContradiction (fun t => c168 h t _x11 h2 h0 _x18 _x24)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c128 h t _x9 h2 h0 _x18 _x24)
  exact c6 h _x1 h4 h3
theorem c571 (_x9 : ¬ p 1 2) (_x18 : ¬ p 2 5) (_x7 : ¬ p 1 0) (_x13 : p 2 0) (_x12 : p 1 5) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 2 1 := fun t => c566 h t _x13 _x12 _x24
  have h1 : ¬ p 1 4 := fun t => c567 h t _x18 _x7 h0 _x12 _x24
  have h2 : ¬ p 0 0 := fun t => c570 h t _x9 h1 _x18 _x13 _x12 _x24
  have h3 : p 2 4 := Classical.byContradiction (fun t => c96 h h2 _x7 h1 t _x18 _x24)
  have h4 : p 2 2 := Classical.byContradiction (fun t => c88 h h2 _x7 _x9 t _x18 _x24)
  exact c46 h _x13 h4 h3
theorem c572 (_x18 : ¬ p 2 5) (_x7 : ¬ p 1 0) (_x13 : p 2 0) (_x12 : p 1 5) (_x24 : ¬ p 3 5) : False := by
  have h0 : ¬ p 2 1 := fun t => c566 h t _x13 _x12 _x24
  have h1 : ¬ p 1 4 := fun t => c567 h t _x18 _x7 h0 _x12 _x24
  have h2 : p 1 2 := Classical.byContradiction (fun t => c571 h t _x18 _x7 _x13 _x12 _x24)
  have h3 : ¬ p 1 1 := fun t => c33 h t h2 _x12
  have h4 : ¬ p 1 3 := fun t => c38 h h2 t _x12
  have h5 : p 0 0 := Classical.byContradiction (fun t => c84 h t _x7 h3 h0 _x18 _x24)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c168 h t h1 h3 h0 _x18 _x24)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c148 h t h4 h3 h0 _x18 _x24)
  exact c8 h h5 h7 h6
theorem c573 (_x2 : ¬ p 0 1) (_x10 : ¬ p 1 3) (_x8 : ¬ p 1 1) (_x11 : ¬ p 1 4) (_x16 : ¬ p 2 3) (_x15 : ¬ p 2 2) (_x17 : ¬ p 2 4) (_x14 : ¬ p 2 1) (_x23 : p 3 4) : False := by
  have h0 : p 3 3 := Classical.byContradiction (fun t => c235 h _x2 _x14 _x17 _x11 _x10 t)
  have h1 : p 3 2 := Classical.byContradiction (fun t => c110 h _x2 _x8 _x10 _x16 _x15 t)
  exact c77 h h1 h0 _x23
theorem c574 (_x4 : ¬ p 0 3) (_x10 : ¬ p 1 3) (_x8 : ¬ p 1 1) (_x16 : ¬ p 2 3) (_x15 : ¬ p 2 2) (_x7 : ¬ p 1 0) (_x14 : ¬ p 2 1) (_x23 : p 3 4) : False := by
  have h0 : p 3 2 := Classical.byContradiction (fun t => c146 h _x4 _x10 _x8 _x14 _x15 t)
  have h1 : p 3 0 := Classical.byContradiction (fun t => c265 h _x4 _x16 _x14 _x8 _x7 t)
  exact c66 h h1 h0 _x23
end A5.Gap4
