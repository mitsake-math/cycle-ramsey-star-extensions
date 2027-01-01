import A5EightS01
namespace A5.Eight
variable {p : P} {q : Q} (h : Bad p q)
include h
theorem c518 (_x6 : ¬ p 0 5) (_x13 : p 1 5) (_x14 : ¬ p 1 6) (_x16 : ¬ p 2 1) (_x20 : ¬ p 2 5) (_x21 : ¬ p 2 6) (_x25 : q 0 4) (_x30 : q 1 4) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 1 4 := fun t => c154 h t _x13
  have h1 : p 1 2 := Classical.byContradiction (fun t => c484 h _x30 h0 t _x36 _x6 _x20 _x16)
  have h2 : p 1 0 := Classical.byContradiction (fun t => c475 h _x25 _x30 _x6 _x20 _x21 _x14 t)
  exact c122 h h2 h1 _x13
theorem c519 (_x13 : p 1 5) (_x14 : ¬ p 1 6) (_x17 : ¬ p 2 2) (_x16 : ¬ p 2 1) (_x20 : ¬ p 2 5) (_x21 : ¬ p 2 6) (_x25 : q 0 4) (_x29 : q 1 3) (_x30 : q 1 4) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 1 4 := fun t => c154 h t _x13
  have h1 : p 0 5 := Classical.byContradiction (fun t => c518 h t _x13 _x14 _x16 _x20 _x21 _x25 _x30 _x36)
  have h2 : ¬ p 0 3 := fun t => c432 h t h1
  have h3 : ¬ p 0 4 := fun t => c434 h t h1
  exact c358 h _x29 h2 h3 h0 _x14 _x36 _x17 _x16
theorem c520 (_x15 : p 2 0) (_x19 : p 2 4) (_x24 : q 0 3) (_x25 : q 0 4) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 5 := fun t => c266 h _x19 t
  have h1 : ¬ p 2 3 := fun t => c265 h t _x19
  have h2 : ¬ p 2 6 := fun t => c507 h t _x24 _x29 _x30 _x31 _x36 _x39
  have h3 : ¬ p 2 1 := fun t => c262 h _x15 t
  have h4 : ¬ p 2 2 := fun t => c233 h _x15 t _x19
  have h5 : ¬ p 1 6 := fun t => c501 h t h3 h0 _x24 _x39
  have h6 : ¬ p 1 5 := fun t => c519 h t h5 h4 h3 h0 h2 _x25 _x29 _x30 _x36
  have h7 : ¬ p 0 5 := fun t => c513 h t h5 h0 h3 h6 _x30 _x36
  have h8 : p 1 0 := Classical.byContradiction (fun t => c491 h _x24 _x39 h3 h0 h6 t)
  have h9 : ¬ p 1 1 := fun t => c150 h h8 t
  have h10 : p 0 2 := Classical.byContradiction (fun t => c386 h _x31 h7 t h4 h1 _x39 h5 h9)
  have h11 : p 0 4 := Classical.byContradiction (fun t => c371 h _x30 t h7 h0 h4 _x36 h5 h9)
  exact c428 h h10 h11
theorem c521 (_x13 : ¬ p 1 5) (_x14 : ¬ p 1 6) (_x16 : ¬ p 2 1) (_x15 : ¬ p 2 0) (_x20 : ¬ p 2 5) (_x21 : ¬ p 2 6) (_x25 : q 0 4) (_x30 : q 1 4) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 0 5 := fun t => c513 h t _x14 _x20 _x16 _x13 _x30 _x36
  exact c473 h _x25 _x30 h0 _x13 _x14 _x21 _x15
theorem c522 (_x16 : ¬ p 2 1) (_x19 : p 2 4) (_x24 : q 0 3) (_x25 : q 0 4) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 0 := fun t => c520 h t _x19 _x24 _x25 _x29 _x30 _x31 _x36 _x39
  have h1 : ¬ p 2 5 := fun t => c266 h _x19 t
  have h2 : ¬ p 2 6 := fun t => c507 h t _x24 _x29 _x30 _x31 _x36 _x39
  have h3 : ¬ p 1 6 := fun t => c501 h t _x16 h1 _x24 _x39
  have h4 : p 1 5 := Classical.byContradiction (fun t => c521 h t h3 _x16 h0 h1 h2 _x25 _x30 _x36)
  have h5 : ¬ p 1 4 := fun t => c154 h t h4
  have h6 : p 0 5 := Classical.byContradiction (fun t => c518 h t h4 h3 _x16 h1 h2 _x25 _x30 _x36)
  have h7 : ¬ p 0 3 := fun t => c432 h t h6
  have h8 : ¬ p 0 4 := fun t => c434 h t h6
  exact c350 h _x29 h7 h8 h5 h3 h2 h1 _x31
theorem c523 (_x13 : p 1 5) (_x17 : ¬ p 2 2) (_x15 : ¬ p 2 0) (_x20 : ¬ p 2 5) (_x18 : ¬ p 2 3) (_x21 : ¬ p 2 6) (_x24 : q 0 3) (_x25 : q 0 4) (_x29 : q 1 3) (_x30 : q 1 4) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 1 6 := fun t => c155 h _x13 t
  have h1 : ¬ p 1 0 := fun t => c503 h t _x13 _x17 _x15 _x24 _x39
  have h2 : p 0 5 := Classical.byContradiction (fun t => c464 h _x24 _x29 t _x20 _x21 h0 h1)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c465 h _x25 _x30 t _x18 _x21 h0 h1)
  exact c432 h h3 h2
theorem c524 (_x19 : p 2 4) (_x24 : q 0 3) (_x25 : q 0 4) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 6 := fun t => c507 h t _x24 _x29 _x30 _x31 _x36 _x39
  have h1 : ¬ p 2 3 := fun t => c265 h t _x19
  have h2 : ¬ p 2 5 := fun t => c266 h _x19 t
  have h3 : ¬ p 2 0 := fun t => c520 h t _x19 _x24 _x25 _x29 _x30 _x31 _x36 _x39
  have h4 : p 2 1 := Classical.byContradiction (fun t => c522 h t _x19 _x24 _x25 _x29 _x30 _x31 _x36 _x39)
  have h5 : ¬ p 2 2 := fun t => c243 h h4 t _x19
  have h6 : ¬ p 1 5 := fun t => c523 h t h5 h3 h2 h1 h0 _x24 _x25 _x29 _x30 _x39
  have h7 : p 1 1 := Classical.byContradiction (fun t => c487 h _x24 _x39 t h6 h2 h3)
  have h8 : ¬ p 1 0 := fun t => c150 h t h7
  have h9 : ¬ p 1 2 := fun t => c151 h h7 t
  have h10 : p 0 3 := Classical.byContradiction (fun t => c493 h h8 h9 _x36 _x32 t h1 h3)
  have h11 : p 0 5 := Classical.byContradiction (fun t => c461 h _x24 _x29 t h6 h9 h5 h3)
  exact c432 h h10 h11
theorem c526 (_x6 : p 0 5) (_x13 : ¬ p 1 5) (_x15 : ¬ p 2 0) (_x19 : ¬ p 2 4) (_x21 : ¬ p 2 6) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 1 1 := fun t => c508 h t _x15 _x19 _x30 _x36
  have h1 : ¬ p 0 2 := fun t => c429 h t _x6
  have h2 : ¬ p 0 3 := fun t => c432 h t _x6
  have h3 : ¬ p 0 4 := fun t => c434 h t _x6
  have h4 : p 1 0 := Classical.byContradiction (fun t => c361 h t h0 _x30 h3 h1 _x36 _x21 _x15)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c351 h _x29 h2 h3 _x19 _x21 t _x13 _x31)
  exact c156 h h5 h4
theorem c527 (_x15 : ¬ p 2 0) (_x19 : ¬ p 2 4) (_x24 : q 0 3) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x35 : q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 6 := fun t => c507 h t _x24 _x29 _x30 _x31 _x36 _x39
  have h1 : ¬ p 1 5 := fun t => c506 h t _x19 _x15 _x24 _x29
  have h2 : ¬ p 1 1 := fun t => c508 h t _x15 _x19 _x30 _x36
  have h3 : p 1 4 := Classical.byContradiction (fun t => c480 h _x24 _x39 h2 t _x19 _x15)
  have h4 : ¬ p 1 3 := fun t => c153 h t h3
  have h5 : ¬ p 0 5 := fun t => c526 h t h1 _x15 _x19 h0 _x29 _x30 _x31 _x36
  have h6 : p 1 2 := Classical.byContradiction (fun t => c471 h _x24 h4 t _x35 h5 h0 _x15)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c462 h _x24 _x29 h5 h1 t h0 _x15)
  exact c144 h h6 h3 h7
theorem c528 (_x13 : ¬ p 1 5) (_x15 : p 2 0) (_x19 : ¬ p 2 4) (_x24 : q 0 3) (_x25 : q 0 4) (_x26 : q 0 5) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 2 1 := fun t => c262 h _x15 t
  have h1 : ¬ p 2 6 := fun t => c507 h t _x24 _x29 _x30 _x31 _x36 _x39
  have h2 : ¬ p 2 5 := fun t => c512 h t _x15 _x13 _x19 _x24 _x25 _x26 _x29 _x30 _x31 _x36 _x39
  have h3 : ¬ p 1 6 := fun t => c501 h t h0 h2 _x24 _x39
  have h4 : p 1 0 := Classical.byContradiction (fun t => c491 h _x24 _x39 h0 h2 _x13 t)
  have h5 : ¬ p 0 5 := fun t => c513 h t h3 h2 h0 _x13 _x30 _x36
  have h6 : p 1 4 := Classical.byContradiction (fun t => c457 h _x29 _x39 h5 _x13 t _x19 h0)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c514 h t h5 _x15 _x13 h1 _x30 _x31 _x36 _x41)
  exact c121 h h4 h7 h6
theorem c529 (_x24 : q 0 3) (_x25 : q 0 4) (_x26 : q 0 5) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x35 : q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 2 6 := fun t => c507 h t _x24 _x29 _x30 _x31 _x36 _x39
  have h1 : ¬ p 2 4 := fun t => c524 h t _x24 _x25 _x29 _x30 _x31 _x32 _x36 _x39
  have h2 : p 2 0 := Classical.byContradiction (fun t => c527 h t h1 _x24 _x29 _x30 _x31 _x35 _x36 _x39)
  have h3 : ¬ p 2 1 := fun t => c262 h h2 t
  have h4 : p 1 5 := Classical.byContradiction (fun t => c528 h t h2 h1 _x24 _x25 _x26 _x29 _x30 _x31 _x36 _x39 _x41)
  have h5 : ¬ p 1 4 := fun t => c154 h t h4
  have h6 : ¬ p 1 6 := fun t => c155 h h4 t
  have h7 : p 1 0 := Classical.byContradiction (fun t => c490 h _x24 _x39 h3 h1 h5 t)
  have h8 : ¬ p 1 1 := fun t => c150 h h7 t
  have h9 : ¬ p 1 2 := fun t => c122 h h7 t h4
  have h10 : ¬ p 1 3 := fun t => c125 h h7 t h4
  have h11 : ¬ p 0 5 := fun t => c516 h t h10 h3 h5 h1 _x32 _x36
  have h12 : p 2 5 := Classical.byContradiction (fun t => c489 h _x29 _x39 h11 t h1 h5 h8)
  have h13 : p 0 2 := Classical.byContradiction (fun t => c383 h _x31 h11 t h9 h10 _x39 h0 h3)
  have h14 : ¬ p 2 2 := fun t => c234 h h2 t h12
  have h15 : ¬ p 0 3 := fun t => c427 h h13 t
  have h16 : ¬ p 0 4 := fun t => c428 h h13 t
  exact c358 h _x29 h15 h16 h5 h6 _x36 h14 h3
theorem c530 (_x10 : ¬ p 1 2) (_x17 : ¬ p 2 2) (_x6 : ¬ p 0 5) (_x13 : p 1 5) (_x16 : ¬ p 2 1) (_x29 : q 1 3) (_x31 : q 1 5) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 1 6 := fun t => c155 h _x13 t
  have h1 : ¬ p 1 4 := fun t => c154 h t _x13
  have h2 : p 0 4 := Classical.byContradiction (fun t => c456 h _x29 _x39 t h1 _x10 _x17 _x16)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c396 h _x31 _x6 t _x39 h0 _x10 _x17 _x16)
  exact c431 h h3 h2
theorem c531 (_x6 : ¬ p 0 5) (_x13 : p 1 5) (_x15 : p 2 0) (_x19 : ¬ p 2 4) (_x25 : q 0 4) (_x26 : q 0 5) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 1 6 := fun t => c155 h _x13 t
  have h1 : ¬ p 2 6 := fun t => c268 h t _x15
  have h2 : ¬ p 2 1 := fun t => c262 h _x15 t
  have h3 : p 2 5 := Classical.byContradiction (fun t => c518 h _x6 _x13 h0 h2 t h1 _x25 _x30 _x36)
  have h4 : ¬ p 2 2 := fun t => c234 h _x15 t h3
  have h5 : ¬ p 2 3 := fun t => c237 h _x15 t h3
  have h6 : p 1 2 := Classical.byContradiction (fun t => c530 h t h4 _x6 _x13 h2 _x29 _x31 _x39)
  have h7 : ¬ p 1 0 := fun t => c122 h t h6 _x13
  have h8 : ¬ p 1 3 := fun t => c141 h h6 t _x13
  have h9 : p 0 4 := Classical.byContradiction (fun t => c466 h _x26 _x31 t _x19 h5 h8 h7)
  have h10 : p 0 3 := Classical.byContradiction (fun t => c465 h _x25 _x30 t h5 h1 h0 h7)
  exact c431 h h10 h9
theorem c532 (_x13 : p 1 5) (_x15 : p 2 0) (_x19 : ¬ p 2 4) (_x25 : q 0 4) (_x26 : q 0 5) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 6 := fun t => c268 h t _x15
  have h1 : ¬ p 2 1 := fun t => c262 h _x15 t
  have h2 : ¬ p 1 4 := fun t => c154 h t _x13
  have h3 : p 0 5 := Classical.byContradiction (fun t => c531 h t _x13 _x15 _x19 _x25 _x26 _x29 _x30 _x31 _x36 _x39)
  have h4 : ¬ p 0 3 := fun t => c432 h t h3
  have h5 : ¬ p 0 4 := fun t => c434 h t h3
  have h6 : p 1 3 := Classical.byContradiction (fun t => c516 h h3 t h1 h2 _x19 _x32 _x36)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c355 h _x29 h4 h5 h2 t _x36 h0 h1)
  exact c141 h h7 h6 _x13
theorem c533 (_x6 : p 0 5) (_x13 : ¬ p 1 5) (_x15 : p 2 0) (_x19 : ¬ p 2 4) (_x24 : ¬ q 0 3) (_x29 : q 1 3) (_x31 : q 1 5) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 2 6 := fun t => c268 h t _x15
  have h1 : ¬ p 2 1 := fun t => c262 h _x15 t
  have h2 : ¬ p 0 3 := fun t => c432 h t _x6
  have h3 : ¬ p 0 4 := fun t => c434 h t _x6
  have h4 : p 1 6 := Classical.byContradiction (fun t => c351 h _x29 h2 h3 _x19 h0 t _x13 _x31)
  have h5 : ¬ p 1 2 := fun t => c185 h t h4 _x24
  have h6 : p 2 2 := Classical.byContradiction (fun t => c347 h _x29 h2 h3 _x19 t h5 _x13 _x31)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c492 h _x31 _x13 h5 _x36 h2 t h1)
  exact c232 h _x15 h6 h7
theorem c534 (_x15 : p 2 0) (_x19 : ¬ p 2 4) (_x24 : ¬ q 0 3) (_x25 : q 0 4) (_x26 : q 0 5) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 2 1 := fun t => c262 h _x15 t
  have h1 : ¬ p 2 6 := fun t => c268 h t _x15
  have h2 : ¬ p 1 5 := fun t => c532 h t _x15 _x19 _x25 _x26 _x29 _x30 _x31 _x32 _x36 _x39
  have h3 : ¬ p 0 5 := fun t => c533 h t h2 _x15 _x19 _x24 _x29 _x31 _x36
  have h4 : p 1 4 := Classical.byContradiction (fun t => c457 h _x29 _x39 h3 h2 t _x19 h0)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c514 h t h3 _x15 h2 h1 _x30 _x31 _x36 _x41)
  exact c207 h h5 h4 _x24
theorem c535 (_x10 : p 1 2) (_x6 : ¬ p 0 5) (_x13 : ¬ p 1 5) (_x9 : ¬ p 1 1) (_x15 : ¬ p 2 0) (_x19 : ¬ p 2 4) (_x24 : ¬ q 0 3) (_x25 : q 0 4) (_x29 : q 1 3) (_x30 : q 1 4) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 1 6 := fun t => c185 h _x10 t _x24
  have h1 : ¬ p 1 4 := fun t => c207 h _x10 t _x24
  have h2 : p 2 6 := Classical.byContradiction (fun t => c473 h _x25 _x30 _x6 _x13 h0 t _x15)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c489 h _x29 _x39 _x6 t _x19 h1 _x9)
  exact c267 h h3 h2
theorem c536 (_x6 : ¬ p 0 5) (_x13 : ¬ p 1 5) (_x15 : ¬ p 2 0) (_x19 : ¬ p 2 4) (_x24 : ¬ q 0 3) (_x25 : q 0 4) (_x29 : q 1 3) (_x30 : q 1 4) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 1 1 := fun t => c508 h t _x15 _x19 _x30 _x36
  have h1 : ¬ p 1 2 := fun t => c535 h t _x6 _x13 h0 _x15 _x19 _x24 _x25 _x29 _x30 _x39
  have h2 : p 1 0 := Classical.byContradiction (fun t => c470 h t h1 _x36 _x30 _x19 _x15)
  have h3 : ¬ p 1 6 := fun t => c156 h t h2
  have h4 : p 2 6 := Classical.byContradiction (fun t => c473 h _x25 _x30 _x6 _x13 h3 t _x15)
  have h5 : ¬ p 2 2 := fun t => c297 h t h4 _x24
  have h6 : ¬ p 2 1 := fun t => c336 h h4 t _x24
  exact c472 h _x30 _x41 _x6 _x13 h1 h5 h6
theorem c537 (_x13 : ¬ p 1 5) (_x15 : ¬ p 2 0) (_x19 : ¬ p 2 4) (_x24 : ¬ q 0 3) (_x25 : q 0 4) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 1 1 := fun t => c508 h t _x15 _x19 _x30 _x36
  have h1 : p 0 5 := Classical.byContradiction (fun t => c536 h t _x13 _x15 _x19 _x24 _x25 _x29 _x30 _x36 _x39 _x41)
  have h2 : ¬ p 0 2 := fun t => c429 h t h1
  have h3 : ¬ p 0 4 := fun t => c434 h t h1
  have h4 : p 2 6 := Classical.byContradiction (fun t => c526 h h1 _x13 _x15 _x19 t _x29 _x30 _x31 _x36)
  have h5 : p 1 0 := Classical.byContradiction (fun t => c411 h t h0 _x32 _x36 h2 h3 _x19 _x15)
  have h6 : ¬ p 2 5 := fun t => c267 h t h4
  have h7 : ¬ p 2 1 := fun t => c336 h h4 t _x24
  have h8 : ¬ p 1 6 := fun t => c156 h t h5
  exact c513 h h1 h8 h6 h7 _x13 _x30 _x36
theorem c538 (_x6 : p 0 5) (_x13 : p 1 5) (_x9 : ¬ p 1 1) (_x15 : ¬ p 2 0) (_x19 : ¬ p 2 4) (_x29 : q 1 3) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 1 6 := fun t => c155 h _x13 t
  have h1 : ¬ p 1 4 := fun t => c154 h t _x13
  have h2 : ¬ p 0 2 := fun t => c429 h t _x6
  have h3 : ¬ p 0 3 := fun t => c432 h t _x6
  have h4 : ¬ p 0 4 := fun t => c434 h t _x6
  have h5 : p 2 3 := Classical.byContradiction (fun t => c407 h _x32 _x36 h2 h3 t _x19 h1 _x9)
  have h6 : p 1 0 := Classical.byContradiction (fun t => c411 h t _x9 _x32 _x36 h2 h4 _x19 _x15)
  have h7 : ¬ p 2 2 := fun t => c264 h t h5
  have h8 : ¬ p 1 2 := fun t => c122 h h6 t _x13
  have h9 : p 2 1 := Classical.byContradiction (fun t => c358 h _x29 h3 h4 h1 h0 _x36 h7 t)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c340 h _x29 h3 h4 h1 h8 h7 t _x31)
  exact c247 h h9 h5 h10
theorem c539 (_x16 : p 2 1) (_x20 : p 2 5) (_x6 : ¬ p 0 5) (_x13 : p 1 5) (_x9 : ¬ p 1 1) (_x15 : ¬ p 2 0) (_x25 : q 0 4) (_x31 : q 1 5) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 6 := fun t => c267 h _x20 t
  have h1 : ¬ p 1 4 := fun t => c154 h t _x13
  have h2 : ¬ p 2 2 := fun t => c244 h _x16 t _x20
  have h3 : ¬ p 2 3 := fun t => c247 h _x16 t _x20
  have h4 : p 0 2 := Classical.byContradiction (fun t => c385 h _x25 h1 _x9 _x31 _x6 t h2 _x15)
  have h5 : p 1 0 := Classical.byContradiction (fun t => c478 h t _x9 _x31 _x6 _x39 h3 _x15)
  have h6 : ¬ p 0 3 := fun t => c427 h h4 t
  have h7 : ¬ p 1 2 := fun t => c122 h h5 t _x13
  exact c403 h _x31 _x6 h6 _x39 h0 h2 h7 _x9
theorem c540 (_x10 : ¬ p 1 2) (_x16 : ¬ p 2 1) (_x20 : p 2 5) (_x6 : ¬ p 0 5) (_x13 : p 1 5) (_x15 : ¬ p 2 0) (_x25 : q 0 4) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 6 := fun t => c267 h _x20 t
  have h1 : ¬ p 1 6 := fun t => c155 h _x13 t
  have h2 : ¬ p 1 4 := fun t => c154 h t _x13
  have h3 : p 2 2 := Classical.byContradiction (fun t => c530 h _x10 t _x6 _x13 _x16 _x29 _x31 _x39)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c469 h _x25 _x30 t _x10 h1 h0 _x15)
  have h5 : ¬ p 2 3 := fun t => c253 h h3 t _x20
  have h6 : ¬ p 0 3 := fun t => c427 h h4 t
  exact c485 h _x30 h2 _x10 _x36 h6 h5 _x16
theorem c541 (_x19 : ¬ p 2 4) (_x24 : ¬ q 0 3) (_x41 : q 4 6) (_x25 : q 0 4) (_x26 : q 0 5) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 0 := fun t => c534 h t _x19 _x24 _x25 _x26 _x29 _x30 _x31 _x32 _x36 _x39 _x41
  have h1 : ¬ p 1 1 := fun t => c508 h t h0 _x19 _x30 _x36
  have h2 : p 1 5 := Classical.byContradiction (fun t => c537 h t h0 _x19 _x24 _x25 _x29 _x30 _x31 _x32 _x36 _x39 _x41)
  have h3 : ¬ p 1 4 := fun t => c154 h t h2
  have h4 : ¬ p 0 5 := fun t => c538 h t h2 h1 h0 _x19 _x29 _x31 _x32 _x36
  have h5 : p 2 5 := Classical.byContradiction (fun t => c489 h _x29 _x39 h4 t _x19 h3 h1)
  have h6 : ¬ p 2 6 := fun t => c267 h h5 t
  have h7 : ¬ p 2 1 := fun t => c539 h t h5 h4 h2 h1 h0 _x25 _x31 _x39
  have h8 : p 1 2 := Classical.byContradiction (fun t => c540 h t h7 h5 h4 h2 h0 _x25 _x29 _x30 _x31 _x36 _x39)
  have h9 : ¬ p 1 0 := fun t => c122 h t h8 h2
  have h10 : ¬ p 1 3 := fun t => c141 h h8 t h2
  have h11 : p 0 4 := Classical.byContradiction (fun t => c455 h h9 h10 _x29 _x30 t h6 h0)
  have h12 : p 0 3 := Classical.byContradiction (fun t => c382 h h9 h1 _x31 h4 t _x39 h6 h0)
  exact c431 h h12 h11
theorem c542 (_x6 : ¬ p 0 5) (_x13 : p 1 5) (_x15 : ¬ p 2 0) (_x16 : ¬ p 2 1) (_x20 : ¬ p 2 5) (_x18 : ¬ p 2 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 1 4 := fun t => c154 h t _x13
  have h1 : p 1 2 := Classical.byContradiction (fun t => c484 h _x30 h0 t _x36 _x6 _x20 _x16)
  have h2 : ¬ p 1 0 := fun t => c122 h t h1 _x13
  have h3 : ¬ p 1 1 := fun t => c132 h t h1 _x13
  exact c478 h h2 h3 _x31 _x6 _x39 _x18 _x15
theorem c543 (_x13 : p 1 5) (_x15 : ¬ p 2 0) (_x17 : ¬ p 2 2) (_x16 : ¬ p 2 1) (_x20 : ¬ p 2 5) (_x18 : ¬ p 2 3) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 1 4 := fun t => c154 h t _x13
  have h1 : ¬ p 1 6 := fun t => c155 h _x13 t
  have h2 : p 0 5 := Classical.byContradiction (fun t => c542 h t _x13 _x15 _x16 _x20 _x18 _x30 _x31 _x36 _x39)
  have h3 : ¬ p 0 3 := fun t => c432 h t h2
  have h4 : ¬ p 0 4 := fun t => c434 h t h2
  exact c358 h _x29 h3 h4 h0 h1 _x36 _x17 _x16
theorem c544 (_x6 : p 0 5) (_x13 : ¬ p 1 5) (_x15 : ¬ p 2 0) (_x16 : ¬ p 2 1) (_x20 : ¬ p 2 5) (_x24 : ¬ q 0 3) (_x25 : q 0 4) (_x30 : q 1 4) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c429 h t _x6
  have h1 : p 1 6 := Classical.byContradiction (fun t => c513 h _x6 t _x20 _x16 _x13 _x30 _x36)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c476 h _x25 _x30 h0 t _x13 _x20 _x15)
  exact c185 h h2 h1 _x24
theorem c545 (_x15 : ¬ p 2 0) (_x17 : ¬ p 2 2) (_x16 : ¬ p 2 1) (_x20 : ¬ p 2 5) (_x18 : ¬ p 2 3) (_x24 : ¬ q 0 3) (_x25 : q 0 4) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 1 5 := fun t => c543 h t _x15 _x17 _x16 _x20 _x18 _x29 _x30 _x31 _x36 _x39
  have h1 : ¬ p 0 5 := fun t => c544 h t h0 _x15 _x16 _x20 _x24 _x25 _x30 _x36
  have h2 : p 1 2 := Classical.byContradiction (fun t => c472 h _x30 _x41 h1 h0 t _x17 _x16)
  have h3 : ¬ p 1 1 := fun t => c151 h t h2
  have h4 : ¬ p 1 6 := fun t => c185 h h2 t _x24
  have h5 : p 0 2 := Classical.byContradiction (fun t => c386 h _x31 h1 t _x17 _x18 _x39 h4 h3)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c371 h _x30 t h1 _x20 _x17 _x36 h4 h3)
  exact c428 h h5 h6
theorem c546 (_x6 : ¬ p 0 5) (_x13 : ¬ p 1 5) (_x17 : ¬ p 2 2) (_x16 : ¬ p 2 1) (_x20 : ¬ p 2 5) (_x18 : ¬ p 2 3) (_x24 : ¬ q 0 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c472 h _x30 _x41 _x6 _x13 t _x17 _x16)
  have h1 : ¬ p 1 1 := fun t => c151 h t h0
  have h2 : ¬ p 1 6 := fun t => c185 h h0 t _x24
  have h3 : p 0 2 := Classical.byContradiction (fun t => c386 h _x31 _x6 t _x17 _x18 _x39 h2 h1)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c371 h _x30 t _x6 _x20 _x17 _x36 h2 h1)
  exact c428 h h3 h4
theorem c547 (_x13 : ¬ p 1 5) (_x17 : ¬ p 2 2) (_x41 : q 4 6) (_x16 : ¬ p 2 1) (_x20 : ¬ p 2 5) (_x18 : ¬ p 2 3) (_x24 : ¬ q 0 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c546 h t _x13 _x17 _x16 _x20 _x18 _x24 _x30 _x31 _x36 _x39 _x41)
  have h1 : ¬ p 0 3 := fun t => c432 h t h0
  have h2 : p 1 6 := Classical.byContradiction (fun t => c513 h h0 t _x20 _x16 _x13 _x30 _x36)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c492 h _x31 _x13 t _x36 h1 _x18 _x16)
  exact c185 h h3 h2 _x24
theorem c548 (_x17 : ¬ p 2 2) (_x16 : ¬ p 2 1) (_x41 : q 4 6) (_x20 : ¬ p 2 5) (_x18 : ¬ p 2 3) (_x24 : ¬ q 0 3) (_x25 : q 0 4) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : p 2 0 := Classical.byContradiction (fun t => c545 h t _x17 _x16 _x20 _x18 _x24 _x25 _x29 _x30 _x31 _x36 _x39 _x41)
  have h1 : ¬ p 2 6 := fun t => c268 h t h0
  have h2 : p 1 5 := Classical.byContradiction (fun t => c547 h t _x17 _x41 _x16 _x20 _x18 _x24 _x30 _x31 _x36 _x39)
  have h3 : ¬ p 1 6 := fun t => c155 h h2 t
  exact c519 h h2 h3 _x17 _x16 _x20 h1 _x25 _x29 _x30 _x36
theorem c549 (_x24 : ¬ q 0 3) (_x25 : q 0 4) (_x41 : q 4 6) (_x39 : q 3 6) (_x26 : q 0 5) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c541 h t _x24 _x41 _x25 _x26 _x29 _x30 _x31 _x32 _x36 _x39)
  have h1 : ¬ p 2 3 := fun t => c265 h t h0
  have h2 : ¬ p 2 5 := fun t => c266 h h0 t
  have h3 : ¬ p 2 1 := fun t => c286 h t h0 _x24
  have h4 : ¬ p 2 2 := fun t => c319 h t h0 _x24
  exact c548 h h4 h3 _x41 h2 h1 _x24 _x25 _x29 _x30 _x31 _x36 _x39
theorem c550 (_x25 : q 0 4) (_x26 : q 0 5) (_x41 : q 4 6) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x35 : q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ q 0 3 := fun t => c529 h t _x25 _x26 _x29 _x30 _x31 _x32 _x35 _x36 _x39 _x41
  exact c549 h h0 _x25 _x41 _x39 _x26 _x29 _x30 _x31 _x32 _x36
theorem c551 (_x17 : ¬ p 2 2) (_x18 : ¬ p 2 3) (_x20 : ¬ p 2 5) (_x16 : ¬ p 2 1) (_x24 : ¬ q 0 3) (_x25 : ¬ q 0 4) (_x30 : q 1 4) (_x31 : q 1 5) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c547 h t _x17 _x41 _x16 _x20 _x18 _x24 _x30 _x31 _x36 _x39)
  have h1 : ¬ p 1 4 := fun t => c154 h t h0
  have h2 : ¬ p 1 1 := fun t => c176 h t h0 _x25
  have h3 : ¬ p 1 3 := fun t => c211 h t h0 _x25
  have h4 : p 0 3 := Classical.byContradiction (fun t => c494 h _x31 _x20 _x17 _x36 t h3 h2)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c483 h _x30 h1 h3 _x39 t _x17 _x16)
  exact c427 h h5 h4
theorem c552 (_x13 : p 1 5) (_x19 : ¬ p 2 4) (_x20 : ¬ p 2 5) (_x16 : ¬ p 2 1) (_x25 : ¬ q 0 4) (_x29 : q 1 3) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 1 4 := fun t => c154 h t _x13
  have h1 : ¬ p 1 1 := fun t => c176 h t _x13 _x25
  have h2 : ¬ p 1 3 := fun t => c211 h t _x13 _x25
  have h3 : p 0 5 := Classical.byContradiction (fun t => c489 h _x29 _x39 t _x20 _x19 h0 h1)
  exact c516 h h3 h2 _x16 h0 _x19 _x32 _x36
theorem c553 (_x6 : p 0 5) (_x13 : ¬ p 1 5) (_x19 : ¬ p 2 4) (_x21 : ¬ p 2 6) (_x24 : ¬ q 0 3) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x36 : q 2 6) : False := by
  have h0 : p 2 0 := Classical.byContradiction (fun t => c526 h _x6 _x13 t _x19 _x21 _x29 _x30 _x31 _x36)
  exact c533 h _x6 _x13 h0 _x19 _x24 _x29 _x31 _x36
theorem c554 (_x10 : ¬ p 1 2) (_x6 : ¬ p 0 5) (_x13 : ¬ p 1 5) (_x21 : ¬ p 2 6) (_x18 : ¬ p 2 3) (_x16 : ¬ p 2 1) (_x30 : q 1 4) (_x31 : q 1 5) (_x36 : q 2 6) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c374 h _x30 t _x6 _x13 _x10 _x36 _x21 _x16)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c492 h _x31 _x13 _x10 _x36 t _x18 _x16)
  exact c431 h h1 h0
theorem c555 (_x18 : ¬ p 2 3) (_x20 : ¬ p 2 5) (_x16 : ¬ p 2 1) (_x24 : ¬ q 0 3) (_x25 : ¬ q 0 4) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : p 2 2 := Classical.byContradiction (fun t => c551 h t _x18 _x20 _x16 _x24 _x25 _x30 _x31 _x36 _x39 _x41)
  have h1 : ¬ p 2 6 := fun t => c297 h h0 t _x24
  have h2 : ¬ p 2 4 := fun t => c319 h h0 t _x24
  have h3 : ¬ p 1 5 := fun t => c552 h t h2 _x20 _x16 _x25 _x29 _x32 _x36 _x39
  have h4 : ¬ p 0 5 := fun t => c553 h t h3 h2 h1 _x24 _x29 _x30 _x31 _x36
  have h5 : p 1 2 := Classical.byContradiction (fun t => c554 h t h4 h3 h1 _x18 _x16 _x30 _x31 _x36)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c457 h _x29 _x39 h4 h3 t h2 _x16)
  exact c207 h h5 h6 _x24
theorem c556 (_x20 : ¬ p 2 5) (_x16 : ¬ p 2 1) (_x41 : q 4 6) (_x24 : ¬ q 0 3) (_x25 : ¬ q 0 4) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c555 h t _x20 _x16 _x24 _x25 _x29 _x30 _x31 _x32 _x36 _x39 _x41)
  have h1 : ¬ p 2 2 := fun t => c264 h t h0
  have h2 : ¬ p 2 4 := fun t => c265 h h0 t
  have h3 : ¬ p 2 6 := fun t => c303 h h0 t _x25
  have h4 : ¬ p 1 5 := fun t => c552 h t h2 _x20 _x16 _x25 _x29 _x32 _x36 _x39
  have h5 : ¬ p 0 5 := fun t => c553 h t h4 h2 h3 _x24 _x29 _x30 _x31 _x36
  have h6 : p 1 2 := Classical.byContradiction (fun t => c472 h _x30 _x41 h5 h4 t h1 _x16)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c457 h _x29 _x39 h5 h4 t h2 _x16)
  exact c207 h h6 h7 _x24
theorem c557 (_x13 : ¬ p 1 5) (_x17 : ¬ p 2 2) (_x21 : ¬ p 2 6) (_x19 : ¬ p 2 4) (_x16 : ¬ p 2 1) (_x24 : ¬ q 0 3) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 0 5 := fun t => c553 h t _x13 _x19 _x21 _x24 _x29 _x30 _x31 _x36
  have h1 : p 1 2 := Classical.byContradiction (fun t => c472 h _x30 _x41 h0 _x13 t _x17 _x16)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c457 h _x29 _x39 h0 _x13 t _x19 _x16)
  exact c207 h h1 h2 _x24
theorem c558 (_x17 : ¬ p 2 2) (_x21 : ¬ p 2 6) (_x19 : ¬ p 2 4) (_x16 : ¬ p 2 1) (_x24 : ¬ q 0 3) (_x25 : ¬ q 0 4) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c557 h t _x17 _x21 _x19 _x16 _x24 _x29 _x30 _x31 _x36 _x39 _x41)
  have h1 : ¬ p 1 4 := fun t => c154 h t h0
  have h2 : ¬ p 1 6 := fun t => c155 h h0 t
  have h3 : ¬ p 1 3 := fun t => c211 h t h0 _x25
  have h4 : p 0 2 := Classical.byContradiction (fun t => c483 h _x30 h1 h3 _x39 t _x17 _x16)
  have h5 : ¬ p 0 3 := fun t => c427 h h4 t
  have h6 : ¬ p 0 4 := fun t => c428 h h4 t
  exact c358 h _x29 h5 h6 h1 h2 _x36 _x17 _x16
theorem c559 (_x13 : p 1 5) (_x9 : ¬ p 1 1) (_x15 : ¬ p 2 0) (_x18 : ¬ p 2 3) (_x21 : ¬ p 2 6) (_x19 : ¬ p 2 4) (_x16 : ¬ p 2 1) (_x25 : ¬ q 0 4) (_x26 : q 0 5) (_x29 : q 1 3) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 1 4 := fun t => c154 h t _x13
  have h1 : ¬ p 1 3 := fun t => c211 h t _x13 _x25
  have h2 : ¬ p 0 5 := fun t => c538 h t _x13 _x9 _x15 _x19 _x29 _x31 _x32 _x36
  have h3 : p 0 4 := Classical.byContradiction (fun t => c460 h _x26 _x31 t h0 h1 _x18 _x15)
  have h4 : p 1 0 := Classical.byContradiction (fun t => c478 h t _x9 _x31 h2 _x39 _x18 _x15)
  have h5 : ¬ p 0 2 := fun t => c428 h t h3
  have h6 : ¬ p 1 2 := fun t => c122 h h4 t _x13
  exact c383 h _x31 h2 h5 h6 h1 _x39 _x21 _x16
theorem c560 (_x16 : ¬ p 2 1) (_x24 : ¬ q 0 3) (_x25 : ¬ q 0 4) (_x26 : q 0 5) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c556 h t _x16 _x41 _x24 _x25 _x29 _x30 _x31 _x32 _x36 _x39)
  have h1 : ¬ p 2 4 := fun t => c266 h t h0
  have h2 : ¬ p 2 6 := fun t => c267 h h0 t
  have h3 : ¬ p 2 3 := fun t => c323 h t h0 _x25
  have h4 : p 2 2 := Classical.byContradiction (fun t => c558 h t h2 h1 _x16 _x24 _x25 _x29 _x30 _x31 _x36 _x39 _x41)
  have h5 : ¬ p 2 0 := fun t => c234 h t h4 h0
  have h6 : ¬ p 1 1 := fun t => c508 h t h5 h1 _x30 _x36
  have h7 : ¬ p 1 5 := fun t => c559 h t h6 h5 h3 h2 h1 _x16 _x25 _x26 _x29 _x31 _x32 _x36 _x39
  have h8 : ¬ p 0 5 := fun t => c553 h t h7 h1 h2 _x24 _x29 _x30 _x31 _x36
  have h9 : p 1 4 := Classical.byContradiction (fun t => c457 h _x29 _x39 h8 h7 t h1 _x16)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c554 h t h8 h7 h2 h3 _x16 _x30 _x31 _x36)
  exact c207 h h10 h9 _x24
theorem c561 (_x13 : ¬ p 1 5) (_x9 : ¬ p 1 1) (_x21 : ¬ p 2 6) (_x20 : ¬ p 2 5) (_x19 : ¬ p 2 4) (_x17 : ¬ p 2 2) (_x24 : ¬ q 0 3) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 5 := fun t => c553 h t _x13 _x19 _x21 _x24 _x29 _x30 _x31 _x36
  have h1 : p 1 4 := Classical.byContradiction (fun t => c489 h _x29 _x39 h0 _x20 _x19 t _x9)
  have h2 : ¬ p 1 3 := fun t => c153 h t h1
  have h3 : p 0 3 := Classical.byContradiction (fun t => c494 h _x31 _x20 _x17 _x36 t h2 _x9)
  have h4 : ¬ p 0 2 := fun t => c427 h t h3
  have h5 : ¬ p 0 4 := fun t => c431 h h3 t
  exact c372 h _x30 h5 h4 _x36 _x21 _x20 _x13 _x9
theorem c562 (_x24 : ¬ q 0 3) (_x25 : ¬ q 0 4) (_x41 : q 4 6) (_x26 : q 0 5) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : p 2 1 := Classical.byContradiction (fun t => c560 h t _x24 _x25 _x26 _x29 _x30 _x31 _x32 _x36 _x39 _x41)
  have h1 : ¬ p 2 0 := fun t => c262 h t h0
  have h2 : ¬ p 2 2 := fun t => c263 h h0 t
  have h3 : ¬ p 2 4 := fun t => c286 h h0 t _x24
  have h4 : ¬ p 2 5 := fun t => c288 h h0 t _x25
  have h5 : ¬ p 2 6 := fun t => c336 h t h0 _x24
  have h6 : ¬ p 1 1 := fun t => c508 h t h1 h3 _x30 _x36
  have h7 : p 1 5 := Classical.byContradiction (fun t => c561 h t h6 h5 h4 h3 h2 _x24 _x29 _x30 _x31 _x36 _x39)
  have h8 : ¬ p 1 4 := fun t => c154 h t h7
  have h9 : ¬ p 0 5 := fun t => c538 h t h7 h6 h1 h3 _x29 _x31 _x32 _x36
  exact c489 h _x29 _x39 h9 h4 h3 h8 h6
theorem c563 (_x13 : p 1 5) (_x16 : p 2 1) (_x24 : q 0 3) (_x25 : ¬ q 0 4) (_x31 : q 1 5) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 5 := fun t => c288 h _x16 t _x25
  have h1 : ¬ p 2 2 := fun t => c263 h _x16 t
  have h2 : ¬ p 2 0 := fun t => c262 h t _x16
  have h3 : ¬ p 1 3 := fun t => c211 h t _x13 _x25
  have h4 : ¬ p 1 0 := fun t => c503 h t _x13 h1 h2 _x24 _x39
  exact c481 h h4 h3 _x39 _x31 h0 h2
theorem c564 (_x16 : p 2 1) (_x24 : q 0 3) (_x25 : ¬ q 0 4) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x35 : q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 6 := fun t => c507 h t _x24 _x29 _x30 _x31 _x36 _x39
  have h1 : ¬ p 2 0 := fun t => c262 h t _x16
  have h2 : ¬ p 2 5 := fun t => c288 h _x16 t _x25
  have h3 : p 2 4 := Classical.byContradiction (fun t => c527 h h1 t _x24 _x29 _x30 _x31 _x35 _x36 _x39)
  have h4 : ¬ p 2 3 := fun t => c265 h t h3
  have h5 : ¬ p 1 5 := fun t => c563 h t _x16 _x24 _x25 _x31 _x39
  have h6 : p 1 1 := Classical.byContradiction (fun t => c487 h _x24 _x39 t h5 h2 h1)
  have h7 : ¬ p 1 0 := fun t => c150 h t h6
  have h8 : ¬ p 1 2 := fun t => c151 h h6 t
  have h9 : ¬ p 1 6 := fun t => c225 h t h6 _x25
  have h10 : p 0 5 := Classical.byContradiction (fun t => c464 h _x24 _x29 t h2 h0 h9 h7)
  have h11 : p 0 3 := Classical.byContradiction (fun t => c493 h h7 h8 _x36 _x32 t h4 h1)
  exact c432 h h11 h10
theorem c565 (_x13 : ¬ p 1 5) (_x20 : ¬ p 2 5) (_x16 : ¬ p 2 1) (_x24 : q 0 3) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 1 6 := fun t => c501 h t _x16 _x20 _x24 _x39
  have h1 : ¬ p 2 6 := fun t => c507 h t _x24 _x29 _x30 _x31 _x36 _x39
  have h2 : p 1 0 := Classical.byContradiction (fun t => c491 h _x24 _x39 _x16 _x20 _x13 t)
  have h3 : ¬ p 0 5 := fun t => c513 h t h0 _x20 _x16 _x13 _x30 _x36
  have h4 : ¬ p 1 1 := fun t => c150 h h2 t
  have h5 : p 2 0 := Classical.byContradiction (fun t => c462 h _x24 _x29 h3 _x13 h0 h1 t)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c514 h t h3 h5 _x13 h1 _x30 _x31 _x36 _x41)
  have h7 : ¬ p 1 4 := fun t => c121 h h2 h6 t
  have h8 : p 2 4 := Classical.byContradiction (fun t => c457 h _x29 _x39 h3 _x13 h7 t _x16)
  have h9 : ¬ p 2 3 := fun t => c265 h t h8
  have h10 : ¬ p 2 2 := fun t => c233 h h5 t h8
  have h11 : p 0 2 := Classical.byContradiction (fun t => c386 h _x31 h3 t h10 h9 _x39 h0 h4)
  have h12 : p 0 4 := Classical.byContradiction (fun t => c371 h _x30 t h3 _x20 h10 _x36 h0 h4)
  exact c428 h h11 h12
theorem c566 (_x17 : ¬ p 2 2) (_x11 : ¬ p 1 3) (_x9 : ¬ p 1 1) (_x12 : ¬ p 1 4) (_x20 : ¬ p 2 5) (_x16 : ¬ p 2 1) (_x30 : q 1 4) (_x31 : q 1 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c494 h _x31 _x20 _x17 _x36 t _x11 _x9)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c483 h _x30 _x12 _x11 _x39 t _x17 _x16)
  exact c427 h h1 h0
theorem c567 (_x20 : ¬ p 2 5) (_x16 : ¬ p 2 1) (_x25 : ¬ q 0 4) (_x26 : q 0 5) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : q 0 3 := Classical.byContradiction (fun t => c562 h t _x25 _x41 _x26 _x29 _x30 _x31 _x32 _x36 _x39)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c565 h t _x20 _x16 h0 _x29 _x30 _x31 _x36 _x39 _x41)
  have h2 : ¬ p 1 4 := fun t => c154 h t h1
  have h3 : ¬ p 1 1 := fun t => c176 h t h1 _x25
  have h4 : ¬ p 1 3 := fun t => c211 h t h1 _x25
  have h5 : p 2 4 := Classical.byContradiction (fun t => c552 h h1 t _x20 _x16 _x25 _x29 _x32 _x36 _x39)
  have h6 : ¬ p 2 3 := fun t => c265 h t h5
  have h7 : p 2 2 := Classical.byContradiction (fun t => c566 h t h4 h3 h2 _x20 _x16 _x30 _x31 _x36 _x39)
  have h8 : ¬ p 2 0 := fun t => c233 h t h7 h5
  have h9 : p 0 5 := Classical.byContradiction (fun t => c542 h t h1 h8 _x16 _x20 h6 _x30 _x31 _x36 _x39)
  have h10 : p 0 4 := Classical.byContradiction (fun t => c460 h _x26 _x31 t h2 h4 h6 h8)
  exact c434 h h10 h9
theorem c568 (_x13 : p 1 5) (_x17 : ¬ p 2 2) (_x19 : ¬ p 2 4) (_x16 : ¬ p 2 1) (_x24 : q 0 3) (_x25 : ¬ q 0 4) (_x29 : q 1 3) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 1 4 := fun t => c154 h t _x13
  have h1 : ¬ p 1 3 := fun t => c211 h t _x13 _x25
  have h2 : p 1 0 := Classical.byContradiction (fun t => c490 h _x24 _x39 _x16 _x19 h0 t)
  have h3 : ¬ p 0 5 := fun t => c516 h t h1 _x16 h0 _x19 _x32 _x36
  have h4 : ¬ p 1 2 := fun t => c122 h h2 t _x13
  exact c530 h h4 _x17 h3 _x13 _x16 _x29 _x31 _x39
theorem c569 (_x12 : ¬ p 1 4) (_x13 : ¬ p 1 5) (_x18 : ¬ p 2 3) (_x19 : ¬ p 2 4) (_x16 : ¬ p 2 1) (_x24 : q 0 3) (_x29 : q 1 3) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c457 h _x29 _x39 t _x13 _x12 _x19 _x16)
  have h1 : p 1 0 := Classical.byContradiction (fun t => c490 h _x24 _x39 _x16 _x19 _x12 t)
  have h2 : ¬ p 0 2 := fun t => c429 h t h0
  have h3 : ¬ p 0 3 := fun t => c432 h t h0
  have h4 : ¬ p 1 1 := fun t => c150 h h1 t
  exact c407 h _x32 _x36 h2 h3 _x18 _x19 _x12 h4
theorem c570 (_x6 : p 0 5) (_x11 : ¬ p 1 3) (_x13 : ¬ p 1 5) (_x18 : ¬ p 2 3) (_x19 : ¬ p 2 4) (_x16 : ¬ p 2 1) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c429 h t _x6
  have h1 : ¬ p 0 3 := fun t => c432 h t _x6
  have h2 : ¬ p 0 4 := fun t => c434 h t _x6
  have h3 : p 1 2 := Classical.byContradiction (fun t => c492 h _x31 _x13 t _x36 h1 _x18 _x16)
  have h4 : p 1 1 := Classical.byContradiction (fun t => c412 h _x32 _x36 h0 h2 _x19 _x18 _x11 t)
  exact c151 h h4 h3
theorem c571 (_x26 : q 0 5) (_x29 : q 1 3) (_x41 : q 4 6) (_x39 : q 3 6) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x35 : q 2 5) (_x36 : q 2 6) : False := by
  have h0 : ¬ q 0 4 := fun t => c550 h t _x26 _x41 _x29 _x30 _x31 _x32 _x35 _x36 _x39
  have h1 : q 0 3 := Classical.byContradiction (fun t => c562 h t h0 _x41 _x26 _x29 _x30 _x31 _x32 _x36 _x39)
  have h2 : ¬ p 2 6 := fun t => c507 h t h1 _x29 _x30 _x31 _x36 _x39
  have h3 : ¬ p 2 1 := fun t => c564 h t h1 h0 _x29 _x30 _x31 _x32 _x35 _x36 _x39
  have h4 : p 2 5 := Classical.byContradiction (fun t => c567 h t h3 h0 _x26 _x29 _x30 _x31 _x32 _x36 _x39 _x41)
  have h5 : ¬ p 2 4 := fun t => c266 h t h4
  have h6 : ¬ p 2 3 := fun t => c323 h t h4 h0
  have h7 : p 2 0 := Classical.byContradiction (fun t => c527 h t h5 h1 _x29 _x30 _x31 _x35 _x36 _x39)
  have h8 : ¬ p 2 2 := fun t => c234 h h7 t h4
  have h9 : ¬ p 1 5 := fun t => c568 h t h8 h5 h3 h1 h0 _x29 _x31 _x32 _x36 _x39
  have h10 : p 1 4 := Classical.byContradiction (fun t => c569 h t h9 h6 h5 h3 h1 _x29 _x32 _x36 _x39)
  have h11 : ¬ p 1 3 := fun t => c153 h t h10
  have h12 : ¬ p 0 5 := fun t => c570 h t h11 h9 h6 h5 h3 _x31 _x32 _x36
  have h13 : p 1 2 := Classical.byContradiction (fun t => c514 h t h12 h7 h9 h2 _x30 _x31 _x36 _x41)
  have h14 : ¬ p 1 1 := fun t => c151 h t h13
  have h15 : ¬ p 1 0 := fun t => c121 h t h13 h10
  have h16 : ¬ p 1 6 := fun t => c144 h h13 h10 t
  have h17 : p 0 4 := Classical.byContradiction (fun t => c466 h _x26 _x31 t h5 h6 h11 h15)
  have h18 : p 0 2 := Classical.byContradiction (fun t => c386 h _x31 h12 t h8 h6 _x39 h16 h14)
  exact c428 h h18 h17
theorem c572 (_x24 : q 0 3) (_x18 : ¬ p 2 3) (_x13 : ¬ p 1 5) (_x20 : p 2 5) (_x16 : ¬ p 2 1) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x35 : q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 2 6 := fun t => c267 h _x20 t
  have h1 : ¬ p 2 4 := fun t => c266 h t _x20
  have h2 : ¬ q 0 5 := fun t => c571 h t _x29 _x41 _x39 _x30 _x31 _x32 _x35 _x36
  have h3 : p 2 0 := Classical.byContradiction (fun t => c527 h t h1 _x24 _x29 _x30 _x31 _x35 _x36 _x39)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c569 h t _x13 _x18 h1 _x16 _x24 _x29 _x32 _x36 _x39)
  have h5 : ¬ p 2 2 := fun t => c234 h h3 t _x20
  have h6 : ¬ p 1 3 := fun t => c153 h t h4
  have h7 : ¬ p 1 6 := fun t => c195 h h4 t h2
  have h8 : ¬ p 0 5 := fun t => c570 h t h6 _x13 _x18 h1 _x16 _x31 _x32 _x36
  have h9 : p 1 2 := Classical.byContradiction (fun t => c514 h t h8 h3 _x13 h0 _x30 _x31 _x36 _x41)
  have h10 : ¬ p 1 1 := fun t => c151 h t h9
  have h11 : p 0 2 := Classical.byContradiction (fun t => c386 h _x31 h8 t h5 _x18 _x39 h7 h10)
  have h12 : ¬ p 0 3 := fun t => c427 h h11 t
  have h13 : ¬ p 0 4 := fun t => c428 h h11 t
  exact c351 h _x29 h12 h13 h1 h0 h7 _x13 _x31
theorem c573 (_x18 : ¬ p 2 3) (_x13 : ¬ p 1 5) (_x20 : p 2 5) (_x16 : ¬ p 2 1) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x35 : q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 2 6 := fun t => c267 h _x20 t
  have h1 : ¬ p 2 4 := fun t => c266 h t _x20
  have h2 : ¬ q 0 3 := fun t => c572 h t _x18 _x13 _x20 _x16 _x29 _x30 _x31 _x32 _x35 _x36 _x39 _x41
  have h3 : ¬ p 0 5 := fun t => c553 h t _x13 h1 h0 h2 _x29 _x30 _x31 _x36
  have h4 : p 1 4 := Classical.byContradiction (fun t => c457 h _x29 _x39 h3 _x13 t h1 _x16)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c554 h t h3 _x13 h0 _x18 _x16 _x30 _x31 _x36)
  exact c207 h h5 h4 h2
theorem c574 (_x13 : ¬ p 1 5) (_x20 : p 2 5) (_x16 : ¬ p 2 1) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x35 : q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c266 h t _x20
  have h1 : p 2 3 := Classical.byContradiction (fun t => c573 h t _x13 _x20 _x16 _x29 _x30 _x31 _x32 _x35 _x36 _x39 _x41)
  have h2 : ¬ p 2 0 := fun t => c237 h t h1 _x20
  have h3 : q 0 4 := Classical.byContradiction (fun t => c323 h h1 _x20 t)
  have h4 : ¬ q 0 3 := fun t => c527 h h2 h0 t _x29 _x30 _x31 _x35 _x36 _x39
  exact c537 h _x13 h2 h0 h4 h3 _x29 _x30 _x31 _x32 _x36 _x39 _x41
theorem c575 (_x18 : p 2 3) (_x25 : q 0 4) (_x13 : p 1 5) (_x20 : p 2 5) (_x16 : ¬ p 2 1) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 1 4 := fun t => c154 h t _x13
  have h1 : ¬ p 2 6 := fun t => c267 h _x20 t
  have h2 : ¬ p 2 4 := fun t => c266 h t _x20
  have h3 : ¬ p 2 0 := fun t => c237 h t _x18 _x20
  have h4 : ¬ p 2 2 := fun t => c264 h t _x18
  have h5 : ¬ p 1 1 := fun t => c508 h t h3 h2 _x30 _x36
  have h6 : ¬ p 0 5 := fun t => c538 h t _x13 h5 h3 h2 _x29 _x31 _x32 _x36
  have h7 : p 1 2 := Classical.byContradiction (fun t => c530 h t h4 h6 _x13 _x16 _x29 _x31 _x39)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c385 h _x25 h0 h5 _x31 h6 t h4 h3)
  have h9 : ¬ p 1 0 := fun t => c122 h t h7 _x13
  have h10 : ¬ p 0 3 := fun t => c427 h h8 t
  exact c382 h h9 h5 _x31 h6 h10 _x39 h1 h3
theorem c576 (_x15 : ¬ p 2 0) (_x25 : q 0 4) (_x13 : p 1 5) (_x20 : p 2 5) (_x16 : ¬ p 2 1) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 3 := fun t => c575 h t _x25 _x13 _x20 _x16 _x29 _x30 _x31 _x32 _x36 _x39
  have h1 : ¬ p 2 4 := fun t => c266 h t _x20
  have h2 : ¬ p 1 1 := fun t => c508 h t _x15 h1 _x30 _x36
  have h3 : ¬ p 0 5 := fun t => c538 h t _x13 h2 _x15 h1 _x29 _x31 _x32 _x36
  have h4 : p 1 0 := Classical.byContradiction (fun t => c478 h t h2 _x31 h3 _x39 h0 _x15)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c540 h t _x16 _x20 h3 _x13 _x15 _x25 _x29 _x30 _x31 _x36 _x39)
  exact c122 h h4 h5 _x13
theorem c577 (_x8 : ¬ p 1 0) (_x17 : ¬ p 2 2) (_x18 : ¬ p 2 3) (_x25 : q 0 4) (_x14 : ¬ p 1 6) (_x21 : ¬ p 2 6) (_x30 : q 1 4) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c465 h _x25 _x30 t _x18 _x21 _x14 _x8)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c474 h _x25 _x30 t _x17 _x21 _x14 _x8)
  exact c427 h h1 h0
theorem c578 (_x25 : q 0 4) (_x13 : p 1 5) (_x20 : p 2 5) (_x16 : ¬ p 2 1) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 1 6 := fun t => c155 h _x13 t
  have h1 : ¬ p 1 4 := fun t => c154 h t _x13
  have h2 : ¬ p 2 6 := fun t => c267 h _x20 t
  have h3 : ¬ p 2 4 := fun t => c266 h t _x20
  have h4 : ¬ p 2 3 := fun t => c575 h t _x25 _x13 _x20 _x16 _x29 _x30 _x31 _x32 _x36 _x39
  have h5 : p 2 0 := Classical.byContradiction (fun t => c576 h t _x25 _x13 _x20 _x16 _x29 _x30 _x31 _x32 _x36 _x39)
  have h6 : ¬ p 2 2 := fun t => c234 h h5 t _x20
  have h7 : p 1 0 := Classical.byContradiction (fun t => c577 h t h6 h4 _x25 h0 h2 _x30)
  have h8 : ¬ p 1 2 := fun t => c122 h h7 t _x13
  have h9 : ¬ p 1 3 := fun t => c125 h h7 t _x13
  have h10 : p 0 5 := Classical.byContradiction (fun t => c530 h h8 h6 t _x13 _x16 _x29 _x31 _x39)
  exact c516 h h10 h9 _x16 h1 h3 _x32 _x36
theorem c579 (_x17 : ¬ p 2 2) (_x25 : ¬ q 0 4) (_x13 : p 1 5) (_x21 : ¬ p 2 6) (_x19 : ¬ p 2 4) (_x16 : ¬ p 2 1) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : q 0 3 := Classical.byContradiction (fun t => c558 h _x17 _x21 _x19 _x16 t _x25 _x29 _x30 _x31 _x36 _x39 _x41)
  exact c568 h _x13 _x17 _x19 _x16 h0 _x25 _x29 _x31 _x32 _x36 _x39
theorem c580 (_x20 : p 2 5) (_x16 : ¬ p 2 1) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x35 : q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c266 h t _x20
  have h1 : ¬ p 2 6 := fun t => c267 h _x20 t
  have h2 : p 1 5 := Classical.byContradiction (fun t => c574 h t _x20 _x16 _x29 _x30 _x31 _x32 _x35 _x36 _x39 _x41)
  have h3 : ¬ p 1 4 := fun t => c154 h t h2
  have h4 : ¬ q 0 4 := fun t => c578 h t h2 _x20 _x16 _x29 _x30 _x31 _x32 _x36 _x39
  have h5 : ¬ p 2 3 := fun t => c323 h t _x20 h4
  have h6 : ¬ p 1 1 := fun t => c176 h t h2 h4
  have h7 : ¬ p 1 3 := fun t => c211 h t h2 h4
  have h8 : ¬ p 0 5 := fun t => c516 h t h7 _x16 h3 h0 _x32 _x36
  have h9 : p 2 2 := Classical.byContradiction (fun t => c579 h t h4 h2 h1 h0 _x16 _x29 _x30 _x31 _x32 _x36 _x39 _x41)
  have h10 : ¬ p 2 0 := fun t => c234 h t h9 _x20
  have h11 : p 1 0 := Classical.byContradiction (fun t => c478 h t h6 _x31 h8 _x39 h5 h10)
  have h12 : ¬ p 1 2 := fun t => c122 h h11 t h2
  have h13 : p 0 2 := Classical.byContradiction (fun t => c383 h _x31 h8 t h12 h7 _x39 h1 _x16)
  have h14 : p 0 3 := Classical.byContradiction (fun t => c485 h _x30 h3 h12 _x36 t h5 _x16)
  exact c427 h h13 h14
theorem c581 (_x25 : ¬ q 0 4) (_x13 : p 1 5) (_x20 : ¬ p 2 5) (_x16 : ¬ p 2 1) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 1 4 := fun t => c154 h t _x13
  have h1 : ¬ p 1 1 := fun t => c176 h t _x13 _x25
  have h2 : ¬ p 1 3 := fun t => c211 h t _x13 _x25
  have h3 : p 2 4 := Classical.byContradiction (fun t => c552 h _x13 t _x20 _x16 _x25 _x29 _x32 _x36 _x39)
  have h4 : p 2 2 := Classical.byContradiction (fun t => c566 h t h2 h1 h0 _x20 _x16 _x30 _x31 _x36 _x39)
  have h5 : ¬ p 2 3 := fun t => c265 h t h3
  have h6 : ¬ p 2 0 := fun t => c233 h t h4 h3
  have h7 : p 0 5 := Classical.byContradiction (fun t => c542 h t _x13 h6 _x16 _x20 h5 _x30 _x31 _x36 _x39)
  have h8 : ¬ p 0 2 := fun t => c429 h t h7
  have h9 : ¬ p 0 4 := fun t => c434 h t h7
  exact c414 h _x32 _x36 h8 h9 h0 h2 h5 _x16
theorem c582 (_x18 : ¬ p 2 3) (_x15 : ¬ p 2 0) (_x13 : p 1 5) (_x20 : ¬ p 2 5) (_x16 : ¬ p 2 1) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 1 4 := fun t => c154 h t _x13
  have h1 : p 0 5 := Classical.byContradiction (fun t => c542 h t _x13 _x15 _x16 _x20 _x18 _x30 _x31 _x36 _x39)
  have h2 : ¬ p 0 2 := fun t => c429 h t h1
  have h3 : ¬ p 0 3 := fun t => c432 h t h1
  have h4 : ¬ p 0 4 := fun t => c434 h t h1
  have h5 : p 1 2 := Classical.byContradiction (fun t => c485 h _x30 h0 t _x36 h3 _x18 _x16)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c414 h _x32 _x36 h2 h4 h0 t _x18 _x16)
  exact c141 h h5 h6 _x13
theorem c583 (_x15 : ¬ p 2 0) (_x13 : p 1 5) (_x20 : ¬ p 2 5) (_x16 : ¬ p 2 1) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 1 4 := fun t => c154 h t _x13
  have h1 : p 2 3 := Classical.byContradiction (fun t => c582 h t _x15 _x13 _x20 _x16 _x30 _x31 _x32 _x36 _x39)
  have h2 : ¬ p 2 4 := fun t => c265 h h1 t
  have h3 : ¬ p 1 1 := fun t => c508 h t _x15 h2 _x30 _x36
  have h4 : p 0 5 := Classical.byContradiction (fun t => c489 h _x29 _x39 t _x20 h2 h0 h3)
  exact c538 h h4 _x13 h3 _x15 h2 _x29 _x31 _x32 _x36
theorem c584 (_x13 : p 1 5) (_x20 : ¬ p 2 5) (_x16 : ¬ p 2 1) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 1 4 := fun t => c154 h t _x13
  have h1 : ¬ p 1 6 := fun t => c155 h _x13 t
  have h2 : q 0 4 := Classical.byContradiction (fun t => c581 h t _x13 _x20 _x16 _x29 _x30 _x31 _x32 _x36 _x39)
  have h3 : p 2 0 := Classical.byContradiction (fun t => c583 h t _x13 _x20 _x16 _x29 _x30 _x31 _x32 _x36 _x39)
  have h4 : ¬ p 2 6 := fun t => c268 h t h3
  have h5 : p 0 5 := Classical.byContradiction (fun t => c518 h t _x13 h1 _x16 _x20 h4 h2 _x30 _x36)
  have h6 : ¬ p 0 3 := fun t => c432 h t h5
  have h7 : ¬ p 0 4 := fun t => c434 h t h5
  exact c350 h _x29 h6 h7 h0 h1 h4 _x20 _x31
theorem c585 (_x6 : p 0 5) (_x21 : ¬ p 2 6) (_x13 : ¬ p 1 5) (_x20 : ¬ p 2 5) (_x16 : ¬ p 2 1) (_x26 : ¬ q 0 5) (_x30 : q 1 4) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c429 h t _x6
  have h1 : ¬ p 0 4 := fun t => c434 h t _x6
  have h2 : p 1 6 := Classical.byContradiction (fun t => c513 h _x6 t _x20 _x16 _x13 _x30 _x36)
  have h3 : p 1 1 := Classical.byContradiction (fun t => c372 h _x30 h1 h0 _x36 _x21 _x20 _x13 t)
  exact c178 h h3 h2 _x26
theorem c586 (_x15 : p 2 0) (_x13 : ¬ p 1 5) (_x20 : ¬ p 2 5) (_x16 : ¬ p 2 1) (_x26 : ¬ q 0 5) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ q 0 3 := fun t => c565 h _x13 _x20 _x16 t _x29 _x30 _x31 _x36 _x39 _x41
  have h1 : ¬ p 2 6 := fun t => c268 h t _x15
  have h2 : ¬ p 0 5 := fun t => c585 h t h1 _x13 _x20 _x16 _x26 _x30 _x36
  have h3 : p 1 2 := Classical.byContradiction (fun t => c514 h t h2 _x15 _x13 h1 _x30 _x31 _x36 _x41)
  have h4 : ¬ p 1 1 := fun t => c151 h t h3
  have h5 : ¬ p 1 3 := fun t => c152 h h3 t
  have h6 : ¬ p 1 4 := fun t => c207 h h3 t h0
  have h7 : p 2 4 := Classical.byContradiction (fun t => c489 h _x29 _x39 h2 _x20 t h6 h4)
  have h8 : p 2 2 := Classical.byContradiction (fun t => c566 h t h5 h4 h6 _x20 _x16 _x30 _x31 _x36 _x39)
  exact c319 h h8 h7 h0
theorem c587 (_x16 : ¬ p 2 1) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x35 : q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ q 0 5 := fun t => c571 h t _x29 _x41 _x39 _x30 _x31 _x32 _x35 _x36
  have h1 : ¬ p 2 5 := fun t => c580 h t _x16 _x29 _x30 _x31 _x32 _x35 _x36 _x39 _x41
  have h2 : ¬ p 1 5 := fun t => c584 h t h1 _x16 _x29 _x30 _x31 _x32 _x36 _x39
  have h3 : ¬ q 0 3 := fun t => c565 h h2 h1 _x16 t _x29 _x30 _x31 _x36 _x39 _x41
  have h4 : q 0 4 := Classical.byContradiction (fun t => c556 h h1 _x16 _x41 h3 t _x29 _x30 _x31 _x32 _x36 _x39)
  have h5 : ¬ p 2 0 := fun t => c586 h t h2 h1 _x16 h0 _x29 _x30 _x31 _x36 _x39 _x41
  have h6 : p 2 4 := Classical.byContradiction (fun t => c537 h h2 h5 t h3 h4 _x29 _x30 _x31 _x32 _x36 _x39 _x41)
  have h7 : ¬ p 2 3 := fun t => c265 h t h6
  have h8 : ¬ p 2 2 := fun t => c319 h t h6 h3
  exact c548 h h8 _x16 _x41 h1 h7 h3 h4 _x29 _x30 _x31 _x36 _x39
theorem c588 (_x19 : p 2 4) (_x16 : p 2 1) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x35 : q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : q 0 3 := Classical.byContradiction (fun t => c286 h _x16 _x19 t)
  have h1 : ¬ q 0 4 := fun t => c524 h _x19 h0 t _x29 _x30 _x31 _x32 _x36 _x39
  exact c564 h _x16 h0 h1 _x29 _x30 _x31 _x32 _x35 _x36 _x39
theorem c589 (_x20 : ¬ p 2 5) (_x24 : ¬ q 0 3) (_x19 : ¬ p 2 4) (_x21 : ¬ p 2 6) (_x17 : ¬ p 2 2) (_x15 : ¬ p 2 0) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 1 1 := fun t => c508 h t _x15 _x19 _x30 _x36
  have h1 : p 1 5 := Classical.byContradiction (fun t => c561 h t h0 _x21 _x20 _x19 _x17 _x24 _x29 _x30 _x31 _x36 _x39)
  have h2 : ¬ p 1 4 := fun t => c154 h t h1
  have h3 : ¬ p 0 5 := fun t => c538 h t h1 h0 _x15 _x19 _x29 _x31 _x32 _x36
  exact c489 h _x29 _x39 h3 _x20 _x19 h2 h0
theorem c590 (_x29 : q 1 3) (_x30 : q 1 4) (_x41 : q 4 6) (_x39 : q 3 6) (_x36 : q 2 6) (_x31 : q 1 5) (_x32 : q 1 6) (_x35 : q 2 5) : False := by
  have h0 : ¬ q 0 5 := fun t => c571 h t _x29 _x41 _x39 _x30 _x31 _x32 _x35 _x36
  have h1 : p 2 1 := Classical.byContradiction (fun t => c587 h t _x29 _x30 _x31 _x32 _x35 _x36 _x39 _x41)
  have h2 : ¬ p 2 0 := fun t => c262 h t h1
  have h3 : ¬ p 2 2 := fun t => c263 h h1 t
  have h4 : ¬ p 2 6 := fun t => c290 h h1 t h0
  have h5 : ¬ p 2 4 := fun t => c588 h t h1 _x29 _x30 _x31 _x32 _x35 _x36 _x39
  have h6 : ¬ q 0 3 := fun t => c527 h h2 h5 t _x29 _x30 _x31 _x35 _x36 _x39
  have h7 : ¬ p 1 1 := fun t => c508 h t h2 h5 _x30 _x36
  have h8 : p 2 5 := Classical.byContradiction (fun t => c589 h t h6 h5 h4 h3 h2 _x29 _x30 _x31 _x32 _x36 _x39)
  have h9 : q 0 4 := Classical.byContradiction (fun t => c288 h h1 h8 t)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c537 h t h2 h5 h6 h9 _x29 _x30 _x31 _x32 _x36 _x39 _x41)
  have h11 : ¬ p 0 5 := fun t => c538 h t h10 h7 h2 h5 _x29 _x31 _x32 _x36
  exact c539 h h1 h8 h11 h10 h7 h2 h9 _x31 _x39
theorem c591 (_x13 : p 1 5) (_x20 : p 2 5) (_x25 : q 0 4) (_x9 : ¬ p 1 1) (_x19 : ¬ p 2 4) (_x16 : p 2 1) (_x3 : ¬ p 0 2) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 3 := fun t => c247 h _x16 t _x20
  have h1 : ¬ p 2 0 := fun t => c262 h t _x16
  have h2 : ¬ p 1 4 := fun t => c154 h t _x13
  have h3 : p 0 5 := Classical.byContradiction (fun t => c539 h _x16 _x20 t _x13 _x9 h1 _x25 _x31 _x39)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c407 h _x32 _x36 _x3 t h0 _x19 h2 _x9)
  exact c432 h h4 h3
theorem c592 (_x6 : p 0 5) (_x18 : ¬ p 2 3) (_x9 : ¬ p 1 1) (_x19 : ¬ p 2 4) (_x3 : ¬ p 0 2) (_x32 : q 1 6) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 0 3 := fun t => c432 h t _x6
  have h1 : ¬ p 0 4 := fun t => c434 h t _x6
  have h2 : p 1 4 := Classical.byContradiction (fun t => c407 h _x32 _x36 _x3 h0 _x18 _x19 t _x9)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c412 h _x32 _x36 _x3 h1 _x19 _x18 t _x9)
  exact c153 h h3 h2
theorem c593 (_x20 : p 2 5) (_x25 : q 0 4) (_x21 : ¬ p 2 6) (_x19 : ¬ p 2 4) (_x16 : p 2 1) (_x3 : ¬ p 0 2) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 0 := fun t => c262 h t _x16
  have h1 : ¬ p 1 1 := fun t => c508 h t h0 _x19 _x30 _x36
  have h2 : ¬ p 2 3 := fun t => c247 h _x16 t _x20
  have h3 : ¬ p 1 5 := fun t => c591 h t _x20 _x25 h1 _x19 _x16 _x3 _x31 _x32 _x36 _x39
  have h4 : ¬ p 0 5 := fun t => c592 h t h2 h1 _x19 _x3 _x32 _x36
  have h5 : p 1 6 := Classical.byContradiction (fun t => c473 h _x25 _x30 h4 h3 t _x21 h0)
  have h6 : p 1 0 := Classical.byContradiction (fun t => c478 h t h1 _x31 h4 _x39 h2 h0)
  exact c156 h h5 h6
theorem c594 (_x12 : p 1 4) (_x20 : ¬ p 2 5) (_x25 : q 0 4) (_x15 : ¬ p 2 0) (_x29 : ¬ q 1 3) (_x30 : q 1 4) : False := by
  have h0 : ¬ p 0 2 := fun t => c439 h t _x29
  have h1 : ¬ p 1 5 := fun t => c154 h _x12 t
  have h2 : ¬ p 1 2 := fun t => c182 h t _x12 _x29
  exact c476 h _x25 _x30 h0 h2 h1 _x20 _x15
theorem c595 (_x25 : q 0 4) (_x21 : ¬ p 2 6) (_x19 : ¬ p 2 4) (_x16 : p 2 1) (_x29 : ¬ q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 0 := fun t => c262 h t _x16
  have h1 : ¬ p 1 1 := fun t => c508 h t h0 _x19 _x30 _x36
  have h2 : ¬ p 2 2 := fun t => c263 h _x16 t
  have h3 : ¬ p 0 2 := fun t => c439 h t _x29
  have h4 : ¬ p 2 5 := fun t => c593 h t _x25 _x21 _x19 _x16 h3 _x30 _x31 _x32 _x36 _x39
  have h5 : ¬ p 1 4 := fun t => c594 h t h4 _x25 h0 _x29 _x30
  have h6 : p 0 5 := Classical.byContradiction (fun t => c385 h _x25 h5 h1 _x31 t h3 h2 h0)
  have h7 : ¬ p 0 3 := fun t => c432 h t h6
  have h8 : ¬ p 0 4 := fun t => c434 h t h6
  have h9 : p 1 3 := Classical.byContradiction (fun t => c494 h _x31 h4 h2 _x36 h7 t h1)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c372 h _x30 h8 h3 _x36 _x21 h4 t h1)
  have h11 : p 1 0 := Classical.byContradiction (fun t => c361 h t h1 _x30 h8 h3 _x36 _x21 h0)
  exact c125 h h11 h9 h10
theorem c596 (_x6 : p 0 5) (_x20 : ¬ p 2 5) (_x21 : ¬ p 2 6) (_x9 : ¬ p 1 1) (_x16 : p 2 1) (_x3 : ¬ p 0 2) (_x30 : q 1 4) (_x31 : q 1 5) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 2 2 := fun t => c263 h _x16 t
  have h1 : ¬ p 2 0 := fun t => c262 h t _x16
  have h2 : ¬ p 0 3 := fun t => c432 h t _x6
  have h3 : ¬ p 0 4 := fun t => c434 h t _x6
  have h4 : p 1 3 := Classical.byContradiction (fun t => c494 h _x31 _x20 h0 _x36 h2 t _x9)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c372 h _x30 h3 _x3 _x36 _x21 _x20 t _x9)
  have h6 : p 1 0 := Classical.byContradiction (fun t => c361 h t _x9 _x30 h3 _x3 _x36 _x21 h1)
  exact c125 h h6 h4 h5
theorem c597 (_x13 : p 1 5) (_x6 : ¬ p 0 5) (_x20 : ¬ p 2 5) (_x9 : ¬ p 1 1) (_x16 : p 2 1) (_x3 : ¬ p 0 2) (_x31 : q 1 5) (_x34 : q 2 4) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 2 := fun t => c263 h _x16 t
  have h1 : ¬ p 2 0 := fun t => c262 h t _x16
  have h2 : ¬ p 1 4 := fun t => c154 h t _x13
  have h3 : ¬ p 1 6 := fun t => c155 h _x13 t
  have h4 : ¬ q 0 2 := fun t => c479 h t _x34 h2 _x9 _x6 _x20 h1
  have h5 : p 2 3 := Classical.byContradiction (fun t => c386 h _x31 _x6 _x3 h0 t _x39 h3 _x9)
  exact c284 h _x16 h5 h4
theorem c598 (_x21 : ¬ p 2 6) (_x19 : ¬ p 2 4) (_x16 : p 2 1) (_x29 : ¬ q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x34 : q 2 4) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 0 := fun t => c262 h t _x16
  have h1 : ¬ p 1 1 := fun t => c508 h t h0 _x19 _x30 _x36
  have h2 : ¬ p 2 2 := fun t => c263 h _x16 t
  have h3 : ¬ p 0 2 := fun t => c439 h t _x29
  have h4 : ¬ q 0 4 := fun t => c595 h t _x21 _x19 _x16 _x29 _x30 _x31 _x32 _x36 _x39
  have h5 : ¬ p 2 5 := fun t => c288 h _x16 t h4
  have h6 : ¬ p 0 5 := fun t => c596 h t h5 _x21 h1 _x16 h3 _x30 _x31 _x36
  have h7 : ¬ p 1 5 := fun t => c597 h t h6 h5 h1 _x16 h3 _x31 _x34 _x39
  have h8 : p 0 4 := Classical.byContradiction (fun t => c372 h _x30 t h3 _x36 _x21 h5 h7 h1)
  have h9 : ¬ p 0 3 := fun t => c431 h t h8
  have h10 : p 1 3 := Classical.byContradiction (fun t => c494 h _x31 h5 h2 _x36 h9 t h1)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c403 h _x31 h6 h9 _x39 _x21 h2 t h1)
  exact c152 h h11 h10
theorem c599 (_x19 : ¬ p 2 4) (_x16 : p 2 1) (_x29 : ¬ q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x34 : q 2 4) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 0 := fun t => c262 h t _x16
  have h1 : ¬ p 1 1 := fun t => c508 h t h0 _x19 _x30 _x36
  have h2 : p 2 6 := Classical.byContradiction (fun t => c598 h t _x19 _x16 _x29 _x30 _x31 _x32 _x34 _x36 _x39)
  have h3 : ¬ p 2 5 := fun t => c267 h t h2
  have h4 : q 0 3 := Classical.byContradiction (fun t => c336 h h2 _x16 t)
  have h5 : q 0 4 := Classical.byContradiction (fun t => c337 h h2 _x16 t)
  have h6 : ¬ p 1 4 := fun t => c594 h t h3 h5 h0 _x29 _x30
  exact c480 h h4 _x39 h1 h6 _x19 h0
theorem c600 (_x9 : ¬ p 1 1) (_x21 : ¬ p 2 6) (_x24 : q 0 3) (_x20 : ¬ p 2 5) (_x16 : p 2 1) (_x3 : ¬ p 0 2) (_x30 : q 1 4) (_x31 : q 1 5) (_x34 : q 2 4) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 0 := fun t => c262 h t _x16
  have h1 : ¬ p 0 5 := fun t => c596 h t _x20 _x21 _x9 _x16 _x3 _x30 _x31 _x36
  have h2 : p 1 5 := Classical.byContradiction (fun t => c487 h _x24 _x39 _x9 t _x20 h0)
  exact c597 h h2 h1 _x20 _x9 _x16 _x3 _x31 _x34 _x39
theorem c601 (_x16 : p 2 1) (_x29 : ¬ q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x34 : q 2 4) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c439 h t _x29
  have h1 : ¬ p 2 0 := fun t => c262 h t _x16
  have h2 : p 2 4 := Classical.byContradiction (fun t => c599 h t _x16 _x29 _x30 _x31 _x32 _x34 _x36 _x39)
  have h3 : ¬ p 2 3 := fun t => c265 h t h2
  have h4 : ¬ p 2 5 := fun t => c266 h h2 t
  have h5 : q 0 3 := Classical.byContradiction (fun t => c286 h _x16 h2 t)
  have h6 : ¬ p 2 6 := fun t => c504 h h2 t h5 _x31 _x39
  have h7 : p 1 1 := Classical.byContradiction (fun t => c600 h t h6 h5 h4 _x16 h0 _x30 _x31 _x34 _x36 _x39)
  have h8 : ¬ p 1 0 := fun t => c150 h t h7
  have h9 : ¬ p 1 2 := fun t => c151 h h7 t
  have h10 : p 1 3 := Classical.byContradiction (fun t => c481 h h8 t _x39 _x31 h4 h1)
  have h11 : p 0 3 := Classical.byContradiction (fun t => c493 h h8 h9 _x36 _x32 t h3 h1)
  have h12 : ¬ p 1 4 := fun t => c134 h h7 h10 t
  have h13 : ¬ p 1 5 := fun t => c135 h h7 h10 t
  have h14 : q 0 2 := Classical.byContradiction (fun t => c172 h h7 h10 t)
  have h15 : ¬ p 0 5 := fun t => c432 h h11 t
  exact c488 h h14 _x34 h12 h13 h15 h6 h1
theorem c602 (_x9 : p 1 1) (_x17 : ¬ p 2 2) (_x20 : ¬ p 2 5) (_x18 : ¬ p 2 3) (_x16 : ¬ p 2 1) (_x3 : ¬ p 0 2) (_x30 : q 1 4) (_x31 : q 1 5) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 1 0 := fun t => c150 h t _x9
  have h1 : ¬ p 1 2 := fun t => c151 h _x9 t
  have h2 : ¬ q 0 3 := fun t => c500 h t _x39 _x16 _x17 h1 h0
  have h3 : p 1 5 := Classical.byContradiction (fun t => c547 h t _x17 _x41 _x16 _x20 _x18 h2 _x30 _x31 _x36 _x39)
  have h4 : ¬ p 1 4 := fun t => c174 h _x9 t h2
  have h5 : ¬ p 1 3 := fun t => c135 h _x9 t h3
  exact c483 h _x30 h4 h5 _x39 _x3 _x17 _x16
theorem c603 (_x24 : ¬ q 0 3) (_x17 : ¬ p 2 2) (_x20 : ¬ p 2 5) (_x18 : ¬ p 2 3) (_x16 : ¬ p 2 1) (_x3 : ¬ p 0 2) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 1 1 := fun t => c602 h t _x17 _x20 _x18 _x16 _x3 _x30 _x31 _x36 _x39 _x41
  have h1 : q 0 4 := Classical.byContradiction (fun t => c551 h _x17 _x18 _x20 _x16 _x24 t _x30 _x31 _x36 _x39 _x41)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c547 h t _x17 _x41 _x16 _x20 _x18 _x24 _x30 _x31 _x36 _x39)
  have h3 : ¬ p 1 4 := fun t => c154 h t h2
  have h4 : ¬ p 1 6 := fun t => c155 h h2 t
  have h5 : p 2 0 := Classical.byContradiction (fun t => c582 h _x18 t h2 _x20 _x16 _x30 _x31 _x32 _x36 _x39)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c566 h _x17 t h0 h3 _x20 _x16 _x30 _x31 _x36 _x39)
  have h7 : ¬ p 2 6 := fun t => c268 h t h5
  have h8 : ¬ p 1 0 := fun t => c125 h t h6 h2
  exact c474 h h1 _x30 _x3 _x17 h7 h4 h8
theorem c604 (_x19 : p 2 4) (_x16 : ¬ p 2 1) (_x29 : ¬ q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c439 h t _x29
  have h1 : ¬ p 2 3 := fun t => c265 h t _x19
  have h2 : ¬ p 2 5 := fun t => c266 h _x19 t
  have h3 : ¬ p 2 2 := fun t => c294 h t _x19 _x29
  have h4 : ¬ p 1 1 := fun t => c602 h t h3 h2 h1 _x16 h0 _x30 _x31 _x36 _x39 _x41
  have h5 : q 0 3 := Classical.byContradiction (fun t => c603 h t h3 h2 h1 _x16 h0 _x30 _x31 _x32 _x36 _x39 _x41)
  have h6 : ¬ p 1 6 := fun t => c501 h t _x16 h2 h5 _x39
  have h7 : p 0 5 := Classical.byContradiction (fun t => c386 h _x31 t h0 h3 h1 _x39 h6 h4)
  have h8 : ¬ p 0 3 := fun t => c432 h t h7
  have h9 : p 1 5 := Classical.byContradiction (fun t => c513 h h7 h6 h2 _x16 t _x30 _x36)
  have h10 : p 1 3 := Classical.byContradiction (fun t => c494 h _x31 h2 h3 _x36 h8 t h4)
  have h11 : ¬ p 1 4 := fun t => c154 h t h9
  have h12 : ¬ p 1 2 := fun t => c141 h t h10 h9
  exact c485 h _x30 h11 h12 _x36 h8 h1 _x16
theorem c605 (_x13 : p 1 5) (_x24 : q 0 3) (_x9 : ¬ p 1 1) (_x20 : ¬ p 2 5) (_x19 : ¬ p 2 4) (_x16 : ¬ p 2 1) (_x29 : ¬ q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 1 4 := fun t => c154 h t _x13
  have h1 : p 2 0 := Classical.byContradiction (fun t => c480 h _x24 _x39 _x9 h0 _x19 t)
  have h2 : p 1 0 := Classical.byContradiction (fun t => c490 h _x24 _x39 _x16 _x19 h0 t)
  have h3 : ¬ p 2 2 := fun t => c271 h h1 t _x29
  have h4 : ¬ p 1 3 := fun t => c125 h h2 t _x13
  exact c566 h h3 h4 _x9 h0 _x20 _x16 _x30 _x31 _x36 _x39
theorem c606 (_x24 : q 0 3) (_x9 : ¬ p 1 1) (_x20 : ¬ p 2 5) (_x19 : ¬ p 2 4) (_x16 : ¬ p 2 1) (_x29 : ¬ q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 1 6 := fun t => c501 h t _x16 _x20 _x24 _x39
  have h1 : ¬ p 1 5 := fun t => c605 h t _x24 _x9 _x20 _x19 _x16 _x29 _x30 _x31 _x36 _x39
  have h2 : p 2 0 := Classical.byContradiction (fun t => c487 h _x24 _x39 _x9 h1 _x20 t)
  have h3 : p 1 0 := Classical.byContradiction (fun t => c491 h _x24 _x39 _x16 _x20 h1 t)
  have h4 : ¬ p 2 6 := fun t => c502 h h1 _x16 t _x24 _x39
  have h5 : ¬ p 0 5 := fun t => c513 h t h0 _x20 _x16 h1 _x30 _x36
  have h6 : ¬ p 1 2 := fun t => c159 h h3 t _x29
  exact c514 h h6 h5 h2 h1 h4 _x30 _x31 _x36 _x41
theorem c607 (_x8 : p 1 0) (_x13 : ¬ p 1 5) (_x20 : ¬ p 2 5) (_x16 : ¬ p 2 1) (_x29 : ¬ q 1 3) (_x30 : q 1 4) (_x32 : q 1 6) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c439 h t _x29
  have h1 : ¬ p 1 6 := fun t => c156 h t _x8
  have h2 : ¬ p 1 2 := fun t => c159 h _x8 t _x29
  have h3 : ¬ p 0 5 := fun t => c513 h t h1 _x20 _x16 _x13 _x30 _x36
  have h4 : p 0 4 := Classical.byContradiction (fun t => c363 h _x30 t h0 _x36 h1 _x13 _x20 _x16)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c484 h _x30 t h2 _x36 h3 _x20 _x16)
  have h6 : ¬ p 0 3 := fun t => c431 h t h4
  have h7 : ¬ p 1 3 := fun t => c153 h t h5
  exact c408 h _x32 _x36 h0 h6 h7 _x13 _x20 _x16
theorem c608 (_x14 : ¬ p 1 6) (_x13 : ¬ p 1 5) (_x20 : ¬ p 2 5) (_x16 : ¬ p 2 1) (_x3 : ¬ p 0 2) (_x30 : q 1 4) (_x32 : q 1 6) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 0 5 := fun t => c513 h t _x14 _x20 _x16 _x13 _x30 _x36
  have h1 : p 0 4 := Classical.byContradiction (fun t => c363 h _x30 t _x3 _x36 _x14 _x13 _x20 _x16)
  have h2 : ¬ p 0 3 := fun t => c431 h t h1
  have h3 : p 1 3 := Classical.byContradiction (fun t => c408 h _x32 _x36 _x3 h2 t _x13 _x20 _x16)
  have h4 : ¬ p 1 2 := fun t => c152 h t h3
  have h5 : ¬ p 1 4 := fun t => c153 h h3 t
  exact c484 h _x30 h5 h4 _x36 h0 _x20 _x16
theorem c609 (_x13 : ¬ p 1 5) (_x24 : ¬ q 0 3) (_x9 : ¬ p 1 1) (_x20 : ¬ p 2 5) (_x19 : ¬ p 2 4) (_x16 : ¬ p 2 1) (_x29 : ¬ q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c439 h t _x29
  have h1 : ¬ p 1 0 := fun t => c607 h t _x13 _x20 _x16 _x29 _x30 _x32 _x36
  have h2 : p 1 6 := Classical.byContradiction (fun t => c608 h t _x13 _x20 _x16 h0 _x30 _x32 _x36)
  have h3 : ¬ p 1 2 := fun t => c185 h t h2 _x24
  have h4 : p 2 0 := Classical.byContradiction (fun t => c470 h h1 h3 _x36 _x30 _x19 t)
  have h5 : ¬ p 2 6 := fun t => c268 h t h4
  have h6 : p 0 4 := Classical.byContradiction (fun t => c372 h _x30 t h0 _x36 h5 _x20 _x13 _x9)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c514 h h3 t h4 _x13 h5 _x30 _x31 _x36 _x41)
  exact c434 h h6 h7
theorem c610 (_x10 : ¬ p 1 2) (_x13 : p 1 5) (_x9 : ¬ p 1 1) (_x20 : ¬ p 2 5) (_x19 : ¬ p 2 4) (_x16 : ¬ p 2 1) (_x3 : ¬ p 0 2) (_x30 : q 1 4) (_x32 : q 1 6) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 1 6 := fun t => c155 h _x13 t
  have h1 : ¬ p 1 4 := fun t => c154 h t _x13
  have h2 : p 0 5 := Classical.byContradiction (fun t => c484 h _x30 h1 _x10 _x36 t _x20 _x16)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c592 h h2 t _x9 _x19 _x3 _x32 _x36)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c516 h h2 t _x16 h1 _x19 _x32 _x36)
  have h5 : ¬ p 2 2 := fun t => c264 h t h3
  have h6 : ¬ p 1 0 := fun t => c125 h t h4 _x13
  have h7 : q 0 4 := Classical.byContradiction (fun t => c211 h h4 _x13 t)
  have h8 : p 2 0 := Classical.byContradiction (fun t => c470 h h6 _x10 _x36 _x30 _x19 t)
  have h9 : p 2 6 := Classical.byContradiction (fun t => c474 h h7 _x30 _x3 h5 t h0 h6)
  exact c268 h h9 h8
theorem c611 (_x9 : ¬ p 1 1) (_x20 : ¬ p 2 5) (_x16 : ¬ p 2 1) (_x29 : ¬ q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c604 h t _x16 _x29 _x30 _x31 _x32 _x36 _x39 _x41
  have h1 : ¬ p 0 2 := fun t => c439 h t _x29
  have h2 : ¬ q 0 3 := fun t => c606 h t _x9 _x20 h0 _x16 _x29 _x30 _x31 _x36 _x39 _x41
  have h3 : p 1 5 := Classical.byContradiction (fun t => c609 h t h2 _x9 _x20 h0 _x16 _x29 _x30 _x31 _x32 _x36 _x41)
  have h4 : ¬ p 1 4 := fun t => c154 h t h3
  have h5 : p 1 2 := Classical.byContradiction (fun t => c610 h t h3 _x9 _x20 h0 _x16 h1 _x30 _x32 _x36)
  have h6 : ¬ p 1 0 := fun t => c122 h t h5 h3
  have h7 : ¬ p 1 3 := fun t => c141 h h5 t h3
  have h8 : p 2 2 := Classical.byContradiction (fun t => c566 h t h7 _x9 h4 _x20 _x16 _x30 _x31 _x36 _x39)
  have h9 : p 2 0 := Classical.byContradiction (fun t => c481 h h6 h7 _x39 _x31 _x20 t)
  exact c271 h h9 h8 _x29
theorem c612 (_x20 : ¬ p 2 5) (_x16 : ¬ p 2 1) (_x29 : ¬ q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c604 h t _x16 _x29 _x30 _x31 _x32 _x36 _x39 _x41
  have h1 : ¬ p 0 2 := fun t => c439 h t _x29
  have h2 : p 1 1 := Classical.byContradiction (fun t => c611 h t _x20 _x16 _x29 _x30 _x31 _x32 _x36 _x39 _x41)
  have h3 : ¬ p 1 0 := fun t => c150 h t h2
  have h4 : ¬ p 1 2 := fun t => c151 h h2 t
  have h5 : p 2 0 := Classical.byContradiction (fun t => c508 h h2 t h0 _x30 _x36)
  have h6 : ¬ p 2 2 := fun t => c271 h h5 t _x29
  have h7 : ¬ q 0 3 := fun t => c500 h t _x39 _x16 h6 h4 h3
  have h8 : ¬ p 1 4 := fun t => c174 h h2 t h7
  have h9 : ¬ p 1 6 := fun t => c224 h t h2 h7
  have h10 : p 1 3 := Classical.byContradiction (fun t => c483 h _x30 h8 t _x39 h1 h6 _x16)
  have h11 : p 1 5 := Classical.byContradiction (fun t => c608 h h9 t _x20 _x16 h1 _x30 _x32 _x36)
  exact c135 h h2 h10 h11
theorem c613 (_x8 : ¬ p 1 0) (_x10 : ¬ p 1 2) (_x13 : p 1 5) (_x21 : ¬ p 2 6) (_x19 : ¬ p 2 4) (_x16 : ¬ p 2 1) (_x29 : ¬ q 1 3) (_x30 : q 1 4) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 1 6 := fun t => c155 h _x13 t
  have h1 : ¬ p 1 4 := fun t => c154 h t _x13
  have h2 : ¬ p 0 2 := fun t => c439 h t _x29
  have h3 : p 2 0 := Classical.byContradiction (fun t => c470 h _x8 _x10 _x36 _x30 _x19 t)
  have h4 : ¬ p 2 2 := fun t => c271 h h3 t _x29
  have h5 : p 1 3 := Classical.byContradiction (fun t => c483 h _x30 h1 t _x39 h2 h4 _x16)
  have h6 : ¬ q 0 4 := fun t => c474 h t _x30 h2 h4 _x21 h0 _x8
  exact c211 h h5 _x13 h6
theorem c614 (_x10 : ¬ p 1 2) (_x13 : p 1 5) (_x21 : ¬ p 2 6) (_x19 : ¬ p 2 4) (_x16 : ¬ p 2 1) (_x29 : ¬ q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 1 4 := fun t => c154 h t _x13
  have h1 : ¬ p 0 2 := fun t => c439 h t _x29
  have h2 : p 1 0 := Classical.byContradiction (fun t => c613 h t _x10 _x13 _x21 _x19 _x16 _x29 _x30 _x36 _x39)
  have h3 : ¬ p 1 3 := fun t => c125 h h2 t _x13
  have h4 : ¬ p 0 5 := fun t => c516 h t h3 _x16 h0 _x19 _x32 _x36
  exact c383 h _x31 h4 h1 _x10 h3 _x39 _x21 _x16
theorem c615 (_x13 : p 1 5) (_x20 : p 2 5) (_x19 : ¬ p 2 4) (_x16 : ¬ p 2 1) (_x29 : ¬ q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 6 := fun t => c267 h _x20 t
  have h1 : ¬ p 0 2 := fun t => c439 h t _x29
  have h2 : ¬ p 1 4 := fun t => c154 h t _x13
  have h3 : p 1 2 := Classical.byContradiction (fun t => c614 h t _x13 h0 _x19 _x16 _x29 _x30 _x31 _x32 _x36 _x39)
  have h4 : ¬ p 1 3 := fun t => c141 h h3 t _x13
  have h5 : p 0 3 := Classical.byContradiction (fun t => c405 h _x32 _x36 h1 t h4 h2 _x19 _x16)
  have h6 : p 2 2 := Classical.byContradiction (fun t => c483 h _x30 h2 h4 _x39 h1 t _x16)
  have h7 : ¬ p 0 4 := fun t => c431 h h5 t
  have h8 : ¬ p 2 3 := fun t => c253 h h6 t _x20
  exact c414 h _x32 _x36 h1 h7 h2 h4 h8 _x16
theorem c616 (_x10 : p 1 2) (_x20 : p 2 5) (_x19 : ¬ p 2 4) (_x16 : ¬ p 2 1) (_x29 : ¬ q 1 3) (_x30 : q 1 4) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c439 h t _x29
  have h1 : ¬ p 1 3 := fun t => c152 h _x10 t
  have h2 : ¬ p 1 4 := fun t => c182 h _x10 t _x29
  have h3 : p 0 3 := Classical.byContradiction (fun t => c405 h _x32 _x36 h0 t h1 h2 _x19 _x16)
  have h4 : p 2 2 := Classical.byContradiction (fun t => c483 h _x30 h2 h1 _x39 h0 t _x16)
  have h5 : ¬ p 0 4 := fun t => c431 h h3 t
  have h6 : ¬ p 2 3 := fun t => c253 h h4 t _x20
  exact c414 h _x32 _x36 h0 h5 h2 h1 h6 _x16
theorem c617 (_x11 : ¬ p 1 3) (_x12 : ¬ p 1 4) (_x10 : ¬ p 1 2) (_x21 : ¬ p 2 6) (_x19 : ¬ p 2 4) (_x16 : ¬ p 2 1) (_x3 : ¬ p 0 2) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 5 := fun t => c516 h t _x11 _x16 _x12 _x19 _x32 _x36
  exact c383 h _x31 h0 _x3 _x10 _x11 _x39 _x21 _x16
theorem c618 (_x6 : ¬ p 0 5) (_x10 : ¬ p 1 2) (_x13 : ¬ p 1 5) (_x20 : p 2 5) (_x16 : ¬ p 2 1) (_x30 : q 1 4) (_x31 : q 1 5) (_x36 : q 2 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 2 6 := fun t => c267 h _x20 t
  have h1 : p 2 2 := Classical.byContradiction (fun t => c472 h _x30 _x41 _x6 _x13 _x10 t _x16)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c554 h _x10 _x6 _x13 h0 t _x16 _x30 _x31 _x36)
  exact c253 h h1 h2 _x20
theorem c619 (_x30 : q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x34 : q 2 4) (_x35 : q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ q 1 3 := fun t => c590 h t _x30 _x41 _x39 _x36 _x31 _x32 _x35
  have h1 : ¬ p 0 2 := fun t => c439 h t h0
  have h2 : ¬ p 2 1 := fun t => c601 h t h0 _x30 _x31 _x32 _x34 _x36 _x39
  have h3 : ¬ p 2 4 := fun t => c604 h t h2 h0 _x30 _x31 _x32 _x36 _x39 _x41
  have h4 : p 2 5 := Classical.byContradiction (fun t => c612 h t h2 h0 _x30 _x31 _x32 _x36 _x39 _x41)
  have h5 : ¬ p 2 6 := fun t => c267 h h4 t
  have h6 : ¬ p 1 5 := fun t => c615 h t h4 h3 h2 h0 _x30 _x31 _x32 _x36 _x39
  have h7 : ¬ p 1 2 := fun t => c616 h t h4 h3 h2 h0 _x30 _x32 _x36 _x39
  have h8 : p 0 5 := Classical.byContradiction (fun t => c618 h t h7 h6 h4 h2 _x30 _x31 _x36 _x41)
  have h9 : ¬ p 0 3 := fun t => c432 h t h8
  have h10 : p 2 3 := Classical.byContradiction (fun t => c492 h _x31 h6 h7 _x36 h9 t h2)
  have h11 : ¬ p 2 0 := fun t => c237 h t h10 h4
  have h12 : q 0 4 := Classical.byContradiction (fun t => c323 h h10 h4 t)
  have h13 : p 1 0 := Classical.byContradiction (fun t => c470 h t h7 _x36 _x30 h3 h11)
  have h14 : p 1 6 := Classical.byContradiction (fun t => c469 h h12 _x30 h1 h7 t h5 h11)
  exact c156 h h14 h13
theorem c620 (_x10 : ¬ p 1 2) (_x20 : p 2 5) (_x16 : ¬ p 2 1) (_x30 : ¬ q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 3 := fun t => c324 h t _x20 _x30
  have h1 : ¬ p 2 6 := fun t => c267 h _x20 t
  have h2 : ¬ p 2 4 := fun t => c266 h t _x20
  have h3 : ¬ p 0 2 := fun t => c448 h t _x30
  have h4 : ¬ p 0 3 := fun t => c441 h t _x30
  have h5 : p 1 5 := Classical.byContradiction (fun t => c492 h _x31 t _x10 _x36 h4 h0 _x16)
  have h6 : ¬ p 1 4 := fun t => c154 h t h5
  have h7 : ¬ p 1 3 := fun t => c212 h t h5 _x30
  exact c617 h h7 h6 _x10 h1 h2 _x16 h3 _x31 _x32 _x36 _x39
theorem c621 (_x20 : p 2 5) (_x16 : ¬ p 2 1) (_x29 : ¬ q 1 3) (_x30 : ¬ q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c448 h t _x30
  have h1 : ¬ p 0 3 := fun t => c441 h t _x30
  have h2 : ¬ p 2 4 := fun t => c266 h t _x20
  have h3 : ¬ p 2 3 := fun t => c324 h t _x20 _x30
  have h4 : p 1 2 := Classical.byContradiction (fun t => c620 h t _x20 _x16 _x30 _x31 _x32 _x36 _x39)
  have h5 : ¬ p 1 1 := fun t => c151 h t h4
  have h6 : ¬ p 1 4 := fun t => c182 h h4 t _x29
  exact c407 h _x32 _x36 h0 h1 h3 h2 h6 h5
theorem c622 (_x10 : p 1 2) (_x20 : ¬ p 2 5) (_x16 : ¬ p 2 1) (_x30 : ¬ q 1 4) (_x32 : q 1 6) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c448 h t _x30
  have h1 : ¬ p 0 3 := fun t => c441 h t _x30
  have h2 : ¬ p 1 3 := fun t => c152 h _x10 t
  have h3 : ¬ p 1 5 := fun t => c184 h _x10 t _x30
  exact c408 h _x32 _x36 h0 h1 h2 h3 _x20 _x16
theorem c623 (_x9 : ¬ p 1 1) (_x15 : ¬ p 2 0) (_x8 : ¬ p 1 0) (_x12 : ¬ p 1 4) (_x18 : p 2 3) (_x10 : ¬ p 1 2) (_x3 : ¬ p 0 2) (_x4 : ¬ p 0 3) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c265 h _x18 t
  have h1 : ¬ p 2 2 := fun t => c264 h t _x18
  have h2 : p 0 4 := Classical.byContradiction (fun t => c411 h _x8 _x9 _x32 _x36 _x3 t h0 _x15)
  have h3 : ¬ p 0 5 := fun t => c434 h h2 t
  have h4 : ¬ q 0 4 := fun t => c385 h t _x12 _x9 _x31 h3 _x3 h1 _x15
  have h5 : p 2 6 := Classical.byContradiction (fun t => c403 h _x31 h3 _x4 _x39 t h1 _x10 _x9)
  exact c303 h _x18 h5 h4
theorem c624 (_x13 : ¬ p 1 5) (_x20 : ¬ p 2 5) (_x16 : ¬ p 2 1) (_x30 : ¬ q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x34 : q 2 4) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 1 2 := fun t => c622 h t _x20 _x16 _x30 _x32 _x36
  have h1 : ¬ p 0 2 := fun t => c448 h t _x30
  have h2 : ¬ p 0 3 := fun t => c441 h t _x30
  have h3 : p 1 3 := Classical.byContradiction (fun t => c408 h _x32 _x36 h1 h2 t _x13 _x20 _x16)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c492 h _x31 _x13 h0 _x36 h2 t _x16)
  have h5 : ¬ p 1 4 := fun t => c153 h h3 t
  have h6 : ¬ p 1 0 := fun t => c161 h t h3 _x30
  have h7 : ¬ p 2 2 := fun t => c264 h t h4
  have h8 : ¬ p 2 0 := fun t => c273 h t h4 _x30
  have h9 : p 1 1 := Classical.byContradiction (fun t => c623 h t h8 h6 h5 h4 h0 h1 h2 _x31 _x32 _x36 _x39)
  have h10 : ¬ p 1 6 := fun t => c136 h h9 h3 t
  have h11 : q 0 2 := Classical.byContradiction (fun t => c172 h h9 h3 t)
  have h12 : p 0 5 := Classical.byContradiction (fun t => c396 h _x31 t h2 _x39 h10 h0 h7 _x16)
  have h13 : p 0 4 := Classical.byContradiction (fun t => c497 h h11 _x34 t _x16 _x20 _x13 h6)
  exact c434 h h13 h12
theorem c625 (_x16 : ¬ p 2 1) (_x29 : ¬ q 1 3) (_x30 : ¬ q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x34 : q 2 4) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c448 h t _x30
  have h1 : ¬ p 0 3 := fun t => c441 h t _x30
  have h2 : ¬ p 2 5 := fun t => c621 h t _x16 _x29 _x30 _x31 _x32 _x36 _x39
  have h3 : ¬ p 1 2 := fun t => c622 h t h2 _x16 _x30 _x32 _x36
  have h4 : p 1 5 := Classical.byContradiction (fun t => c624 h t h2 _x16 _x30 _x31 _x32 _x34 _x36 _x39)
  have h5 : ¬ p 1 4 := fun t => c154 h t h4
  have h6 : ¬ p 1 6 := fun t => c155 h h4 t
  have h7 : ¬ p 1 3 := fun t => c212 h t h4 _x30
  have h8 : p 2 4 := Classical.byContradiction (fun t => c405 h _x32 _x36 h0 h1 h7 h5 t _x16)
  have h9 : ¬ p 2 3 := fun t => c265 h t h8
  have h10 : ¬ p 2 2 := fun t => c294 h t h8 _x29
  have h11 : p 0 4 := Classical.byContradiction (fun t => c414 h _x32 _x36 h0 t h5 h7 h9 _x16)
  have h12 : p 0 5 := Classical.byContradiction (fun t => c396 h _x31 t h1 _x39 h6 h3 h10 _x16)
  exact c434 h h11 h12
theorem c626 (_x11 : ¬ p 1 3) (_x20 : ¬ p 2 5) (_x16 : p 2 1) (_x4 : ¬ p 0 3) (_x31 : q 1 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 2 := fun t => c263 h _x16 t
  have h1 : ¬ p 2 0 := fun t => c262 h t _x16
  have h2 : p 1 0 := Classical.byContradiction (fun t => c481 h t _x11 _x39 _x31 _x20 h1)
  have h3 : p 1 1 := Classical.byContradiction (fun t => c494 h _x31 _x20 h0 _x36 _x4 _x11 t)
  exact c150 h h2 h3
theorem c627 (_x10 : ¬ p 1 2) (_x13 : ¬ p 1 5) (_x8 : ¬ p 1 0) (_x20 : ¬ p 2 5) (_x16 : p 2 1) (_x3 : ¬ p 0 2) (_x4 : ¬ p 0 3) (_x31 : q 1 5) (_x32 : q 1 6) (_x34 : q 2 4) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c626 h t _x20 _x16 _x4 _x31 _x36 _x39)
  have h1 : ¬ p 1 4 := fun t => c153 h h0 t
  have h2 : ¬ p 2 0 := fun t => c262 h t _x16
  have h3 : p 2 3 := Classical.byContradiction (fun t => c493 h _x8 _x10 _x36 _x32 _x4 t h2)
  have h4 : p 1 1 := Classical.byContradiction (fun t => c623 h t h2 _x8 h1 h3 _x10 _x3 _x4 _x31 _x32 _x36 _x39)
  have h5 : q 0 2 := Classical.byContradiction (fun t => c284 h _x16 h3 t)
  have h6 : ¬ p 2 6 := fun t => c248 h _x16 h3 t
  have h7 : ¬ p 1 6 := fun t => c136 h h4 h0 t
  have h8 : p 0 5 := Classical.byContradiction (fun t => c488 h h5 _x34 h1 _x13 t h6 h2)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c499 h h5 _x34 t h7 _x13 _x20 h2)
  exact c434 h h9 h8
theorem c628 (_x20 : ¬ p 2 5) (_x16 : p 2 1) (_x30 : ¬ q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x34 : q 2 4) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c448 h t _x30
  have h1 : ¬ p 0 3 := fun t => c441 h t _x30
  have h2 : p 1 3 := Classical.byContradiction (fun t => c626 h t _x20 _x16 h1 _x31 _x36 _x39)
  have h3 : ¬ p 1 0 := fun t => c161 h t h2 _x30
  have h4 : ¬ p 1 5 := fun t => c212 h h2 t _x30
  have h5 : p 1 2 := Classical.byContradiction (fun t => c627 h t h4 h3 _x20 _x16 h0 h1 _x31 _x32 _x34 _x36 _x39)
  exact c152 h h5 h2
theorem c629 (_x11 : p 1 3) (_x18 : ¬ p 2 3) (_x15 : ¬ p 2 0) (_x30 : ¬ q 1 4) (_x32 : q 1 6) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 0 3 := fun t => c441 h t _x30
  have h1 : ¬ p 1 2 := fun t => c152 h t _x11
  have h2 : ¬ p 1 0 := fun t => c161 h t _x11 _x30
  exact c493 h h2 h1 _x36 _x32 h0 _x18 _x15
theorem c630 (_x8 : ¬ p 1 0) (_x18 : ¬ p 2 3) (_x15 : ¬ p 2 0) (_x30 : ¬ q 1 4) (_x32 : q 1 6) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c448 h t _x30
  have h1 : ¬ p 0 3 := fun t => c441 h t _x30
  have h2 : p 1 2 := Classical.byContradiction (fun t => c493 h _x8 t _x36 _x32 h1 _x18 _x15)
  have h3 : p 1 1 := Classical.byContradiction (fun t => c404 h _x8 t _x32 _x36 h0 h1 _x18 _x15)
  exact c151 h h3 h2
theorem c631 (_x16 : p 2 1) (_x30 : ¬ q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x34 : q 2 4) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c448 h t _x30
  have h1 : ¬ p 2 0 := fun t => c262 h t _x16
  have h2 : ¬ p 2 2 := fun t => c263 h _x16 t
  have h3 : p 2 5 := Classical.byContradiction (fun t => c628 h t _x16 _x30 _x31 _x32 _x34 _x36 _x39)
  have h4 : ¬ p 2 4 := fun t => c266 h t h3
  have h5 : ¬ p 2 3 := fun t => c324 h t h3 _x30
  have h6 : p 1 0 := Classical.byContradiction (fun t => c630 h t h5 h1 _x30 _x32 _x36)
  have h7 : ¬ p 1 1 := fun t => c150 h h6 t
  have h8 : ¬ p 1 6 := fun t => c156 h t h6
  have h9 : ¬ p 0 5 := fun t => c592 h t h5 h7 h4 h0 _x32 _x36
  exact c386 h _x31 h9 h0 h2 h5 _x39 h8 h7
theorem c632 (_x20 : p 2 5) (_x16 : ¬ p 2 1) (_x30 : ¬ q 1 4) (_x31 : q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c448 h t _x30
  have h1 : ¬ p 0 3 := fun t => c441 h t _x30
  have h2 : ¬ p 2 4 := fun t => c266 h t _x20
  have h3 : ¬ p 2 2 := fun t => c296 h t _x20 _x30
  have h4 : ¬ p 2 3 := fun t => c324 h t _x20 _x30
  have h5 : p 1 2 := Classical.byContradiction (fun t => c620 h t _x20 _x16 _x30 _x31 _x32 _x36 _x39)
  have h6 : ¬ p 1 1 := fun t => c151 h t h5
  have h7 : p 1 4 := Classical.byContradiction (fun t => c407 h _x32 _x36 h0 h1 h4 h2 t h6)
  have h8 : ¬ p 0 5 := fun t => c592 h t h4 h6 h2 h0 _x32 _x36
  have h9 : ¬ p 1 6 := fun t => c144 h h5 h7 t
  exact c386 h _x31 h8 h0 h3 h4 _x39 h9 h6
theorem c633 (_x31 : q 1 5) (_x32 : q 1 6) (_x41 : q 4 6) (_x34 : q 2 4) (_x35 : q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ q 1 4 := fun t => c619 h t _x31 _x32 _x34 _x35 _x36 _x39 _x41
  have h1 : ¬ p 0 3 := fun t => c441 h t h0
  have h2 : ¬ p 0 2 := fun t => c448 h t h0
  have h3 : ¬ p 2 1 := fun t => c631 h t h0 _x31 _x32 _x34 _x36 _x39
  have h4 : ¬ p 2 5 := fun t => c632 h t h3 h0 _x31 _x32 _x36 _x39
  have h5 : ¬ p 1 2 := fun t => c622 h t h4 h3 h0 _x32 _x36
  have h6 : p 1 5 := Classical.byContradiction (fun t => c624 h t h4 h3 h0 _x31 _x32 _x34 _x36 _x39)
  have h7 : ¬ p 1 4 := fun t => c154 h t h6
  have h8 : ¬ p 1 6 := fun t => c155 h h6 t
  have h9 : ¬ p 1 3 := fun t => c212 h t h6 h0
  have h10 : p 2 4 := Classical.byContradiction (fun t => c405 h _x32 _x36 h2 h1 h9 h7 t h3)
  have h11 : ¬ p 2 3 := fun t => c265 h t h10
  have h12 : p 0 4 := Classical.byContradiction (fun t => c414 h _x32 _x36 h2 t h7 h9 h11 h3)
  have h13 : ¬ p 0 5 := fun t => c434 h h12 t
  have h14 : p 2 6 := Classical.byContradiction (fun t => c383 h _x31 h13 h2 h5 h9 _x39 t h3)
  have h15 : p 2 2 := Classical.byContradiction (fun t => c396 h _x31 h13 h1 _x39 h8 h5 t h3)
  exact c256 h h15 h10 h14
theorem c634 (_x15 : ¬ p 2 0) (_x18 : ¬ p 2 3) (_x16 : ¬ p 2 1) (_x30 : ¬ q 1 4) (_x31 : ¬ q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c449 h t _x31
  have h1 : ¬ p 0 4 := fun t => c443 h t _x31
  have h2 : ¬ p 1 3 := fun t => c629 h t _x18 _x15 _x30 _x32 _x36
  have h3 : p 1 0 := Classical.byContradiction (fun t => c630 h t _x18 _x15 _x30 _x32 _x36)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c414 h _x32 _x36 h0 h1 t h2 _x18 _x16)
  exact c163 h h3 h4 _x31
theorem c635 (_x18 : ¬ p 2 3) (_x10 : ¬ p 1 2) (_x16 : ¬ p 2 1) (_x30 : ¬ q 1 4) (_x31 : ¬ q 1 5) (_x32 : q 1 6) (_x34 : q 2 4) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  have h1 : ¬ p 0 6 := fun t => c438 h t
  have h2 : ¬ p 0 2 := fun t => c449 h t _x31
  have h3 : ¬ p 0 4 := fun t => c443 h t _x31
  have h4 : ¬ p 0 3 := fun t => c441 h t _x30
  have h5 : p 0 5 := Classical.byContradiction (fun t => c2 h h0 h2 h4 h3 t h1)
  have h6 : p 2 0 := Classical.byContradiction (fun t => c634 h t _x18 _x16 _x30 _x31 _x32 _x36)
  have h7 : ¬ p 2 6 := fun t => c268 h t h6
  have h8 : ¬ p 2 4 := fun t => c275 h h6 t _x31
  have h9 : ¬ p 2 2 := fun t => c312 h h6 t _x30
  have h10 : p 1 1 := Classical.byContradiction (fun t => c592 h h5 _x18 t h8 h2 _x32 _x36)
  have h11 : ¬ p 1 0 := fun t => c150 h t h10
  have h12 : ¬ q 0 3 := fun t => c500 h t _x39 _x16 h9 _x10 h11
  have h13 : ¬ p 1 4 := fun t => c174 h h10 t h12
  have h14 : p 1 3 := Classical.byContradiction (fun t => c516 h h5 t _x16 h13 h8 _x32 _x36)
  have h15 : ¬ p 1 6 := fun t => c136 h h10 h14 t
  have h16 : ¬ q 0 2 := fun t => c498 h t _x34 h3 _x16 h7 h15 h11
  exact c172 h h10 h14 h16
theorem c636 (_x11 : p 1 3) (_x15 : ¬ p 2 0) (_x19 : ¬ p 2 4) (_x20 : ¬ p 2 5) (_x16 : ¬ p 2 1) (_x30 : ¬ q 1 4) (_x3 : ¬ p 0 2) (_x5 : ¬ p 0 4) (_x32 : q 1 6) (_x34 : q 2 4) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 1 0 := fun t => c161 h t _x11 _x30
  have h1 : ¬ p 1 5 := fun t => c212 h _x11 t _x30
  have h2 : p 1 1 := Classical.byContradiction (fun t => c411 h h0 t _x32 _x36 _x3 _x5 _x19 _x15)
  have h3 : ¬ q 0 2 := fun t => c497 h t _x34 _x5 _x16 _x20 h1 h0
  exact c172 h h2 _x11 h3
theorem c637 (_x20 : ¬ p 2 5) (_x16 : ¬ p 2 1) (_x30 : ¬ q 1 4) (_x31 : ¬ q 1 5) (_x32 : q 1 6) (_x34 : q 2 4) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 3 := fun t => c441 h t _x30
  have h1 : ¬ p 0 2 := fun t => c449 h t _x31
  have h2 : ¬ p 0 4 := fun t => c443 h t _x31
  have h3 : ¬ p 1 2 := fun t => c622 h t _x20 _x16 _x30 _x32 _x36
  have h4 : p 2 3 := Classical.byContradiction (fun t => c635 h t h3 _x16 _x30 _x31 _x32 _x34 _x36 _x39)
  have h5 : ¬ p 2 4 := fun t => c265 h h4 t
  have h6 : ¬ p 2 0 := fun t => c273 h t h4 _x30
  have h7 : ¬ p 1 3 := fun t => c636 h t h6 h5 _x20 _x16 _x30 h1 h2 _x32 _x34 _x36
  have h8 : p 1 5 := Classical.byContradiction (fun t => c408 h _x32 _x36 h1 h0 h7 t _x20 _x16)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c405 h _x32 _x36 h1 h0 h7 t h5 _x16)
  exact c154 h h9 h8
theorem c638 (_x16 : ¬ p 2 1) (_x30 : ¬ q 1 4) (_x31 : ¬ q 1 5) (_x32 : q 1 6) (_x34 : q 2 4) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  have h1 : ¬ p 0 6 := fun t => c438 h t
  have h2 : ¬ p 0 2 := fun t => c449 h t _x31
  have h3 : ¬ p 0 4 := fun t => c443 h t _x31
  have h4 : ¬ p 0 3 := fun t => c441 h t _x30
  have h5 : p 0 5 := Classical.byContradiction (fun t => c2 h h0 h2 h4 h3 t h1)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c637 h t _x16 _x30 _x31 _x32 _x34 _x36 _x39)
  have h7 : ¬ p 2 4 := fun t => c266 h t h6
  have h8 : ¬ p 2 3 := fun t => c324 h t h6 _x30
  have h9 : p 1 1 := Classical.byContradiction (fun t => c592 h h5 h8 t h7 h2 _x32 _x36)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c635 h h8 t _x16 _x30 _x31 _x32 _x34 _x36 _x39)
  exact c151 h h9 h10
theorem c639 (_x18 : ¬ p 2 3) (_x16 : p 2 1) (_x6 : p 0 5) (_x30 : ¬ q 1 4) (_x3 : ¬ p 0 2) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 2 := fun t => c263 h _x16 t
  have h1 : ¬ p 2 0 := fun t => c262 h t _x16
  have h2 : p 1 0 := Classical.byContradiction (fun t => c630 h t _x18 h1 _x30 _x32 _x36)
  have h3 : ¬ p 1 1 := fun t => c150 h h2 t
  have h4 : ¬ p 1 2 := fun t => c200 h h2 t _x30
  have h5 : p 2 4 := Classical.byContradiction (fun t => c592 h _x6 _x18 h3 t _x3 _x32 _x36)
  have h6 : ¬ q 0 3 := fun t => c496 h t _x39 h3 h4 h0 h1
  exact c286 h _x16 h5 h6
theorem c640 (_x9 : ¬ p 1 1) (_x21 : ¬ p 2 6) (_x23 : q 0 2) (_x19 : ¬ p 2 4) (_x15 : ¬ p 2 0) (_x3 : ¬ p 0 2) (_x5 : ¬ p 0 4) (_x32 : q 1 6) (_x34 : q 2 4) (_x36 : q 2 6) : False := by
  have h0 : p 1 0 := Classical.byContradiction (fun t => c411 h t _x9 _x32 _x36 _x3 _x5 _x19 _x15)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c495 h _x23 _x34 _x5 _x9 t _x21 _x15)
  exact c156 h h1 h0
theorem c641 (_x14 : p 1 6) (_x9 : p 1 1) (_x23 : q 0 2) (_x20 : ¬ p 2 5) (_x15 : ¬ p 2 0) (_x4 : ¬ p 0 3) (_x5 : ¬ p 0 4) (_x34 : q 2 4) : False := by
  have h0 : ¬ p 1 5 := fun t => c155 h t _x14
  have h1 : ¬ p 1 3 := fun t => c136 h _x9 t _x14
  exact c410 h _x23 _x34 _x5 _x4 h1 h0 _x20 _x15
theorem c642 (_x30 : ¬ q 1 4) (_x31 : ¬ q 1 5) (_x32 : q 1 6) (_x34 : q 2 4) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 6 := fun t => c438 h t
  have h1 : ¬ p 0 1 := fun t => c437 h t
  have h2 : ¬ p 0 2 := fun t => c449 h t _x31
  have h3 : ¬ p 0 4 := fun t => c443 h t _x31
  have h4 : ¬ p 0 3 := fun t => c441 h t _x30
  have h5 : p 0 5 := Classical.byContradiction (fun t => c2 h h1 h2 h4 h3 t h0)
  have h6 : p 2 1 := Classical.byContradiction (fun t => c638 h t _x30 _x31 _x32 _x34 _x36 _x39)
  have h7 : ¬ p 2 0 := fun t => c262 h t h6
  have h8 : p 2 3 := Classical.byContradiction (fun t => c639 h t h6 h5 _x30 h2 _x32 _x36 _x39)
  have h9 : ¬ p 2 4 := fun t => c246 h h6 h8 t
  have h10 : ¬ p 2 5 := fun t => c324 h h8 t _x30
  have h11 : q 0 2 := Classical.byContradiction (fun t => c284 h h6 h8 t)
  have h12 : ¬ p 2 6 := fun t => c248 h h6 h8 t
  have h13 : p 1 1 := Classical.byContradiction (fun t => c640 h t h12 h11 h9 h7 h2 h3 _x32 _x34 _x36)
  have h14 : ¬ p 1 6 := fun t => c641 h t h13 h11 h10 h7 h4 h3 _x34
  have h15 : p 1 3 := Classical.byContradiction (fun t => c421 h h11 _x34 h3 h4 t h14 h12 h7)
  have h16 : p 1 5 := Classical.byContradiction (fun t => c499 h h11 _x34 h3 h14 t h10 h7)
  exact c212 h h15 h16 _x30
theorem c643 (_x18 : p 2 3) (_x16 : p 2 1) (_x30 : q 1 4) (_x3 : ¬ p 0 2) (_x5 : ¬ p 0 4) (_x32 : q 1 6) (_x34 : q 2 4) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 2 0 := fun t => c262 h t _x16
  have h1 : ¬ p 2 4 := fun t => c246 h _x16 _x18 t
  have h2 : q 0 2 := Classical.byContradiction (fun t => c284 h _x16 _x18 t)
  have h3 : ¬ p 2 6 := fun t => c248 h _x16 _x18 t
  have h4 : ¬ p 1 1 := fun t => c508 h t h0 h1 _x30 _x36
  exact c640 h h4 h3 h2 h1 h0 _x3 _x5 _x32 _x34 _x36
theorem c644 (_x19 : ¬ p 2 4) (_x18 : ¬ p 2 3) (_x16 : p 2 1) (_x30 : q 1 4) (_x3 : ¬ p 0 2) (_x5 : ¬ p 0 4) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 2 := fun t => c263 h _x16 t
  have h1 : ¬ p 2 0 := fun t => c262 h t _x16
  have h2 : ¬ p 1 1 := fun t => c508 h t h1 _x19 _x30 _x36
  have h3 : ¬ p 0 5 := fun t => c592 h t _x18 h2 _x19 _x3 _x32 _x36
  have h4 : p 1 3 := Classical.byContradiction (fun t => c412 h _x32 _x36 _x3 _x5 _x19 _x18 t h2)
  have h5 : p 1 0 := Classical.byContradiction (fun t => c411 h t h2 _x32 _x36 _x3 _x5 _x19 h1)
  have h6 : ¬ p 1 2 := fun t => c152 h t h4
  have h7 : ¬ p 1 6 := fun t => c156 h t h5
  have h8 : ¬ q 0 3 := fun t => c496 h t _x39 h2 h6 h0 h1
  have h9 : p 2 5 := Classical.byContradiction (fun t => c371 h _x30 _x5 h3 t h0 _x36 h7 h2)
  have h10 : ¬ p 2 6 := fun t => c336 h t _x16 h8
  have h11 : q 0 4 := Classical.byContradiction (fun t => c288 h _x16 h9 t)
  exact c469 h h11 _x30 _x3 h6 h7 h10 h1
theorem c645 (_x9 : ¬ p 1 1) (_x21 : ¬ p 2 6) (_x24 : q 0 3) (_x18 : ¬ p 2 3) (_x17 : ¬ p 2 2) (_x15 : ¬ p 2 0) (_x30 : q 1 4) (_x3 : ¬ p 0 2) (_x5 : ¬ p 0 4) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c365 h _x30 _x5 _x3 _x36 _x21 _x18 t _x9)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c496 h _x24 _x39 _x9 t _x17 _x15)
  exact c152 h h1 h0
theorem c646 (_x16 : p 2 1) (_x31 : ¬ q 1 5) (_x32 : q 1 6) (_x34 : q 2 4) (_x35 : q 2 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : q 1 4 := Classical.byContradiction (fun t => c642 h t _x31 _x32 _x34 _x36 _x39)
  have h1 : ¬ p 0 2 := fun t => c449 h t _x31
  have h2 : ¬ p 0 4 := fun t => c443 h t _x31
  have h3 : ¬ p 2 0 := fun t => c262 h t _x16
  have h4 : ¬ p 2 2 := fun t => c263 h _x16 t
  have h5 : ¬ p 2 3 := fun t => c643 h t _x16 h0 h1 h2 _x32 _x34 _x36
  have h6 : p 2 4 := Classical.byContradiction (fun t => c644 h t h5 _x16 h0 h1 h2 _x32 _x36 _x39)
  have h7 : ¬ p 2 5 := fun t => c266 h h6 t
  have h8 : q 0 3 := Classical.byContradiction (fun t => c286 h _x16 h6 t)
  have h9 : ¬ p 2 6 := fun t => c328 h h6 t _x31
  have h10 : p 1 1 := Classical.byContradiction (fun t => c645 h t h9 h8 h5 h4 h3 h0 h1 h2 _x36 _x39)
  have h11 : ¬ p 1 0 := fun t => c150 h t h10
  have h12 : ¬ p 1 2 := fun t => c151 h h10 t
  have h13 : p 0 3 := Classical.byContradiction (fun t => c493 h h11 h12 _x36 _x32 t h5 h3)
  have h14 : ¬ p 0 5 := fun t => c432 h h13 t
  have h15 : p 1 3 := Classical.byContradiction (fun t => c471 h h8 t h12 _x35 h14 h9 h3)
  have h16 : ¬ p 1 5 := fun t => c135 h h10 h15 t
  have h17 : ¬ p 1 6 := fun t => c136 h h10 h15 t
  have h18 : q 0 2 := Classical.byContradiction (fun t => c172 h h10 h15 t)
  exact c499 h h18 _x34 h2 h17 h16 h7 h3
theorem c647 (_x9 : p 1 1) (_x21 : ¬ p 2 6) (_x15 : ¬ p 2 0) (_x20 : ¬ p 2 5) (_x18 : ¬ p 2 3) (_x16 : ¬ p 2 1) (_x30 : q 1 4) (_x5 : ¬ p 0 4) (_x32 : q 1 6) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 1 0 := fun t => c150 h t _x9
  have h1 : ¬ p 1 2 := fun t => c151 h _x9 t
  have h2 : p 0 3 := Classical.byContradiction (fun t => c493 h h0 h1 _x36 _x32 t _x18 _x15)
  have h3 : ¬ p 0 5 := fun t => c432 h h2 t
  have h4 : p 1 5 := Classical.byContradiction (fun t => c374 h _x30 _x5 h3 t h1 _x36 _x21 _x16)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c484 h _x30 t h1 _x36 h3 _x20 _x16)
  exact c154 h h5 h4
theorem c648 (_x19 : p 2 4) (_x18 : ¬ p 2 3) (_x16 : ¬ p 2 1) (_x30 : q 1 4) (_x31 : ¬ q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c449 h t _x31
  have h1 : ¬ p 0 4 := fun t => c443 h t _x31
  have h2 : ¬ p 2 5 := fun t => c266 h _x19 t
  have h3 : ¬ p 2 0 := fun t => c275 h t _x19 _x31
  have h4 : ¬ p 2 6 := fun t => c328 h _x19 t _x31
  have h5 : ¬ p 1 1 := fun t => c647 h t h4 h3 h2 _x18 _x16 _x30 h1 _x32 _x36
  have h6 : p 1 3 := Classical.byContradiction (fun t => c365 h _x30 h1 h0 _x36 h4 _x18 t h5)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c372 h _x30 h1 h0 _x36 h4 h2 t h5)
  have h8 : p 1 0 := Classical.byContradiction (fun t => c361 h t h5 _x30 h1 h0 _x36 h4 h3)
  exact c125 h h8 h6 h7
theorem c649 (_x9 : ¬ p 1 1) (_x18 : ¬ p 2 3) (_x16 : ¬ p 2 1) (_x30 : q 1 4) (_x31 : ¬ q 1 5) (_x32 : q 1 6) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c648 h t _x18 _x16 _x30 _x31 _x32 _x36
  have h1 : ¬ p 0 2 := fun t => c449 h t _x31
  have h2 : ¬ p 0 4 := fun t => c443 h t _x31
  have h3 : ¬ p 0 5 := fun t => c592 h t _x18 _x9 h0 h1 _x32 _x36
  have h4 : p 1 3 := Classical.byContradiction (fun t => c412 h _x32 _x36 h1 h2 h0 _x18 t _x9)
  have h5 : ¬ p 1 2 := fun t => c152 h t h4
  have h6 : ¬ p 1 4 := fun t => c153 h h4 t
  have h7 : p 2 5 := Classical.byContradiction (fun t => c484 h _x30 h6 h5 _x36 h3 t _x16)
  have h8 : ¬ p 2 6 := fun t => c267 h h7 t
  have h9 : p 1 5 := Classical.byContradiction (fun t => c374 h _x30 h2 h3 t h5 _x36 h8 _x16)
  have h10 : ¬ p 1 6 := fun t => c155 h h9 t
  have h11 : ¬ p 1 0 := fun t => c125 h t h4 h9
  have h12 : q 0 4 := Classical.byContradiction (fun t => c211 h h4 h9 t)
  have h13 : p 2 0 := Classical.byContradiction (fun t => c470 h h11 h5 _x36 _x30 h0 t)
  have h14 : p 2 2 := Classical.byContradiction (fun t => c474 h h12 _x30 h1 t h8 h10 h11)
  exact c313 h h13 h14 _x31
theorem c650 (_x18 : ¬ p 2 3) (_x16 : ¬ p 2 1) (_x31 : ¬ q 1 5) (_x32 : q 1 6) (_x34 : q 2 4) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : q 1 4 := Classical.byContradiction (fun t => c642 h t _x31 _x32 _x34 _x36 _x39)
  have h1 : ¬ p 0 2 := fun t => c449 h t _x31
  have h2 : ¬ p 0 4 := fun t => c443 h t _x31
  have h3 : ¬ p 2 4 := fun t => c648 h t _x18 _x16 h0 _x31 _x32 _x36
  have h4 : p 1 1 := Classical.byContradiction (fun t => c649 h t _x18 _x16 h0 _x31 _x32 _x36)
  have h5 : ¬ p 1 0 := fun t => c150 h t h4
  have h6 : ¬ p 1 2 := fun t => c151 h h4 t
  have h7 : p 2 0 := Classical.byContradiction (fun t => c508 h h4 t h3 h0 _x36)
  have h8 : ¬ p 2 6 := fun t => c268 h t h7
  have h9 : ¬ p 2 2 := fun t => c313 h h7 t _x31
  have h10 : ¬ q 0 3 := fun t => c500 h t _x39 _x16 h9 h6 h5
  have h11 : ¬ p 1 4 := fun t => c174 h h4 t h10
  have h12 : ¬ p 1 6 := fun t => c224 h t h4 h10
  have h13 : p 1 3 := Classical.byContradiction (fun t => c414 h _x32 _x36 h1 h2 h11 t _x18 _x16)
  have h14 : ¬ q 0 2 := fun t => c498 h t _x34 h2 _x16 h8 h12 h5
  exact c172 h h4 h13 h14
theorem c651 (_x9 : p 1 1) (_x18 : p 2 3) (_x16 : ¬ p 2 1) (_x30 : q 1 4) (_x3 : ¬ p 0 2) (_x5 : ¬ p 0 4) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c265 h _x18 t
  have h1 : ¬ p 2 2 := fun t => c264 h t _x18
  have h2 : ¬ p 1 0 := fun t => c150 h t _x9
  have h3 : ¬ p 1 2 := fun t => c151 h _x9 t
  have h4 : p 2 0 := Classical.byContradiction (fun t => c508 h _x9 t h0 _x30 _x36)
  have h5 : ¬ q 0 3 := fun t => c500 h t _x39 _x16 h1 h3 h2
  have h6 : ¬ p 2 5 := fun t => c237 h h4 _x18 t
  have h7 : ¬ p 1 4 := fun t => c174 h _x9 t h5
  have h8 : ¬ p 1 6 := fun t => c224 h t _x9 h5
  have h9 : p 1 5 := Classical.byContradiction (fun t => c363 h _x30 _x5 _x3 _x36 h8 t h6 _x16)
  have h10 : p 1 3 := Classical.byContradiction (fun t => c483 h _x30 h7 t _x39 _x3 h1 _x16)
  exact c135 h _x9 h10 h9
theorem c652 (_x15 : p 2 0) (_x18 : p 2 3) (_x16 : ¬ p 2 1) (_x30 : q 1 4) (_x3 : ¬ p 0 2) (_x5 : ¬ p 0 4) (_x32 : q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 1 1 := fun t => c651 h t _x18 _x16 _x30 _x3 _x5 _x36 _x39
  have h1 : ¬ p 2 4 := fun t => c265 h _x18 t
  have h2 : ¬ p 2 2 := fun t => c264 h t _x18
  have h3 : ¬ p 2 6 := fun t => c268 h t _x15
  have h4 : ¬ p 2 5 := fun t => c237 h _x15 _x18 t
  have h5 : p 1 5 := Classical.byContradiction (fun t => c372 h _x30 _x5 _x3 _x36 h3 h4 t h0)
  have h6 : ¬ p 1 4 := fun t => c154 h t h5
  have h7 : p 1 2 := Classical.byContradiction (fun t => c610 h t h5 h0 h4 h1 _x16 _x3 _x30 _x32 _x36)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c483 h _x30 h6 t _x39 _x3 h2 _x16)
  exact c152 h h7 h8
theorem c653 (_x32 : q 1 6) (_x34 : q 2 4) (_x41 : q 4 6) (_x39 : q 3 6) (_x35 : q 2 5) (_x36 : q 2 6) : False := by
  have h0 : ¬ q 1 5 := fun t => c633 h t _x32 _x41 _x34 _x35 _x36 _x39
  have h1 : ¬ p 0 4 := fun t => c443 h t h0
  have h2 : ¬ p 0 2 := fun t => c449 h t h0
  have h3 : q 1 4 := Classical.byContradiction (fun t => c642 h t h0 _x32 _x34 _x36 _x39)
  have h4 : ¬ p 2 1 := fun t => c646 h t h0 _x32 _x34 _x35 _x36 _x39
  have h5 : p 2 3 := Classical.byContradiction (fun t => c650 h t h4 h0 _x32 _x34 _x36 _x39)
  have h6 : ¬ p 2 2 := fun t => c264 h t h5
  have h7 : ¬ p 2 4 := fun t => c265 h h5 t
  have h8 : ¬ p 1 1 := fun t => c651 h t h5 h4 h3 h2 h1 _x36 _x39
  have h9 : ¬ p 2 0 := fun t => c652 h t h5 h4 h3 h2 h1 _x32 _x36 _x39
  have h10 : p 1 0 := Classical.byContradiction (fun t => c411 h t h8 _x32 _x36 h2 h1 h7 h9)
  have h11 : ¬ p 1 6 := fun t => c156 h t h10
  have h12 : ¬ p 1 4 := fun t => c163 h h10 t h0
  have h13 : ¬ p 1 2 := fun t => c201 h h10 t h0
  have h14 : p 1 3 := Classical.byContradiction (fun t => c483 h h3 h12 t _x39 h2 h6 h4)
  have h15 : ¬ q 1 3 := fun t => c456 h t _x39 h1 h12 h13 h6 h4
  have h16 : ¬ p 1 5 := fun t => c125 h h10 h14 t
  have h17 : p 2 5 := Classical.byContradiction (fun t => c607 h h10 h16 t h4 h15 h3 _x32 _x36)
  have h18 : ¬ p 2 6 := fun t => c267 h h17 t
  have h19 : q 0 4 := Classical.byContradiction (fun t => c323 h h5 h17 t)
  exact c469 h h19 h3 h2 h13 h11 h18 h9
theorem c654 (_x10 : ¬ p 1 2) (_x15 : ¬ p 2 0) (_x18 : p 2 3) (_x30 : q 1 4) (_x16 : ¬ p 2 1) (_x32 : ¬ q 1 6) (_x36 : q 2 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 2 4 := fun t => c265 h _x18 t
  have h1 : ¬ p 2 2 := fun t => c264 h t _x18
  have h2 : ¬ p 0 5 := fun t => c445 h t _x32
  have h3 : p 1 5 := Classical.byContradiction (fun t => c472 h _x30 _x41 h2 t _x10 h1 _x16)
  have h4 : p 1 0 := Classical.byContradiction (fun t => c470 h t _x10 _x36 _x30 h0 _x15)
  exact c165 h h4 h3 _x32
theorem c655 (_x15 : ¬ p 2 0) (_x18 : p 2 3) (_x5 : ¬ p 0 4) (_x16 : ¬ p 2 1) (_x32 : ¬ q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  have h1 : ¬ p 0 6 := fun t => c438 h t
  have h2 : ¬ p 0 2 := fun t => c440 h t _x32
  have h3 : ¬ p 0 5 := fun t => c445 h t _x32
  have h4 : p 0 3 := Classical.byContradiction (fun t => c2 h h0 h2 t _x5 h3 h1)
  have h5 : q 1 4 := Classical.byContradiction (fun t => c441 h h4 t)
  have h6 : ¬ p 1 1 := fun t => c651 h t _x18 _x16 h5 h2 _x5 _x36 _x39
  have h7 : ¬ p 2 2 := fun t => c264 h t _x18
  have h8 : p 1 2 := Classical.byContradiction (fun t => c654 h t _x15 _x18 h5 _x16 _x32 _x36 _x41)
  have h9 : ¬ p 1 3 := fun t => c152 h h8 t
  have h10 : p 1 4 := Classical.byContradiction (fun t => c483 h h5 t h9 _x39 h2 h7 _x16)
  have h11 : ¬ q 0 3 := fun t => c377 h t h9 h6 h5 _x5 h2 h7 _x15
  exact c207 h h8 h10 h11
theorem c656 (_x18 : p 2 3) (_x5 : ¬ p 0 4) (_x16 : ¬ p 2 1) (_x32 : ¬ q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  have h1 : ¬ p 0 6 := fun t => c438 h t
  have h2 : ¬ p 0 2 := fun t => c440 h t _x32
  have h3 : ¬ p 0 5 := fun t => c445 h t _x32
  have h4 : p 0 3 := Classical.byContradiction (fun t => c2 h h0 h2 t _x5 h3 h1)
  have h5 : q 1 4 := Classical.byContradiction (fun t => c441 h h4 t)
  have h6 : ¬ p 2 2 := fun t => c264 h t _x18
  have h7 : ¬ p 1 1 := fun t => c651 h t _x18 _x16 h5 h2 _x5 _x36 _x39
  have h8 : p 2 0 := Classical.byContradiction (fun t => c655 h t _x18 _x5 _x16 _x32 _x36 _x39 _x41)
  have h9 : ¬ p 2 6 := fun t => c268 h t h8
  have h10 : ¬ p 2 5 := fun t => c277 h h8 t _x32
  have h11 : p 1 5 := Classical.byContradiction (fun t => c372 h h5 _x5 h2 _x36 h9 h10 t h7)
  have h12 : p 1 6 := Classical.byContradiction (fun t => c371 h h5 _x5 h3 h10 h6 _x36 t h7)
  exact c155 h h11 h12
theorem c657 (_x9 : ¬ p 1 1) (_x15 : p 2 0) (_x5 : ¬ p 0 4) (_x32 : ¬ q 1 6) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  have h1 : ¬ p 0 6 := fun t => c438 h t
  have h2 : ¬ p 2 5 := fun t => c277 h _x15 t _x32
  have h3 : ¬ p 2 2 := fun t => c272 h _x15 t _x32
  have h4 : ¬ p 2 6 := fun t => c268 h t _x15
  have h5 : ¬ p 0 2 := fun t => c440 h t _x32
  have h6 : ¬ p 0 5 := fun t => c445 h t _x32
  have h7 : p 0 3 := Classical.byContradiction (fun t => c2 h h0 h5 t _x5 h6 h1)
  have h8 : q 1 4 := Classical.byContradiction (fun t => c441 h h7 t)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c372 h h8 _x5 h5 _x36 h4 h2 t _x9)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c371 h h8 _x5 h6 h2 h3 _x36 t _x9)
  exact c155 h h9 h10
theorem c658 (_x15 : p 2 0) (_x5 : ¬ p 0 4) (_x16 : ¬ p 2 1) (_x32 : ¬ q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  have h1 : ¬ p 0 6 := fun t => c438 h t
  have h2 : ¬ p 0 2 := fun t => c440 h t _x32
  have h3 : ¬ p 0 5 := fun t => c445 h t _x32
  have h4 : p 0 3 := Classical.byContradiction (fun t => c2 h h0 h2 t _x5 h3 h1)
  have h5 : q 1 4 := Classical.byContradiction (fun t => c441 h h4 t)
  have h6 : ¬ p 2 2 := fun t => c272 h _x15 t _x32
  have h7 : ¬ p 2 5 := fun t => c277 h _x15 t _x32
  have h8 : p 1 1 := Classical.byContradiction (fun t => c657 h t _x15 _x5 _x32 _x36)
  have h9 : ¬ p 1 0 := fun t => c150 h t h8
  have h10 : ¬ p 1 2 := fun t => c151 h h8 t
  have h11 : ¬ q 0 3 := fun t => c500 h t _x39 _x16 h6 h10 h9
  have h12 : p 1 4 := Classical.byContradiction (fun t => c484 h h5 t h10 _x36 h3 h7 _x16)
  exact c174 h h8 h12 h11
theorem c659 (_x9 : p 1 1) (_x17 : ¬ p 2 2) (_x15 : ¬ p 2 0) (_x30 : q 1 4) (_x31 : ¬ q 1 5) (_x16 : ¬ p 2 1) (_x6 : ¬ p 0 5) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 1 0 := fun t => c150 h t _x9
  have h1 : ¬ p 1 2 := fun t => c151 h _x9 t
  have h2 : p 2 4 := Classical.byContradiction (fun t => c508 h _x9 _x15 t _x30 _x36)
  have h3 : ¬ q 0 3 := fun t => c500 h t _x39 _x16 _x17 h1 h0
  have h4 : p 1 5 := Classical.byContradiction (fun t => c472 h _x30 _x41 _x6 t h1 _x17 _x16)
  have h5 : ¬ p 2 5 := fun t => c266 h h2 t
  have h6 : ¬ p 2 6 := fun t => c328 h h2 t _x31
  have h7 : ¬ p 1 6 := fun t => c224 h t _x9 h3
  have h8 : q 0 4 := Classical.byContradiction (fun t => c176 h _x9 h4 t)
  exact c518 h _x6 h4 h7 _x16 h5 h6 h8 _x30 _x36
theorem c660 (_x14 : p 1 6) (_x17 : ¬ p 2 2) (_x30 : q 1 4) (_x31 : ¬ q 1 5) (_x16 : ¬ p 2 1) (_x6 : ¬ p 0 5) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 1 5 := fun t => c155 h t _x14
  have h1 : ¬ p 1 2 := fun t => c186 h t _x14 _x31
  exact c472 h _x30 _x41 _x6 h0 h1 _x17 _x16
theorem c661 (_x17 : ¬ p 2 2) (_x31 : ¬ q 1 5) (_x16 : ¬ p 2 1) (_x32 : ¬ q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  have h1 : ¬ p 0 6 := fun t => c438 h t
  have h2 : ¬ p 0 4 := fun t => c443 h t _x31
  have h3 : ¬ p 2 0 := fun t => c658 h t h2 _x16 _x32 _x36 _x39
  have h4 : ¬ p 2 3 := fun t => c656 h t h2 _x16 _x32 _x36 _x39 _x41
  have h5 : ¬ p 0 2 := fun t => c440 h t _x32
  have h6 : ¬ p 0 5 := fun t => c445 h t _x32
  have h7 : p 0 3 := Classical.byContradiction (fun t => c2 h h0 h5 t h2 h6 h1)
  have h8 : q 1 4 := Classical.byContradiction (fun t => c441 h h7 t)
  have h9 : ¬ p 1 1 := fun t => c659 h t _x17 h3 h8 _x31 _x16 h6 _x36 _x39 _x41
  have h10 : ¬ p 1 6 := fun t => c660 h t _x17 h8 _x31 _x16 h6 _x41
  have h11 : p 1 3 := Classical.byContradiction (fun t => c362 h h8 h2 h5 _x36 h10 t h4 _x16)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c371 h h8 h2 h6 t _x17 _x36 h10 h9)
  have h13 : ¬ p 1 2 := fun t => c152 h t h11
  have h14 : ¬ p 2 4 := fun t => c266 h t h12
  have h15 : p 1 5 := Classical.byContradiction (fun t => c472 h h8 _x41 h6 t h13 _x17 _x16)
  have h16 : p 1 0 := Classical.byContradiction (fun t => c470 h t h13 _x36 h8 h14 h3)
  exact c165 h h16 h15 _x32
theorem c662 (_x8 : p 1 0) (_x21 : ¬ p 2 6) (_x5 : ¬ p 0 4) (_x16 : ¬ p 2 1) (_x32 : ¬ q 1 6) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  have h1 : ¬ p 0 6 := fun t => c438 h t
  have h2 : ¬ p 0 2 := fun t => c440 h t _x32
  have h3 : ¬ p 0 5 := fun t => c445 h t _x32
  have h4 : p 0 3 := Classical.byContradiction (fun t => c2 h h0 h2 t _x5 h3 h1)
  have h5 : q 1 4 := Classical.byContradiction (fun t => c441 h h4 t)
  have h6 : ¬ p 1 2 := fun t => c160 h _x8 t _x32
  have h7 : ¬ p 1 5 := fun t => c165 h _x8 t _x32
  exact c374 h h5 _x5 h3 h7 h6 _x36 _x21 _x16
theorem c663 (_x31 : ¬ q 1 5) (_x16 : ¬ p 2 1) (_x32 : ¬ q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 0 6 := fun t => c438 h t
  have h1 : ¬ p 0 1 := fun t => c437 h t
  have h2 : ¬ p 0 5 := fun t => c445 h t _x32
  have h3 : ¬ p 0 2 := fun t => c440 h t _x32
  have h4 : ¬ p 0 4 := fun t => c443 h t _x31
  have h5 : p 0 3 := Classical.byContradiction (fun t => c2 h h1 h3 t h4 h2 h0)
  have h6 : q 1 4 := Classical.byContradiction (fun t => c441 h h5 t)
  have h7 : ¬ p 2 0 := fun t => c658 h t h4 _x16 _x32 _x36 _x39
  have h8 : p 2 2 := Classical.byContradiction (fun t => c661 h t _x31 _x16 _x32 _x36 _x39 _x41)
  have h9 : ¬ p 2 6 := fun t => c298 h h8 t _x31
  have h10 : ¬ p 1 0 := fun t => c662 h t h9 h4 _x16 _x32 _x36
  have h11 : p 1 1 := Classical.byContradiction (fun t => c361 h h10 t h6 h4 h3 _x36 h9 h7)
  have h12 : ¬ p 1 2 := fun t => c151 h h11 t
  have h13 : p 2 4 := Classical.byContradiction (fun t => c508 h h11 h7 t h6 _x36)
  have h14 : p 1 5 := Classical.byContradiction (fun t => c374 h h6 h4 h2 t h12 _x36 h9 _x16)
  have h15 : ¬ p 2 5 := fun t => c266 h h13 t
  have h16 : ¬ p 1 6 := fun t => c155 h h14 t
  have h17 : q 0 4 := Classical.byContradiction (fun t => c176 h h11 h14 t)
  exact c518 h h2 h14 h16 _x16 h15 h9 h17 h6 _x36
theorem c664 (_x19 : p 2 4) (_x15 : ¬ p 2 0) (_x17 : p 2 2) (_x30 : q 1 4) (_x31 : q 1 5) (_x16 : ¬ p 2 1) (_x6 : ¬ p 0 5) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 2 3 := fun t => c264 h _x17 t
  have h1 : ¬ p 2 5 := fun t => c266 h _x19 t
  have h2 : q 1 3 := Classical.byContradiction (fun t => c294 h _x17 _x19 t)
  have h3 : q 0 3 := Classical.byContradiction (fun t => c319 h _x17 _x19 t)
  have h4 : ¬ p 1 5 := fun t => c542 h _x6 t _x15 _x16 h1 h0 _x30 _x31 _x36 _x39
  exact c565 h h4 h1 _x16 h3 h2 _x30 _x31 _x36 _x39 _x41
theorem c665 (_x17 : p 2 2) (_x30 : q 1 4) (_x16 : ¬ p 2 1) (_x32 : ¬ q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : q 1 5 := Classical.byContradiction (fun t => c663 h t _x16 _x32 _x36 _x39 _x41)
  have h1 : ¬ p 0 5 := fun t => c445 h t _x32
  have h2 : ¬ p 0 2 := fun t => c440 h t _x32
  have h3 : ¬ p 2 3 := fun t => c264 h _x17 t
  have h4 : ¬ p 2 0 := fun t => c272 h t _x17 _x32
  have h5 : ¬ p 2 4 := fun t => c664 h t h4 _x17 _x30 h0 _x16 h1 _x36 _x39 _x41
  have h6 : ¬ p 1 1 := fun t => c508 h t h4 h5 _x30 _x36
  have h7 : p 1 0 := Classical.byContradiction (fun t => c478 h t h6 h0 h1 _x39 h3 h4)
  have h8 : ¬ p 1 6 := fun t => c156 h t h7
  have h9 : ¬ p 1 2 := fun t => c160 h h7 t _x32
  have h10 : ¬ p 1 5 := fun t => c165 h h7 t _x32
  have h11 : p 0 3 := Classical.byContradiction (fun t => c492 h h0 h10 h9 _x36 t h3 _x16)
  have h12 : ¬ p 2 5 := fun t => c618 h h1 h9 h10 t _x16 _x30 h0 _x36 _x41
  have h13 : ¬ p 0 4 := fun t => c431 h h11 t
  exact c363 h _x30 h13 h2 _x36 h8 h10 h12 _x16
theorem c666 (_x13 : ¬ p 1 5) (_x30 : q 1 4) (_x16 : ¬ p 2 1) (_x32 : ¬ q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 2 2 := fun t => c665 h t _x30 _x16 _x32 _x36 _x39 _x41
  have h1 : q 1 5 := Classical.byContradiction (fun t => c663 h t _x16 _x32 _x36 _x39 _x41)
  have h2 : ¬ p 0 5 := fun t => c445 h t _x32
  have h3 : ¬ p 0 2 := fun t => c440 h t _x32
  have h4 : p 1 2 := Classical.byContradiction (fun t => c472 h _x30 _x41 h2 _x13 t h0 _x16)
  have h5 : ¬ p 1 3 := fun t => c152 h h4 t
  have h6 : p 1 4 := Classical.byContradiction (fun t => c483 h _x30 t h5 _x39 h3 h0 _x16)
  have h7 : q 1 3 := Classical.byContradiction (fun t => c182 h h4 h6 t)
  have h8 : q 0 3 := Classical.byContradiction (fun t => c207 h h4 h6 t)
  have h9 : ¬ p 1 6 := fun t => c144 h h4 h6 t
  have h10 : ¬ p 2 6 := fun t => c507 h t h8 h7 _x30 h1 _x36 _x39
  have h11 : p 2 5 := Classical.byContradiction (fun t => c565 h _x13 t _x16 h8 h7 _x30 h1 _x36 _x39 _x41)
  have h12 : p 2 0 := Classical.byContradiction (fun t => c462 h h8 h7 h2 _x13 h9 h10 t)
  exact c277 h h12 h11 _x32
theorem c667 (_x30 : q 1 4) (_x16 : ¬ p 2 1) (_x32 : ¬ q 1 6) (_x36 : q 2 6) (_x39 : q 3 6) (_x41 : q 4 6) : False := by
  have h0 : q 1 5 := Classical.byContradiction (fun t => c663 h t _x16 _x32 _x36 _x39 _x41)
  have h1 : ¬ p 0 5 := fun t => c445 h t _x32
  have h2 : ¬ p 0 2 := fun t => c440 h t _x32
  have h3 : ¬ p 2 2 := fun t => c665 h t _x30 _x16 _x32 _x36 _x39 _x41
  have h4 : p 1 5 := Classical.byContradiction (fun t => c666 h t _x30 _x16 _x32 _x36 _x39 _x41)
  have h5 : ¬ p 1 4 := fun t => c154 h t h4
  have h6 : ¬ p 1 0 := fun t => c165 h t h4 _x32
  have h7 : p 1 3 := Classical.byContradiction (fun t => c483 h _x30 h5 t _x39 h2 h3 _x16)
  have h8 : ¬ p 1 2 := fun t => c152 h t h7
  have h9 : q 0 4 := Classical.byContradiction (fun t => c211 h h7 h4 t)
  have h10 : p 2 4 := Classical.byContradiction (fun t => c402 h h9 t _x16 h0 h1 h2 h8 h6)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c484 h _x30 h5 h8 _x36 h1 t _x16)
  exact c266 h h10 h11
theorem c668 (_x13 : p 1 5) (_x17 : ¬ p 2 2) (_x30 : ¬ q 1 4) (_x31 : q 1 5) (_x16 : ¬ p 2 1) (_x6 : ¬ p 0 5) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 0 3 := fun t => c441 h t _x30
  have h1 : ¬ p 1 6 := fun t => c155 h _x13 t
  have h2 : ¬ p 1 2 := fun t => c184 h t _x13 _x30
  exact c396 h _x31 _x6 h0 _x39 h1 h2 _x17 _x16
end A5.Eight
