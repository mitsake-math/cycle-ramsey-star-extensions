import A5EightS00
namespace A5.Eight
variable {p : P} {q : Q} (h : Bad p q)
include h
theorem c347 (_x29 : q 1 3) (_x4 : ¬ p 0 3) (_x5 : ¬ p 0 4) (_x19 : ¬ p 2 4) (_x17 : ¬ p 2 2) (_x10 : ¬ p 1 2) (_x13 : ¬ p 1 5) (_x31 : q 1 5) : False := by
  exact h.ring (.inr 1) (.inr 3) (.inl 0) (.inr 4) (.inl 2) (.inr 2) (.inl 1) (.inr 5) (by decide) _x29 _x4 _x5 _x19 _x17 _x10 _x13 _x31
theorem c348 (_x29 : q 1 3) (_x4 : ¬ p 0 3) (_x5 : ¬ p 0 4) (_x19 : ¬ p 2 4) (_x20 : ¬ p 2 5) (_x13 : ¬ p 1 5) (_x14 : ¬ p 1 6) (_x32 : q 1 6) : False := by
  exact h.ring (.inr 1) (.inr 3) (.inl 0) (.inr 4) (.inl 2) (.inr 5) (.inl 1) (.inr 6) (by decide) _x29 _x4 _x5 _x19 _x20 _x13 _x14 _x32
theorem c349 (_x29 : q 1 3) (_x39 : q 3 6) (_x7 : ¬ p 0 6) (_x6 : ¬ p 0 5) (_x13 : ¬ p 1 5) (_x10 : ¬ p 1 2) (_x17 : ¬ p 2 2) (_x16 : ¬ p 2 1) : False := by
  exact h.ring (.inr 1) (.inr 3) (.inr 6) (.inl 0) (.inr 5) (.inl 1) (.inr 2) (.inl 2) (by decide) _x29 _x39 _x7 _x6 _x13 _x10 _x17 _x16
theorem c350 (_x29 : q 1 3) (_x4 : ¬ p 0 3) (_x5 : ¬ p 0 4) (_x12 : ¬ p 1 4) (_x14 : ¬ p 1 6) (_x21 : ¬ p 2 6) (_x20 : ¬ p 2 5) (_x31 : q 1 5) : False := by
  exact h.ring (.inr 1) (.inr 3) (.inl 0) (.inr 4) (.inl 1) (.inr 6) (.inl 2) (.inr 5) (by decide) _x29 _x4 _x5 _x12 _x14 _x21 _x20 _x31
theorem c351 (_x29 : q 1 3) (_x4 : ¬ p 0 3) (_x5 : ¬ p 0 4) (_x19 : ¬ p 2 4) (_x21 : ¬ p 2 6) (_x14 : ¬ p 1 6) (_x13 : ¬ p 1 5) (_x31 : q 1 5) : False := by
  exact h.ring (.inr 1) (.inr 3) (.inl 0) (.inr 4) (.inl 2) (.inr 6) (.inl 1) (.inr 5) (by decide) _x29 _x4 _x5 _x19 _x21 _x14 _x13 _x31
theorem c352 (_x26 : q 0 5) (_x31 : q 1 5) (_x2 : ¬ p 0 1) (_x5 : ¬ p 0 4) (_x12 : ¬ p 1 4) (_x11 : ¬ p 1 3) (_x18 : ¬ p 2 3) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inr 5) (.inr 1) (.inl 0) (.inr 4) (.inl 1) (.inr 3) (.inl 2) (by decide) _x26 _x31 _x2 _x5 _x12 _x11 _x18 _x15
theorem c353 (_x24 : q 0 3) (_x29 : q 1 3) (_x2 : ¬ p 0 1) (_x6 : ¬ p 0 5) (_x13 : ¬ p 1 5) (_x10 : ¬ p 1 2) (_x17 : ¬ p 2 2) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inr 3) (.inr 1) (.inl 0) (.inr 5) (.inl 1) (.inr 2) (.inl 2) (by decide) _x24 _x29 _x2 _x6 _x13 _x10 _x17 _x15
theorem c354 (_x24 : q 0 3) (_x29 : q 1 3) (_x2 : ¬ p 0 1) (_x6 : ¬ p 0 5) (_x13 : ¬ p 1 5) (_x14 : ¬ p 1 6) (_x21 : ¬ p 2 6) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inr 3) (.inr 1) (.inl 0) (.inr 5) (.inl 1) (.inr 6) (.inl 2) (by decide) _x24 _x29 _x2 _x6 _x13 _x14 _x21 _x15
theorem c355 (_x29 : q 1 3) (_x4 : ¬ p 0 3) (_x5 : ¬ p 0 4) (_x12 : ¬ p 1 4) (_x10 : ¬ p 1 2) (_x36 : q 2 6) (_x21 : ¬ p 2 6) (_x16 : ¬ p 2 1) : False := by
  exact h.ring (.inr 1) (.inr 3) (.inl 0) (.inr 4) (.inl 1) (.inr 2) (.inr 6) (.inl 2) (by decide) _x29 _x4 _x5 _x12 _x10 _x36 _x21 _x16
theorem c356 (_x24 : q 0 3) (_x29 : q 1 3) (_x2 : ¬ p 0 1) (_x7 : ¬ p 0 6) (_x14 : ¬ p 1 6) (_x12 : ¬ p 1 4) (_x19 : ¬ p 2 4) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inr 3) (.inr 1) (.inl 0) (.inr 6) (.inl 1) (.inr 4) (.inl 2) (by decide) _x24 _x29 _x2 _x7 _x14 _x12 _x19 _x15
theorem c357 (_x24 : q 0 3) (_x29 : q 1 3) (_x2 : ¬ p 0 1) (_x6 : ¬ p 0 5) (_x20 : ¬ p 2 5) (_x21 : ¬ p 2 6) (_x14 : ¬ p 1 6) (_x8 : ¬ p 1 0) : False := by
  exact h.ring (.inr 0) (.inr 3) (.inr 1) (.inl 0) (.inr 5) (.inl 2) (.inr 6) (.inl 1) (by decide) _x24 _x29 _x2 _x6 _x20 _x21 _x14 _x8
theorem c358 (_x29 : q 1 3) (_x4 : ¬ p 0 3) (_x5 : ¬ p 0 4) (_x12 : ¬ p 1 4) (_x14 : ¬ p 1 6) (_x36 : q 2 6) (_x17 : ¬ p 2 2) (_x16 : ¬ p 2 1) : False := by
  exact h.ring (.inr 1) (.inr 3) (.inl 0) (.inr 4) (.inl 1) (.inr 6) (.inr 2) (.inl 2) (by decide) _x29 _x4 _x5 _x12 _x14 _x36 _x17 _x16
theorem c359 (_x25 : q 0 4) (_x30 : q 1 4) (_x2 : ¬ p 0 1) (_x4 : ¬ p 0 3) (_x18 : ¬ p 2 3) (_x21 : ¬ p 2 6) (_x14 : ¬ p 1 6) (_x8 : ¬ p 1 0) : False := by
  exact h.ring (.inr 0) (.inr 4) (.inr 1) (.inl 0) (.inr 3) (.inl 2) (.inr 6) (.inl 1) (by decide) _x25 _x30 _x2 _x4 _x18 _x21 _x14 _x8
theorem c360 (_x26 : q 0 5) (_x31 : q 1 5) (_x2 : ¬ p 0 1) (_x5 : ¬ p 0 4) (_x19 : ¬ p 2 4) (_x18 : ¬ p 2 3) (_x11 : ¬ p 1 3) (_x8 : ¬ p 1 0) : False := by
  exact h.ring (.inr 0) (.inr 5) (.inr 1) (.inl 0) (.inr 4) (.inl 2) (.inr 3) (.inl 1) (by decide) _x26 _x31 _x2 _x5 _x19 _x18 _x11 _x8
theorem c361 (_x8 : ¬ p 1 0) (_x9 : ¬ p 1 1) (_x30 : q 1 4) (_x5 : ¬ p 0 4) (_x3 : ¬ p 0 2) (_x36 : q 2 6) (_x21 : ¬ p 2 6) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inl 1) (.inr 1) (.inr 4) (.inl 0) (.inr 2) (.inr 6) (.inl 2) (by decide) _x8 _x9 _x30 _x5 _x3 _x36 _x21 _x15
theorem c362 (_x30 : q 1 4) (_x5 : ¬ p 0 4) (_x3 : ¬ p 0 2) (_x36 : q 2 6) (_x14 : ¬ p 1 6) (_x11 : ¬ p 1 3) (_x18 : ¬ p 2 3) (_x16 : ¬ p 2 1) : False := by
  exact h.ring (.inr 1) (.inr 4) (.inl 0) (.inr 2) (.inr 6) (.inl 1) (.inr 3) (.inl 2) (by decide) _x30 _x5 _x3 _x36 _x14 _x11 _x18 _x16
theorem c363 (_x30 : q 1 4) (_x5 : ¬ p 0 4) (_x3 : ¬ p 0 2) (_x36 : q 2 6) (_x14 : ¬ p 1 6) (_x13 : ¬ p 1 5) (_x20 : ¬ p 2 5) (_x16 : ¬ p 2 1) : False := by
  exact h.ring (.inr 1) (.inr 4) (.inl 0) (.inr 2) (.inr 6) (.inl 1) (.inr 5) (.inl 2) (by decide) _x30 _x5 _x3 _x36 _x14 _x13 _x20 _x16
theorem c365 (_x30 : q 1 4) (_x5 : ¬ p 0 4) (_x3 : ¬ p 0 2) (_x36 : q 2 6) (_x21 : ¬ p 2 6) (_x18 : ¬ p 2 3) (_x11 : ¬ p 1 3) (_x9 : ¬ p 1 1) : False := by
  exact h.ring (.inr 1) (.inr 4) (.inl 0) (.inr 2) (.inr 6) (.inl 2) (.inr 3) (.inl 1) (by decide) _x30 _x5 _x3 _x36 _x21 _x18 _x11 _x9
theorem c367 (_x25 : q 0 4) (_x30 : q 1 4) (_x2 : ¬ p 0 1) (_x3 : ¬ p 0 2) (_x10 : ¬ p 1 2) (_x14 : ¬ p 1 6) (_x21 : ¬ p 2 6) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inr 4) (.inr 1) (.inl 0) (.inr 2) (.inl 1) (.inr 6) (.inl 2) (by decide) _x25 _x30 _x2 _x3 _x10 _x14 _x21 _x15
theorem c368 (_x8 : ¬ p 1 0) (_x10 : ¬ p 1 2) (_x36 : q 2 6) (_x7 : ¬ p 0 6) (_x2 : ¬ p 0 1) (_x30 : q 1 4) (_x19 : ¬ p 2 4) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inl 1) (.inr 2) (.inr 6) (.inl 0) (.inr 1) (.inr 4) (.inl 2) (by decide) _x8 _x10 _x36 _x7 _x2 _x30 _x19 _x15
theorem c369 (_x24 : q 0 3) (_x11 : ¬ p 1 3) (_x10 : ¬ p 1 2) (_x35 : q 2 5) (_x6 : ¬ p 0 5) (_x7 : ¬ p 0 6) (_x21 : ¬ p 2 6) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inr 3) (.inl 1) (.inr 2) (.inr 5) (.inl 0) (.inr 6) (.inl 2) (by decide) _x24 _x11 _x10 _x35 _x6 _x7 _x21 _x15
theorem c370 (_x30 : q 1 4) (_x41 : q 4 6) (_x7 : ¬ p 0 6) (_x6 : ¬ p 0 5) (_x13 : ¬ p 1 5) (_x10 : ¬ p 1 2) (_x17 : ¬ p 2 2) (_x16 : ¬ p 2 1) : False := by
  exact h.ring (.inr 1) (.inr 4) (.inr 6) (.inl 0) (.inr 5) (.inl 1) (.inr 2) (.inl 2) (by decide) _x30 _x41 _x7 _x6 _x13 _x10 _x17 _x16
theorem c371 (_x30 : q 1 4) (_x5 : ¬ p 0 4) (_x6 : ¬ p 0 5) (_x20 : ¬ p 2 5) (_x17 : ¬ p 2 2) (_x36 : q 2 6) (_x14 : ¬ p 1 6) (_x9 : ¬ p 1 1) : False := by
  exact h.ring (.inr 1) (.inr 4) (.inl 0) (.inr 5) (.inl 2) (.inr 2) (.inr 6) (.inl 1) (by decide) _x30 _x5 _x6 _x20 _x17 _x36 _x14 _x9
theorem c372 (_x30 : q 1 4) (_x5 : ¬ p 0 4) (_x3 : ¬ p 0 2) (_x36 : q 2 6) (_x21 : ¬ p 2 6) (_x20 : ¬ p 2 5) (_x13 : ¬ p 1 5) (_x9 : ¬ p 1 1) : False := by
  exact h.ring (.inr 1) (.inr 4) (.inl 0) (.inr 2) (.inr 6) (.inl 2) (.inr 5) (.inl 1) (by decide) _x30 _x5 _x3 _x36 _x21 _x20 _x13 _x9
theorem c373 (_x25 : q 0 4) (_x30 : q 1 4) (_x2 : ¬ p 0 1) (_x6 : ¬ p 0 5) (_x13 : ¬ p 1 5) (_x14 : ¬ p 1 6) (_x21 : ¬ p 2 6) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inr 4) (.inr 1) (.inl 0) (.inr 5) (.inl 1) (.inr 6) (.inl 2) (by decide) _x25 _x30 _x2 _x6 _x13 _x14 _x21 _x15
theorem c374 (_x30 : q 1 4) (_x5 : ¬ p 0 4) (_x6 : ¬ p 0 5) (_x13 : ¬ p 1 5) (_x10 : ¬ p 1 2) (_x36 : q 2 6) (_x21 : ¬ p 2 6) (_x16 : ¬ p 2 1) : False := by
  exact h.ring (.inr 1) (.inr 4) (.inl 0) (.inr 5) (.inl 1) (.inr 2) (.inr 6) (.inl 2) (by decide) _x30 _x5 _x6 _x13 _x10 _x36 _x21 _x16
theorem c375 (_x23 : q 0 2) (_x34 : q 2 4) (_x5 : ¬ p 0 4) (_x6 : ¬ p 0 5) (_x13 : ¬ p 1 5) (_x14 : ¬ p 1 6) (_x21 : ¬ p 2 6) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inr 2) (.inr 4) (.inl 0) (.inr 5) (.inl 1) (.inr 6) (.inl 2) (by decide) _x23 _x34 _x5 _x6 _x13 _x14 _x21 _x15
theorem c376 (_x25 : q 0 4) (_x30 : q 1 4) (_x2 : ¬ p 0 1) (_x3 : ¬ p 0 2) (_x17 : ¬ p 2 2) (_x21 : ¬ p 2 6) (_x14 : ¬ p 1 6) (_x8 : ¬ p 1 0) : False := by
  exact h.ring (.inr 0) (.inr 4) (.inr 1) (.inl 0) (.inr 2) (.inl 2) (.inr 6) (.inl 1) (by decide) _x25 _x30 _x2 _x3 _x17 _x21 _x14 _x8
theorem c377 (_x24 : q 0 3) (_x11 : ¬ p 1 3) (_x9 : ¬ p 1 1) (_x30 : q 1 4) (_x5 : ¬ p 0 4) (_x3 : ¬ p 0 2) (_x17 : ¬ p 2 2) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inr 3) (.inl 1) (.inr 1) (.inr 4) (.inl 0) (.inr 2) (.inl 2) (by decide) _x24 _x11 _x9 _x30 _x5 _x3 _x17 _x15
theorem c378 (_x24 : q 0 3) (_x11 : ¬ p 1 3) (_x9 : ¬ p 1 1) (_x30 : q 1 4) (_x5 : ¬ p 0 4) (_x6 : ¬ p 0 5) (_x20 : ¬ p 2 5) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inr 3) (.inl 1) (.inr 1) (.inr 4) (.inl 0) (.inr 5) (.inl 2) (by decide) _x24 _x11 _x9 _x30 _x5 _x6 _x20 _x15
theorem c379 (_x25 : q 0 4) (_x30 : q 1 4) (_x2 : ¬ p 0 1) (_x6 : ¬ p 0 5) (_x20 : ¬ p 2 5) (_x21 : ¬ p 2 6) (_x14 : ¬ p 1 6) (_x8 : ¬ p 1 0) : False := by
  exact h.ring (.inr 0) (.inr 4) (.inr 1) (.inl 0) (.inr 5) (.inl 2) (.inr 6) (.inl 1) (by decide) _x25 _x30 _x2 _x6 _x20 _x21 _x14 _x8
theorem c380 (_x25 : q 0 4) (_x30 : q 1 4) (_x2 : ¬ p 0 1) (_x3 : ¬ p 0 2) (_x10 : ¬ p 1 2) (_x13 : ¬ p 1 5) (_x20 : ¬ p 2 5) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inr 4) (.inr 1) (.inl 0) (.inr 2) (.inl 1) (.inr 5) (.inl 2) (by decide) _x25 _x30 _x2 _x3 _x10 _x13 _x20 _x15
theorem c381 (_x26 : q 0 5) (_x31 : q 1 5) (_x2 : ¬ p 0 1) (_x3 : ¬ p 0 2) (_x10 : ¬ p 1 2) (_x11 : ¬ p 1 3) (_x18 : ¬ p 2 3) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inr 5) (.inr 1) (.inl 0) (.inr 2) (.inl 1) (.inr 3) (.inl 2) (by decide) _x26 _x31 _x2 _x3 _x10 _x11 _x18 _x15
theorem c382 (_x8 : ¬ p 1 0) (_x9 : ¬ p 1 1) (_x31 : q 1 5) (_x6 : ¬ p 0 5) (_x4 : ¬ p 0 3) (_x39 : q 3 6) (_x21 : ¬ p 2 6) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inl 1) (.inr 1) (.inr 5) (.inl 0) (.inr 3) (.inr 6) (.inl 2) (by decide) _x8 _x9 _x31 _x6 _x4 _x39 _x21 _x15
theorem c383 (_x31 : q 1 5) (_x6 : ¬ p 0 5) (_x3 : ¬ p 0 2) (_x10 : ¬ p 1 2) (_x11 : ¬ p 1 3) (_x39 : q 3 6) (_x21 : ¬ p 2 6) (_x16 : ¬ p 2 1) : False := by
  exact h.ring (.inr 1) (.inr 5) (.inl 0) (.inr 2) (.inl 1) (.inr 3) (.inr 6) (.inl 2) (by decide) _x31 _x6 _x3 _x10 _x11 _x39 _x21 _x16
theorem c384 (_x8 : ¬ p 1 0) (_x9 : ¬ p 1 1) (_x31 : q 1 5) (_x6 : ¬ p 0 5) (_x7 : ¬ p 0 6) (_x39 : q 3 6) (_x18 : ¬ p 2 3) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inl 1) (.inr 1) (.inr 5) (.inl 0) (.inr 6) (.inr 3) (.inl 2) (by decide) _x8 _x9 _x31 _x6 _x7 _x39 _x18 _x15
theorem c385 (_x25 : q 0 4) (_x12 : ¬ p 1 4) (_x9 : ¬ p 1 1) (_x31 : q 1 5) (_x6 : ¬ p 0 5) (_x3 : ¬ p 0 2) (_x17 : ¬ p 2 2) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inr 4) (.inl 1) (.inr 1) (.inr 5) (.inl 0) (.inr 2) (.inl 2) (by decide) _x25 _x12 _x9 _x31 _x6 _x3 _x17 _x15
theorem c386 (_x31 : q 1 5) (_x6 : ¬ p 0 5) (_x3 : ¬ p 0 2) (_x17 : ¬ p 2 2) (_x18 : ¬ p 2 3) (_x39 : q 3 6) (_x14 : ¬ p 1 6) (_x9 : ¬ p 1 1) : False := by
  exact h.ring (.inr 1) (.inr 5) (.inl 0) (.inr 2) (.inl 2) (.inr 3) (.inr 6) (.inl 1) (by decide) _x31 _x6 _x3 _x17 _x18 _x39 _x14 _x9
theorem c387 (_x23 : q 0 2) (_x34 : q 2 4) (_x12 : ¬ p 1 4) (_x9 : ¬ p 1 1) (_x2 : ¬ p 0 1) (_x6 : ¬ p 0 5) (_x20 : ¬ p 2 5) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inr 2) (.inr 4) (.inl 1) (.inr 1) (.inl 0) (.inr 5) (.inl 2) (by decide) _x23 _x34 _x12 _x9 _x2 _x6 _x20 _x15
theorem c388 (_x24 : q 0 3) (_x39 : q 3 6) (_x7 : ¬ p 0 6) (_x2 : ¬ p 0 1) (_x9 : ¬ p 1 1) (_x12 : ¬ p 1 4) (_x19 : ¬ p 2 4) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inr 3) (.inr 6) (.inl 0) (.inr 1) (.inl 1) (.inr 4) (.inl 2) (by decide) _x24 _x39 _x7 _x2 _x9 _x12 _x19 _x15
theorem c389 (_x8 : ¬ p 1 0) (_x11 : ¬ p 1 3) (_x39 : q 3 6) (_x7 : ¬ p 0 6) (_x2 : ¬ p 0 1) (_x31 : q 1 5) (_x20 : ¬ p 2 5) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inl 1) (.inr 3) (.inr 6) (.inl 0) (.inr 1) (.inr 5) (.inl 2) (by decide) _x8 _x11 _x39 _x7 _x2 _x31 _x20 _x15
theorem c390 (_x25 : q 0 4) (_x12 : ¬ p 1 4) (_x10 : ¬ p 1 2) (_x36 : q 2 6) (_x7 : ¬ p 0 6) (_x4 : ¬ p 0 3) (_x18 : ¬ p 2 3) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inr 4) (.inl 1) (.inr 2) (.inr 6) (.inl 0) (.inr 3) (.inl 2) (by decide) _x25 _x12 _x10 _x36 _x7 _x4 _x18 _x15
theorem c391 (_x30 : q 1 4) (_x12 : ¬ p 1 4) (_x11 : ¬ p 1 3) (_x39 : q 3 6) (_x7 : ¬ p 0 6) (_x3 : ¬ p 0 2) (_x17 : ¬ p 2 2) (_x16 : ¬ p 2 1) : False := by
  exact h.ring (.inr 1) (.inr 4) (.inl 1) (.inr 3) (.inr 6) (.inl 0) (.inr 2) (.inl 2) (by decide) _x30 _x12 _x11 _x39 _x7 _x3 _x17 _x16
theorem c392 (_x30 : q 1 4) (_x12 : ¬ p 1 4) (_x10 : ¬ p 1 2) (_x36 : q 2 6) (_x7 : ¬ p 0 6) (_x6 : ¬ p 0 5) (_x20 : ¬ p 2 5) (_x16 : ¬ p 2 1) : False := by
  exact h.ring (.inr 1) (.inr 4) (.inl 1) (.inr 2) (.inr 6) (.inl 0) (.inr 5) (.inl 2) (by decide) _x30 _x12 _x10 _x36 _x7 _x6 _x20 _x16
theorem c393 (_x30 : q 1 4) (_x12 : ¬ p 1 4) (_x10 : ¬ p 1 2) (_x36 : q 2 6) (_x7 : ¬ p 0 6) (_x4 : ¬ p 0 3) (_x18 : ¬ p 2 3) (_x16 : ¬ p 2 1) : False := by
  exact h.ring (.inr 1) (.inr 4) (.inl 1) (.inr 2) (.inr 6) (.inl 0) (.inr 3) (.inl 2) (by decide) _x30 _x12 _x10 _x36 _x7 _x4 _x18 _x16
theorem c394 (_x23 : q 0 2) (_x35 : q 2 5) (_x6 : ¬ p 0 5) (_x2 : ¬ p 0 1) (_x9 : ¬ p 1 1) (_x14 : ¬ p 1 6) (_x21 : ¬ p 2 6) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inr 2) (.inr 5) (.inl 0) (.inr 1) (.inl 1) (.inr 6) (.inl 2) (by decide) _x23 _x35 _x6 _x2 _x9 _x14 _x21 _x15
theorem c395 (_x24 : q 0 3) (_x39 : q 3 6) (_x7 : ¬ p 0 6) (_x2 : ¬ p 0 1) (_x9 : ¬ p 1 1) (_x13 : ¬ p 1 5) (_x20 : ¬ p 2 5) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inr 3) (.inr 6) (.inl 0) (.inr 1) (.inl 1) (.inr 5) (.inl 2) (by decide) _x24 _x39 _x7 _x2 _x9 _x13 _x20 _x15
theorem c396 (_x31 : q 1 5) (_x6 : ¬ p 0 5) (_x4 : ¬ p 0 3) (_x39 : q 3 6) (_x14 : ¬ p 1 6) (_x10 : ¬ p 1 2) (_x17 : ¬ p 2 2) (_x16 : ¬ p 2 1) : False := by
  exact h.ring (.inr 1) (.inr 5) (.inl 0) (.inr 3) (.inr 6) (.inl 1) (.inr 2) (.inl 2) (by decide) _x31 _x6 _x4 _x39 _x14 _x10 _x17 _x16
theorem c397 (_x23 : q 0 2) (_x34 : q 2 4) (_x12 : ¬ p 1 4) (_x13 : ¬ p 1 5) (_x6 : ¬ p 0 5) (_x4 : ¬ p 0 3) (_x18 : ¬ p 2 3) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inr 2) (.inr 4) (.inl 1) (.inr 5) (.inl 0) (.inr 3) (.inl 2) (by decide) _x23 _x34 _x12 _x13 _x6 _x4 _x18 _x15
theorem c398 (_x23 : q 0 2) (_x34 : q 2 4) (_x12 : ¬ p 1 4) (_x13 : ¬ p 1 5) (_x6 : ¬ p 0 5) (_x7 : ¬ p 0 6) (_x21 : ¬ p 2 6) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inr 2) (.inr 4) (.inl 1) (.inr 5) (.inl 0) (.inr 6) (.inl 2) (by decide) _x23 _x34 _x12 _x13 _x6 _x7 _x21 _x15
theorem c399 (_x29 : q 1 3) (_x39 : q 3 6) (_x7 : ¬ p 0 6) (_x6 : ¬ p 0 5) (_x20 : ¬ p 2 5) (_x19 : ¬ p 2 4) (_x12 : ¬ p 1 4) (_x9 : ¬ p 1 1) : False := by
  exact h.ring (.inr 1) (.inr 3) (.inr 6) (.inl 0) (.inr 5) (.inl 2) (.inr 4) (.inl 1) (by decide) _x29 _x39 _x7 _x6 _x20 _x19 _x12 _x9
theorem c400 (_x24 : q 0 3) (_x39 : q 3 6) (_x7 : ¬ p 0 6) (_x2 : ¬ p 0 1) (_x16 : ¬ p 2 1) (_x19 : ¬ p 2 4) (_x12 : ¬ p 1 4) (_x8 : ¬ p 1 0) : False := by
  exact h.ring (.inr 0) (.inr 3) (.inr 6) (.inl 0) (.inr 1) (.inl 2) (.inr 4) (.inl 1) (by decide) _x24 _x39 _x7 _x2 _x16 _x19 _x12 _x8
theorem c401 (_x24 : q 0 3) (_x39 : q 3 6) (_x7 : ¬ p 0 6) (_x2 : ¬ p 0 1) (_x16 : ¬ p 2 1) (_x20 : ¬ p 2 5) (_x13 : ¬ p 1 5) (_x8 : ¬ p 1 0) : False := by
  exact h.ring (.inr 0) (.inr 3) (.inr 6) (.inl 0) (.inr 1) (.inl 2) (.inr 5) (.inl 1) (by decide) _x24 _x39 _x7 _x2 _x16 _x20 _x13 _x8
theorem c402 (_x25 : q 0 4) (_x19 : ¬ p 2 4) (_x16 : ¬ p 2 1) (_x31 : q 1 5) (_x6 : ¬ p 0 5) (_x3 : ¬ p 0 2) (_x10 : ¬ p 1 2) (_x8 : ¬ p 1 0) : False := by
  exact h.ring (.inr 0) (.inr 4) (.inl 2) (.inr 1) (.inr 5) (.inl 0) (.inr 2) (.inl 1) (by decide) _x25 _x19 _x16 _x31 _x6 _x3 _x10 _x8
theorem c403 (_x31 : q 1 5) (_x6 : ¬ p 0 5) (_x4 : ¬ p 0 3) (_x39 : q 3 6) (_x21 : ¬ p 2 6) (_x17 : ¬ p 2 2) (_x10 : ¬ p 1 2) (_x9 : ¬ p 1 1) : False := by
  exact h.ring (.inr 1) (.inr 5) (.inl 0) (.inr 3) (.inr 6) (.inl 2) (.inr 2) (.inl 1) (by decide) _x31 _x6 _x4 _x39 _x21 _x17 _x10 _x9
theorem c404 (_x8 : ¬ p 1 0) (_x9 : ¬ p 1 1) (_x32 : q 1 6) (_x36 : q 2 6) (_x3 : ¬ p 0 2) (_x4 : ¬ p 0 3) (_x18 : ¬ p 2 3) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inl 1) (.inr 1) (.inr 6) (.inr 2) (.inl 0) (.inr 3) (.inl 2) (by decide) _x8 _x9 _x32 _x36 _x3 _x4 _x18 _x15
theorem c405 (_x32 : q 1 6) (_x36 : q 2 6) (_x3 : ¬ p 0 2) (_x4 : ¬ p 0 3) (_x11 : ¬ p 1 3) (_x12 : ¬ p 1 4) (_x19 : ¬ p 2 4) (_x16 : ¬ p 2 1) : False := by
  exact h.ring (.inr 1) (.inr 6) (.inr 2) (.inl 0) (.inr 3) (.inl 1) (.inr 4) (.inl 2) (by decide) _x32 _x36 _x3 _x4 _x11 _x12 _x19 _x16
theorem c406 (_x31 : q 1 5) (_x13 : ¬ p 1 5) (_x10 : ¬ p 1 2) (_x36 : q 2 6) (_x7 : ¬ p 0 6) (_x4 : ¬ p 0 3) (_x18 : ¬ p 2 3) (_x16 : ¬ p 2 1) : False := by
  exact h.ring (.inr 1) (.inr 5) (.inl 1) (.inr 2) (.inr 6) (.inl 0) (.inr 3) (.inl 2) (by decide) _x31 _x13 _x10 _x36 _x7 _x4 _x18 _x16
theorem c407 (_x32 : q 1 6) (_x36 : q 2 6) (_x3 : ¬ p 0 2) (_x4 : ¬ p 0 3) (_x18 : ¬ p 2 3) (_x19 : ¬ p 2 4) (_x12 : ¬ p 1 4) (_x9 : ¬ p 1 1) : False := by
  exact h.ring (.inr 1) (.inr 6) (.inr 2) (.inl 0) (.inr 3) (.inl 2) (.inr 4) (.inl 1) (by decide) _x32 _x36 _x3 _x4 _x18 _x19 _x12 _x9
theorem c408 (_x32 : q 1 6) (_x36 : q 2 6) (_x3 : ¬ p 0 2) (_x4 : ¬ p 0 3) (_x11 : ¬ p 1 3) (_x13 : ¬ p 1 5) (_x20 : ¬ p 2 5) (_x16 : ¬ p 2 1) : False := by
  exact h.ring (.inr 1) (.inr 6) (.inr 2) (.inl 0) (.inr 3) (.inl 1) (.inr 5) (.inl 2) (by decide) _x32 _x36 _x3 _x4 _x11 _x13 _x20 _x16
theorem c409 (_x8 : ¬ p 1 0) (_x10 : ¬ p 1 2) (_x36 : q 2 6) (_x32 : q 1 6) (_x2 : ¬ p 0 1) (_x4 : ¬ p 0 3) (_x18 : ¬ p 2 3) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inl 1) (.inr 2) (.inr 6) (.inr 1) (.inl 0) (.inr 3) (.inl 2) (by decide) _x8 _x10 _x36 _x32 _x2 _x4 _x18 _x15
theorem c410 (_x23 : q 0 2) (_x34 : q 2 4) (_x5 : ¬ p 0 4) (_x4 : ¬ p 0 3) (_x11 : ¬ p 1 3) (_x13 : ¬ p 1 5) (_x20 : ¬ p 2 5) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inr 2) (.inr 4) (.inl 0) (.inr 3) (.inl 1) (.inr 5) (.inl 2) (by decide) _x23 _x34 _x5 _x4 _x11 _x13 _x20 _x15
theorem c411 (_x8 : ¬ p 1 0) (_x9 : ¬ p 1 1) (_x32 : q 1 6) (_x36 : q 2 6) (_x3 : ¬ p 0 2) (_x5 : ¬ p 0 4) (_x19 : ¬ p 2 4) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inl 1) (.inr 1) (.inr 6) (.inr 2) (.inl 0) (.inr 4) (.inl 2) (by decide) _x8 _x9 _x32 _x36 _x3 _x5 _x19 _x15
theorem c412 (_x32 : q 1 6) (_x36 : q 2 6) (_x3 : ¬ p 0 2) (_x5 : ¬ p 0 4) (_x19 : ¬ p 2 4) (_x18 : ¬ p 2 3) (_x11 : ¬ p 1 3) (_x9 : ¬ p 1 1) : False := by
  exact h.ring (.inr 1) (.inr 6) (.inr 2) (.inl 0) (.inr 4) (.inl 2) (.inr 3) (.inl 1) (by decide) _x32 _x36 _x3 _x5 _x19 _x18 _x11 _x9
theorem c413 (_x31 : q 1 5) (_x20 : ¬ p 2 5) (_x17 : ¬ p 2 2) (_x36 : q 2 6) (_x7 : ¬ p 0 6) (_x4 : ¬ p 0 3) (_x11 : ¬ p 1 3) (_x9 : ¬ p 1 1) : False := by
  exact h.ring (.inr 1) (.inr 5) (.inl 2) (.inr 2) (.inr 6) (.inl 0) (.inr 3) (.inl 1) (by decide) _x31 _x20 _x17 _x36 _x7 _x4 _x11 _x9
theorem c414 (_x32 : q 1 6) (_x36 : q 2 6) (_x3 : ¬ p 0 2) (_x5 : ¬ p 0 4) (_x12 : ¬ p 1 4) (_x11 : ¬ p 1 3) (_x18 : ¬ p 2 3) (_x16 : ¬ p 2 1) : False := by
  exact h.ring (.inr 1) (.inr 6) (.inr 2) (.inl 0) (.inr 4) (.inl 1) (.inr 3) (.inl 2) (by decide) _x32 _x36 _x3 _x5 _x12 _x11 _x18 _x16
theorem c415 (_x23 : q 0 2) (_x34 : q 2 4) (_x5 : ¬ p 0 4) (_x2 : ¬ p 0 1) (_x9 : ¬ p 1 1) (_x14 : ¬ p 1 6) (_x21 : ¬ p 2 6) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inr 2) (.inr 4) (.inl 0) (.inr 1) (.inl 1) (.inr 6) (.inl 2) (by decide) _x23 _x34 _x5 _x2 _x9 _x14 _x21 _x15
theorem c416 (_x24 : q 0 3) (_x39 : q 3 6) (_x7 : ¬ p 0 6) (_x2 : ¬ p 0 1) (_x9 : ¬ p 1 1) (_x10 : ¬ p 1 2) (_x17 : ¬ p 2 2) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inr 3) (.inr 6) (.inl 0) (.inr 1) (.inl 1) (.inr 2) (.inl 2) (by decide) _x24 _x39 _x7 _x2 _x9 _x10 _x17 _x15
theorem c417 (_x23 : q 0 2) (_x34 : q 2 4) (_x5 : ¬ p 0 4) (_x2 : ¬ p 0 1) (_x16 : ¬ p 2 1) (_x20 : ¬ p 2 5) (_x13 : ¬ p 1 5) (_x8 : ¬ p 1 0) : False := by
  exact h.ring (.inr 0) (.inr 2) (.inr 4) (.inl 0) (.inr 1) (.inl 2) (.inr 5) (.inl 1) (by decide) _x23 _x34 _x5 _x2 _x16 _x20 _x13 _x8
theorem c418 (_x23 : q 0 2) (_x34 : q 2 4) (_x5 : ¬ p 0 4) (_x2 : ¬ p 0 1) (_x16 : ¬ p 2 1) (_x21 : ¬ p 2 6) (_x14 : ¬ p 1 6) (_x8 : ¬ p 1 0) : False := by
  exact h.ring (.inr 0) (.inr 2) (.inr 4) (.inl 0) (.inr 1) (.inl 2) (.inr 6) (.inl 1) (by decide) _x23 _x34 _x5 _x2 _x16 _x21 _x14 _x8
theorem c419 (_x23 : q 0 2) (_x34 : q 2 4) (_x5 : ¬ p 0 4) (_x7 : ¬ p 0 6) (_x14 : ¬ p 1 6) (_x13 : ¬ p 1 5) (_x20 : ¬ p 2 5) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inr 2) (.inr 4) (.inl 0) (.inr 6) (.inl 1) (.inr 5) (.inl 2) (by decide) _x23 _x34 _x5 _x7 _x14 _x13 _x20 _x15
theorem c420 (_x24 : q 0 3) (_x39 : q 3 6) (_x7 : ¬ p 0 6) (_x2 : ¬ p 0 1) (_x16 : ¬ p 2 1) (_x17 : ¬ p 2 2) (_x10 : ¬ p 1 2) (_x8 : ¬ p 1 0) : False := by
  exact h.ring (.inr 0) (.inr 3) (.inr 6) (.inl 0) (.inr 1) (.inl 2) (.inr 2) (.inl 1) (by decide) _x24 _x39 _x7 _x2 _x16 _x17 _x10 _x8
theorem c421 (_x23 : q 0 2) (_x34 : q 2 4) (_x5 : ¬ p 0 4) (_x4 : ¬ p 0 3) (_x11 : ¬ p 1 3) (_x14 : ¬ p 1 6) (_x21 : ¬ p 2 6) (_x15 : ¬ p 2 0) : False := by
  exact h.ring (.inr 0) (.inr 2) (.inr 4) (.inl 0) (.inr 3) (.inl 1) (.inr 6) (.inl 2) (by decide) _x23 _x34 _x5 _x4 _x11 _x14 _x21 _x15
theorem c427 (_x3 : p 0 2) (_x4 : p 0 3) : False := by
  have h0 : p 0 0 := Classical.byContradiction (fun t => c1 h t)
  exact c8 h h0 _x3 _x4
theorem c428 (_x3 : p 0 2) (_x5 : p 0 4) : False := by
  have h0 : p 0 0 := Classical.byContradiction (fun t => c1 h t)
  exact c9 h h0 _x3 _x5
theorem c429 (_x3 : p 0 2) (_x6 : p 0 5) : False := by
  have h0 : p 0 0 := Classical.byContradiction (fun t => c1 h t)
  exact c10 h h0 _x3 _x6
theorem c431 (_x4 : p 0 3) (_x5 : p 0 4) : False := by
  have h0 : p 0 0 := Classical.byContradiction (fun t => c1 h t)
  exact c12 h h0 _x4 _x5
theorem c432 (_x4 : p 0 3) (_x6 : p 0 5) : False := by
  have h0 : p 0 0 := Classical.byContradiction (fun t => c1 h t)
  exact c13 h h0 _x4 _x6
theorem c434 (_x5 : p 0 4) (_x6 : p 0 5) : False := by
  have h0 : p 0 0 := Classical.byContradiction (fun t => c1 h t)
  exact c15 h h0 _x5 _x6
theorem c437 (_x2 : p 0 1) : False := by
  have h0 : p 0 0 := Classical.byContradiction (fun t => c1 h t)
  exact c38 h h0 _x2
theorem c438 (_x7 : p 0 6) : False := by
  have h0 : p 0 0 := Classical.byContradiction (fun t => c1 h t)
  exact c44 h _x7 h0
theorem c439 (_x3 : p 0 2) (_x29 : ¬ q 1 3) : False := by
  have h0 : p 0 0 := Classical.byContradiction (fun t => c1 h t)
  exact c47 h h0 _x3 _x29
theorem c440 (_x3 : p 0 2) (_x32 : ¬ q 1 6) : False := by
  have h0 : p 0 0 := Classical.byContradiction (fun t => c1 h t)
  exact c48 h h0 _x3 _x32
theorem c441 (_x4 : p 0 3) (_x30 : ¬ q 1 4) : False := by
  have h0 : p 0 0 := Classical.byContradiction (fun t => c1 h t)
  exact c49 h h0 _x4 _x30
theorem c442 (_x4 : p 0 3) (_x36 : ¬ q 2 6) : False := by
  have h0 : p 0 0 := Classical.byContradiction (fun t => c1 h t)
  exact c50 h h0 _x4 _x36
theorem c443 (_x5 : p 0 4) (_x31 : ¬ q 1 5) : False := by
  have h0 : p 0 0 := Classical.byContradiction (fun t => c1 h t)
  exact c51 h h0 _x5 _x31
theorem c444 (_x5 : p 0 4) (_x39 : ¬ q 3 6) : False := by
  have h0 : p 0 0 := Classical.byContradiction (fun t => c1 h t)
  exact c52 h h0 _x5 _x39
theorem c445 (_x6 : p 0 5) (_x32 : ¬ q 1 6) : False := by
  have h0 : p 0 0 := Classical.byContradiction (fun t => c1 h t)
  exact c53 h h0 _x6 _x32
theorem c446 (_x6 : p 0 5) (_x41 : ¬ q 4 6) : False := by
  have h0 : p 0 0 := Classical.byContradiction (fun t => c1 h t)
  exact c54 h h0 _x6 _x41
theorem c448 (_x3 : p 0 2) (_x30 : ¬ q 1 4) : False := by
  have h0 : p 0 0 := Classical.byContradiction (fun t => c1 h t)
  exact c88 h h0 _x3 _x30
theorem c449 (_x3 : p 0 2) (_x31 : ¬ q 1 5) : False := by
  have h0 : p 0 0 := Classical.byContradiction (fun t => c1 h t)
  exact c89 h h0 _x3 _x31
theorem c452 (_x6 : p 0 5) (_x36 : ¬ q 2 6) : False := by
  have h0 : p 0 0 := Classical.byContradiction (fun t => c1 h t)
  exact c108 h _x6 h0 _x36
theorem c453 (_x6 : p 0 5) (_x39 : ¬ q 3 6) : False := by
  have h0 : p 0 0 := Classical.byContradiction (fun t => c1 h t)
  exact c109 h _x6 h0 _x39
theorem c455 (_x8 : ¬ p 1 0) (_x11 : ¬ p 1 3) (_x29 : q 1 3) (_x30 : q 1 4) (_x5 : ¬ p 0 4) (_x21 : ¬ p 2 6) (_x15 : ¬ p 2 0) : False := by
  have h0 : ¬ p 0 6 := fun t => c438 h t
  exact c341 h _x8 _x11 _x29 _x30 _x5 h0 _x21 _x15
theorem c456 (_x29 : q 1 3) (_x39 : q 3 6) (_x5 : ¬ p 0 4) (_x12 : ¬ p 1 4) (_x10 : ¬ p 1 2) (_x17 : ¬ p 2 2) (_x16 : ¬ p 2 1) : False := by
  have h0 : ¬ p 0 6 := fun t => c438 h t
  exact c343 h _x29 _x39 h0 _x5 _x12 _x10 _x17 _x16
theorem c457 (_x29 : q 1 3) (_x39 : q 3 6) (_x6 : ¬ p 0 5) (_x13 : ¬ p 1 5) (_x12 : ¬ p 1 4) (_x19 : ¬ p 2 4) (_x16 : ¬ p 2 1) : False := by
  have h0 : ¬ p 0 6 := fun t => c438 h t
  exact c345 h _x29 _x39 h0 _x6 _x13 _x12 _x19 _x16
theorem c458 (_x24 : q 0 3) (_x29 : q 1 3) (_x5 : ¬ p 0 4) (_x12 : ¬ p 1 4) (_x13 : ¬ p 1 5) (_x20 : ¬ p 2 5) (_x15 : ¬ p 2 0) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  exact c346 h _x24 _x29 h0 _x5 _x12 _x13 _x20 _x15
theorem c459 (_x29 : q 1 3) (_x39 : q 3 6) (_x6 : ¬ p 0 5) (_x13 : ¬ p 1 5) (_x10 : ¬ p 1 2) (_x17 : ¬ p 2 2) (_x16 : ¬ p 2 1) : False := by
  have h0 : ¬ p 0 6 := fun t => c438 h t
  exact c349 h _x29 _x39 h0 _x6 _x13 _x10 _x17 _x16
theorem c460 (_x26 : q 0 5) (_x31 : q 1 5) (_x5 : ¬ p 0 4) (_x12 : ¬ p 1 4) (_x11 : ¬ p 1 3) (_x18 : ¬ p 2 3) (_x15 : ¬ p 2 0) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  exact c352 h _x26 _x31 h0 _x5 _x12 _x11 _x18 _x15
theorem c461 (_x24 : q 0 3) (_x29 : q 1 3) (_x6 : ¬ p 0 5) (_x13 : ¬ p 1 5) (_x10 : ¬ p 1 2) (_x17 : ¬ p 2 2) (_x15 : ¬ p 2 0) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  exact c353 h _x24 _x29 h0 _x6 _x13 _x10 _x17 _x15
theorem c462 (_x24 : q 0 3) (_x29 : q 1 3) (_x6 : ¬ p 0 5) (_x13 : ¬ p 1 5) (_x14 : ¬ p 1 6) (_x21 : ¬ p 2 6) (_x15 : ¬ p 2 0) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  exact c354 h _x24 _x29 h0 _x6 _x13 _x14 _x21 _x15
theorem c463 (_x24 : q 0 3) (_x29 : q 1 3) (_x14 : ¬ p 1 6) (_x12 : ¬ p 1 4) (_x19 : ¬ p 2 4) (_x15 : ¬ p 2 0) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  have h1 : ¬ p 0 6 := fun t => c438 h t
  exact c356 h _x24 _x29 h0 h1 _x14 _x12 _x19 _x15
theorem c464 (_x24 : q 0 3) (_x29 : q 1 3) (_x6 : ¬ p 0 5) (_x20 : ¬ p 2 5) (_x21 : ¬ p 2 6) (_x14 : ¬ p 1 6) (_x8 : ¬ p 1 0) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  exact c357 h _x24 _x29 h0 _x6 _x20 _x21 _x14 _x8
theorem c465 (_x25 : q 0 4) (_x30 : q 1 4) (_x4 : ¬ p 0 3) (_x18 : ¬ p 2 3) (_x21 : ¬ p 2 6) (_x14 : ¬ p 1 6) (_x8 : ¬ p 1 0) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  exact c359 h _x25 _x30 h0 _x4 _x18 _x21 _x14 _x8
theorem c466 (_x26 : q 0 5) (_x31 : q 1 5) (_x5 : ¬ p 0 4) (_x19 : ¬ p 2 4) (_x18 : ¬ p 2 3) (_x11 : ¬ p 1 3) (_x8 : ¬ p 1 0) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  exact c360 h _x26 _x31 h0 _x5 _x19 _x18 _x11 _x8
theorem c469 (_x25 : q 0 4) (_x30 : q 1 4) (_x3 : ¬ p 0 2) (_x10 : ¬ p 1 2) (_x14 : ¬ p 1 6) (_x21 : ¬ p 2 6) (_x15 : ¬ p 2 0) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  exact c367 h _x25 _x30 h0 _x3 _x10 _x14 _x21 _x15
theorem c470 (_x8 : ¬ p 1 0) (_x10 : ¬ p 1 2) (_x36 : q 2 6) (_x30 : q 1 4) (_x19 : ¬ p 2 4) (_x15 : ¬ p 2 0) : False := by
  have h0 : ¬ p 0 6 := fun t => c438 h t
  have h1 : ¬ p 0 1 := fun t => c437 h t
  exact c368 h _x8 _x10 _x36 h0 h1 _x30 _x19 _x15
theorem c471 (_x24 : q 0 3) (_x11 : ¬ p 1 3) (_x10 : ¬ p 1 2) (_x35 : q 2 5) (_x6 : ¬ p 0 5) (_x21 : ¬ p 2 6) (_x15 : ¬ p 2 0) : False := by
  have h0 : ¬ p 0 6 := fun t => c438 h t
  exact c369 h _x24 _x11 _x10 _x35 _x6 h0 _x21 _x15
theorem c472 (_x30 : q 1 4) (_x41 : q 4 6) (_x6 : ¬ p 0 5) (_x13 : ¬ p 1 5) (_x10 : ¬ p 1 2) (_x17 : ¬ p 2 2) (_x16 : ¬ p 2 1) : False := by
  have h0 : ¬ p 0 6 := fun t => c438 h t
  exact c370 h _x30 _x41 h0 _x6 _x13 _x10 _x17 _x16
theorem c473 (_x25 : q 0 4) (_x30 : q 1 4) (_x6 : ¬ p 0 5) (_x13 : ¬ p 1 5) (_x14 : ¬ p 1 6) (_x21 : ¬ p 2 6) (_x15 : ¬ p 2 0) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  exact c373 h _x25 _x30 h0 _x6 _x13 _x14 _x21 _x15
theorem c474 (_x25 : q 0 4) (_x30 : q 1 4) (_x3 : ¬ p 0 2) (_x17 : ¬ p 2 2) (_x21 : ¬ p 2 6) (_x14 : ¬ p 1 6) (_x8 : ¬ p 1 0) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  exact c376 h _x25 _x30 h0 _x3 _x17 _x21 _x14 _x8
theorem c475 (_x25 : q 0 4) (_x30 : q 1 4) (_x6 : ¬ p 0 5) (_x20 : ¬ p 2 5) (_x21 : ¬ p 2 6) (_x14 : ¬ p 1 6) (_x8 : ¬ p 1 0) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  exact c379 h _x25 _x30 h0 _x6 _x20 _x21 _x14 _x8
theorem c476 (_x25 : q 0 4) (_x30 : q 1 4) (_x3 : ¬ p 0 2) (_x10 : ¬ p 1 2) (_x13 : ¬ p 1 5) (_x20 : ¬ p 2 5) (_x15 : ¬ p 2 0) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  exact c380 h _x25 _x30 h0 _x3 _x10 _x13 _x20 _x15
theorem c477 (_x26 : q 0 5) (_x31 : q 1 5) (_x3 : ¬ p 0 2) (_x10 : ¬ p 1 2) (_x11 : ¬ p 1 3) (_x18 : ¬ p 2 3) (_x15 : ¬ p 2 0) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  exact c381 h _x26 _x31 h0 _x3 _x10 _x11 _x18 _x15
theorem c478 (_x8 : ¬ p 1 0) (_x9 : ¬ p 1 1) (_x31 : q 1 5) (_x6 : ¬ p 0 5) (_x39 : q 3 6) (_x18 : ¬ p 2 3) (_x15 : ¬ p 2 0) : False := by
  have h0 : ¬ p 0 6 := fun t => c438 h t
  exact c384 h _x8 _x9 _x31 _x6 h0 _x39 _x18 _x15
theorem c479 (_x23 : q 0 2) (_x34 : q 2 4) (_x12 : ¬ p 1 4) (_x9 : ¬ p 1 1) (_x6 : ¬ p 0 5) (_x20 : ¬ p 2 5) (_x15 : ¬ p 2 0) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  exact c387 h _x23 _x34 _x12 _x9 h0 _x6 _x20 _x15
theorem c480 (_x24 : q 0 3) (_x39 : q 3 6) (_x9 : ¬ p 1 1) (_x12 : ¬ p 1 4) (_x19 : ¬ p 2 4) (_x15 : ¬ p 2 0) : False := by
  have h0 : ¬ p 0 6 := fun t => c438 h t
  have h1 : ¬ p 0 1 := fun t => c437 h t
  exact c388 h _x24 _x39 h0 h1 _x9 _x12 _x19 _x15
theorem c481 (_x8 : ¬ p 1 0) (_x11 : ¬ p 1 3) (_x39 : q 3 6) (_x31 : q 1 5) (_x20 : ¬ p 2 5) (_x15 : ¬ p 2 0) : False := by
  have h0 : ¬ p 0 6 := fun t => c438 h t
  have h1 : ¬ p 0 1 := fun t => c437 h t
  exact c389 h _x8 _x11 _x39 h0 h1 _x31 _x20 _x15
theorem c482 (_x25 : q 0 4) (_x12 : ¬ p 1 4) (_x10 : ¬ p 1 2) (_x36 : q 2 6) (_x4 : ¬ p 0 3) (_x18 : ¬ p 2 3) (_x15 : ¬ p 2 0) : False := by
  have h0 : ¬ p 0 6 := fun t => c438 h t
  exact c390 h _x25 _x12 _x10 _x36 h0 _x4 _x18 _x15
theorem c483 (_x30 : q 1 4) (_x12 : ¬ p 1 4) (_x11 : ¬ p 1 3) (_x39 : q 3 6) (_x3 : ¬ p 0 2) (_x17 : ¬ p 2 2) (_x16 : ¬ p 2 1) : False := by
  have h0 : ¬ p 0 6 := fun t => c438 h t
  exact c391 h _x30 _x12 _x11 _x39 h0 _x3 _x17 _x16
theorem c484 (_x30 : q 1 4) (_x12 : ¬ p 1 4) (_x10 : ¬ p 1 2) (_x36 : q 2 6) (_x6 : ¬ p 0 5) (_x20 : ¬ p 2 5) (_x16 : ¬ p 2 1) : False := by
  have h0 : ¬ p 0 6 := fun t => c438 h t
  exact c392 h _x30 _x12 _x10 _x36 h0 _x6 _x20 _x16
theorem c485 (_x30 : q 1 4) (_x12 : ¬ p 1 4) (_x10 : ¬ p 1 2) (_x36 : q 2 6) (_x4 : ¬ p 0 3) (_x18 : ¬ p 2 3) (_x16 : ¬ p 2 1) : False := by
  have h0 : ¬ p 0 6 := fun t => c438 h t
  exact c393 h _x30 _x12 _x10 _x36 h0 _x4 _x18 _x16
theorem c486 (_x23 : q 0 2) (_x35 : q 2 5) (_x6 : ¬ p 0 5) (_x9 : ¬ p 1 1) (_x14 : ¬ p 1 6) (_x21 : ¬ p 2 6) (_x15 : ¬ p 2 0) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  exact c394 h _x23 _x35 _x6 h0 _x9 _x14 _x21 _x15
theorem c487 (_x24 : q 0 3) (_x39 : q 3 6) (_x9 : ¬ p 1 1) (_x13 : ¬ p 1 5) (_x20 : ¬ p 2 5) (_x15 : ¬ p 2 0) : False := by
  have h0 : ¬ p 0 6 := fun t => c438 h t
  have h1 : ¬ p 0 1 := fun t => c437 h t
  exact c395 h _x24 _x39 h0 h1 _x9 _x13 _x20 _x15
theorem c488 (_x23 : q 0 2) (_x34 : q 2 4) (_x12 : ¬ p 1 4) (_x13 : ¬ p 1 5) (_x6 : ¬ p 0 5) (_x21 : ¬ p 2 6) (_x15 : ¬ p 2 0) : False := by
  have h0 : ¬ p 0 6 := fun t => c438 h t
  exact c398 h _x23 _x34 _x12 _x13 _x6 h0 _x21 _x15
theorem c489 (_x29 : q 1 3) (_x39 : q 3 6) (_x6 : ¬ p 0 5) (_x20 : ¬ p 2 5) (_x19 : ¬ p 2 4) (_x12 : ¬ p 1 4) (_x9 : ¬ p 1 1) : False := by
  have h0 : ¬ p 0 6 := fun t => c438 h t
  exact c399 h _x29 _x39 h0 _x6 _x20 _x19 _x12 _x9
theorem c490 (_x24 : q 0 3) (_x39 : q 3 6) (_x16 : ¬ p 2 1) (_x19 : ¬ p 2 4) (_x12 : ¬ p 1 4) (_x8 : ¬ p 1 0) : False := by
  have h0 : ¬ p 0 6 := fun t => c438 h t
  have h1 : ¬ p 0 1 := fun t => c437 h t
  exact c400 h _x24 _x39 h0 h1 _x16 _x19 _x12 _x8
theorem c491 (_x24 : q 0 3) (_x39 : q 3 6) (_x16 : ¬ p 2 1) (_x20 : ¬ p 2 5) (_x13 : ¬ p 1 5) (_x8 : ¬ p 1 0) : False := by
  have h0 : ¬ p 0 6 := fun t => c438 h t
  have h1 : ¬ p 0 1 := fun t => c437 h t
  exact c401 h _x24 _x39 h0 h1 _x16 _x20 _x13 _x8
theorem c492 (_x31 : q 1 5) (_x13 : ¬ p 1 5) (_x10 : ¬ p 1 2) (_x36 : q 2 6) (_x4 : ¬ p 0 3) (_x18 : ¬ p 2 3) (_x16 : ¬ p 2 1) : False := by
  have h0 : ¬ p 0 6 := fun t => c438 h t
  exact c406 h _x31 _x13 _x10 _x36 h0 _x4 _x18 _x16
theorem c493 (_x8 : ¬ p 1 0) (_x10 : ¬ p 1 2) (_x36 : q 2 6) (_x32 : q 1 6) (_x4 : ¬ p 0 3) (_x18 : ¬ p 2 3) (_x15 : ¬ p 2 0) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  exact c409 h _x8 _x10 _x36 _x32 h0 _x4 _x18 _x15
theorem c494 (_x31 : q 1 5) (_x20 : ¬ p 2 5) (_x17 : ¬ p 2 2) (_x36 : q 2 6) (_x4 : ¬ p 0 3) (_x11 : ¬ p 1 3) (_x9 : ¬ p 1 1) : False := by
  have h0 : ¬ p 0 6 := fun t => c438 h t
  exact c413 h _x31 _x20 _x17 _x36 h0 _x4 _x11 _x9
theorem c495 (_x23 : q 0 2) (_x34 : q 2 4) (_x5 : ¬ p 0 4) (_x9 : ¬ p 1 1) (_x14 : ¬ p 1 6) (_x21 : ¬ p 2 6) (_x15 : ¬ p 2 0) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  exact c415 h _x23 _x34 _x5 h0 _x9 _x14 _x21 _x15
theorem c496 (_x24 : q 0 3) (_x39 : q 3 6) (_x9 : ¬ p 1 1) (_x10 : ¬ p 1 2) (_x17 : ¬ p 2 2) (_x15 : ¬ p 2 0) : False := by
  have h0 : ¬ p 0 6 := fun t => c438 h t
  have h1 : ¬ p 0 1 := fun t => c437 h t
  exact c416 h _x24 _x39 h0 h1 _x9 _x10 _x17 _x15
theorem c497 (_x23 : q 0 2) (_x34 : q 2 4) (_x5 : ¬ p 0 4) (_x16 : ¬ p 2 1) (_x20 : ¬ p 2 5) (_x13 : ¬ p 1 5) (_x8 : ¬ p 1 0) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  exact c417 h _x23 _x34 _x5 h0 _x16 _x20 _x13 _x8
theorem c498 (_x23 : q 0 2) (_x34 : q 2 4) (_x5 : ¬ p 0 4) (_x16 : ¬ p 2 1) (_x21 : ¬ p 2 6) (_x14 : ¬ p 1 6) (_x8 : ¬ p 1 0) : False := by
  have h0 : ¬ p 0 1 := fun t => c437 h t
  exact c418 h _x23 _x34 _x5 h0 _x16 _x21 _x14 _x8
theorem c499 (_x23 : q 0 2) (_x34 : q 2 4) (_x5 : ¬ p 0 4) (_x14 : ¬ p 1 6) (_x13 : ¬ p 1 5) (_x20 : ¬ p 2 5) (_x15 : ¬ p 2 0) : False := by
  have h0 : ¬ p 0 6 := fun t => c438 h t
  exact c419 h _x23 _x34 _x5 h0 _x14 _x13 _x20 _x15
theorem c500 (_x24 : q 0 3) (_x39 : q 3 6) (_x16 : ¬ p 2 1) (_x17 : ¬ p 2 2) (_x10 : ¬ p 1 2) (_x8 : ¬ p 1 0) : False := by
  have h0 : ¬ p 0 6 := fun t => c438 h t
  have h1 : ¬ p 0 1 := fun t => c437 h t
  exact c420 h _x24 _x39 h0 h1 _x16 _x17 _x10 _x8
theorem c501 (_x14 : p 1 6) (_x16 : ¬ p 2 1) (_x20 : ¬ p 2 5) (_x24 : q 0 3) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 1 5 := fun t => c155 h t _x14
  have h1 : ¬ p 1 0 := fun t => c156 h _x14 t
  exact c491 h _x24 _x39 _x16 _x20 h0 h1
theorem c502 (_x13 : ¬ p 1 5) (_x16 : ¬ p 2 1) (_x21 : p 2 6) (_x24 : q 0 3) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 0 := fun t => c268 h _x21 t
  have h1 : ¬ p 2 5 := fun t => c267 h t _x21
  have h2 : p 1 1 := Classical.byContradiction (fun t => c487 h _x24 _x39 t _x13 h1 h0)
  have h3 : p 1 0 := Classical.byContradiction (fun t => c491 h _x24 _x39 _x16 h1 _x13 t)
  exact c150 h h3 h2
theorem c503 (_x8 : p 1 0) (_x13 : p 1 5) (_x17 : ¬ p 2 2) (_x15 : ¬ p 2 0) (_x24 : q 0 3) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 1 1 := fun t => c150 h _x8 t
  have h1 : ¬ p 1 2 := fun t => c122 h _x8 t _x13
  exact c496 h _x24 _x39 h0 h1 _x17 _x15
theorem c504 (_x19 : p 2 4) (_x21 : p 2 6) (_x24 : q 0 3) (_x31 : q 1 5) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 0 := fun t => c268 h _x21 t
  have h1 : ¬ p 2 5 := fun t => c267 h t _x21
  have h2 : ¬ p 2 1 := fun t => c250 h t _x19 _x21
  have h3 : ¬ p 2 2 := fun t => c256 h t _x19 _x21
  have h4 : p 1 5 := Classical.byContradiction (fun t => c502 h t h2 _x21 _x24 _x39)
  have h5 : ¬ p 1 0 := fun t => c503 h t h4 h3 h0 _x24 _x39
  have h6 : p 1 3 := Classical.byContradiction (fun t => c481 h h5 t _x39 _x31 h1 h0)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c500 h _x24 _x39 h2 h3 t h5)
  exact c141 h h7 h6 h4
theorem c506 (_x13 : p 1 5) (_x19 : ¬ p 2 4) (_x15 : ¬ p 2 0) (_x24 : q 0 3) (_x29 : q 1 3) : False := by
  have h0 : ¬ p 1 4 := fun t => c154 h t _x13
  have h1 : ¬ p 1 6 := fun t => c155 h _x13 t
  exact c463 h _x24 _x29 h1 h0 _x19 _x15
theorem c507 (_x21 : p 2 6) (_x24 : q 0 3) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 5 := fun t => c267 h t _x21
  have h1 : ¬ p 2 0 := fun t => c268 h _x21 t
  have h2 : ¬ p 2 4 := fun t => c504 h t _x21 _x24 _x31 _x39
  have h3 : ¬ p 1 5 := fun t => c506 h t h2 h1 _x24 _x29
  have h4 : p 1 1 := Classical.byContradiction (fun t => c487 h _x24 _x39 t h3 h0 h1)
  have h5 : ¬ p 1 0 := fun t => c150 h t h4
  have h6 : ¬ p 1 2 := fun t => c151 h h4 t
  exact c470 h h5 h6 _x36 _x30 h2 h1
theorem c508 (_x9 : p 1 1) (_x15 : ¬ p 2 0) (_x19 : ¬ p 2 4) (_x30 : q 1 4) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 1 0 := fun t => c150 h t _x9
  have h1 : ¬ p 1 2 := fun t => c151 h _x9 t
  exact c470 h h0 h1 _x36 _x30 _x19 _x15
theorem c510 (_x8 : ¬ p 1 0) (_x18 : ¬ p 2 3) (_x17 : ¬ p 2 2) (_x16 : ¬ p 2 1) (_x19 : ¬ p 2 4) (_x21 : ¬ p 2 6) (_x24 : q 0 3) (_x25 : q 0 4) (_x26 : q 0 5) (_x30 : q 1 4) (_x31 : q 1 5) (_x39 : q 3 6) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c500 h _x24 _x39 _x16 _x17 t _x8)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c490 h _x24 _x39 _x16 _x19 t _x8)
  have h2 : ¬ p 1 3 := fun t => c140 h h0 t h1
  have h3 : ¬ p 1 6 := fun t => c144 h h0 h1 t
  have h4 : p 0 4 := Classical.byContradiction (fun t => c466 h _x26 _x31 t _x19 _x18 h2 _x8)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c465 h _x25 _x30 t _x18 _x21 h3 _x8)
  exact c431 h h5 h4
theorem c511 (_x10 : p 1 2) (_x8 : p 1 0) (_x17 : ¬ p 2 2) (_x16 : ¬ p 2 1) (_x13 : ¬ p 1 5) (_x19 : ¬ p 2 4) (_x29 : q 1 3) (_x30 : q 1 4) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 1 3 := fun t => c120 h _x8 _x10 t
  have h1 : ¬ p 1 4 := fun t => c121 h _x8 _x10 t
  have h2 : p 0 2 := Classical.byContradiction (fun t => c483 h _x30 h1 h0 _x39 t _x17 _x16)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c457 h _x29 _x39 t _x13 h1 _x19 _x16)
  exact c429 h h2 h3
theorem c512 (_x20 : p 2 5) (_x15 : p 2 0) (_x13 : ¬ p 1 5) (_x19 : ¬ p 2 4) (_x24 : q 0 3) (_x25 : q 0 4) (_x26 : q 0 5) (_x29 : q 1 3) (_x30 : q 1 4) (_x31 : q 1 5) (_x36 : q 2 6) (_x39 : q 3 6) : False := by
  have h0 : ¬ p 2 1 := fun t => c262 h _x15 t
  have h1 : ¬ p 2 6 := fun t => c507 h t _x24 _x29 _x30 _x31 _x36 _x39
  have h2 : ¬ p 2 2 := fun t => c234 h _x15 t _x20
  have h3 : ¬ p 2 3 := fun t => c237 h _x15 t _x20
  have h4 : p 1 0 := Classical.byContradiction (fun t => c510 h t h3 h2 h0 _x19 h1 _x24 _x25 _x26 _x30 _x31 _x39)
  have h5 : ¬ p 1 2 := fun t => c511 h t h4 h2 h0 _x13 _x19 _x29 _x30 _x39
  have h6 : p 0 3 := Classical.byContradiction (fun t => c492 h _x31 _x13 h5 _x36 t h3 h0)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c459 h _x29 _x39 t _x13 h5 h2 h0)
  exact c432 h h6 h7
theorem c513 (_x6 : p 0 5) (_x14 : ¬ p 1 6) (_x20 : ¬ p 2 5) (_x16 : ¬ p 2 1) (_x13 : ¬ p 1 5) (_x30 : q 1 4) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c429 h t _x6
  have h1 : ¬ p 0 4 := fun t => c434 h t _x6
  exact c363 h _x30 h1 h0 _x36 _x14 _x13 _x20 _x16
theorem c514 (_x10 : ¬ p 1 2) (_x6 : ¬ p 0 5) (_x15 : p 2 0) (_x13 : ¬ p 1 5) (_x21 : ¬ p 2 6) (_x30 : q 1 4) (_x31 : q 1 5) (_x36 : q 2 6) (_x41 : q 4 6) : False := by
  have h0 : ¬ p 2 1 := fun t => c262 h _x15 t
  have h1 : p 2 2 := Classical.byContradiction (fun t => c472 h _x30 _x41 _x6 _x13 _x10 t h0)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c374 h _x30 t _x6 _x13 _x10 _x36 _x21 h0)
  have h3 : ¬ p 2 3 := fun t => c232 h _x15 h1 t
  have h4 : ¬ p 0 3 := fun t => c431 h t h2
  exact c492 h _x31 _x13 _x10 _x36 h4 h3 h0
theorem c516 (_x6 : p 0 5) (_x11 : ¬ p 1 3) (_x16 : ¬ p 2 1) (_x12 : ¬ p 1 4) (_x19 : ¬ p 2 4) (_x32 : q 1 6) (_x36 : q 2 6) : False := by
  have h0 : ¬ p 0 2 := fun t => c429 h t _x6
  have h1 : ¬ p 0 3 := fun t => c432 h t _x6
  exact c405 h _x32 _x36 h0 h1 _x11 _x12 _x19 _x16
end A5.Eight
