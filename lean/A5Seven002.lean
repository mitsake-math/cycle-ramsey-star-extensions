import A5Seven001
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c401 (_x23 : p true 0 2) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x42 : p true 5 6) (_x36 : p true 2 6) : False := by
  exact h.cycle true 0 1 4 5 6 2 (by decide) _x23 _x22 _x30 _x40 _x42 _x36
theorem c402 (_x5 : p false 0 5) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x20 : p false 4 6) (_x15 : p false 2 6) (_x14 : p false 2 5) : False := by
  exact h.cycle false 0 1 4 6 2 5 (by decide) _x5 _x1 _x9 _x20 _x15 _x14
theorem c403 (_x26 : p true 0 5) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  exact h.cycle true 0 1 4 6 2 5 (by decide) _x26 _x22 _x30 _x41 _x36 _x35
theorem c404 (_x2 : p false 0 2) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x14 : p false 2 5) : False := by
  exact h.cycle false 0 1 4 6 5 2 (by decide) _x2 _x1 _x9 _x20 _x21 _x14
theorem c405 (_x23 : p true 0 2) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x35 : p true 2 5) : False := by
  exact h.cycle true 0 1 4 6 5 2 (by decide) _x23 _x22 _x30 _x41 _x42 _x35
theorem c406 (_x6 : p false 0 6) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 1 5 2 4 6 (by decide) _x6 _x1 _x10 _x14 _x13 _x20
theorem c407 (_x27 : p true 0 6) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 1 5 2 4 6 (by decide) _x27 _x22 _x31 _x35 _x34 _x41
theorem c408 (_x4 : p false 0 4) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 1 5 2 6 4 (by decide) _x4 _x1 _x10 _x14 _x15 _x20
theorem c409 (_x25 : p true 0 4) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 1 5 2 6 4 (by decide) _x25 _x22 _x31 _x35 _x36 _x41
theorem c410 (_x6 : p false 0 6) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x13 : p false 2 4) (_x15 : p false 2 6) : False := by
  exact h.cycle false 0 1 5 4 2 6 (by decide) _x6 _x1 _x10 _x19 _x13 _x15
theorem c411 (_x27 : p true 0 6) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x36 : p true 2 6) : False := by
  exact h.cycle true 0 1 5 4 2 6 (by decide) _x27 _x22 _x31 _x40 _x34 _x36
theorem c412 (_x2 : p false 0 2) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x15 : p false 2 6) : False := by
  exact h.cycle false 0 1 5 4 6 2 (by decide) _x2 _x1 _x10 _x19 _x20 _x15
theorem c413 (_x23 : p true 0 2) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x36 : p true 2 6) : False := by
  exact h.cycle true 0 1 5 4 6 2 (by decide) _x23 _x22 _x31 _x40 _x41 _x36
theorem c414 (_x4 : p false 0 4) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x13 : p false 2 4) : False := by
  exact h.cycle false 0 1 5 6 2 4 (by decide) _x4 _x1 _x10 _x21 _x15 _x13
theorem c415 (_x25 : p true 0 4) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x34 : p true 2 4) : False := by
  exact h.cycle true 0 1 5 6 2 4 (by decide) _x25 _x22 _x31 _x42 _x36 _x34
theorem c416 (_x2 : p false 0 2) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x21 : p false 5 6) (_x20 : p false 4 6) (_x13 : p false 2 4) : False := by
  exact h.cycle false 0 1 5 6 4 2 (by decide) _x2 _x1 _x10 _x21 _x20 _x13
theorem c417 (_x23 : p true 0 2) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x34 : p true 2 4) : False := by
  exact h.cycle true 0 1 5 6 4 2 (by decide) _x23 _x22 _x31 _x42 _x41 _x34
theorem c418 (_x5 : p false 0 5) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 1 6 2 4 5 (by decide) _x5 _x1 _x11 _x15 _x13 _x19
theorem c419 (_x26 : p true 0 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 1 6 2 4 5 (by decide) _x26 _x22 _x32 _x36 _x34 _x40
theorem c420 (_x4 : p false 0 4) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 1 6 2 5 4 (by decide) _x4 _x1 _x11 _x15 _x14 _x19
theorem c421 (_x25 : p true 0 4) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 1 6 2 5 4 (by decide) _x25 _x22 _x32 _x36 _x35 _x40
theorem c422 (_x5 : p false 0 5) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x14 : p false 2 5) : False := by
  exact h.cycle false 0 1 6 4 2 5 (by decide) _x5 _x1 _x11 _x20 _x13 _x14
theorem c423 (_x26 : p true 0 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x34 : p true 2 4) (_x35 : p true 2 5) : False := by
  exact h.cycle true 0 1 6 4 2 5 (by decide) _x26 _x22 _x32 _x41 _x34 _x35
theorem c424 (_x2 : p false 0 2) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x14 : p false 2 5) : False := by
  exact h.cycle false 0 1 6 4 5 2 (by decide) _x2 _x1 _x11 _x20 _x19 _x14
theorem c425 (_x23 : p true 0 2) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x35 : p true 2 5) : False := by
  exact h.cycle true 0 1 6 4 5 2 (by decide) _x23 _x22 _x32 _x41 _x40 _x35
theorem c426 (_x4 : p false 0 4) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x13 : p false 2 4) : False := by
  exact h.cycle false 0 1 6 5 2 4 (by decide) _x4 _x1 _x11 _x21 _x14 _x13
theorem c427 (_x25 : p true 0 4) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x34 : p true 2 4) : False := by
  exact h.cycle true 0 1 6 5 2 4 (by decide) _x25 _x22 _x32 _x42 _x35 _x34
theorem c428 (_x2 : p false 0 2) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x13 : p false 2 4) : False := by
  exact h.cycle false 0 1 6 5 4 2 (by decide) _x2 _x1 _x11 _x21 _x19 _x13
theorem c429 (_x23 : p true 0 2) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x34 : p true 2 4) : False := by
  exact h.cycle true 0 1 6 5 4 2 (by decide) _x23 _x22 _x32 _x42 _x40 _x34
theorem c430 (_x6 : p false 0 6) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x9 : p false 1 4) (_x19 : p false 4 5) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 2 1 4 5 6 (by decide) _x6 _x2 _x7 _x9 _x19 _x21
theorem c431 (_x27 : p true 0 6) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 2 1 4 5 6 (by decide) _x27 _x23 _x28 _x30 _x40 _x42
theorem c432 (_x5 : p false 0 5) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x9 : p false 1 4) (_x20 : p false 4 6) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 2 1 4 6 5 (by decide) _x5 _x2 _x7 _x9 _x20 _x21
theorem c433 (_x26 : p true 0 5) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 2 1 4 6 5 (by decide) _x26 _x23 _x28 _x30 _x41 _x42
theorem c434 (_x6 : p false 0 6) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 2 1 5 4 6 (by decide) _x6 _x2 _x7 _x10 _x19 _x20
theorem c435 (_x27 : p true 0 6) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 2 1 5 4 6 (by decide) _x27 _x23 _x28 _x31 _x40 _x41
theorem c436 (_x4 : p false 0 4) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x10 : p false 1 5) (_x21 : p false 5 6) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 2 1 5 6 4 (by decide) _x4 _x2 _x7 _x10 _x21 _x20
theorem c437 (_x25 : p true 0 4) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x31 : p true 1 5) (_x42 : p true 5 6) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 2 1 5 6 4 (by decide) _x25 _x23 _x28 _x31 _x42 _x41
theorem c438 (_x5 : p false 0 5) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x11 : p false 1 6) (_x20 : p false 4 6) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 2 1 6 4 5 (by decide) _x5 _x2 _x7 _x11 _x20 _x19
theorem c439 (_x26 : p true 0 5) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 2 1 6 4 5 (by decide) _x26 _x23 _x28 _x32 _x41 _x40
theorem c440 (_x4 : p false 0 4) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 2 1 6 5 4 (by decide) _x4 _x2 _x7 _x11 _x21 _x19
theorem c441 (_x25 : p true 0 4) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 2 1 6 5 4 (by decide) _x25 _x23 _x28 _x32 _x42 _x40
theorem c442 (_x6 : p false 0 6) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x10 : p false 1 5) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 2 4 1 5 6 (by decide) _x6 _x2 _x13 _x9 _x10 _x21
theorem c443 (_x27 : p true 0 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 2 4 1 5 6 (by decide) _x27 _x23 _x34 _x30 _x31 _x42
theorem c444 (_x5 : p false 0 5) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x11 : p false 1 6) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 2 4 1 6 5 (by decide) _x5 _x2 _x13 _x9 _x11 _x21
theorem c445 (_x26 : p true 0 5) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x32 : p true 1 6) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 2 4 1 6 5 (by decide) _x26 _x23 _x34 _x30 _x32 _x42
theorem c446 (_x6 : p false 0 6) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x11 : p false 1 6) : False := by
  exact h.cycle false 0 2 4 5 1 6 (by decide) _x6 _x2 _x13 _x19 _x10 _x11
theorem c447 (_x27 : p true 0 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x32 : p true 1 6) : False := by
  exact h.cycle true 0 2 4 5 1 6 (by decide) _x27 _x23 _x34 _x40 _x31 _x32
theorem c448 (_x5 : p false 0 5) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x10 : p false 1 5) : False := by
  exact h.cycle false 0 2 4 6 1 5 (by decide) _x5 _x2 _x13 _x20 _x11 _x10
theorem c449 (_x26 : p true 0 5) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x32 : p true 1 6) (_x31 : p true 1 5) : False := by
  exact h.cycle true 0 2 4 6 1 5 (by decide) _x26 _x23 _x34 _x41 _x32 _x31
theorem c450 (_x6 : p false 0 6) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x10 : p false 1 5) (_x9 : p false 1 4) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 2 5 1 4 6 (by decide) _x6 _x2 _x14 _x10 _x9 _x20
theorem c451 (_x27 : p true 0 6) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 2 5 1 4 6 (by decide) _x27 _x23 _x35 _x31 _x30 _x41
theorem c452 (_x4 : p false 0 4) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x10 : p false 1 5) (_x11 : p false 1 6) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 2 5 1 6 4 (by decide) _x4 _x2 _x14 _x10 _x11 _x20
theorem c453 (_x25 : p true 0 4) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 2 5 1 6 4 (by decide) _x25 _x23 _x35 _x31 _x32 _x41
theorem c454 (_x6 : p false 0 6) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x9 : p false 1 4) (_x11 : p false 1 6) : False := by
  exact h.cycle false 0 2 5 4 1 6 (by decide) _x6 _x2 _x14 _x19 _x9 _x11
theorem c455 (_x27 : p true 0 6) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x32 : p true 1 6) : False := by
  exact h.cycle true 0 2 5 4 1 6 (by decide) _x27 _x23 _x35 _x40 _x30 _x32
theorem c456 (_x4 : p false 0 4) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x9 : p false 1 4) : False := by
  exact h.cycle false 0 2 5 6 1 4 (by decide) _x4 _x2 _x14 _x21 _x11 _x9
theorem c457 (_x25 : p true 0 4) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x30 : p true 1 4) : False := by
  exact h.cycle true 0 2 5 6 1 4 (by decide) _x25 _x23 _x35 _x42 _x32 _x30
theorem c458 (_x5 : p false 0 5) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x9 : p false 1 4) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 2 6 1 4 5 (by decide) _x5 _x2 _x15 _x11 _x9 _x19
theorem c459 (_x26 : p true 0 5) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x32 : p true 1 6) (_x30 : p true 1 4) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 2 6 1 4 5 (by decide) _x26 _x23 _x36 _x32 _x30 _x40
theorem c460 (_x4 : p false 0 4) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 2 6 1 5 4 (by decide) _x4 _x2 _x15 _x11 _x10 _x19
theorem c461 (_x25 : p true 0 4) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 2 6 1 5 4 (by decide) _x25 _x23 _x36 _x32 _x31 _x40
theorem c462 (_x5 : p false 0 5) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x9 : p false 1 4) (_x10 : p false 1 5) : False := by
  exact h.cycle false 0 2 6 4 1 5 (by decide) _x5 _x2 _x15 _x20 _x9 _x10
theorem c463 (_x26 : p true 0 5) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x31 : p true 1 5) : False := by
  exact h.cycle true 0 2 6 4 1 5 (by decide) _x26 _x23 _x36 _x41 _x30 _x31
theorem c464 (_x4 : p false 0 4) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x9 : p false 1 4) : False := by
  exact h.cycle false 0 2 6 5 1 4 (by decide) _x4 _x2 _x15 _x21 _x10 _x9
theorem c465 (_x25 : p true 0 4) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x30 : p true 1 4) : False := by
  exact h.cycle true 0 2 6 5 1 4 (by decide) _x25 _x23 _x36 _x42 _x31 _x30
theorem c466 (_x6 : p false 0 6) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x14 : p false 2 5) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 4 1 2 5 6 (by decide) _x6 _x4 _x9 _x7 _x14 _x21
theorem c467 (_x27 : p true 0 6) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 4 1 2 5 6 (by decide) _x27 _x25 _x30 _x28 _x35 _x42
theorem c468 (_x5 : p false 0 5) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 4 1 2 6 5 (by decide) _x5 _x4 _x9 _x7 _x15 _x21
theorem c469 (_x26 : p true 0 5) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x36 : p true 2 6) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 4 1 2 6 5 (by decide) _x26 _x25 _x30 _x28 _x36 _x42
theorem c470 (_x6 : p false 0 6) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x15 : p false 2 6) : False := by
  exact h.cycle false 0 4 1 5 2 6 (by decide) _x6 _x4 _x9 _x10 _x14 _x15
theorem c471 (_x27 : p true 0 6) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x36 : p true 2 6) : False := by
  exact h.cycle true 0 4 1 5 2 6 (by decide) _x27 _x25 _x30 _x31 _x35 _x36
theorem c472 (_x5 : p false 0 5) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x14 : p false 2 5) : False := by
  exact h.cycle false 0 4 1 6 2 5 (by decide) _x5 _x4 _x9 _x11 _x15 _x14
theorem c473 (_x26 : p true 0 5) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  exact h.cycle true 0 4 1 6 2 5 (by decide) _x26 _x25 _x30 _x32 _x36 _x35
theorem c474 (_x6 : p false 0 6) (_x4 : p false 0 4) (_x13 : p false 2 4) (_x7 : p false 1 2) (_x10 : p false 1 5) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 4 2 1 5 6 (by decide) _x6 _x4 _x13 _x7 _x10 _x21
theorem c475 (_x27 : p true 0 6) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x31 : p true 1 5) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 4 2 1 5 6 (by decide) _x27 _x25 _x34 _x28 _x31 _x42
theorem c476 (_x5 : p false 0 5) (_x4 : p false 0 4) (_x13 : p false 2 4) (_x7 : p false 1 2) (_x11 : p false 1 6) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 4 2 1 6 5 (by decide) _x5 _x4 _x13 _x7 _x11 _x21
theorem c477 (_x26 : p true 0 5) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x32 : p true 1 6) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 4 2 1 6 5 (by decide) _x26 _x25 _x34 _x28 _x32 _x42
theorem c478 (_x6 : p false 0 6) (_x4 : p false 0 4) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x10 : p false 1 5) (_x11 : p false 1 6) : False := by
  exact h.cycle false 0 4 2 5 1 6 (by decide) _x6 _x4 _x13 _x14 _x10 _x11
theorem c479 (_x27 : p true 0 6) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x32 : p true 1 6) : False := by
  exact h.cycle true 0 4 2 5 1 6 (by decide) _x27 _x25 _x34 _x35 _x31 _x32
theorem c480 (_x5 : p false 0 5) (_x4 : p false 0 4) (_x13 : p false 2 4) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x10 : p false 1 5) : False := by
  exact h.cycle false 0 4 2 6 1 5 (by decide) _x5 _x4 _x13 _x15 _x11 _x10
theorem c481 (_x26 : p true 0 5) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x32 : p true 1 6) (_x31 : p true 1 5) : False := by
  exact h.cycle true 0 4 2 6 1 5 (by decide) _x26 _x25 _x34 _x36 _x32 _x31
theorem c482 (_x6 : p false 0 6) (_x4 : p false 0 4) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x7 : p false 1 2) (_x15 : p false 2 6) : False := by
  exact h.cycle false 0 4 5 1 2 6 (by decide) _x6 _x4 _x19 _x10 _x7 _x15
theorem c483 (_x27 : p true 0 6) (_x25 : p true 0 4) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x28 : p true 1 2) (_x36 : p true 2 6) : False := by
  exact h.cycle true 0 4 5 1 2 6 (by decide) _x27 _x25 _x40 _x31 _x28 _x36
theorem c484 (_x6 : p false 0 6) (_x4 : p false 0 4) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x11 : p false 1 6) : False := by
  exact h.cycle false 0 4 5 2 1 6 (by decide) _x6 _x4 _x19 _x14 _x7 _x11
theorem c485 (_x27 : p true 0 6) (_x25 : p true 0 4) (_x40 : p true 4 5) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x32 : p true 1 6) : False := by
  exact h.cycle true 0 4 5 2 1 6 (by decide) _x27 _x25 _x40 _x35 _x28 _x32
theorem c486 (_x5 : p false 0 5) (_x4 : p false 0 4) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x7 : p false 1 2) (_x14 : p false 2 5) : False := by
  exact h.cycle false 0 4 6 1 2 5 (by decide) _x5 _x4 _x20 _x11 _x7 _x14
theorem c487 (_x26 : p true 0 5) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x32 : p true 1 6) (_x28 : p true 1 2) (_x35 : p true 2 5) : False := by
  exact h.cycle true 0 4 6 1 2 5 (by decide) _x26 _x25 _x41 _x32 _x28 _x35
theorem c488 (_x5 : p false 0 5) (_x4 : p false 0 4) (_x20 : p false 4 6) (_x15 : p false 2 6) (_x7 : p false 1 2) (_x10 : p false 1 5) : False := by
  exact h.cycle false 0 4 6 2 1 5 (by decide) _x5 _x4 _x20 _x15 _x7 _x10
theorem c489 (_x26 : p true 0 5) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x31 : p true 1 5) : False := by
  exact h.cycle true 0 4 6 2 1 5 (by decide) _x26 _x25 _x41 _x36 _x28 _x31
theorem c490 (_x6 : p false 0 6) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 5 1 2 4 6 (by decide) _x6 _x5 _x10 _x7 _x13 _x20
theorem c491 (_x27 : p true 0 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 5 1 2 4 6 (by decide) _x27 _x26 _x31 _x28 _x34 _x41
theorem c492 (_x6 : p false 0 6) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x15 : p false 2 6) : False := by
  exact h.cycle false 0 5 1 4 2 6 (by decide) _x6 _x5 _x10 _x9 _x13 _x15
theorem c493 (_x27 : p true 0 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x34 : p true 2 4) (_x36 : p true 2 6) : False := by
  exact h.cycle true 0 5 1 4 2 6 (by decide) _x27 _x26 _x31 _x30 _x34 _x36
theorem c494 (_x6 : p false 0 6) (_x5 : p false 0 5) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x9 : p false 1 4) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 5 2 1 4 6 (by decide) _x6 _x5 _x14 _x7 _x9 _x20
theorem c495 (_x27 : p true 0 6) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x30 : p true 1 4) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 5 2 1 4 6 (by decide) _x27 _x26 _x35 _x28 _x30 _x41
theorem c496 (_x6 : p false 0 6) (_x5 : p false 0 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x11 : p false 1 6) : False := by
  exact h.cycle false 0 5 2 4 1 6 (by decide) _x6 _x5 _x14 _x13 _x9 _x11
theorem c497 (_x27 : p true 0 6) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x32 : p true 1 6) : False := by
  exact h.cycle true 0 5 2 4 1 6 (by decide) _x27 _x26 _x35 _x34 _x30 _x32
theorem c498 (_x6 : p false 0 6) (_x5 : p false 0 5) (_x19 : p false 4 5) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x15 : p false 2 6) : False := by
  exact h.cycle false 0 5 4 1 2 6 (by decide) _x6 _x5 _x19 _x9 _x7 _x15
theorem c499 (_x27 : p true 0 6) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x36 : p true 2 6) : False := by
  exact h.cycle true 0 5 4 1 2 6 (by decide) _x27 _x26 _x40 _x30 _x28 _x36
theorem c500 (_x6 : p false 0 6) (_x5 : p false 0 5) (_x19 : p false 4 5) (_x13 : p false 2 4) (_x7 : p false 1 2) (_x11 : p false 1 6) : False := by
  exact h.cycle false 0 5 4 2 1 6 (by decide) _x6 _x5 _x19 _x13 _x7 _x11
theorem c501 (_x27 : p true 0 6) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x32 : p true 1 6) : False := by
  exact h.cycle true 0 5 4 2 1 6 (by decide) _x27 _x26 _x40 _x34 _x28 _x32
theorem c502 (_x6 : p false 0 6) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 1 3 4 5 6 (by decide) _x6 _x1 _x8 _x16 _x19 _x21
theorem c503 (_x27 : p true 0 6) (_x22 : p true 0 1) (_x29 : p true 1 3) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 1 3 4 5 6 (by decide) _x27 _x22 _x29 _x37 _x40 _x42
theorem c504 (_x5 : p false 0 5) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 1 3 4 6 5 (by decide) _x5 _x1 _x8 _x16 _x20 _x21
theorem c505 (_x26 : p true 0 5) (_x22 : p true 0 1) (_x29 : p true 1 3) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 1 3 4 6 5 (by decide) _x26 _x22 _x29 _x37 _x41 _x42
theorem c506 (_x6 : p false 0 6) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 1 3 5 4 6 (by decide) _x6 _x1 _x8 _x17 _x19 _x20
theorem c507 (_x27 : p true 0 6) (_x22 : p true 0 1) (_x29 : p true 1 3) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 1 3 5 4 6 (by decide) _x27 _x22 _x29 _x38 _x40 _x41
theorem c508 (_x4 : p false 0 4) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x21 : p false 5 6) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 1 3 5 6 4 (by decide) _x4 _x1 _x8 _x17 _x21 _x20
theorem c509 (_x25 : p true 0 4) (_x22 : p true 0 1) (_x29 : p true 1 3) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 1 3 5 6 4 (by decide) _x25 _x22 _x29 _x38 _x42 _x41
theorem c510 (_x5 : p false 0 5) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 1 3 6 4 5 (by decide) _x5 _x1 _x8 _x18 _x20 _x19
theorem c511 (_x26 : p true 0 5) (_x22 : p true 0 1) (_x29 : p true 1 3) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 1 3 6 4 5 (by decide) _x26 _x22 _x29 _x39 _x41 _x40
theorem c512 (_x4 : p false 0 4) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) (_x21 : p false 5 6) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 1 3 6 5 4 (by decide) _x4 _x1 _x8 _x18 _x21 _x19
theorem c513 (_x25 : p true 0 4) (_x22 : p true 0 1) (_x29 : p true 1 3) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 1 3 6 5 4 (by decide) _x25 _x22 _x29 _x39 _x42 _x40
theorem c514 (_x6 : p false 0 6) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x17 : p false 3 5) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 1 4 3 5 6 (by decide) _x6 _x1 _x9 _x16 _x17 _x21
theorem c515 (_x27 : p true 0 6) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 1 4 3 5 6 (by decide) _x27 _x22 _x30 _x37 _x38 _x42
theorem c516 (_x5 : p false 0 5) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 1 4 3 6 5 (by decide) _x5 _x1 _x9 _x16 _x18 _x21
theorem c517 (_x26 : p true 0 5) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 1 4 3 6 5 (by decide) _x26 _x22 _x30 _x37 _x39 _x42
theorem c518 (_x6 : p false 0 6) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 1 4 5 3 6 (by decide) _x6 _x1 _x9 _x19 _x17 _x18
theorem c519 (_x27 : p true 0 6) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x38 : p true 3 5) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 1 4 5 3 6 (by decide) _x27 _x22 _x30 _x40 _x38 _x39
theorem c520 (_x3 : p false 0 3) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 1 4 5 6 3 (by decide) _x3 _x1 _x9 _x19 _x21 _x18
theorem c521 (_x24 : p true 0 3) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x42 : p true 5 6) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 1 4 5 6 3 (by decide) _x24 _x22 _x30 _x40 _x42 _x39
theorem c522 (_x5 : p false 0 5) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x20 : p false 4 6) (_x18 : p false 3 6) (_x17 : p false 3 5) : False := by
  exact h.cycle false 0 1 4 6 3 5 (by decide) _x5 _x1 _x9 _x20 _x18 _x17
theorem c523 (_x26 : p true 0 5) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x38 : p true 3 5) : False := by
  exact h.cycle true 0 1 4 6 3 5 (by decide) _x26 _x22 _x30 _x41 _x39 _x38
theorem c524 (_x3 : p false 0 3) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x17 : p false 3 5) : False := by
  exact h.cycle false 0 1 4 6 5 3 (by decide) _x3 _x1 _x9 _x20 _x21 _x17
theorem c525 (_x24 : p true 0 3) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x38 : p true 3 5) : False := by
  exact h.cycle true 0 1 4 6 5 3 (by decide) _x24 _x22 _x30 _x41 _x42 _x38
theorem c526 (_x6 : p false 0 6) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x17 : p false 3 5) (_x16 : p false 3 4) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 1 5 3 4 6 (by decide) _x6 _x1 _x10 _x17 _x16 _x20
theorem c527 (_x27 : p true 0 6) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 1 5 3 4 6 (by decide) _x27 _x22 _x31 _x38 _x37 _x41
theorem c528 (_x4 : p false 0 4) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 1 5 3 6 4 (by decide) _x4 _x1 _x10 _x17 _x18 _x20
theorem c529 (_x25 : p true 0 4) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 1 5 3 6 4 (by decide) _x25 _x22 _x31 _x38 _x39 _x41
theorem c530 (_x6 : p false 0 6) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x16 : p false 3 4) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 1 5 4 3 6 (by decide) _x6 _x1 _x10 _x19 _x16 _x18
theorem c531 (_x27 : p true 0 6) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x37 : p true 3 4) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 1 5 4 3 6 (by decide) _x27 _x22 _x31 _x40 _x37 _x39
theorem c532 (_x3 : p false 0 3) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 1 5 4 6 3 (by decide) _x3 _x1 _x10 _x19 _x20 _x18
theorem c533 (_x24 : p true 0 3) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 1 5 4 6 3 (by decide) _x24 _x22 _x31 _x40 _x41 _x39
theorem c534 (_x4 : p false 0 4) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x16 : p false 3 4) : False := by
  exact h.cycle false 0 1 5 6 3 4 (by decide) _x4 _x1 _x10 _x21 _x18 _x16
theorem c535 (_x25 : p true 0 4) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x42 : p true 5 6) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  exact h.cycle true 0 1 5 6 3 4 (by decide) _x25 _x22 _x31 _x42 _x39 _x37
theorem c536 (_x3 : p false 0 3) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x21 : p false 5 6) (_x20 : p false 4 6) (_x16 : p false 3 4) : False := by
  exact h.cycle false 0 1 5 6 4 3 (by decide) _x3 _x1 _x10 _x21 _x20 _x16
theorem c537 (_x24 : p true 0 3) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x37 : p true 3 4) : False := by
  exact h.cycle true 0 1 5 6 4 3 (by decide) _x24 _x22 _x31 _x42 _x41 _x37
theorem c538 (_x5 : p false 0 5) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x18 : p false 3 6) (_x16 : p false 3 4) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 1 6 3 4 5 (by decide) _x5 _x1 _x11 _x18 _x16 _x19
theorem c539 (_x26 : p true 0 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 1 6 3 4 5 (by decide) _x26 _x22 _x32 _x39 _x37 _x40
theorem c540 (_x4 : p false 0 4) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 1 6 3 5 4 (by decide) _x4 _x1 _x11 _x18 _x17 _x19
theorem c541 (_x25 : p true 0 4) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 1 6 3 5 4 (by decide) _x25 _x22 _x32 _x39 _x38 _x40
theorem c542 (_x5 : p false 0 5) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x20 : p false 4 6) (_x16 : p false 3 4) (_x17 : p false 3 5) : False := by
  exact h.cycle false 0 1 6 4 3 5 (by decide) _x5 _x1 _x11 _x20 _x16 _x17
theorem c543 (_x26 : p true 0 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x38 : p true 3 5) : False := by
  exact h.cycle true 0 1 6 4 3 5 (by decide) _x26 _x22 _x32 _x41 _x37 _x38
theorem c544 (_x3 : p false 0 3) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x17 : p false 3 5) : False := by
  exact h.cycle false 0 1 6 4 5 3 (by decide) _x3 _x1 _x11 _x20 _x19 _x17
theorem c545 (_x24 : p true 0 3) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x38 : p true 3 5) : False := by
  exact h.cycle true 0 1 6 4 5 3 (by decide) _x24 _x22 _x32 _x41 _x40 _x38
theorem c546 (_x4 : p false 0 4) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x16 : p false 3 4) : False := by
  exact h.cycle false 0 1 6 5 3 4 (by decide) _x4 _x1 _x11 _x21 _x17 _x16
theorem c547 (_x25 : p true 0 4) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x37 : p true 3 4) : False := by
  exact h.cycle true 0 1 6 5 3 4 (by decide) _x25 _x22 _x32 _x42 _x38 _x37
theorem c548 (_x3 : p false 0 3) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x16 : p false 3 4) : False := by
  exact h.cycle false 0 1 6 5 4 3 (by decide) _x3 _x1 _x11 _x21 _x19 _x16
theorem c549 (_x24 : p true 0 3) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x37 : p true 3 4) : False := by
  exact h.cycle true 0 1 6 5 4 3 (by decide) _x24 _x22 _x32 _x42 _x40 _x37
theorem c550 (_x6 : p false 0 6) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x9 : p false 1 4) (_x19 : p false 4 5) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 3 1 4 5 6 (by decide) _x6 _x3 _x8 _x9 _x19 _x21
theorem c551 (_x27 : p true 0 6) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 3 1 4 5 6 (by decide) _x27 _x24 _x29 _x30 _x40 _x42
theorem c552 (_x5 : p false 0 5) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x9 : p false 1 4) (_x20 : p false 4 6) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 3 1 4 6 5 (by decide) _x5 _x3 _x8 _x9 _x20 _x21
theorem c553 (_x26 : p true 0 5) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 3 1 4 6 5 (by decide) _x26 _x24 _x29 _x30 _x41 _x42
theorem c554 (_x6 : p false 0 6) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 3 1 5 4 6 (by decide) _x6 _x3 _x8 _x10 _x19 _x20
theorem c555 (_x27 : p true 0 6) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 3 1 5 4 6 (by decide) _x27 _x24 _x29 _x31 _x40 _x41
theorem c556 (_x4 : p false 0 4) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x10 : p false 1 5) (_x21 : p false 5 6) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 3 1 5 6 4 (by decide) _x4 _x3 _x8 _x10 _x21 _x20
theorem c557 (_x25 : p true 0 4) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x31 : p true 1 5) (_x42 : p true 5 6) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 3 1 5 6 4 (by decide) _x25 _x24 _x29 _x31 _x42 _x41
theorem c558 (_x5 : p false 0 5) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x11 : p false 1 6) (_x20 : p false 4 6) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 3 1 6 4 5 (by decide) _x5 _x3 _x8 _x11 _x20 _x19
theorem c559 (_x26 : p true 0 5) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 3 1 6 4 5 (by decide) _x26 _x24 _x29 _x32 _x41 _x40
theorem c560 (_x4 : p false 0 4) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 3 1 6 5 4 (by decide) _x4 _x3 _x8 _x11 _x21 _x19
theorem c561 (_x25 : p true 0 4) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 3 1 6 5 4 (by decide) _x25 _x24 _x29 _x32 _x42 _x40
theorem c562 (_x6 : p false 0 6) (_x3 : p false 0 3) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x10 : p false 1 5) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 3 4 1 5 6 (by decide) _x6 _x3 _x16 _x9 _x10 _x21
theorem c563 (_x27 : p true 0 6) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 3 4 1 5 6 (by decide) _x27 _x24 _x37 _x30 _x31 _x42
theorem c564 (_x5 : p false 0 5) (_x3 : p false 0 3) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x11 : p false 1 6) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 3 4 1 6 5 (by decide) _x5 _x3 _x16 _x9 _x11 _x21
theorem c565 (_x26 : p true 0 5) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x32 : p true 1 6) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 3 4 1 6 5 (by decide) _x26 _x24 _x37 _x30 _x32 _x42
theorem c566 (_x6 : p false 0 6) (_x3 : p false 0 3) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x11 : p false 1 6) : False := by
  exact h.cycle false 0 3 4 5 1 6 (by decide) _x6 _x3 _x16 _x19 _x10 _x11
theorem c567 (_x27 : p true 0 6) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x32 : p true 1 6) : False := by
  exact h.cycle true 0 3 4 5 1 6 (by decide) _x27 _x24 _x37 _x40 _x31 _x32
theorem c568 (_x5 : p false 0 5) (_x3 : p false 0 3) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x10 : p false 1 5) : False := by
  exact h.cycle false 0 3 4 6 1 5 (by decide) _x5 _x3 _x16 _x20 _x11 _x10
theorem c569 (_x26 : p true 0 5) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x32 : p true 1 6) (_x31 : p true 1 5) : False := by
  exact h.cycle true 0 3 4 6 1 5 (by decide) _x26 _x24 _x37 _x41 _x32 _x31
theorem c570 (_x6 : p false 0 6) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x10 : p false 1 5) (_x9 : p false 1 4) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 3 5 1 4 6 (by decide) _x6 _x3 _x17 _x10 _x9 _x20
theorem c571 (_x27 : p true 0 6) (_x24 : p true 0 3) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 3 5 1 4 6 (by decide) _x27 _x24 _x38 _x31 _x30 _x41
theorem c572 (_x4 : p false 0 4) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x10 : p false 1 5) (_x11 : p false 1 6) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 3 5 1 6 4 (by decide) _x4 _x3 _x17 _x10 _x11 _x20
theorem c573 (_x25 : p true 0 4) (_x24 : p true 0 3) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 3 5 1 6 4 (by decide) _x25 _x24 _x38 _x31 _x32 _x41
theorem c574 (_x6 : p false 0 6) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x9 : p false 1 4) (_x11 : p false 1 6) : False := by
  exact h.cycle false 0 3 5 4 1 6 (by decide) _x6 _x3 _x17 _x19 _x9 _x11
theorem c575 (_x27 : p true 0 6) (_x24 : p true 0 3) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x32 : p true 1 6) : False := by
  exact h.cycle true 0 3 5 4 1 6 (by decide) _x27 _x24 _x38 _x40 _x30 _x32
theorem c576 (_x4 : p false 0 4) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x9 : p false 1 4) : False := by
  exact h.cycle false 0 3 5 6 1 4 (by decide) _x4 _x3 _x17 _x21 _x11 _x9
theorem c577 (_x25 : p true 0 4) (_x24 : p true 0 3) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x30 : p true 1 4) : False := by
  exact h.cycle true 0 3 5 6 1 4 (by decide) _x25 _x24 _x38 _x42 _x32 _x30
theorem c578 (_x5 : p false 0 5) (_x3 : p false 0 3) (_x18 : p false 3 6) (_x11 : p false 1 6) (_x9 : p false 1 4) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 3 6 1 4 5 (by decide) _x5 _x3 _x18 _x11 _x9 _x19
theorem c579 (_x26 : p true 0 5) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x30 : p true 1 4) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 3 6 1 4 5 (by decide) _x26 _x24 _x39 _x32 _x30 _x40
theorem c580 (_x4 : p false 0 4) (_x3 : p false 0 3) (_x18 : p false 3 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 3 6 1 5 4 (by decide) _x4 _x3 _x18 _x11 _x10 _x19
theorem c581 (_x25 : p true 0 4) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 3 6 1 5 4 (by decide) _x25 _x24 _x39 _x32 _x31 _x40
theorem c582 (_x5 : p false 0 5) (_x3 : p false 0 3) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x9 : p false 1 4) (_x10 : p false 1 5) : False := by
  exact h.cycle false 0 3 6 4 1 5 (by decide) _x5 _x3 _x18 _x20 _x9 _x10
theorem c583 (_x26 : p true 0 5) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x31 : p true 1 5) : False := by
  exact h.cycle true 0 3 6 4 1 5 (by decide) _x26 _x24 _x39 _x41 _x30 _x31
theorem c584 (_x4 : p false 0 4) (_x3 : p false 0 3) (_x18 : p false 3 6) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x9 : p false 1 4) : False := by
  exact h.cycle false 0 3 6 5 1 4 (by decide) _x4 _x3 _x18 _x21 _x10 _x9
theorem c585 (_x25 : p true 0 4) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x30 : p true 1 4) : False := by
  exact h.cycle true 0 3 6 5 1 4 (by decide) _x25 _x24 _x39 _x42 _x31 _x30
theorem c586 (_x6 : p false 0 6) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 4 1 3 5 6 (by decide) _x6 _x4 _x9 _x8 _x17 _x21
theorem c587 (_x27 : p true 0 6) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x38 : p true 3 5) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 4 1 3 5 6 (by decide) _x27 _x25 _x30 _x29 _x38 _x42
theorem c588 (_x5 : p false 0 5) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x18 : p false 3 6) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 4 1 3 6 5 (by decide) _x5 _x4 _x9 _x8 _x18 _x21
theorem c589 (_x26 : p true 0 5) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x39 : p true 3 6) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 4 1 3 6 5 (by decide) _x26 _x25 _x30 _x29 _x39 _x42
theorem c590 (_x6 : p false 0 6) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x10 : p false 1 5) (_x17 : p false 3 5) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 4 1 5 3 6 (by decide) _x6 _x4 _x9 _x10 _x17 _x18
theorem c591 (_x27 : p true 0 6) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x38 : p true 3 5) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 4 1 5 3 6 (by decide) _x27 _x25 _x30 _x31 _x38 _x39
theorem c592 (_x5 : p false 0 5) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x11 : p false 1 6) (_x18 : p false 3 6) (_x17 : p false 3 5) : False := by
  exact h.cycle false 0 4 1 6 3 5 (by decide) _x5 _x4 _x9 _x11 _x18 _x17
theorem c593 (_x26 : p true 0 5) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x38 : p true 3 5) : False := by
  exact h.cycle true 0 4 1 6 3 5 (by decide) _x26 _x25 _x30 _x32 _x39 _x38
theorem c594 (_x6 : p false 0 6) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x10 : p false 1 5) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 4 3 1 5 6 (by decide) _x6 _x4 _x16 _x8 _x10 _x21
theorem c595 (_x27 : p true 0 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x29 : p true 1 3) (_x31 : p true 1 5) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 4 3 1 5 6 (by decide) _x27 _x25 _x37 _x29 _x31 _x42
theorem c596 (_x5 : p false 0 5) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x11 : p false 1 6) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 4 3 1 6 5 (by decide) _x5 _x4 _x16 _x8 _x11 _x21
theorem c597 (_x26 : p true 0 5) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 4 3 1 6 5 (by decide) _x26 _x25 _x37 _x29 _x32 _x42
theorem c598 (_x6 : p false 0 6) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x17 : p false 3 5) (_x10 : p false 1 5) (_x11 : p false 1 6) : False := by
  exact h.cycle false 0 4 3 5 1 6 (by decide) _x6 _x4 _x16 _x17 _x10 _x11
theorem c599 (_x27 : p true 0 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x32 : p true 1 6) : False := by
  exact h.cycle true 0 4 3 5 1 6 (by decide) _x27 _x25 _x37 _x38 _x31 _x32
theorem c600 (_x5 : p false 0 5) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x11 : p false 1 6) (_x10 : p false 1 5) : False := by
  exact h.cycle false 0 4 3 6 1 5 (by decide) _x5 _x4 _x16 _x18 _x11 _x10
end A5.SevenCert
