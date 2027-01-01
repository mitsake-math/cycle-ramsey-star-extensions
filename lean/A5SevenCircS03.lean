import A5SevenCircS02
namespace A5.SevenCirc
variable {p:P} (h:Bad p)
include h
theorem c428 (_x10 : ¬ p 1 5) (_x8 : ¬ p 1 3) (_x18 : ¬ p 3 6) (_x15 : ¬ p 2 6) (_x14 : ¬ p 2 5) : False := by
  exact (h.ban5 1 3 6 2 5 (by decide)).2 _x10 _x8 _x18 _x15 _x14
theorem c429 (_x11 : p 1 6) (_x10 : p 1 5) (_x14 : p 2 5) (_x12 : p 2 3) (_x18 : p 3 6) : False := by
  exact (h.ban5 1 5 2 3 6 (by decide)).1 _x11 _x10 _x14 _x12 _x18
theorem c430 (_x11 : ¬ p 1 6) (_x10 : ¬ p 1 5) (_x14 : ¬ p 2 5) (_x12 : ¬ p 2 3) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban5 1 5 2 3 6 (by decide)).2 _x11 _x10 _x14 _x12 _x18
theorem c431 (_x11 : p 1 6) (_x10 : p 1 5) (_x17 : p 3 5) (_x12 : p 2 3) (_x15 : p 2 6) : False := by
  exact (h.ban5 1 5 3 2 6 (by decide)).1 _x11 _x10 _x17 _x12 _x15
theorem c432 (_x11 : ¬ p 1 6) (_x10 : ¬ p 1 5) (_x17 : ¬ p 3 5) (_x12 : ¬ p 2 3) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban5 1 5 3 2 6 (by decide)).2 _x11 _x10 _x17 _x12 _x15
theorem c433 (_x11 : p 1 6) (_x7 : p 1 2) (_x13 : p 2 4) (_x19 : p 4 5) (_x21 : p 5 6) : False := by
  exact (h.ban5 1 2 4 5 6 (by decide)).1 _x11 _x7 _x13 _x19 _x21
theorem c434 (_x11 : ¬ p 1 6) (_x7 : ¬ p 1 2) (_x13 : ¬ p 2 4) (_x19 : ¬ p 4 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 1 2 4 5 6 (by decide)).2 _x11 _x7 _x13 _x19 _x21
theorem c435 (_x10 : p 1 5) (_x7 : p 1 2) (_x13 : p 2 4) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  exact (h.ban5 1 2 4 6 5 (by decide)).1 _x10 _x7 _x13 _x20 _x21
theorem c436 (_x10 : ¬ p 1 5) (_x7 : ¬ p 1 2) (_x13 : ¬ p 2 4) (_x20 : ¬ p 4 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 1 2 4 6 5 (by decide)).2 _x10 _x7 _x13 _x20 _x21
theorem c437 (_x11 : p 1 6) (_x7 : p 1 2) (_x14 : p 2 5) (_x19 : p 4 5) (_x20 : p 4 6) : False := by
  exact (h.ban5 1 2 5 4 6 (by decide)).1 _x11 _x7 _x14 _x19 _x20
theorem c438 (_x11 : ¬ p 1 6) (_x7 : ¬ p 1 2) (_x14 : ¬ p 2 5) (_x19 : ¬ p 4 5) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban5 1 2 5 4 6 (by decide)).2 _x11 _x7 _x14 _x19 _x20
theorem c439 (_x9 : p 1 4) (_x7 : p 1 2) (_x14 : p 2 5) (_x21 : p 5 6) (_x20 : p 4 6) : False := by
  exact (h.ban5 1 2 5 6 4 (by decide)).1 _x9 _x7 _x14 _x21 _x20
theorem c440 (_x9 : ¬ p 1 4) (_x7 : ¬ p 1 2) (_x14 : ¬ p 2 5) (_x21 : ¬ p 5 6) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban5 1 2 5 6 4 (by decide)).2 _x9 _x7 _x14 _x21 _x20
theorem c441 (_x10 : p 1 5) (_x7 : p 1 2) (_x15 : p 2 6) (_x20 : p 4 6) (_x19 : p 4 5) : False := by
  exact (h.ban5 1 2 6 4 5 (by decide)).1 _x10 _x7 _x15 _x20 _x19
theorem c442 (_x10 : ¬ p 1 5) (_x7 : ¬ p 1 2) (_x15 : ¬ p 2 6) (_x20 : ¬ p 4 6) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban5 1 2 6 4 5 (by decide)).2 _x10 _x7 _x15 _x20 _x19
theorem c443 (_x9 : p 1 4) (_x7 : p 1 2) (_x15 : p 2 6) (_x21 : p 5 6) (_x19 : p 4 5) : False := by
  exact (h.ban5 1 2 6 5 4 (by decide)).1 _x9 _x7 _x15 _x21 _x19
theorem c444 (_x9 : ¬ p 1 4) (_x7 : ¬ p 1 2) (_x15 : ¬ p 2 6) (_x21 : ¬ p 5 6) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban5 1 2 6 5 4 (by decide)).2 _x9 _x7 _x15 _x21 _x19
theorem c445 (_x11 : p 1 6) (_x9 : p 1 4) (_x13 : p 2 4) (_x14 : p 2 5) (_x21 : p 5 6) : False := by
  exact (h.ban5 1 4 2 5 6 (by decide)).1 _x11 _x9 _x13 _x14 _x21
theorem c447 (_x10 : p 1 5) (_x9 : p 1 4) (_x13 : p 2 4) (_x15 : p 2 6) (_x21 : p 5 6) : False := by
  exact (h.ban5 1 4 2 6 5 (by decide)).1 _x10 _x9 _x13 _x15 _x21
theorem c448 (_x10 : ¬ p 1 5) (_x9 : ¬ p 1 4) (_x13 : ¬ p 2 4) (_x15 : ¬ p 2 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 1 4 2 6 5 (by decide)).2 _x10 _x9 _x13 _x15 _x21
theorem c449 (_x11 : p 1 6) (_x9 : p 1 4) (_x19 : p 4 5) (_x14 : p 2 5) (_x15 : p 2 6) : False := by
  exact (h.ban5 1 4 5 2 6 (by decide)).1 _x11 _x9 _x19 _x14 _x15
theorem c450 (_x11 : ¬ p 1 6) (_x9 : ¬ p 1 4) (_x19 : ¬ p 4 5) (_x14 : ¬ p 2 5) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban5 1 4 5 2 6 (by decide)).2 _x11 _x9 _x19 _x14 _x15
theorem c451 (_x10 : p 1 5) (_x9 : p 1 4) (_x20 : p 4 6) (_x15 : p 2 6) (_x14 : p 2 5) : False := by
  exact (h.ban5 1 4 6 2 5 (by decide)).1 _x10 _x9 _x20 _x15 _x14
theorem c452 (_x10 : ¬ p 1 5) (_x9 : ¬ p 1 4) (_x20 : ¬ p 4 6) (_x15 : ¬ p 2 6) (_x14 : ¬ p 2 5) : False := by
  exact (h.ban5 1 4 6 2 5 (by decide)).2 _x10 _x9 _x20 _x15 _x14
theorem c453 (_x11 : p 1 6) (_x10 : p 1 5) (_x14 : p 2 5) (_x13 : p 2 4) (_x20 : p 4 6) : False := by
  exact (h.ban5 1 5 2 4 6 (by decide)).1 _x11 _x10 _x14 _x13 _x20
theorem c454 (_x11 : ¬ p 1 6) (_x10 : ¬ p 1 5) (_x14 : ¬ p 2 5) (_x13 : ¬ p 2 4) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban5 1 5 2 4 6 (by decide)).2 _x11 _x10 _x14 _x13 _x20
theorem c455 (_x11 : p 1 6) (_x10 : p 1 5) (_x19 : p 4 5) (_x13 : p 2 4) (_x15 : p 2 6) : False := by
  exact (h.ban5 1 5 4 2 6 (by decide)).1 _x11 _x10 _x19 _x13 _x15
theorem c456 (_x11 : ¬ p 1 6) (_x10 : ¬ p 1 5) (_x19 : ¬ p 4 5) (_x13 : ¬ p 2 4) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban5 1 5 4 2 6 (by decide)).2 _x11 _x10 _x19 _x13 _x15
theorem c457 (_x11 : p 1 6) (_x8 : p 1 3) (_x16 : p 3 4) (_x19 : p 4 5) (_x21 : p 5 6) : False := by
  exact (h.ban5 1 3 4 5 6 (by decide)).1 _x11 _x8 _x16 _x19 _x21
theorem c458 (_x11 : ¬ p 1 6) (_x8 : ¬ p 1 3) (_x16 : ¬ p 3 4) (_x19 : ¬ p 4 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 1 3 4 5 6 (by decide)).2 _x11 _x8 _x16 _x19 _x21
theorem c459 (_x10 : p 1 5) (_x8 : p 1 3) (_x16 : p 3 4) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  exact (h.ban5 1 3 4 6 5 (by decide)).1 _x10 _x8 _x16 _x20 _x21
theorem c460 (_x10 : ¬ p 1 5) (_x8 : ¬ p 1 3) (_x16 : ¬ p 3 4) (_x20 : ¬ p 4 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 1 3 4 6 5 (by decide)).2 _x10 _x8 _x16 _x20 _x21
theorem c461 (_x11 : p 1 6) (_x8 : p 1 3) (_x17 : p 3 5) (_x19 : p 4 5) (_x20 : p 4 6) : False := by
  exact (h.ban5 1 3 5 4 6 (by decide)).1 _x11 _x8 _x17 _x19 _x20
theorem c462 (_x11 : ¬ p 1 6) (_x8 : ¬ p 1 3) (_x17 : ¬ p 3 5) (_x19 : ¬ p 4 5) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban5 1 3 5 4 6 (by decide)).2 _x11 _x8 _x17 _x19 _x20
theorem c463 (_x9 : p 1 4) (_x8 : p 1 3) (_x17 : p 3 5) (_x21 : p 5 6) (_x20 : p 4 6) : False := by
  exact (h.ban5 1 3 5 6 4 (by decide)).1 _x9 _x8 _x17 _x21 _x20
theorem c464 (_x9 : ¬ p 1 4) (_x8 : ¬ p 1 3) (_x17 : ¬ p 3 5) (_x21 : ¬ p 5 6) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban5 1 3 5 6 4 (by decide)).2 _x9 _x8 _x17 _x21 _x20
theorem c465 (_x10 : p 1 5) (_x8 : p 1 3) (_x18 : p 3 6) (_x20 : p 4 6) (_x19 : p 4 5) : False := by
  exact (h.ban5 1 3 6 4 5 (by decide)).1 _x10 _x8 _x18 _x20 _x19
theorem c466 (_x10 : ¬ p 1 5) (_x8 : ¬ p 1 3) (_x18 : ¬ p 3 6) (_x20 : ¬ p 4 6) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban5 1 3 6 4 5 (by decide)).2 _x10 _x8 _x18 _x20 _x19
theorem c467 (_x9 : p 1 4) (_x8 : p 1 3) (_x18 : p 3 6) (_x21 : p 5 6) (_x19 : p 4 5) : False := by
  exact (h.ban5 1 3 6 5 4 (by decide)).1 _x9 _x8 _x18 _x21 _x19
theorem c468 (_x9 : ¬ p 1 4) (_x8 : ¬ p 1 3) (_x18 : ¬ p 3 6) (_x21 : ¬ p 5 6) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban5 1 3 6 5 4 (by decide)).2 _x9 _x8 _x18 _x21 _x19
theorem c469 (_x11 : p 1 6) (_x9 : p 1 4) (_x16 : p 3 4) (_x17 : p 3 5) (_x21 : p 5 6) : False := by
  exact (h.ban5 1 4 3 5 6 (by decide)).1 _x11 _x9 _x16 _x17 _x21
theorem c470 (_x11 : ¬ p 1 6) (_x9 : ¬ p 1 4) (_x16 : ¬ p 3 4) (_x17 : ¬ p 3 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 1 4 3 5 6 (by decide)).2 _x11 _x9 _x16 _x17 _x21
theorem c471 (_x10 : p 1 5) (_x9 : p 1 4) (_x16 : p 3 4) (_x18 : p 3 6) (_x21 : p 5 6) : False := by
  exact (h.ban5 1 4 3 6 5 (by decide)).1 _x10 _x9 _x16 _x18 _x21
theorem c472 (_x10 : ¬ p 1 5) (_x9 : ¬ p 1 4) (_x16 : ¬ p 3 4) (_x18 : ¬ p 3 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 1 4 3 6 5 (by decide)).2 _x10 _x9 _x16 _x18 _x21
theorem c473 (_x11 : p 1 6) (_x9 : p 1 4) (_x19 : p 4 5) (_x17 : p 3 5) (_x18 : p 3 6) : False := by
  exact (h.ban5 1 4 5 3 6 (by decide)).1 _x11 _x9 _x19 _x17 _x18
theorem c474 (_x11 : ¬ p 1 6) (_x9 : ¬ p 1 4) (_x19 : ¬ p 4 5) (_x17 : ¬ p 3 5) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban5 1 4 5 3 6 (by decide)).2 _x11 _x9 _x19 _x17 _x18
theorem c475 (_x10 : p 1 5) (_x9 : p 1 4) (_x20 : p 4 6) (_x18 : p 3 6) (_x17 : p 3 5) : False := by
  exact (h.ban5 1 4 6 3 5 (by decide)).1 _x10 _x9 _x20 _x18 _x17
theorem c476 (_x10 : ¬ p 1 5) (_x9 : ¬ p 1 4) (_x20 : ¬ p 4 6) (_x18 : ¬ p 3 6) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban5 1 4 6 3 5 (by decide)).2 _x10 _x9 _x20 _x18 _x17
theorem c477 (_x11 : p 1 6) (_x10 : p 1 5) (_x17 : p 3 5) (_x16 : p 3 4) (_x20 : p 4 6) : False := by
  exact (h.ban5 1 5 3 4 6 (by decide)).1 _x11 _x10 _x17 _x16 _x20
theorem c478 (_x11 : ¬ p 1 6) (_x10 : ¬ p 1 5) (_x17 : ¬ p 3 5) (_x16 : ¬ p 3 4) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban5 1 5 3 4 6 (by decide)).2 _x11 _x10 _x17 _x16 _x20
theorem c479 (_x11 : p 1 6) (_x10 : p 1 5) (_x19 : p 4 5) (_x16 : p 3 4) (_x18 : p 3 6) : False := by
  exact (h.ban5 1 5 4 3 6 (by decide)).1 _x11 _x10 _x19 _x16 _x18
theorem c480 (_x11 : ¬ p 1 6) (_x10 : ¬ p 1 5) (_x19 : ¬ p 4 5) (_x16 : ¬ p 3 4) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban5 1 5 4 3 6 (by decide)).2 _x11 _x10 _x19 _x16 _x18
theorem c481 (_x15 : p 2 6) (_x12 : p 2 3) (_x16 : p 3 4) (_x19 : p 4 5) (_x21 : p 5 6) : False := by
  exact (h.ban5 2 3 4 5 6 (by decide)).1 _x15 _x12 _x16 _x19 _x21
theorem c482 (_x15 : ¬ p 2 6) (_x12 : ¬ p 2 3) (_x16 : ¬ p 3 4) (_x19 : ¬ p 4 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 2 3 4 5 6 (by decide)).2 _x15 _x12 _x16 _x19 _x21
theorem c483 (_x14 : p 2 5) (_x12 : p 2 3) (_x16 : p 3 4) (_x20 : p 4 6) (_x21 : p 5 6) : False := by
  exact (h.ban5 2 3 4 6 5 (by decide)).1 _x14 _x12 _x16 _x20 _x21
theorem c484 (_x14 : ¬ p 2 5) (_x12 : ¬ p 2 3) (_x16 : ¬ p 3 4) (_x20 : ¬ p 4 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 2 3 4 6 5 (by decide)).2 _x14 _x12 _x16 _x20 _x21
theorem c485 (_x15 : p 2 6) (_x12 : p 2 3) (_x17 : p 3 5) (_x19 : p 4 5) (_x20 : p 4 6) : False := by
  exact (h.ban5 2 3 5 4 6 (by decide)).1 _x15 _x12 _x17 _x19 _x20
theorem c486 (_x15 : ¬ p 2 6) (_x12 : ¬ p 2 3) (_x17 : ¬ p 3 5) (_x19 : ¬ p 4 5) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban5 2 3 5 4 6 (by decide)).2 _x15 _x12 _x17 _x19 _x20
theorem c487 (_x13 : p 2 4) (_x12 : p 2 3) (_x17 : p 3 5) (_x21 : p 5 6) (_x20 : p 4 6) : False := by
  exact (h.ban5 2 3 5 6 4 (by decide)).1 _x13 _x12 _x17 _x21 _x20
theorem c488 (_x13 : ¬ p 2 4) (_x12 : ¬ p 2 3) (_x17 : ¬ p 3 5) (_x21 : ¬ p 5 6) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban5 2 3 5 6 4 (by decide)).2 _x13 _x12 _x17 _x21 _x20
theorem c489 (_x14 : p 2 5) (_x12 : p 2 3) (_x18 : p 3 6) (_x20 : p 4 6) (_x19 : p 4 5) : False := by
  exact (h.ban5 2 3 6 4 5 (by decide)).1 _x14 _x12 _x18 _x20 _x19
theorem c490 (_x14 : ¬ p 2 5) (_x12 : ¬ p 2 3) (_x18 : ¬ p 3 6) (_x20 : ¬ p 4 6) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban5 2 3 6 4 5 (by decide)).2 _x14 _x12 _x18 _x20 _x19
theorem c491 (_x13 : p 2 4) (_x12 : p 2 3) (_x18 : p 3 6) (_x21 : p 5 6) (_x19 : p 4 5) : False := by
  exact (h.ban5 2 3 6 5 4 (by decide)).1 _x13 _x12 _x18 _x21 _x19
theorem c492 (_x13 : ¬ p 2 4) (_x12 : ¬ p 2 3) (_x18 : ¬ p 3 6) (_x21 : ¬ p 5 6) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban5 2 3 6 5 4 (by decide)).2 _x13 _x12 _x18 _x21 _x19
theorem c493 (_x15 : p 2 6) (_x13 : p 2 4) (_x16 : p 3 4) (_x17 : p 3 5) (_x21 : p 5 6) : False := by
  exact (h.ban5 2 4 3 5 6 (by decide)).1 _x15 _x13 _x16 _x17 _x21
theorem c494 (_x15 : ¬ p 2 6) (_x13 : ¬ p 2 4) (_x16 : ¬ p 3 4) (_x17 : ¬ p 3 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 2 4 3 5 6 (by decide)).2 _x15 _x13 _x16 _x17 _x21
theorem c495 (_x14 : p 2 5) (_x13 : p 2 4) (_x16 : p 3 4) (_x18 : p 3 6) (_x21 : p 5 6) : False := by
  exact (h.ban5 2 4 3 6 5 (by decide)).1 _x14 _x13 _x16 _x18 _x21
theorem c496 (_x14 : ¬ p 2 5) (_x13 : ¬ p 2 4) (_x16 : ¬ p 3 4) (_x18 : ¬ p 3 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 2 4 3 6 5 (by decide)).2 _x14 _x13 _x16 _x18 _x21
theorem c497 (_x15 : p 2 6) (_x13 : p 2 4) (_x19 : p 4 5) (_x17 : p 3 5) (_x18 : p 3 6) : False := by
  exact (h.ban5 2 4 5 3 6 (by decide)).1 _x15 _x13 _x19 _x17 _x18
theorem c498 (_x15 : ¬ p 2 6) (_x13 : ¬ p 2 4) (_x19 : ¬ p 4 5) (_x17 : ¬ p 3 5) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban5 2 4 5 3 6 (by decide)).2 _x15 _x13 _x19 _x17 _x18
theorem c499 (_x14 : p 2 5) (_x13 : p 2 4) (_x20 : p 4 6) (_x18 : p 3 6) (_x17 : p 3 5) : False := by
  exact (h.ban5 2 4 6 3 5 (by decide)).1 _x14 _x13 _x20 _x18 _x17
theorem c500 (_x14 : ¬ p 2 5) (_x13 : ¬ p 2 4) (_x20 : ¬ p 4 6) (_x18 : ¬ p 3 6) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban5 2 4 6 3 5 (by decide)).2 _x14 _x13 _x20 _x18 _x17
theorem c501 (_x15 : p 2 6) (_x14 : p 2 5) (_x17 : p 3 5) (_x16 : p 3 4) (_x20 : p 4 6) : False := by
  exact (h.ban5 2 5 3 4 6 (by decide)).1 _x15 _x14 _x17 _x16 _x20
theorem c502 (_x15 : ¬ p 2 6) (_x14 : ¬ p 2 5) (_x17 : ¬ p 3 5) (_x16 : ¬ p 3 4) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban5 2 5 3 4 6 (by decide)).2 _x15 _x14 _x17 _x16 _x20
theorem c503 (_x15 : p 2 6) (_x14 : p 2 5) (_x19 : p 4 5) (_x16 : p 3 4) (_x18 : p 3 6) : False := by
  exact (h.ban5 2 5 4 3 6 (by decide)).1 _x15 _x14 _x19 _x16 _x18
theorem c504 (_x15 : ¬ p 2 6) (_x14 : ¬ p 2 5) (_x19 : ¬ p 4 5) (_x16 : ¬ p 3 4) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban5 2 5 4 3 6 (by decide)).2 _x15 _x14 _x19 _x16 _x18
theorem c505 (_x5 : p 0 5) (_x1 : p 0 1) (_x7 : p 1 2) (_x12 : p 2 3) (_x16 : p 3 4) (_x19 : p 4 5) : False := by
  exact (h.ban6 0 1 2 3 4 5 (by decide)).1 _x5 _x1 _x7 _x12 _x16 _x19
theorem c506 (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x7 : ¬ p 1 2) (_x12 : ¬ p 2 3) (_x16 : ¬ p 3 4) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban6 0 1 2 3 4 5 (by decide)).2 _x5 _x1 _x7 _x12 _x16 _x19
theorem c507 (_x4 : p 0 4) (_x1 : p 0 1) (_x7 : p 1 2) (_x12 : p 2 3) (_x17 : p 3 5) (_x19 : p 4 5) : False := by
  exact (h.ban6 0 1 2 3 5 4 (by decide)).1 _x4 _x1 _x7 _x12 _x17 _x19
theorem c508 (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x7 : ¬ p 1 2) (_x12 : ¬ p 2 3) (_x17 : ¬ p 3 5) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban6 0 1 2 3 5 4 (by decide)).2 _x4 _x1 _x7 _x12 _x17 _x19
theorem c511 (_x3 : p 0 3) (_x1 : p 0 1) (_x7 : p 1 2) (_x13 : p 2 4) (_x19 : p 4 5) (_x17 : p 3 5) : False := by
  exact (h.ban6 0 1 2 4 5 3 (by decide)).1 _x3 _x1 _x7 _x13 _x19 _x17
theorem c512 (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x7 : ¬ p 1 2) (_x13 : ¬ p 2 4) (_x19 : ¬ p 4 5) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban6 0 1 2 4 5 3 (by decide)).2 _x3 _x1 _x7 _x13 _x19 _x17
theorem c513 (_x4 : p 0 4) (_x1 : p 0 1) (_x7 : p 1 2) (_x14 : p 2 5) (_x17 : p 3 5) (_x16 : p 3 4) : False := by
  exact (h.ban6 0 1 2 5 3 4 (by decide)).1 _x4 _x1 _x7 _x14 _x17 _x16
theorem c515 (_x3 : p 0 3) (_x1 : p 0 1) (_x7 : p 1 2) (_x14 : p 2 5) (_x19 : p 4 5) (_x16 : p 3 4) : False := by
  exact (h.ban6 0 1 2 5 4 3 (by decide)).1 _x3 _x1 _x7 _x14 _x19 _x16
theorem c516 (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x7 : ¬ p 1 2) (_x14 : ¬ p 2 5) (_x19 : ¬ p 4 5) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban6 0 1 2 5 4 3 (by decide)).2 _x3 _x1 _x7 _x14 _x19 _x16
theorem c517 (_x5 : p 0 5) (_x1 : p 0 1) (_x8 : p 1 3) (_x12 : p 2 3) (_x13 : p 2 4) (_x19 : p 4 5) : False := by
  exact (h.ban6 0 1 3 2 4 5 (by decide)).1 _x5 _x1 _x8 _x12 _x13 _x19
theorem c518 (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 3) (_x12 : ¬ p 2 3) (_x13 : ¬ p 2 4) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban6 0 1 3 2 4 5 (by decide)).2 _x5 _x1 _x8 _x12 _x13 _x19
theorem c520 (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 3) (_x12 : ¬ p 2 3) (_x14 : ¬ p 2 5) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban6 0 1 3 2 5 4 (by decide)).2 _x4 _x1 _x8 _x12 _x14 _x19
theorem c521 (_x5 : p 0 5) (_x1 : p 0 1) (_x8 : p 1 3) (_x16 : p 3 4) (_x13 : p 2 4) (_x14 : p 2 5) : False := by
  exact (h.ban6 0 1 3 4 2 5 (by decide)).1 _x5 _x1 _x8 _x16 _x13 _x14
theorem c523 (_x2 : p 0 2) (_x1 : p 0 1) (_x8 : p 1 3) (_x16 : p 3 4) (_x19 : p 4 5) (_x14 : p 2 5) : False := by
  exact (h.ban6 0 1 3 4 5 2 (by decide)).1 _x2 _x1 _x8 _x16 _x19 _x14
theorem c526 (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 3) (_x17 : ¬ p 3 5) (_x14 : ¬ p 2 5) (_x13 : ¬ p 2 4) : False := by
  exact (h.ban6 0 1 3 5 2 4 (by decide)).2 _x4 _x1 _x8 _x17 _x14 _x13
theorem c530 (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x9 : ¬ p 1 4) (_x13 : ¬ p 2 4) (_x12 : ¬ p 2 3) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban6 0 1 4 2 3 5 (by decide)).2 _x5 _x1 _x9 _x13 _x12 _x17
theorem c535 (_x2 : p 0 2) (_x1 : p 0 1) (_x9 : p 1 4) (_x16 : p 3 4) (_x17 : p 3 5) (_x14 : p 2 5) : False := by
  exact (h.ban6 0 1 4 3 5 2 (by decide)).1 _x2 _x1 _x9 _x16 _x17 _x14
theorem c536 (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x9 : ¬ p 1 4) (_x16 : ¬ p 3 4) (_x17 : ¬ p 3 5) (_x14 : ¬ p 2 5) : False := by
  exact (h.ban6 0 1 4 3 5 2 (by decide)).2 _x2 _x1 _x9 _x16 _x17 _x14
theorem c537 (_x3 : p 0 3) (_x1 : p 0 1) (_x9 : p 1 4) (_x19 : p 4 5) (_x14 : p 2 5) (_x12 : p 2 3) : False := by
  exact (h.ban6 0 1 4 5 2 3 (by decide)).1 _x3 _x1 _x9 _x19 _x14 _x12
theorem c538 (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x9 : ¬ p 1 4) (_x19 : ¬ p 4 5) (_x14 : ¬ p 2 5) (_x12 : ¬ p 2 3) : False := by
  exact (h.ban6 0 1 4 5 2 3 (by decide)).2 _x3 _x1 _x9 _x19 _x14 _x12
theorem c540 (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x9 : ¬ p 1 4) (_x19 : ¬ p 4 5) (_x17 : ¬ p 3 5) (_x12 : ¬ p 2 3) : False := by
  exact (h.ban6 0 1 4 5 3 2 (by decide)).2 _x2 _x1 _x9 _x19 _x17 _x12
theorem c541 (_x4 : p 0 4) (_x1 : p 0 1) (_x10 : p 1 5) (_x14 : p 2 5) (_x12 : p 2 3) (_x16 : p 3 4) : False := by
  exact (h.ban6 0 1 5 2 3 4 (by decide)).1 _x4 _x1 _x10 _x14 _x12 _x16
theorem c542 (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 5) (_x14 : ¬ p 2 5) (_x12 : ¬ p 2 3) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban6 0 1 5 2 3 4 (by decide)).2 _x4 _x1 _x10 _x14 _x12 _x16
theorem c543 (_x3 : p 0 3) (_x1 : p 0 1) (_x10 : p 1 5) (_x14 : p 2 5) (_x13 : p 2 4) (_x16 : p 3 4) : False := by
  exact (h.ban6 0 1 5 2 4 3 (by decide)).1 _x3 _x1 _x10 _x14 _x13 _x16
theorem c546 (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 5) (_x17 : ¬ p 3 5) (_x12 : ¬ p 2 3) (_x13 : ¬ p 2 4) : False := by
  exact (h.ban6 0 1 5 3 2 4 (by decide)).2 _x4 _x1 _x10 _x17 _x12 _x13
theorem c548 (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 5) (_x17 : ¬ p 3 5) (_x16 : ¬ p 3 4) (_x13 : ¬ p 2 4) : False := by
  exact (h.ban6 0 1 5 3 4 2 (by decide)).2 _x2 _x1 _x10 _x17 _x16 _x13
theorem c550 (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 5) (_x19 : ¬ p 4 5) (_x13 : ¬ p 2 4) (_x12 : ¬ p 2 3) : False := by
  exact (h.ban6 0 1 5 4 2 3 (by decide)).2 _x3 _x1 _x10 _x19 _x13 _x12
theorem c551 (_x2 : p 0 2) (_x1 : p 0 1) (_x10 : p 1 5) (_x19 : p 4 5) (_x16 : p 3 4) (_x12 : p 2 3) : False := by
  exact (h.ban6 0 1 5 4 3 2 (by decide)).1 _x2 _x1 _x10 _x19 _x16 _x12
theorem c552 (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 5) (_x19 : ¬ p 4 5) (_x16 : ¬ p 3 4) (_x12 : ¬ p 2 3) : False := by
  exact (h.ban6 0 1 5 4 3 2 (by decide)).2 _x2 _x1 _x10 _x19 _x16 _x12
theorem c553 (_x5 : p 0 5) (_x2 : p 0 2) (_x7 : p 1 2) (_x8 : p 1 3) (_x16 : p 3 4) (_x19 : p 4 5) : False := by
  exact (h.ban6 0 2 1 3 4 5 (by decide)).1 _x5 _x2 _x7 _x8 _x16 _x19
theorem c554 (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x7 : ¬ p 1 2) (_x8 : ¬ p 1 3) (_x16 : ¬ p 3 4) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban6 0 2 1 3 4 5 (by decide)).2 _x5 _x2 _x7 _x8 _x16 _x19
theorem c555 (_x4 : p 0 4) (_x2 : p 0 2) (_x7 : p 1 2) (_x8 : p 1 3) (_x17 : p 3 5) (_x19 : p 4 5) : False := by
  exact (h.ban6 0 2 1 3 5 4 (by decide)).1 _x4 _x2 _x7 _x8 _x17 _x19
theorem c556 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x7 : ¬ p 1 2) (_x8 : ¬ p 1 3) (_x17 : ¬ p 3 5) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban6 0 2 1 3 5 4 (by decide)).2 _x4 _x2 _x7 _x8 _x17 _x19
theorem c560 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x7 : ¬ p 1 2) (_x9 : ¬ p 1 4) (_x19 : ¬ p 4 5) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban6 0 2 1 4 5 3 (by decide)).2 _x3 _x2 _x7 _x9 _x19 _x17
theorem c561 (_x4 : p 0 4) (_x2 : p 0 2) (_x7 : p 1 2) (_x10 : p 1 5) (_x17 : p 3 5) (_x16 : p 3 4) : False := by
  exact (h.ban6 0 2 1 5 3 4 (by decide)).1 _x4 _x2 _x7 _x10 _x17 _x16
theorem c562 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x7 : ¬ p 1 2) (_x10 : ¬ p 1 5) (_x17 : ¬ p 3 5) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban6 0 2 1 5 3 4 (by decide)).2 _x4 _x2 _x7 _x10 _x17 _x16
theorem c563 (_x3 : p 0 3) (_x2 : p 0 2) (_x7 : p 1 2) (_x10 : p 1 5) (_x19 : p 4 5) (_x16 : p 3 4) : False := by
  exact (h.ban6 0 2 1 5 4 3 (by decide)).1 _x3 _x2 _x7 _x10 _x19 _x16
theorem c564 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x7 : ¬ p 1 2) (_x10 : ¬ p 1 5) (_x19 : ¬ p 4 5) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban6 0 2 1 5 4 3 (by decide)).2 _x3 _x2 _x7 _x10 _x19 _x16
theorem c567 (_x4 : p 0 4) (_x2 : p 0 2) (_x12 : p 2 3) (_x8 : p 1 3) (_x10 : p 1 5) (_x19 : p 4 5) : False := by
  exact (h.ban6 0 2 3 1 5 4 (by decide)).1 _x4 _x2 _x12 _x8 _x10 _x19
theorem c568 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x12 : ¬ p 2 3) (_x8 : ¬ p 1 3) (_x10 : ¬ p 1 5) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban6 0 2 3 1 5 4 (by decide)).2 _x4 _x2 _x12 _x8 _x10 _x19
theorem c572 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x12 : ¬ p 2 3) (_x17 : ¬ p 3 5) (_x10 : ¬ p 1 5) (_x9 : ¬ p 1 4) : False := by
  exact (h.ban6 0 2 3 5 1 4 (by decide)).2 _x4 _x2 _x12 _x17 _x10 _x9
theorem c573 (_x5 : p 0 5) (_x2 : p 0 2) (_x13 : p 2 4) (_x9 : p 1 4) (_x8 : p 1 3) (_x17 : p 3 5) : False := by
  exact (h.ban6 0 2 4 1 3 5 (by decide)).1 _x5 _x2 _x13 _x9 _x8 _x17
theorem c574 (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x13 : ¬ p 2 4) (_x9 : ¬ p 1 4) (_x8 : ¬ p 1 3) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban6 0 2 4 1 3 5 (by decide)).2 _x5 _x2 _x13 _x9 _x8 _x17
theorem c575 (_x3 : p 0 3) (_x2 : p 0 2) (_x13 : p 2 4) (_x9 : p 1 4) (_x10 : p 1 5) (_x17 : p 3 5) : False := by
  exact (h.ban6 0 2 4 1 5 3 (by decide)).1 _x3 _x2 _x13 _x9 _x10 _x17
theorem c576 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x13 : ¬ p 2 4) (_x9 : ¬ p 1 4) (_x10 : ¬ p 1 5) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban6 0 2 4 1 5 3 (by decide)).2 _x3 _x2 _x13 _x9 _x10 _x17
theorem c577 (_x5 : p 0 5) (_x2 : p 0 2) (_x13 : p 2 4) (_x16 : p 3 4) (_x8 : p 1 3) (_x10 : p 1 5) : False := by
  exact (h.ban6 0 2 4 3 1 5 (by decide)).1 _x5 _x2 _x13 _x16 _x8 _x10
theorem c579 (_x3 : p 0 3) (_x2 : p 0 2) (_x13 : p 2 4) (_x19 : p 4 5) (_x10 : p 1 5) (_x8 : p 1 3) : False := by
  exact (h.ban6 0 2 4 5 1 3 (by decide)).1 _x3 _x2 _x13 _x19 _x10 _x8
theorem c580 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x13 : ¬ p 2 4) (_x19 : ¬ p 4 5) (_x10 : ¬ p 1 5) (_x8 : ¬ p 1 3) : False := by
  exact (h.ban6 0 2 4 5 1 3 (by decide)).2 _x3 _x2 _x13 _x19 _x10 _x8
theorem c581 (_x4 : p 0 4) (_x2 : p 0 2) (_x14 : p 2 5) (_x10 : p 1 5) (_x8 : p 1 3) (_x16 : p 3 4) : False := by
  exact (h.ban6 0 2 5 1 3 4 (by decide)).1 _x4 _x2 _x14 _x10 _x8 _x16
theorem c582 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x14 : ¬ p 2 5) (_x10 : ¬ p 1 5) (_x8 : ¬ p 1 3) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban6 0 2 5 1 3 4 (by decide)).2 _x4 _x2 _x14 _x10 _x8 _x16
theorem c584 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x14 : ¬ p 2 5) (_x10 : ¬ p 1 5) (_x9 : ¬ p 1 4) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban6 0 2 5 1 4 3 (by decide)).2 _x3 _x2 _x14 _x10 _x9 _x16
theorem c593 (_x5 : p 0 5) (_x3 : p 0 3) (_x8 : p 1 3) (_x9 : p 1 4) (_x13 : p 2 4) (_x14 : p 2 5) : False := by
  exact (h.ban6 0 3 1 4 2 5 (by decide)).1 _x5 _x3 _x8 _x9 _x13 _x14
theorem c595 (_x4 : p 0 4) (_x3 : p 0 3) (_x8 : p 1 3) (_x10 : p 1 5) (_x14 : p 2 5) (_x13 : p 2 4) : False := by
  exact (h.ban6 0 3 1 5 2 4 (by decide)).1 _x4 _x3 _x8 _x10 _x14 _x13
theorem c596 (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x8 : ¬ p 1 3) (_x10 : ¬ p 1 5) (_x14 : ¬ p 2 5) (_x13 : ¬ p 2 4) : False := by
  exact (h.ban6 0 3 1 5 2 4 (by decide)).2 _x4 _x3 _x8 _x10 _x14 _x13
theorem c598 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x12 : ¬ p 2 3) (_x7 : ¬ p 1 2) (_x9 : ¬ p 1 4) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban6 0 3 2 1 4 5 (by decide)).2 _x5 _x3 _x12 _x7 _x9 _x19
theorem c599 (_x4 : p 0 4) (_x3 : p 0 3) (_x12 : p 2 3) (_x7 : p 1 2) (_x10 : p 1 5) (_x19 : p 4 5) : False := by
  exact (h.ban6 0 3 2 1 5 4 (by decide)).1 _x4 _x3 _x12 _x7 _x10 _x19
theorem c600 (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x12 : ¬ p 2 3) (_x7 : ¬ p 1 2) (_x10 : ¬ p 1 5) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban6 0 3 2 1 5 4 (by decide)).2 _x4 _x3 _x12 _x7 _x10 _x19
theorem c601 (_x5 : p 0 5) (_x3 : p 0 3) (_x12 : p 2 3) (_x13 : p 2 4) (_x9 : p 1 4) (_x10 : p 1 5) : False := by
  exact (h.ban6 0 3 2 4 1 5 (by decide)).1 _x5 _x3 _x12 _x13 _x9 _x10
theorem c603 (_x4 : p 0 4) (_x3 : p 0 3) (_x12 : p 2 3) (_x14 : p 2 5) (_x10 : p 1 5) (_x9 : p 1 4) : False := by
  exact (h.ban6 0 3 2 5 1 4 (by decide)).1 _x4 _x3 _x12 _x14 _x10 _x9
theorem c604 (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x12 : ¬ p 2 3) (_x14 : ¬ p 2 5) (_x10 : ¬ p 1 5) (_x9 : ¬ p 1 4) : False := by
  exact (h.ban6 0 3 2 5 1 4 (by decide)).2 _x4 _x3 _x12 _x14 _x10 _x9
theorem c605 (_x5 : p 0 5) (_x3 : p 0 3) (_x16 : p 3 4) (_x9 : p 1 4) (_x7 : p 1 2) (_x14 : p 2 5) : False := by
  exact (h.ban6 0 3 4 1 2 5 (by decide)).1 _x5 _x3 _x16 _x9 _x7 _x14
theorem c607 (_x5 : p 0 5) (_x3 : p 0 3) (_x16 : p 3 4) (_x13 : p 2 4) (_x7 : p 1 2) (_x10 : p 1 5) : False := by
  exact (h.ban6 0 3 4 2 1 5 (by decide)).1 _x5 _x3 _x16 _x13 _x7 _x10
theorem c608 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x16 : ¬ p 3 4) (_x13 : ¬ p 2 4) (_x7 : ¬ p 1 2) (_x10 : ¬ p 1 5) : False := by
  exact (h.ban6 0 3 4 2 1 5 (by decide)).2 _x5 _x3 _x16 _x13 _x7 _x10
theorem c609 (_x4 : p 0 4) (_x3 : p 0 3) (_x17 : p 3 5) (_x10 : p 1 5) (_x7 : p 1 2) (_x13 : p 2 4) : False := by
  exact (h.ban6 0 3 5 1 2 4 (by decide)).1 _x4 _x3 _x17 _x10 _x7 _x13
end A5.SevenCirc
