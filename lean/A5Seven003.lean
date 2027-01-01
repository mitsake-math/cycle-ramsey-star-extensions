import A5Seven002
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c601 (_x26 : p true 0 5) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x31 : p true 1 5) : False := by
  exact h.cycle true 0 4 3 6 1 5 (by decide) _x26 _x25 _x37 _x39 _x32 _x31
theorem c602 (_x6 : p false 0 6) (_x4 : p false 0 4) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 4 5 1 3 6 (by decide) _x6 _x4 _x19 _x10 _x8 _x18
theorem c603 (_x27 : p true 0 6) (_x25 : p true 0 4) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x29 : p true 1 3) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 4 5 1 3 6 (by decide) _x27 _x25 _x40 _x31 _x29 _x39
theorem c604 (_x6 : p false 0 6) (_x4 : p false 0 4) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x11 : p false 1 6) : False := by
  exact h.cycle false 0 4 5 3 1 6 (by decide) _x6 _x4 _x19 _x17 _x8 _x11
theorem c605 (_x27 : p true 0 6) (_x25 : p true 0 4) (_x40 : p true 4 5) (_x38 : p true 3 5) (_x29 : p true 1 3) (_x32 : p true 1 6) : False := by
  exact h.cycle true 0 4 5 3 1 6 (by decide) _x27 _x25 _x40 _x38 _x29 _x32
theorem c606 (_x5 : p false 0 5) (_x4 : p false 0 4) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x8 : p false 1 3) (_x17 : p false 3 5) : False := by
  exact h.cycle false 0 4 6 1 3 5 (by decide) _x5 _x4 _x20 _x11 _x8 _x17
theorem c607 (_x26 : p true 0 5) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  exact h.cycle true 0 4 6 1 3 5 (by decide) _x26 _x25 _x41 _x32 _x29 _x38
theorem c608 (_x5 : p false 0 5) (_x4 : p false 0 4) (_x20 : p false 4 6) (_x18 : p false 3 6) (_x8 : p false 1 3) (_x10 : p false 1 5) : False := by
  exact h.cycle false 0 4 6 3 1 5 (by decide) _x5 _x4 _x20 _x18 _x8 _x10
theorem c609 (_x26 : p true 0 5) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x31 : p true 1 5) : False := by
  exact h.cycle true 0 4 6 3 1 5 (by decide) _x26 _x25 _x41 _x39 _x29 _x31
theorem c610 (_x6 : p false 0 6) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 5 1 3 4 6 (by decide) _x6 _x5 _x10 _x8 _x16 _x20
theorem c611 (_x27 : p true 0 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x29 : p true 1 3) (_x37 : p true 3 4) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 5 1 3 4 6 (by decide) _x27 _x26 _x31 _x29 _x37 _x41
theorem c612 (_x6 : p false 0 6) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 5 1 4 3 6 (by decide) _x6 _x5 _x10 _x9 _x16 _x18
theorem c613 (_x27 : p true 0 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 5 1 4 3 6 (by decide) _x27 _x26 _x31 _x30 _x37 _x39
theorem c614 (_x6 : p false 0 6) (_x5 : p false 0 5) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x9 : p false 1 4) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 5 3 1 4 6 (by decide) _x6 _x5 _x17 _x8 _x9 _x20
theorem c615 (_x27 : p true 0 6) (_x26 : p true 0 5) (_x38 : p true 3 5) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 5 3 1 4 6 (by decide) _x27 _x26 _x38 _x29 _x30 _x41
theorem c616 (_x6 : p false 0 6) (_x5 : p false 0 5) (_x17 : p false 3 5) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x11 : p false 1 6) : False := by
  exact h.cycle false 0 5 3 4 1 6 (by decide) _x6 _x5 _x17 _x16 _x9 _x11
theorem c617 (_x27 : p true 0 6) (_x26 : p true 0 5) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x32 : p true 1 6) : False := by
  exact h.cycle true 0 5 3 4 1 6 (by decide) _x27 _x26 _x38 _x37 _x30 _x32
theorem c618 (_x6 : p false 0 6) (_x5 : p false 0 5) (_x19 : p false 4 5) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 5 4 1 3 6 (by decide) _x6 _x5 _x19 _x9 _x8 _x18
theorem c619 (_x27 : p true 0 6) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 5 4 1 3 6 (by decide) _x27 _x26 _x40 _x30 _x29 _x39
theorem c620 (_x6 : p false 0 6) (_x5 : p false 0 5) (_x19 : p false 4 5) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x11 : p false 1 6) : False := by
  exact h.cycle false 0 5 4 3 1 6 (by decide) _x6 _x5 _x19 _x16 _x8 _x11
theorem c621 (_x27 : p true 0 6) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x37 : p true 3 4) (_x29 : p true 1 3) (_x32 : p true 1 6) : False := by
  exact h.cycle true 0 5 4 3 1 6 (by decide) _x27 _x26 _x40 _x37 _x29 _x32
theorem c622 (_x6 : p false 0 6) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 2 3 4 5 6 (by decide) _x6 _x2 _x12 _x16 _x19 _x21
theorem c623 (_x27 : p true 0 6) (_x23 : p true 0 2) (_x33 : p true 2 3) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 2 3 4 5 6 (by decide) _x27 _x23 _x33 _x37 _x40 _x42
theorem c624 (_x5 : p false 0 5) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 2 3 4 6 5 (by decide) _x5 _x2 _x12 _x16 _x20 _x21
theorem c625 (_x26 : p true 0 5) (_x23 : p true 0 2) (_x33 : p true 2 3) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 2 3 4 6 5 (by decide) _x26 _x23 _x33 _x37 _x41 _x42
theorem c626 (_x6 : p false 0 6) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 2 3 5 4 6 (by decide) _x6 _x2 _x12 _x17 _x19 _x20
theorem c627 (_x27 : p true 0 6) (_x23 : p true 0 2) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 2 3 5 4 6 (by decide) _x27 _x23 _x33 _x38 _x40 _x41
theorem c628 (_x4 : p false 0 4) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x21 : p false 5 6) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 2 3 5 6 4 (by decide) _x4 _x2 _x12 _x17 _x21 _x20
theorem c629 (_x25 : p true 0 4) (_x23 : p true 0 2) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 2 3 5 6 4 (by decide) _x25 _x23 _x33 _x38 _x42 _x41
theorem c630 (_x5 : p false 0 5) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 2 3 6 4 5 (by decide) _x5 _x2 _x12 _x18 _x20 _x19
theorem c631 (_x26 : p true 0 5) (_x23 : p true 0 2) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 2 3 6 4 5 (by decide) _x26 _x23 _x33 _x39 _x41 _x40
theorem c632 (_x4 : p false 0 4) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x18 : p false 3 6) (_x21 : p false 5 6) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 2 3 6 5 4 (by decide) _x4 _x2 _x12 _x18 _x21 _x19
theorem c633 (_x25 : p true 0 4) (_x23 : p true 0 2) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 2 3 6 5 4 (by decide) _x25 _x23 _x33 _x39 _x42 _x40
theorem c634 (_x6 : p false 0 6) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x17 : p false 3 5) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 2 4 3 5 6 (by decide) _x6 _x2 _x13 _x16 _x17 _x21
theorem c635 (_x27 : p true 0 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 2 4 3 5 6 (by decide) _x27 _x23 _x34 _x37 _x38 _x42
theorem c636 (_x5 : p false 0 5) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 2 4 3 6 5 (by decide) _x5 _x2 _x13 _x16 _x18 _x21
theorem c637 (_x26 : p true 0 5) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 2 4 3 6 5 (by decide) _x26 _x23 _x34 _x37 _x39 _x42
theorem c638 (_x6 : p false 0 6) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 2 4 5 3 6 (by decide) _x6 _x2 _x13 _x19 _x17 _x18
theorem c639 (_x27 : p true 0 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x38 : p true 3 5) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 2 4 5 3 6 (by decide) _x27 _x23 _x34 _x40 _x38 _x39
theorem c640 (_x3 : p false 0 3) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 2 4 5 6 3 (by decide) _x3 _x2 _x13 _x19 _x21 _x18
theorem c641 (_x24 : p true 0 3) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x42 : p true 5 6) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 2 4 5 6 3 (by decide) _x24 _x23 _x34 _x40 _x42 _x39
theorem c642 (_x5 : p false 0 5) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x18 : p false 3 6) (_x17 : p false 3 5) : False := by
  exact h.cycle false 0 2 4 6 3 5 (by decide) _x5 _x2 _x13 _x20 _x18 _x17
theorem c643 (_x26 : p true 0 5) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x38 : p true 3 5) : False := by
  exact h.cycle true 0 2 4 6 3 5 (by decide) _x26 _x23 _x34 _x41 _x39 _x38
theorem c644 (_x3 : p false 0 3) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x17 : p false 3 5) : False := by
  exact h.cycle false 0 2 4 6 5 3 (by decide) _x3 _x2 _x13 _x20 _x21 _x17
theorem c645 (_x24 : p true 0 3) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x38 : p true 3 5) : False := by
  exact h.cycle true 0 2 4 6 5 3 (by decide) _x24 _x23 _x34 _x41 _x42 _x38
theorem c646 (_x6 : p false 0 6) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x16 : p false 3 4) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 2 5 3 4 6 (by decide) _x6 _x2 _x14 _x17 _x16 _x20
theorem c647 (_x27 : p true 0 6) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 2 5 3 4 6 (by decide) _x27 _x23 _x35 _x38 _x37 _x41
theorem c648 (_x4 : p false 0 4) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 2 5 3 6 4 (by decide) _x4 _x2 _x14 _x17 _x18 _x20
theorem c649 (_x25 : p true 0 4) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 2 5 3 6 4 (by decide) _x25 _x23 _x35 _x38 _x39 _x41
theorem c650 (_x6 : p false 0 6) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x16 : p false 3 4) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 2 5 4 3 6 (by decide) _x6 _x2 _x14 _x19 _x16 _x18
theorem c651 (_x27 : p true 0 6) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x37 : p true 3 4) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 2 5 4 3 6 (by decide) _x27 _x23 _x35 _x40 _x37 _x39
theorem c652 (_x3 : p false 0 3) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 2 5 4 6 3 (by decide) _x3 _x2 _x14 _x19 _x20 _x18
theorem c653 (_x24 : p true 0 3) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 2 5 4 6 3 (by decide) _x24 _x23 _x35 _x40 _x41 _x39
theorem c654 (_x4 : p false 0 4) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x16 : p false 3 4) : False := by
  exact h.cycle false 0 2 5 6 3 4 (by decide) _x4 _x2 _x14 _x21 _x18 _x16
theorem c655 (_x25 : p true 0 4) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x42 : p true 5 6) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  exact h.cycle true 0 2 5 6 3 4 (by decide) _x25 _x23 _x35 _x42 _x39 _x37
theorem c656 (_x3 : p false 0 3) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x20 : p false 4 6) (_x16 : p false 3 4) : False := by
  exact h.cycle false 0 2 5 6 4 3 (by decide) _x3 _x2 _x14 _x21 _x20 _x16
theorem c657 (_x24 : p true 0 3) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x37 : p true 3 4) : False := by
  exact h.cycle true 0 2 5 6 4 3 (by decide) _x24 _x23 _x35 _x42 _x41 _x37
theorem c658 (_x5 : p false 0 5) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x16 : p false 3 4) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 2 6 3 4 5 (by decide) _x5 _x2 _x15 _x18 _x16 _x19
theorem c659 (_x26 : p true 0 5) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 2 6 3 4 5 (by decide) _x26 _x23 _x36 _x39 _x37 _x40
theorem c660 (_x4 : p false 0 4) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 2 6 3 5 4 (by decide) _x4 _x2 _x15 _x18 _x17 _x19
theorem c661 (_x25 : p true 0 4) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 2 6 3 5 4 (by decide) _x25 _x23 _x36 _x39 _x38 _x40
theorem c662 (_x5 : p false 0 5) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x16 : p false 3 4) (_x17 : p false 3 5) : False := by
  exact h.cycle false 0 2 6 4 3 5 (by decide) _x5 _x2 _x15 _x20 _x16 _x17
theorem c663 (_x26 : p true 0 5) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x38 : p true 3 5) : False := by
  exact h.cycle true 0 2 6 4 3 5 (by decide) _x26 _x23 _x36 _x41 _x37 _x38
theorem c664 (_x3 : p false 0 3) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x17 : p false 3 5) : False := by
  exact h.cycle false 0 2 6 4 5 3 (by decide) _x3 _x2 _x15 _x20 _x19 _x17
theorem c665 (_x24 : p true 0 3) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x38 : p true 3 5) : False := by
  exact h.cycle true 0 2 6 4 5 3 (by decide) _x24 _x23 _x36 _x41 _x40 _x38
theorem c666 (_x4 : p false 0 4) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x16 : p false 3 4) : False := by
  exact h.cycle false 0 2 6 5 3 4 (by decide) _x4 _x2 _x15 _x21 _x17 _x16
theorem c667 (_x25 : p true 0 4) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x37 : p true 3 4) : False := by
  exact h.cycle true 0 2 6 5 3 4 (by decide) _x25 _x23 _x36 _x42 _x38 _x37
theorem c668 (_x3 : p false 0 3) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x16 : p false 3 4) : False := by
  exact h.cycle false 0 2 6 5 4 3 (by decide) _x3 _x2 _x15 _x21 _x19 _x16
theorem c669 (_x24 : p true 0 3) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x37 : p true 3 4) : False := by
  exact h.cycle true 0 2 6 5 4 3 (by decide) _x24 _x23 _x36 _x42 _x40 _x37
theorem c670 (_x6 : p false 0 6) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x19 : p false 4 5) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 3 2 4 5 6 (by decide) _x6 _x3 _x12 _x13 _x19 _x21
theorem c671 (_x27 : p true 0 6) (_x24 : p true 0 3) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 3 2 4 5 6 (by decide) _x27 _x24 _x33 _x34 _x40 _x42
theorem c672 (_x5 : p false 0 5) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 3 2 4 6 5 (by decide) _x5 _x3 _x12 _x13 _x20 _x21
theorem c673 (_x26 : p true 0 5) (_x24 : p true 0 3) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 3 2 4 6 5 (by decide) _x26 _x24 _x33 _x34 _x41 _x42
theorem c674 (_x6 : p false 0 6) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 3 2 5 4 6 (by decide) _x6 _x3 _x12 _x14 _x19 _x20
theorem c675 (_x27 : p true 0 6) (_x24 : p true 0 3) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 3 2 5 4 6 (by decide) _x27 _x24 _x33 _x35 _x40 _x41
theorem c676 (_x4 : p false 0 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 3 2 5 6 4 (by decide) _x4 _x3 _x12 _x14 _x21 _x20
theorem c677 (_x25 : p true 0 4) (_x24 : p true 0 3) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x42 : p true 5 6) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 3 2 5 6 4 (by decide) _x25 _x24 _x33 _x35 _x42 _x41
theorem c678 (_x5 : p false 0 5) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 3 2 6 4 5 (by decide) _x5 _x3 _x12 _x15 _x20 _x19
theorem c679 (_x26 : p true 0 5) (_x24 : p true 0 3) (_x33 : p true 2 3) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 3 2 6 4 5 (by decide) _x26 _x24 _x33 _x36 _x41 _x40
theorem c680 (_x4 : p false 0 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 3 2 6 5 4 (by decide) _x4 _x3 _x12 _x15 _x21 _x19
theorem c681 (_x25 : p true 0 4) (_x24 : p true 0 3) (_x33 : p true 2 3) (_x36 : p true 2 6) (_x42 : p true 5 6) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 3 2 6 5 4 (by decide) _x25 _x24 _x33 _x36 _x42 _x40
theorem c682 (_x6 : p false 0 6) (_x3 : p false 0 3) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 3 4 2 5 6 (by decide) _x6 _x3 _x16 _x13 _x14 _x21
theorem c683 (_x27 : p true 0 6) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 3 4 2 5 6 (by decide) _x27 _x24 _x37 _x34 _x35 _x42
theorem c684 (_x5 : p false 0 5) (_x3 : p false 0 3) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x15 : p false 2 6) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 3 4 2 6 5 (by decide) _x5 _x3 _x16 _x13 _x15 _x21
theorem c685 (_x26 : p true 0 5) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 3 4 2 6 5 (by decide) _x26 _x24 _x37 _x34 _x36 _x42
theorem c686 (_x6 : p false 0 6) (_x3 : p false 0 3) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x15 : p false 2 6) : False := by
  exact h.cycle false 0 3 4 5 2 6 (by decide) _x6 _x3 _x16 _x19 _x14 _x15
theorem c687 (_x27 : p true 0 6) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x35 : p true 2 5) (_x36 : p true 2 6) : False := by
  exact h.cycle true 0 3 4 5 2 6 (by decide) _x27 _x24 _x37 _x40 _x35 _x36
theorem c688 (_x5 : p false 0 5) (_x3 : p false 0 3) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x15 : p false 2 6) (_x14 : p false 2 5) : False := by
  exact h.cycle false 0 3 4 6 2 5 (by decide) _x5 _x3 _x16 _x20 _x15 _x14
theorem c689 (_x26 : p true 0 5) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  exact h.cycle true 0 3 4 6 2 5 (by decide) _x26 _x24 _x37 _x41 _x36 _x35
theorem c690 (_x6 : p false 0 6) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 3 5 2 4 6 (by decide) _x6 _x3 _x17 _x14 _x13 _x20
theorem c691 (_x27 : p true 0 6) (_x24 : p true 0 3) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 3 5 2 4 6 (by decide) _x27 _x24 _x38 _x35 _x34 _x41
theorem c692 (_x4 : p false 0 4) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 3 5 2 6 4 (by decide) _x4 _x3 _x17 _x14 _x15 _x20
theorem c693 (_x25 : p true 0 4) (_x24 : p true 0 3) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 3 5 2 6 4 (by decide) _x25 _x24 _x38 _x35 _x36 _x41
theorem c694 (_x6 : p false 0 6) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x13 : p false 2 4) (_x15 : p false 2 6) : False := by
  exact h.cycle false 0 3 5 4 2 6 (by decide) _x6 _x3 _x17 _x19 _x13 _x15
theorem c695 (_x27 : p true 0 6) (_x24 : p true 0 3) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x36 : p true 2 6) : False := by
  exact h.cycle true 0 3 5 4 2 6 (by decide) _x27 _x24 _x38 _x40 _x34 _x36
theorem c696 (_x4 : p false 0 4) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x13 : p false 2 4) : False := by
  exact h.cycle false 0 3 5 6 2 4 (by decide) _x4 _x3 _x17 _x21 _x15 _x13
theorem c697 (_x25 : p true 0 4) (_x24 : p true 0 3) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x34 : p true 2 4) : False := by
  exact h.cycle true 0 3 5 6 2 4 (by decide) _x25 _x24 _x38 _x42 _x36 _x34
theorem c698 (_x5 : p false 0 5) (_x3 : p false 0 3) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 3 6 2 4 5 (by decide) _x5 _x3 _x18 _x15 _x13 _x19
theorem c699 (_x26 : p true 0 5) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 3 6 2 4 5 (by decide) _x26 _x24 _x39 _x36 _x34 _x40
theorem c700 (_x4 : p false 0 4) (_x3 : p false 0 3) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 3 6 2 5 4 (by decide) _x4 _x3 _x18 _x15 _x14 _x19
theorem c701 (_x25 : p true 0 4) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 3 6 2 5 4 (by decide) _x25 _x24 _x39 _x36 _x35 _x40
theorem c702 (_x5 : p false 0 5) (_x3 : p false 0 3) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x14 : p false 2 5) : False := by
  exact h.cycle false 0 3 6 4 2 5 (by decide) _x5 _x3 _x18 _x20 _x13 _x14
theorem c703 (_x26 : p true 0 5) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x34 : p true 2 4) (_x35 : p true 2 5) : False := by
  exact h.cycle true 0 3 6 4 2 5 (by decide) _x26 _x24 _x39 _x41 _x34 _x35
theorem c704 (_x4 : p false 0 4) (_x3 : p false 0 3) (_x18 : p false 3 6) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x13 : p false 2 4) : False := by
  exact h.cycle false 0 3 6 5 2 4 (by decide) _x4 _x3 _x18 _x21 _x14 _x13
theorem c705 (_x25 : p true 0 4) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x34 : p true 2 4) : False := by
  exact h.cycle true 0 3 6 5 2 4 (by decide) _x25 _x24 _x39 _x42 _x35 _x34
theorem c706 (_x6 : p false 0 6) (_x4 : p false 0 4) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 4 2 3 5 6 (by decide) _x6 _x4 _x13 _x12 _x17 _x21
theorem c707 (_x27 : p true 0 6) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 4 2 3 5 6 (by decide) _x27 _x25 _x34 _x33 _x38 _x42
theorem c708 (_x5 : p false 0 5) (_x4 : p false 0 4) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x18 : p false 3 6) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 4 2 3 6 5 (by decide) _x5 _x4 _x13 _x12 _x18 _x21
theorem c709 (_x26 : p true 0 5) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 4 2 3 6 5 (by decide) _x26 _x25 _x34 _x33 _x39 _x42
theorem c710 (_x6 : p false 0 6) (_x4 : p false 0 4) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 4 2 5 3 6 (by decide) _x6 _x4 _x13 _x14 _x17 _x18
theorem c711 (_x27 : p true 0 6) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 4 2 5 3 6 (by decide) _x27 _x25 _x34 _x35 _x38 _x39
theorem c712 (_x5 : p false 0 5) (_x4 : p false 0 4) (_x13 : p false 2 4) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x17 : p false 3 5) : False := by
  exact h.cycle false 0 4 2 6 3 5 (by decide) _x5 _x4 _x13 _x15 _x18 _x17
theorem c713 (_x26 : p true 0 5) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x38 : p true 3 5) : False := by
  exact h.cycle true 0 4 2 6 3 5 (by decide) _x26 _x25 _x34 _x36 _x39 _x38
theorem c714 (_x6 : p false 0 6) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 4 3 2 5 6 (by decide) _x6 _x4 _x16 _x12 _x14 _x21
theorem c715 (_x27 : p true 0 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 4 3 2 5 6 (by decide) _x27 _x25 _x37 _x33 _x35 _x42
theorem c716 (_x5 : p false 0 5) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x15 : p false 2 6) (_x21 : p false 5 6) : False := by
  exact h.cycle false 0 4 3 2 6 5 (by decide) _x5 _x4 _x16 _x12 _x15 _x21
theorem c717 (_x26 : p true 0 5) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x36 : p true 2 6) (_x42 : p true 5 6) : False := by
  exact h.cycle true 0 4 3 2 6 5 (by decide) _x26 _x25 _x37 _x33 _x36 _x42
theorem c718 (_x6 : p false 0 6) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x15 : p false 2 6) : False := by
  exact h.cycle false 0 4 3 5 2 6 (by decide) _x6 _x4 _x16 _x17 _x14 _x15
theorem c719 (_x27 : p true 0 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x36 : p true 2 6) : False := by
  exact h.cycle true 0 4 3 5 2 6 (by decide) _x27 _x25 _x37 _x38 _x35 _x36
theorem c720 (_x5 : p false 0 5) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x14 : p false 2 5) : False := by
  exact h.cycle false 0 4 3 6 2 5 (by decide) _x5 _x4 _x16 _x18 _x15 _x14
theorem c721 (_x26 : p true 0 5) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  exact h.cycle true 0 4 3 6 2 5 (by decide) _x26 _x25 _x37 _x39 _x36 _x35
theorem c722 (_x6 : p false 0 6) (_x4 : p false 0 4) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 4 5 2 3 6 (by decide) _x6 _x4 _x19 _x14 _x12 _x18
theorem c723 (_x27 : p true 0 6) (_x25 : p true 0 4) (_x40 : p true 4 5) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 4 5 2 3 6 (by decide) _x27 _x25 _x40 _x35 _x33 _x39
theorem c724 (_x6 : p false 0 6) (_x4 : p false 0 4) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x15 : p false 2 6) : False := by
  exact h.cycle false 0 4 5 3 2 6 (by decide) _x6 _x4 _x19 _x17 _x12 _x15
theorem c725 (_x27 : p true 0 6) (_x25 : p true 0 4) (_x40 : p true 4 5) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x36 : p true 2 6) : False := by
  exact h.cycle true 0 4 5 3 2 6 (by decide) _x27 _x25 _x40 _x38 _x33 _x36
theorem c726 (_x5 : p false 0 5) (_x4 : p false 0 4) (_x20 : p false 4 6) (_x15 : p false 2 6) (_x12 : p false 2 3) (_x17 : p false 3 5) : False := by
  exact h.cycle false 0 4 6 2 3 5 (by decide) _x5 _x4 _x20 _x15 _x12 _x17
theorem c727 (_x26 : p true 0 5) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x33 : p true 2 3) (_x38 : p true 3 5) : False := by
  exact h.cycle true 0 4 6 2 3 5 (by decide) _x26 _x25 _x41 _x36 _x33 _x38
theorem c728 (_x5 : p false 0 5) (_x4 : p false 0 4) (_x20 : p false 4 6) (_x18 : p false 3 6) (_x12 : p false 2 3) (_x14 : p false 2 5) : False := by
  exact h.cycle false 0 4 6 3 2 5 (by decide) _x5 _x4 _x20 _x18 _x12 _x14
theorem c729 (_x26 : p true 0 5) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x35 : p true 2 5) : False := by
  exact h.cycle true 0 4 6 3 2 5 (by decide) _x26 _x25 _x41 _x39 _x33 _x35
theorem c730 (_x6 : p false 0 6) (_x5 : p false 0 5) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x16 : p false 3 4) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 5 2 3 4 6 (by decide) _x6 _x5 _x14 _x12 _x16 _x20
theorem c731 (_x27 : p true 0 6) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x37 : p true 3 4) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 5 2 3 4 6 (by decide) _x27 _x26 _x35 _x33 _x37 _x41
theorem c732 (_x6 : p false 0 6) (_x5 : p false 0 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 5 2 4 3 6 (by decide) _x6 _x5 _x14 _x13 _x16 _x18
theorem c733 (_x27 : p true 0 6) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 5 2 4 3 6 (by decide) _x27 _x26 _x35 _x34 _x37 _x39
theorem c734 (_x6 : p false 0 6) (_x5 : p false 0 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 5 3 2 4 6 (by decide) _x6 _x5 _x17 _x12 _x13 _x20
theorem c735 (_x27 : p true 0 6) (_x26 : p true 0 5) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 5 3 2 4 6 (by decide) _x27 _x26 _x38 _x33 _x34 _x41
theorem c736 (_x6 : p false 0 6) (_x5 : p false 0 5) (_x17 : p false 3 5) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x15 : p false 2 6) : False := by
  exact h.cycle false 0 5 3 4 2 6 (by decide) _x6 _x5 _x17 _x16 _x13 _x15
theorem c737 (_x27 : p true 0 6) (_x26 : p true 0 5) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x34 : p true 2 4) (_x36 : p true 2 6) : False := by
  exact h.cycle true 0 5 3 4 2 6 (by decide) _x27 _x26 _x38 _x37 _x34 _x36
theorem c738 (_x6 : p false 0 6) (_x5 : p false 0 5) (_x19 : p false 4 5) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 5 4 2 3 6 (by decide) _x6 _x5 _x19 _x13 _x12 _x18
theorem c739 (_x27 : p true 0 6) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 5 4 2 3 6 (by decide) _x27 _x26 _x40 _x34 _x33 _x39
theorem c740 (_x6 : p false 0 6) (_x5 : p false 0 5) (_x19 : p false 4 5) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x15 : p false 2 6) : False := by
  exact h.cycle false 0 5 4 3 2 6 (by decide) _x6 _x5 _x19 _x16 _x12 _x15
theorem c741 (_x27 : p true 0 6) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x36 : p true 2 6) : False := by
  exact h.cycle true 0 5 4 3 2 6 (by decide) _x27 _x26 _x40 _x37 _x33 _x36
theorem c742 (_x11 : p false 1 6) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x21 : p false 5 6) : False := by
  exact h.cycle false 1 2 3 4 5 6 (by decide) _x11 _x7 _x12 _x16 _x19 _x21
theorem c743 (_x32 : p true 1 6) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  exact h.cycle true 1 2 3 4 5 6 (by decide) _x32 _x28 _x33 _x37 _x40 _x42
theorem c744 (_x10 : p false 1 5) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x21 : p false 5 6) : False := by
  exact h.cycle false 1 2 3 4 6 5 (by decide) _x10 _x7 _x12 _x16 _x20 _x21
theorem c745 (_x31 : p true 1 5) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  exact h.cycle true 1 2 3 4 6 5 (by decide) _x31 _x28 _x33 _x37 _x41 _x42
theorem c746 (_x11 : p false 1 6) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  exact h.cycle false 1 2 3 5 4 6 (by decide) _x11 _x7 _x12 _x17 _x19 _x20
theorem c747 (_x32 : p true 1 6) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  exact h.cycle true 1 2 3 5 4 6 (by decide) _x32 _x28 _x33 _x38 _x40 _x41
theorem c748 (_x9 : p false 1 4) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x21 : p false 5 6) (_x20 : p false 4 6) : False := by
  exact h.cycle false 1 2 3 5 6 4 (by decide) _x9 _x7 _x12 _x17 _x21 _x20
theorem c749 (_x30 : p true 1 4) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x41 : p true 4 6) : False := by
  exact h.cycle true 1 2 3 5 6 4 (by decide) _x30 _x28 _x33 _x38 _x42 _x41
theorem c750 (_x10 : p false 1 5) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x19 : p false 4 5) : False := by
  exact h.cycle false 1 2 3 6 4 5 (by decide) _x10 _x7 _x12 _x18 _x20 _x19
theorem c751 (_x31 : p true 1 5) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x40 : p true 4 5) : False := by
  exact h.cycle true 1 2 3 6 4 5 (by decide) _x31 _x28 _x33 _x39 _x41 _x40
theorem c752 (_x9 : p false 1 4) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x18 : p false 3 6) (_x21 : p false 5 6) (_x19 : p false 4 5) : False := by
  exact h.cycle false 1 2 3 6 5 4 (by decide) _x9 _x7 _x12 _x18 _x21 _x19
theorem c753 (_x30 : p true 1 4) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x40 : p true 4 5) : False := by
  exact h.cycle true 1 2 3 6 5 4 (by decide) _x30 _x28 _x33 _x39 _x42 _x40
theorem c754 (_x11 : p false 1 6) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x17 : p false 3 5) (_x21 : p false 5 6) : False := by
  exact h.cycle false 1 2 4 3 5 6 (by decide) _x11 _x7 _x13 _x16 _x17 _x21
theorem c755 (_x32 : p true 1 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x42 : p true 5 6) : False := by
  exact h.cycle true 1 2 4 3 5 6 (by decide) _x32 _x28 _x34 _x37 _x38 _x42
theorem c756 (_x10 : p false 1 5) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x21 : p false 5 6) : False := by
  exact h.cycle false 1 2 4 3 6 5 (by decide) _x10 _x7 _x13 _x16 _x18 _x21
theorem c757 (_x31 : p true 1 5) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x42 : p true 5 6) : False := by
  exact h.cycle true 1 2 4 3 6 5 (by decide) _x31 _x28 _x34 _x37 _x39 _x42
theorem c758 (_x11 : p false 1 6) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x18 : p false 3 6) : False := by
  exact h.cycle false 1 2 4 5 3 6 (by decide) _x11 _x7 _x13 _x19 _x17 _x18
theorem c759 (_x32 : p true 1 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x38 : p true 3 5) (_x39 : p true 3 6) : False := by
  exact h.cycle true 1 2 4 5 3 6 (by decide) _x32 _x28 _x34 _x40 _x38 _x39
theorem c760 (_x8 : p false 1 3) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x18 : p false 3 6) : False := by
  exact h.cycle false 1 2 4 5 6 3 (by decide) _x8 _x7 _x13 _x19 _x21 _x18
theorem c761 (_x29 : p true 1 3) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x42 : p true 5 6) (_x39 : p true 3 6) : False := by
  exact h.cycle true 1 2 4 5 6 3 (by decide) _x29 _x28 _x34 _x40 _x42 _x39
theorem c762 (_x10 : p false 1 5) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x18 : p false 3 6) (_x17 : p false 3 5) : False := by
  exact h.cycle false 1 2 4 6 3 5 (by decide) _x10 _x7 _x13 _x20 _x18 _x17
theorem c763 (_x31 : p true 1 5) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x38 : p true 3 5) : False := by
  exact h.cycle true 1 2 4 6 3 5 (by decide) _x31 _x28 _x34 _x41 _x39 _x38
theorem c764 (_x8 : p false 1 3) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x17 : p false 3 5) : False := by
  exact h.cycle false 1 2 4 6 5 3 (by decide) _x8 _x7 _x13 _x20 _x21 _x17
theorem c765 (_x29 : p true 1 3) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x38 : p true 3 5) : False := by
  exact h.cycle true 1 2 4 6 5 3 (by decide) _x29 _x28 _x34 _x41 _x42 _x38
theorem c766 (_x11 : p false 1 6) (_x7 : p false 1 2) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x16 : p false 3 4) (_x20 : p false 4 6) : False := by
  exact h.cycle false 1 2 5 3 4 6 (by decide) _x11 _x7 _x14 _x17 _x16 _x20
theorem c767 (_x32 : p true 1 6) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x41 : p true 4 6) : False := by
  exact h.cycle true 1 2 5 3 4 6 (by decide) _x32 _x28 _x35 _x38 _x37 _x41
theorem c768 (_x9 : p false 1 4) (_x7 : p false 1 2) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x20 : p false 4 6) : False := by
  exact h.cycle false 1 2 5 3 6 4 (by decide) _x9 _x7 _x14 _x17 _x18 _x20
theorem c769 (_x30 : p true 1 4) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x41 : p true 4 6) : False := by
  exact h.cycle true 1 2 5 3 6 4 (by decide) _x30 _x28 _x35 _x38 _x39 _x41
theorem c770 (_x11 : p false 1 6) (_x7 : p false 1 2) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x16 : p false 3 4) (_x18 : p false 3 6) : False := by
  exact h.cycle false 1 2 5 4 3 6 (by decide) _x11 _x7 _x14 _x19 _x16 _x18
theorem c771 (_x32 : p true 1 6) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x37 : p true 3 4) (_x39 : p true 3 6) : False := by
  exact h.cycle true 1 2 5 4 3 6 (by decide) _x32 _x28 _x35 _x40 _x37 _x39
theorem c772 (_x8 : p false 1 3) (_x7 : p false 1 2) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x18 : p false 3 6) : False := by
  exact h.cycle false 1 2 5 4 6 3 (by decide) _x8 _x7 _x14 _x19 _x20 _x18
theorem c773 (_x29 : p true 1 3) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x39 : p true 3 6) : False := by
  exact h.cycle true 1 2 5 4 6 3 (by decide) _x29 _x28 _x35 _x40 _x41 _x39
theorem c774 (_x9 : p false 1 4) (_x7 : p false 1 2) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x16 : p false 3 4) : False := by
  exact h.cycle false 1 2 5 6 3 4 (by decide) _x9 _x7 _x14 _x21 _x18 _x16
theorem c775 (_x30 : p true 1 4) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x42 : p true 5 6) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  exact h.cycle true 1 2 5 6 3 4 (by decide) _x30 _x28 _x35 _x42 _x39 _x37
theorem c776 (_x8 : p false 1 3) (_x7 : p false 1 2) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x20 : p false 4 6) (_x16 : p false 3 4) : False := by
  exact h.cycle false 1 2 5 6 4 3 (by decide) _x8 _x7 _x14 _x21 _x20 _x16
theorem c777 (_x29 : p true 1 3) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x37 : p true 3 4) : False := by
  exact h.cycle true 1 2 5 6 4 3 (by decide) _x29 _x28 _x35 _x42 _x41 _x37
theorem c778 (_x10 : p false 1 5) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x16 : p false 3 4) (_x19 : p false 4 5) : False := by
  exact h.cycle false 1 2 6 3 4 5 (by decide) _x10 _x7 _x15 _x18 _x16 _x19
theorem c779 (_x31 : p true 1 5) (_x28 : p true 1 2) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x40 : p true 4 5) : False := by
  exact h.cycle true 1 2 6 3 4 5 (by decide) _x31 _x28 _x36 _x39 _x37 _x40
theorem c780 (_x9 : p false 1 4) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x19 : p false 4 5) : False := by
  exact h.cycle false 1 2 6 3 5 4 (by decide) _x9 _x7 _x15 _x18 _x17 _x19
theorem c781 (_x30 : p true 1 4) (_x28 : p true 1 2) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x40 : p true 4 5) : False := by
  exact h.cycle true 1 2 6 3 5 4 (by decide) _x30 _x28 _x36 _x39 _x38 _x40
theorem c782 (_x10 : p false 1 5) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x16 : p false 3 4) (_x17 : p false 3 5) : False := by
  exact h.cycle false 1 2 6 4 3 5 (by decide) _x10 _x7 _x15 _x20 _x16 _x17
theorem c783 (_x31 : p true 1 5) (_x28 : p true 1 2) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x38 : p true 3 5) : False := by
  exact h.cycle true 1 2 6 4 3 5 (by decide) _x31 _x28 _x36 _x41 _x37 _x38
theorem c784 (_x8 : p false 1 3) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x17 : p false 3 5) : False := by
  exact h.cycle false 1 2 6 4 5 3 (by decide) _x8 _x7 _x15 _x20 _x19 _x17
theorem c785 (_x29 : p true 1 3) (_x28 : p true 1 2) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x38 : p true 3 5) : False := by
  exact h.cycle true 1 2 6 4 5 3 (by decide) _x29 _x28 _x36 _x41 _x40 _x38
theorem c786 (_x9 : p false 1 4) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x16 : p false 3 4) : False := by
  exact h.cycle false 1 2 6 5 3 4 (by decide) _x9 _x7 _x15 _x21 _x17 _x16
theorem c787 (_x30 : p true 1 4) (_x28 : p true 1 2) (_x36 : p true 2 6) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x37 : p true 3 4) : False := by
  exact h.cycle true 1 2 6 5 3 4 (by decide) _x30 _x28 _x36 _x42 _x38 _x37
theorem c788 (_x8 : p false 1 3) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x16 : p false 3 4) : False := by
  exact h.cycle false 1 2 6 5 4 3 (by decide) _x8 _x7 _x15 _x21 _x19 _x16
theorem c789 (_x29 : p true 1 3) (_x28 : p true 1 2) (_x36 : p true 2 6) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x37 : p true 3 4) : False := by
  exact h.cycle true 1 2 6 5 4 3 (by decide) _x29 _x28 _x36 _x42 _x40 _x37
theorem c790 (_x11 : p false 1 6) (_x8 : p false 1 3) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x19 : p false 4 5) (_x21 : p false 5 6) : False := by
  exact h.cycle false 1 3 2 4 5 6 (by decide) _x11 _x8 _x12 _x13 _x19 _x21
theorem c791 (_x32 : p true 1 6) (_x29 : p true 1 3) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x42 : p true 5 6) : False := by
  exact h.cycle true 1 3 2 4 5 6 (by decide) _x32 _x29 _x33 _x34 _x40 _x42
theorem c792 (_x10 : p false 1 5) (_x8 : p false 1 3) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x21 : p false 5 6) : False := by
  exact h.cycle false 1 3 2 4 6 5 (by decide) _x10 _x8 _x12 _x13 _x20 _x21
theorem c793 (_x31 : p true 1 5) (_x29 : p true 1 3) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  exact h.cycle true 1 3 2 4 6 5 (by decide) _x31 _x29 _x33 _x34 _x41 _x42
theorem c794 (_x11 : p false 1 6) (_x8 : p false 1 3) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  exact h.cycle false 1 3 2 5 4 6 (by decide) _x11 _x8 _x12 _x14 _x19 _x20
theorem c795 (_x32 : p true 1 6) (_x29 : p true 1 3) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x41 : p true 4 6) : False := by
  exact h.cycle true 1 3 2 5 4 6 (by decide) _x32 _x29 _x33 _x35 _x40 _x41
theorem c796 (_x9 : p false 1 4) (_x8 : p false 1 3) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x20 : p false 4 6) : False := by
  exact h.cycle false 1 3 2 5 6 4 (by decide) _x9 _x8 _x12 _x14 _x21 _x20
theorem c797 (_x30 : p true 1 4) (_x29 : p true 1 3) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x42 : p true 5 6) (_x41 : p true 4 6) : False := by
  exact h.cycle true 1 3 2 5 6 4 (by decide) _x30 _x29 _x33 _x35 _x42 _x41
theorem c798 (_x10 : p false 1 5) (_x8 : p false 1 3) (_x12 : p false 2 3) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x19 : p false 4 5) : False := by
  exact h.cycle false 1 3 2 6 4 5 (by decide) _x10 _x8 _x12 _x15 _x20 _x19
theorem c799 (_x31 : p true 1 5) (_x29 : p true 1 3) (_x33 : p true 2 3) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) : False := by
  exact h.cycle true 1 3 2 6 4 5 (by decide) _x31 _x29 _x33 _x36 _x41 _x40
theorem c800 (_x9 : p false 1 4) (_x8 : p false 1 3) (_x12 : p false 2 3) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x19 : p false 4 5) : False := by
  exact h.cycle false 1 3 2 6 5 4 (by decide) _x9 _x8 _x12 _x15 _x21 _x19
end A5.SevenCert
