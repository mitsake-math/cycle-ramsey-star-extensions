import A5SevenCircS03
namespace A5.SevenCirc
variable {p:P} (h:Bad p)
include h
theorem c610 (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x17 : ¬ p 3 5) (_x10 : ¬ p 1 5) (_x7 : ¬ p 1 2) (_x13 : ¬ p 2 4) : False := by
  exact (h.ban6 0 3 5 1 2 4 (by decide)).2 _x4 _x3 _x17 _x10 _x7 _x13
theorem c614 (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x9 : ¬ p 1 4) (_x7 : ¬ p 1 2) (_x12 : ¬ p 2 3) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban6 0 4 1 2 3 5 (by decide)).2 _x5 _x4 _x9 _x7 _x12 _x17
theorem c616 (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x9 : ¬ p 1 4) (_x8 : ¬ p 1 3) (_x12 : ¬ p 2 3) (_x14 : ¬ p 2 5) : False := by
  exact (h.ban6 0 4 1 3 2 5 (by decide)).2 _x5 _x4 _x9 _x8 _x12 _x14
theorem c617 (_x5 : p 0 5) (_x4 : p 0 4) (_x13 : p 2 4) (_x7 : p 1 2) (_x8 : p 1 3) (_x17 : p 3 5) : False := by
  exact (h.ban6 0 4 2 1 3 5 (by decide)).1 _x5 _x4 _x13 _x7 _x8 _x17
theorem c618 (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x13 : ¬ p 2 4) (_x7 : ¬ p 1 2) (_x8 : ¬ p 1 3) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban6 0 4 2 1 3 5 (by decide)).2 _x5 _x4 _x13 _x7 _x8 _x17
theorem c619 (_x5 : p 0 5) (_x4 : p 0 4) (_x13 : p 2 4) (_x12 : p 2 3) (_x8 : p 1 3) (_x10 : p 1 5) : False := by
  exact (h.ban6 0 4 2 3 1 5 (by decide)).1 _x5 _x4 _x13 _x12 _x8 _x10
theorem c622 (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x16 : ¬ p 3 4) (_x8 : ¬ p 1 3) (_x7 : ¬ p 1 2) (_x14 : ¬ p 2 5) : False := by
  exact (h.ban6 0 4 3 1 2 5 (by decide)).2 _x5 _x4 _x16 _x8 _x7 _x14
theorem c623 (_x5 : p 0 5) (_x4 : p 0 4) (_x16 : p 3 4) (_x12 : p 2 3) (_x7 : p 1 2) (_x10 : p 1 5) : False := by
  exact (h.ban6 0 4 3 2 1 5 (by decide)).1 _x5 _x4 _x16 _x12 _x7 _x10
theorem c625 (_x6 : p 0 6) (_x1 : p 0 1) (_x7 : p 1 2) (_x12 : p 2 3) (_x16 : p 3 4) (_x20 : p 4 6) : False := by
  exact (h.ban6 0 1 2 3 4 6 (by decide)).1 _x6 _x1 _x7 _x12 _x16 _x20
theorem c626 (_x6 : ¬ p 0 6) (_x1 : ¬ p 0 1) (_x7 : ¬ p 1 2) (_x12 : ¬ p 2 3) (_x16 : ¬ p 3 4) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban6 0 1 2 3 4 6 (by decide)).2 _x6 _x1 _x7 _x12 _x16 _x20
theorem c627 (_x4 : p 0 4) (_x1 : p 0 1) (_x7 : p 1 2) (_x12 : p 2 3) (_x18 : p 3 6) (_x20 : p 4 6) : False := by
  exact (h.ban6 0 1 2 3 6 4 (by decide)).1 _x4 _x1 _x7 _x12 _x18 _x20
theorem c629 (_x6 : p 0 6) (_x1 : p 0 1) (_x7 : p 1 2) (_x13 : p 2 4) (_x16 : p 3 4) (_x18 : p 3 6) : False := by
  exact (h.ban6 0 1 2 4 3 6 (by decide)).1 _x6 _x1 _x7 _x13 _x16 _x18
theorem c630 (_x6 : ¬ p 0 6) (_x1 : ¬ p 0 1) (_x7 : ¬ p 1 2) (_x13 : ¬ p 2 4) (_x16 : ¬ p 3 4) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban6 0 1 2 4 3 6 (by decide)).2 _x6 _x1 _x7 _x13 _x16 _x18
theorem c631 (_x3 : p 0 3) (_x1 : p 0 1) (_x7 : p 1 2) (_x13 : p 2 4) (_x20 : p 4 6) (_x18 : p 3 6) : False := by
  exact (h.ban6 0 1 2 4 6 3 (by decide)).1 _x3 _x1 _x7 _x13 _x20 _x18
theorem c632 (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x7 : ¬ p 1 2) (_x13 : ¬ p 2 4) (_x20 : ¬ p 4 6) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban6 0 1 2 4 6 3 (by decide)).2 _x3 _x1 _x7 _x13 _x20 _x18
theorem c634 (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x7 : ¬ p 1 2) (_x15 : ¬ p 2 6) (_x18 : ¬ p 3 6) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban6 0 1 2 6 3 4 (by decide)).2 _x4 _x1 _x7 _x15 _x18 _x16
theorem c636 (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x7 : ¬ p 1 2) (_x15 : ¬ p 2 6) (_x20 : ¬ p 4 6) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban6 0 1 2 6 4 3 (by decide)).2 _x3 _x1 _x7 _x15 _x20 _x16
theorem c637 (_x6 : p 0 6) (_x1 : p 0 1) (_x8 : p 1 3) (_x12 : p 2 3) (_x13 : p 2 4) (_x20 : p 4 6) : False := by
  exact (h.ban6 0 1 3 2 4 6 (by decide)).1 _x6 _x1 _x8 _x12 _x13 _x20
theorem c638 (_x6 : ¬ p 0 6) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 3) (_x12 : ¬ p 2 3) (_x13 : ¬ p 2 4) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban6 0 1 3 2 4 6 (by decide)).2 _x6 _x1 _x8 _x12 _x13 _x20
theorem c640 (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 3) (_x12 : ¬ p 2 3) (_x15 : ¬ p 2 6) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban6 0 1 3 2 6 4 (by decide)).2 _x4 _x1 _x8 _x12 _x15 _x20
theorem c641 (_x6 : p 0 6) (_x1 : p 0 1) (_x8 : p 1 3) (_x16 : p 3 4) (_x13 : p 2 4) (_x15 : p 2 6) : False := by
  exact (h.ban6 0 1 3 4 2 6 (by decide)).1 _x6 _x1 _x8 _x16 _x13 _x15
theorem c642 (_x6 : ¬ p 0 6) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 3) (_x16 : ¬ p 3 4) (_x13 : ¬ p 2 4) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban6 0 1 3 4 2 6 (by decide)).2 _x6 _x1 _x8 _x16 _x13 _x15
theorem c643 (_x2 : p 0 2) (_x1 : p 0 1) (_x8 : p 1 3) (_x16 : p 3 4) (_x20 : p 4 6) (_x15 : p 2 6) : False := by
  exact (h.ban6 0 1 3 4 6 2 (by decide)).1 _x2 _x1 _x8 _x16 _x20 _x15
theorem c644 (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 3) (_x16 : ¬ p 3 4) (_x20 : ¬ p 4 6) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban6 0 1 3 4 6 2 (by decide)).2 _x2 _x1 _x8 _x16 _x20 _x15
theorem c645 (_x4 : p 0 4) (_x1 : p 0 1) (_x8 : p 1 3) (_x18 : p 3 6) (_x15 : p 2 6) (_x13 : p 2 4) : False := by
  exact (h.ban6 0 1 3 6 2 4 (by decide)).1 _x4 _x1 _x8 _x18 _x15 _x13
theorem c646 (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 3) (_x18 : ¬ p 3 6) (_x15 : ¬ p 2 6) (_x13 : ¬ p 2 4) : False := by
  exact (h.ban6 0 1 3 6 2 4 (by decide)).2 _x4 _x1 _x8 _x18 _x15 _x13
theorem c647 (_x2 : p 0 2) (_x1 : p 0 1) (_x8 : p 1 3) (_x18 : p 3 6) (_x20 : p 4 6) (_x13 : p 2 4) : False := by
  exact (h.ban6 0 1 3 6 4 2 (by decide)).1 _x2 _x1 _x8 _x18 _x20 _x13
theorem c648 (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 3) (_x18 : ¬ p 3 6) (_x20 : ¬ p 4 6) (_x13 : ¬ p 2 4) : False := by
  exact (h.ban6 0 1 3 6 4 2 (by decide)).2 _x2 _x1 _x8 _x18 _x20 _x13
theorem c651 (_x3 : p 0 3) (_x1 : p 0 1) (_x9 : p 1 4) (_x13 : p 2 4) (_x15 : p 2 6) (_x18 : p 3 6) : False := by
  exact (h.ban6 0 1 4 2 6 3 (by decide)).1 _x3 _x1 _x9 _x13 _x15 _x18
theorem c652 (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x9 : ¬ p 1 4) (_x13 : ¬ p 2 4) (_x15 : ¬ p 2 6) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban6 0 1 4 2 6 3 (by decide)).2 _x3 _x1 _x9 _x13 _x15 _x18
theorem c653 (_x6 : p 0 6) (_x1 : p 0 1) (_x9 : p 1 4) (_x16 : p 3 4) (_x12 : p 2 3) (_x15 : p 2 6) : False := by
  exact (h.ban6 0 1 4 3 2 6 (by decide)).1 _x6 _x1 _x9 _x16 _x12 _x15
theorem c655 (_x2 : p 0 2) (_x1 : p 0 1) (_x9 : p 1 4) (_x16 : p 3 4) (_x18 : p 3 6) (_x15 : p 2 6) : False := by
  exact (h.ban6 0 1 4 3 6 2 (by decide)).1 _x2 _x1 _x9 _x16 _x18 _x15
theorem c658 (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x9 : ¬ p 1 4) (_x20 : ¬ p 4 6) (_x15 : ¬ p 2 6) (_x12 : ¬ p 2 3) : False := by
  exact (h.ban6 0 1 4 6 2 3 (by decide)).2 _x3 _x1 _x9 _x20 _x15 _x12
theorem c659 (_x2 : p 0 2) (_x1 : p 0 1) (_x9 : p 1 4) (_x20 : p 4 6) (_x18 : p 3 6) (_x12 : p 2 3) : False := by
  exact (h.ban6 0 1 4 6 3 2 (by decide)).1 _x2 _x1 _x9 _x20 _x18 _x12
theorem c660 (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x9 : ¬ p 1 4) (_x20 : ¬ p 4 6) (_x18 : ¬ p 3 6) (_x12 : ¬ p 2 3) : False := by
  exact (h.ban6 0 1 4 6 3 2 (by decide)).2 _x2 _x1 _x9 _x20 _x18 _x12
theorem c662 (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 6) (_x15 : ¬ p 2 6) (_x12 : ¬ p 2 3) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban6 0 1 6 2 3 4 (by decide)).2 _x4 _x1 _x11 _x15 _x12 _x16
theorem c663 (_x3 : p 0 3) (_x1 : p 0 1) (_x11 : p 1 6) (_x15 : p 2 6) (_x13 : p 2 4) (_x16 : p 3 4) : False := by
  exact (h.ban6 0 1 6 2 4 3 (by decide)).1 _x3 _x1 _x11 _x15 _x13 _x16
theorem c664 (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 6) (_x15 : ¬ p 2 6) (_x13 : ¬ p 2 4) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban6 0 1 6 2 4 3 (by decide)).2 _x3 _x1 _x11 _x15 _x13 _x16
theorem c667 (_x2 : p 0 2) (_x1 : p 0 1) (_x11 : p 1 6) (_x18 : p 3 6) (_x16 : p 3 4) (_x13 : p 2 4) : False := by
  exact (h.ban6 0 1 6 3 4 2 (by decide)).1 _x2 _x1 _x11 _x18 _x16 _x13
theorem c668 (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 6) (_x18 : ¬ p 3 6) (_x16 : ¬ p 3 4) (_x13 : ¬ p 2 4) : False := by
  exact (h.ban6 0 1 6 3 4 2 (by decide)).2 _x2 _x1 _x11 _x18 _x16 _x13
theorem c670 (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 6) (_x20 : ¬ p 4 6) (_x13 : ¬ p 2 4) (_x12 : ¬ p 2 3) : False := by
  exact (h.ban6 0 1 6 4 2 3 (by decide)).2 _x3 _x1 _x11 _x20 _x13 _x12
theorem c672 (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 6) (_x20 : ¬ p 4 6) (_x16 : ¬ p 3 4) (_x12 : ¬ p 2 3) : False := by
  exact (h.ban6 0 1 6 4 3 2 (by decide)).2 _x2 _x1 _x11 _x20 _x16 _x12
theorem c673 (_x6 : p 0 6) (_x2 : p 0 2) (_x7 : p 1 2) (_x8 : p 1 3) (_x16 : p 3 4) (_x20 : p 4 6) : False := by
  exact (h.ban6 0 2 1 3 4 6 (by decide)).1 _x6 _x2 _x7 _x8 _x16 _x20
theorem c674 (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x7 : ¬ p 1 2) (_x8 : ¬ p 1 3) (_x16 : ¬ p 3 4) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban6 0 2 1 3 4 6 (by decide)).2 _x6 _x2 _x7 _x8 _x16 _x20
theorem c678 (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x7 : ¬ p 1 2) (_x9 : ¬ p 1 4) (_x16 : ¬ p 3 4) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban6 0 2 1 4 3 6 (by decide)).2 _x6 _x2 _x7 _x9 _x16 _x18
theorem c679 (_x3 : p 0 3) (_x2 : p 0 2) (_x7 : p 1 2) (_x9 : p 1 4) (_x20 : p 4 6) (_x18 : p 3 6) : False := by
  exact (h.ban6 0 2 1 4 6 3 (by decide)).1 _x3 _x2 _x7 _x9 _x20 _x18
theorem c680 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x7 : ¬ p 1 2) (_x9 : ¬ p 1 4) (_x20 : ¬ p 4 6) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban6 0 2 1 4 6 3 (by decide)).2 _x3 _x2 _x7 _x9 _x20 _x18
theorem c681 (_x4 : p 0 4) (_x2 : p 0 2) (_x7 : p 1 2) (_x11 : p 1 6) (_x18 : p 3 6) (_x16 : p 3 4) : False := by
  exact (h.ban6 0 2 1 6 3 4 (by decide)).1 _x4 _x2 _x7 _x11 _x18 _x16
theorem c683 (_x3 : p 0 3) (_x2 : p 0 2) (_x7 : p 1 2) (_x11 : p 1 6) (_x20 : p 4 6) (_x16 : p 3 4) : False := by
  exact (h.ban6 0 2 1 6 4 3 (by decide)).1 _x3 _x2 _x7 _x11 _x20 _x16
theorem c686 (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x12 : ¬ p 2 3) (_x8 : ¬ p 1 3) (_x9 : ¬ p 1 4) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban6 0 2 3 1 4 6 (by decide)).2 _x6 _x2 _x12 _x8 _x9 _x20
theorem c687 (_x4 : p 0 4) (_x2 : p 0 2) (_x12 : p 2 3) (_x8 : p 1 3) (_x11 : p 1 6) (_x20 : p 4 6) : False := by
  exact (h.ban6 0 2 3 1 6 4 (by decide)).1 _x4 _x2 _x12 _x8 _x11 _x20
theorem c692 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x12 : ¬ p 2 3) (_x18 : ¬ p 3 6) (_x11 : ¬ p 1 6) (_x9 : ¬ p 1 4) : False := by
  exact (h.ban6 0 2 3 6 1 4 (by decide)).2 _x4 _x2 _x12 _x18 _x11 _x9
theorem c695 (_x3 : p 0 3) (_x2 : p 0 2) (_x13 : p 2 4) (_x9 : p 1 4) (_x11 : p 1 6) (_x18 : p 3 6) : False := by
  exact (h.ban6 0 2 4 1 6 3 (by decide)).1 _x3 _x2 _x13 _x9 _x11 _x18
theorem c696 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x13 : ¬ p 2 4) (_x9 : ¬ p 1 4) (_x11 : ¬ p 1 6) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban6 0 2 4 1 6 3 (by decide)).2 _x3 _x2 _x13 _x9 _x11 _x18
theorem c699 (_x3 : p 0 3) (_x2 : p 0 2) (_x13 : p 2 4) (_x20 : p 4 6) (_x11 : p 1 6) (_x8 : p 1 3) : False := by
  exact (h.ban6 0 2 4 6 1 3 (by decide)).1 _x3 _x2 _x13 _x20 _x11 _x8
theorem c702 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x15 : ¬ p 2 6) (_x11 : ¬ p 1 6) (_x8 : ¬ p 1 3) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban6 0 2 6 1 3 4 (by decide)).2 _x4 _x2 _x15 _x11 _x8 _x16
theorem c703 (_x3 : p 0 3) (_x2 : p 0 2) (_x15 : p 2 6) (_x11 : p 1 6) (_x9 : p 1 4) (_x16 : p 3 4) : False := by
  exact (h.ban6 0 2 6 1 4 3 (by decide)).1 _x3 _x2 _x15 _x11 _x9 _x16
theorem c708 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x15 : ¬ p 2 6) (_x20 : ¬ p 4 6) (_x9 : ¬ p 1 4) (_x8 : ¬ p 1 3) : False := by
  exact (h.ban6 0 2 6 4 1 3 (by decide)).2 _x3 _x2 _x15 _x20 _x9 _x8
theorem c709 (_x6 : p 0 6) (_x3 : p 0 3) (_x8 : p 1 3) (_x7 : p 1 2) (_x13 : p 2 4) (_x20 : p 4 6) : False := by
  exact (h.ban6 0 3 1 2 4 6 (by decide)).1 _x6 _x3 _x8 _x7 _x13 _x20
theorem c710 (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x8 : ¬ p 1 3) (_x7 : ¬ p 1 2) (_x13 : ¬ p 2 4) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban6 0 3 1 2 4 6 (by decide)).2 _x6 _x3 _x8 _x7 _x13 _x20
theorem c711 (_x4 : p 0 4) (_x3 : p 0 3) (_x8 : p 1 3) (_x7 : p 1 2) (_x15 : p 2 6) (_x20 : p 4 6) : False := by
  exact (h.ban6 0 3 1 2 6 4 (by decide)).1 _x4 _x3 _x8 _x7 _x15 _x20
theorem c712 (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x8 : ¬ p 1 3) (_x7 : ¬ p 1 2) (_x15 : ¬ p 2 6) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban6 0 3 1 2 6 4 (by decide)).2 _x4 _x3 _x8 _x7 _x15 _x20
theorem c713 (_x6 : p 0 6) (_x3 : p 0 3) (_x8 : p 1 3) (_x9 : p 1 4) (_x13 : p 2 4) (_x15 : p 2 6) : False := by
  exact (h.ban6 0 3 1 4 2 6 (by decide)).1 _x6 _x3 _x8 _x9 _x13 _x15
theorem c714 (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x8 : ¬ p 1 3) (_x9 : ¬ p 1 4) (_x13 : ¬ p 2 4) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban6 0 3 1 4 2 6 (by decide)).2 _x6 _x3 _x8 _x9 _x13 _x15
theorem c715 (_x4 : p 0 4) (_x3 : p 0 3) (_x8 : p 1 3) (_x11 : p 1 6) (_x15 : p 2 6) (_x13 : p 2 4) : False := by
  exact (h.ban6 0 3 1 6 2 4 (by decide)).1 _x4 _x3 _x8 _x11 _x15 _x13
theorem c717 (_x6 : p 0 6) (_x3 : p 0 3) (_x12 : p 2 3) (_x7 : p 1 2) (_x9 : p 1 4) (_x20 : p 4 6) : False := by
  exact (h.ban6 0 3 2 1 4 6 (by decide)).1 _x6 _x3 _x12 _x7 _x9 _x20
theorem c718 (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x12 : ¬ p 2 3) (_x7 : ¬ p 1 2) (_x9 : ¬ p 1 4) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban6 0 3 2 1 4 6 (by decide)).2 _x6 _x3 _x12 _x7 _x9 _x20
theorem c719 (_x4 : p 0 4) (_x3 : p 0 3) (_x12 : p 2 3) (_x7 : p 1 2) (_x11 : p 1 6) (_x20 : p 4 6) : False := by
  exact (h.ban6 0 3 2 1 6 4 (by decide)).1 _x4 _x3 _x12 _x7 _x11 _x20
theorem c724 (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x12 : ¬ p 2 3) (_x15 : ¬ p 2 6) (_x11 : ¬ p 1 6) (_x9 : ¬ p 1 4) : False := by
  exact (h.ban6 0 3 2 6 1 4 (by decide)).2 _x4 _x3 _x12 _x15 _x11 _x9
theorem c725 (_x6 : p 0 6) (_x3 : p 0 3) (_x16 : p 3 4) (_x9 : p 1 4) (_x7 : p 1 2) (_x15 : p 2 6) : False := by
  exact (h.ban6 0 3 4 1 2 6 (by decide)).1 _x6 _x3 _x16 _x9 _x7 _x15
theorem c726 (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x16 : ¬ p 3 4) (_x9 : ¬ p 1 4) (_x7 : ¬ p 1 2) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban6 0 3 4 1 2 6 (by decide)).2 _x6 _x3 _x16 _x9 _x7 _x15
theorem c729 (_x4 : p 0 4) (_x3 : p 0 3) (_x18 : p 3 6) (_x11 : p 1 6) (_x7 : p 1 2) (_x13 : p 2 4) : False := by
  exact (h.ban6 0 3 6 1 2 4 (by decide)).1 _x4 _x3 _x18 _x11 _x7 _x13
theorem c730 (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x18 : ¬ p 3 6) (_x11 : ¬ p 1 6) (_x7 : ¬ p 1 2) (_x13 : ¬ p 2 4) : False := by
  exact (h.ban6 0 3 6 1 2 4 (by decide)).2 _x4 _x3 _x18 _x11 _x7 _x13
theorem c731 (_x4 : p 0 4) (_x3 : p 0 3) (_x18 : p 3 6) (_x15 : p 2 6) (_x7 : p 1 2) (_x9 : p 1 4) : False := by
  exact (h.ban6 0 3 6 2 1 4 (by decide)).1 _x4 _x3 _x18 _x15 _x7 _x9
theorem c732 (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x18 : ¬ p 3 6) (_x15 : ¬ p 2 6) (_x7 : ¬ p 1 2) (_x9 : ¬ p 1 4) : False := by
  exact (h.ban6 0 3 6 2 1 4 (by decide)).2 _x4 _x3 _x18 _x15 _x7 _x9
theorem c735 (_x6 : p 0 6) (_x4 : p 0 4) (_x9 : p 1 4) (_x8 : p 1 3) (_x12 : p 2 3) (_x15 : p 2 6) : False := by
  exact (h.ban6 0 4 1 3 2 6 (by decide)).1 _x6 _x4 _x9 _x8 _x12 _x15
theorem c736 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x9 : ¬ p 1 4) (_x8 : ¬ p 1 3) (_x12 : ¬ p 2 3) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban6 0 4 1 3 2 6 (by decide)).2 _x6 _x4 _x9 _x8 _x12 _x15
theorem c737 (_x6 : p 0 6) (_x4 : p 0 4) (_x13 : p 2 4) (_x7 : p 1 2) (_x8 : p 1 3) (_x18 : p 3 6) : False := by
  exact (h.ban6 0 4 2 1 3 6 (by decide)).1 _x6 _x4 _x13 _x7 _x8 _x18
theorem c738 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x13 : ¬ p 2 4) (_x7 : ¬ p 1 2) (_x8 : ¬ p 1 3) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban6 0 4 2 1 3 6 (by decide)).2 _x6 _x4 _x13 _x7 _x8 _x18
theorem c740 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x13 : ¬ p 2 4) (_x12 : ¬ p 2 3) (_x8 : ¬ p 1 3) (_x11 : ¬ p 1 6) : False := by
  exact (h.ban6 0 4 2 3 1 6 (by decide)).2 _x6 _x4 _x13 _x12 _x8 _x11
theorem c741 (_x6 : p 0 6) (_x4 : p 0 4) (_x16 : p 3 4) (_x8 : p 1 3) (_x7 : p 1 2) (_x15 : p 2 6) : False := by
  exact (h.ban6 0 4 3 1 2 6 (by decide)).1 _x6 _x4 _x16 _x8 _x7 _x15
theorem c743 (_x6 : p 0 6) (_x4 : p 0 4) (_x16 : p 3 4) (_x12 : p 2 3) (_x7 : p 1 2) (_x11 : p 1 6) : False := by
  exact (h.ban6 0 4 3 2 1 6 (by decide)).1 _x6 _x4 _x16 _x12 _x7 _x11
theorem c745 (_x6 : p 0 6) (_x1 : p 0 1) (_x7 : p 1 2) (_x12 : p 2 3) (_x17 : p 3 5) (_x21 : p 5 6) : False := by
  exact (h.ban6 0 1 2 3 5 6 (by decide)).1 _x6 _x1 _x7 _x12 _x17 _x21
theorem c748 (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x7 : ¬ p 1 2) (_x12 : ¬ p 2 3) (_x18 : ¬ p 3 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 0 1 2 3 6 5 (by decide)).2 _x5 _x1 _x7 _x12 _x18 _x21
theorem c749 (_x6 : p 0 6) (_x1 : p 0 1) (_x7 : p 1 2) (_x14 : p 2 5) (_x17 : p 3 5) (_x18 : p 3 6) : False := by
  exact (h.ban6 0 1 2 5 3 6 (by decide)).1 _x6 _x1 _x7 _x14 _x17 _x18
theorem c750 (_x6 : ¬ p 0 6) (_x1 : ¬ p 0 1) (_x7 : ¬ p 1 2) (_x14 : ¬ p 2 5) (_x17 : ¬ p 3 5) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban6 0 1 2 5 3 6 (by decide)).2 _x6 _x1 _x7 _x14 _x17 _x18
theorem c751 (_x3 : p 0 3) (_x1 : p 0 1) (_x7 : p 1 2) (_x14 : p 2 5) (_x21 : p 5 6) (_x18 : p 3 6) : False := by
  exact (h.ban6 0 1 2 5 6 3 (by decide)).1 _x3 _x1 _x7 _x14 _x21 _x18
theorem c752 (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x7 : ¬ p 1 2) (_x14 : ¬ p 2 5) (_x21 : ¬ p 5 6) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban6 0 1 2 5 6 3 (by decide)).2 _x3 _x1 _x7 _x14 _x21 _x18
theorem c754 (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x7 : ¬ p 1 2) (_x15 : ¬ p 2 6) (_x18 : ¬ p 3 6) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban6 0 1 2 6 3 5 (by decide)).2 _x5 _x1 _x7 _x15 _x18 _x17
theorem c756 (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x7 : ¬ p 1 2) (_x15 : ¬ p 2 6) (_x21 : ¬ p 5 6) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban6 0 1 2 6 5 3 (by decide)).2 _x3 _x1 _x7 _x15 _x21 _x17
theorem c757 (_x6 : p 0 6) (_x1 : p 0 1) (_x8 : p 1 3) (_x12 : p 2 3) (_x14 : p 2 5) (_x21 : p 5 6) : False := by
  exact (h.ban6 0 1 3 2 5 6 (by decide)).1 _x6 _x1 _x8 _x12 _x14 _x21
theorem c758 (_x6 : ¬ p 0 6) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 3) (_x12 : ¬ p 2 3) (_x14 : ¬ p 2 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 0 1 3 2 5 6 (by decide)).2 _x6 _x1 _x8 _x12 _x14 _x21
theorem c759 (_x5 : p 0 5) (_x1 : p 0 1) (_x8 : p 1 3) (_x12 : p 2 3) (_x15 : p 2 6) (_x21 : p 5 6) : False := by
  exact (h.ban6 0 1 3 2 6 5 (by decide)).1 _x5 _x1 _x8 _x12 _x15 _x21
theorem c761 (_x6 : p 0 6) (_x1 : p 0 1) (_x8 : p 1 3) (_x17 : p 3 5) (_x14 : p 2 5) (_x15 : p 2 6) : False := by
  exact (h.ban6 0 1 3 5 2 6 (by decide)).1 _x6 _x1 _x8 _x17 _x14 _x15
theorem c763 (_x2 : p 0 2) (_x1 : p 0 1) (_x8 : p 1 3) (_x17 : p 3 5) (_x21 : p 5 6) (_x15 : p 2 6) : False := by
  exact (h.ban6 0 1 3 5 6 2 (by decide)).1 _x2 _x1 _x8 _x17 _x21 _x15
theorem c764 (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 3) (_x17 : ¬ p 3 5) (_x21 : ¬ p 5 6) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban6 0 1 3 5 6 2 (by decide)).2 _x2 _x1 _x8 _x17 _x21 _x15
theorem c765 (_x5 : p 0 5) (_x1 : p 0 1) (_x8 : p 1 3) (_x18 : p 3 6) (_x15 : p 2 6) (_x14 : p 2 5) : False := by
  exact (h.ban6 0 1 3 6 2 5 (by decide)).1 _x5 _x1 _x8 _x18 _x15 _x14
theorem c767 (_x2 : p 0 2) (_x1 : p 0 1) (_x8 : p 1 3) (_x18 : p 3 6) (_x21 : p 5 6) (_x14 : p 2 5) : False := by
  exact (h.ban6 0 1 3 6 5 2 (by decide)).1 _x2 _x1 _x8 _x18 _x21 _x14
theorem c769 (_x6 : p 0 6) (_x1 : p 0 1) (_x10 : p 1 5) (_x14 : p 2 5) (_x12 : p 2 3) (_x18 : p 3 6) : False := by
  exact (h.ban6 0 1 5 2 3 6 (by decide)).1 _x6 _x1 _x10 _x14 _x12 _x18
theorem c771 (_x3 : p 0 3) (_x1 : p 0 1) (_x10 : p 1 5) (_x14 : p 2 5) (_x15 : p 2 6) (_x18 : p 3 6) : False := by
  exact (h.ban6 0 1 5 2 6 3 (by decide)).1 _x3 _x1 _x10 _x14 _x15 _x18
theorem c772 (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 5) (_x14 : ¬ p 2 5) (_x15 : ¬ p 2 6) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban6 0 1 5 2 6 3 (by decide)).2 _x3 _x1 _x10 _x14 _x15 _x18
theorem c773 (_x6 : p 0 6) (_x1 : p 0 1) (_x10 : p 1 5) (_x17 : p 3 5) (_x12 : p 2 3) (_x15 : p 2 6) : False := by
  exact (h.ban6 0 1 5 3 2 6 (by decide)).1 _x6 _x1 _x10 _x17 _x12 _x15
theorem c774 (_x6 : ¬ p 0 6) (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 5) (_x17 : ¬ p 3 5) (_x12 : ¬ p 2 3) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban6 0 1 5 3 2 6 (by decide)).2 _x6 _x1 _x10 _x17 _x12 _x15
theorem c775 (_x2 : p 0 2) (_x1 : p 0 1) (_x10 : p 1 5) (_x17 : p 3 5) (_x18 : p 3 6) (_x15 : p 2 6) : False := by
  exact (h.ban6 0 1 5 3 6 2 (by decide)).1 _x2 _x1 _x10 _x17 _x18 _x15
theorem c776 (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 5) (_x17 : ¬ p 3 5) (_x18 : ¬ p 3 6) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban6 0 1 5 3 6 2 (by decide)).2 _x2 _x1 _x10 _x17 _x18 _x15
theorem c777 (_x3 : p 0 3) (_x1 : p 0 1) (_x10 : p 1 5) (_x21 : p 5 6) (_x15 : p 2 6) (_x12 : p 2 3) : False := by
  exact (h.ban6 0 1 5 6 2 3 (by decide)).1 _x3 _x1 _x10 _x21 _x15 _x12
theorem c778 (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 5) (_x21 : ¬ p 5 6) (_x15 : ¬ p 2 6) (_x12 : ¬ p 2 3) : False := by
  exact (h.ban6 0 1 5 6 2 3 (by decide)).2 _x3 _x1 _x10 _x21 _x15 _x12
theorem c779 (_x2 : p 0 2) (_x1 : p 0 1) (_x10 : p 1 5) (_x21 : p 5 6) (_x18 : p 3 6) (_x12 : p 2 3) : False := by
  exact (h.ban6 0 1 5 6 3 2 (by decide)).1 _x2 _x1 _x10 _x21 _x18 _x12
theorem c782 (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 6) (_x15 : ¬ p 2 6) (_x12 : ¬ p 2 3) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban6 0 1 6 2 3 5 (by decide)).2 _x5 _x1 _x11 _x15 _x12 _x17
theorem c788 (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 6) (_x18 : ¬ p 3 6) (_x17 : ¬ p 3 5) (_x14 : ¬ p 2 5) : False := by
  exact (h.ban6 0 1 6 3 5 2 (by decide)).2 _x2 _x1 _x11 _x18 _x17 _x14
theorem c789 (_x3 : p 0 3) (_x1 : p 0 1) (_x11 : p 1 6) (_x21 : p 5 6) (_x14 : p 2 5) (_x12 : p 2 3) : False := by
  exact (h.ban6 0 1 6 5 2 3 (by decide)).1 _x3 _x1 _x11 _x21 _x14 _x12
theorem c791 (_x2 : p 0 2) (_x1 : p 0 1) (_x11 : p 1 6) (_x21 : p 5 6) (_x17 : p 3 5) (_x12 : p 2 3) : False := by
  exact (h.ban6 0 1 6 5 3 2 (by decide)).1 _x2 _x1 _x11 _x21 _x17 _x12
theorem c792 (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 6) (_x21 : ¬ p 5 6) (_x17 : ¬ p 3 5) (_x12 : ¬ p 2 3) : False := by
  exact (h.ban6 0 1 6 5 3 2 (by decide)).2 _x2 _x1 _x11 _x21 _x17 _x12
theorem c794 (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x7 : ¬ p 1 2) (_x8 : ¬ p 1 3) (_x17 : ¬ p 3 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 0 2 1 3 5 6 (by decide)).2 _x6 _x2 _x7 _x8 _x17 _x21
theorem c796 (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x7 : ¬ p 1 2) (_x8 : ¬ p 1 3) (_x18 : ¬ p 3 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 0 2 1 3 6 5 (by decide)).2 _x5 _x2 _x7 _x8 _x18 _x21
theorem c797 (_x6 : p 0 6) (_x2 : p 0 2) (_x7 : p 1 2) (_x10 : p 1 5) (_x17 : p 3 5) (_x18 : p 3 6) : False := by
  exact (h.ban6 0 2 1 5 3 6 (by decide)).1 _x6 _x2 _x7 _x10 _x17 _x18
theorem c798 (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x7 : ¬ p 1 2) (_x10 : ¬ p 1 5) (_x17 : ¬ p 3 5) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban6 0 2 1 5 3 6 (by decide)).2 _x6 _x2 _x7 _x10 _x17 _x18
theorem c799 (_x3 : p 0 3) (_x2 : p 0 2) (_x7 : p 1 2) (_x10 : p 1 5) (_x21 : p 5 6) (_x18 : p 3 6) : False := by
  exact (h.ban6 0 2 1 5 6 3 (by decide)).1 _x3 _x2 _x7 _x10 _x21 _x18
theorem c800 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x7 : ¬ p 1 2) (_x10 : ¬ p 1 5) (_x21 : ¬ p 5 6) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban6 0 2 1 5 6 3 (by decide)).2 _x3 _x2 _x7 _x10 _x21 _x18
theorem c802 (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x7 : ¬ p 1 2) (_x11 : ¬ p 1 6) (_x18 : ¬ p 3 6) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban6 0 2 1 6 3 5 (by decide)).2 _x5 _x2 _x7 _x11 _x18 _x17
theorem c803 (_x3 : p 0 3) (_x2 : p 0 2) (_x7 : p 1 2) (_x11 : p 1 6) (_x21 : p 5 6) (_x17 : p 3 5) : False := by
  exact (h.ban6 0 2 1 6 5 3 (by decide)).1 _x3 _x2 _x7 _x11 _x21 _x17
theorem c804 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x7 : ¬ p 1 2) (_x11 : ¬ p 1 6) (_x21 : ¬ p 5 6) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban6 0 2 1 6 5 3 (by decide)).2 _x3 _x2 _x7 _x11 _x21 _x17
theorem c805 (_x6 : p 0 6) (_x2 : p 0 2) (_x12 : p 2 3) (_x8 : p 1 3) (_x10 : p 1 5) (_x21 : p 5 6) : False := by
  exact (h.ban6 0 2 3 1 5 6 (by decide)).1 _x6 _x2 _x12 _x8 _x10 _x21
theorem c806 (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x12 : ¬ p 2 3) (_x8 : ¬ p 1 3) (_x10 : ¬ p 1 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 0 2 3 1 5 6 (by decide)).2 _x6 _x2 _x12 _x8 _x10 _x21
theorem c809 (_x6 : p 0 6) (_x2 : p 0 2) (_x12 : p 2 3) (_x17 : p 3 5) (_x10 : p 1 5) (_x11 : p 1 6) : False := by
  exact (h.ban6 0 2 3 5 1 6 (by decide)).1 _x6 _x2 _x12 _x17 _x10 _x11
theorem c811 (_x5 : p 0 5) (_x2 : p 0 2) (_x12 : p 2 3) (_x18 : p 3 6) (_x11 : p 1 6) (_x10 : p 1 5) : False := by
  exact (h.ban6 0 2 3 6 1 5 (by decide)).1 _x5 _x2 _x12 _x18 _x11 _x10
theorem c812 (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x12 : ¬ p 2 3) (_x18 : ¬ p 3 6) (_x11 : ¬ p 1 6) (_x10 : ¬ p 1 5) : False := by
  exact (h.ban6 0 2 3 6 1 5 (by decide)).2 _x5 _x2 _x12 _x18 _x11 _x10
theorem c813 (_x6 : p 0 6) (_x2 : p 0 2) (_x14 : p 2 5) (_x10 : p 1 5) (_x8 : p 1 3) (_x18 : p 3 6) : False := by
  exact (h.ban6 0 2 5 1 3 6 (by decide)).1 _x6 _x2 _x14 _x10 _x8 _x18
theorem c816 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x14 : ¬ p 2 5) (_x10 : ¬ p 1 5) (_x11 : ¬ p 1 6) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban6 0 2 5 1 6 3 (by decide)).2 _x3 _x2 _x14 _x10 _x11 _x18
theorem c819 (_x3 : p 0 3) (_x2 : p 0 2) (_x14 : p 2 5) (_x21 : p 5 6) (_x11 : p 1 6) (_x8 : p 1 3) : False := by
  exact (h.ban6 0 2 5 6 1 3 (by decide)).1 _x3 _x2 _x14 _x21 _x11 _x8
theorem c820 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x14 : ¬ p 2 5) (_x21 : ¬ p 5 6) (_x11 : ¬ p 1 6) (_x8 : ¬ p 1 3) : False := by
  exact (h.ban6 0 2 5 6 1 3 (by decide)).2 _x3 _x2 _x14 _x21 _x11 _x8
theorem c822 (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x15 : ¬ p 2 6) (_x11 : ¬ p 1 6) (_x8 : ¬ p 1 3) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban6 0 2 6 1 3 5 (by decide)).2 _x5 _x2 _x15 _x11 _x8 _x17
theorem c825 (_x5 : p 0 5) (_x2 : p 0 2) (_x15 : p 2 6) (_x18 : p 3 6) (_x8 : p 1 3) (_x10 : p 1 5) : False := by
  exact (h.ban6 0 2 6 3 1 5 (by decide)).1 _x5 _x2 _x15 _x18 _x8 _x10
theorem c827 (_x3 : p 0 3) (_x2 : p 0 2) (_x15 : p 2 6) (_x21 : p 5 6) (_x10 : p 1 5) (_x8 : p 1 3) : False := by
  exact (h.ban6 0 2 6 5 1 3 (by decide)).1 _x3 _x2 _x15 _x21 _x10 _x8
theorem c828 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x15 : ¬ p 2 6) (_x21 : ¬ p 5 6) (_x10 : ¬ p 1 5) (_x8 : ¬ p 1 3) : False := by
  exact (h.ban6 0 2 6 5 1 3 (by decide)).2 _x3 _x2 _x15 _x21 _x10 _x8
theorem c831 (_x5 : p 0 5) (_x3 : p 0 3) (_x8 : p 1 3) (_x7 : p 1 2) (_x15 : p 2 6) (_x21 : p 5 6) : False := by
  exact (h.ban6 0 3 1 2 6 5 (by decide)).1 _x5 _x3 _x8 _x7 _x15 _x21
theorem c832 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x8 : ¬ p 1 3) (_x7 : ¬ p 1 2) (_x15 : ¬ p 2 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 0 3 1 2 6 5 (by decide)).2 _x5 _x3 _x8 _x7 _x15 _x21
theorem c833 (_x6 : p 0 6) (_x3 : p 0 3) (_x8 : p 1 3) (_x10 : p 1 5) (_x14 : p 2 5) (_x15 : p 2 6) : False := by
  exact (h.ban6 0 3 1 5 2 6 (by decide)).1 _x6 _x3 _x8 _x10 _x14 _x15
theorem c834 (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x8 : ¬ p 1 3) (_x10 : ¬ p 1 5) (_x14 : ¬ p 2 5) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban6 0 3 1 5 2 6 (by decide)).2 _x6 _x3 _x8 _x10 _x14 _x15
theorem c835 (_x5 : p 0 5) (_x3 : p 0 3) (_x8 : p 1 3) (_x11 : p 1 6) (_x15 : p 2 6) (_x14 : p 2 5) : False := by
  exact (h.ban6 0 3 1 6 2 5 (by decide)).1 _x5 _x3 _x8 _x11 _x15 _x14
end A5.SevenCirc
