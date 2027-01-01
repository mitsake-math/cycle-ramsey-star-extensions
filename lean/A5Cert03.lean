import A5Cert02
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c605 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 6 → ¬ p 2 6 → ¬ p 2 7 → False :=
  (h 0 1 3 6 2 7 (by decide)).2
theorem c606 : p 0 7 → p 0 1 → p 1 3 → p 3 6 → p 2 6 → p 2 7 → False :=
  (h 0 1 3 6 2 7 (by decide)).1
theorem c607 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 7 → ¬ p 2 7 → ¬ p 2 6 → False :=
  (h 0 1 3 7 2 6 (by decide)).2
theorem c608 : p 0 6 → p 0 1 → p 1 3 → p 3 7 → p 2 7 → p 2 6 → False :=
  (h 0 1 3 7 2 6 (by decide)).1
theorem c609 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 2 6 → ¬ p 2 3 → ¬ p 3 7 → False :=
  (h 0 1 6 2 3 7 (by decide)).2
theorem c610 : p 0 7 → p 0 1 → p 1 6 → p 2 6 → p 2 3 → p 3 7 → False :=
  (h 0 1 6 2 3 7 (by decide)).1
theorem c611 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 2 6 → ¬ p 2 7 → ¬ p 3 7 → False :=
  (h 0 1 6 2 7 3 (by decide)).2
theorem c612 : p 0 3 → p 0 1 → p 1 6 → p 2 6 → p 2 7 → p 3 7 → False :=
  (h 0 1 6 2 7 3 (by decide)).1
theorem c613 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 3 6 → ¬ p 2 3 → ¬ p 2 7 → False :=
  (h 0 1 6 3 2 7 (by decide)).2
theorem c614 : p 0 7 → p 0 1 → p 1 6 → p 3 6 → p 2 3 → p 2 7 → False :=
  (h 0 1 6 3 2 7 (by decide)).1
theorem c615 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 3 6 → ¬ p 3 7 → ¬ p 2 7 → False :=
  (h 0 1 6 3 7 2 (by decide)).2
theorem c616 : p 0 2 → p 0 1 → p 1 6 → p 3 6 → p 3 7 → p 2 7 → False :=
  (h 0 1 6 3 7 2 (by decide)).1
theorem c617 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 2 7 → ¬ p 2 3 → ¬ p 3 6 → False :=
  (h 0 1 7 2 3 6 (by decide)).2
theorem c618 : p 0 6 → p 0 1 → p 1 7 → p 2 7 → p 2 3 → p 3 6 → False :=
  (h 0 1 7 2 3 6 (by decide)).1
theorem c619 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 2 7 → ¬ p 2 6 → ¬ p 3 6 → False :=
  (h 0 1 7 2 6 3 (by decide)).2
theorem c620 : p 0 3 → p 0 1 → p 1 7 → p 2 7 → p 2 6 → p 3 6 → False :=
  (h 0 1 7 2 6 3 (by decide)).1
theorem c621 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 3 7 → ¬ p 2 3 → ¬ p 2 6 → False :=
  (h 0 1 7 3 2 6 (by decide)).2
theorem c622 : p 0 6 → p 0 1 → p 1 7 → p 3 7 → p 2 3 → p 2 6 → False :=
  (h 0 1 7 3 2 6 (by decide)).1
theorem c623 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 3 7 → ¬ p 3 6 → ¬ p 2 6 → False :=
  (h 0 1 7 3 6 2 (by decide)).2
theorem c624 : p 0 2 → p 0 1 → p 1 7 → p 3 7 → p 3 6 → p 2 6 → False :=
  (h 0 1 7 3 6 2 (by decide)).1
theorem c625 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 6 → ¬ p 3 6 → ¬ p 3 7 → False :=
  (h 0 2 1 6 3 7 (by decide)).2
theorem c626 : p 0 7 → p 0 2 → p 1 2 → p 1 6 → p 3 6 → p 3 7 → False :=
  (h 0 2 1 6 3 7 (by decide)).1
theorem c627 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 7 → ¬ p 3 7 → ¬ p 3 6 → False :=
  (h 0 2 1 7 3 6 (by decide)).2
theorem c628 : p 0 6 → p 0 2 → p 1 2 → p 1 7 → p 3 7 → p 3 6 → False :=
  (h 0 2 1 7 3 6 (by decide)).1
theorem c629 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 3 6 → ¬ p 1 6 → ¬ p 1 7 → False :=
  (h 0 2 3 6 1 7 (by decide)).2
theorem c630 : p 0 7 → p 0 2 → p 2 3 → p 3 6 → p 1 6 → p 1 7 → False :=
  (h 0 2 3 6 1 7 (by decide)).1
theorem c631 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 3 7 → ¬ p 1 7 → ¬ p 1 6 → False :=
  (h 0 2 3 7 1 6 (by decide)).2
theorem c632 : p 0 6 → p 0 2 → p 2 3 → p 3 7 → p 1 7 → p 1 6 → False :=
  (h 0 2 3 7 1 6 (by decide)).1
theorem c633 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 1 6 → ¬ p 1 3 → ¬ p 3 7 → False :=
  (h 0 2 6 1 3 7 (by decide)).2
theorem c634 : p 0 7 → p 0 2 → p 2 6 → p 1 6 → p 1 3 → p 3 7 → False :=
  (h 0 2 6 1 3 7 (by decide)).1
theorem c635 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 1 6 → ¬ p 1 7 → ¬ p 3 7 → False :=
  (h 0 2 6 1 7 3 (by decide)).2
theorem c636 : p 0 3 → p 0 2 → p 2 6 → p 1 6 → p 1 7 → p 3 7 → False :=
  (h 0 2 6 1 7 3 (by decide)).1
theorem c637 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 3 6 → ¬ p 1 3 → ¬ p 1 7 → False :=
  (h 0 2 6 3 1 7 (by decide)).2
theorem c638 : p 0 7 → p 0 2 → p 2 6 → p 3 6 → p 1 3 → p 1 7 → False :=
  (h 0 2 6 3 1 7 (by decide)).1
theorem c639 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 1 7 → ¬ p 1 3 → ¬ p 3 6 → False :=
  (h 0 2 7 1 3 6 (by decide)).2
theorem c640 : p 0 6 → p 0 2 → p 2 7 → p 1 7 → p 1 3 → p 3 6 → False :=
  (h 0 2 7 1 3 6 (by decide)).1
theorem c641 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 1 7 → ¬ p 1 6 → ¬ p 3 6 → False :=
  (h 0 2 7 1 6 3 (by decide)).2
theorem c642 : p 0 3 → p 0 2 → p 2 7 → p 1 7 → p 1 6 → p 3 6 → False :=
  (h 0 2 7 1 6 3 (by decide)).1
theorem c643 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 3 7 → ¬ p 1 3 → ¬ p 1 6 → False :=
  (h 0 2 7 3 1 6 (by decide)).2
theorem c644 : p 0 6 → p 0 2 → p 2 7 → p 3 7 → p 1 3 → p 1 6 → False :=
  (h 0 2 7 3 1 6 (by decide)).1
theorem c645 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 6 → ¬ p 2 6 → ¬ p 2 7 → False :=
  (h 0 3 1 6 2 7 (by decide)).2
theorem c646 : p 0 7 → p 0 3 → p 1 3 → p 1 6 → p 2 6 → p 2 7 → False :=
  (h 0 3 1 6 2 7 (by decide)).1
theorem c647 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 7 → ¬ p 2 7 → ¬ p 2 6 → False :=
  (h 0 3 1 7 2 6 (by decide)).2
theorem c648 : p 0 6 → p 0 3 → p 1 3 → p 1 7 → p 2 7 → p 2 6 → False :=
  (h 0 3 1 7 2 6 (by decide)).1
theorem c649 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 2 6 → ¬ p 1 6 → ¬ p 1 7 → False :=
  (h 0 3 2 6 1 7 (by decide)).2
theorem c650 : p 0 7 → p 0 3 → p 2 3 → p 2 6 → p 1 6 → p 1 7 → False :=
  (h 0 3 2 6 1 7 (by decide)).1
theorem c651 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 2 7 → ¬ p 1 7 → ¬ p 1 6 → False :=
  (h 0 3 2 7 1 6 (by decide)).2
theorem c652 : p 0 6 → p 0 3 → p 2 3 → p 2 7 → p 1 7 → p 1 6 → False :=
  (h 0 3 2 7 1 6 (by decide)).1
theorem c653 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 3 6 → ¬ p 1 6 → ¬ p 1 2 → ¬ p 2 7 → False :=
  (h 0 3 6 1 2 7 (by decide)).2
theorem c654 : p 0 7 → p 0 3 → p 3 6 → p 1 6 → p 1 2 → p 2 7 → False :=
  (h 0 3 6 1 2 7 (by decide)).1
theorem c655 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 3 6 → ¬ p 2 6 → ¬ p 1 2 → ¬ p 1 7 → False :=
  (h 0 3 6 2 1 7 (by decide)).2
theorem c656 : p 0 7 → p 0 3 → p 3 6 → p 2 6 → p 1 2 → p 1 7 → False :=
  (h 0 3 6 2 1 7 (by decide)).1
theorem c657 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 3 7 → ¬ p 1 7 → ¬ p 1 2 → ¬ p 2 6 → False :=
  (h 0 3 7 1 2 6 (by decide)).2
theorem c658 : p 0 6 → p 0 3 → p 3 7 → p 1 7 → p 1 2 → p 2 6 → False :=
  (h 0 3 7 1 2 6 (by decide)).1
theorem c659 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 3 7 → ¬ p 2 7 → ¬ p 1 2 → ¬ p 1 6 → False :=
  (h 0 3 7 2 1 6 (by decide)).2
theorem c660 : p 0 6 → p 0 3 → p 3 7 → p 2 7 → p 1 2 → p 1 6 → False :=
  (h 0 3 7 2 1 6 (by decide)).1
theorem c661 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 1 6 → ¬ p 1 2 → ¬ p 2 3 → ¬ p 3 7 → False :=
  (h 0 6 1 2 3 7 (by decide)).2
theorem c662 : p 0 7 → p 0 6 → p 1 6 → p 1 2 → p 2 3 → p 3 7 → False :=
  (h 0 6 1 2 3 7 (by decide)).1
theorem c663 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 1 6 → ¬ p 1 3 → ¬ p 2 3 → ¬ p 2 7 → False :=
  (h 0 6 1 3 2 7 (by decide)).2
theorem c664 : p 0 7 → p 0 6 → p 1 6 → p 1 3 → p 2 3 → p 2 7 → False :=
  (h 0 6 1 3 2 7 (by decide)).1
theorem c665 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 2 6 → ¬ p 1 2 → ¬ p 1 3 → ¬ p 3 7 → False :=
  (h 0 6 2 1 3 7 (by decide)).2
theorem c666 : p 0 7 → p 0 6 → p 2 6 → p 1 2 → p 1 3 → p 3 7 → False :=
  (h 0 6 2 1 3 7 (by decide)).1
theorem c667 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 2 6 → ¬ p 2 3 → ¬ p 1 3 → ¬ p 1 7 → False :=
  (h 0 6 2 3 1 7 (by decide)).2
theorem c668 : p 0 7 → p 0 6 → p 2 6 → p 2 3 → p 1 3 → p 1 7 → False :=
  (h 0 6 2 3 1 7 (by decide)).1
theorem c669 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 3 6 → ¬ p 1 3 → ¬ p 1 2 → ¬ p 2 7 → False :=
  (h 0 6 3 1 2 7 (by decide)).2
theorem c670 : p 0 7 → p 0 6 → p 3 6 → p 1 3 → p 1 2 → p 2 7 → False :=
  (h 0 6 3 1 2 7 (by decide)).1
theorem c671 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 3 6 → ¬ p 2 3 → ¬ p 1 2 → ¬ p 1 7 → False :=
  (h 0 6 3 2 1 7 (by decide)).2
theorem c672 : p 0 7 → p 0 6 → p 3 6 → p 2 3 → p 1 2 → p 1 7 → False :=
  (h 0 6 3 2 1 7 (by decide)).1
theorem c673 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 4 → ¬ p 4 5 → ¬ p 5 6 → False :=
  (h 0 1 2 4 5 6 (by decide)).2
theorem c674 : p 0 6 → p 0 1 → p 1 2 → p 2 4 → p 4 5 → p 5 6 → False :=
  (h 0 1 2 4 5 6 (by decide)).1
theorem c675 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 4 → ¬ p 4 6 → ¬ p 5 6 → False :=
  (h 0 1 2 4 6 5 (by decide)).2
theorem c676 : p 0 5 → p 0 1 → p 1 2 → p 2 4 → p 4 6 → p 5 6 → False :=
  (h 0 1 2 4 6 5 (by decide)).1
theorem c677 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 5 → ¬ p 4 5 → ¬ p 4 6 → False :=
  (h 0 1 2 5 4 6 (by decide)).2
theorem c678 : p 0 6 → p 0 1 → p 1 2 → p 2 5 → p 4 5 → p 4 6 → False :=
  (h 0 1 2 5 4 6 (by decide)).1
theorem c679 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 5 → ¬ p 5 6 → ¬ p 4 6 → False :=
  (h 0 1 2 5 6 4 (by decide)).2
theorem c680 : p 0 4 → p 0 1 → p 1 2 → p 2 5 → p 5 6 → p 4 6 → False :=
  (h 0 1 2 5 6 4 (by decide)).1
theorem c681 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 6 → ¬ p 4 6 → ¬ p 4 5 → False :=
  (h 0 1 2 6 4 5 (by decide)).2
theorem c682 : p 0 5 → p 0 1 → p 1 2 → p 2 6 → p 4 6 → p 4 5 → False :=
  (h 0 1 2 6 4 5 (by decide)).1
theorem c683 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 6 → ¬ p 5 6 → ¬ p 4 5 → False :=
  (h 0 1 2 6 5 4 (by decide)).2
theorem c684 : p 0 4 → p 0 1 → p 1 2 → p 2 6 → p 5 6 → p 4 5 → False :=
  (h 0 1 2 6 5 4 (by decide)).1
theorem c685 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 2 4 → ¬ p 2 5 → ¬ p 5 6 → False :=
  (h 0 1 4 2 5 6 (by decide)).2
theorem c686 : p 0 6 → p 0 1 → p 1 4 → p 2 4 → p 2 5 → p 5 6 → False :=
  (h 0 1 4 2 5 6 (by decide)).1
theorem c687 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 2 4 → ¬ p 2 6 → ¬ p 5 6 → False :=
  (h 0 1 4 2 6 5 (by decide)).2
theorem c688 : p 0 5 → p 0 1 → p 1 4 → p 2 4 → p 2 6 → p 5 6 → False :=
  (h 0 1 4 2 6 5 (by decide)).1
theorem c689 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 4 5 → ¬ p 2 5 → ¬ p 2 6 → False :=
  (h 0 1 4 5 2 6 (by decide)).2
theorem c690 : p 0 6 → p 0 1 → p 1 4 → p 4 5 → p 2 5 → p 2 6 → False :=
  (h 0 1 4 5 2 6 (by decide)).1
theorem c691 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 4 5 → ¬ p 5 6 → ¬ p 2 6 → False :=
  (h 0 1 4 5 6 2 (by decide)).2
theorem c692 : p 0 2 → p 0 1 → p 1 4 → p 4 5 → p 5 6 → p 2 6 → False :=
  (h 0 1 4 5 6 2 (by decide)).1
theorem c693 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 4 6 → ¬ p 2 6 → ¬ p 2 5 → False :=
  (h 0 1 4 6 2 5 (by decide)).2
theorem c694 : p 0 5 → p 0 1 → p 1 4 → p 4 6 → p 2 6 → p 2 5 → False :=
  (h 0 1 4 6 2 5 (by decide)).1
theorem c695 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 4 6 → ¬ p 5 6 → ¬ p 2 5 → False :=
  (h 0 1 4 6 5 2 (by decide)).2
theorem c696 : p 0 2 → p 0 1 → p 1 4 → p 4 6 → p 5 6 → p 2 5 → False :=
  (h 0 1 4 6 5 2 (by decide)).1
theorem c697 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 2 5 → ¬ p 2 4 → ¬ p 4 6 → False :=
  (h 0 1 5 2 4 6 (by decide)).2
theorem c698 : p 0 6 → p 0 1 → p 1 5 → p 2 5 → p 2 4 → p 4 6 → False :=
  (h 0 1 5 2 4 6 (by decide)).1
theorem c699 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 2 5 → ¬ p 2 6 → ¬ p 4 6 → False :=
  (h 0 1 5 2 6 4 (by decide)).2
theorem c700 : p 0 4 → p 0 1 → p 1 5 → p 2 5 → p 2 6 → p 4 6 → False :=
  (h 0 1 5 2 6 4 (by decide)).1
theorem c701 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 4 5 → ¬ p 2 4 → ¬ p 2 6 → False :=
  (h 0 1 5 4 2 6 (by decide)).2
theorem c702 : p 0 6 → p 0 1 → p 1 5 → p 4 5 → p 2 4 → p 2 6 → False :=
  (h 0 1 5 4 2 6 (by decide)).1
theorem c703 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 4 5 → ¬ p 4 6 → ¬ p 2 6 → False :=
  (h 0 1 5 4 6 2 (by decide)).2
theorem c704 : p 0 2 → p 0 1 → p 1 5 → p 4 5 → p 4 6 → p 2 6 → False :=
  (h 0 1 5 4 6 2 (by decide)).1
theorem c705 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 5 6 → ¬ p 2 6 → ¬ p 2 4 → False :=
  (h 0 1 5 6 2 4 (by decide)).2
theorem c706 : p 0 4 → p 0 1 → p 1 5 → p 5 6 → p 2 6 → p 2 4 → False :=
  (h 0 1 5 6 2 4 (by decide)).1
theorem c707 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 5 6 → ¬ p 4 6 → ¬ p 2 4 → False :=
  (h 0 1 5 6 4 2 (by decide)).2
theorem c708 : p 0 2 → p 0 1 → p 1 5 → p 5 6 → p 4 6 → p 2 4 → False :=
  (h 0 1 5 6 4 2 (by decide)).1
theorem c709 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 2 6 → ¬ p 2 4 → ¬ p 4 5 → False :=
  (h 0 1 6 2 4 5 (by decide)).2
theorem c710 : p 0 5 → p 0 1 → p 1 6 → p 2 6 → p 2 4 → p 4 5 → False :=
  (h 0 1 6 2 4 5 (by decide)).1
theorem c711 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 2 6 → ¬ p 2 5 → ¬ p 4 5 → False :=
  (h 0 1 6 2 5 4 (by decide)).2
theorem c712 : p 0 4 → p 0 1 → p 1 6 → p 2 6 → p 2 5 → p 4 5 → False :=
  (h 0 1 6 2 5 4 (by decide)).1
theorem c713 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 4 6 → ¬ p 2 4 → ¬ p 2 5 → False :=
  (h 0 1 6 4 2 5 (by decide)).2
theorem c714 : p 0 5 → p 0 1 → p 1 6 → p 4 6 → p 2 4 → p 2 5 → False :=
  (h 0 1 6 4 2 5 (by decide)).1
theorem c715 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 4 6 → ¬ p 4 5 → ¬ p 2 5 → False :=
  (h 0 1 6 4 5 2 (by decide)).2
theorem c716 : p 0 2 → p 0 1 → p 1 6 → p 4 6 → p 4 5 → p 2 5 → False :=
  (h 0 1 6 4 5 2 (by decide)).1
theorem c717 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 5 6 → ¬ p 2 5 → ¬ p 2 4 → False :=
  (h 0 1 6 5 2 4 (by decide)).2
theorem c718 : p 0 4 → p 0 1 → p 1 6 → p 5 6 → p 2 5 → p 2 4 → False :=
  (h 0 1 6 5 2 4 (by decide)).1
theorem c719 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 5 6 → ¬ p 4 5 → ¬ p 2 4 → False :=
  (h 0 1 6 5 4 2 (by decide)).2
theorem c720 : p 0 2 → p 0 1 → p 1 6 → p 5 6 → p 4 5 → p 2 4 → False :=
  (h 0 1 6 5 4 2 (by decide)).1
theorem c721 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 4 → ¬ p 4 5 → ¬ p 5 6 → False :=
  (h 0 2 1 4 5 6 (by decide)).2
theorem c722 : p 0 6 → p 0 2 → p 1 2 → p 1 4 → p 4 5 → p 5 6 → False :=
  (h 0 2 1 4 5 6 (by decide)).1
theorem c723 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 4 → ¬ p 4 6 → ¬ p 5 6 → False :=
  (h 0 2 1 4 6 5 (by decide)).2
theorem c724 : p 0 5 → p 0 2 → p 1 2 → p 1 4 → p 4 6 → p 5 6 → False :=
  (h 0 2 1 4 6 5 (by decide)).1
theorem c725 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 5 → ¬ p 4 5 → ¬ p 4 6 → False :=
  (h 0 2 1 5 4 6 (by decide)).2
theorem c726 : p 0 6 → p 0 2 → p 1 2 → p 1 5 → p 4 5 → p 4 6 → False :=
  (h 0 2 1 5 4 6 (by decide)).1
theorem c727 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 5 → ¬ p 5 6 → ¬ p 4 6 → False :=
  (h 0 2 1 5 6 4 (by decide)).2
theorem c728 : p 0 4 → p 0 2 → p 1 2 → p 1 5 → p 5 6 → p 4 6 → False :=
  (h 0 2 1 5 6 4 (by decide)).1
theorem c729 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 6 → ¬ p 4 6 → ¬ p 4 5 → False :=
  (h 0 2 1 6 4 5 (by decide)).2
theorem c730 : p 0 5 → p 0 2 → p 1 2 → p 1 6 → p 4 6 → p 4 5 → False :=
  (h 0 2 1 6 4 5 (by decide)).1
theorem c731 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 6 → ¬ p 5 6 → ¬ p 4 5 → False :=
  (h 0 2 1 6 5 4 (by decide)).2
theorem c732 : p 0 4 → p 0 2 → p 1 2 → p 1 6 → p 5 6 → p 4 5 → False :=
  (h 0 2 1 6 5 4 (by decide)).1
theorem c733 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 1 4 → ¬ p 1 5 → ¬ p 5 6 → False :=
  (h 0 2 4 1 5 6 (by decide)).2
theorem c734 : p 0 6 → p 0 2 → p 2 4 → p 1 4 → p 1 5 → p 5 6 → False :=
  (h 0 2 4 1 5 6 (by decide)).1
theorem c735 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 1 4 → ¬ p 1 6 → ¬ p 5 6 → False :=
  (h 0 2 4 1 6 5 (by decide)).2
theorem c736 : p 0 5 → p 0 2 → p 2 4 → p 1 4 → p 1 6 → p 5 6 → False :=
  (h 0 2 4 1 6 5 (by decide)).1
theorem c737 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 4 5 → ¬ p 1 5 → ¬ p 1 6 → False :=
  (h 0 2 4 5 1 6 (by decide)).2
theorem c738 : p 0 6 → p 0 2 → p 2 4 → p 4 5 → p 1 5 → p 1 6 → False :=
  (h 0 2 4 5 1 6 (by decide)).1
theorem c739 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 4 6 → ¬ p 1 6 → ¬ p 1 5 → False :=
  (h 0 2 4 6 1 5 (by decide)).2
theorem c740 : p 0 5 → p 0 2 → p 2 4 → p 4 6 → p 1 6 → p 1 5 → False :=
  (h 0 2 4 6 1 5 (by decide)).1
theorem c741 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 1 5 → ¬ p 1 4 → ¬ p 4 6 → False :=
  (h 0 2 5 1 4 6 (by decide)).2
theorem c742 : p 0 6 → p 0 2 → p 2 5 → p 1 5 → p 1 4 → p 4 6 → False :=
  (h 0 2 5 1 4 6 (by decide)).1
theorem c743 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 1 5 → ¬ p 1 6 → ¬ p 4 6 → False :=
  (h 0 2 5 1 6 4 (by decide)).2
theorem c744 : p 0 4 → p 0 2 → p 2 5 → p 1 5 → p 1 6 → p 4 6 → False :=
  (h 0 2 5 1 6 4 (by decide)).1
theorem c745 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 4 5 → ¬ p 1 4 → ¬ p 1 6 → False :=
  (h 0 2 5 4 1 6 (by decide)).2
theorem c746 : p 0 6 → p 0 2 → p 2 5 → p 4 5 → p 1 4 → p 1 6 → False :=
  (h 0 2 5 4 1 6 (by decide)).1
theorem c747 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 5 6 → ¬ p 1 6 → ¬ p 1 4 → False :=
  (h 0 2 5 6 1 4 (by decide)).2
theorem c748 : p 0 4 → p 0 2 → p 2 5 → p 5 6 → p 1 6 → p 1 4 → False :=
  (h 0 2 5 6 1 4 (by decide)).1
theorem c749 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 1 6 → ¬ p 1 4 → ¬ p 4 5 → False :=
  (h 0 2 6 1 4 5 (by decide)).2
theorem c750 : p 0 5 → p 0 2 → p 2 6 → p 1 6 → p 1 4 → p 4 5 → False :=
  (h 0 2 6 1 4 5 (by decide)).1
theorem c751 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 1 6 → ¬ p 1 5 → ¬ p 4 5 → False :=
  (h 0 2 6 1 5 4 (by decide)).2
theorem c752 : p 0 4 → p 0 2 → p 2 6 → p 1 6 → p 1 5 → p 4 5 → False :=
  (h 0 2 6 1 5 4 (by decide)).1
theorem c753 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 4 6 → ¬ p 1 4 → ¬ p 1 5 → False :=
  (h 0 2 6 4 1 5 (by decide)).2
theorem c754 : p 0 5 → p 0 2 → p 2 6 → p 4 6 → p 1 4 → p 1 5 → False :=
  (h 0 2 6 4 1 5 (by decide)).1
theorem c755 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 5 6 → ¬ p 1 5 → ¬ p 1 4 → False :=
  (h 0 2 6 5 1 4 (by decide)).2
theorem c756 : p 0 4 → p 0 2 → p 2 6 → p 5 6 → p 1 5 → p 1 4 → False :=
  (h 0 2 6 5 1 4 (by decide)).1
theorem c757 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 1 4 → ¬ p 1 2 → ¬ p 2 5 → ¬ p 5 6 → False :=
  (h 0 4 1 2 5 6 (by decide)).2
theorem c758 : p 0 6 → p 0 4 → p 1 4 → p 1 2 → p 2 5 → p 5 6 → False :=
  (h 0 4 1 2 5 6 (by decide)).1
theorem c759 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 1 4 → ¬ p 1 2 → ¬ p 2 6 → ¬ p 5 6 → False :=
  (h 0 4 1 2 6 5 (by decide)).2
theorem c760 : p 0 5 → p 0 4 → p 1 4 → p 1 2 → p 2 6 → p 5 6 → False :=
  (h 0 4 1 2 6 5 (by decide)).1
theorem c761 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 1 4 → ¬ p 1 5 → ¬ p 2 5 → ¬ p 2 6 → False :=
  (h 0 4 1 5 2 6 (by decide)).2
theorem c762 : p 0 6 → p 0 4 → p 1 4 → p 1 5 → p 2 5 → p 2 6 → False :=
  (h 0 4 1 5 2 6 (by decide)).1
theorem c763 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 1 4 → ¬ p 1 6 → ¬ p 2 6 → ¬ p 2 5 → False :=
  (h 0 4 1 6 2 5 (by decide)).2
theorem c764 : p 0 5 → p 0 4 → p 1 4 → p 1 6 → p 2 6 → p 2 5 → False :=
  (h 0 4 1 6 2 5 (by decide)).1
theorem c765 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 2 4 → ¬ p 1 2 → ¬ p 1 5 → ¬ p 5 6 → False :=
  (h 0 4 2 1 5 6 (by decide)).2
theorem c766 : p 0 6 → p 0 4 → p 2 4 → p 1 2 → p 1 5 → p 5 6 → False :=
  (h 0 4 2 1 5 6 (by decide)).1
theorem c767 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 2 4 → ¬ p 1 2 → ¬ p 1 6 → ¬ p 5 6 → False :=
  (h 0 4 2 1 6 5 (by decide)).2
theorem c768 : p 0 5 → p 0 4 → p 2 4 → p 1 2 → p 1 6 → p 5 6 → False :=
  (h 0 4 2 1 6 5 (by decide)).1
theorem c769 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 2 4 → ¬ p 2 5 → ¬ p 1 5 → ¬ p 1 6 → False :=
  (h 0 4 2 5 1 6 (by decide)).2
theorem c770 : p 0 6 → p 0 4 → p 2 4 → p 2 5 → p 1 5 → p 1 6 → False :=
  (h 0 4 2 5 1 6 (by decide)).1
theorem c771 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 2 4 → ¬ p 2 6 → ¬ p 1 6 → ¬ p 1 5 → False :=
  (h 0 4 2 6 1 5 (by decide)).2
theorem c772 : p 0 5 → p 0 4 → p 2 4 → p 2 6 → p 1 6 → p 1 5 → False :=
  (h 0 4 2 6 1 5 (by decide)).1
theorem c773 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 4 5 → ¬ p 1 5 → ¬ p 1 2 → ¬ p 2 6 → False :=
  (h 0 4 5 1 2 6 (by decide)).2
theorem c774 : p 0 6 → p 0 4 → p 4 5 → p 1 5 → p 1 2 → p 2 6 → False :=
  (h 0 4 5 1 2 6 (by decide)).1
theorem c775 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 4 5 → ¬ p 2 5 → ¬ p 1 2 → ¬ p 1 6 → False :=
  (h 0 4 5 2 1 6 (by decide)).2
theorem c776 : p 0 6 → p 0 4 → p 4 5 → p 2 5 → p 1 2 → p 1 6 → False :=
  (h 0 4 5 2 1 6 (by decide)).1
theorem c777 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 4 6 → ¬ p 1 6 → ¬ p 1 2 → ¬ p 2 5 → False :=
  (h 0 4 6 1 2 5 (by decide)).2
theorem c778 : p 0 5 → p 0 4 → p 4 6 → p 1 6 → p 1 2 → p 2 5 → False :=
  (h 0 4 6 1 2 5 (by decide)).1
theorem c780 : p 0 5 → p 0 4 → p 4 6 → p 2 6 → p 1 2 → p 1 5 → False :=
  (h 0 4 6 2 1 5 (by decide)).1
theorem c781 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 1 5 → ¬ p 1 2 → ¬ p 2 4 → ¬ p 4 6 → False :=
  (h 0 5 1 2 4 6 (by decide)).2
theorem c782 : p 0 6 → p 0 5 → p 1 5 → p 1 2 → p 2 4 → p 4 6 → False :=
  (h 0 5 1 2 4 6 (by decide)).1
theorem c783 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 1 5 → ¬ p 1 4 → ¬ p 2 4 → ¬ p 2 6 → False :=
  (h 0 5 1 4 2 6 (by decide)).2
theorem c784 : p 0 6 → p 0 5 → p 1 5 → p 1 4 → p 2 4 → p 2 6 → False :=
  (h 0 5 1 4 2 6 (by decide)).1
theorem c785 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 2 5 → ¬ p 1 2 → ¬ p 1 4 → ¬ p 4 6 → False :=
  (h 0 5 2 1 4 6 (by decide)).2
theorem c786 : p 0 6 → p 0 5 → p 2 5 → p 1 2 → p 1 4 → p 4 6 → False :=
  (h 0 5 2 1 4 6 (by decide)).1
theorem c787 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 2 5 → ¬ p 2 4 → ¬ p 1 4 → ¬ p 1 6 → False :=
  (h 0 5 2 4 1 6 (by decide)).2
theorem c788 : p 0 6 → p 0 5 → p 2 5 → p 2 4 → p 1 4 → p 1 6 → False :=
  (h 0 5 2 4 1 6 (by decide)).1
theorem c789 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 4 5 → ¬ p 1 4 → ¬ p 1 2 → ¬ p 2 6 → False :=
  (h 0 5 4 1 2 6 (by decide)).2
theorem c790 : p 0 6 → p 0 5 → p 4 5 → p 1 4 → p 1 2 → p 2 6 → False :=
  (h 0 5 4 1 2 6 (by decide)).1
theorem c791 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 4 5 → ¬ p 2 4 → ¬ p 1 2 → ¬ p 1 6 → False :=
  (h 0 5 4 2 1 6 (by decide)).2
theorem c792 : p 0 6 → p 0 5 → p 4 5 → p 2 4 → p 1 2 → p 1 6 → False :=
  (h 0 5 4 2 1 6 (by decide)).1
theorem c793 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 4 → ¬ p 4 5 → ¬ p 5 7 → False :=
  (h 0 1 2 4 5 7 (by decide)).2
theorem c794 : p 0 7 → p 0 1 → p 1 2 → p 2 4 → p 4 5 → p 5 7 → False :=
  (h 0 1 2 4 5 7 (by decide)).1
theorem c795 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 4 → ¬ p 4 7 → ¬ p 5 7 → False :=
  (h 0 1 2 4 7 5 (by decide)).2
theorem c796 : p 0 5 → p 0 1 → p 1 2 → p 2 4 → p 4 7 → p 5 7 → False :=
  (h 0 1 2 4 7 5 (by decide)).1
theorem c797 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 5 → ¬ p 4 5 → ¬ p 4 7 → False :=
  (h 0 1 2 5 4 7 (by decide)).2
theorem c798 : p 0 7 → p 0 1 → p 1 2 → p 2 5 → p 4 5 → p 4 7 → False :=
  (h 0 1 2 5 4 7 (by decide)).1
theorem c799 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 5 → ¬ p 5 7 → ¬ p 4 7 → False :=
  (h 0 1 2 5 7 4 (by decide)).2
theorem c800 : p 0 4 → p 0 1 → p 1 2 → p 2 5 → p 5 7 → p 4 7 → False :=
  (h 0 1 2 5 7 4 (by decide)).1
theorem c801 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 7 → ¬ p 4 7 → ¬ p 4 5 → False :=
  (h 0 1 2 7 4 5 (by decide)).2
theorem c802 : p 0 5 → p 0 1 → p 1 2 → p 2 7 → p 4 7 → p 4 5 → False :=
  (h 0 1 2 7 4 5 (by decide)).1
theorem c803 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 7 → ¬ p 5 7 → ¬ p 4 5 → False :=
  (h 0 1 2 7 5 4 (by decide)).2
theorem c804 : p 0 4 → p 0 1 → p 1 2 → p 2 7 → p 5 7 → p 4 5 → False :=
  (h 0 1 2 7 5 4 (by decide)).1
theorem c805 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 2 4 → ¬ p 2 5 → ¬ p 5 7 → False :=
  (h 0 1 4 2 5 7 (by decide)).2
end A5.SixCert
