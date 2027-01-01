import A5Cert12
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c2606 : p 2 7 → p 2 4 → p 4 6 → p 5 6 → p 3 5 → p 3 7 → False :=
  (h 2 4 6 5 3 7 (by decide)).1
theorem c2607 : ¬ p 2 6 → ¬ p 2 4 → ¬ p 4 7 → ¬ p 3 7 → ¬ p 3 5 → ¬ p 5 6 → False :=
  (h 2 4 7 3 5 6 (by decide)).2
theorem c2608 : p 2 6 → p 2 4 → p 4 7 → p 3 7 → p 3 5 → p 5 6 → False :=
  (h 2 4 7 3 5 6 (by decide)).1
theorem c2609 : ¬ p 2 5 → ¬ p 2 4 → ¬ p 4 7 → ¬ p 3 7 → ¬ p 3 6 → ¬ p 5 6 → False :=
  (h 2 4 7 3 6 5 (by decide)).2
theorem c2610 : p 2 5 → p 2 4 → p 4 7 → p 3 7 → p 3 6 → p 5 6 → False :=
  (h 2 4 7 3 6 5 (by decide)).1
theorem c2611 : ¬ p 2 6 → ¬ p 2 4 → ¬ p 4 7 → ¬ p 5 7 → ¬ p 3 5 → ¬ p 3 6 → False :=
  (h 2 4 7 5 3 6 (by decide)).2
theorem c2612 : p 2 6 → p 2 4 → p 4 7 → p 5 7 → p 3 5 → p 3 6 → False :=
  (h 2 4 7 5 3 6 (by decide)).1
theorem c2613 : ¬ p 2 7 → ¬ p 2 5 → ¬ p 3 5 → ¬ p 3 6 → ¬ p 4 6 → ¬ p 4 7 → False :=
  (h 2 5 3 6 4 7 (by decide)).2
theorem c2614 : p 2 7 → p 2 5 → p 3 5 → p 3 6 → p 4 6 → p 4 7 → False :=
  (h 2 5 3 6 4 7 (by decide)).1
theorem c2615 : ¬ p 2 6 → ¬ p 2 5 → ¬ p 3 5 → ¬ p 3 7 → ¬ p 4 7 → ¬ p 4 6 → False :=
  (h 2 5 3 7 4 6 (by decide)).2
theorem c2616 : p 2 6 → p 2 5 → p 3 5 → p 3 7 → p 4 7 → p 4 6 → False :=
  (h 2 5 3 7 4 6 (by decide)).1
theorem c2617 : ¬ p 2 7 → ¬ p 2 5 → ¬ p 4 5 → ¬ p 4 6 → ¬ p 3 6 → ¬ p 3 7 → False :=
  (h 2 5 4 6 3 7 (by decide)).2
theorem c2618 : p 2 7 → p 2 5 → p 4 5 → p 4 6 → p 3 6 → p 3 7 → False :=
  (h 2 5 4 6 3 7 (by decide)).1
theorem c2619 : ¬ p 2 6 → ¬ p 2 5 → ¬ p 4 5 → ¬ p 4 7 → ¬ p 3 7 → ¬ p 3 6 → False :=
  (h 2 5 4 7 3 6 (by decide)).2
theorem c2620 : p 2 6 → p 2 5 → p 4 5 → p 4 7 → p 3 7 → p 3 6 → False :=
  (h 2 5 4 7 3 6 (by decide)).1
theorem c2621 : ¬ p 2 7 → ¬ p 2 5 → ¬ p 5 6 → ¬ p 3 6 → ¬ p 3 4 → ¬ p 4 7 → False :=
  (h 2 5 6 3 4 7 (by decide)).2
theorem c2622 : p 2 7 → p 2 5 → p 5 6 → p 3 6 → p 3 4 → p 4 7 → False :=
  (h 2 5 6 3 4 7 (by decide)).1
theorem c2623 : ¬ p 2 7 → ¬ p 2 5 → ¬ p 5 6 → ¬ p 4 6 → ¬ p 3 4 → ¬ p 3 7 → False :=
  (h 2 5 6 4 3 7 (by decide)).2
theorem c2624 : p 2 7 → p 2 5 → p 5 6 → p 4 6 → p 3 4 → p 3 7 → False :=
  (h 2 5 6 4 3 7 (by decide)).1
theorem c2625 : ¬ p 2 6 → ¬ p 2 5 → ¬ p 5 7 → ¬ p 3 7 → ¬ p 3 4 → ¬ p 4 6 → False :=
  (h 2 5 7 3 4 6 (by decide)).2
theorem c2626 : p 2 6 → p 2 5 → p 5 7 → p 3 7 → p 3 4 → p 4 6 → False :=
  (h 2 5 7 3 4 6 (by decide)).1
theorem c2627 : ¬ p 2 6 → ¬ p 2 5 → ¬ p 5 7 → ¬ p 4 7 → ¬ p 3 4 → ¬ p 3 6 → False :=
  (h 2 5 7 4 3 6 (by decide)).2
theorem c2628 : p 2 6 → p 2 5 → p 5 7 → p 4 7 → p 3 4 → p 3 6 → False :=
  (h 2 5 7 4 3 6 (by decide)).1
theorem c2629 : ¬ p 2 7 → ¬ p 2 6 → ¬ p 3 6 → ¬ p 3 4 → ¬ p 4 5 → ¬ p 5 7 → False :=
  (h 2 6 3 4 5 7 (by decide)).2
theorem c2630 : p 2 7 → p 2 6 → p 3 6 → p 3 4 → p 4 5 → p 5 7 → False :=
  (h 2 6 3 4 5 7 (by decide)).1
theorem c2631 : ¬ p 2 7 → ¬ p 2 6 → ¬ p 3 6 → ¬ p 3 5 → ¬ p 4 5 → ¬ p 4 7 → False :=
  (h 2 6 3 5 4 7 (by decide)).2
theorem c2632 : p 2 7 → p 2 6 → p 3 6 → p 3 5 → p 4 5 → p 4 7 → False :=
  (h 2 6 3 5 4 7 (by decide)).1
theorem c2633 : ¬ p 2 7 → ¬ p 2 6 → ¬ p 4 6 → ¬ p 3 4 → ¬ p 3 5 → ¬ p 5 7 → False :=
  (h 2 6 4 3 5 7 (by decide)).2
theorem c2634 : p 2 7 → p 2 6 → p 4 6 → p 3 4 → p 3 5 → p 5 7 → False :=
  (h 2 6 4 3 5 7 (by decide)).1
theorem c2635 : ¬ p 2 7 → ¬ p 2 6 → ¬ p 4 6 → ¬ p 4 5 → ¬ p 3 5 → ¬ p 3 7 → False :=
  (h 2 6 4 5 3 7 (by decide)).2
theorem c2636 : p 2 7 → p 2 6 → p 4 6 → p 4 5 → p 3 5 → p 3 7 → False :=
  (h 2 6 4 5 3 7 (by decide)).1
theorem c2637 : ¬ p 2 7 → ¬ p 2 6 → ¬ p 5 6 → ¬ p 3 5 → ¬ p 3 4 → ¬ p 4 7 → False :=
  (h 2 6 5 3 4 7 (by decide)).2
theorem c2638 : p 2 7 → p 2 6 → p 5 6 → p 3 5 → p 3 4 → p 4 7 → False :=
  (h 2 6 5 3 4 7 (by decide)).1
theorem c2639 : ¬ p 2 7 → ¬ p 2 6 → ¬ p 5 6 → ¬ p 4 5 → ¬ p 3 4 → ¬ p 3 7 → False :=
  (h 2 6 5 4 3 7 (by decide)).2
theorem c2640 : p 2 7 → p 2 6 → p 5 6 → p 4 5 → p 3 4 → p 3 7 → False :=
  (h 2 6 5 4 3 7 (by decide)).1
theorem c2641 (_x7 : p 0 7) (_x10 : ¬ p 1 4) (_x11 : ¬ p 1 5) (_x15 : ¬ p 2 4) (_x14 : ¬ p 2 3) (_x19 : p 3 4) (_x20 : p 3 5) (_x21 : p 3 6) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 0 5 := fun t => c2022 h _x7 t _x26 _x21 _x19 _x25
  have h1 : ¬ p 0 3 := fun t => c1974 h _x7 t _x20 _x26 _x24 _x25
  exact c97 h h0 h1 _x14 _x15 _x10 _x11
theorem c2642 (_x5 : ¬ p 0 5) (_x10 : ¬ p 1 4) (_x9 : ¬ p 1 3) (_x11 : ¬ p 1 5) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x14 : ¬ p 2 3) (_x22 : p 3 7) (_x23 : p 4 5) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c97 h _x5 t _x14 _x15 _x10 _x11)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c471 h t _x5 _x11 _x9 _x14 _x17)
  exact c1986 h h1 h0 _x22 _x25 _x23 _x26
theorem c2643 (_x13 : p 1 7) (_x17 : ¬ p 2 6) (_x16 : ¬ p 2 5) (_x15 : ¬ p 2 4) (_x14 : ¬ p 2 3) (_x19 : p 3 4) (_x20 : p 3 5) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 1 5 := fun t => c2550 h _x13 t _x26 _x21 _x19 _x25
  have h1 : ¬ p 1 3 := fun t => c2502 h _x13 t _x20 _x26 _x24 _x25
  have h2 : ¬ p 1 4 := fun t => c2526 h _x13 t _x23 _x26 _x21 _x22
  have h3 : p 0 5 := Classical.byContradiction (fun t => c2642 h t h2 h1 h0 _x17 _x15 _x14 _x22 _x23 _x25 _x26)
  have h4 : ¬ p 0 4 := fun t => c2010 h h3 t _x25 _x22 _x21 _x26
  have h5 : ¬ p 0 3 := fun t => c1988 h h3 t _x22 _x25 _x24 _x26
  exact c99 h h4 h5 _x14 _x16 h0 h2
theorem c2644 (_x10 : ¬ p 1 4) (_x11 : ¬ p 1 5) (_x13 : ¬ p 1 7) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x14 : ¬ p 2 3) (_x19 : p 3 4) (_x20 : p 3 5) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 0 7 := fun t => c2641 h t _x10 _x11 _x15 _x14 _x19 _x20 _x21 _x24 _x25 _x26
  have h1 : p 0 3 := Classical.byContradiction (fun t => c337 h h0 t _x14 _x15 _x10 _x13)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c979 h h0 t _x17 _x15 _x10 _x13)
  exact c1986 h h2 h1 _x22 _x25 _x23 _x26
theorem c2645 (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x14 : ¬ p 2 3) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c1986 h t _x3 _x22 _x25 _x23 _x26
  have h1 : ¬ p 0 4 := fun t => c1992 h t _x3 _x22 _x27 _x26 _x24
  exact c235 h h0 h1 _x15 _x14 _x9 _x12
theorem c2646 (_x11 : ¬ p 1 5) (_x18 : p 2 7) (_x19 : p 3 4) (_x20 : p 3 5) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c2570 h _x18 t _x19 _x24 _x26 _x27
  have h1 : ¬ p 2 4 := fun t => c2594 h _x18 t _x19 _x21 _x26 _x27
  have h2 : ¬ p 2 5 := fun t => c2614 h _x18 t _x20 _x21 _x24 _x25
  have h3 : ¬ p 2 6 := fun t => c2630 h _x18 t _x21 _x19 _x23 _x27
  have h4 : ¬ p 1 7 := fun t => c2643 h t h3 h2 h1 h0 _x19 _x20 _x21 _x22 _x23 _x24 _x25 _x26
  have h5 : p 1 4 := Classical.byContradiction (fun t => c2644 h t _x11 h4 h3 h1 h0 _x19 _x20 _x21 _x22 _x23 _x24 _x25 _x26)
  have h6 : ¬ p 1 3 := fun t => c2520 h h5 t _x22 _x27 _x26 _x24
  have h7 : ¬ p 1 6 := fun t => c2528 h t h5 _x23 _x27 _x22 _x21
  have h8 : ¬ p 0 3 := fun t => c2645 h t h7 h6 h1 h0 _x22 _x23 _x24 _x25 _x26 _x27
  have h9 : p 0 4 := Classical.byContradiction (fun t => c91 h t h8 h6 _x11 h2 h1)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c451 h t h8 h6 h7 h3 h2)
  exact c2004 h h10 h9 _x24 _x21 _x22 _x27
theorem c2647 (_x18 : p 2 7) (_x19 : p 3 4) (_x20 : p 3 5) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c2570 h _x18 t _x19 _x24 _x26 _x27
  have h1 : ¬ p 2 4 := fun t => c2594 h _x18 t _x19 _x21 _x26 _x27
  have h2 : ¬ p 2 5 := fun t => c2614 h _x18 t _x20 _x21 _x24 _x25
  have h3 : ¬ p 2 6 := fun t => c2630 h _x18 t _x21 _x19 _x23 _x27
  have h4 : p 1 5 := Classical.byContradiction (fun t => c2646 h t _x18 _x19 _x20 _x21 _x22 _x23 _x24 _x25 _x26 _x27)
  have h5 : ¬ p 1 4 := fun t => c2538 h h4 t _x25 _x22 _x21 _x26
  have h6 : ¬ p 1 3 := fun t => c2516 h h4 t _x22 _x25 _x24 _x26
  have h7 : ¬ p 1 6 := fun t => c2548 h t h4 _x23 _x25 _x22 _x21
  have h8 : ¬ p 0 3 := fun t => c2645 h t h7 h6 h1 h0 _x22 _x23 _x24 _x25 _x26 _x27
  have h9 : p 0 5 := Classical.byContradiction (fun t => c89 h t h8 h6 h5 h1 h2)
  have h10 : p 0 4 := Classical.byContradiction (fun t => c211 h t h8 h6 h7 h3 h1)
  exact c2010 h h9 h10 _x25 _x22 _x21 _x26
theorem c2648 (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x10 : ¬ p 1 4) (_x14 : ¬ p 2 3) (_x15 : ¬ p 2 4) (_x18 : ¬ p 2 7) (_x19 : p 3 4) (_x20 : p 3 5) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 0 4 := fun t => c1998 h _x7 t _x23 _x26 _x21 _x22
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2641 h _x7 _x10 t _x15 _x14 _x19 _x20 _x21 _x24 _x25 _x26)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c339 h h0 _x3 _x14 _x18 t _x10)
  exact c2546 h h2 h1 _x23 _x24 _x21 _x22
theorem c2649 (_x3 : ¬ p 0 3) (_x10 : ¬ p 1 4) (_x26 : p 5 6) (_x14 : ¬ p 2 3) (_x15 : ¬ p 2 4) (_x18 : ¬ p 2 7) (_x19 : p 3 4) (_x20 : p 3 5) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c2648 h t _x3 _x10 _x14 _x15 _x18 _x19 _x20 _x21 _x22 _x23 _x24 _x25 _x26
  have h1 : p 1 7 := Classical.byContradiction (fun t => c337 h h0 _x3 _x14 _x15 _x10 t)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c329 h h0 _x3 t _x10 _x15 _x18)
  exact c2502 h h1 h2 _x20 _x26 _x24 _x25
theorem c2650 (_x10 : ¬ p 1 4) (_x14 : ¬ p 2 3) (_x15 : ¬ p 2 4) (_x19 : p 3 4) (_x20 : p 3 5) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c2647 h t _x19 _x20 _x21 _x22 _x23 _x24 _x25 _x26 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c2649 h t _x10 _x26 _x14 _x15 h0 _x19 _x20 _x21 _x22 _x23 _x24 _x25)
  have h2 : ¬ p 0 6 := fun t => c1986 h t h1 _x22 _x25 _x23 _x26
  have h3 : ¬ p 0 5 := fun t => c1988 h t h1 _x22 _x25 _x24 _x26
  have h4 : ¬ p 0 7 := fun t => c1978 h t h1 _x21 _x24 _x23 _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c975 h h4 h2 t _x10 _x15 h0)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c903 h h4 h3 t _x10 _x15 h0)
  exact c2554 h h5 h6 _x27 _x22 _x19 _x24
theorem c2651 (_x14 : ¬ p 2 3) (_x15 : ¬ p 2 4) (_x19 : p 3 4) (_x20 : p 3 5) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c2647 h t _x19 _x20 _x21 _x22 _x23 _x24 _x25 _x26 _x27
  have h1 : p 1 4 := Classical.byContradiction (fun t => c2650 h t _x14 _x15 _x19 _x20 _x21 _x22 _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 1 3 := fun t => c2520 h h1 t _x22 _x27 _x26 _x24
  have h3 : ¬ p 1 5 := fun t => c2532 h t h1 _x24 _x21 _x22 _x27
  have h4 : ¬ p 1 7 := fun t => c2526 h t h1 _x23 _x26 _x21 _x22
  have h5 : ¬ p 1 6 := fun t => c2528 h t h1 _x23 _x27 _x22 _x21
  have h6 : ¬ p 0 3 := fun t => c2645 h t h5 h2 _x15 _x14 _x22 _x23 _x24 _x25 _x26 _x27
  have h7 : p 0 6 := Classical.byContradiction (fun t => c651 h t h6 _x14 h0 h4 h5)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c579 h t h6 _x14 h0 h4 h3)
  exact c2026 h h7 h8 _x27 _x22 _x19 _x24
theorem c2652 (_x3 : ¬ p 0 3) (_x13 : ¬ p 1 7) (_x11 : ¬ p 1 5) (_x9 : ¬ p 1 3) (_x16 : ¬ p 2 5) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x19 : p 3 4) (_x22 : p 3 7) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c449 h t _x3 _x9 _x11 _x16 _x17)
  have h1 : p 0 5 := Classical.byContradiction (fun t => c571 h t _x3 _x9 _x13 _x18 _x16)
  exact c2026 h h0 h1 _x27 _x22 _x19 _x24
theorem c2653 (_x10 : p 1 4) (_x14 : p 2 3) (_x18 : ¬ p 2 7) (_x19 : p 3 4) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 5 := fun t => c2588 h t _x14 _x22 _x25 _x24 _x26
  have h1 : ¬ p 2 6 := fun t => c2586 h t _x14 _x22 _x25 _x23 _x26
  have h2 : ¬ p 1 3 := fun t => c2520 h _x10 t _x22 _x27 _x26 _x24
  have h3 : ¬ p 1 5 := fun t => c2532 h t _x10 _x24 _x21 _x22 _x27
  have h4 : ¬ p 1 7 := fun t => c2526 h t _x10 _x23 _x26 _x21 _x22
  have h5 : p 0 3 := Classical.byContradiction (fun t => c2652 h t h4 h3 h2 h0 h1 _x18 _x19 _x22 _x24 _x27)
  have h6 : ¬ p 0 6 := fun t => c1986 h t h5 _x22 _x25 _x23 _x26
  have h7 : ¬ p 0 7 := fun t => c1978 h t h5 _x21 _x24 _x23 _x27
  exact c1051 h h7 h6 h1 h0 h3 h4
theorem c2654 (_x3 : p 0 3) (_x10 : ¬ p 1 4) (_x16 : ¬ p 2 5) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x19 : p 3 4) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c1986 h t _x3 _x22 _x25 _x23 _x26
  have h1 : ¬ p 0 5 := fun t => c1988 h t _x3 _x22 _x25 _x24 _x26
  have h2 : p 1 6 := Classical.byContradiction (fun t => c787 h h0 h1 _x16 _x15 _x10 t)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c783 h h0 h1 t _x10 _x15 _x17)
  exact c2554 h h2 h3 _x27 _x22 _x19 _x24
theorem c2655 (_x9 : ¬ p 1 3) (_x3 : ¬ p 0 3) (_x10 : ¬ p 1 4) (_x16 : ¬ p 2 5) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x19 : p 3 4) (_x22 : p 3 7) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c209 h t _x3 _x9 _x10 _x15 _x17)
  have h1 : p 0 5 := Classical.byContradiction (fun t => c89 h t _x3 _x9 _x10 _x15 _x16)
  exact c2026 h h0 h1 _x27 _x22 _x19 _x24
theorem c2656 (_x6 : p 0 6) (_x13 : ¬ p 1 7) (_x12 : ¬ p 1 6) (_x16 : ¬ p 2 5) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x20 : p 3 5) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 5 := fun t => c2026 h _x6 t _x27 _x22 _x19 _x24
  have h1 : ¬ p 0 7 := fun t => c2032 h t _x6 _x21 _x20 _x23 _x25
  exact c1033 h h1 h0 _x16 _x17 _x12 _x13
theorem c2657 (_x15 : ¬ p 2 4) (_x19 : p 3 4) (_x20 : p 3 5) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c2647 h t _x19 _x20 _x21 _x22 _x23 _x24 _x25 _x26 _x27
  have h1 : p 2 3 := Classical.byContradiction (fun t => c2651 h t _x15 _x19 _x20 _x21 _x22 _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 2 6 := fun t => c2586 h t h1 _x22 _x25 _x23 _x26
  have h3 : ¬ p 2 5 := fun t => c2588 h t h1 _x22 _x25 _x24 _x26
  have h4 : ¬ p 1 4 := fun t => c2653 h t h1 h0 _x19 _x21 _x22 _x23 _x24 _x25 _x26 _x27
  have h5 : ¬ p 0 3 := fun t => c2654 h t h4 h3 h2 _x15 _x19 _x22 _x23 _x24 _x25 _x26 _x27
  have h6 : p 1 3 := Classical.byContradiction (fun t => c2655 h t h5 h4 h3 h2 _x15 _x19 _x22 _x24 _x27)
  have h7 : ¬ p 1 6 := fun t => c2514 h t h6 _x22 _x25 _x23 _x26
  have h8 : ¬ p 1 7 := fun t => c2506 h t h6 _x21 _x24 _x23 _x27
  have h9 : ¬ p 0 6 := fun t => c2656 h t h8 h7 h3 h2 _x19 _x20 _x21 _x22 _x23 _x24 _x25 _x27
  have h10 : p 0 5 := Classical.byContradiction (fun t => c787 h h9 t h3 _x15 h4 h7)
  have h11 : p 0 4 := Classical.byContradiction (fun t => c963 h h9 t _x15 h0 h8 h7)
  exact c2010 h h10 h11 _x25 _x22 _x21 _x26
theorem c2658 (_x9 : p 1 3) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x17 : ¬ p 2 6) (_x14 : ¬ p 2 3) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 6 := fun t => c2514 h t _x9 _x22 _x25 _x23 _x26
  have h1 : ¬ p 1 4 := fun t => c2520 h t _x9 _x22 _x27 _x26 _x24
  exact c219 h _x4 _x3 _x14 _x17 h0 h1
theorem c2659 (_x5 : p 0 5) (_x6 : ¬ p 0 6) (_x16 : ¬ p 2 5) (_x17 : ¬ p 2 6) (_x14 : ¬ p 2 3) (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c2010 h _x5 t _x25 _x22 _x21 _x26
  have h1 : ¬ p 0 3 := fun t => c1988 h _x5 t _x22 _x25 _x24 _x26
  have h2 : ¬ p 0 7 := fun t => c2018 h t _x5 _x23 _x24 _x21 _x22
  have h3 : ¬ p 1 3 := fun t => c2658 h t h1 h0 _x17 _x14 _x22 _x23 _x24 _x25 _x26 _x27
  have h4 : p 1 4 := Classical.byContradiction (fun t => c231 h _x6 h0 t h3 _x14 _x17)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c569 h h2 h1 h3 t _x16 _x18)
  exact c2532 h h5 h4 _x24 _x21 _x22 _x27
theorem c2660 (_x9 : ¬ p 1 3) (_x5 : ¬ p 0 5) (_x6 : ¬ p 0 6) (_x16 : ¬ p 2 5) (_x17 : ¬ p 2 6) (_x14 : ¬ p 2 3) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x25 : p 4 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c471 h _x6 _x5 t _x9 _x14 _x17)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c475 h _x6 _x5 _x16 _x14 _x9 t)
  exact c2548 h h1 h0 _x23 _x25 _x22 _x21
theorem c2661 (_x6 : ¬ p 0 6) (_x16 : ¬ p 2 5) (_x27 : p 5 7) (_x17 : ¬ p 2 6) (_x14 : ¬ p 2 3) (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 0 5 := fun t => c2659 h t _x6 _x16 _x17 _x14 _x18 _x21 _x22 _x23 _x24 _x25 _x26 _x27
  have h1 : p 1 3 := Classical.byContradiction (fun t => c2660 h t h0 _x6 _x16 _x17 _x14 _x21 _x22 _x23 _x25)
  have h2 : ¬ p 1 6 := fun t => c2514 h t h1 _x22 _x25 _x23 _x26
  have h3 : ¬ p 1 7 := fun t => c2506 h t h1 _x21 _x24 _x23 _x27
  exact c1035 h _x6 h0 _x16 _x18 h3 h2
theorem c2662 (_x19 : p 3 4) (_x20 : p 3 5) (_x27 : p 5 7) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 2 7 := fun t => c2647 h t _x19 _x20 _x21 _x22 _x23 _x24 _x25 _x26 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c2657 h t _x19 _x20 _x21 _x22 _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 2 3 := fun t => c2584 h h1 t _x21 _x26 _x27 _x25
  have h3 : ¬ p 2 6 := fun t => c2596 h t h1 _x19 _x22 _x27 _x26
  have h4 : ¬ p 2 5 := fun t => c2604 h t h1 _x24 _x21 _x22 _x27
  have h5 : p 0 6 := Classical.byContradiction (fun t => c2661 h t h4 _x27 h3 h2 h0 _x21 _x22 _x23 _x24 _x25 _x26)
  have h6 : ¬ p 0 5 := fun t => c2026 h h5 t _x27 _x22 _x19 _x24
  have h7 : ¬ p 0 3 := fun t => c1976 h h5 t _x20 _x27 _x25 _x24
  have h8 : ¬ p 0 4 := fun t => c2000 h h5 t _x23 _x27 _x22 _x21
  have h9 : ¬ p 0 7 := fun t => c2032 h t h5 _x21 _x20 _x23 _x25
  have h10 : ¬ p 1 3 := fun t => c2658 h t h7 h8 h3 h2 _x22 _x23 _x24 _x25 _x26 _x27
  have h11 : p 1 5 := Classical.byContradiction (fun t => c591 h h9 h6 t h10 h2 h0)
  have h12 : p 1 4 := Classical.byContradiction (fun t => c351 h h9 h8 t h10 h2 h0)
  exact c2538 h h11 h12 _x25 _x22 _x21 _x26
theorem c2663 (_x15 : p 2 4) (_x9 : ¬ p 1 3) (_x5 : ¬ p 0 5) (_x17 : ¬ p 2 6) (_x14 : ¬ p 2 3) (_x20 : p 3 5) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c2598 h t _x15 _x23 _x26 _x21 _x22
  have h1 : ¬ p 2 5 := fun t => c2604 h t _x15 _x24 _x21 _x22 _x27
  have h2 : p 0 6 := Classical.byContradiction (fun t => c2661 h t h1 _x27 _x17 _x14 h0 _x21 _x22 _x23 _x24 _x25 _x26)
  have h3 : ¬ p 0 3 := fun t => c1976 h h2 t _x20 _x27 _x25 _x24
  have h4 : ¬ p 0 4 := fun t => c2000 h h2 t _x23 _x27 _x22 _x21
  have h5 : p 1 7 := Classical.byContradiction (fun t => c571 h _x5 h3 _x9 t h0 h1)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c111 h _x5 h4 t _x9 _x14 h1)
  exact c2526 h h5 h6 _x23 _x26 _x21 _x22
theorem c2664 (_x6 : p 0 6) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x5 : ¬ p 0 5) (_x17 : ¬ p 2 6) (_x14 : ¬ p 2 3) (_x20 : p 3 5) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c1976 h _x6 t _x20 _x27 _x25 _x24
  have h1 : ¬ p 0 4 := fun t => c2000 h _x6 t _x23 _x27 _x22 _x21
  have h2 : p 1 6 := Classical.byContradiction (fun t => c211 h h1 h0 _x9 t _x17 _x15)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c115 h _x5 h1 _x15 _x14 _x9 t)
  exact c2548 h h2 h3 _x23 _x25 _x22 _x21
theorem c2665 (_x9 : ¬ p 1 3) (_x5 : ¬ p 0 5) (_x17 : ¬ p 2 6) (_x14 : ¬ p 2 3) (_x20 : p 3 5) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c2662 h t _x20 _x27 _x21 _x22 _x23 _x24 _x25 _x26
  have h1 : ¬ p 2 4 := fun t => c2663 h t _x9 _x5 _x17 _x14 _x20 _x21 _x22 _x23 _x24 _x25 _x26 _x27
  have h2 : ¬ p 0 6 := fun t => c2664 h t h1 _x9 _x5 _x17 _x14 _x20 _x21 _x22 _x23 _x24 _x25 _x27
  have h3 : p 2 5 := Classical.byContradiction (fun t => c2660 h _x9 _x5 h2 t _x17 _x14 _x21 _x22 _x23 _x25)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c471 h h2 _x5 t _x9 _x14 _x17)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c137 h h2 t _x9 h0 h1 _x17)
  have h6 : ¬ p 2 7 := fun t => c2614 h t h3 _x20 _x21 _x24 _x25
  have h7 : ¬ p 1 7 := fun t => c2546 h t h4 _x23 _x24 _x21 _x22
  have h8 : ¬ p 0 3 := fun t => c1208 h t h5 h4 _x23 _x25 _x22
  have h9 : ¬ p 0 4 := fun t => c1084 h t h5 h4 _x20 _x21 _x24
  exact c331 h h9 h8 _x9 h7 h6 h1
theorem c2666 (_x5 : ¬ p 0 5) (_x17 : ¬ p 2 6) (_x14 : ¬ p 2 3) (_x20 : p 3 5) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c2662 h t _x20 _x27 _x21 _x22 _x23 _x24 _x25 _x26
  have h1 : p 1 3 := Classical.byContradiction (fun t => c2665 h t _x5 _x17 _x14 _x20 _x21 _x22 _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 1 6 := fun t => c2514 h t h1 _x22 _x25 _x23 _x26
  have h3 : ¬ p 1 5 := fun t => c2516 h t h1 _x22 _x25 _x24 _x26
  have h4 : ¬ p 1 4 := fun t => c2520 h t h1 _x22 _x27 _x26 _x24
  have h5 : ¬ p 1 7 := fun t => c2506 h t h1 _x21 _x24 _x23 _x27
  have h6 : p 0 3 := Classical.byContradiction (fun t => c459 h _x5 t _x14 _x17 h2 h3)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c65 h _x5 t _x14 h0 h4 h3)
  have h8 : ¬ p 0 6 := fun t => c1986 h t h6 _x22 _x25 _x23 _x26
  have h9 : ¬ p 2 7 := fun t => c1676 h h6 h7 t _x25 _x23 _x20
  have h10 : ¬ p 2 5 := fun t => c1544 h h6 h7 t _x23 _x24 _x21
  exact c1035 h h8 _x5 h10 h9 h5 h2
theorem c2667 (_x17 : ¬ p 2 6) (_x14 : ¬ p 2 3) (_x27 : p 5 7) (_x20 : p 3 5) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c2666 h t _x17 _x14 _x20 _x21 _x22 _x23 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 0 4 := fun t => c2010 h h0 t _x25 _x22 _x21 _x26
  have h2 : ¬ p 0 3 := fun t => c1988 h h0 t _x22 _x25 _x24 _x26
  have h3 : ¬ p 0 7 := fun t => c2018 h t h0 _x23 _x24 _x21 _x22
  have h4 : ¬ p 0 6 := fun t => c2020 h t h0 _x23 _x25 _x22 _x21
  have h5 : ¬ p 1 3 := fun t => c2658 h t h2 h1 _x17 _x14 _x22 _x23 _x24 _x25 _x26 _x27
  have h6 : p 1 7 := Classical.byContradiction (fun t => c667 h h3 h4 _x17 _x14 h5 t)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c231 h h4 h1 t h5 _x14 _x17)
  exact c2526 h h6 h7 _x23 _x26 _x21 _x22
theorem c2668 (_x9 : ¬ p 1 3) (_x6 : ¬ p 0 6) (_x7 : ¬ p 0 7) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x18 : ¬ p 2 7) (_x15 : ¬ p 2 4) (_x14 : ¬ p 2 3) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c235 h _x6 _x4 _x15 _x14 _x9 t)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c329 h _x7 _x3 _x9 t _x15 _x18)
  exact c2528 h h0 h1 _x23 _x27 _x22 _x21
theorem c2669 (_x5 : p 0 5) (_x18 : ¬ p 2 7) (_x17 : p 2 6) (_x14 : ¬ p 2 3) (_x19 : ¬ p 3 4) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c2600 h _x17 t _x23 _x27 _x22 _x21
  have h1 : ¬ p 0 4 := fun t => c2010 h _x5 t _x25 _x22 _x21 _x26
  have h2 : ¬ p 0 3 := fun t => c1988 h _x5 t _x22 _x25 _x24 _x26
  have h3 : ¬ p 0 7 := fun t => c2018 h t _x5 _x23 _x24 _x21 _x22
  have h4 : ¬ p 0 6 := fun t => c2020 h t _x5 _x23 _x25 _x22 _x21
  have h5 : p 1 3 := Classical.byContradiction (fun t => c2668 h t h4 h3 h2 h1 _x18 h0 _x14 _x21 _x22 _x23 _x27)
  have h6 : ¬ p 1 2 := fun t => c2368 h h5 t _x17 _x26 _x27 _x22
  have h7 : ¬ p 1 4 := fun t => c2520 h t h5 _x22 _x27 _x26 _x24
  exact c341 h h3 h2 _x19 h7 h6 _x18
theorem c2670 (_x9 : p 1 3) (_x5 : ¬ p 0 5) (_x15 : ¬ p 2 4) (_x17 : p 2 6) (_x14 : ¬ p 2 3) (_x19 : ¬ p 3 4) (_x22 : p 3 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c2368 h _x9 t _x17 _x26 _x27 _x22
  have h1 : ¬ p 1 5 := fun t => c2516 h t _x9 _x22 _x25 _x24 _x26
  have h2 : p 0 4 := Classical.byContradiction (fun t => c119 h _x5 t _x19 _x14 h0 h1)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c103 h _x5 t _x19 _x15 h0 h1)
  exact c1992 h h2 h3 _x22 _x27 _x26 _x24
theorem c2671 (_x3 : p 0 3) (_x1 : p 0 1) (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x14 : ¬ p 2 3) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c2645 h _x3 t _x9 _x15 _x14 _x22 _x23 _x24 _x25 _x26 _x27)
  exact c1384 h _x3 _x1 h0 _x26 _x27 _x22
theorem c2672 (_x14 : ¬ p 2 3) (_x20 : p 3 5) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c2662 h t _x20 _x27 _x21 _x22 _x23 _x24 _x25 _x26
  have h1 : p 2 6 := Classical.byContradiction (fun t => c2667 h t _x14 _x27 _x20 _x21 _x22 _x23 _x24 _x25 _x26)
  have h2 : ¬ p 2 4 := fun t => c2600 h h1 t _x23 _x27 _x22 _x21
  have h3 : ¬ p 2 5 := fun t => c2616 h h1 t _x20 _x22 _x25 _x24
  have h4 : ¬ p 2 7 := fun t => c2632 h t h1 _x21 _x20 _x23 _x25
  have h5 : ¬ p 0 5 := fun t => c2669 h t h4 h1 _x14 h0 _x21 _x22 _x23 _x24 _x25 _x26 _x27
  have h6 : ¬ p 1 3 := fun t => c2670 h t h5 h2 h1 _x14 h0 _x22 _x24 _x25 _x26 _x27
  have h7 : p 0 1 := Classical.byContradiction (fun t => c17 h h5 t h6 h0 h2 h3)
  have h8 : ¬ p 0 3 := fun t => c2671 h t h7 h6 h2 _x14 _x22 _x23 _x24 _x25 _x26 _x27
  have h9 : p 1 7 := Classical.byContradiction (fun t => c571 h h5 h8 h6 t h4 h3)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c89 h h5 h8 h6 t h2 h3)
  exact c2526 h h9 h10 _x23 _x26 _x21 _x22
theorem c2673 (_x3 : ¬ p 0 3) (_x9 : ¬ p 1 3) (_x5 : ¬ p 0 5) (_x18 : ¬ p 2 7) (_x15 : ¬ p 2 4) (_x16 : ¬ p 2 5) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x26 : p 5 6) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c571 h _x5 _x3 _x9 t _x18 _x16)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c89 h _x5 _x3 _x9 t _x15 _x16)
  exact c2526 h h0 h1 _x23 _x26 _x21 _x22
theorem c2674 (_x9 : ¬ p 1 3) (_x5 : ¬ p 0 5) (_x18 : ¬ p 2 7) (_x15 : ¬ p 2 4) (_x16 : ¬ p 2 5) (_x19 : ¬ p 3 4) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c17 h _x5 t _x9 _x19 _x15 _x16)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c2673 h t _x9 _x5 _x18 _x15 _x16 _x21 _x22 _x23 _x26)
  have h2 : ¬ p 0 6 := fun t => c1986 h t h1 _x22 _x25 _x23 _x26
  have h3 : ¬ p 1 6 := fun t => c1384 h h1 h0 t _x26 _x27 _x22
  have h4 : ¬ p 1 7 := fun t => c1392 h h1 h0 t _x27 _x26 _x21
  exact c1035 h h2 _x5 _x16 _x18 h4 h3
theorem c2675 (_x5 : ¬ p 0 5) (_x20 : p 3 5) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2672 h t _x20 _x21 _x22 _x23 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 2 7 := fun t => c2578 h t h0 _x21 _x24 _x23 _x27
  have h2 : ¬ p 2 4 := fun t => c2592 h t h0 _x22 _x27 _x26 _x24
  have h3 : ¬ p 2 5 := fun t => c2588 h t h0 _x22 _x25 _x24 _x26
  have h4 : ¬ p 2 6 := fun t => c2586 h t h0 _x22 _x25 _x23 _x26
  have h5 : ¬ p 3 4 := fun t => c2662 h t _x20 _x27 _x21 _x22 _x23 _x24 _x25 _x26
  have h6 : p 1 3 := Classical.byContradiction (fun t => c2674 h t _x5 h1 h2 h3 h5 _x21 _x22 _x23 _x25 _x26 _x27)
  have h7 : ¬ p 1 6 := fun t => c2514 h t h6 _x22 _x25 _x23 _x26
  have h8 : ¬ p 1 5 := fun t => c2516 h t h6 _x22 _x25 _x24 _x26
  have h9 : p 0 4 := Classical.byContradiction (fun t => c771 h _x5 t h2 h4 h7 h8)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1029 h t _x5 h8 h7 h4 h1)
  exact c1998 h h10 h9 _x23 _x26 _x21 _x22
theorem c2676 (_x9 : p 1 3) (_x20 : p 3 5) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c2675 h t _x20 _x21 _x22 _x23 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 0 7 := fun t => c2018 h t h0 _x23 _x24 _x21 _x22
  have h2 : ¬ p 0 4 := fun t => c2010 h h0 t _x25 _x22 _x21 _x26
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2672 h t _x20 _x21 _x22 _x23 _x24 _x25 _x26 _x27)
  have h4 : ¬ p 2 4 := fun t => c2592 h t h3 _x22 _x27 _x26 _x24
  have h5 : ¬ p 2 6 := fun t => c2586 h t h3 _x22 _x25 _x23 _x26
  have h6 : ¬ p 1 6 := fun t => c2514 h t _x9 _x22 _x25 _x23 _x26
  have h7 : ¬ p 1 7 := fun t => c2506 h t _x9 _x21 _x24 _x23 _x27
  exact c961 h h1 h2 h4 h5 h6 h7
theorem c2677 (_x20 : p 3 5) (_x21 : p 3 6) (_x27 : p 5 7) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c2672 h t _x20 _x21 _x22 _x23 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 2 5 := fun t => c2588 h t h0 _x22 _x25 _x24 _x26
  have h2 : ¬ p 2 4 := fun t => c2592 h t h0 _x22 _x27 _x26 _x24
  have h3 : ¬ p 2 7 := fun t => c2578 h t h0 _x21 _x24 _x23 _x27
  have h4 : p 0 5 := Classical.byContradiction (fun t => c2675 h t _x20 _x21 _x22 _x23 _x24 _x25 _x26 _x27)
  have h5 : ¬ p 0 4 := fun t => c2010 h h4 t _x25 _x22 _x21 _x26
  have h6 : ¬ p 0 3 := fun t => c1988 h h4 t _x22 _x25 _x24 _x26
  have h7 : ¬ p 0 7 := fun t => c2018 h t h4 _x23 _x24 _x21 _x22
  have h8 : ¬ p 1 3 := fun t => c2676 h t _x20 _x21 _x22 _x23 _x24 _x25 _x26 _x27
  have h9 : p 1 5 := Classical.byContradiction (fun t => c91 h h5 h6 h8 t h1 h2)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c329 h h7 h6 h8 t h2 h3)
  exact c2538 h h9 h10 _x25 _x22 _x21 _x26
theorem c2678 (_x12 : ¬ p 1 6) (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x22 : p 3 7) (_x23 : p 4 5) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c211 h _x4 _x3 _x9 _x12 t _x15)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c235 h _x6 _x4 _x15 t _x9 _x12)
  exact c2586 h h0 h1 _x22 _x25 _x23 _x26
theorem c2679 (_x5 : p 0 5) (_x4 : ¬ p 0 4) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c2677 h t _x21 _x27 _x22 _x23 _x24 _x25 _x26
  have h1 : ¬ p 0 3 := fun t => c1988 h _x5 t _x22 _x25 _x24 _x26
  have h2 : ¬ p 0 6 := fun t => c2020 h t _x5 _x23 _x25 _x22 _x21
  have h3 : p 1 6 := Classical.byContradiction (fun t => c2678 h t h2 h1 _x4 _x15 _x9 _x22 _x23 _x25 _x26)
  have h4 : ¬ p 1 4 := fun t => c2528 h h3 t _x23 _x27 _x22 _x21
  have h5 : ¬ p 1 5 := fun t => c2548 h h3 t _x23 _x25 _x22 _x21
  have h6 : ¬ p 0 1 := fun t => c1452 h _x5 t h3 _x24 _x25 _x27
  have h7 : p 2 5 := Classical.byContradiction (fun t => c27 h h1 h6 h4 _x15 t h0)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c41 h _x4 h6 h5 h0 t _x15)
  exact c2580 h h7 h8 _x21 _x24 _x25 _x27
theorem c2680 (_x14 : p 2 3) (_x7 : ¬ p 0 7) (_x8 : p 1 2) (_x5 : ¬ p 0 5) (_x15 : ¬ p 2 4) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 5 := fun t => c2588 h t _x14 _x22 _x25 _x24 _x26
  have h1 : ¬ p 1 4 := fun t => c2172 h t _x8 _x14 _x22 _x27 _x23
  have h2 : ¬ p 1 7 := fun t => c2282 h t _x8 _x14 _x21 _x24 _x25
  exact c907 h _x7 _x5 h0 _x15 h1 h2
theorem c2681 (_x7 : ¬ p 0 7) (_x4 : ¬ p 0 4) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c2677 h t _x21 _x27 _x22 _x23 _x24 _x25 _x26
  have h1 : ¬ p 0 5 := fun t => c2679 h t _x4 _x15 _x9 _x21 _x22 _x23 _x24 _x25 _x26 _x27
  have h2 : p 1 2 := Classical.byContradiction (fun t => c113 h h1 _x4 _x15 t _x9 h0)
  have h3 : ¬ p 2 3 := fun t => c2680 h t _x7 h2 h1 _x15 _x21 _x22 _x23 _x24 _x25 _x26 _x27
  have h4 : p 1 5 := Classical.byContradiction (fun t => c115 h h1 _x4 _x15 h3 _x9 t)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c355 h _x7 _x4 _x15 h3 _x9 t)
  exact c2546 h h5 h4 _x23 _x24 _x21 _x22
theorem c2682 (_x11 : p 1 5) (_x7 : p 0 7) (_x8 : p 1 2) (_x5 : ¬ p 0 5) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x20 : ¬ p 3 5) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 1 4 := fun t => c2538 h _x11 t _x25 _x22 _x21 _x26
  have h1 : ¬ p 0 2 := fun t => c846 h _x7 t _x8 _x11 _x23 _x25
  exact c69 h _x5 h1 _x15 h0 _x9 _x20
theorem c2683 (_x4 : ¬ p 0 4) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c2677 h t _x21 _x27 _x22 _x23 _x24 _x25 _x26
  have h1 : ¬ p 0 5 := fun t => c2679 h t _x4 _x15 _x9 _x21 _x22 _x23 _x24 _x25 _x26 _x27
  have h2 : p 1 2 := Classical.byContradiction (fun t => c113 h h1 _x4 _x15 t _x9 h0)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c2681 h t _x4 _x15 _x9 _x21 _x22 _x23 _x24 _x25 _x26 _x27)
  have h4 : ¬ p 0 3 := fun t => c1982 h h3 t _x21 _x26 _x23 _x25
  have h5 : ¬ p 1 5 := fun t => c2682 h t h3 h2 h1 _x15 _x9 h0 _x21 _x22 _x23 _x25 _x26
  have h6 : p 2 5 := Classical.byContradiction (fun t => c91 h _x4 h4 _x9 h5 t _x15)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c115 h h1 _x4 _x15 t _x9 h5)
  exact c2580 h h6 h7 _x21 _x24 _x25 _x27
theorem c2684 (_x14 : p 2 3) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c2683 h t _x15 _x9 _x21 _x22 _x23 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 0 6 := fun t => c2000 h t h0 _x23 _x27 _x22 _x21
  have h2 : ¬ p 0 7 := fun t => c1998 h t h0 _x23 _x26 _x21 _x22
  have h3 : ¬ p 0 5 := fun t => c2004 h t h0 _x24 _x21 _x22 _x27
  have h4 : ¬ p 3 5 := fun t => c2677 h t _x21 _x27 _x22 _x23 _x24 _x25 _x26
  have h5 : ¬ p 2 6 := fun t => c2586 h t _x14 _x22 _x25 _x23 _x26
  have h6 : ¬ p 1 2 := fun t => c2680 h _x14 h2 t h3 _x15 _x21 _x22 _x23 _x24 _x25 _x26 _x27
  exact c477 h h1 h3 h4 _x9 h6 h5
theorem c2685 (_x8 : ¬ p 1 2) (_x14 : ¬ p 2 3) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x20 : ¬ p 3 5) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 7 := fun t => c1998 h t _x4 _x23 _x26 _x21 _x22
  have h1 : ¬ p 0 5 := fun t => c2004 h t _x4 _x24 _x21 _x22 _x27
  have h2 : ¬ p 0 3 := fun t => c1992 h _x4 t _x22 _x27 _x26 _x24
  have h3 : p 2 7 := Classical.byContradiction (fun t => c597 h h0 h1 _x20 _x9 _x8 t)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c599 h h0 h1 _x20 _x14 _x8 t)
  have h5 : ¬ p 2 5 := fun t => c2618 h h3 t _x23 _x24 _x21 _x22
  have h6 : ¬ p 1 4 := fun t => c2526 h h4 t _x23 _x26 _x21 _x22
  have h7 : ¬ p 0 1 := fun t => c1464 h _x4 t h4 _x27 _x26 _x24
  exact c27 h h2 h7 h6 _x15 h5 _x20
theorem c2686 (_x16 : ¬ p 2 5) (_x14 : ¬ p 2 3) (_x6 : ¬ p 0 6) (_x7 : ¬ p 0 7) (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c2660 h _x9 _x5 _x6 _x16 t _x14 _x21 _x22 _x23 _x25)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c89 h _x5 _x3 _x9 t _x15 _x16)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c2673 h _x3 _x9 _x5 t _x15 _x16 _x21 _x22 _x23 _x26)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c595 h _x7 _x5 _x16 _x14 _x9 t)
  exact c2454 h h3 h1 _x23 _x26 h0 h2
theorem c2687 (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c2677 h t _x21 _x27 _x22 _x23 _x24 _x25 _x26
  have h1 : p 0 4 := Classical.byContradiction (fun t => c2683 h t _x15 _x9 _x21 _x22 _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 0 3 := fun t => c1992 h h1 t _x22 _x27 _x26 _x24
  have h3 : ¬ p 0 5 := fun t => c2004 h t h1 _x24 _x21 _x22 _x27
  have h4 : ¬ p 0 7 := fun t => c1998 h t h1 _x23 _x26 _x21 _x22
  have h5 : ¬ p 0 6 := fun t => c2000 h t h1 _x23 _x27 _x22 _x21
  have h6 : ¬ p 2 3 := fun t => c2684 h t _x15 _x9 _x21 _x22 _x23 _x24 _x25 _x26 _x27
  have h7 : p 1 2 := Classical.byContradiction (fun t => c2685 h t h6 h1 _x15 _x9 h0 _x21 _x22 _x23 _x24 _x26 _x27)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c2686 h t h6 h5 h4 h3 h2 _x15 _x9 _x21 _x22 _x23 _x25 _x26)
  have h9 : ¬ p 2 7 := fun t => c2618 h t h8 _x23 _x24 _x21 _x22
  have h10 : ¬ p 2 6 := fun t => c2620 h t h8 _x23 _x25 _x22 _x21
  have h11 : ¬ p 1 6 := fun t => c2360 h t h7 h8 _x27 _x22 _x21
  exact c645 h h4 h2 _x9 h11 h10 h9
theorem c2688 (_x9 : ¬ p 1 3) (_x21 : p 3 6) (_x27 : p 5 7) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c2687 h t _x9 _x21 _x22 _x23 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 2 3 := fun t => c2584 h h0 t _x21 _x26 _x27 _x25
  have h2 : ¬ p 2 7 := fun t => c2598 h t h0 _x23 _x26 _x21 _x22
  have h3 : ¬ p 2 6 := fun t => c2600 h t h0 _x23 _x27 _x22 _x21
  have h4 : ¬ p 2 5 := fun t => c2604 h t h0 _x24 _x21 _x22 _x27
  have h5 : p 0 6 := Classical.byContradiction (fun t => c2661 h t h4 _x27 h3 h1 h2 _x21 _x22 _x23 _x24 _x25 _x26)
  have h6 : ¬ p 0 3 := fun t => c1990 h h5 t _x22 _x27 _x23 _x24
  have h7 : ¬ p 0 4 := fun t => c2000 h h5 t _x23 _x27 _x22 _x21
  have h8 : ¬ p 0 5 := fun t => c2020 h h5 t _x23 _x25 _x22 _x21
  have h9 : p 1 7 := Classical.byContradiction (fun t => c571 h h8 h6 _x9 t h2 h4)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c111 h h8 h7 t _x9 h1 h4)
  exact c2526 h h9 h10 _x23 _x26 _x21 _x22
theorem c2689 (_x15 : p 2 4) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c2688 h t _x21 _x27 _x22 _x23 _x24 _x25 _x26)
  have h1 : ¬ p 1 7 := fun t => c2506 h t h0 _x21 _x24 _x23 _x27
  have h2 : ¬ p 1 4 := fun t => c2520 h t h0 _x22 _x27 _x26 _x24
  have h3 : ¬ p 1 6 := fun t => c2514 h t h0 _x22 _x25 _x23 _x26
  have h4 : ¬ p 3 5 := fun t => c2677 h t _x21 _x27 _x22 _x23 _x24 _x25 _x26
  have h5 : ¬ p 2 3 := fun t => c2584 h _x15 t _x21 _x26 _x27 _x25
  have h6 : ¬ p 2 7 := fun t => c2598 h t _x15 _x23 _x26 _x21 _x22
  have h7 : ¬ p 2 6 := fun t => c2600 h t _x15 _x23 _x27 _x22 _x21
  have h8 : ¬ p 2 5 := fun t => c2604 h t _x15 _x24 _x21 _x22 _x27
  have h9 : p 3 4 := Classical.byContradiction (fun t => c2257 h h1 h2 t h4 h8 h6)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c2661 h t h8 _x27 h7 h5 h6 _x21 _x22 _x23 _x24 _x25 _x26)
  have h11 : ¬ p 0 7 := fun t => c2040 h t h10 _x26 _x23 h9 _x22
  have h12 : ¬ p 0 3 := fun t => c1990 h h10 t _x22 _x27 _x23 _x24
  exact c649 h h11 h12 h5 h7 h3 h1
theorem c2690 (_x3 : ¬ p 0 3) (_x16 : ¬ p 2 5) (_x14 : ¬ p 2 3) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x11 : ¬ p 1 5) (_x21 : p 3 6) (_x22 : p 3 7) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c97 h t _x3 _x14 _x15 _x10 _x11)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c99 h t _x3 _x14 _x16 _x11 _x10)
  exact c2010 h h0 h1 _x25 _x22 _x21 _x26
theorem c2691 (_x16 : ¬ p 2 5) (_x14 : ¬ p 2 3) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c2689 h t _x21 _x22 _x23 _x24 _x25 _x26 _x27
  have h1 : p 1 3 := Classical.byContradiction (fun t => c2688 h t _x21 _x27 _x22 _x23 _x24 _x25 _x26)
  have h2 : ¬ p 1 4 := fun t => c2520 h t h1 _x22 _x27 _x26 _x24
  have h3 : ¬ p 1 5 := fun t => c2516 h t h1 _x22 _x25 _x24 _x26
  have h4 : ¬ p 1 6 := fun t => c2514 h t h1 _x22 _x25 _x23 _x26
  have h5 : p 0 3 := Classical.byContradiction (fun t => c2690 h t _x16 _x14 h0 h2 h3 _x21 _x22 _x25 _x26)
  have h6 : ¬ p 0 6 := fun t => c1986 h t h5 _x22 _x25 _x23 _x26
  have h7 : ¬ p 0 4 := fun t => c1992 h t h5 _x22 _x27 _x26 _x24
  exact c769 h h6 h7 h0 _x16 h3 h4
theorem c2692 (_x3 : p 0 3) (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x11 : ¬ p 1 5) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 0 6 := fun t => c1986 h t _x3 _x22 _x25 _x23 _x26
  have h1 : ¬ p 0 5 := fun t => c1988 h t _x3 _x22 _x25 _x24 _x26
  exact c783 h h0 h1 _x11 _x10 _x15 _x17
theorem c2693 (_x14 : ¬ p 2 3) (_x21 : p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c2689 h t _x21 _x22 _x23 _x24 _x25 _x26 _x27
  have h1 : p 1 3 := Classical.byContradiction (fun t => c2688 h t _x21 _x27 _x22 _x23 _x24 _x25 _x26)
  have h2 : ¬ p 1 4 := fun t => c2520 h t h1 _x22 _x27 _x26 _x24
  have h3 : ¬ p 1 5 := fun t => c2516 h t h1 _x22 _x25 _x24 _x26
  have h4 : ¬ p 3 5 := fun t => c2677 h t _x21 _x27 _x22 _x23 _x24 _x25 _x26
  have h5 : p 2 5 := Classical.byContradiction (fun t => c2691 h t _x14 _x21 _x22 _x23 _x24 _x25 _x26 _x27)
  have h6 : ¬ p 2 6 := fun t => c2620 h t h5 _x23 _x25 _x22 _x21
  have h7 : ¬ p 1 2 := fun t => c2072 h h1 t h5 _x23 _x24 _x21
  have h8 : ¬ p 0 3 := fun t => c2692 h t h6 h0 h2 h3 _x22 _x23 _x24 _x25 _x26
  have h9 : p 0 5 := Classical.byContradiction (fun t => c97 h t h8 _x14 h0 h2 h3)
  have h10 : p 0 4 := Classical.byContradiction (fun t => c105 h t h8 h4 h3 h7 h0)
  exact c2010 h h9 h10 _x25 _x22 _x21 _x26
theorem c2694 (_x21 : p 3 6) (_x22 : p 3 7) (_x27 : p 5 7) (_x26 : p 5 6) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c2677 h t _x21 _x27 _x22 _x23 _x24 _x25 _x26
  have h1 : p 1 3 := Classical.byContradiction (fun t => c2688 h t _x21 _x27 _x22 _x23 _x24 _x25 _x26)
  have h2 : ¬ p 1 6 := fun t => c2514 h t h1 _x22 _x25 _x23 _x26
  have h3 : ¬ p 1 5 := fun t => c2516 h t h1 _x22 _x25 _x24 _x26
  have h4 : ¬ p 1 4 := fun t => c2520 h t h1 _x22 _x27 _x26 _x24
  have h5 : ¬ p 2 4 := fun t => c2689 h t _x21 _x22 _x23 _x24 _x25 _x26 _x27
  have h6 : p 2 3 := Classical.byContradiction (fun t => c2693 h t _x21 _x22 _x23 _x24 _x25 _x26 _x27)
  have h7 : ¬ p 2 6 := fun t => c2586 h t h6 _x22 _x25 _x23 _x26
  have h8 : ¬ p 2 5 := fun t => c2588 h t h6 _x22 _x25 _x24 _x26
  have h9 : ¬ p 0 3 := fun t => c2692 h t h7 h5 h4 h3 _x22 _x23 _x24 _x25 _x26
  have h10 : p 0 1 := Classical.byContradiction (fun t => c27 h h9 t h4 h5 h8 h0)
  have h11 : ¬ p 0 4 := fun t => c1188 h t h10 h1 _x22 _x27 _x23
  have h12 : ¬ p 0 6 := fun t => c1300 h t h10 h1 _x22 _x25 _x24
  exact c769 h h12 h11 h5 h8 h3 h2
theorem c2695 (_x1 : p 0 1) (_x12 : ¬ p 1 6) (_x9 : p 1 3) (_x11 : ¬ p 1 5) (_x16 : ¬ p 2 5) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c1188 h t _x1 _x9 _x22 _x27 _x23
  have h1 : ¬ p 0 6 := fun t => c1300 h t _x1 _x9 _x22 _x25 _x24
  exact c769 h h1 h0 _x15 _x16 _x11 _x12
theorem c2696 (_x9 : p 1 3) (_x11 : ¬ p 1 5) (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x16 : ¬ p 2 5) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c2694 h t _x22 _x27 _x26 _x23 _x24 _x25
  have h1 : ¬ p 1 6 := fun t => c2514 h t _x9 _x22 _x25 _x23 _x26
  have h2 : p 0 2 := Classical.byContradiction (fun t => c191 h _x3 t _x15 _x10 h1 h0)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c2129 h h1 _x10 _x15 _x16 t h0)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c2151 h h1 _x11 _x16 _x15 t h0)
  have h5 : ¬ p 0 1 := fun t => c2695 h t h1 _x9 _x11 _x16 _x15 _x22 _x23 _x24 _x25 _x27
  have h6 : p 2 6 := Classical.byContradiction (fun t => c147 h _x3 h5 _x10 _x15 t h0)
  have h7 : ¬ p 2 3 := fun t => c2576 h h6 t h3 _x27 _x25 _x24
  have h8 : ¬ p 0 4 := fun t => c1558 h t h2 h6 _x26 h3 h4
  exact c161 h h8 h5 h1 h0 h7 _x15
theorem c2697 (_x17 : p 2 6) (_x4 : p 0 4) (_x5 : p 0 5) (_x9 : ¬ p 1 3) (_x11 : ¬ p 1 5) (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x16 : ¬ p 2 5) (_x22 : p 3 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c1932 h _x5 _x4 _x24 _x17 t _x27
  have h1 : ¬ p 0 2 := fun t => c1908 h _x5 t _x17 _x24 _x25 _x27
  have h2 : p 0 7 := Classical.byContradiction (fun t => c569 h t _x3 _x9 _x11 _x16 h0)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c79 h _x3 h1 _x16 _x11 _x10 t)
  exact c2024 h h2 _x5 _x26 _x24 h3 _x22
theorem c2698 (_x11 : ¬ p 1 5) (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x16 : ¬ p 2 5) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c2694 h t _x22 _x27 _x26 _x23 _x24 _x25
  have h1 : ¬ p 1 3 := fun t => c2696 h t _x11 _x10 _x3 _x16 _x15 _x22 _x23 _x24 _x25 _x26 _x27
  have h2 : p 0 5 := Classical.byContradiction (fun t => c89 h t _x3 h1 _x10 _x15 _x16)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c91 h t _x3 h1 _x11 _x16 _x15)
  have h4 : ¬ p 2 6 := fun t => c2697 h t h3 h2 h1 _x11 _x10 _x3 _x16 _x22 _x24 _x25 _x26 _x27
  have h5 : p 3 4 := Classical.byContradiction (fun t => c2139 h _x11 _x10 t h0 h4 _x16)
  exact c2655 h h1 _x3 _x10 _x16 h4 _x15 h5 _x22 _x24 _x27
theorem c2699 (_x17 : ¬ p 2 6) (_x9 : ¬ p 1 3) (_x11 : p 1 5) (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c147 h _x3 t _x10 _x15 _x17 _x21)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c209 h t _x3 _x9 _x10 _x15 _x17)
  exact c1448 h h1 h0 _x11 _x27 _x25 _x24
theorem c2700 (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x16 : ¬ p 2 5) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c2694 h t _x22 _x27 _x26 _x23 _x24 _x25
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2698 h t _x10 _x3 _x16 _x15 _x22 _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 1 3 := fun t => c2516 h h1 t _x22 _x25 _x24 _x26
  have h3 : p 0 5 := Classical.byContradiction (fun t => c89 h t _x3 h2 _x10 _x15 _x16)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c2699 h t h2 h1 _x10 _x3 _x15 h0 _x24 _x25 _x27)
  have h5 : ¬ p 2 3 := fun t => c2586 h h4 t _x22 _x25 _x23 _x26
  have h6 : ¬ p 0 2 := fun t => c1908 h h3 t h4 _x24 _x25 _x27
  have h7 : p 0 6 := Classical.byContradiction (fun t => c189 h t h6 _x15 _x10 h2 h0)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c191 h _x3 h6 _x15 _x10 t h0)
  have h9 : ¬ p 2 7 := fun t => c1948 h h7 h3 _x23 _x25 t h4
  have h10 : ¬ p 1 7 := fun t => c1488 h h7 h3 h1 t _x25 _x24
  have h11 : ¬ p 3 4 := fun t => c2026 h h7 h3 _x27 _x22 t _x24
  have h12 : ¬ p 0 1 := fun t => c1448 h h7 t h1 _x27 _x25 _x24
  have h13 : ¬ p 0 4 := fun t => c1484 h h7 t _x25 _x27 h1 h8
  exact c277 h h13 h12 h10 h9 h5 h11
theorem c2701 (_x7 : ¬ p 0 7) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 2) (_x18 : ¬ p 2 7) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x3 : ¬ p 0 3) (_x16 : ¬ p 2 5) (_x21 : ¬ p 3 6) (_x22 : p 3 7) (_x24 : p 4 6) (_x25 : p 4 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c497 h _x7 _x1 _x9 t _x16 _x18)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c653 h _x7 _x3 _x21 t _x8 _x18)
  exact c2544 h h1 _x11 h0 _x22 _x25 _x24
theorem c2702 (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 2) (_x18 : ¬ p 2 7) (_x17 : p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x16 : ¬ p 2 5) (_x21 : ¬ p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c2701 h t _x1 _x8 _x18 _x11 _x9 _x3 _x16 _x21 _x22 _x24 _x25)
  have h1 : ¬ p 0 2 := fun t => c1910 h h0 t _x17 _x26 _x23 _x25
  have h2 : ¬ p 0 6 := fun t => c1510 h h0 t _x26 _x11 _x10 _x25
  have h3 : p 1 7 := Classical.byContradiction (fun t => c639 h h2 h1 _x18 t _x9 _x21)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c365 h h2 _x1 _x8 _x16 t _x21)
  exact c2534 h h3 _x10 _x24 _x26 h4 _x22
theorem c2703 (_x17 : p 2 6) (_x11 : p 1 5) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x16 : ¬ p 2 5) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c2520 h _x10 t _x22 _x27 _x26 _x24
  have h1 : ¬ p 3 6 := fun t => c2694 h t _x22 _x27 _x26 _x23 _x24 _x25
  have h2 : ¬ p 2 7 := fun t => c2460 h _x11 _x10 _x24 _x17 t _x27
  have h3 : ¬ p 1 2 := fun t => c2436 h _x11 t _x17 _x24 _x25 _x27
  have h4 : p 0 1 := Classical.byContradiction (fun t => c2702 h t h3 h2 _x17 _x11 h0 _x10 _x3 _x16 h1 _x22 _x23 _x24 _x25 _x26)
  have h5 : ¬ p 0 7 := fun t => c1442 h t h4 _x10 _x24 _x26 _x27
  have h6 : ¬ p 0 6 := fun t => c1448 h t h4 _x11 _x27 _x25 _x24
  exact c669 h h5 h6 h1 h0 h3 h2
theorem c2704 (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x7 : ¬ p 0 7) (_x17 : ¬ p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x21 : ¬ p 3 6) (_x22 : p 3 7) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c1819 h _x7 _x6 _x21 t _x15 _x18)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c645 h _x7 _x3 _x9 t _x17 _x18)
  exact c2554 h h1 _x11 _x27 _x22 h0 _x24
theorem c2705 (_x1 : p 0 1) (_x17 : ¬ p 2 6) (_x11 : p 1 5) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x16 : ¬ p 2 5) (_x15 : ¬ p 2 4) (_x21 : ¬ p 3 6) (_x22 : p 3 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c2520 h _x10 t _x22 _x27 _x26 _x24
  have h1 : ¬ p 0 7 := fun t => c1442 h t _x1 _x10 _x24 _x26 _x27
  have h2 : ¬ p 0 6 := fun t => c1448 h t _x1 _x11 _x27 _x25 _x24
  have h3 : p 2 7 := Classical.byContradiction (fun t => c2704 h t h2 h1 _x17 _x11 h0 _x3 _x15 _x21 _x22 _x24 _x27)
  have h4 : ¬ p 1 2 := fun t => c2444 h _x11 t h3 _x25 _x24 _x26
  have h5 : p 1 7 := Classical.byContradiction (fun t => c655 h h1 _x3 _x21 _x17 h4 t)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c473 h h2 t _x16 h4 h0 _x21)
  exact c1460 h h6 _x1 h5 _x25 _x24 _x26
theorem c2706 (_x20 : p 3 5) (_x4 : p 0 4) (_x1 : ¬ p 0 1) (_x17 : ¬ p 2 6) (_x11 : p 1 5) (_x9 : ¬ p 1 3) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x21 : ¬ p 3 6) (_x22 : p 3 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 0 7 := fun t => c2006 h t _x4 _x24 _x26 _x20 _x22
  have h1 : ¬ p 1 7 := fun t => c2534 h t _x10 _x24 _x26 _x20 _x22
  have h2 : p 2 7 := Classical.byContradiction (fun t => c605 h h0 _x1 _x9 _x21 _x17 t)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c655 h h0 _x3 _x21 _x17 t h1)
  exact c2444 h _x11 h3 h2 _x25 _x24 _x26
theorem c2707 (_x11 : p 1 5) (_x3 : ¬ p 0 3) (_x16 : ¬ p 2 5) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c2700 h t _x3 _x16 _x15 _x22 _x23 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 1 3 := fun t => c2520 h h0 t _x22 _x27 _x26 _x24
  have h2 : ¬ p 3 6 := fun t => c2694 h t _x22 _x27 _x26 _x23 _x24 _x25
  have h3 : ¬ p 2 6 := fun t => c2703 h t _x11 h0 _x3 _x16 _x22 _x23 _x24 _x25 _x26 _x27
  have h4 : ¬ p 0 1 := fun t => c2705 h t h3 _x11 h0 _x3 _x16 _x15 h2 _x22 _x24 _x25 _x26 _x27
  have h5 : p 0 4 := Classical.byContradiction (fun t => c141 h t h4 h1 h2 h3 _x15)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c381 h t h4 h1 h2 h3 _x16)
  have h7 : ¬ p 3 5 := fun t => c2706 h t h5 h4 h3 _x11 h1 h0 _x3 h2 _x22 _x24 _x25 _x26
  have h8 : p 1 6 := Classical.byContradiction (fun t => c399 h _x3 h4 t h3 _x16 h7)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c377 h t h4 h1 h7 _x16 h3)
  exact c1500 h h9 h6 _x27 _x25 h0 h8
theorem c2708 (_x17 : ¬ p 2 6) (_x11 : ¬ p 1 5) (_x9 : ¬ p 1 3) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x16 : ¬ p 2 5) (_x21 : ¬ p 3 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c387 h _x3 t _x11 _x16 _x17 _x21)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c449 h t _x3 _x9 _x11 _x16 _x17)
  exact c1444 h h1 h0 _x10 _x25 _x27 _x26
theorem c2709 (_x3 : ¬ p 0 3) (_x16 : ¬ p 2 5) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c2694 h t _x22 _x27 _x26 _x23 _x24 _x25
  have h1 : p 1 4 := Classical.byContradiction (fun t => c2700 h t _x3 _x16 _x15 _x22 _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 1 3 := fun t => c2520 h h1 t _x22 _x27 _x26 _x24
  have h3 : ¬ p 1 5 := fun t => c2707 h t _x3 _x16 _x15 _x22 _x23 _x24 _x25 _x26 _x27
  have h4 : p 0 4 := Classical.byContradiction (fun t => c91 h t _x3 h2 h3 _x16 _x15)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c2708 h t h3 h2 h1 _x3 _x16 h0 _x25 _x26 _x27)
  have h6 : ¬ p 0 2 := fun t => c1912 h h4 t h5 _x26 _x27 _x25
  have h7 : p 0 6 := Classical.byContradiction (fun t => c429 h t h6 _x16 h3 h2 h0)
  have h8 : ¬ p 0 1 := fun t => c1444 h h7 t h1 _x25 _x27 _x26
  have h9 : ¬ p 3 4 := fun t => c1996 h h7 h4 t _x22 _x27 _x26
  exact c39 h _x3 h8 h3 _x16 _x15 h9
theorem c2710 (_x10 : p 1 4) (_x16 : ¬ p 2 5) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c2694 h t _x22 _x27 _x26 _x23 _x24 _x25
  have h1 : p 0 3 := Classical.byContradiction (fun t => c2709 h t _x16 _x15 _x22 _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 0 6 := fun t => c1986 h t h1 _x22 _x25 _x23 _x26
  have h3 : ¬ p 0 5 := fun t => c1988 h t h1 _x22 _x25 _x24 _x26
  have h4 : p 3 4 := Classical.byContradiction (fun t => c1623 h h2 h3 _x16 _x15 t h0)
  have h5 : ¬ p 0 4 := fun t => c1992 h t h1 _x22 _x27 _x26 _x24
  have h6 : ¬ p 1 3 := fun t => c2520 h _x10 t _x22 _x27 _x26 _x24
  have h7 : ¬ p 0 1 := fun t => c1196 h h1 t _x10 _x23 _x27 _x22
  have h8 : ¬ p 1 6 := fun t => c2524 h t _x10 h4 _x22 _x27 _x26
  have h9 : p 2 3 := Classical.byContradiction (fun t => c2645 h h1 h8 h6 _x15 t _x22 _x23 _x24 _x25 _x26 _x27)
  have h10 : p 2 6 := Classical.byContradiction (fun t => c141 h h5 h7 h6 h0 t _x15)
  exact c2586 h h10 h9 _x22 _x25 _x23 _x26
theorem c2711 (_x16 : ¬ p 2 5) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c2694 h t _x22 _x27 _x26 _x23 _x24 _x25
  have h1 : p 0 3 := Classical.byContradiction (fun t => c2709 h t _x16 _x15 _x22 _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 0 6 := fun t => c1986 h t h1 _x22 _x25 _x23 _x26
  have h3 : ¬ p 0 5 := fun t => c1988 h t h1 _x22 _x25 _x24 _x26
  have h4 : ¬ p 0 4 := fun t => c1992 h t h1 _x22 _x27 _x26 _x24
  have h5 : p 3 4 := Classical.byContradiction (fun t => c1623 h h2 h3 _x16 _x15 t h0)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c1601 h h2 h4 _x15 _x16 t h0)
  have h7 : ¬ p 0 7 := fun t => c1970 h t h1 h5 _x24 _x26 _x27
  have h8 : ¬ p 1 4 := fun t => c2710 h t _x16 _x15 _x22 _x23 _x24 _x25 _x26 _x27
  have h9 : p 1 7 := Classical.byContradiction (fun t => c907 h h7 h3 _x16 _x15 h8 t)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c787 h h2 h3 _x16 _x15 h8 t)
  exact c2564 h h9 h10 _x24 _x23 h6 _x22
theorem c2712 (_x10 : ¬ p 1 4) (_x2 : ¬ p 0 2) (_x4 : ¬ p 0 4) (_x6 : ¬ p 0 6) (_x14 : ¬ p 2 3) (_x16 : p 2 5) (_x15 : ¬ p 2 4) (_x21 : ¬ p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x25 : p 4 7) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c229 h _x6 _x4 _x10 t _x14 _x21)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c189 h _x6 _x2 _x15 _x10 t _x21)
  exact c2192 h h1 h0 _x16 _x23 _x25 _x22
theorem c2713 (_x3 : p 0 3) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2711 h t _x15 _x22 _x23 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 2 3 := fun t => c2588 h h0 t _x22 _x25 _x24 _x26
  have h2 : ¬ p 3 6 := fun t => c2694 h t _x22 _x27 _x26 _x23 _x24 _x25
  have h3 : ¬ p 0 6 := fun t => c1986 h t _x3 _x22 _x25 _x23 _x26
  have h4 : ¬ p 0 4 := fun t => c1992 h t _x3 _x22 _x27 _x26 _x24
  have h5 : ¬ p 0 2 := fun t => c1664 h _x3 t h0 _x23 _x25 _x22
  have h6 : p 1 4 := Classical.byContradiction (fun t => c2712 h t h5 h4 h3 h1 h0 _x15 h2 _x22 _x23 _x25)
  have h7 : ¬ p 1 3 := fun t => c2520 h h6 t _x22 _x27 _x26 _x24
  have h8 : p 1 6 := Classical.byContradiction (fun t => c2645 h _x3 t h7 _x15 h1 _x22 _x23 _x24 _x25 _x26 _x27)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c233 h h3 h4 _x15 t h7 h2)
  exact c2432 h h8 h9 h0 _x27 _x25 _x24
theorem c2714 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c2713 h t _x15 _x22 _x23 _x24 _x25 _x26 _x27
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2711 h t _x15 _x22 _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 3 6 := fun t => c2694 h t _x22 _x27 _x26 _x23 _x24 _x25
  have h3 : p 1 6 := Classical.byContradiction (fun t => c2678 h t _x6 h0 _x4 _x15 _x9 _x22 _x23 _x25 _x26)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c233 h _x6 _x4 _x15 t _x9 h2)
  exact c2432 h h3 h4 h1 _x27 _x25 _x24
theorem c2715 (_x4 : ¬ p 0 4) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c2520 h _x10 t _x22 _x27 _x26 _x24
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2711 h t _x15 _x22 _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 2 3 := fun t => c2588 h h1 t _x22 _x25 _x24 _x26
  have h3 : ¬ p 3 6 := fun t => c2694 h t _x22 _x27 _x26 _x23 _x24 _x25
  have h4 : p 0 6 := Classical.byContradiction (fun t => c2714 h t _x4 h0 _x15 _x22 _x23 _x24 _x25 _x26 _x27)
  have h5 : ¬ p 0 1 := fun t => c1444 h h4 t _x10 _x25 _x27 _x26
  have h6 : p 2 6 := Classical.byContradiction (fun t => c141 h _x4 h5 h0 h3 t _x15)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c161 h _x4 h5 t h3 h2 _x15)
  exact c2468 h h7 _x10 _x25 _x27 h1 h6
theorem c2716 (_x6 : p 0 6) (_x4 : p 0 4) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x16 : p 2 5) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c1444 h _x6 t _x10 _x25 _x27 _x26
  have h1 : ¬ p 3 4 := fun t => c1996 h _x6 _x4 t _x22 _x27 _x26
  have h2 : ¬ p 1 7 := fun t => c1468 h _x6 _x4 _x10 t _x27 _x26
  have h3 : ¬ p 2 7 := fun t => c1936 h _x6 _x4 _x25 t _x16 _x26
  exact c279 h _x3 h0 h2 h3 _x15 h1
theorem c2717 (_x19 : ¬ p 3 4) (_x1 : ¬ p 0 1) (_x6 : ¬ p 0 6) (_x9 : ¬ p 1 3) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x21 : ¬ p 3 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c137 h _x6 _x1 _x9 _x19 _x15 t)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c125 h _x6 _x1 t _x15 _x19 _x21)
  exact c2440 h _x10 h1 h0 _x26 _x27 _x25
theorem c2718 (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x16 : p 2 5) (_x15 : ¬ p 2 4) (_x21 : ¬ p 3 6) (_x22 : p 3 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c2716 h t _x4 _x10 _x3 _x16 _x15 _x22 _x25 _x26 _x27
  have h1 : ¬ p 1 3 := fun t => c2520 h _x10 t _x22 _x27 _x26 _x24
  have h2 : p 3 4 := Classical.byContradiction (fun t => c2717 h t _x1 h0 h1 _x10 _x15 _x21 _x25 _x26 _x27)
  have h3 : ¬ p 1 2 := fun t => c2194 h _x10 t _x16 _x27 _x22 h2
  have h4 : ¬ p 2 7 := fun t => c2624 h t _x16 _x26 _x24 h2 _x22
  have h5 : ¬ p 2 6 := fun t => c2626 h t _x16 _x27 _x22 h2 _x24
  have h6 : p 0 7 := Classical.byContradiction (fun t => c605 h t _x1 h1 _x21 h5 h4)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c647 h h0 _x3 h1 t h4 h5)
  have h8 : ¬ p 3 5 := fun t => c2006 h h6 _x4 _x24 _x26 t _x22
  have h9 : ¬ p 1 5 := fun t => c1478 h h6 _x4 _x24 _x26 t h7
  exact c461 h h0 _x3 h8 h9 h3 h5
theorem c2719 (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c2713 h t _x15 _x22 _x23 _x24 _x25 _x26 _x27
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2711 h t _x15 _x22 _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 2 3 := fun t => c2588 h h1 t _x22 _x25 _x24 _x26
  have h3 : ¬ p 3 6 := fun t => c2694 h t _x22 _x27 _x26 _x23 _x24 _x25
  have h4 : p 0 4 := Classical.byContradiction (fun t => c2715 h t _x10 _x15 _x22 _x23 _x24 _x25 _x26 _x27)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c2718 h t h4 _x10 h0 h1 _x15 h3 _x22 _x24 _x25 _x26 _x27)
  have h6 : ¬ p 0 2 := fun t => c816 h t h5 _x10 _x25 _x27 h1
  have h7 : ¬ p 0 7 := fun t => c1442 h t h5 _x10 _x24 _x26 _x27
  have h8 : ¬ p 1 7 := fun t => c1464 h h4 h5 t _x27 _x26 _x24
  have h9 : ¬ p 1 6 := fun t => c1456 h h4 h5 t _x26 _x27 _x25
  exact c629 h h7 h6 h2 h3 h9 h8
theorem c2720 (_x1 : p 0 1) (_x4 : p 0 4) (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x14 : ¬ p 2 3) (_x16 : p 2 5) (_x15 : ¬ p 2 4) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c1464 h _x4 _x1 t _x27 _x26 _x24
  have h1 : ¬ p 1 6 := fun t => c1456 h _x4 _x1 t _x26 _x27 _x25
  have h2 : p 0 7 := Classical.byContradiction (fun t => c337 h t _x3 _x14 _x15 _x10 h0)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c191 h _x3 t _x15 _x10 h1 _x21)
  exact c1902 h h2 h3 _x16 _x26 _x24 _x25
theorem c2721 (_x4 : p 0 4) (_x10 : ¬ p 1 4) (_x27 : p 5 7) (_x3 : ¬ p 0 3) (_x14 : ¬ p 2 3) (_x16 : p 2 5) (_x15 : ¬ p 2 4) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 0 1 := fun t => c2720 h t _x4 _x10 _x3 _x14 _x16 _x15 _x21 _x24 _x25 _x26 _x27
  have h1 : p 2 6 := Classical.byContradiction (fun t => c147 h _x3 h0 _x10 _x15 t _x21)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c145 h t h0 _x10 _x15 _x14 _x21)
  exact c1940 h h2 _x4 _x25 _x27 _x16 h1
theorem c2722 (_x1 : ¬ p 0 1) (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 4) (_x3 : ¬ p 0 3) (_x14 : ¬ p 2 3) (_x16 : p 2 5) (_x15 : ¬ p 2 4) (_x21 : ¬ p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c147 h _x3 _x1 _x10 _x15 t _x21)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c145 h t _x1 _x10 _x15 _x14 _x21)
  have h2 : p 1 6 := Classical.byContradiction (fun t => c161 h _x4 _x1 t _x21 _x14 _x15)
  have h3 : ¬ p 3 4 := fun t => c2626 h h0 _x16 _x27 _x22 t _x24
  have h4 : ¬ p 0 7 := fun t => c1960 h t h1 h0 _x16 _x23 _x25
  have h5 : ¬ p 1 2 := fun t => c2432 h h2 t _x16 _x27 _x25 _x24
  have h6 : ¬ p 1 7 := fun t => c2488 h t h2 h0 _x16 _x23 _x25
  exact c359 h h4 _x4 h3 _x14 h5 h6
theorem c2723 (_x6 : p 0 6) (_x1 : p 0 1) (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 4) (_x16 : p 2 5) (_x21 : ¬ p 3 6) (_x22 : p 3 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c2588 h _x16 t _x22 _x25 _x24 _x26
  have h1 : ¬ p 1 3 := fun t => c1372 h _x6 _x1 t _x22 _x27 _x26
  have h2 : ¬ p 0 2 := fun t => c1904 h _x6 t _x16 _x27 _x25 _x24
  have h3 : ¬ p 1 5 := fun t => c1448 h _x6 _x1 t _x27 _x25 _x24
  have h4 : p 2 6 := Classical.byContradiction (fun t => c201 h _x4 h2 t _x21 h1 _x10)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c67 h _x4 h2 h0 t h3 _x10)
  exact c2616 h h4 _x16 h5 _x22 _x25 _x24
theorem c2724 (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c2694 h t _x22 _x27 _x26 _x23 _x24 _x25
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2711 h t _x15 _x22 _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 2 3 := fun t => c2588 h h1 t _x22 _x25 _x24 _x26
  have h3 : ¬ p 0 3 := fun t => c2713 h t _x15 _x22 _x23 _x24 _x25 _x26 _x27
  have h4 : ¬ p 1 4 := fun t => c2719 h t _x15 _x22 _x23 _x24 _x25 _x26 _x27
  have h5 : ¬ p 0 4 := fun t => c2721 h t h4 _x27 h3 h2 h1 _x15 h0 _x24 _x25 _x26
  have h6 : p 0 1 := Classical.byContradiction (fun t => c2722 h t h5 h4 h3 h2 h1 _x15 h0 _x22 _x23 _x24 _x25 _x27)
  have h7 : ¬ p 0 6 := fun t => c2723 h t h6 h5 h4 h1 h0 _x22 _x24 _x25 _x26 _x27
  have h8 : p 1 3 := Classical.byContradiction (fun t => c2714 h h7 h5 t _x15 _x22 _x23 _x24 _x25 _x26 _x27)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c217 h h7 h3 h2 _x15 h4 t)
  exact c2514 h h9 h8 _x22 _x25 _x23 _x26
theorem c2726 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 4) (_x16 : p 2 5) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c2724 h t _x22 _x23 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 2 3 := fun t => c2592 h h0 t _x22 _x27 _x26 _x24
  have h2 : ¬ p 3 6 := fun t => c2694 h t _x22 _x27 _x26 _x23 _x24 _x25
  have h3 : p 1 2 := Classical.byContradiction (fun t => c229 h _x6 _x4 _x10 t h1 h2)
  have h4 : ¬ p 1 3 := fun t => c2180 h t h3 h0 _x23 _x27 _x22
  have h5 : ¬ p 1 7 := fun t => c2426 h t h3 h0 _x24 _x26 _x27
  have h6 : ¬ p 1 6 := fun t => c2428 h t h3 h0 _x25 _x27 _x26
  have h7 : p 2 6 := Classical.byContradiction (fun t => c231 h _x6 _x4 _x10 h4 h1 t)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c187 h _x4 t h1 h2 h6 _x10)
  have h9 : ¬ p 3 4 := fun t => c2596 h h7 h0 t _x22 _x27 _x26
  have h10 : ¬ p 3 5 := fun t => c2608 h h7 h0 _x25 _x22 t _x26
  have h11 : ¬ p 1 5 := fun t => c2436 h t h3 h7 _x24 _x25 _x27
  have h12 : ¬ p 0 7 := fun t => c1902 h t h8 _x16 _x26 _x24 _x25
  exact c1273 h h12 _x4 h9 h10 h11 h5
theorem c2727 (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 4) (_x16 : p 2 5) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c2724 h t _x22 _x23 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 2 3 := fun t => c2592 h h0 t _x22 _x27 _x26 _x24
  have h2 : ¬ p 3 6 := fun t => c2694 h t _x22 _x27 _x26 _x23 _x24 _x25
  have h3 : p 0 6 := Classical.byContradiction (fun t => c2726 h t _x4 _x10 _x16 _x22 _x23 _x24 _x25 _x26 _x27)
  have h4 : ¬ p 0 2 := fun t => c1900 h h3 t h0 _x25 _x27 _x26
  have h5 : ¬ p 0 7 := fun t => c1966 h t h3 _x26 _x16 h0 _x25
  have h6 : p 1 6 := Classical.byContradiction (fun t => c187 h _x4 h4 h1 h2 t _x10)
  have h7 : ¬ p 1 3 := fun t => c2518 h h6 t _x22 _x27 _x23 _x24
  have h8 : ¬ p 1 2 := fun t => c2428 h h6 t h0 _x25 _x27 _x26
  have h9 : ¬ p 1 7 := fun t => c2494 h t h6 _x26 _x16 h0 _x25
  have h10 : p 2 6 := Classical.byContradiction (fun t => c201 h _x4 h4 t h2 h7 _x10)
  have h11 : p 3 4 := Classical.byContradiction (fun t => c359 h h5 _x4 t h1 h8 h9)
  exact c2596 h h10 h0 h11 _x22 _x27 _x26
theorem c2728 (_x6 : p 0 6) (_x4 : p 0 4) (_x10 : ¬ p 1 4) (_x16 : p 2 5) (_x15 : p 2 4) (_x21 : ¬ p 3 6) (_x22 : p 3 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c1716 h _x4 t _x22 _x27 _x16 _x15
  have h1 : ¬ p 2 6 := fun t => c1940 h _x6 _x4 _x25 _x27 _x16 t
  have h2 : ¬ p 0 2 := fun t => c1900 h _x6 t _x15 _x25 _x27 _x26
  have h3 : ¬ p 3 5 := fun t => c2008 h _x6 _x4 _x25 _x22 t _x26
  have h4 : ¬ p 3 4 := fun t => c1996 h _x6 _x4 t _x22 _x27 _x26
  have h5 : ¬ p 2 7 := fun t => c1936 h _x6 _x4 _x25 t _x16 _x26
  have h6 : ¬ p 0 7 := fun t => c1966 h t _x6 _x26 _x16 _x15 _x25
  have h7 : p 0 5 := Classical.byContradiction (fun t => c1873 h h6 t h3 _x21 h1 h5)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c199 h h0 h2 h1 t _x10 h4)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c151 h h2 t _x10 h4 _x21 h1)
  exact c1452 h h7 h9 h8 _x24 _x25 _x27
theorem c2729 (_x12 : p 1 6) (_x6 : ¬ p 0 6) (_x4 : p 0 4) (_x16 : p 2 5) (_x14 : ¬ p 2 3) (_x15 : p 2 4) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c1456 h _x4 t _x12 _x26 _x27 _x25
  have h1 : ¬ p 1 2 := fun t => c2428 h _x12 t _x15 _x25 _x27 _x26
  have h2 : ¬ p 1 7 := fun t => c2494 h t _x12 _x26 _x16 _x15 _x25
  have h3 : p 0 7 := Classical.byContradiction (fun t => c671 h t _x6 _x21 _x14 h1 h2)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c617 h _x6 h0 h2 t _x14 _x21)
  exact c1934 h h3 _x4 _x24 _x26 _x16 h4
theorem c2730 (_x7 : p 0 7) (_x12 : ¬ p 1 6) (_x6 : ¬ p 0 6) (_x4 : p 0 4) (_x10 : ¬ p 1 4) (_x16 : p 2 5) (_x15 : p 2 4) (_x22 : p 3 7) (_x24 : p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c1716 h _x4 t _x22 _x27 _x16 _x15
  have h1 : ¬ p 2 3 := fun t => c2592 h _x15 t _x22 _x27 _x26 _x24
  have h2 : ¬ p 3 5 := fun t => c1722 h _x7 _x4 _x15 _x16 t _x22
  have h3 : ¬ p 2 6 := fun t => c1922 h _x7 _x4 _x15 t _x26 _x27
  have h4 : ¬ p 0 2 := fun t => c1898 h _x7 t _x15 _x24 _x26 _x27
  have h5 : ¬ p 2 7 := fun t => c1934 h _x7 _x4 _x24 _x26 _x16 t
  have h6 : p 1 5 := Classical.byContradiction (fun t => c425 h _x6 h4 h1 h2 t _x12)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c199 h h0 h4 h3 _x12 _x10 t)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c651 h _x6 h0 h1 h5 t _x12)
  exact c2552 h h8 h6 _x26 _x24 h7 _x22
theorem c2731 (_x18 : ¬ p 2 7) (_x7 : ¬ p 0 7) (_x12 : ¬ p 1 6) (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x16 : p 2 5) (_x14 : ¬ p 2 3) (_x21 : ¬ p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x25 : p 4 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c663 h _x7 _x6 _x12 t _x14 _x18)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c653 h _x7 _x3 _x21 _x12 t _x18)
  exact c2192 h h0 h1 _x16 _x23 _x25 _x22
theorem c2732 (_x10 : ¬ p 1 4) (_x16 : p 2 5) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c2724 h t _x22 _x23 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 2 3 := fun t => c2592 h h0 t _x22 _x27 _x26 _x24
  have h2 : ¬ p 3 6 := fun t => c2694 h t _x22 _x27 _x26 _x23 _x24 _x25
  have h3 : p 0 4 := Classical.byContradiction (fun t => c2727 h t _x10 _x16 _x22 _x23 _x24 _x25 _x26 _x27)
  have h4 : ¬ p 0 3 := fun t => c1716 h h3 t _x22 _x27 _x16 h0
  have h5 : ¬ p 0 6 := fun t => c2728 h t h3 _x10 _x16 h0 h2 _x22 _x24 _x25 _x26 _x27
  have h6 : ¬ p 1 6 := fun t => c2729 h t h5 h3 _x16 h1 h0 h2 _x24 _x25 _x26 _x27
  have h7 : ¬ p 0 7 := fun t => c2730 h t h6 h5 h3 _x10 _x16 h0 _x22 _x24 _x26 _x27
  have h8 : p 2 7 := Classical.byContradiction (fun t => c2731 h t h7 h6 h5 h4 _x16 h1 h2 _x22 _x23 _x25)
  have h9 : ¬ p 3 4 := fun t => c2624 h h8 _x16 _x26 _x24 t _x22
  have h10 : ¬ p 0 2 := fun t => c1920 h h3 t h8 _x27 _x26 _x24
  exact c185 h h5 h10 h1 h9 _x10 h6
theorem c2733 (_x7 : ¬ p 0 7) (_x12 : ¬ p 1 6) (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x16 : p 2 5) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c2732 h t _x16 _x22 _x23 _x24 _x25 _x26 _x27)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c2724 h t _x22 _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 2 3 := fun t => c2592 h h1 t _x22 _x27 _x26 _x24
  have h3 : ¬ p 3 6 := fun t => c2694 h t _x22 _x27 _x26 _x23 _x24 _x25
  have h4 : p 2 7 := Classical.byContradiction (fun t => c2731 h t _x7 _x12 _x6 _x3 _x16 h2 h3 _x22 _x23 _x25)
  have h5 : ¬ p 1 7 := fun t => c2462 h t h0 _x24 _x26 _x16 h4
  have h6 : ¬ p 1 2 := fun t => c2448 h h0 t h4 _x27 _x26 _x24
  exact c671 h _x7 _x6 h3 h2 h6 h5
theorem c2734 (_x6 : ¬ p 0 6) (_x4 : p 0 4) (_x16 : p 2 5) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c2724 h t _x22 _x23 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 0 3 := fun t => c1716 h _x4 t _x22 _x27 _x16 h0
  have h2 : p 1 4 := Classical.byContradiction (fun t => c2732 h t _x16 _x22 _x23 _x24 _x25 _x26 _x27)
  have h3 : ¬ p 2 3 := fun t => c2592 h h0 t _x22 _x27 _x26 _x24
  have h4 : ¬ p 3 6 := fun t => c2694 h t _x22 _x27 _x26 _x23 _x24 _x25
  have h5 : ¬ p 1 6 := fun t => c2729 h t _x6 _x4 _x16 h3 h0 h4 _x24 _x25 _x26 _x27
  have h6 : p 0 7 := Classical.byContradiction (fun t => c2733 h t h5 _x6 h1 _x16 _x22 _x23 _x24 _x25 _x26 _x27)
  have h7 : ¬ p 3 5 := fun t => c1722 h h6 _x4 h0 _x16 t _x22
  have h8 : ¬ p 2 6 := fun t => c1922 h h6 _x4 h0 t _x26 _x27
  have h9 : ¬ p 0 2 := fun t => c1898 h h6 t h0 _x24 _x26 _x27
  have h10 : ¬ p 0 1 := fun t => c1442 h h6 t h2 _x24 _x26 _x27
  have h11 : ¬ p 2 7 := fun t => c1934 h h6 _x4 _x24 _x26 _x16 t
  have h12 : p 1 5 := Classical.byContradiction (fun t => c425 h _x6 h9 h3 h7 t h5)
  have h13 : p 1 7 := Classical.byContradiction (fun t => c619 h h1 h10 t h11 h8 h4)
  exact c1478 h h6 _x4 _x24 _x26 h12 h13
theorem c2735 (_x4 : p 0 4) (_x16 : p 2 5) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c2732 h t _x16 _x22 _x23 _x24 _x25 _x26 _x27)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c2724 h t _x22 _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 3 6 := fun t => c2694 h t _x22 _x27 _x26 _x23 _x24 _x25
  have h3 : ¬ p 0 3 := fun t => c1716 h _x4 t _x22 _x27 _x16 h1
  have h4 : p 0 6 := Classical.byContradiction (fun t => c2734 h t _x4 _x16 _x22 _x23 _x24 _x25 _x26 _x27)
  have h5 : ¬ p 2 6 := fun t => c1940 h h4 _x4 _x25 _x27 _x16 t
  have h6 : ¬ p 1 7 := fun t => c1468 h h4 _x4 h0 t _x27 _x26
  have h7 : ¬ p 1 2 := fun t => c758 h h4 _x4 h0 t _x16 _x26
  have h8 : ¬ p 0 7 := fun t => c1966 h t h4 _x26 _x16 h1 _x25
  exact c655 h h8 h3 h2 h5 h7 h6
theorem c2736 (_x13 : ¬ p 1 7) (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x9 : ¬ p 1 3) (_x10 : p 1 4) (_x16 : p 2 5) (_x14 : ¬ p 2 3) (_x21 : ¬ p 3 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c629 h _x7 _x2 _x14 _x21 t _x13)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c637 h _x7 _x2 t _x21 _x9 _x13)
  exact c2468 h h0 _x10 _x25 _x27 _x16 h1
theorem c2737 (_x6 : p 0 6) (_x16 : p 2 5) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c2724 h t _x22 _x23 _x24 _x25 _x26 _x27)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c2732 h t _x16 _x22 _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 1 3 := fun t => c2244 h h1 t _x22 _x27 _x16 h0
  have h3 : ¬ p 2 3 := fun t => c2592 h h0 t _x22 _x27 _x26 _x24
  have h4 : ¬ p 3 6 := fun t => c2694 h t _x22 _x27 _x26 _x23 _x24 _x25
  have h5 : ¬ p 0 3 := fun t => c1990 h _x6 t _x22 _x27 _x23 _x24
  have h6 : ¬ p 0 2 := fun t => c1900 h _x6 t h0 _x25 _x27 _x26
  have h7 : ¬ p 0 7 := fun t => c1966 h t _x6 _x26 _x16 h0 _x25
  have h8 : p 1 7 := Classical.byContradiction (fun t => c2736 h t h7 h6 h2 h1 _x16 h3 h4 _x25 _x27)
  have h9 : ¬ p 2 6 := fun t => c2450 h h8 h1 h0 t _x26 _x27
  have h10 : ¬ p 1 6 := fun t => c2490 h h8 t _x24 h0 _x16 _x27
  have h11 : ¬ p 2 7 := fun t => c2462 h h8 h1 _x24 _x26 _x16 t
  exact c645 h h7 h5 h2 h10 h9 h11
theorem c2738 (_x13 : p 1 7) (_x7 : ¬ p 0 7) (_x6 : ¬ p 0 6) (_x9 : ¬ p 1 3) (_x10 : p 1 4) (_x16 : p 2 5) (_x14 : ¬ p 2 3) (_x15 : p 2 4) (_x24 : p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 6 := fun t => c2490 h _x13 t _x24 _x15 _x16 _x27
  have h1 : ¬ p 2 7 := fun t => c2462 h _x13 _x10 _x24 _x26 _x16 t
  exact c663 h _x7 _x6 h0 _x9 _x14 h1
theorem c2739 (_x7 : ¬ p 0 7) (_x6 : ¬ p 0 6) (_x9 : ¬ p 1 3) (_x10 : p 1 4) (_x16 : p 2 5) (_x14 : ¬ p 2 3) (_x15 : p 2 4) (_x21 : ¬ p 3 6) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c2738 h t _x7 _x6 _x9 _x10 _x16 _x14 _x15 _x24 _x26 _x27
  have h1 : p 1 2 := Classical.byContradiction (fun t => c671 h _x7 _x6 _x21 _x14 t h0)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c667 h _x7 _x6 t _x14 _x9 h0)
  exact c2440 h _x10 h1 h2 _x26 _x27 _x25
theorem c2740 (_x18 : p 2 7) (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x10 : p 1 4) (_x16 : p 2 5) (_x15 : p 2 4) (_x22 : p 3 7) (_x24 : p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c2592 h _x15 t _x22 _x27 _x26 _x24
  have h1 : ¬ p 3 4 := fun t => c2624 h _x18 _x16 _x26 _x24 t _x22
  have h2 : ¬ p 1 6 := fun t => c2452 h t _x10 _x15 _x18 _x27 _x26
  have h3 : ¬ p 1 2 := fun t => c2448 h _x10 t _x18 _x27 _x26 _x24
  exact c239 h _x6 _x4 h1 h0 h3 h2
theorem c2741 (_x16 : p 2 5) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c2724 h t _x22 _x23 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 2 3 := fun t => c2592 h h0 t _x22 _x27 _x26 _x24
  have h2 : ¬ p 3 6 := fun t => c2694 h t _x22 _x27 _x26 _x23 _x24 _x25
  have h3 : p 1 4 := Classical.byContradiction (fun t => c2732 h t _x16 _x22 _x23 _x24 _x25 _x26 _x27)
  have h4 : ¬ p 1 3 := fun t => c2244 h h3 t _x22 _x27 _x16 h0
  have h5 : ¬ p 0 4 := fun t => c2735 h t _x16 _x22 _x23 _x24 _x25 _x26 _x27
  have h6 : ¬ p 0 6 := fun t => c2737 h t _x16 _x22 _x23 _x24 _x25 _x26 _x27
  have h7 : p 0 7 := Classical.byContradiction (fun t => c2739 h t h6 h4 h3 _x16 h1 h0 h2 _x24 _x25 _x26 _x27)
  have h8 : ¬ p 0 2 := fun t => c1898 h h7 t h0 _x24 _x26 _x27
  have h9 : ¬ p 0 1 := fun t => c1442 h h7 t h3 _x24 _x26 _x27
  have h10 : ¬ p 2 7 := fun t => c2740 h t h6 h5 h3 _x16 h0 _x22 _x24 _x26 _x27
  have h11 : p 1 7 := Classical.byContradiction (fun t => c617 h h6 h9 t h10 h1 h2)
  have h12 : ¬ p 2 6 := fun t => c2450 h h11 h3 h0 t _x26 _x27
  have h13 : ¬ p 3 5 := fun t => c2534 h h11 h3 _x24 _x26 t _x22
  have h14 : ¬ p 1 6 := fun t => c2490 h h11 t _x24 h0 _x16 _x27
  have h15 : ¬ p 0 5 := fun t => c908 h h7 t _x16 h0 h3 h11
  exact c437 h h15 h8 h12 h14 h4 h13
theorem c2742 (_x13 : p 1 7) (_x6 : ¬ p 0 6) (_x10 : p 1 4) (_x16 : ¬ p 2 5) (_x15 : p 2 4) (_x21 : ¬ p 3 6) (_x22 : p 3 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c2520 h _x10 t _x22 _x27 _x26 _x24
  have h1 : ¬ p 2 6 := fun t => c2450 h _x13 _x10 _x15 t _x26 _x27
  have h2 : ¬ p 3 5 := fun t => c2534 h _x13 _x10 _x24 _x26 t _x22
  have h3 : ¬ p 1 2 := fun t => c2426 h _x13 t _x15 _x24 _x26 _x27
  have h4 : p 0 1 := Classical.byContradiction (fun t => c377 h _x6 t h0 h2 _x16 h1)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c473 h _x6 t _x16 h3 h0 _x21)
  exact c1460 h h5 h4 _x13 _x25 _x24 _x26
theorem c2743 (_x17 : ¬ p 2 6) (_x13 : ¬ p 1 7) (_x6 : ¬ p 0 6) (_x10 : p 1 4) (_x16 : ¬ p 2 5) (_x15 : p 2 4) (_x21 : ¬ p 3 6) (_x22 : p 3 7) (_x24 : p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c2520 h _x10 t _x22 _x27 _x26 _x24
  have h1 : ¬ p 2 3 := fun t => c2592 h _x15 t _x22 _x27 _x26 _x24
  have h2 : p 0 7 := Classical.byContradiction (fun t => c667 h t _x6 _x17 h1 h0 _x13)
  have h3 : ¬ p 0 2 := fun t => c1898 h h2 t _x15 _x24 _x26 _x27
  have h4 : ¬ p 0 1 := fun t => c1442 h h2 t _x10 _x24 _x26 _x27
  have h5 : p 1 5 := Classical.byContradiction (fun t => c429 h _x6 h3 _x16 t h0 _x21)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c639 h _x6 h3 t _x13 h0 _x21)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c377 h _x6 h4 h0 t _x16 _x17)
  exact c2252 h h5 _x10 _x15 h6 _x22 h7
theorem c2744 (_x6 : ¬ p 0 6) (_x10 : p 1 4) (_x16 : ¬ p 2 5) (_x15 : p 2 4) (_x21 : ¬ p 3 6) (_x22 : p 3 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c2520 h _x10 t _x22 _x27 _x26 _x24
  have h1 : ¬ p 1 7 := fun t => c2742 h t _x6 _x10 _x16 _x15 _x21 _x22 _x24 _x25 _x26 _x27
  have h2 : p 2 6 := Classical.byContradiction (fun t => c2743 h t h1 _x6 _x10 _x16 _x15 _x21 _x22 _x24 _x26 _x27)
  have h3 : ¬ p 3 5 := fun t => c2608 h h2 _x15 _x25 _x22 t _x26
  have h4 : ¬ p 1 2 := fun t => c2440 h _x10 t h2 _x26 _x27 _x25
  have h5 : p 0 1 := Classical.byContradiction (fun t => c365 h _x6 t h4 _x16 h3 _x21)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c473 h _x6 t _x16 h4 h0 _x21)
  exact c688 h h6 h5 _x10 _x15 h2 _x26
theorem c2745 (_x17 : p 2 6) (_x13 : ¬ p 1 7) (_x3 : ¬ p 0 3) (_x6 : p 0 6) (_x10 : p 1 4) (_x16 : ¬ p 2 5) (_x15 : p 2 4) (_x22 : p 3 7) (_x23 : p 4 5) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c2608 h _x17 _x15 _x25 _x22 t _x26
  have h1 : ¬ p 1 2 := fun t => c2440 h _x10 t _x17 _x26 _x27 _x25
  have h2 : ¬ p 0 7 := fun t => c1958 h t _x6 _x17 _x15 _x23 _x27
  exact c583 h h2 _x3 h0 _x16 h1 _x13
theorem c2746 (_x13 : ¬ p 1 7) (_x3 : ¬ p 0 3) (_x6 : p 0 6) (_x9 : ¬ p 1 3) (_x10 : p 1 4) (_x16 : ¬ p 2 5) (_x15 : p 2 4) (_x21 : ¬ p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c1444 h _x6 t _x10 _x25 _x27 _x26
  have h1 : ¬ p 0 2 := fun t => c1900 h _x6 t _x15 _x25 _x27 _x26
  have h2 : ¬ p 2 6 := fun t => c2745 h t _x13 _x3 _x6 _x10 _x16 _x15 _x22 _x23 _x25 _x26 _x27
  have h3 : p 0 7 := Classical.byContradiction (fun t => c637 h t h1 h2 _x21 _x9 _x13)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c619 h _x3 h0 _x13 t h2 _x21)
  exact c1968 h h3 _x6 _x26 _x23 _x15 h4
theorem c2747 (_x10 : p 1 4) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 5 := fun t => c2741 h t _x22 _x23 _x24 _x25 _x26 _x27
  have h1 : p 2 4 := Classical.byContradiction (fun t => c2724 h t _x22 _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 3 6 := fun t => c2694 h t _x22 _x27 _x26 _x23 _x24 _x25
  have h3 : ¬ p 1 3 := fun t => c2520 h _x10 t _x22 _x27 _x26 _x24
  have h4 : p 0 6 := Classical.byContradiction (fun t => c2744 h t _x10 h0 h1 h2 _x22 _x24 _x25 _x26 _x27)
  have h5 : ¬ p 0 3 := fun t => c1990 h h4 t _x22 _x27 _x23 _x24
  have h6 : ¬ p 0 1 := fun t => c1444 h h4 t _x10 _x25 _x27 _x26
  have h7 : p 1 7 := Classical.byContradiction (fun t => c2746 h t h5 h4 h3 _x10 h0 h1 h2 _x22 _x23 _x25 _x26 _x27)
  have h8 : ¬ p 2 6 := fun t => c2450 h h7 _x10 h1 t _x26 _x27
  have h9 : ¬ p 0 5 := fun t => c1498 h h4 t _x27 h7 _x10 _x24
  exact c381 h h9 h6 h3 h2 h8 h0
theorem c2748 (_x17 : ¬ p 2 6) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 2) (_x13 : p 1 7) (_x3 : ¬ p 0 3) (_x6 : p 0 6) (_x10 : ¬ p 1 4) (_x16 : ¬ p 2 5) (_x21 : ¬ p 3 6) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c227 h t _x3 _x21 _x17 _x8 _x10)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c387 h _x3 _x1 t _x16 _x17 _x21)
  exact c1480 h _x6 h0 _x25 _x13 h1 _x26
theorem c2749 (_x13 : p 1 7) (_x6 : p 0 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c1990 h _x6 t _x22 _x27 _x23 _x24
  have h1 : ¬ p 1 4 := fun t => c2747 h t _x22 _x23 _x24 _x25 _x26 _x27
  have h2 : ¬ p 2 5 := fun t => c2741 h t _x22 _x23 _x24 _x25 _x26 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c2724 h t _x22 _x23 _x24 _x25 _x26 _x27)
  have h4 : ¬ p 3 6 := fun t => c2694 h t _x22 _x27 _x26 _x23 _x24 _x25
  have h5 : ¬ p 1 2 := fun t => c2426 h _x13 t h3 _x24 _x26 _x27
  have h6 : ¬ p 0 1 := fun t => c1462 h _x6 t _x13 _x27 _x23 _x24
  have h7 : p 2 6 := Classical.byContradiction (fun t => c2748 h t h6 h5 _x13 h0 _x6 h1 h2 h4 _x25 _x26)
  have h8 : ¬ p 3 4 := fun t => c2596 h h7 h3 t _x22 _x27 _x26
  have h9 : ¬ p 0 5 := fun t => c1956 h _x6 t _x27 _x25 h3 h7
  exact c101 h h9 h0 h8 h1 h5 h2
theorem c2750 (_x17 : p 2 6) (_x13 : ¬ p 1 7) (_x6 : p 0 6) (_x10 : ¬ p 1 4) (_x15 : p 2 4) (_x22 : p 3 7) (_x23 : p 4 5) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c2596 h _x17 _x15 t _x22 _x27 _x26
  have h1 : ¬ p 3 5 := fun t => c2608 h _x17 _x15 _x25 _x22 t _x26
  have h2 : ¬ p 0 5 := fun t => c1956 h _x6 t _x27 _x25 _x15 _x17
  have h3 : ¬ p 0 7 := fun t => c1958 h t _x6 _x17 _x15 _x23 _x27
  exact c1291 h h3 h2 h1 h0 _x10 _x13
theorem c2752 (_x4 : ¬ p 0 4) (_x6 : p 0 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c2724 h t _x22 _x23 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 1 4 := fun t => c2747 h t _x22 _x23 _x24 _x25 _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c2749 h t _x6 _x22 _x23 _x24 _x25 _x26 _x27
  have h3 : ¬ p 2 6 := fun t => c2750 h t h2 _x6 h1 h0 _x22 _x23 _x25 _x26 _x27
  have h4 : ¬ p 0 2 := fun t => c1900 h _x6 t h0 _x25 _x27 _x26
  have h5 : ¬ p 0 3 := fun t => c1990 h _x6 t _x22 _x27 _x23 _x24
  have h6 : ¬ p 2 3 := fun t => c2592 h h0 t _x22 _x27 _x26 _x24
  have h7 : ¬ p 3 6 := fun t => c2694 h t _x22 _x27 _x26 _x23 _x24 _x25
  have h8 : p 1 3 := Classical.byContradiction (fun t => c201 h _x4 h4 h3 h7 t h1)
  exact c2658 h h8 h5 _x4 h3 h6 _x22 _x23 _x24 _x25 _x26 _x27
theorem c2753 (_x6 : p 0 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 4 := fun t => c2747 h t _x22 _x23 _x24 _x25 _x26 _x27
  have h1 : ¬ p 2 5 := fun t => c2741 h t _x22 _x23 _x24 _x25 _x26 _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c2724 h t _x22 _x23 _x24 _x25 _x26 _x27)
  have h3 : ¬ p 1 7 := fun t => c2749 h t _x6 _x22 _x23 _x24 _x25 _x26 _x27
  have h4 : p 0 4 := Classical.byContradiction (fun t => c2752 h t _x6 _x22 _x23 _x24 _x25 _x26 _x27)
  have h5 : ¬ p 3 5 := fun t => c2008 h _x6 h4 _x25 _x22 t _x26
  have h6 : ¬ p 3 4 := fun t => c1996 h _x6 h4 t _x22 _x27 _x26
  have h7 : ¬ p 2 7 := fun t => c1924 h _x6 h4 h2 t _x27 _x26
  exact c2257 h h3 h0 h6 h5 h1 h7
theorem c2754 (_x7 : p 0 7) (_x3 : ¬ p 0 3) (_x4 : p 0 4) (_x19 : ¬ p 3 4) (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x14 : ¬ p 2 3) (_x15 : p 2 4) (_x23 : p 4 5) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c1922 h _x7 _x4 _x15 t _x26 _x27
  have h1 : p 1 2 := Classical.byContradiction (fun t => c221 h _x6 _x3 _x19 _x10 t h0)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c149 h _x6 t _x10 _x19 _x14 h0)
  exact c794 h _x7 h2 h1 _x15 _x23 _x27
theorem c2755 (_x4 : p 0 4) (_x19 : ¬ p 3 4) (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x16 : ¬ p 2 5) (_x15 : p 2 4) (_x21 : ¬ p 3 6) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c2592 h _x15 t _x22 _x27 _x26 _x24
  have h1 : ¬ p 0 3 := fun t => c1992 h _x4 t _x22 _x27 _x26 _x24
  have h2 : ¬ p 0 7 := fun t => c2754 h t h1 _x4 _x19 _x6 _x10 h0 _x15 _x23 _x26 _x27
  have h3 : p 1 7 := Classical.byContradiction (fun t => c1363 h h2 _x6 _x21 _x19 _x10 t)
  have h4 : ¬ p 1 2 := fun t => c2426 h h3 t _x15 _x24 _x26 _x27
  have h5 : ¬ p 0 1 := fun t => c1464 h _x4 t h3 _x27 _x26 _x24
  have h6 : p 3 5 := Classical.byContradiction (fun t => c365 h _x6 h5 h4 _x16 t _x21)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c341 h h2 h1 _x19 _x10 h4 t)
  exact c2606 h h7 _x15 _x24 _x26 h6 _x22
theorem c2756 (_x4 : ¬ p 0 4) (_x22 : p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c2753 h t _x22 _x23 _x24 _x25 _x26 _x27
  have h1 : ¬ p 1 4 := fun t => c2747 h t _x22 _x23 _x24 _x25 _x26 _x27
  have h2 : ¬ p 2 5 := fun t => c2741 h t _x22 _x23 _x24 _x25 _x26 _x27
  have h3 : p 2 4 := Classical.byContradiction (fun t => c2724 h t _x22 _x23 _x24 _x25 _x26 _x27)
  have h4 : ¬ p 2 3 := fun t => c2592 h h3 t _x22 _x27 _x26 _x24
  have h5 : ¬ p 3 6 := fun t => c2694 h t _x22 _x27 _x26 _x23 _x24 _x25
  have h6 : p 1 2 := Classical.byContradiction (fun t => c229 h h0 _x4 h1 t h4 h5)
  have h7 : ¬ p 1 3 := fun t => c2180 h t h6 h3 _x23 _x27 _x22
  have h8 : ¬ p 1 6 := fun t => c2428 h t h6 h3 _x25 _x27 _x26
  have h9 : p 0 5 := Classical.byContradiction (fun t => c111 h t _x4 h1 h7 h4 h2)
  have h10 : p 2 6 := Classical.byContradiction (fun t => c231 h h0 _x4 h1 h7 h4 t)
  have h11 : p 0 2 := Classical.byContradiction (fun t => c187 h _x4 t h4 h5 h8 h1)
  exact c1908 h h9 h11 h10 _x24 _x25 _x27
theorem c2757 (_x8 : p 1 2) (_x17 : ¬ p 2 6) (_x19 : p 3 4) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x16 : ¬ p 2 5) (_x15 : p 2 4) (_x22 : p 3 7) (_x23 : p 4 5) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c2180 h t _x8 _x15 _x23 _x27 _x22
  have h1 : ¬ p 1 5 := fun t => c2176 h t _x8 _x15 _x19 _x22 _x27
  exact c449 h _x6 _x3 h0 h1 _x16 _x17
theorem c2758 (_x9 : ¬ p 1 3) (_x8 : ¬ p 1 2) (_x19 : p 3 4) (_x3 : ¬ p 0 3) (_x6 : ¬ p 0 6) (_x16 : ¬ p 2 5) (_x15 : p 2 4) (_x21 : ¬ p 3 6) (_x22 : p 3 7) (_x24 : p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c2596 h t _x15 _x19 _x22 _x27 _x26
  have h1 : p 0 5 := Classical.byContradiction (fun t => c473 h _x6 t _x16 _x8 _x9 _x21)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c449 h _x6 _x3 _x9 t _x16 h0)
  have h3 : ¬ p 0 2 := fun t => c1648 h h1 t _x15 _x19 _x22 _x27
  have h4 : ¬ p 0 7 := fun t => c2024 h t h1 _x26 _x24 _x19 _x22
  have h5 : ¬ p 1 7 := fun t => c2552 h t h2 _x26 _x24 _x19 _x22
  exact c637 h h4 h3 h0 _x21 _x9 h5
theorem c2759 (_x22 : p 3 7) (_x23 : p 4 5) (_x27 : p 5 7) (_x26 : p 5 6) (_x25 : p 4 7) (_x24 : p 4 6) : False := by
  have h0 : ¬ p 3 6 := fun t => c2694 h t _x22 _x27 _x26 _x23 _x24 _x25
  have h1 : p 2 4 := Classical.byContradiction (fun t => c2724 h t _x22 _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 2 3 := fun t => c2592 h h1 t _x22 _x27 _x26 _x24
  have h3 : ¬ p 2 5 := fun t => c2741 h t _x22 _x23 _x24 _x25 _x26 _x27
  have h4 : ¬ p 1 4 := fun t => c2747 h t _x22 _x23 _x24 _x25 _x26 _x27
  have h5 : ¬ p 0 6 := fun t => c2753 h t _x22 _x23 _x24 _x25 _x26 _x27
  have h6 : p 0 4 := Classical.byContradiction (fun t => c2756 h t _x22 _x23 _x24 _x25 _x26 _x27)
  have h7 : ¬ p 0 3 := fun t => c1992 h h6 t _x22 _x27 _x26 _x24
  have h8 : p 3 4 := Classical.byContradiction (fun t => c2755 h h6 t h5 h4 h3 h1 h0 _x22 _x23 _x24 _x26 _x27)
  have h9 : ¬ p 2 6 := fun t => c2596 h t h1 h8 _x22 _x27 _x26
  have h10 : ¬ p 1 2 := fun t => c2757 h t h9 h8 h7 h5 h3 h1 _x22 _x23 _x27
  have h11 : p 1 3 := Classical.byContradiction (fun t => c2758 h t h10 h8 h7 h5 h3 h1 h0 _x22 _x24 _x26 _x27)
  have h12 : ¬ p 1 6 := fun t => c2514 h t h11 _x22 _x25 _x23 _x26
  have h13 : ¬ p 1 5 := fun t => c2516 h t h11 _x22 _x25 _x24 _x26
  exact c457 h h5 h7 h2 h3 h13 h12
theorem c2760 (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x16 : ¬ p 2 5) (_x8 : ¬ p 1 2) (_x21 : ¬ p 3 6) (_x15 : p 2 4) (_x19 : p 3 4) (_x6 : ¬ p 0 6) (_x22 : ¬ p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c2498 h t _x9 _x19 _x24 _x26 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c657 h _x6 t _x22 h0 _x8 _x17)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c2397 h h0 t _x16 _x17 _x21 _x22)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c627 h _x6 t _x8 h0 _x22 _x21)
  exact c76 h h1 h3 _x15 _x23 h2 _x9
theorem c2761 (_x17 : ¬ p 2 6) (_x16 : ¬ p 2 5) (_x8 : ¬ p 1 2) (_x21 : ¬ p 3 6) (_x15 : p 2 4) (_x4 : p 0 4) (_x19 : p 3 4) (_x6 : ¬ p 0 6) (_x22 : ¬ p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c2760 h t _x17 _x16 _x8 _x21 _x15 _x19 _x6 _x22 _x23 _x24 _x26 _x27
  have h1 : p 0 7 := Classical.byContradiction (fun t => c665 h t _x6 _x17 _x8 h0 _x22)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c473 h _x6 t _x16 _x8 h0 _x21)
  have h3 : ¬ p 0 2 := fun t => c1898 h h1 t _x15 _x24 _x26 _x27
  have h4 : ¬ p 2 7 := fun t => c1952 h h1 h2 _x26 _x24 _x15 t
  have h5 : p 1 7 := Classical.byContradiction (fun t => c627 h _x6 h3 _x8 t _x22 _x21)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c607 h _x6 t h0 _x22 h4 _x17)
  exact c1464 h _x4 h6 h5 _x27 _x26 _x24
theorem c2762 (_x17 : p 2 6) (_x8 : ¬ p 1 2) (_x21 : ¬ p 3 6) (_x15 : p 2 4) (_x4 : p 0 4) (_x19 : p 3 4) (_x6 : ¬ p 0 6) (_x22 : ¬ p 3 7) (_x23 : p 4 5) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c2572 h _x17 t _x19 _x25 _x27 _x26
  have h1 : ¬ p 0 7 := fun t => c1922 h t _x4 _x15 _x17 _x26 _x27
  have h2 : p 1 7 := Classical.byContradiction (fun t => c671 h h1 _x6 _x21 h0 _x8 t)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c661 h h1 _x6 t _x8 h0 _x22)
  exact c2486 h h2 h3 _x17 _x15 _x23 _x27
theorem c2763 (_x13 : p 1 7) (_x16 : p 2 5) (_x17 : ¬ p 2 6) (_x8 : ¬ p 1 2) (_x21 : ¬ p 3 6) (_x15 : p 2 4) (_x4 : p 0 4) (_x19 : p 3 4) (_x6 : ¬ p 0 6) (_x22 : ¬ p 3 7) (_x24 : p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c2222 h _x13 t _x19 _x15 _x16 _x27
  have h1 : ¬ p 0 1 := fun t => c1464 h _x4 t _x13 _x27 _x26 _x24
  have h2 : p 0 7 := Classical.byContradiction (fun t => c665 h t _x6 _x17 _x8 h0 _x22)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c603 h _x6 h1 _x8 t _x22 _x21)
  exact c1934 h h2 _x4 _x24 _x26 _x16 h3
theorem c2764 (_x16 : p 2 5) (_x17 : ¬ p 2 6) (_x27 : p 5 7) (_x8 : ¬ p 1 2) (_x21 : ¬ p 3 6) (_x15 : p 2 4) (_x4 : p 0 4) (_x19 : p 3 4) (_x6 : ¬ p 0 6) (_x22 : ¬ p 3 7) (_x24 : p 4 6) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 1 7 := fun t => c2763 h t _x16 _x17 _x8 _x21 _x15 _x4 _x19 _x6 _x22 _x24 _x26 _x27
  have h1 : p 0 3 := Classical.byContradiction (fun t => c657 h _x6 t _x22 h0 _x8 _x17)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c627 h _x6 t _x8 h0 _x22 _x21)
  exact c1548 h h1 h2 _x16 _x26 _x24 _x19
theorem c2765 (_x17 : ¬ p 2 6) (_x8 : ¬ p 1 2) (_x27 : p 5 7) (_x21 : ¬ p 3 6) (_x15 : p 2 4) (_x4 : p 0 4) (_x19 : p 3 4) (_x6 : ¬ p 0 6) (_x22 : ¬ p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x26 : p 5 6) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2761 h _x17 t _x8 _x21 _x15 _x4 _x19 _x6 _x22 _x23 _x24 _x26 _x27)
  exact c2764 h h0 _x17 _x27 _x8 _x21 _x15 _x4 _x19 _x6 _x22 _x24 _x26
theorem c2766 (_x8 : ¬ p 1 2) (_x21 : ¬ p 3 6) (_x15 : p 2 4) (_x4 : p 0 4) (_x19 : p 3 4) (_x6 : ¬ p 0 6) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h1 : ¬ p 2 6 := fun t => c2762 h t _x8 _x21 _x15 _x4 _x19 _x6 h0 _x23 _x25 _x26 _x27
  exact c2765 h h1 _x8 _x27 _x21 _x15 _x4 _x19 _x6 h0 _x23 _x24 _x26
theorem c2767 (_x16 : p 2 5) (_x17 : ¬ p 2 6) (_x13 : ¬ p 1 7) (_x8 : p 1 2) (_x4 : p 0 4) (_x19 : p 3 4) (_x6 : ¬ p 0 6) (_x22 : ¬ p 3 7) (_x24 : p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c2076 h t _x8 _x16 _x26 _x24 _x19
  have h1 : ¬ p 0 1 := fun t => c680 h _x4 t _x8 _x16 _x26 _x24
  have h2 : p 2 3 := Classical.byContradiction (fun t => c621 h _x6 h1 _x13 _x22 t _x17)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c607 h _x6 h1 h0 _x22 t _x17)
  exact c2570 h h3 h2 _x19 _x24 _x26 _x27
theorem c2768 (_x17 : ¬ p 2 6) (_x8 : p 1 2) (_x21 : ¬ p 3 6) (_x15 : p 2 4) (_x4 : p 0 4) (_x19 : p 3 4) (_x6 : ¬ p 0 6) (_x22 : ¬ p 3 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 6 := fun t => c2428 h t _x8 _x15 _x25 _x27 _x26
  have h1 : ¬ p 1 7 := fun t => c2426 h t _x8 _x15 _x24 _x26 _x27
  have h2 : ¬ p 2 5 := fun t => c2767 h t _x17 h1 _x8 _x4 _x19 _x6 _x22 _x24 _x26 _x27
  have h3 : p 1 5 := Classical.byContradiction (fun t => c2397 h h1 t h2 _x17 _x21 _x22)
  have h4 : p 3 5 := Classical.byContradiction (fun t => c2415 h h1 h0 _x17 h2 t _x22)
  have h5 : ¬ p 2 7 := fun t => c2444 h h3 _x8 t _x25 _x24 _x26
  have h6 : ¬ p 0 7 := fun t => c886 h t _x4 _x15 _x8 h3 _x27
  have h7 : ¬ p 2 3 := fun t => c2044 h h3 _x8 t _x19 _x24 _x26
  have h8 : ¬ p 1 3 := fun t => c2184 h t _x8 _x15 _x25 _x27 h4
  exact c663 h h6 _x6 h0 h8 h7 h5
theorem c2769 (_x21 : ¬ p 3 6) (_x15 : p 2 4) (_x4 : p 0 4) (_x19 : p 3 4) (_x6 : ¬ p 0 6) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h1 : p 1 2 := Classical.byContradiction (fun t => c2766 h t _x21 _x15 _x4 _x19 _x6 _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 1 7 := fun t => c2426 h t h1 _x15 _x24 _x26 _x27
  have h3 : ¬ p 1 6 := fun t => c2428 h t h1 _x15 _x25 _x27 _x26
  have h4 : p 2 6 := Classical.byContradiction (fun t => c2768 h t h1 _x21 _x15 _x4 _x19 _x6 h0 _x24 _x25 _x26 _x27)
  have h5 : ¬ p 2 3 := fun t => c2572 h h4 t _x19 _x25 _x27 _x26
  have h6 : ¬ p 0 2 := fun t => c1912 h _x4 t h4 _x26 _x27 _x25
  exact c631 h _x6 h6 h5 h0 h2 h3
theorem c2770 (_x8 : p 1 2) (_x7 : ¬ p 0 7) (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x23 : p 4 5) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c2584 h _x15 t _x21 _x26 _x27 _x25
  have h1 : ¬ p 1 3 := fun t => c2060 h t _x8 _x15 _x23 _x26 _x21
  have h2 : ¬ p 1 6 := fun t => c2428 h t _x8 _x15 _x25 _x27 _x26
  exact c663 h _x7 _x6 h2 h1 h0 _x18
theorem c2771 (_x15 : p 2 4) (_x4 : p 0 4) (_x19 : p 3 4) (_x6 : ¬ p 0 6) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h1 : p 3 6 := Classical.byContradiction (fun t => c2769 h t _x15 _x4 _x19 _x6 _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 2 7 := fun t => c2594 h t _x15 _x19 h1 _x26 _x27
  have h3 : ¬ p 0 7 := fun t => c1994 h t _x4 _x19 h1 _x26 _x27
  have h4 : ¬ p 0 3 := fun t => c1984 h _x4 t h1 _x26 _x27 _x25
  have h5 : ¬ p 2 3 := fun t => c2584 h _x15 t h1 _x26 _x27 _x25
  have h6 : ¬ p 1 2 := fun t => c2770 h t h3 h2 h1 _x15 _x6 _x23 _x25 _x26 _x27
  have h7 : p 1 6 := Classical.byContradiction (fun t => c661 h h3 _x6 t h6 h5 h0)
  have h8 : ¬ p 0 1 := fun t => c1456 h _x4 t h7 _x26 _x27 _x25
  have h9 : ¬ p 1 7 := fun t => c2558 h t h7 h1 _x19 _x23 _x27
  have h10 : ¬ p 1 5 := fun t => c2556 h h7 t _x27 _x25 _x19 h1
  have h11 : p 2 6 := Classical.byContradiction (fun t => c621 h _x6 h8 h9 h0 h5 t)
  have h12 : p 3 5 := Classical.byContradiction (fun t => c581 h h3 h4 t h10 h6 h2)
  exact c2612 h h11 _x15 _x25 _x27 h12 h1
theorem c2772 (_x14 : ¬ p 2 3) (_x3 : ¬ p 0 3) (_x7 : ¬ p 0 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x24 : p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c337 h _x7 _x3 _x14 _x15 _x10 t)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c265 h _x7 t _x10 _x15 _x14 _x22)
  exact c1464 h _x4 h1 h0 _x27 _x26 _x24
theorem c2773 (_x21 : p 3 6) (_x4 : p 0 4) (_x19 : p 3 4) (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c2771 h t _x4 _x19 _x6 _x23 _x24 _x25 _x26 _x27
  have h1 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h2 : ¬ p 0 7 := fun t => c1994 h t _x4 _x19 _x21 _x26 _x27
  have h3 : ¬ p 0 3 := fun t => c1984 h _x4 t _x21 _x26 _x27 _x25
  have h4 : p 2 3 := Classical.byContradiction (fun t => c2772 h t h3 h2 h0 _x4 _x10 h1 _x24 _x26 _x27)
  have h5 : ¬ p 2 7 := fun t => c2578 h t h4 _x21 _x24 _x23 _x27
  have h6 : ¬ p 2 6 := fun t => c2572 h t h4 _x19 _x25 _x27 _x26
  have h7 : p 1 3 := Classical.byContradiction (fun t => c329 h h2 h3 t _x10 h0 h5)
  have h8 : p 1 7 := Classical.byContradiction (fun t => c979 h h2 _x6 h6 h0 _x10 t)
  exact c2506 h h8 h7 _x21 _x24 _x23 _x27
theorem c2774 (_x14 : p 2 3) (_x4 : p 0 4) (_x19 : p 3 4) (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c2773 h t _x4 _x19 _x6 _x10 _x23 _x24 _x25 _x26 _x27
  have h1 : ¬ p 2 4 := fun t => c2771 h t _x4 _x19 _x6 _x23 _x24 _x25 _x26 _x27
  have h2 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h3 : ¬ p 2 7 := fun t => c2570 h t _x14 _x19 _x24 _x26 _x27
  have h4 : p 1 6 := Classical.byContradiction (fun t => c2327 h t _x10 h1 h3 h2 h0)
  have h5 : ¬ p 0 1 := fun t => c1456 h _x4 t h4 _x26 _x27 _x25
  have h6 : ¬ p 1 2 := fun t => c2042 h h4 t _x14 _x19 _x23 _x26
  exact c603 h _x6 h5 h6 h3 h2 h0
theorem c2775 (_x4 : p 0 4) (_x19 : p 3 4) (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h1 : ¬ p 2 4 := fun t => c2771 h t _x4 _x19 _x6 _x23 _x24 _x25 _x26 _x27
  have h2 : ¬ p 3 6 := fun t => c2773 h t _x4 _x19 _x6 _x10 _x23 _x24 _x25 _x26 _x27
  have h3 : ¬ p 2 3 := fun t => c2774 h t _x4 _x19 _x6 _x10 _x23 _x24 _x25 _x26 _x27
  have h4 : p 0 1 := Classical.byContradiction (fun t => c145 h _x6 t _x10 h1 h3 h2)
  have h5 : ¬ p 1 7 := fun t => c1464 h _x4 h4 t _x27 _x26 _x24
  have h6 : ¬ p 1 6 := fun t => c1456 h _x4 h4 t _x26 _x27 _x25
  have h7 : p 2 6 := Classical.byContradiction (fun t => c2325 h h5 _x10 h1 t h2 h0)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c631 h _x6 t h3 h0 h5 h6)
  exact c1912 h _x4 h8 h7 _x26 _x27 _x25
theorem c2776 (_x21 : ¬ p 3 6) (_x15 : ¬ p 2 4) (_x19 : p 3 4) (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c2775 h t _x19 _x6 _x10 _x23 _x24 _x25 _x26 _x27
  have h1 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h2 : p 1 7 := Classical.byContradiction (fun t => c1343 h _x6 h0 _x10 t h1 _x21)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c1799 h _x6 h0 _x15 t h1 _x21)
  have h4 : ¬ p 1 3 := fun t => c2498 h h2 t _x19 _x24 _x26 _x27
  have h5 : ¬ p 2 3 := fun t => c2570 h h3 t _x19 _x24 _x26 _x27
  have h6 : p 1 6 := Classical.byContradiction (fun t => c235 h _x6 h0 _x15 h5 h4 t)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c233 h _x6 h0 _x15 t h4 _x21)
  exact c2442 h h6 h7 h3 _x25 _x23 _x26
theorem c2777 (_x12 : p 1 6) (_x14 : ¬ p 2 3) (_x21 : p 3 6) (_x15 : ¬ p 2 4) (_x4 : ¬ p 0 4) (_x19 : p 3 4) (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x23 : p 4 5) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c2500 h _x12 t _x19 _x25 _x27 _x26
  have h1 : ¬ p 1 7 := fun t => c2558 h t _x12 _x21 _x19 _x23 _x27
  have h2 : ¬ p 1 5 := fun t => c2556 h _x12 t _x27 _x25 _x19 _x21
  have h3 : p 2 6 := Classical.byContradiction (fun t => c231 h _x6 _x4 _x10 h0 _x14 t)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c307 h _x4 t _x14 _x22 h1 _x10)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c115 h t _x4 _x15 _x14 h0 h2)
  exact c1550 h h5 h4 h3 _x21 _x19 _x23
theorem c2778 (_x14 : ¬ p 2 3) (_x15 : ¬ p 2 4) (_x19 : p 3 4) (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c2776 h t _x15 _x19 _x6 _x10 _x23 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 0 4 := fun t => c2775 h t _x19 _x6 _x10 _x23 _x24 _x25 _x26 _x27
  have h2 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h3 : ¬ p 1 6 := fun t => c2777 h t _x14 h0 _x15 h1 _x19 _x6 _x10 h2 _x23 _x25 _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c235 h _x6 h1 _x15 _x14 t h3)
  have h5 : ¬ p 1 7 := fun t => c2506 h t h4 h0 _x24 _x23 _x27
  have h6 : ¬ p 1 5 := fun t => c2508 h t h4 h0 _x24 _x25 _x27
  have h7 : p 0 1 := Classical.byContradiction (fun t => c281 h h1 t h5 h2 _x14 _x15)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c631 h _x6 t _x14 h2 h5 h3)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c769 h _x6 h1 _x15 t h6 h3)
  exact c384 h h8 h7 h4 h0 _x26 h9
theorem c2779 (_x15 : ¬ p 2 4) (_x19 : p 3 4) (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c2775 h t _x19 _x6 _x10 _x23 _x24 _x25 _x26 _x27
  have h1 : p 3 6 := Classical.byContradiction (fun t => c2776 h t _x15 _x19 _x6 _x10 _x23 _x24 _x25 _x26 _x27)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c2778 h t _x15 _x19 _x6 _x10 _x23 _x24 _x25 _x26 _x27)
  have h3 : ¬ p 2 7 := fun t => c2578 h t h2 h1 _x24 _x23 _x27
  have h4 : ¬ p 2 5 := fun t => c2580 h t h2 h1 _x24 _x25 _x27
  have h5 : ¬ p 2 6 := fun t => c2572 h t h2 _x19 _x25 _x27 _x26
  have h6 : p 1 5 := Classical.byContradiction (fun t => c761 h _x6 h0 _x10 t h4 h5)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c959 h _x6 h0 _x10 t h3 h5)
  exact c2550 h h7 h6 _x26 h1 _x19 _x25
theorem c2780 (_x9 : ¬ p 1 3) (_x14 : ¬ p 2 3) (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x4 : ¬ p 0 4) (_x19 : p 3 4) (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x25 : p 4 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c231 h _x6 _x4 _x10 _x9 _x14 t)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c321 h _x4 t _x18 _x22 _x9 _x10)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c351 h t _x4 _x10 _x9 _x14 _x18)
  exact c1762 h h2 h1 h0 _x21 _x19 _x25
theorem c2781 (_x21 : p 3 6) (_x19 : p 3 4) (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c2779 h t _x19 _x6 _x10 _x23 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 0 4 := fun t => c2775 h t _x19 _x6 _x10 _x23 _x24 _x25 _x26 _x27
  have h2 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h3 : ¬ p 2 7 := fun t => c2594 h t h0 _x19 _x21 _x26 _x27
  have h4 : ¬ p 2 3 := fun t => c2584 h h0 t _x21 _x26 _x27 _x25
  have h5 : p 1 3 := Classical.byContradiction (fun t => c2780 h t h4 h3 _x21 h1 _x19 _x6 _x10 h2 _x25)
  have h6 : ¬ p 1 7 := fun t => c2506 h t h5 _x21 _x24 _x23 _x27
  have h7 : ¬ p 1 6 := fun t => c2500 h t h5 _x19 _x25 _x27 _x26
  have h8 : p 0 2 := Classical.byContradiction (fun t => c631 h _x6 t h4 h2 h6 h7)
  have h9 : p 0 3 := Classical.byContradiction (fun t => c339 h h1 t h4 h3 h6 _x10)
  have h10 : p 2 6 := Classical.byContradiction (fun t => c959 h _x6 h1 _x10 h6 h3 t)
  exact c1560 h h9 h8 h10 _x26 _x23 _x19
theorem c2782 (_x19 : p 3 4) (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h1 : ¬ p 0 4 := fun t => c2775 h t _x19 _x6 _x10 _x23 _x24 _x25 _x26 _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c2779 h t _x19 _x6 _x10 _x23 _x24 _x25 _x26 _x27)
  have h3 : ¬ p 3 6 := fun t => c2781 h t _x19 _x6 _x10 _x23 _x24 _x25 _x26 _x27
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1343 h _x6 h1 _x10 t h0 h3)
  have h5 : ¬ p 1 2 := fun t => c2426 h h4 t h2 _x24 _x26 _x27
  have h6 : p 2 3 := Classical.byContradiction (fun t => c229 h _x6 h1 _x10 h5 t h3)
  have h7 : ¬ p 2 7 := fun t => c2570 h t h6 _x19 _x24 _x26 _x27
  have h8 : p 0 3 := Classical.byContradiction (fun t => c347 h h1 t h0 h7 h5 _x10)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c603 h _x6 t h5 h7 h0 h3)
  exact c1224 h h8 h9 h4 _x27 _x23 _x19
theorem c2783 (_x4 : ¬ p 0 4) (_x21 : ¬ p 3 6) (_x15 : p 2 4) (_x19 : ¬ p 3 4) (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c1343 h _x6 _x4 _x10 t _x22 _x21)
  have h1 : ¬ p 1 2 := fun t => c2426 h h0 t _x15 _x24 _x26 _x27
  have h2 : p 2 3 := Classical.byContradiction (fun t => c229 h _x6 _x4 _x10 h1 t _x21)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c173 h _x6 t h1 _x10 _x19 _x21)
  have h4 : ¬ p 1 3 := fun t => c2210 h h0 t h2 _x15 _x23 _x27
  have h5 : ¬ p 0 7 := fun t => c1898 h t h3 _x15 _x24 _x26 _x27
  have h6 : p 2 6 := Classical.byContradiction (fun t => c237 h _x6 _x4 _x19 h4 h1 t)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c1341 h h5 _x4 _x10 t _x21 _x22)
  exact c2486 h h0 h7 h6 _x15 _x23 _x27
theorem c2784 (_x13 : p 1 7) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x15 : p 2 4) (_x19 : ¬ p 3 4) (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x24 : p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c2426 h _x13 t _x15 _x24 _x26 _x27
  have h1 : ¬ p 0 1 := fun t => c1464 h _x4 t _x13 _x27 _x26 _x24
  have h2 : p 0 2 := Classical.byContradiction (fun t => c173 h _x6 t h0 _x10 _x19 _x21)
  have h3 : p 2 7 := Classical.byContradiction (fun t => c603 h _x6 h1 h0 t _x22 _x21)
  exact c1920 h _x4 h2 h3 _x27 _x26 _x24
theorem c2785 (_x21 : ¬ p 3 6) (_x15 : p 2 4) (_x27 : p 5 7) (_x19 : ¬ p 3 4) (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x26 : p 5 6) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c2783 h t _x21 _x15 _x19 _x6 _x10 _x22 _x23 _x24 _x26 _x27)
  have h1 : ¬ p 1 7 := fun t => c2784 h t h0 _x21 _x15 _x19 _x6 _x10 _x22 _x24 _x26 _x27
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1363 h t _x6 _x21 _x19 _x10 h1)
  have h3 : ¬ p 2 6 := fun t => c1922 h h2 h0 _x15 t _x26 _x27
  have h4 : ¬ p 0 2 := fun t => c1898 h h2 t _x15 _x24 _x26 _x27
  have h5 : p 0 1 := Classical.byContradiction (fun t => c151 h h4 t _x10 _x19 _x21 h3)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c2329 h h1 _x10 _x19 _x21 h3 t)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c627 h _x6 h4 t h1 _x22 _x21)
  exact c804 h h0 h5 h7 h6 _x27 _x23
theorem c2786 (_x4 : p 0 4) (_x21 : p 3 6) (_x15 : p 2 4) (_x19 : ¬ p 3 4) (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x23 : p 4 5) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c2584 h _x15 t _x21 _x26 _x27 _x25
  have h1 : ¬ p 0 3 := fun t => c1984 h _x4 t _x21 _x26 _x27 _x25
  have h2 : ¬ p 0 7 := fun t => c2754 h t h1 _x4 _x19 _x6 _x10 h0 _x15 _x23 _x26 _x27
  have h3 : p 1 6 := Classical.byContradiction (fun t => c1359 h h2 _x6 t _x10 _x19 _x22)
  have h4 : ¬ p 0 1 := fun t => c1456 h _x4 t h3 _x26 _x27 _x25
  have h5 : ¬ p 1 2 := fun t => c2428 h h3 t _x15 _x25 _x27 _x26
  have h6 : p 2 6 := Classical.byContradiction (fun t => c149 h _x6 h4 _x10 _x19 h0 t)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c293 h h2 t h5 _x10 _x19 _x22)
  exact c1912 h _x4 h7 h6 _x26 _x27 _x25
theorem c2787 (_x8 : ¬ p 1 2) (_x4 : ¬ p 0 4) (_x14 : ¬ p 2 3) (_x15 : p 2 4) (_x19 : ¬ p 3 4) (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c239 h _x6 _x4 _x19 _x14 _x8 t)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c349 h t _x4 _x10 _x8 _x14 _x22)
  have h2 : ¬ p 0 1 := fun t => c1450 h h1 t h0 _x24 _x23 _x27
  have h3 : ¬ p 0 2 := fun t => c1898 h h1 t _x15 _x24 _x26 _x27
  have h4 : p 2 7 := Classical.byContradiction (fun t => c249 h _x4 h2 _x8 t _x22 _x19)
  have h5 : p 1 7 := Classical.byContradiction (fun t => c297 h _x4 h3 _x8 t _x22 _x19)
  exact c2496 h h5 h0 _x26 _x23 _x15 h4
theorem c2788 (_x15 : p 2 4) (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c2782 h t _x6 _x10 _x23 _x24 _x25 _x26 _x27
  have h1 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h2 : p 3 6 := Classical.byContradiction (fun t => c2785 h t _x15 _x27 h0 _x6 _x10 h1 _x23 _x24 _x26)
  have h3 : ¬ p 2 3 := fun t => c2584 h _x15 t h2 _x26 _x27 _x25
  have h4 : ¬ p 0 4 := fun t => c2786 h t h2 _x15 h0 _x6 _x10 h1 _x23 _x25 _x26 _x27
  have h5 : p 1 2 := Classical.byContradiction (fun t => c2787 h t h4 h3 _x15 h0 _x6 _x10 h1 _x23 _x24 _x26 _x27)
  have h6 : ¬ p 1 7 := fun t => c2426 h t h5 _x15 _x24 _x26 _x27
  have h7 : ¬ p 1 6 := fun t => c2428 h t h5 _x15 _x25 _x27 _x26
  exact c1347 h _x6 h4 h0 h1 h6 h7
theorem c2789 (_x12 : ¬ p 1 6) (_x14 : ¬ p 2 3) (_x21 : p 3 6) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x23 : p 4 5) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1359 h t _x6 _x12 _x10 _x19 _x22)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c217 h _x6 t _x14 _x15 _x10 _x12)
  exact c1982 h h0 h1 _x21 _x26 _x23 _x25
theorem c2790 (_x12 : p 1 6) (_x8 : p 1 2) (_x4 : ¬ p 0 4) (_x19 : ¬ p 3 4) (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c2446 h _x12 _x8 t _x27 _x23 _x24
  have h1 : ¬ p 2 5 := fun t => c2432 h _x12 _x8 t _x27 _x25 _x24
  have h2 : p 1 5 := Classical.byContradiction (fun t => c2259 h t _x10 _x19 _x22 h0 h1)
  have h3 : p 2 6 := Classical.byContradiction (fun t => c1803 h _x6 _x4 _x19 _x22 h0 t)
  exact c2436 h h2 _x8 h3 _x24 _x25 _x27
theorem c2791 (_x8 : p 1 2) (_x4 : ¬ p 0 4) (_x21 : p 3 6) (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c2788 h t _x6 _x10 _x23 _x24 _x25 _x26 _x27
  have h1 : ¬ p 3 4 := fun t => c2782 h t _x6 _x10 _x23 _x24 _x25 _x26 _x27
  have h2 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h3 : ¬ p 1 6 := fun t => c2790 h t _x8 _x4 h1 _x6 _x10 h2 _x23 _x24 _x25 _x27
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1347 h _x6 _x4 h1 h2 t h3)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c2789 h h3 t _x21 h0 h1 _x6 _x10 h2 _x23 _x25 _x26)
  exact c2282 h h4 _x8 h5 _x21 _x24 _x25
theorem c2792 (_x14 : p 2 3) (_x8 : ¬ p 1 2) (_x4 : ¬ p 0 4) (_x21 : p 3 6) (_x19 : ¬ p 3 4) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c2578 h t _x14 _x21 _x24 _x23 _x27
  have h1 : ¬ p 2 5 := fun t => c2580 h t _x14 _x21 _x24 _x25 _x27
  have h2 : p 0 3 := Classical.byContradiction (fun t => c347 h _x4 t _x22 h0 _x8 _x10)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1731 h t _x4 _x19 _x22 h0 h1)
  exact c1980 h h3 h2 _x21 _x24 _x25 _x27
theorem c2793 (_x4 : ¬ p 0 4) (_x21 : p 3 6) (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c2788 h t _x6 _x10 _x23 _x24 _x25 _x26 _x27
  have h1 : ¬ p 3 4 := fun t => c2782 h t _x6 _x10 _x23 _x24 _x25 _x26 _x27
  have h2 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h3 : ¬ p 1 2 := fun t => c2791 h t _x4 _x21 _x6 _x10 _x23 _x24 _x25 _x26 _x27
  have h4 : ¬ p 2 3 := fun t => c2792 h t h3 _x4 _x21 h1 _x10 h2 _x23 _x24 _x25 _x27
  have h5 : p 1 6 := Classical.byContradiction (fun t => c2789 h t h4 _x21 h0 h1 _x6 _x10 h2 _x23 _x25 _x26)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c349 h t _x4 _x10 h3 h4 h2)
  have h7 : ¬ p 0 3 := fun t => c1982 h h6 t _x21 _x26 _x23 _x25
  have h8 : ¬ p 0 1 := fun t => c1450 h h6 t h5 _x24 _x23 _x27
  have h9 : p 1 7 := Classical.byContradiction (fun t => c345 h _x4 h7 h2 t h3 h0)
  have h10 : p 2 6 := Classical.byContradiction (fun t => c221 h _x6 h7 h1 _x10 h3 t)
  have h11 : ¬ p 3 5 := fun t => c2560 h h9 h5 _x21 t _x23 _x25
  have h12 : ¬ p 2 5 := fun t => c2488 h h9 h5 h10 t _x23 _x25
  exact c27 h h7 h8 _x10 h0 h12 h11
theorem c2794 (_x14 : ¬ p 2 3) (_x21 : p 3 6) (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c2793 h t _x21 _x6 _x10 _x23 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 0 3 := fun t => c1984 h h0 t _x21 _x26 _x27 _x25
  have h2 : ¬ p 2 4 := fun t => c2788 h t _x6 _x10 _x23 _x24 _x25 _x26 _x27
  have h3 : ¬ p 3 4 := fun t => c2782 h t _x6 _x10 _x23 _x24 _x25 _x26 _x27
  have h4 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h5 : p 1 6 := Classical.byContradiction (fun t => c2789 h t _x14 _x21 h2 h3 _x6 _x10 h4 _x23 _x25 _x26)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c2772 h _x14 h1 t h2 h0 _x10 h4 _x24 _x26 _x27)
  have h7 : ¬ p 0 1 := fun t => c1456 h h0 t h5 _x26 _x27 _x25
  have h8 : ¬ p 1 5 := fun t => c1474 h h6 h0 _x24 h5 t _x27
  have h9 : ¬ p 3 5 := fun t => c2002 h h6 h0 _x24 _x21 t _x27
  have h10 : p 2 6 := Classical.byContradiction (fun t => c149 h _x6 h7 _x10 h3 _x14 t)
  have h11 : p 0 2 := Classical.byContradiction (fun t => c71 h h1 t h2 _x10 h8 h9)
  exact c1912 h h0 h11 h10 _x26 _x27 _x25
theorem c2795 (_x21 : p 3 6) (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c2788 h t _x6 _x10 _x23 _x24 _x25 _x26 _x27
  have h1 : ¬ p 3 4 := fun t => c2782 h t _x6 _x10 _x23 _x24 _x25 _x26 _x27
  have h2 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h3 : p 0 4 := Classical.byContradiction (fun t => c2793 h t _x21 _x6 _x10 _x23 _x24 _x25 _x26 _x27)
  have h4 : ¬ p 0 3 := fun t => c1984 h h3 t _x21 _x26 _x27 _x25
  have h5 : p 2 3 := Classical.byContradiction (fun t => c2794 h t _x21 _x6 _x10 _x23 _x24 _x25 _x26 _x27)
  have h6 : ¬ p 2 7 := fun t => c2578 h t h5 _x21 _x24 _x23 _x27
  have h7 : ¬ p 0 2 := fun t => c1524 h h3 t h5 _x21 _x26 _x23
  have h8 : p 0 1 := Classical.byContradiction (fun t => c267 h h4 t _x10 h0 h6 h2)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c319 h h4 h7 h6 t _x10 h1)
  exact c1464 h h3 h8 h9 _x27 _x26 _x24
theorem c2796 (_x13 : ¬ p 1 7) (_x3 : ¬ p 0 3) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c2325 h _x13 _x10 _x15 t _x21 _x22)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c311 h _x3 t _x15 _x10 _x13 _x22)
  exact c1912 h _x4 h1 h0 _x26 _x27 _x25
theorem c2797 (_x3 : ¬ p 0 3) (_x4 : p 0 4) (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c2795 h t _x6 _x10 _x23 _x24 _x25 _x26 _x27
  have h1 : ¬ p 2 4 := fun t => c2788 h t _x6 _x10 _x23 _x24 _x25 _x26 _x27
  have h2 : ¬ p 3 4 := fun t => c2782 h t _x6 _x10 _x23 _x24 _x25 _x26 _x27
  have h3 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h4 : p 1 7 := Classical.byContradiction (fun t => c2796 h t _x3 _x4 h0 h1 _x10 h3 _x25 _x26 _x27)
  have h5 : ¬ p 0 1 := fun t => c1464 h _x4 t h4 _x27 _x26 _x24
  have h6 : p 2 6 := Classical.byContradiction (fun t => c147 h _x3 h5 _x10 h1 t h0)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c125 h _x6 h5 t h1 h2 h0)
  exact c2434 h h4 h7 h6 _x24 _x23 _x27
theorem c2798 (_x4 : p 0 4) (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c2795 h t _x6 _x10 _x23 _x24 _x25 _x26 _x27
  have h1 : ¬ p 2 4 := fun t => c2788 h t _x6 _x10 _x23 _x24 _x25 _x26 _x27
  have h2 : ¬ p 3 4 := fun t => c2782 h t _x6 _x10 _x23 _x24 _x25 _x26 _x27
  have h3 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h4 : p 0 3 := Classical.byContradiction (fun t => c2797 h t _x4 _x6 _x10 _x23 _x24 _x25 _x26 _x27)
  have h5 : ¬ p 2 5 := fun t => c1568 h _x4 h4 _x14 t _x26 _x24
  have h6 : ¬ p 2 6 := fun t => c1572 h _x4 h4 _x14 t _x26 _x23
  have h7 : ¬ p 2 7 := fun t => c1692 h _x4 h4 _x14 t _x27 _x23
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1871 h _x6 t h5 h7 h3 h0)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c2325 h t _x10 h1 h6 h0 h3)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c2331 h t _x10 h2 h3 h7 h6)
  exact c1476 h h8 _x4 _x24 h10 h9 _x27
theorem c2799 (_x14 : p 2 3) (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c2795 h t _x6 _x10 _x23 _x24 _x25 _x26 _x27
  have h1 : ¬ p 2 4 := fun t => c2788 h t _x6 _x10 _x23 _x24 _x25 _x26 _x27
  have h2 : ¬ p 3 4 := fun t => c2782 h t _x6 _x10 _x23 _x24 _x25 _x26 _x27
  have h3 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h4 : ¬ p 0 4 := fun t => c2798 h t _x14 _x6 _x10 _x23 _x24 _x25 _x26 _x27
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1343 h _x6 h4 _x10 t h3 h0)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c1799 h _x6 h4 h1 t h3 h0)
  have h7 : ¬ p 3 5 := fun t => c2574 h h6 _x14 t _x26 _x24 _x25
  have h8 : p 1 5 := Classical.byContradiction (fun t => c1145 h _x6 h4 _x10 t h7 h0)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c1601 h _x6 h4 h1 t h7 h0)
  have h10 : ¬ p 2 6 := fun t => c2470 h h5 h8 h9 t _x24 _x25
  have h11 : ¬ p 1 2 := fun t => c2444 h h8 t h6 _x25 _x24 _x26
  have h12 : ¬ p 1 3 := fun t => c2218 h h8 t _x14 h6 _x25 _x23
  exact c237 h _x6 h4 h2 h12 h11 h10
theorem c2800 (_x4 : ¬ p 0 4) (_x14 : ¬ p 2 3) (_x21 : ¬ p 3 6) (_x15 : ¬ p 2 4) (_x19 : ¬ p 3 4) (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c145 h _x6 t _x10 _x15 _x14 _x21)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c1343 h _x6 _x4 _x10 t _x22 _x21)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c229 h _x6 _x4 _x10 t _x14 _x21)
  have h3 : ¬ p 0 5 := fun t => c1460 h t h0 h1 _x25 _x24 _x26
  have h4 : ¬ p 2 5 := fun t => c2430 h h1 h2 t _x26 _x24 _x25
  exact c1623 h _x6 h3 h4 _x15 _x19 _x21
theorem c2801 (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h1 : ¬ p 3 4 := fun t => c2782 h t _x6 _x10 _x23 _x24 _x25 _x26 _x27
  have h2 : ¬ p 2 4 := fun t => c2788 h t _x6 _x10 _x23 _x24 _x25 _x26 _x27
  have h3 : ¬ p 3 6 := fun t => c2795 h t _x6 _x10 _x23 _x24 _x25 _x26 _x27
  have h4 : ¬ p 2 3 := fun t => c2799 h t _x6 _x10 _x23 _x24 _x25 _x26 _x27
  have h5 : p 0 1 := Classical.byContradiction (fun t => c145 h _x6 t _x10 h2 h4 h3)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c2800 h t h4 h3 h2 h1 _x6 _x10 h0 _x24 _x25 _x26)
  have h7 : ¬ p 1 7 := fun t => c1464 h h6 h5 t _x27 _x26 _x24
  have h8 : ¬ p 1 6 := fun t => c1456 h h6 h5 t _x26 _x27 _x25
  have h9 : p 2 6 := Classical.byContradiction (fun t => c2325 h h7 _x10 h2 t h3 h0)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c631 h _x6 t h4 h0 h7 h8)
  exact c1912 h h6 h10 h9 _x26 _x27 _x25
theorem c2802 (_x13 : ¬ p 1 7) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x6 : p 0 6) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c2325 h _x13 _x10 _x15 t _x21 _x22)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c2796 h _x13 t _x4 _x21 _x15 _x10 _x22 _x25 _x26 _x27)
  have h2 : ¬ p 2 5 := fun t => c1940 h _x6 _x4 _x25 _x27 t h0
  have h3 : ¬ p 3 5 := fun t => c1976 h _x6 h1 t _x27 _x25 _x24
  exact c2249 h _x13 _x10 _x15 h2 h3 _x22
theorem c2803 (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x10 : ¬ p 1 4) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c2801 h t _x10 _x23 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h2 : p 1 7 := Classical.byContradiction (fun t => c2802 h t _x15 _x4 _x21 h0 _x10 h1 _x24 _x25 _x26 _x27)
  have h3 : ¬ p 0 1 := fun t => c1462 h h0 t h2 _x27 _x23 _x24
  have h4 : ¬ p 1 5 := fun t => c1480 h h0 _x4 _x25 h2 t _x26
  have h5 : ¬ p 1 6 := fun t => c1472 h h0 _x4 _x23 _x27 h2 t
  have h6 : p 2 7 := Classical.byContradiction (fun t => c2327 h h5 _x10 _x15 t h1 _x21)
  have h7 : ¬ p 2 5 := fun t => c1936 h h0 _x4 _x25 h6 t _x26
  have h8 : ¬ p 2 6 := fun t => c1928 h h0 _x4 _x23 _x27 h6 t
  have h9 : p 3 4 := Classical.byContradiction (fun t => c2151 h h5 h4 h7 _x15 t _x21)
  have h10 : p 0 3 := Classical.byContradiction (fun t => c147 h t h3 _x10 _x15 h8 _x21)
  exact c1972 h h0 h10 h9 _x25 _x27 _x26
theorem c2804 (_x13 : p 1 7) (_x18 : ¬ p 2 7) (_x2 : ¬ p 0 2) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x6 : p 0 6) (_x22 : ¬ p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c1462 h _x6 t _x13 _x27 _x23 _x24
  have h1 : ¬ p 1 6 := fun t => c1472 h _x6 _x4 _x23 _x27 _x13 t
  exact c615 h _x2 h0 h1 _x21 _x22 _x18
theorem c2805 (_x1 : ¬ p 0 1) (_x13 : ¬ p 1 7) (_x15 : p 2 4) (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x6 : p 0 6) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c1924 h _x6 _x4 _x15 t _x27 _x26
  have h1 : ¬ p 0 2 := fun t => c1900 h _x6 t _x15 _x25 _x27 _x26
  have h2 : p 1 6 := Classical.byContradiction (fun t => c615 h h1 _x1 t _x21 _x22 h0)
  have h3 : p 3 4 := Classical.byContradiction (fun t => c271 h h1 _x1 _x10 t _x22 h0)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c623 h h1 _x1 _x13 _x22 _x21 t)
  have h5 : ¬ p 1 3 := fun t => c2500 h h2 t h3 _x25 _x27 _x26
  have h6 : ¬ p 0 3 := fun t => c1972 h _x6 t h3 _x25 _x27 _x26
  have h7 : ¬ p 2 5 := fun t => c1940 h _x6 _x4 _x25 _x27 t h4
  have h8 : ¬ p 0 5 := fun t => c1956 h _x6 t _x27 _x25 _x15 h4
  exact c571 h h8 h6 h5 _x13 h0 h7
theorem c2806 (_x4 : p 0 4) (_x21 : ¬ p 3 6) (_x10 : ¬ p 1 4) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c2801 h t _x10 _x23 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h2 : p 2 4 := Classical.byContradiction (fun t => c2803 h t _x4 _x21 _x10 _x23 _x24 _x25 _x26 _x27)
  have h3 : ¬ p 0 2 := fun t => c1900 h h0 t h2 _x25 _x27 _x26
  have h4 : ¬ p 2 7 := fun t => c1924 h h0 _x4 h2 t _x27 _x26
  have h5 : ¬ p 1 7 := fun t => c2804 h t h4 h3 _x4 _x21 h0 h1 _x23 _x24 _x27
  have h6 : p 0 1 := Classical.byContradiction (fun t => c2805 h t h5 h2 _x4 _x21 h0 _x10 h1 _x25 _x26 _x27)
  have h7 : ¬ p 1 5 := fun t => c1448 h h0 h6 t _x27 _x25 _x24
  have h8 : ¬ p 1 2 := fun t => c674 h h0 h6 t h2 _x23 _x26
  have h9 : ¬ p 1 6 := fun t => c1456 h _x4 h6 t _x26 _x27 _x25
  have h10 : p 0 7 := Classical.byContradiction (fun t => c625 h t h3 h8 h9 _x21 h1)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c2399 h h9 h7 t h4 h1 _x21)
  exact c1966 h h10 h0 _x26 h11 h2 _x25
theorem c2807 (_x8 : ¬ p 1 2) (_x3 : ¬ p 0 3) (_x13 : ¬ p 1 7) (_x2 : ¬ p 0 2) (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x24 : p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c307 h _x4 _x2 t _x22 _x13 _x10)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c347 h _x4 _x3 _x22 t _x8 _x10)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c297 h _x4 _x2 _x8 _x13 _x22 t)
  exact c2570 h h1 h0 h2 _x24 _x26 _x27
end A5.SixCert
