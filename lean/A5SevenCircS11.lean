import A5SevenCircS10
namespace A5.SevenCirc
variable {p:P} (h:Bad p)
include h
theorem c2609 (_x11 : p 1 6) (_x2 : p 0 2) (_x16 : ¬ p 3 4) (_x10 : p 1 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 3 := fun t => c2607 h t _x10 _x7
  have h2 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h3 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h4 : ¬ p 2 5 := fun t => c137 h h2 _x2 t _x10 _x11
  have h5 : ¬ p 2 4 := fun t => c2608 h t _x11 _x2 _x10 _x7
  have h6 : p 0 5 := Classical.byContradiction (fun t => c258 h t h1 _x16 h5 h4)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c494 h t h5 _x16 h3 h0)
  exact c141 h h2 h6 _x10 _x7 h7
theorem c2610 (_x2 : p 0 2) (_x16 : ¬ p 3 4) (_x10 : p 1 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 3 := fun t => c2607 h t _x10 _x7
  have h2 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h3 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h4 : ¬ p 1 6 := fun t => c2609 h t _x2 _x16 _x10 _x7
  have h5 : p 1 4 := Classical.byContradiction (fun t => c470 h h4 t _x16 h3 h0)
  have h6 : ¬ p 4 6 := fun t => c109 h h2 _x2 _x7 h5 t
  have h7 : p 0 4 := Classical.byContradiction (fun t => c344 h t h1 h3 h0 h6)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c340 h t h1 _x16 h6 h0)
  have h9 : ¬ p 2 6 := fun t => c117 h h2 h7 h5 _x7 t
  have h10 : ¬ p 2 4 := fun t => c95 h h8 h7 t _x7 _x10
  exact c494 h h9 h10 _x16 h3 h0
theorem c2611 (_x16 : ¬ p 3 4) (_x10 : p 1 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 3 := fun t => c2607 h t _x10 _x7
  have h2 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h3 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h4 : ¬ p 0 2 := fun t => c2610 h t _x16 _x10 _x7
  have h5 : p 2 6 := Classical.byContradiction (fun t => c300 h h1 h4 t h0 h3)
  have h6 : ¬ p 0 5 := fun t => c141 h h2 t _x10 _x7 h5
  have h7 : p 4 6 := Classical.byContradiction (fun t => c340 h h6 h1 _x16 t h0)
  have h8 : p 2 4 := Classical.byContradiction (fun t => c246 h h6 h4 t _x16 h3)
  have h9 : ¬ p 4 5 := fun t => c441 h _x10 _x7 h5 h7 t
  have h10 : ¬ p 0 1 := fun t => c97 h h2 t _x7 h8 h7
  have h11 : p 2 3 := Classical.byContradiction (fun t => c242 h h6 h4 t _x16 h9)
  have h12 : p 1 3 := Classical.byContradiction (fun t => c146 h h6 h10 t _x16 h9)
  have h13 : p 1 6 := Classical.byContradiction (fun t => c204 h h1 h10 t h0 h3)
  exact c397 h h13 h12 h11 h8 h7
theorem c2612 (_x13 : p 2 4) (_x11 : p 1 6) (_x15 : p 2 6) (_x10 : p 1 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2611 h t _x10 _x7)
  have h2 : ¬ p 0 3 := fun t => c2607 h t _x10 _x7
  have h3 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h4 : ¬ p 3 6 := fun t => c389 h _x11 _x7 _x13 h1 t
  have h5 : ¬ p 4 5 := fun t => c455 h _x11 _x10 t _x13 _x15
  have h6 : ¬ p 0 4 := fun t => c119 h h3 t _x13 _x7 _x11
  exact c348 h h6 h2 h4 h0 h5
theorem c2613 (_x13 : ¬ p 2 4) (_x2 : ¬ p 0 2) (_x10 : p 1 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h2 : ¬ p 0 3 := fun t => c2607 h t _x10 _x7
  have h3 : p 2 6 := Classical.byContradiction (fun t => c300 h h2 _x2 t h0 h1)
  have h4 : p 4 5 := Classical.byContradiction (fun t => c248 h h2 _x2 _x13 t h1)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c1128 h h2 _x2 _x13 t h0 h1)
  exact c441 h _x10 _x7 h3 h5 h4
theorem c2614 (_x2 : ¬ p 0 2) (_x10 : p 1 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 3 4 := Classical.byContradiction (fun t => c2611 h t _x10 _x7)
  have h2 : ¬ p 0 3 := fun t => c2607 h t _x10 _x7
  have h3 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h4 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h5 : p 2 6 := Classical.byContradiction (fun t => c300 h h2 _x2 t h0 h4)
  have h6 : ¬ p 0 5 := fun t => c141 h h3 t _x10 _x7 h5
  have h7 : p 2 4 := Classical.byContradiction (fun t => c2613 h t _x2 _x10 _x7)
  have h8 : ¬ p 1 6 := fun t => c2612 h h7 t h5 _x10 _x7
  have h9 : p 0 1 := Classical.byContradiction (fun t => c204 h h2 t h8 h0 h4)
  have h10 : p 1 3 := Classical.byContradiction (fun t => c208 h h6 h2 t h8 h0)
  exact c641 h h3 h9 h10 h1 h7 h5
theorem c2615 (_x13 : p 2 4) (_x11 : ¬ p 1 6) (_x10 : p 1 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 3 := fun t => c2607 h t _x10 _x7
  have h2 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h3 : p 0 1 := Classical.byContradiction (fun t => c204 h h1 t _x11 h0 h2)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c2614 h t _x10 _x7)
  have h5 : p 3 4 := Classical.byContradiction (fun t => c2611 h t _x10 _x7)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h7 : ¬ p 1 3 := fun t => c7 h h4 h3 t h5 _x13
  have h8 : ¬ p 4 6 := fun t => c97 h h6 h3 _x7 _x13 t
  have h9 : ¬ p 4 5 := fun t => c83 h h4 h3 _x10 t _x13
  exact c462 h _x11 h7 h2 h9 h8
theorem c2616 (_x8 : ¬ p 1 3) (_x11 : ¬ p 1 6) (_x10 : p 1 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 2 4 := fun t => c2615 h t _x11 _x10 _x7
  have h2 : p 0 2 := Classical.byContradiction (fun t => c2614 h t _x10 _x7)
  have h3 : ¬ p 0 3 := fun t => c2607 h t _x10 _x7
  have h4 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h5 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h6 : p 0 5 := Classical.byContradiction (fun t => c208 h t h3 _x8 _x11 h0)
  have h7 : ¬ p 2 6 := fun t => c141 h h4 h6 _x10 _x7 t
  have h8 : p 0 4 := Classical.byContradiction (fun t => c1180 h t h3 h5 h0 h7 h1)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c1298 h _x11 _x8 h5 t h1 h7)
  exact c87 h h8 h2 _x7 _x10 h9
theorem c2617 (_x8 : p 1 3) (_x10 : p 1 5) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 0 2 := Classical.byContradiction (fun t => c2614 h t _x10 _x7)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c2611 h t _x10 _x7)
  have h3 : ¬ p 0 3 := fun t => c2607 h t _x10 _x7
  have h4 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h5 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h6 : ¬ p 4 6 := fun t => c673 h h4 h1 _x7 _x8 h2 t
  have h7 : ¬ p 0 4 := fun t => c13 h t h1 _x7 _x8 h2
  exact c344 h h7 h3 h5 h0 h6
theorem c2618 (_x10 : p 1 5) (_x7 : p 1 2) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h1 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h2 : ¬ p 0 3 := fun t => c2607 h t _x10 _x7
  have h3 : p 3 4 := Classical.byContradiction (fun t => c2611 h t _x10 _x7)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c2614 h t _x10 _x7)
  have h5 : ¬ p 1 3 := fun t => c2617 h t _x10 _x7
  have h6 : p 1 6 := Classical.byContradiction (fun t => c2616 h h5 t _x10 _x7)
  have h7 : ¬ p 2 5 := fun t => c137 h h0 h4 t _x10 h6
  have h8 : ¬ p 2 4 := fun t => c2608 h t h6 h4 _x10 _x7
  have h9 : p 0 4 := Classical.byContradiction (fun t => c260 h t h2 h1 h7 h8)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c380 h t h5 h1 h7 h8)
  have h11 : ¬ p 4 5 := fun t => c87 h h9 h4 _x7 _x10 t
  have h12 : ¬ p 3 6 := fun t => c681 h h9 h4 _x7 h6 t h3
  have h13 : ¬ p 2 6 := fun t => c115 h h9 h4 t h6 h10
  exact c498 h h13 h8 h11 h1 h12
theorem c2619 (_x4 : p 0 4) (_x8 : ¬ p 1 3) (_x11 : p 1 6) (_x2 : p 0 2) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 5 := fun t => c2618 h t _x7
  have h2 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h3 : ¬ p 2 4 := fun t => c119 h h2 _x4 t _x7 _x11
  have h4 : ¬ p 4 6 := fun t => c111 h _x4 _x2 _x7 _x11 t
  have h5 : p 3 4 := Classical.byContradiction (fun t => c460 h h1 _x8 t h4 h0)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c1276 h h1 _x8 t h3 h4 h0)
  exact c743 h h2 _x4 h5 h6 _x7 _x11
theorem c2620 (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x2 : p 0 2) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 5 := fun t => c2618 h t _x7
  have h2 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h3 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h4 : p 4 6 := Classical.byContradiction (fun t => c344 h _x4 _x3 h3 h0 t)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c164 h _x4 _x3 h3 h1 t)
  exact c109 h h2 _x2 _x7 h5 h4
theorem c2621 (_x20 : p 4 6) (_x15 : p 2 6) (_x18 : ¬ p 3 6) (_x3 : p 0 3) (_x2 : p 0 2) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 5 := fun t => c2618 h t _x7
  have h2 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h3 : ¬ p 1 4 := fun t => c109 h h2 _x2 _x7 t _x20
  have h4 : ¬ p 3 4 := fun t => c275 h _x3 _x2 _x15 _x20 t
  exact c472 h h1 h3 h4 _x18 h0
theorem c2622 (_x8 : ¬ p 1 3) (_x11 : p 1 6) (_x2 : p 0 2) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 5 := fun t => c2618 h t _x7
  have h2 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h3 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h4 : ¬ p 0 4 := fun t => c2619 h t _x8 _x11 _x2 _x7
  have h5 : p 0 3 := Classical.byContradiction (fun t => c2620 h t h4 _x2 _x7)
  have h6 : ¬ p 2 3 := fun t => c71 h h2 h5 t _x7 _x11
  have h7 : ¬ p 3 6 := fun t => c63 h h5 _x2 _x7 _x11 t
  have h8 : p 2 6 := Classical.byContradiction (fun t => c424 h h1 _x8 h6 t h0)
  have h9 : ¬ p 4 6 := fun t => c2621 h t h8 h7 h5 _x2 _x7
  have h10 : p 0 1 := Classical.byContradiction (fun t => c992 h h4 t _x8 h3 h0 h9)
  have h11 : p 3 4 := Classical.byContradiction (fun t => c460 h h1 _x8 t h9 h0)
  have h12 : p 2 4 := Classical.byContradiction (fun t => c1276 h h1 _x8 h6 t h9 h0)
  exact c3 h h5 h10 _x7 h12 h11
theorem c2623 (_x20 : ¬ p 4 6) (_x15 : ¬ p 2 6) (_x4 : ¬ p 0 4) (_x12 : ¬ p 2 3) (_x11 : p 1 6) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 1 5 := fun t => c2618 h t _x7
  have h1 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h2 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h3 : p 1 4 := Classical.byContradiction (fun t => c1330 h h0 t _x20 _x15 _x12 h2)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1210 h t _x4 _x20 _x15 _x12 h2)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c486 h _x15 _x12 h2 t _x20)
  exact c239 h h1 h4 h5 h3 _x11
theorem c2624 (_x4 : ¬ p 0 4) (_x11 : p 1 6) (_x2 : p 0 2) (_x7 : p 1 2) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c2622 h t _x11 _x2 _x7)
  have h2 : ¬ p 2 3 := fun t => c65 h h0 _x2 t h1 _x11
  have h3 : ¬ p 3 6 := fun t => c61 h h0 _x2 _x7 h1 t
  have h4 : ¬ p 1 5 := fun t => c2618 h t _x7
  have h5 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h6 : p 0 3 := Classical.byContradiction (fun t => c2620 h t _x4 _x2 _x7)
  have h7 : ¬ p 2 6 := fun t => c67 h h6 _x2 t _x11 h1
  have h8 : p 4 6 := Classical.byContradiction (fun t => c2623 h t h7 _x4 h2 _x11 _x7)
  have h9 : ¬ p 1 4 := fun t => c109 h h0 _x2 _x7 t h8
  exact c2165 h h9 h1 h7 h5 _x7 _x4 h4 h3 h8
theorem c2625 (_x11 : p 1 6) (_x2 : p 0 2) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h2 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h3 : p 1 3 := Classical.byContradiction (fun t => c2622 h t _x11 _x2 _x7)
  have h4 : ¬ p 2 3 := fun t => c65 h h1 _x2 t h3 _x11
  have h5 : p 0 4 := Classical.byContradiction (fun t => c2624 h t _x11 _x2 _x7)
  have h6 : ¬ p 2 4 := fun t => c119 h h1 h5 t _x7 _x11
  have h7 : ¬ p 4 6 := fun t => c111 h h5 _x2 _x7 _x11 t
  exact c488 h h6 h4 h2 h0 h7
theorem c2626 (_x4 : p 0 4) (_x8 : p 1 3) (_x2 : p 0 2) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 1 6 := fun t => c2625 h t _x2 _x7
  have h1 : ¬ p 1 5 := fun t => c2618 h t _x7
  have h2 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h3 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h4 : ¬ p 3 4 := fun t => c13 h _x4 _x2 _x7 _x8 t
  have h5 : p 1 4 := Classical.byContradiction (fun t => c2504 h _x8 t h2 h1 _x2 _x4 _x7)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c478 h h0 h1 h3 h4 t)
  exact c109 h h2 _x2 _x7 h5 h6
theorem c2627 (_x20 : p 4 6) (_x8 : p 1 3) (_x2 : p 0 2) (_x7 : p 1 2) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h1 : ¬ p 0 4 := fun t => c2626 h t _x8 _x2 _x7
  have h2 : p 0 3 := Classical.byContradiction (fun t => c2620 h t h1 _x2 _x7)
  have h3 : ¬ p 2 6 := fun t => c69 h h0 h2 _x8 _x7 t
  have h4 : ¬ p 3 6 := fun t => c61 h h0 _x2 _x7 _x8 t
  have h5 : ¬ p 1 5 := fun t => c2618 h t _x7
  have h6 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h7 : ¬ p 1 4 := fun t => c109 h h0 _x2 _x7 t _x20
  exact c2165 h h7 _x8 h3 h6 _x7 h1 h5 h4 _x20
theorem c2628 (_x8 : p 1 3) (_x2 : p 0 2) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 1 6 := fun t => c2625 h t _x2 _x7
  have h1 : ¬ p 1 5 := fun t => c2618 h t _x7
  have h2 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h3 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h4 : ¬ p 3 6 := fun t => c61 h h2 _x2 _x7 _x8 t
  have h5 : ¬ p 0 4 := fun t => c2626 h t _x8 _x2 _x7
  have h6 : p 0 3 := Classical.byContradiction (fun t => c2620 h t h5 _x2 _x7)
  have h7 : ¬ p 4 6 := fun t => c2627 h t _x8 _x2 _x7
  have h8 : p 3 4 := Classical.byContradiction (fun t => c478 h h0 h1 h3 t h7)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c476 h h1 t h7 h4 h3)
  exact c15 h h6 _x2 _x7 h9 h8
theorem c2629 (_x20 : ¬ p 4 6) (_x3 : p 0 3) (_x2 : p 0 2) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 3 := fun t => c2628 h t _x2 _x7
  have h2 : ¬ p 1 6 := fun t => c2625 h t _x2 _x7
  have h3 : ¬ p 1 5 := fun t => c2618 h t _x7
  have h4 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h5 : p 3 4 := Classical.byContradiction (fun t => c478 h h2 h3 h4 t _x20)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c464 h t h1 h4 h0 _x20)
  exact c15 h _x3 _x2 _x7 h6 h5
theorem c2630 (_x3 : p 0 3) (_x2 : p 0 2) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 3 := fun t => c2628 h t _x2 _x7
  have h2 : ¬ p 1 6 := fun t => c2625 h t _x2 _x7
  have h3 : ¬ p 1 5 := fun t => c2618 h t _x7
  have h4 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h5 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h6 : p 4 6 := Classical.byContradiction (fun t => c2629 h t _x3 _x2 _x7)
  have h7 : ¬ p 1 4 := fun t => c109 h h4 _x2 _x7 t h6
  have h8 : p 3 4 := Classical.byContradiction (fun t => c470 h h2 h7 t h5 h0)
  have h9 : ¬ p 2 6 := fun t => c275 h _x3 _x2 t h6 h8
  have h10 : ¬ p 2 3 := fun t => c265 h h4 _x2 t h8 h6
  exact c424 h h3 h1 h10 h9 h0
theorem c2631 (_x20 : p 4 6) (_x2 : p 0 2) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 6 := fun t => c2625 h t _x2 _x7
  have h2 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h3 : ¬ p 0 3 := fun t => c2630 h t _x2 _x7
  have h4 : p 0 1 := Classical.byContradiction (fun t => c204 h h3 t h1 h0 h2)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c2620 h h3 t _x2 _x7)
  have h6 : ¬ p 1 3 := fun t => c2628 h t _x2 _x7
  have h7 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h8 : ¬ p 1 4 := fun t => c109 h h7 _x2 _x7 t _x20
  have h9 : ¬ p 2 6 := fun t => c99 h h5 h4 _x7 t _x20
  have h10 : ¬ p 2 4 := fun t => c97 h h7 h4 _x7 t _x20
  exact c1300 h h8 h6 h2 h0 h9 h10
theorem c2632 (_x2 : p 0 2) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h2 : ¬ p 1 6 := fun t => c2625 h t _x2 _x7
  have h3 : ¬ p 1 3 := fun t => c2628 h t _x2 _x7
  have h4 : ¬ p 0 3 := fun t => c2630 h t _x2 _x7
  have h5 : p 0 5 := Classical.byContradiction (fun t => c208 h t h4 h3 h2 h0)
  have h6 : ¬ p 4 6 := fun t => c2631 h t _x2 _x7
  have h7 : p 1 4 := Classical.byContradiction (fun t => c464 h t h3 h1 h0 h6)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c462 h h2 h3 h1 t h6)
  exact c85 h h5 _x2 _x7 h7 h8
theorem c2633 (_x3 : ¬ p 0 3) (_x20 : ¬ p 4 6) (_x8 : ¬ p 1 3) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h2 : p 1 4 := Classical.byContradiction (fun t => c464 h t _x8 h1 h0 _x20)
  have h3 : ¬ p 0 2 := fun t => c2632 h t _x7
  have h4 : ¬ p 1 5 := fun t => c2618 h t _x7
  have h5 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c828 h _x3 h3 t h0 h4 _x8)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c344 h t _x3 h1 h0 _x20)
  exact c117 h h5 h7 h2 _x7 h6
theorem c2634 (_x11 : ¬ p 1 6) (_x1 : p 0 1) (_x12 : p 2 3) (_x15 : ¬ p 2 6) (_x3 : p 0 3) (_x20 : ¬ p 4 6) (_x8 : ¬ p 1 3) (_x17 : ¬ p 3 5) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c464 h t _x8 _x17 h0 _x20)
  have h2 : p 4 5 := Classical.byContradiction (fun t => c462 h _x11 _x8 _x17 t _x20)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c426 h _x11 _x8 _x17 t _x15)
  exact c537 h _x3 _x1 h1 h2 h3 _x12
theorem c2635 (_x20 : ¬ p 4 6) (_x8 : ¬ p 1 3) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 0 2 := fun t => c2632 h t _x7
  have h2 : ¬ p 1 5 := fun t => c2618 h t _x7
  have h3 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h4 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h5 : p 3 4 := Classical.byContradiction (fun t => c460 h h2 _x8 t _x20 h0)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c464 h t _x8 h4 h0 _x20)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c2633 h t _x20 _x8 _x7)
  have h8 : ¬ p 2 6 := fun t => c725 h h3 h7 h5 h6 _x7 t
  have h9 : p 2 3 := Classical.byContradiction (fun t => c424 h h2 _x8 t h8 h0)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c764 h h1 t _x8 h4 h0 h8)
  have h11 : p 1 6 := Classical.byContradiction (fun t => c2634 h t h10 h9 h8 h7 _x20 _x8 h4)
  exact c71 h h3 h7 h9 _x7 h11
theorem c2636 (_x3 : p 0 3) (_x9 : p 1 4) (_x8 : ¬ p 1 3) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c2635 h t _x8 _x7)
  have h2 : ¬ p 0 2 := fun t => c2632 h t _x7
  have h3 : ¬ p 1 5 := fun t => c2618 h t _x7
  have h4 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h5 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h6 : ¬ p 2 3 := fun t => c717 h h4 _x3 t _x7 _x9 h1
  have h7 : p 2 6 := Classical.byContradiction (fun t => c424 h h3 _x8 h6 t h0)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c42 h t h2 h6 _x8 h3)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c36 h h2 t h3 h5 h6)
  have h10 : ¬ p 3 6 := fun t => c51 h _x3 h9 _x7 h7 t
  have h11 : ¬ p 0 4 := fun t => c117 h h4 t _x9 _x7 h7
  have h12 : ¬ p 3 4 := fun t => c725 h h4 _x3 t _x9 _x7 h7
  have h13 : ¬ p 2 5 := fun t => c977 h h4 h8 t _x7 _x9 h1
  exact c1138 h h11 h2 h13 h0 h10 h12
theorem c2637 (_x9 : p 1 4) (_x8 : ¬ p 1 3) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c2635 h t _x8 _x7)
  have h2 : ¬ p 0 2 := fun t => c2632 h t _x7
  have h3 : ¬ p 1 5 := fun t => c2618 h t _x7
  have h4 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h5 : ¬ p 0 3 := fun t => c2636 h t _x9 _x8 _x7
  have h6 : p 2 6 := Classical.byContradiction (fun t => c828 h h5 h2 t h0 h3 _x8)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c44 h h5 h2 t h3 _x8)
  have h8 : ¬ p 0 4 := fun t => c117 h h4 t _x9 _x7 h6
  have h9 : ¬ p 0 5 := fun t => c977 h h4 t h7 _x7 _x9 h1
  have h10 : p 4 5 := Classical.byContradiction (fun t => c160 h h8 h5 _x8 h3 t)
  have h11 : p 1 6 := Classical.byContradiction (fun t => c208 h h9 h5 _x8 t h0)
  exact c449 h h11 _x9 h10 h7 h6
theorem c2638 (_x3 : ¬ p 0 3) (_x8 : ¬ p 1 3) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 4 := fun t => c2637 h t _x8 _x7
  have h2 : p 4 6 := Classical.byContradiction (fun t => c2635 h t _x8 _x7)
  have h3 : ¬ p 0 2 := fun t => c2632 h t _x7
  have h4 : ¬ p 1 5 := fun t => c2618 h t _x7
  have h5 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h6 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h7 : p 2 6 := Classical.byContradiction (fun t => c828 h _x3 h3 t h0 h4 _x8)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c44 h _x3 h3 t h4 _x8)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c164 h t _x3 h6 h4 h1)
  have h10 : ¬ p 0 1 := fun t => c99 h h9 t _x7 h7 h2
  have h11 : ¬ p 4 5 := fun t => c329 h h5 h9 t h8 h7
  exact c152 h _x3 h10 h1 h11 h6
theorem c2639 (_x4 : p 0 4) (_x15 : p 2 6) (_x8 : ¬ p 1 3) (_x7 : p 1 2) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c2638 h t _x8 _x7)
  have h1 : p 4 6 := Classical.byContradiction (fun t => c2635 h t _x8 _x7)
  have h2 : ¬ p 0 2 := fun t => c2632 h t _x7
  have h3 : ¬ p 1 5 := fun t => c2618 h t _x7
  have h4 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h5 : ¬ p 0 1 := fun t => c99 h _x4 t _x7 _x15 h1
  have h6 : ¬ p 2 3 := fun t => c279 h _x4 h0 t _x15 h1
  exact c36 h h2 h5 h3 h4 h6
theorem c2640 (_x4 : ¬ p 0 4) (_x8 : ¬ p 1 3) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 0 3 := Classical.byContradiction (fun t => c2638 h t _x8 _x7)
  have h2 : ¬ p 1 4 := fun t => c2637 h t _x8 _x7
  have h3 : p 4 6 := Classical.byContradiction (fun t => c2635 h t _x8 _x7)
  have h4 : ¬ p 0 2 := fun t => c2632 h t _x7
  have h5 : ¬ p 1 5 := fun t => c2618 h t _x7
  have h6 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h7 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h8 : p 2 3 := Classical.byContradiction (fun t => c18 h _x4 h4 t _x8 h2)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c166 h t _x4 h2 _x8 h7)
  have h10 : ¬ p 1 6 := fun t => c71 h h6 h1 h8 _x7 t
  have h11 : p 3 4 := Classical.byContradiction (fun t => c470 h h10 h2 t h7 h0)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c92 h _x4 h4 t h5 h2)
  exact c1213 h h6 h9 h12 h8 h11 h3
theorem c2641 (_x8 : ¬ p 1 3) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 5 := fun t => c2618 h t _x7
  have h2 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h3 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h4 : p 4 6 := Classical.byContradiction (fun t => c2635 h t _x8 _x7)
  have h5 : ¬ p 1 4 := fun t => c2637 h t _x8 _x7
  have h6 : p 0 3 := Classical.byContradiction (fun t => c2638 h t _x8 _x7)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c2640 h t _x8 _x7)
  have h8 : ¬ p 2 6 := fun t => c2639 h h7 t _x8 _x7
  have h9 : p 2 3 := Classical.byContradiction (fun t => c424 h h1 _x8 t h8 h0)
  have h10 : p 2 4 := Classical.byContradiction (fun t => c1300 h h5 _x8 h3 h0 h8 t)
  exact c277 h h2 h6 h9 h10 h4
theorem c2642 (_x3 : p 0 3) (_x20 : p 4 6) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c2641 h t _x7)
  have h2 : ¬ p 1 5 := fun t => c2618 h t _x7
  have h3 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h4 : ¬ p 2 6 := fun t => c69 h h3 _x3 h1 _x7 t
  have h5 : ¬ p 1 4 := fun t => c181 h h3 _x3 h1 t _x20
  have h6 : ¬ p 2 4 := fun t => c709 h h3 _x3 h1 _x7 t _x20
  exact c448 h h2 h5 h6 h4 h0
theorem c2643 (_x9 : ¬ p 1 4) (_x20 : p 4 6) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c2641 h t _x7)
  have h2 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h3 : ¬ p 0 2 := fun t => c2632 h t _x7
  have h4 : ¬ p 0 3 := fun t => c2642 h t _x20 _x7
  have h5 : p 2 6 := Classical.byContradiction (fun t => c300 h h4 h3 t h0 h2)
  have h6 : ¬ p 3 4 := fun t => c395 h h1 _x7 h5 _x20 t
  have h7 : ¬ p 1 5 := fun t => c2618 h t _x7
  have h8 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c164 h t h4 h2 h7 _x9)
  have h10 : p 2 4 := Classical.byContradiction (fun t => c576 h h4 h3 t _x9 h7 h2)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c472 h h7 _x9 h6 t h0)
  exact c737 h h8 h9 h10 _x7 h1 h11
theorem c2644 (_x20 : p 4 6) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 1 3 := Classical.byContradiction (fun t => c2641 h t _x7)
  have h2 : ¬ p 0 2 := fun t => c2632 h t _x7
  have h3 : ¬ p 1 5 := fun t => c2618 h t _x7
  have h4 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h5 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h6 : ¬ p 0 3 := fun t => c2642 h t _x20 _x7
  have h7 : p 2 6 := Classical.byContradiction (fun t => c300 h h6 h2 t h0 h5)
  have h8 : ¬ p 3 4 := fun t => c395 h h1 _x7 h7 _x20 t
  have h9 : p 1 4 := Classical.byContradiction (fun t => c2643 h t _x20 _x7)
  have h10 : ¬ p 2 3 := fun t => c399 h h9 h1 t h7 _x20
  have h11 : ¬ p 0 4 := fun t => c117 h h4 t h9 _x7 h7
  have h12 : p 0 1 := Classical.byContradiction (fun t => c36 h h2 t h3 h5 h10)
  have h13 : p 4 5 := Classical.byContradiction (fun t => c244 h h11 h2 h10 h5 t)
  have h14 : p 2 5 := Classical.byContradiction (fun t => c250 h h11 h2 t h5 h8)
  exact c869 h h4 h12 _x7 h14 h13 _x20
theorem c2645 (_x3 : ¬ p 0 3) (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 4 6 := fun t => c2644 h t _x7
  have h2 : p 1 3 := Classical.byContradiction (fun t => c2641 h t _x7)
  have h3 : ¬ p 0 2 := fun t => c2632 h t _x7
  have h4 : ¬ p 1 5 := fun t => c2618 h t _x7
  have h5 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h6 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h7 : p 0 4 := Classical.byContradiction (fun t => c344 h t _x3 h6 h0 h1)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c300 h _x3 h3 t h0 h6)
  have h9 : p 2 4 := Classical.byContradiction (fun t => c1128 h _x3 h3 t h1 h0 h6)
  have h10 : ¬ p 1 4 := fun t => c117 h h5 h7 t _x7 h8
  have h11 : ¬ p 3 6 := fun t => c737 h h5 h7 h9 _x7 h2 t
  exact c476 h h4 h10 h1 h11 h6
theorem c2646 (_x9 : ¬ p 1 4) (_x7 : p 1 2) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c2641 h t _x7)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c2645 h t _x7)
  have h3 : ¬ p 2 6 := fun t => c69 h h1 h2 h0 _x7 t
  have h4 : ¬ p 4 6 := fun t => c2644 h t _x7
  have h5 : ¬ p 0 2 := fun t => c2632 h t _x7
  have h6 : ¬ p 1 5 := fun t => c2618 h t _x7
  have h7 : p 0 5 := Classical.byContradiction (fun t => c946 h t h5 h3 h4 _x9 h6)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c452 h h6 _x9 h4 h3 t)
  exact c45 h h7 h2 h0 _x7 h8
theorem c2647 (_x5 : ¬ p 0 5) (_x7 : p 1 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c2646 h t _x7)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c2641 h t _x7)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c2645 h t _x7)
  have h4 : ¬ p 2 6 := fun t => c69 h h2 h3 h1 _x7 t
  have h5 : ¬ p 4 6 := fun t => c2644 h t _x7
  have h6 : ¬ p 0 2 := fun t => c2632 h t _x7
  have h7 : ¬ p 1 5 := fun t => c2618 h t _x7
  have h8 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h9 : p 3 4 := Classical.byContradiction (fun t => c1146 h _x5 h6 h4 h5 t h8)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c140 h _x5 h6 h4 t h7)
  exact c185 h h2 h3 h9 h0 h10
theorem c2648 (_x7 : p 1 2) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 3 5 := fun t => c2561 h t _x7
  have h2 : p 0 6 := Classical.byContradiction (fun t => c2592 h t _x7)
  have h3 : ¬ p 0 2 := fun t => c2632 h t _x7
  have h4 : p 1 3 := Classical.byContradiction (fun t => c2641 h t _x7)
  have h5 : ¬ p 4 6 := fun t => c2644 h t _x7
  have h6 : p 0 3 := Classical.byContradiction (fun t => c2645 h t _x7)
  have h7 : ¬ p 2 6 := fun t => c69 h h2 h6 h4 _x7 t
  have h8 : p 1 4 := Classical.byContradiction (fun t => c2646 h t _x7)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c2647 h t _x7)
  have h10 : ¬ p 2 5 := fun t => c45 h h9 h6 h4 _x7 t
  have h11 : ¬ p 4 5 := fun t => c157 h h9 h6 h4 h8 t
  have h12 : p 0 4 := Classical.byContradiction (fun t => c320 h t h3 h10 h0 h5)
  have h13 : p 2 3 := Classical.byContradiction (fun t => c486 h h7 t h1 h11 h5)
  exact c23 h h12 h6 h13 _x7 h8
theorem c2649 (_x9 : p 1 4) (_x10 : ¬ p 1 5) (_x3 : p 0 3) (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : p 2 4 := Classical.byContradiction (fun t => c436 h _x10 h1 t _x20 h0)
  have h3 : ¬ p 0 2 := fun t => c19 h _x3 t h2 _x9 _x8
  have h4 : p 0 6 := Classical.byContradiction (fun t => c134 h t h3 h1 _x10 h0)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c920 h t h3 h1 _x10 h0 _x20)
  have h6 : ¬ p 2 6 := fun t => c713 h h4 _x3 _x8 _x9 h2 t
  have h7 : ¬ p 3 6 := fun t => c189 h h4 h5 _x9 _x8 t
  have h8 : p 0 1 := Classical.byContradiction (fun t => c128 h h3 t _x10 h0 h6)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c442 h _x10 h1 h6 _x20 t)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c418 h _x10 h1 h6 h7 t)
  exact c151 h _x3 h8 _x9 h9 h10
theorem c2650 (_x2 : ¬ p 0 2) (_x10 : ¬ p 1 5) (_x3 : p 0 3) (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : ¬ p 1 4 := fun t => c2649 h t _x10 _x3 _x20 _x8
  have h3 : p 2 5 := Classical.byContradiction (fun t => c440 h h2 h0 t h1 _x20)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c436 h _x10 h0 t _x20 h1)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c916 h t _x2 h0 h2 _x20 h1)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c920 h t _x2 h0 _x10 h1 _x20)
  have h7 : ¬ p 3 4 := fun t => c257 h h5 _x3 t h4 h3
  have h8 : ¬ p 3 5 := fun t => c259 h h6 _x3 t h3 h4
  have h9 : p 1 6 := Classical.byContradiction (fun t => c478 h t _x10 h8 h7 _x20)
  have h10 : p 2 6 := Classical.byContradiction (fun t => c1270 h h2 h0 t h1 h8 h7)
  exact c715 h h6 _x3 _x8 h9 h10 h4
theorem c2651 (_x18 : p 3 6) (_x15 : p 2 6) (_x10 : ¬ p 1 5) (_x3 : p 0 3) (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : p 0 2 := Classical.byContradiction (fun t => c2650 h t _x10 _x3 _x20 _x8)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c436 h _x10 h0 t _x20 h1)
  have h4 : ¬ p 0 1 := fun t => c55 h h2 t _x8 _x18 _x15
  have h5 : ¬ p 0 4 := fun t => c283 h t _x3 _x18 _x15 h3
  exact c224 h h5 h4 _x10 h1 _x20
theorem c2652 (_x18 : ¬ p 3 6) (_x10 : ¬ p 1 5) (_x3 : p 0 3) (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : p 0 2 := Classical.byContradiction (fun t => c2650 h t _x10 _x3 _x20 _x8)
  have h3 : ¬ p 1 4 := fun t => c2649 h t _x10 _x3 _x20 _x8
  have h4 : p 2 5 := Classical.byContradiction (fun t => c440 h h3 h0 t h1 _x20)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c436 h _x10 h0 t _x20 h1)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c472 h _x10 h3 t _x18 h1)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c476 h _x10 h3 _x20 _x18 t)
  have h8 : ¬ p 0 1 := fun t => c7 h h2 t _x8 h6 h5
  have h9 : ¬ p 0 4 := fun t => c259 h t _x3 h7 h4 h5
  exact c224 h h9 h8 _x10 h1 _x20
theorem c2653 (_x10 : ¬ p 1 5) (_x3 : p 0 3) (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : p 2 4 := Classical.byContradiction (fun t => c436 h _x10 h1 t _x20 h0)
  have h3 : ¬ p 1 4 := fun t => c2649 h t _x10 _x3 _x20 _x8
  have h4 : p 2 5 := Classical.byContradiction (fun t => c440 h h3 h1 t h0 _x20)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c2650 h t _x10 _x3 _x20 _x8)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c2652 h t _x10 _x3 _x20 _x8)
  have h7 : ¬ p 2 6 := fun t => c2651 h h6 t _x10 _x3 _x20 _x8
  have h8 : p 4 5 := Classical.byContradiction (fun t => c442 h _x10 h1 h7 _x20 t)
  have h9 : ¬ p 3 4 := fun t => c251 h _x3 h5 h4 h8 t
  have h10 : ¬ p 3 5 := fun t => c247 h _x3 h5 h2 h8 t
  exact c1266 h _x10 h1 h7 _x20 h9 h10
theorem c2654 (_x9 : ¬ p 1 4) (_x3 : p 0 3) (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : p 1 5 := Classical.byContradiction (fun t => c2653 h t _x3 _x20 _x8)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c440 h _x9 h1 t h0 _x20)
  have h4 : ¬ p 0 2 := fun t => c43 h _x3 t h3 h2 _x8
  have h5 : p 0 5 := Classical.byContradiction (fun t => c916 h t h4 h1 _x9 _x20 h0)
  have h6 : p 0 6 := Classical.byContradiction (fun t => c110 h t h4 h1 _x9 _x20)
  have h7 : ¬ p 3 6 := fun t => c213 h h6 h5 h2 _x8 t
  have h8 : ¬ p 2 6 := fun t => c833 h h6 _x3 _x8 h2 h3 t
  have h9 : p 2 3 := Classical.byContradiction (fun t => c388 h _x9 h1 t h7 _x20)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c104 h h4 t _x9 _x20 h8)
  exact c33 h _x3 h10 h2 h3 h9
theorem c2655 (_x12 : ¬ p 2 3) (_x14 : p 2 5) (_x18 : ¬ p 3 6) (_x2 : ¬ p 0 2) (_x3 : p 0 3) (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c2654 h t _x3 _x20 _x8)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c2653 h t _x3 _x20 _x8)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c268 h t _x2 _x12 _x18 _x20)
  have h4 : ¬ p 2 4 := fun t => c595 h h3 _x3 _x8 h2 _x14 t
  have h5 : ¬ p 3 5 := fun t => c163 h h3 _x3 t h2 h1
  exact c488 h h4 _x12 h5 h0 _x20
theorem c2656 (_x14 : p 2 5) (_x18 : ¬ p 3 6) (_x15 : ¬ p 2 6) (_x2 : ¬ p 0 2) (_x3 : p 0 3) (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c2654 h t _x3 _x20 _x8)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c2653 h t _x3 _x20 _x8)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2655 h t _x14 _x18 _x2 _x3 _x20 _x8)
  have h4 : ¬ p 0 1 := fun t => c33 h _x3 t h2 _x14 h3
  have h5 : ¬ p 0 4 := fun t => c603 h t _x3 h3 _x14 h2 h1
  exact c100 h h5 h4 h0 _x15 _x20
theorem c2657 (_x18 : ¬ p 3 6) (_x15 : ¬ p 2 6) (_x2 : ¬ p 0 2) (_x3 : p 0 3) (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c2654 h t _x3 _x20 _x8)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c2653 h t _x3 _x20 _x8)
  have h3 : ¬ p 2 5 := fun t => c2656 h t _x18 _x15 _x2 _x3 _x20 _x8
  have h4 : p 0 4 := Classical.byContradiction (fun t => c320 h t _x2 h3 h0 _x20)
  have h5 : ¬ p 4 5 := fun t => c159 h h4 _x3 _x8 h2 t
  have h6 : ¬ p 3 5 := fun t => c163 h h4 _x3 t h2 h1
  have h7 : p 2 3 := Classical.byContradiction (fun t => c490 h h3 t _x18 _x20 h5)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c322 h t _x2 _x15 _x20 h5)
  have h9 : p 2 4 := Classical.byContradiction (fun t => c498 h _x15 t h5 h6 _x18)
  exact c619 h h8 h4 h9 h7 _x8 h2
theorem c2658 (_x14 : ¬ p 2 5) (_x18 : p 3 6) (_x2 : ¬ p 0 2) (_x3 : p 0 3) (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : p 1 4 := Classical.byContradiction (fun t => c2654 h t _x3 _x20 _x8)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c2653 h t _x3 _x20 _x8)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c320 h t _x2 _x14 h0 _x20)
  have h5 : ¬ p 4 5 := fun t => c159 h h4 _x3 _x8 h3 t
  have h6 : ¬ p 1 6 := fun t => c187 h h4 _x3 _x18 t h2
  exact c438 h h6 h1 _x14 h5 _x20
theorem c2659 (_x4 : p 0 4) (_x14 : p 2 5) (_x18 : p 3 6) (_x2 : ¬ p 0 2) (_x9 : p 1 4) (_x10 : p 1 5) (_x3 : p 0 3) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 2 4 := fun t => c595 h _x4 _x3 _x8 _x10 _x14 t
  have h2 : ¬ p 4 5 := fun t => c159 h _x4 _x3 _x8 _x10 t
  have h3 : ¬ p 0 6 := fun t => c189 h t _x4 _x9 _x8 _x18
  exact c314 h h3 _x2 h1 h2 h0
theorem c2660 (_x15 : ¬ p 2 6) (_x2 : ¬ p 0 2) (_x3 : p 0 3) (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : p 1 4 := Classical.byContradiction (fun t => c2654 h t _x3 _x20 _x8)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c2653 h t _x3 _x20 _x8)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c2657 h t _x15 _x2 _x3 _x20 _x8)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c2658 h t h4 _x2 _x3 _x20 _x8)
  have h6 : ¬ p 0 4 := fun t => c2659 h t h5 h4 _x2 h2 h3 _x3 _x8
  have h7 : p 0 1 := Classical.byContradiction (fun t => c100 h h6 t h0 _x15 _x20)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c112 h h6 _x2 h0 t _x20)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c324 h h6 _x2 _x15 h1 t)
  have h10 : ¬ p 2 3 := fun t => c33 h _x3 h7 h3 h5 t
  have h11 : ¬ p 3 5 := fun t => c473 h h8 h2 h9 t h4
  have h12 : ¬ p 0 5 := fun t => c211 h t _x3 h4 h8 h3
  exact c1210 h h12 h6 _x20 _x15 h10 h11
theorem c2661 (_x18 : p 3 6) (_x2 : ¬ p 0 2) (_x3 : p 0 3) (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c2660 h t _x2 _x3 _x20 _x8)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2653 h t _x3 _x20 _x8)
  have h2 : ¬ p 2 5 := fun t => c427 h h1 _x8 _x18 h0 t
  exact c2658 h h2 _x18 _x2 _x3 _x20 _x8
theorem c2662 (_x14 : ¬ p 2 5) (_x2 : ¬ p 0 2) (_x3 : p 0 3) (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 3 6 := fun t => c2661 h t _x2 _x3 _x20 _x8
  have h2 : p 2 6 := Classical.byContradiction (fun t => c2660 h t _x2 _x3 _x20 _x8)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c2654 h t _x3 _x20 _x8)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c2653 h t _x3 _x20 _x8)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c320 h t _x2 _x14 h0 _x20)
  have h6 : ¬ p 4 5 := fun t => c159 h h5 _x3 _x8 h4 t
  have h7 : p 2 3 := Classical.byContradiction (fun t => c490 h _x14 t h1 _x20 h6)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c318 h t _x2 _x14 h6 _x20)
  exact c735 h h8 h5 h3 _x8 h7 h2
theorem c2663 (_x2 : ¬ p 0 2) (_x3 : p 0 3) (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c2654 h t _x3 _x20 _x8)
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2653 h t _x3 _x20 _x8)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c2660 h t _x2 _x3 _x20 _x8)
  have h3 : ¬ p 3 6 := fun t => c2661 h t _x2 _x3 _x20 _x8
  have h4 : p 2 5 := Classical.byContradiction (fun t => c2662 h t _x2 _x3 _x20 _x8)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c2655 h t h4 h3 _x2 _x3 _x20 _x8)
  have h6 : ¬ p 0 6 := fun t => c833 h t _x3 _x8 h1 h4 h2
  have h7 : ¬ p 3 4 := fun t => c383 h h1 h0 t h5 h4
  have h8 : ¬ p 4 5 := fun t => c375 h h0 _x8 h5 h4 t
  have h9 : p 2 4 := Classical.byContradiction (fun t => c270 h h6 _x2 t h7 h3)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c360 h h6 t h8 h7 h3)
  exact c593 h h10 _x3 _x8 h0 h9 h4
theorem c2664 (_x18 : ¬ p 3 6) (_x14 : ¬ p 2 5) (_x13 : ¬ p 2 4) (_x9 : p 1 4) (_x10 : p 1 5) (_x3 : p 0 3) (_x20 : ¬ p 4 6) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : p 3 4 := Classical.byContradiction (fun t => c496 h _x14 _x13 t _x18 h0)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c500 h _x14 _x13 _x20 _x18 t)
  have h4 : ¬ p 0 5 := fun t => c161 h t _x3 h2 _x9 _x10
  have h5 : ¬ p 0 4 := fun t => c163 h t _x3 h3 _x10 _x9
  have h6 : p 0 6 := Classical.byContradiction (fun t => c334 h t h4 _x14 _x13 _x20)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c328 h h4 h5 _x13 t h0)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c868 h h4 t h1 _x13 _x20 h0)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c1212 h h4 h5 _x20 _x18 t _x14)
  exact c773 h h6 h8 _x10 h3 h9 h7
theorem c2665 (_x15 : p 2 6) (_x3 : p 0 3) (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c2653 h t _x3 _x20 _x8)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c2654 h t _x3 _x20 _x8)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c2663 h t _x3 _x20 _x8)
  have h3 : ¬ p 2 4 := fun t => c19 h _x3 h2 t h1 _x8
  have h4 : ¬ p 2 5 := fun t => c43 h _x3 h2 t h0 _x8
  have h5 : p 3 6 := Classical.byContradiction (fun t => c2664 h t h4 h3 h1 h0 _x3 _x20)
  have h6 : ¬ p 1 6 := fun t => c67 h _x3 h2 _x15 t _x8
  have h7 : ¬ p 0 5 := fun t => c825 h t h2 _x15 h5 _x8 h0
  have h8 : ¬ p 0 1 := fun t => c55 h h2 t _x8 h5 _x15
  exact c906 h h7 h8 h6 _x20 h3 h4
theorem c2666 (_x5 : ¬ p 0 5) (_x3 : p 0 3) (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 2 6 := fun t => c2665 h t _x3 _x20 _x8
  have h2 : p 1 5 := Classical.byContradiction (fun t => c2653 h t _x3 _x20 _x8)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c2654 h t _x3 _x20 _x8)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c2663 h t _x3 _x20 _x8)
  have h5 : ¬ p 2 4 := fun t => c19 h _x3 h4 t h3 _x8
  have h6 : ¬ p 2 5 := fun t => c43 h _x3 h4 t h2 _x8
  have h7 : p 3 6 := Classical.byContradiction (fun t => c2664 h t h6 h5 h3 h2 _x3 _x20)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c334 h t _x5 h6 h5 _x20)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c328 h _x5 t h5 h1 h0)
  exact c189 h h8 h9 h3 _x8 h7
theorem c2667 (_x3 : p 0 3) (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2653 h t _x3 _x20 _x8)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c2654 h t _x3 _x20 _x8)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c2663 h t _x3 _x20 _x8)
  have h4 : ¬ p 2 4 := fun t => c19 h _x3 h3 t h2 _x8
  have h5 : ¬ p 2 5 := fun t => c43 h _x3 h3 t h1 _x8
  have h6 : p 3 6 := Classical.byContradiction (fun t => c2664 h t h5 h4 h2 h1 _x3 _x20)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c2666 h t _x3 _x20 _x8)
  have h8 : ¬ p 4 5 := fun t => c157 h h7 _x3 _x8 h2 t
  have h9 : ¬ p 1 6 := fun t => c211 h h7 _x3 h6 t h1
  exact c438 h h9 h0 h5 h8 _x20
theorem c2668 (_x13 : ¬ p 2 4) (_x5 : p 0 5) (_x14 : ¬ p 2 5) (_x18 : p 3 6) (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : p 1 4 := Classical.byContradiction (fun t => c440 h t h0 _x14 h1 _x20)
  have h3 : ¬ p 0 3 := fun t => c2667 h t _x20 _x8
  have h4 : p 1 5 := Classical.byContradiction (fun t => c436 h t h0 _x13 _x20 h1)
  have h5 : ¬ p 0 6 := fun t => c213 h t _x5 h4 _x8 _x18
  have h6 : p 3 5 := Classical.byContradiction (fun t => c1174 h h5 h3 t _x14 _x13 _x20)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c326 h h5 t _x13 _x14 h1)
  exact c165 h _x5 h7 h2 _x8 h6
theorem c2669 (_x10 : p 1 5) (_x5 : p 0 5) (_x14 : ¬ p 2 5) (_x18 : p 3 6) (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : p 1 4 := Classical.byContradiction (fun t => c440 h t h0 _x14 h1 _x20)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c2668 h t _x5 _x14 _x18 _x20 _x8)
  have h4 : ¬ p 2 6 := fun t => c403 h h2 _x8 _x18 t h3
  have h5 : ¬ p 0 3 := fun t => c2667 h t _x20 _x8
  have h6 : ¬ p 0 6 := fun t => c213 h t _x5 _x10 _x8 _x18
  have h7 : ¬ p 0 2 := fun t => c89 h _x5 t h3 h2 _x10
  have h8 : p 3 5 := Classical.byContradiction (fun t => c306 h h6 h5 t _x14 h4)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c320 h t h7 _x14 h1 _x20)
  exact c165 h _x5 h9 h2 _x8 h8
theorem c2670 (_x5 : p 0 5) (_x14 : ¬ p 2 5) (_x18 : p 3 6) (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : p 1 4 := Classical.byContradiction (fun t => c440 h t h1 _x14 h0 _x20)
  have h3 : ¬ p 0 3 := fun t => c2667 h t _x20 _x8
  have h4 : p 2 4 := Classical.byContradiction (fun t => c2668 h t _x5 _x14 _x18 _x20 _x8)
  have h5 : ¬ p 2 6 := fun t => c403 h h2 _x8 _x18 t h4
  have h6 : ¬ p 1 5 := fun t => c2669 h t _x5 _x14 _x18 _x20 _x8
  have h7 : p 4 5 := Classical.byContradiction (fun t => c442 h h6 h1 h5 _x20 t)
  have h8 : ¬ p 0 6 := fun t => c1101 h t _x5 h7 h2 _x8 _x18
  have h9 : p 3 5 := Classical.byContradiction (fun t => c846 h h8 h3 t h6 h1 h5)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c134 h h8 t h1 h6 h0)
  exact c573 h _x5 h10 h4 h2 _x8 h9
theorem c2671 (_x13 : p 2 4) (_x14 : ¬ p 2 5) (_x18 : p 3 6) (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : ¬ p 0 5 := fun t => c2670 h t _x14 _x18 _x20 _x8
  have h3 : p 1 4 := Classical.byContradiction (fun t => c440 h t h1 _x14 h0 _x20)
  have h4 : ¬ p 0 3 := fun t => c2667 h t _x20 _x8
  have h5 : ¬ p 2 6 := fun t => c403 h h3 _x8 _x18 t _x13
  have h6 : p 2 3 := Classical.byContradiction (fun t => c304 h h2 h4 t h5 h0)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c124 h h2 t h1 h5 h0)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c332 h h2 t _x20 h5 _x14)
  exact c5 h h8 h7 _x8 h6 _x13
theorem c2672 (_x14 : ¬ p 2 5) (_x18 : p 3 6) (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : ¬ p 0 3 := fun t => c2667 h t _x20 _x8
  have h3 : p 1 4 := Classical.byContradiction (fun t => c440 h t h1 _x14 h0 _x20)
  have h4 : ¬ p 0 5 := fun t => c2670 h t _x14 _x18 _x20 _x8
  have h5 : p 3 4 := Classical.byContradiction (fun t => c340 h h4 h2 t _x20 h0)
  have h6 : ¬ p 2 4 := fun t => c2671 h t _x14 _x18 _x20 _x8
  have h7 : p 0 2 := Classical.byContradiction (fun t => c316 h h4 t h6 _x20 h0)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c1156 h h4 h2 t h6 _x20 h0)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c868 h h4 t h1 h6 _x20 h0)
  exact c11 h h7 h9 h3 h5 h8
theorem c2673 (_x13 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x18 : p 3 6) (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : ¬ p 0 3 := fun t => c2667 h t _x20 _x8
  have h3 : p 3 4 := Classical.byContradiction (fun t => c340 h _x5 h2 t _x20 h0)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c2672 h t _x18 _x20 _x8)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c316 h _x5 t _x13 _x20 h0)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c1156 h _x5 h2 t _x13 _x20 h0)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c436 h t h1 _x13 _x20 h0)
  have h8 : ¬ p 0 6 := fun t => c813 h t h5 h4 h7 _x8 _x18
  have h9 : ¬ p 0 4 := fun t => c581 h t h5 h4 h7 _x8 h3
  have h10 : ¬ p 2 6 := fun t => c427 h h7 _x8 _x18 t h4
  have h11 : ¬ p 1 4 := fun t => c383 h h7 t h3 h6 h4
  exact c118 h h8 h9 h11 h1 h10
theorem c2674 (_x9 : ¬ p 1 4) (_x10 : ¬ p 1 5) (_x13 : p 2 4) (_x16 : p 3 4) (_x5 : ¬ p 0 5) (_x18 : p 3 6) (_x20 : ¬ p 4 6) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : p 0 6 := Classical.byContradiction (fun t => c238 h t _x5 _x10 _x9 _x20)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c916 h _x5 t h1 _x9 _x20 h0)
  exact c269 h h2 h3 _x13 _x16 _x18
theorem c2675 (_x5 : ¬ p 0 5) (_x18 : p 3 6) (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2672 h t _x18 _x20 _x8)
  have h3 : ¬ p 0 3 := fun t => c2667 h t _x20 _x8
  have h4 : p 3 4 := Classical.byContradiction (fun t => c340 h _x5 h3 t _x20 h0)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c2673 h t _x5 _x18 _x20 _x8)
  have h6 : ¬ p 1 5 := fun t => c377 h t _x8 h4 h5 h2
  have h7 : p 2 3 := Classical.byContradiction (fun t => c48 h _x5 h3 t h1 h6)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c2674 h t h6 h5 h4 _x5 _x18 _x20)
  have h9 : ¬ p 4 5 := fun t => c375 h h8 _x8 h7 h2 t
  have h10 : ¬ p 2 6 := fun t => c403 h h8 _x8 _x18 t h5
  exact c442 h h6 h1 h10 _x20 h9
theorem c2676 (_x9 : p 1 4) (_x13 : p 2 4) (_x5 : p 0 5) (_x14 : p 2 5) (_x18 : p 3 6) (_x3 : ¬ p 0 3) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : ¬ p 3 5 := fun t => c379 h _x9 _x8 t _x14 _x13
  have h3 : ¬ p 2 6 := fun t => c403 h _x9 _x8 _x18 t _x13
  have h4 : ¬ p 0 1 := fun t => c77 h _x5 t _x9 _x13 _x14
  exact c756 h _x3 h4 h1 h3 h0 h2
theorem c2677 (_x1 : ¬ p 0 1) (_x15 : ¬ p 2 6) (_x9 : ¬ p 1 4) (_x13 : p 2 4) (_x5 : p 0 5) (_x3 : ¬ p 0 3) (_x20 : ¬ p 4 6) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : p 3 5 := Classical.byContradiction (fun t => c756 h _x3 _x1 h1 _x15 h0 t)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c658 h _x3 _x1 _x9 _x20 _x15 t)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c100 h t _x1 h1 _x15 _x20)
  exact c261 h _x5 h4 _x13 h3 h2
theorem c2678 (_x15 : ¬ p 2 6) (_x13 : p 2 4) (_x18 : p 3 6) (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : ¬ p 0 3 := fun t => c2667 h t _x20 _x8
  have h3 : p 2 5 := Classical.byContradiction (fun t => c2672 h t _x18 _x20 _x8)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c2675 h t _x18 _x20 _x8)
  have h5 : ¬ p 1 4 := fun t => c2676 h t _x13 h4 h3 _x18 h2 _x8
  have h6 : p 0 1 := Classical.byContradiction (fun t => c2677 h t _x15 h5 _x13 h4 h2 _x20)
  have h7 : ¬ p 2 3 := fun t => c29 h h4 h6 _x8 t h3
  have h8 : ¬ p 3 4 := fun t => c521 h h4 h6 _x8 t _x13 h3
  have h9 : p 0 6 := Classical.byContradiction (fun t => c718 h t h2 h7 h0 h5 _x20)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c1232 h h5 h0 h7 t h1 _x20)
  have h11 : p 0 2 := Classical.byContradiction (fun t => c276 h h2 t _x15 _x20 h8)
  exact c293 h h9 h11 h3 h10 _x18
theorem c2679 (_x13 : p 2 4) (_x18 : p 3 6) (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 0 5 := Classical.byContradiction (fun t => c2675 h t _x18 _x20 _x8)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c2672 h t _x18 _x20 _x8)
  have h3 : ¬ p 0 3 := fun t => c2667 h t _x20 _x8
  have h4 : ¬ p 1 4 := fun t => c2676 h t _x13 h1 h2 _x18 h3 _x8
  have h5 : p 2 6 := Classical.byContradiction (fun t => c2678 h t _x13 _x18 _x20 _x8)
  have h6 : ¬ p 0 1 := fun t => c765 h h1 t _x8 _x18 h5 h2
  have h7 : ¬ p 1 5 := fun t => c427 h t _x8 _x18 h5 h2
  have h8 : p 3 5 := Classical.byContradiction (fun t => c1008 h h3 h6 h4 _x20 h0 t)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c224 h t h6 h7 h0 _x20)
  exact c1195 h h1 h9 _x13 h5 _x18 h8
theorem c2680 (_x18 : p 3 6) (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : ¬ p 0 3 := fun t => c2667 h t _x20 _x8
  have h3 : p 2 5 := Classical.byContradiction (fun t => c2672 h t _x18 _x20 _x8)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c2675 h t _x18 _x20 _x8)
  have h5 : ¬ p 2 4 := fun t => c2679 h t _x18 _x20 _x8
  have h6 : p 1 5 := Classical.byContradiction (fun t => c436 h t h1 h5 _x20 h0)
  have h7 : ¬ p 0 6 := fun t => c213 h t h4 h6 _x8 _x18
  have h8 : p 2 3 := Classical.byContradiction (fun t => c278 h h7 h2 t h5 _x20)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c98 h h7 t h1 h5 _x20)
  exact c29 h h4 h9 _x8 h8 h3
theorem c2681 (_x13 : ¬ p 2 4) (_x5 : p 0 5) (_x14 : p 2 5) (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : ¬ p 3 6 := fun t => c2680 h t _x20 _x8
  have h3 : ¬ p 0 3 := fun t => c2667 h t _x20 _x8
  have h4 : p 0 2 := Classical.byContradiction (fun t => c272 h h3 t _x13 _x20 h2)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c436 h t h0 _x13 _x20 h1)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c632 h h3 t h0 _x13 _x20 h2)
  have h7 : ¬ p 2 3 := fun t => c41 h _x5 h4 t _x8 h5
  have h8 : ¬ p 3 5 := fun t => c31 h h4 h6 _x8 t _x14
  exact c488 h _x13 h7 h8 h1 _x20
theorem c2682 (_x1 : p 0 1) (_x5 : p 0 5) (_x14 : p 2 5) (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : p 2 4 := Classical.byContradiction (fun t => c2681 h t _x5 _x14 _x20 _x8)
  have h2 : ¬ p 3 6 := fun t => c2680 h t _x20 _x8
  have h3 : ¬ p 2 3 := fun t => c29 h _x5 _x1 _x8 t _x14
  have h4 : ¬ p 1 4 := fun t => c77 h _x5 _x1 t h1 _x14
  exact c388 h h4 h0 h3 h2 _x20
theorem c2683 (_x5 : p 0 5) (_x14 : p 2 5) (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : ¬ p 3 6 := fun t => c2680 h t _x20 _x8
  have h3 : ¬ p 0 3 := fun t => c2667 h t _x20 _x8
  have h4 : p 2 4 := Classical.byContradiction (fun t => c2681 h t _x5 _x14 _x20 _x8)
  have h5 : ¬ p 0 1 := fun t => c2682 h t _x5 _x14 _x20 _x8
  have h6 : p 1 5 := Classical.byContradiction (fun t => c200 h h3 h5 t h1 h2)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c176 h h3 h5 t _x20 h2)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c52 h h3 h5 h0 t h2)
  have h9 : ¬ p 0 2 := fun t => c89 h _x5 t h4 h7 h6
  have h10 : ¬ p 3 4 := fun t => c377 h h6 _x8 t h4 _x14
  have h11 : ¬ p 3 5 := fun t => c379 h h7 _x8 t _x14 h4
  have h12 : ¬ p 0 6 := fun t => c975 h t _x5 h6 h7 h4 h8
  have h13 : p 1 6 := Classical.byContradiction (fun t => c804 h h3 h9 h0 t h1 h11)
  have h14 : p 4 5 := Classical.byContradiction (fun t => c338 h h12 h3 h10 t h1)
  exact c449 h h13 h7 h14 _x14 h8
theorem c2684 (_x10 : ¬ p 1 5) (_x14 : p 2 5) (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : ¬ p 0 3 := fun t => c2667 h t _x20 _x8
  have h3 : ¬ p 3 6 := fun t => c2680 h t _x20 _x8
  have h4 : ¬ p 0 5 := fun t => c2683 h t _x14 _x20 _x8
  have h5 : p 4 5 := Classical.byContradiction (fun t => c346 h h4 h2 h3 _x20 t)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c340 h h4 h2 t _x20 h0)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c852 h h4 h2 h3 t h1 _x10)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c212 h h4 h2 h3 t _x10)
  exact c1289 h h8 _x8 h6 h5 _x14 h7
theorem c2685 (_x14 : p 2 5) (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : ¬ p 3 6 := fun t => c2680 h t _x20 _x8
  have h3 : ¬ p 0 3 := fun t => c2667 h t _x20 _x8
  have h4 : ¬ p 0 5 := fun t => c2683 h t _x14 _x20 _x8
  have h5 : p 3 4 := Classical.byContradiction (fun t => c340 h h4 h3 t _x20 h0)
  have h6 : p 4 5 := Classical.byContradiction (fun t => c346 h h4 h3 h2 _x20 t)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c2684 h t _x14 _x20 _x8)
  have h8 : ¬ p 2 4 := fun t => c377 h h7 _x8 h5 t _x14
  have h9 : p 0 2 := Classical.byContradiction (fun t => c316 h h4 t h8 _x20 h0)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c632 h h3 t h1 h8 _x20 h2)
  exact c523 h h9 h10 _x8 h5 h6 _x14
theorem c2686 (_x5 : ¬ p 0 5) (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : ¬ p 2 5 := fun t => c2685 h t _x20 _x8
  have h3 : ¬ p 3 6 := fun t => c2680 h t _x20 _x8
  have h4 : ¬ p 0 3 := fun t => c2667 h t _x20 _x8
  have h5 : p 1 6 := Classical.byContradiction (fun t => c850 h _x5 h4 h3 t h0 h2)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c340 h _x5 h4 t _x20 h1)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c308 h _x5 h4 h3 t h2)
  have h8 : p 2 4 := Classical.byContradiction (fun t => c1186 h _x5 h4 h3 _x20 t h2)
  exact c401 h h5 _x8 h6 h8 h7
theorem c2687 (_x13 : p 2 4) (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : p 0 5 := Classical.byContradiction (fun t => c2686 h t _x20 _x8)
  have h3 : ¬ p 2 5 := fun t => c2685 h t _x20 _x8
  have h4 : p 1 4 := Classical.byContradiction (fun t => c440 h t h0 h3 h1 _x20)
  have h5 : ¬ p 3 6 := fun t => c2680 h t _x20 _x8
  have h6 : ¬ p 0 3 := fun t => c2667 h t _x20 _x8
  have h7 : p 0 2 := Classical.byContradiction (fun t => c296 h h6 t h3 h1 h5)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c752 h h6 t h0 h3 h1 h5)
  have h9 : ¬ p 1 5 := fun t => c89 h h2 h7 _x13 h4 t
  have h10 : ¬ p 3 5 := fun t => c573 h h2 h7 _x13 h4 _x8 t
  have h11 : p 2 3 := Classical.byContradiction (fun t => c412 h h9 h0 t h5 h1)
  have h12 : p 0 4 := Classical.byContradiction (fun t => c344 h t h6 h10 h1 _x20)
  exact c5 h h12 h8 _x8 h11 _x13
theorem c2688 (_x20 : ¬ p 4 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : ¬ p 0 3 := fun t => c2667 h t _x20 _x8
  have h3 : ¬ p 3 6 := fun t => c2680 h t _x20 _x8
  have h4 : ¬ p 2 5 := fun t => c2685 h t _x20 _x8
  have h5 : p 0 5 := Classical.byContradiction (fun t => c2686 h t _x20 _x8)
  have h6 : ¬ p 2 4 := fun t => c2687 h t _x20 _x8
  have h7 : p 0 4 := Classical.byContradiction (fun t => c1188 h t h2 h3 h0 h4 h6)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c436 h t h1 h6 _x20 h0)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c496 h h4 h6 t h3 h0)
  exact c167 h h5 h7 h9 _x8 h8
theorem c2689 (_x4 : p 0 4) (_x10 : p 1 5) (_x13 : ¬ p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 3 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h2 : ¬ p 3 4 := fun t => c167 h _x5 _x4 t _x8 _x10
  have h3 : ¬ p 1 6 := fun t => c235 h _x5 _x4 h1 t _x10
  exact c390 h h3 h0 _x13 h2 _x18
theorem c2690 (_x10 : p 1 5) (_x3 : ¬ p 0 3) (_x13 : ¬ p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 3 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h3 : ¬ p 0 4 := fun t => c2689 h t _x10 _x13 _x5 _x18 _x8
  have h4 : p 1 6 := Classical.byContradiction (fun t => c730 h h3 _x3 _x18 t h0 _x13)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c348 h h3 _x3 _x18 h1 t)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c284 h h3 _x3 _x18 t _x13)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c1188 h h3 _x3 _x18 h1 t _x13)
  have h8 : ¬ p 2 3 := fun t => c1281 h _x10 _x8 t h6 h2 h5
  have h9 : ¬ p 0 1 := fun t => c225 h _x5 t h4 h2 h5
  have h10 : ¬ p 0 2 := fun t => c139 h _x5 t h6 h4 _x10
  have h11 : ¬ p 3 4 := fun t => c1289 h h4 _x8 t h5 h7 h6
  have h12 : ¬ p 1 4 := fun t => c449 h h4 t h5 h7 h6
  exact c12 h h10 h9 h12 h11 h8
theorem c2691 (_x3 : ¬ p 0 3) (_x13 : ¬ p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 3 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h3 : ¬ p 1 5 := fun t => c2690 h t _x3 _x13 _x5 _x18 _x8
  have h4 : p 3 4 := Classical.byContradiction (fun t => c1240 h h3 h0 _x13 t _x18 h1)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c200 h _x3 t h3 h1 _x18)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c800 h _x3 t h0 h3 h1 _x18)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c412 h h3 h0 t _x18 h1)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c1918 h t _x3 _x18 h1 h3 h0 _x13)
  have h9 : ¬ p 4 5 := fun t => c145 h _x5 h5 _x8 h4 t
  have h10 : ¬ p 2 6 := fun t => c643 h h6 h5 _x8 h4 h2 t
  have h11 : ¬ p 1 6 := fun t => c687 h h8 h6 h7 _x8 t h2
  have h12 : ¬ p 2 5 := fun t => c29 h _x5 h5 _x8 h7 t
  have h13 : ¬ p 1 4 := fun t => c11 h h6 h5 t h4 h7
  exact c450 h h11 h13 h9 h12 h10
theorem c2692 (_x4 : p 0 4) (_x12 : p 2 3) (_x10 : ¬ p 1 5) (_x3 : p 0 3) (_x13 : ¬ p 2 4) (_x5 : p 0 5) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h3 : ¬ p 1 6 := fun t => c183 h _x4 _x3 _x8 t h2
  have h4 : ¬ p 2 6 := fun t => c279 h _x4 _x3 _x12 t h2
  have h5 : p 4 5 := Classical.byContradiction (fun t => c434 h h3 h0 _x13 t h1)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c448 h _x10 t _x13 h4 h1)
  exact c157 h _x5 _x3 _x8 h6 h5
theorem c2693 (_x10 : ¬ p 1 5) (_x13 : ¬ p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 3 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : p 0 3 := Classical.byContradiction (fun t => c2691 h t _x13 _x5 _x18 _x8)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h4 : p 3 4 := Classical.byContradiction (fun t => c1240 h _x10 h1 _x13 t _x18 h0)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c412 h _x10 h1 t _x18 h0)
  have h6 : ¬ p 0 4 := fun t => c2692 h t h5 _x10 h2 _x13 _x5 _x8
  have h7 : p 0 6 := Classical.byContradiction (fun t => c958 h t h6 _x13 h1 _x10 h0)
  have h8 : ¬ p 0 1 := fun t => c169 h h7 t _x8 h4 h3
  have h9 : ¬ p 2 5 := fun t => c1213 h h7 _x5 t h5 h4 h3
  exact c82 h h6 h8 _x10 h9 _x13
theorem c2694 (_x16 : p 3 4) (_x2 : ¬ p 0 2) (_x10 : p 1 5) (_x3 : p 0 3) (_x13 : ¬ p 2 4) (_x5 : p 0 5) (_x8 : p 1 3) : False := by
  have h0 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h1 : ¬ p 0 6 := fun t => c1093 h t _x5 _x10 _x8 _x16 h0
  have h2 : ¬ p 1 4 := fun t => c161 h _x5 _x3 _x16 t _x10
  have h3 : ¬ p 1 6 := fun t => c1051 h _x5 _x3 _x16 h0 t _x10
  exact c114 h h1 _x2 _x13 h2 h3
theorem c2695 (_x2 : ¬ p 0 2) (_x13 : ¬ p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 3 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : p 1 5 := Classical.byContradiction (fun t => c2693 h t _x13 _x5 _x18 _x8)
  have h3 : ¬ p 0 4 := fun t => c2689 h t h2 _x13 _x5 _x18 _x8
  have h4 : p 0 3 := Classical.byContradiction (fun t => c2691 h t _x13 _x5 _x18 _x8)
  have h5 : ¬ p 3 4 := fun t => c2694 h t _x2 h2 h4 _x13 _x5 _x8
  have h6 : p 2 6 := Classical.byContradiction (fun t => c274 h h3 _x2 t _x18 h5)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c496 h t _x13 h5 _x18 h0)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c390 h t h1 _x13 h5 _x18)
  exact c835 h _x5 h4 _x8 h8 h6 h7
theorem c2696 (_x13 : ¬ p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 3 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c2691 h t _x13 _x5 _x18 _x8)
  have h3 : p 1 5 := Classical.byContradiction (fun t => c2693 h t _x13 _x5 _x18 _x8)
  have h4 : ¬ p 0 4 := fun t => c2689 h t h3 _x13 _x5 _x18 _x8
  have h5 : p 0 2 := Classical.byContradiction (fun t => c2695 h t _x13 _x5 _x18 _x8)
  have h6 : ¬ p 2 5 := fun t => c43 h h2 h5 t h3 _x8
  have h7 : p 3 4 := Classical.byContradiction (fun t => c496 h h6 _x13 t _x18 h0)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c326 h t h4 _x13 h6 h0)
  exact c1093 h h8 _x5 h3 _x8 h7 h1
theorem c2697 (_x16 : p 3 4) (_x3 : p 0 3) (_x10 : p 1 5) (_x13 : p 2 4) (_x5 : p 0 5) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h3 : ¬ p 0 6 := fun t => c1093 h t _x5 _x10 _x8 _x16 h2
  have h4 : ¬ p 2 5 := fun t => c257 h _x5 _x3 _x16 _x13 t
  have h5 : ¬ p 1 4 := fun t => c161 h _x5 _x3 _x16 t _x10
  have h6 : ¬ p 0 4 := fun t => c167 h _x5 t _x16 _x8 _x10
  exact c950 h h3 h6 h5 h1 h4 h0
theorem c2699 (_x14 : p 2 5) (_x3 : p 0 3) (_x10 : p 1 5) (_x5 : p 0 5) (_x18 : ¬ p 3 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : p 2 4 := Classical.byContradiction (fun t => c2696 h t _x5 _x18 _x8)
  have h2 : ¬ p 3 4 := fun t => c2697 h t _x3 _x10 h1 _x5 _x8
  have h3 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h4 : ¬ p 0 6 := fun t => c1797 h t _x3 _x8 _x10 _x14 h1 h3
  have h5 : ¬ p 0 2 := fun t => c43 h _x3 t _x14 _x10 _x8
  have h6 : ¬ p 1 4 := fun t => c593 h _x5 _x3 _x8 t h1 _x14
  exact c678 h h4 h5 h0 h6 h2 _x18
theorem c2700 (_x3 : p 0 3) (_x10 : p 1 5) (_x5 : p 0 5) (_x18 : ¬ p 3 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : p 2 4 := Classical.byContradiction (fun t => c2696 h t _x5 _x18 _x8)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h4 : ¬ p 3 4 := fun t => c2697 h t _x3 _x10 h2 _x5 _x8
  have h5 : ¬ p 2 5 := fun t => c2699 h t _x3 _x10 _x5 _x18 _x8
  have h6 : p 1 4 := Classical.byContradiction (fun t => c1258 h t h0 h5 h1 _x18 h4)
  have h7 : ¬ p 0 6 := fun t => c237 h t _x5 _x10 h6 h3
  have h8 : ¬ p 4 5 := fun t => c157 h _x5 _x3 _x8 h6 t
  have h9 : ¬ p 2 3 := fun t => c601 h _x5 _x3 t h2 h6 _x10
  have h10 : ¬ p 0 2 := fun t => c89 h _x5 t h2 h6 _x10
  exact c1106 h h7 h10 h9 h4 h8 h1
theorem c2701 (_x14 : ¬ p 2 5) (_x16 : ¬ p 3 4) (_x3 : ¬ p 0 3) (_x10 : p 1 5) (_x13 : p 2 4) (_x5 : p 0 5) (_x18 : ¬ p 3 6) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : p 0 2 := Classical.byContradiction (fun t => c296 h _x3 t _x14 h1 _x18)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c1258 h t h0 _x14 h1 _x18 _x16)
  exact c89 h _x5 h2 _x13 h3 _x10
theorem c2702 (_x16 : ¬ p 3 4) (_x10 : p 1 5) (_x5 : p 0 5) (_x18 : ¬ p 3 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : ¬ p 0 3 := fun t => c2700 h t _x10 _x5 _x18 _x8
  have h3 : p 2 4 := Classical.byContradiction (fun t => c2696 h t _x5 _x18 _x8)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c2701 h t _x16 h2 _x10 h3 _x5 _x18)
  have h6 : ¬ p 0 6 := fun t => c333 h t _x5 h5 h3 h4
  have h7 : ¬ p 1 6 := fun t => c453 h t _x10 h5 h3 h4
  have h8 : p 4 5 := Classical.byContradiction (fun t => c338 h h6 h2 _x16 t h0)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c186 h h6 h2 _x16 t h7)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c72 h h6 h2 t h1 h7)
  exact c375 h h9 _x8 h10 h5 h8
theorem c2703 (_x10 : p 1 5) (_x5 : p 0 5) (_x18 : ¬ p 3 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 2 4 := Classical.byContradiction (fun t => c2696 h t _x5 _x18 _x8)
  have h2 : ¬ p 0 3 := fun t => c2700 h t _x10 _x5 _x18 _x8
  have h3 : p 3 4 := Classical.byContradiction (fun t => c2702 h t _x10 _x5 _x18 _x8)
  have h4 : ¬ p 2 5 := fun t => c377 h _x10 _x8 h3 h1 t
  have h5 : ¬ p 0 2 := fun t => c577 h _x5 t h1 h3 _x8 _x10
  exact c296 h h2 h5 h4 h0 _x18
theorem c2704 (_x3 : ¬ p 0 3) (_x5 : p 0 5) (_x18 : ¬ p 3 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : p 2 4 := Classical.byContradiction (fun t => c2696 h t _x5 _x18 _x8)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h4 : ¬ p 1 5 := fun t => c2703 h t _x5 _x18 _x8
  have h5 : p 2 3 := Classical.byContradiction (fun t => c412 h h4 h1 t _x18 h0)
  have h6 : ¬ p 1 6 := fun t => c397 h t _x8 h5 h2 h3
  have h7 : p 0 1 := Classical.byContradiction (fun t => c200 h _x3 t h4 h0 _x18)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c800 h _x3 t h1 h4 h0 _x18)
  have h9 : ¬ p 2 5 := fun t => c29 h _x5 h7 _x8 h5 t
  have h10 : ¬ p 4 5 := fun t => c517 h _x5 h7 _x8 h5 h2 t
  have h11 : ¬ p 0 6 := fun t => c637 h t h7 _x8 h5 h2 h3
  have h12 : ¬ p 3 4 := fun t => c7 h h8 h7 _x8 t h2
  exact c1868 h h11 _x3 h12 h10 h9 h1 h6
theorem c2705 (_x5 : p 0 5) (_x18 : ¬ p 3 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c2696 h t _x5 _x18 _x8)
  have h4 : ¬ p 1 5 := fun t => c2703 h t _x5 _x18 _x8
  have h5 : p 2 3 := Classical.byContradiction (fun t => c412 h h4 h1 t _x18 h0)
  have h6 : ¬ p 1 6 := fun t => c397 h t _x8 h5 h3 h2
  have h7 : p 0 3 := Classical.byContradiction (fun t => c2704 h t _x5 _x18 _x8)
  have h8 : ¬ p 0 6 := fun t => c277 h t h7 h5 h3 h2
  have h9 : ¬ p 4 5 := fun t => c253 h _x5 h7 h5 h3 t
  have h10 : p 0 2 := Classical.byContradiction (fun t => c134 h h8 t h1 h4 h0)
  have h11 : p 3 4 := Classical.byContradiction (fun t => c480 h h6 h4 h9 t _x18)
  have h12 : ¬ p 1 4 := fun t => c19 h h7 h10 h3 t _x8
  have h13 : ¬ p 2 6 := fun t => c275 h h7 h10 t h2 h11
  have h14 : ¬ p 2 5 := fun t => c257 h _x5 h7 h11 h3 t
  exact c450 h h6 h12 h9 h14 h13
theorem c2706 (_x10 : ¬ p 1 5) (_x13 : p 2 4) (_x18 : ¬ p 3 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : ¬ p 0 5 := fun t => c2705 h t _x18 _x8
  have h3 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c412 h _x10 h1 t _x18 h0)
  have h5 : ¬ p 1 6 := fun t => c397 h t _x8 h4 _x13 h3
  have h6 : p 0 2 := Classical.byContradiction (fun t => c136 h h2 t h1 h5 h0)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c212 h h2 t _x18 h5 _x10)
  have h8 : ¬ p 1 4 := fun t => c19 h h7 h6 _x13 t _x8
  have h9 : ¬ p 0 6 := fun t => c277 h t h7 h4 _x13 h3
  have h10 : p 0 4 := Classical.byContradiction (fun t => c230 h h9 t h8 _x10 h0)
  have h11 : p 2 6 := Classical.byContradiction (fun t => c142 h h9 h2 _x10 h1 t)
  exact c279 h h10 h7 h4 h11 h3
theorem c2707 (_x2 : p 0 2) (_x3 : p 0 3) (_x13 : p 2 4) (_x18 : ¬ p 3 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : p 1 5 := Classical.byContradiction (fun t => c2706 h t _x13 _x18 _x8)
  have h3 : ¬ p 0 5 := fun t => c2705 h t _x18 _x8
  have h4 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h5 : ¬ p 1 4 := fun t => c19 h _x3 _x2 _x13 t _x8
  have h6 : ¬ p 2 5 := fun t => c43 h _x3 _x2 t h2 _x8
  have h7 : ¬ p 4 5 := fun t => c579 h _x3 _x2 _x13 t h2 _x8
  have h8 : ¬ p 1 6 := fun t => c699 h _x3 _x2 _x13 h4 t _x8
  have h9 : p 0 4 := Classical.byContradiction (fun t => c232 h h3 t h5 h8 h1)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c1236 h h5 h0 t _x18 h1 h7)
  have h11 : p 2 6 := Classical.byContradiction (fun t => c450 h h8 h5 h7 h6 t)
  exact c279 h h9 _x3 h10 h11 h4
theorem c2708 (_x2 : ¬ p 0 2) (_x13 : p 2 4) (_x18 : ¬ p 3 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : ¬ p 0 5 := fun t => c2705 h t _x18 _x8
  have h3 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c136 h h2 _x2 h0 t h1)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c292 h h2 _x2 t _x18 h1)
  exact c397 h h4 _x8 h5 _x13 h3
theorem c2709 (_x12 : p 2 3) (_x13 : p 2 4) (_x18 : ¬ p 3 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : p 0 2 := Classical.byContradiction (fun t => c2708 h t _x13 _x18 _x8)
  have h3 : ¬ p 0 3 := fun t => c2707 h h2 t _x13 _x18 _x8
  have h4 : p 1 5 := Classical.byContradiction (fun t => c2706 h t _x13 _x18 _x8)
  have h5 : ¬ p 0 5 := fun t => c2705 h t _x18 _x8
  have h6 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h7 : ¬ p 1 6 := fun t => c397 h t _x8 _x12 _x13 h6
  have h8 : ¬ p 4 5 := fun t => c373 h h4 _x8 _x12 _x13 t
  have h9 : p 2 5 := Classical.byContradiction (fun t => c850 h h5 h3 _x18 h7 h0 t)
  have h10 : p 0 4 := Classical.byContradiction (fun t => c348 h t h3 _x18 h1 h8)
  have h11 : p 1 4 := Classical.byContradiction (fun t => c1062 h h5 h3 _x18 h7 t h8)
  exact c91 h h10 h2 h9 h4 h11
theorem c2710 (_x13 : p 2 4) (_x18 : ¬ p 3 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : ¬ p 0 5 := fun t => c2705 h t _x18 _x8
  have h3 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c2708 h t _x13 _x18 _x8)
  have h5 : ¬ p 0 3 := fun t => c2707 h h4 t _x13 _x18 _x8
  have h6 : ¬ p 2 3 := fun t => c2709 h t _x13 _x18 _x8
  have h7 : p 0 1 := Classical.byContradiction (fun t => c748 h h2 t h1 h6 _x18 h0)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c840 h h2 h5 h6 h1 t h0)
  exact c107 h h4 h7 h8 h3 _x13
theorem c2711 (_x12 : ¬ p 2 3) (_x2 : p 0 2) (_x3 : ¬ p 0 3) (_x13 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x18 : ¬ p 3 6) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : p 1 5 := Classical.byContradiction (fun t => c412 h t h1 _x12 _x18 h0)
  have h3 : p 4 5 := Classical.byContradiction (fun t => c492 h _x13 _x12 _x18 h0 t)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c1192 h _x5 t _x13 _x12 _x18 h0)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c304 h _x5 _x3 _x12 t h0)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c840 h _x5 _x3 _x12 h1 t h0)
  exact c943 h h4 _x2 h5 h6 h2 h3
theorem c2712 (_x4 : ¬ p 0 4) (_x12 : p 2 3) (_x3 : ¬ p 0 3) (_x18 : ¬ p 3 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : ¬ p 2 4 := fun t => c2710 h t _x18 _x8
  have h3 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c1918 h _x4 _x3 _x18 h1 t h0 h2)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c348 h _x4 _x3 _x18 h1 t)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c284 h _x4 _x3 _x18 t h2)
  exact c1281 h h4 _x8 _x12 h6 h3 h5
theorem c2713 (_x2 : p 0 2) (_x3 : ¬ p 0 3) (_x18 : ¬ p 3 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 2 4 := fun t => c2710 h t _x18 _x8
  have h1 : ¬ p 0 5 := fun t => c2705 h t _x18 _x8
  have h2 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c2711 h t _x2 _x3 h0 h1 _x18)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c2712 h t h3 _x3 _x18 _x8)
  have h5 : ¬ p 1 4 := fun t => c17 h h4 _x2 h3 _x8 t
  have h6 : ¬ p 1 6 := fun t => c687 h h4 _x2 h3 _x8 t h2
  have h7 : p 4 5 := Classical.byContradiction (fun t => c1062 h h1 _x3 _x18 h6 h5 t)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c212 h h1 _x3 _x18 h6 t)
  exact c567 h h4 _x2 h3 _x8 h8 h7
theorem c2714 (_x3 : ¬ p 0 3) (_x18 : ¬ p 3 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : ¬ p 2 4 := fun t => c2710 h t _x18 _x8
  have h3 : ¬ p 0 5 := fun t => c2705 h t _x18 _x8
  have h4 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h5 : ¬ p 0 2 := fun t => c2713 h t _x3 _x18 _x8
  have h6 : p 4 5 := Classical.byContradiction (fun t => c1124 h _x3 h5 h2 t h1 _x18)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c136 h h3 h5 h0 t h1)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c292 h h3 h5 t _x18 h1)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c296 h _x3 h5 t h1 _x18)
  exact c1277 h h7 _x8 h8 h9 h6 h4
theorem c2715 (_x2 : ¬ p 0 2) (_x18 : ¬ p 3 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : p 0 3 := Classical.byContradiction (fun t => c2714 h t _x18 _x8)
  have h3 : ¬ p 2 4 := fun t => c2710 h t _x18 _x8
  have h4 : ¬ p 0 5 := fun t => c2705 h t _x18 _x8
  have h5 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c136 h h4 _x2 h1 t h0)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c292 h h4 _x2 t _x18 h0)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c1120 h h4 _x2 h3 t _x18 h0)
  have h9 : ¬ p 0 4 := fun t => c183 h t h2 _x8 h6 h5
  have h10 : ¬ p 0 1 := fun t => c179 h h2 t h6 h5 h8
  have h11 : p 1 5 := Classical.byContradiction (fun t => c96 h h4 h9 h3 h1 t)
  have h12 : p 2 6 := Classical.byContradiction (fun t => c328 h h4 h9 h3 t h0)
  have h13 : p 4 5 := Classical.byContradiction (fun t => c74 h h4 h10 h1 h3 t)
  exact c1281 h h11 _x8 h7 h12 h5 h13
theorem c2716 (_x11 : p 1 6) (_x18 : ¬ p 3 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 0 2 := Classical.byContradiction (fun t => c2715 h t _x18 _x8)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c2714 h t _x18 _x8)
  have h3 : ¬ p 2 4 := fun t => c2710 h t _x18 _x8
  have h4 : ¬ p 0 5 := fun t => c2705 h t _x18 _x8
  have h5 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h6 : ¬ p 2 6 := fun t => c67 h h2 h1 t _x11 _x8
  have h7 : ¬ p 0 4 := fun t => c183 h t h2 _x8 _x11 h5
  exact c328 h h4 h7 h3 h6 h0
theorem c2717 (_x12 : p 2 3) (_x10 : ¬ p 1 5) (_x4 : p 0 4) (_x19 : p 4 5) (_x2 : p 0 2) (_x3 : p 0 3) (_x18 : ¬ p 3 6) (_x20 : p 4 6) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 3 5 := fun t => c243 h _x4 _x2 _x12 t _x19
  have h2 : ¬ p 2 6 := fun t => c279 h _x4 _x3 _x12 t _x20
  exact c418 h _x10 h0 h2 _x18 h1
theorem c2718 (_x10 : ¬ p 1 5) (_x4 : p 0 4) (_x20 : p 4 6) (_x19 : p 4 5) (_x2 : p 0 2) (_x3 : p 0 3) (_x18 : ¬ p 3 6) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : ¬ p 2 3 := fun t => c2717 h t _x10 _x4 _x19 _x2 _x3 _x18 _x20
  exact c412 h _x10 h0 h2 _x18 h1
theorem c2719 (_x18 : ¬ p 3 6) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h3 : ¬ p 0 5 := fun t => c2705 h t _x18 _x8
  have h4 : ¬ p 2 4 := fun t => c2710 h t _x18 _x8
  have h5 : p 0 3 := Classical.byContradiction (fun t => c2714 h t _x18 _x8)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c2715 h t _x18 _x8)
  have h7 : ¬ p 1 6 := fun t => c2716 h t _x18 _x8
  have h8 : p 4 5 := Classical.byContradiction (fun t => c434 h h7 h1 h4 t h0)
  have h9 : p 0 4 := Classical.byContradiction (fun t => c960 h h3 t h4 h1 h7 h0)
  have h10 : ¬ p 1 5 := fun t => c159 h h9 h5 _x8 t h8
  exact c2718 h h10 h9 h2 h8 h6 h5 _x18
theorem c2720 (_x4 : p 0 4) (_x2 : p 0 2) (_x3 : p 0 3) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : p 3 6 := Classical.byContradiction (fun t => c2719 h t _x8)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h4 : ¬ p 2 4 := fun t => c271 h _x3 _x2 t h3 h2
  have h5 : ¬ p 1 6 := fun t => c183 h _x4 _x3 _x8 t h3
  have h6 : ¬ p 2 3 := fun t => c267 h _x4 _x2 t h2 h3
  have h7 : p 4 5 := Classical.byContradiction (fun t => c434 h h5 h1 h4 t h0)
  have h8 : p 3 5 := Classical.byContradiction (fun t => c410 h h5 h1 h6 t h0)
  have h9 : ¬ p 2 5 := fun t => c1135 h _x3 _x2 t h7 h3 h2
  have h10 : ¬ p 0 5 := fun t => c345 h t _x3 h2 h3 h7
  have h11 : ¬ p 0 6 := fun t => c353 h t _x4 h7 h8 h2
  exact c144 h h11 h10 h9 h1 h5
theorem c2721 (_x19 : p 4 5) (_x2 : p 0 2) (_x3 : p 0 3) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 0 4 := fun t => c2720 h t _x2 _x3 _x8
  have h2 : p 3 6 := Classical.byContradiction (fun t => c2719 h t _x8)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h4 : ¬ p 2 4 := fun t => c271 h _x3 _x2 t h3 h2
  have h5 : ¬ p 1 5 := fun t => c465 h t _x8 h2 h3 _x19
  have h6 : ¬ p 0 5 := fun t => c345 h t _x3 h2 h3 _x19
  exact c96 h h6 h1 h4 h0 h5
theorem c2722 (_x2 : p 0 2) (_x3 : p 0 3) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : p 3 6 := Classical.byContradiction (fun t => c2719 h t _x8)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h4 : ¬ p 2 4 := fun t => c271 h _x3 _x2 t h3 h2
  have h5 : ¬ p 0 4 := fun t => c2720 h t _x2 _x3 _x8
  have h6 : ¬ p 4 5 := fun t => c2721 h t _x2 _x3 _x8
  have h7 : p 1 6 := Classical.byContradiction (fun t => c434 h t h1 h4 h6 h0)
  have h8 : ¬ p 2 6 := fun t => c67 h _x3 _x2 t h7 _x8
  have h9 : p 1 4 := Classical.byContradiction (fun t => c444 h t h1 h8 h0 h6)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c876 h h5 t h1 h8 h0 h6)
  exact c175 h _x3 h10 h9 h3 h2
theorem c2723 (_x19 : ¬ p 4 5) (_x4 : ¬ p 0 4) (_x3 : p 0 3) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : ¬ p 0 2 := fun t => c2722 h t _x3 _x8
  have h3 : p 3 6 := Classical.byContradiction (fun t => c2719 h t _x8)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c324 h _x4 h2 t h0 _x19)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c924 h _x4 h2 h1 t h0 _x19)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c88 h _x4 h2 h1 t _x19)
  have h8 : ¬ p 2 5 := fun t => c427 h h7 _x8 h3 h5 t
  have h9 : ¬ p 0 5 := fun t => c211 h t _x3 h3 h6 h7
  have h10 : p 1 4 := Classical.byContradiction (fun t => c94 h h9 _x4 t h1 h8)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c76 h _x4 t h1 h8 _x19)
  exact c175 h _x3 h11 h10 h4 h3
theorem c2724 (_x4 : ¬ p 0 4) (_x3 : p 0 3) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : ¬ p 0 2 := fun t => c2722 h t _x3 _x8
  have h3 : p 3 6 := Classical.byContradiction (fun t => c2719 h t _x8)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h5 : p 4 5 := Classical.byContradiction (fun t => c2723 h t _x4 _x3 _x8)
  have h6 : ¬ p 1 5 := fun t => c465 h t _x8 h3 h4 h5
  have h7 : ¬ p 0 5 := fun t => c345 h t _x3 h3 h4 h5
  have h8 : p 0 6 := Classical.byContradiction (fun t => c134 h t h2 h1 h6 h0)
  have h9 : p 2 4 := Classical.byContradiction (fun t => c96 h h7 _x4 t h1 h6)
  have h10 : ¬ p 2 3 := fun t => c277 h h8 _x3 t h9 h4
  have h11 : ¬ p 1 4 := fun t => c181 h h8 _x3 _x8 t h4
  have h12 : ¬ p 3 5 := fun t => c341 h h8 _x3 t h5 h4
  exact c572 h _x4 h2 h10 h12 h6 h11
theorem c2725 (_x3 : p 0 3) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : p 3 6 := Classical.byContradiction (fun t => c2719 h t _x8)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h4 : ¬ p 0 2 := fun t => c2722 h t _x3 _x8
  have h5 : p 0 4 := Classical.byContradiction (fun t => c2724 h t _x3 _x8)
  have h6 : ¬ p 1 6 := fun t => c183 h h5 _x3 _x8 t h3
  have h7 : ¬ p 0 1 := fun t => c171 h h5 t _x8 h2 h3
  have h8 : p 0 5 := Classical.byContradiction (fun t => c136 h t h4 h1 h6 h0)
  have h9 : p 2 5 := Classical.byContradiction (fun t => c132 h h4 h7 h6 h0 t)
  have h10 : ¬ p 4 5 := fun t => c345 h h8 _x3 h2 h3 t
  have h11 : ¬ p 2 4 := fun t => c1185 h h8 _x3 h2 h3 t h9
  exact c434 h h6 h1 h11 h10 h0
theorem c2726 (_x5 : p 0 5) (_x4 : p 0 4) (_x2 : ¬ p 0 2) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 0 3 := fun t => c2725 h t _x8
  have h2 : p 3 6 := Classical.byContradiction (fun t => c2719 h t _x8)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h4 : ¬ p 1 5 := fun t => c1091 h _x5 _x4 h3 h2 _x8 t
  have h5 : ¬ p 3 5 := fun t => c355 h _x5 _x4 h3 h2 t
  exact c40 h h1 _x2 h0 h4 h5
theorem c2727 (_x19 : ¬ p 4 5) (_x4 : p 0 4) (_x2 : ¬ p 0 2) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : p 3 6 := Classical.byContradiction (fun t => c2719 h t _x8)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h4 : ¬ p 0 1 := fun t => c171 h _x4 t _x8 h2 h3
  have h5 : ¬ p 0 5 := fun t => c2726 h t _x4 _x2 _x8
  have h6 : p 2 6 := Classical.byContradiction (fun t => c124 h h5 h4 h1 t h0)
  have h7 : p 2 4 := Classical.byContradiction (fun t => c74 h h5 h4 h1 t _x19)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c86 h h5 _x2 h1 t _x19)
  exact c403 h h8 _x8 h2 h6 h7
theorem c2728 (_x4 : p 0 4) (_x2 : ¬ p 0 2) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : ¬ p 0 3 := fun t => c2725 h t _x8
  have h3 : p 3 6 := Classical.byContradiction (fun t => c2719 h t _x8)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h5 : ¬ p 0 5 := fun t => c2726 h t _x4 _x2 _x8
  have h6 : p 1 6 := Classical.byContradiction (fun t => c136 h h5 _x2 h1 t h0)
  have h7 : p 4 5 := Classical.byContradiction (fun t => c2727 h t _x4 _x2 _x8)
  have h8 : ¬ p 3 5 := fun t => c461 h h6 _x8 t h7 h4
  have h9 : ¬ p 1 5 := fun t => c465 h t _x8 h3 h4 h7
  exact c40 h h2 _x2 h1 h9 h8
theorem c2729 (_x19 : p 4 5) (_x11 : p 1 6) (_x2 : ¬ p 0 2) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 0 3 := fun t => c2725 h t _x8
  have h2 : p 3 6 := Classical.byContradiction (fun t => c2719 h t _x8)
  have h3 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h4 : ¬ p 1 5 := fun t => c465 h t _x8 h2 h3 _x19
  have h5 : ¬ p 3 5 := fun t => c461 h _x11 _x8 t _x19 h3
  exact c40 h h1 _x2 h0 h4 h5
theorem c2730 (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : ¬ p 0 4 := fun t => c2728 h t _x2 _x8
  have h3 : ¬ p 0 3 := fun t => c2725 h t _x8
  have h4 : p 3 6 := Classical.byContradiction (fun t => c2719 h t _x8)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c136 h _x5 _x2 h1 t h0)
  have h7 : ¬ p 4 5 := fun t => c2729 h t h6 _x2 _x8
  have h8 : p 2 6 := Classical.byContradiction (fun t => c324 h h2 _x2 t h0 h7)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c88 h h2 _x2 h1 t h7)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c86 h _x5 _x2 h1 t h7)
  have h11 : ¬ p 2 5 := fun t => c427 h h9 _x8 h4 h8 t
  have h12 : ¬ p 2 4 := fun t => c403 h h10 _x8 h4 h8 t
  have h13 : ¬ p 3 5 := fun t => c475 h h9 h10 h5 h4 t
  exact c260 h h2 h3 h13 h11 h12
theorem c2731 (_x19 : ¬ p 4 5) (_x2 : ¬ p 0 2) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : p 0 5 := Classical.byContradiction (fun t => c2730 h t _x2 _x8)
  have h3 : ¬ p 0 4 := fun t => c2728 h t _x2 _x8
  have h4 : ¬ p 0 3 := fun t => c2725 h t _x8
  have h5 : p 3 6 := Classical.byContradiction (fun t => c2719 h t _x8)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c324 h h3 _x2 t h1 _x19)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c924 h h3 _x2 h0 t h1 _x19)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c88 h h3 _x2 h0 t _x19)
  have h9 : ¬ p 2 5 := fun t => c427 h h8 _x8 h5 h6 t
  have h10 : ¬ p 0 6 := fun t => c213 h t h2 h8 _x8 h5
  have h11 : p 3 4 := Classical.byContradiction (fun t => c252 h h4 _x2 h9 _x19 t)
  have h12 : p 2 4 := Classical.byContradiction (fun t => c326 h h10 h3 t h9 h1)
  exact c401 h h7 _x8 h11 h12 h6
theorem c2732 (_x2 : ¬ p 0 2) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : ¬ p 0 3 := fun t => c2725 h t _x8
  have h3 : p 3 6 := Classical.byContradiction (fun t => c2719 h t _x8)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c2730 h t _x2 _x8)
  have h6 : p 4 5 := Classical.byContradiction (fun t => c2731 h t _x2 _x8)
  have h7 : ¬ p 1 5 := fun t => c465 h t _x8 h3 h4 h6
  have h8 : ¬ p 1 6 := fun t => c2729 h h6 t _x2 _x8
  have h9 : ¬ p 0 1 := fun t => c993 h h5 t _x8 h3 h4 h6
  have h10 : p 0 6 := Classical.byContradiction (fun t => c134 h t _x2 h1 h7 h0)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c132 h _x2 h9 h8 h0 t)
  have h12 : ¬ p 3 4 := fun t => c359 h h10 h5 h6 t h3
  have h13 : ¬ p 2 4 := fun t => c333 h h10 h5 h11 t h4
  exact c4 h h2 h9 h1 h13 h12
theorem c2733 (_x19 : p 4 5) (_x5 : p 0 5) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 0 2 := Classical.byContradiction (fun t => c2732 h t _x8)
  have h2 : ¬ p 0 3 := fun t => c2725 h t _x8
  have h3 : p 3 6 := Classical.byContradiction (fun t => c2719 h t _x8)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h5 : ¬ p 1 5 := fun t => c465 h t _x8 h3 h4 _x19
  have h6 : ¬ p 2 3 := fun t => c1113 h _x5 h1 t h3 h4 _x19
  have h7 : ¬ p 2 6 := fun t => c321 h _x5 h1 t h4 _x19
  have h8 : ¬ p 0 1 := fun t => c993 h _x5 t _x8 h3 h4 _x19
  exact c778 h h2 h8 h5 h0 h7 h6
theorem c2734 (_x15 : ¬ p 2 6) (_x1 : ¬ p 0 1) (_x5 : p 0 5) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : ¬ p 4 5 := fun t => c2733 h t _x5 _x8
  have h3 : ¬ p 0 3 := fun t => c2725 h t _x8
  have h4 : p 1 4 := Classical.byContradiction (fun t => c444 h t h1 _x15 h0 h2)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c876 h t _x1 h1 _x15 h0 h2)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c756 h h3 _x1 h1 _x15 h0 t)
  exact c165 h _x5 h5 h4 _x8 h6
theorem c2735 (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 5) (_x5 : p 0 5) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : ¬ p 4 5 := fun t => c2733 h t _x5 _x8
  have h3 : p 0 2 := Classical.byContradiction (fun t => c2732 h t _x8)
  have h4 : ¬ p 0 3 := fun t => c2725 h t _x8
  have h5 : p 3 6 := Classical.byContradiction (fun t => c2719 h t _x8)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c156 h h4 _x1 _x10 h2 t)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c2734 h t _x1 _x5 _x8)
  have h9 : ¬ p 0 4 := fun t => c273 h t h3 h8 h5 h7
  have h10 : ¬ p 3 5 := fun t => c297 h _x5 h3 h8 h5 t
  have h11 : p 2 3 := Classical.byContradiction (fun t => c600 h h9 h4 t h1 _x10 h2)
  have h12 : p 1 6 := Classical.byContradiction (fun t => c228 h h9 _x1 t h0 h2)
  have h13 : p 2 4 := Classical.byContradiction (fun t => c610 h h9 h4 h10 _x10 h1 t)
  exact c397 h h12 _x8 h11 h13 h6
theorem c2736 (_x10 : ¬ p 1 5) (_x5 : p 0 5) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : ¬ p 4 5 := fun t => c2733 h t _x5 _x8
  have h3 : p 0 2 := Classical.byContradiction (fun t => c2732 h t _x8)
  have h4 : ¬ p 0 3 := fun t => c2725 h t _x8
  have h5 : p 3 6 := Classical.byContradiction (fun t => c2719 h t _x8)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c2735 h t _x10 _x5 _x8)
  have h8 : ¬ p 0 4 := fun t => c171 h t h7 _x8 h5 h6
  have h9 : ¬ p 2 6 := fun t => c55 h h3 h7 _x8 h5 t
  have h10 : ¬ p 2 4 := fun t => c647 h h3 h7 _x8 h5 h6 t
  have h11 : p 2 5 := Classical.byContradiction (fun t => c2216 h h4 h3 h7 h8 _x10 h5 t h2 h6)
  have h12 : p 2 3 := Classical.byContradiction (fun t => c600 h h8 h4 t h1 _x10 h2)
  have h13 : p 0 6 := Classical.byContradiction (fun t => c966 h t h8 h2 _x10 h1 h9)
  have h14 : p 1 6 := Classical.byContradiction (fun t => c434 h t h1 h10 h2 h0)
  exact c859 h h13 _x5 h11 h12 _x8 h14
theorem c2737 (_x5 : p 0 5) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : p 0 2 := Classical.byContradiction (fun t => c2732 h t _x8)
  have h2 : ¬ p 0 3 := fun t => c2725 h t _x8
  have h3 : p 3 6 := Classical.byContradiction (fun t => c2719 h t _x8)
  have h4 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h5 : ¬ p 4 5 := fun t => c2733 h t _x5 _x8
  have h6 : p 1 5 := Classical.byContradiction (fun t => c2736 h t _x5 _x8)
  have h7 : ¬ p 2 6 := fun t => c825 h _x5 h1 t h3 _x8 h6
  have h8 : ¬ p 0 4 := fun t => c1091 h _x5 t h4 h3 _x8 h6
  have h9 : ¬ p 2 3 := fun t => c41 h _x5 h1 t _x8 h6
  exact c1164 h h8 h2 h9 h7 h0 h5
theorem c2738 (_x15 : ¬ p 2 6) (_x19 : ¬ p 4 5) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : ¬ p 0 5 := fun t => c2737 h t _x8
  have h3 : p 0 2 := Classical.byContradiction (fun t => c2732 h t _x8)
  have h4 : ¬ p 0 3 := fun t => c2725 h t _x8
  have h5 : p 3 6 := Classical.byContradiction (fun t => c2719 h t _x8)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c124 h h2 t h0 _x15 h1)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c444 h t h0 _x15 h1 _x19)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c304 h h2 h4 t _x15 h1)
  exact c659 h h3 h7 h8 h6 h5 h9
theorem c2739 (_x19 : ¬ p 4 5) (_x8 : p 1 3) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : ¬ p 0 5 := fun t => c2737 h t _x8
  have h3 : p 0 2 := Classical.byContradiction (fun t => c2732 h t _x8)
  have h4 : ¬ p 0 3 := fun t => c2725 h t _x8
  have h5 : p 3 6 := Classical.byContradiction (fun t => c2719 h t _x8)
  have h6 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c2738 h t _x19 _x8)
  have h8 : ¬ p 0 1 := fun t => c55 h h3 t _x8 h5 h7
  have h9 : p 2 4 := Classical.byContradiction (fun t => c74 h h2 h8 h0 t _x19)
  have h10 : ¬ p 1 4 := fun t => c403 h t _x8 h5 h7 h9
  have h11 : p 2 3 := Classical.byContradiction (fun t => c598 h h2 h4 t h0 h10 _x19)
  have h12 : ¬ p 1 6 := fun t => c397 h t _x8 h11 h9 h6
  have h13 : ¬ p 0 4 := fun t => c267 h t h3 h11 h5 h6
  exact c232 h h2 h13 h10 h12 h1
theorem c2740 (_x8 : p 1 3) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : p 4 6 := Classical.byContradiction (fun t => c2688 h t _x8)
  have h3 : p 3 6 := Classical.byContradiction (fun t => c2719 h t _x8)
  have h4 : ¬ p 0 3 := fun t => c2725 h t _x8
  have h5 : p 0 2 := Classical.byContradiction (fun t => c2732 h t _x8)
  have h6 : ¬ p 0 5 := fun t => c2737 h t _x8
  have h7 : p 4 5 := Classical.byContradiction (fun t => c2739 h t _x8)
  have h8 : ¬ p 1 5 := fun t => c465 h t _x8 h3 h2 h7
  have h9 : p 2 3 := Classical.byContradiction (fun t => c48 h h6 h4 t h1 h8)
  have h10 : ¬ p 0 4 := fun t => c267 h t h5 h9 h3 h2
  have h11 : ¬ p 2 5 := fun t => c489 h t h9 h3 h2 h7
  have h12 : p 2 4 := Classical.byContradiction (fun t => c96 h h6 h10 t h1 h8)
  have h13 : p 1 4 := Classical.byContradiction (fun t => c94 h h6 h10 t h1 h11)
  have h14 : ¬ p 0 1 := fun t => c647 h h5 t _x8 h3 h2 h12
  have h15 : ¬ p 2 6 := fun t => c403 h h13 _x8 h3 t h12
  exact c124 h h6 h14 h1 h15 h0
theorem c2741 (_x18 : p 3 6) (_x3 : ¬ p 0 3) (_x19 : p 4 5) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 1 3 := fun t => c2740 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : ¬ p 1 2 := fun t => c2648 h t
  have h3 : p 2 6 := Classical.byContradiction (fun t => c832 h _x5 _x3 h0 h2 t h1)
  have h4 : p 1 6 := Classical.byContradiction (fun t => c208 h _x5 _x3 h0 t h1)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c46 h _x5 _x3 h0 h2 t)
  have h6 : ¬ p 1 4 := fun t => c449 h h4 t _x19 h5 h3
  have h7 : p 4 6 := Classical.byContradiction (fun t => c1036 h _x5 _x3 h0 h6 t h1)
  have h8 : ¬ p 3 4 := fun t => c503 h h3 h5 _x19 t _x18
  have h9 : ¬ p 2 3 := fun t => c489 h h5 t _x18 h7 _x19
  have h10 : p 1 5 := Classical.byContradiction (fun t => c162 h _x5 _x3 h8 h6 t)
  have h11 : p 0 2 := Classical.byContradiction (fun t => c16 h _x3 t h2 h6 h8)
  have h12 : p 0 4 := Classical.byContradiction (fun t => c24 h t _x3 h9 h2 h6)
  exact c943 h h12 h11 h3 h4 h10 _x19
theorem c2742 (_x3 : ¬ p 0 3) (_x19 : p 4 5) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : ¬ p 1 3 := fun t => c2740 h t
  have h3 : p 2 6 := Classical.byContradiction (fun t => c832 h _x5 _x3 h2 h0 t h1)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c46 h _x5 _x3 h2 h0 t)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c208 h _x5 _x3 h2 t h1)
  have h6 : ¬ p 1 4 := fun t => c449 h h5 t _x19 h4 h3
  have h7 : p 4 6 := Classical.byContradiction (fun t => c1036 h _x5 _x3 h2 h6 t h1)
  have h8 : ¬ p 3 6 := fun t => c2741 h t _x3 _x19 _x5
  have h9 : p 0 2 := Classical.byContradiction (fun t => c796 h _x5 t h0 h2 h8 h1)
  have h10 : p 0 1 := Classical.byContradiction (fun t => c196 h _x5 t h2 h8 h1)
  exact c907 h h9 h10 h5 h7 _x19 h4
theorem c2743 (_x18 : ¬ p 3 6) (_x15 : p 2 6) (_x19 : p 4 5) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 3 := fun t => c2740 h t
  have h2 : ¬ p 1 2 := fun t => c2648 h t
  have h3 : p 0 3 := Classical.byContradiction (fun t => c2742 h t _x19 _x5)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c416 h h1 h2 t h0 _x18)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c796 h _x5 t h2 h1 _x18 h0)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c196 h _x5 t h1 _x18 h0)
  have h7 : ¬ p 3 4 := fun t => c251 h h3 h5 h4 _x19 t
  have h8 : ¬ p 1 4 := fun t => c79 h h5 h6 t _x19 h4
  have h9 : p 1 5 := Classical.byContradiction (fun t => c472 h t h8 h7 _x18 h0)
  have h10 : p 0 4 := Classical.byContradiction (fun t => c352 h _x5 t h7 _x18 h0)
  have h11 : ¬ p 2 4 := fun t => c83 h h5 h6 h9 _x19 t
  have h12 : ¬ p 4 6 := fun t => c891 h h10 h6 h9 h4 _x15 t
  exact c392 h h1 h2 h11 h12 _x18
theorem c2744 (_x9 : ¬ p 1 4) (_x20 : ¬ p 4 6) (_x2 : p 0 2) (_x15 : p 2 6) (_x19 : p 4 5) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : ¬ p 1 3 := fun t => c2740 h t
  have h3 : p 3 6 := Classical.byContradiction (fun t => c2743 h t _x15 _x19 _x5)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c2742 h t _x19 _x5)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c440 h _x9 h0 t h1 _x20)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c220 h _x5 t _x9 _x20 h1)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c464 h _x9 h2 t h1 _x20)
  have h8 : ¬ p 3 4 := fun t => c251 h h4 _x2 h5 _x19 t
  have h9 : ¬ p 0 4 := fun t => c1183 h t h4 h3 _x15 h5 _x19
  have h10 : ¬ p 1 5 := fun t => c771 h h4 h6 t h5 _x15 h3
  have h11 : ¬ p 0 6 := fun t => c293 h t _x2 h5 h7 h3
  exact c1078 h h11 h9 h8 h2 h10 h1
theorem c2745 (_x14 : p 2 5) (_x9 : p 1 4) (_x20 : ¬ p 4 6) (_x2 : p 0 2) (_x19 : p 4 5) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 5 6 := fun t => c2462 h t
  have h1 : ¬ p 1 3 := fun t => c2740 h t
  have h2 : p 0 3 := Classical.byContradiction (fun t => c2742 h t _x19 _x5)
  have h3 : ¬ p 3 4 := fun t => c251 h h2 _x2 _x14 _x19 t
  have h4 : ¬ p 0 1 := fun t => c79 h _x2 t _x9 _x19 _x14
  exact c988 h _x5 h4 h1 h3 _x20 h0
theorem c2746 (_x20 : ¬ p 4 6) (_x2 : p 0 2) (_x15 : p 2 6) (_x19 : p 4 5) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 1 3 := fun t => c2740 h t
  have h1 : ¬ p 1 2 := fun t => c2648 h t
  have h2 : ¬ p 5 6 := fun t => c2462 h t
  have h3 : p 3 6 := Classical.byContradiction (fun t => c2743 h t _x15 _x19 _x5)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c2744 h t _x20 _x2 _x15 _x19 _x5)
  have h5 : ¬ p 2 5 := fun t => c2745 h t h4 _x20 _x2 _x19 _x5
  have h6 : p 3 4 := Classical.byContradiction (fun t => c1260 h h0 h1 h5 h2 _x20 t)
  have h7 : ¬ p 0 1 := fun t => c655 h _x2 t h4 h6 h3 _x15
  have h8 : ¬ p 0 4 := fun t => c273 h t _x2 _x15 h3 h6
  exact c872 h h8 h7 h1 h5 h2 _x20
theorem c2747 (_x2 : p 0 2) (_x15 : p 2 6) (_x19 : p 4 5) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 1 3 := fun t => c2740 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : ¬ p 1 2 := fun t => c2648 h t
  have h3 : p 3 6 := Classical.byContradiction (fun t => c2743 h t _x15 _x19 _x5)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c2742 h t _x19 _x5)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c2746 h t _x2 _x15 _x19 _x5)
  have h6 : ¬ p 3 4 := fun t => c275 h h4 _x2 _x15 h5 t
  have h7 : ¬ p 3 5 := fun t => c1147 h h4 _x2 _x15 h5 _x19 t
  have h8 : ¬ p 2 5 := fun t => c1135 h h4 _x2 t _x19 h5 h3
  have h9 : ¬ p 2 4 := fun t => c271 h h4 _x2 t h5 h3
  have h10 : p 0 4 := Classical.byContradiction (fun t => c622 h _x5 t h6 h0 h2 h8)
  have h11 : p 1 4 := Classical.byContradiction (fun t => c370 h t h2 h8 h7 h6)
  have h12 : p 1 6 := Classical.byContradiction (fun t => c1238 h t h2 h9 h6 h7 h1)
  exact c115 h h10 _x2 _x15 h12 h11
theorem c2748 (_x15 : p 2 6) (_x19 : p 4 5) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 1 2 := fun t => c2648 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : ¬ p 1 3 := fun t => c2740 h t
  have h3 : p 0 3 := Classical.byContradiction (fun t => c2742 h t _x19 _x5)
  have h4 : p 3 6 := Classical.byContradiction (fun t => c2743 h t _x15 _x19 _x5)
  have h5 : ¬ p 0 2 := fun t => c2747 h t _x15 _x19 _x5
  have h6 : p 3 5 := Classical.byContradiction (fun t => c38 h _x5 h5 h0 h2 t)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c136 h _x5 h5 h0 t h1)
  have h8 : ¬ p 2 4 := fun t => c497 h _x15 t _x19 h6 h4
  have h9 : ¬ p 1 4 := fun t => c473 h h7 t _x19 h6 h4
  have h10 : p 4 6 := Classical.byContradiction (fun t => c316 h _x5 h5 h8 t h1)
  have h11 : p 1 5 := Classical.byContradiction (fun t => c90 h _x5 h5 h8 h9 t)
  have h12 : ¬ p 0 1 := fun t => c1027 h h3 t h7 h10 _x19 h6
  have h13 : ¬ p 3 4 := fun t => c479 h h7 h11 _x19 t h4
  exact c8 h h5 h12 h2 h13 h8
theorem c2749 (_x2 : ¬ p 0 2) (_x19 : p 4 5) (_x5 : ¬ p 0 5) : False := by
  have h0 : ¬ p 1 3 := fun t => c2740 h t
  have h1 : ¬ p 5 6 := fun t => c2462 h t
  have h2 : ¬ p 1 2 := fun t => c2648 h t
  have h3 : ¬ p 2 6 := fun t => c2748 h t _x19 _x5
  have h4 : p 0 3 := Classical.byContradiction (fun t => c2742 h t _x19 _x5)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c420 h h0 h2 h3 h1 t)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c124 h _x5 t h2 h3 h1)
  have h7 : ¬ p 1 4 := fun t => c151 h h4 h6 t _x19 h5
  have h8 : p 0 4 := Classical.byContradiction (fun t => c952 h _x5 t h7 h2 h3 h1)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c796 h _x5 _x2 h2 h0 t h1)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c136 h _x5 _x2 h2 t h1)
  exact c1023 h h8 h6 h10 h9 h5 _x19
end A5.SevenCirc
