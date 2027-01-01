import A5Cert13
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c2808 (_x13 : ¬ p 1 7) (_x15 : p 2 4) (_x21 : ¬ p 3 6) (_x10 : ¬ p 1 4) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c2801 h t _x10 _x23 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 0 2 := fun t => c1900 h h0 t _x15 _x25 _x27 _x26
  have h2 : ¬ p 0 4 := fun t => c2806 h t _x21 _x10 _x23 _x24 _x25 _x26 _x27
  have h3 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h4 : p 2 3 := Classical.byContradiction (fun t => c307 h h2 h1 t h3 _x13 _x10)
  have h5 : ¬ p 0 3 := fun t => c1562 h h0 t h4 _x15 _x23 _x26
  have h6 : p 1 2 := Classical.byContradiction (fun t => c2807 h t h5 _x13 h1 h2 _x10 h3 _x24 _x26 _x27)
  have h7 : ¬ p 0 1 := fun t => c674 h h0 t h6 _x15 _x23 _x26
  have h8 : ¬ p 1 6 := fun t => c2428 h t h6 _x15 _x25 _x27 _x26
  have h9 : p 2 6 := Classical.byContradiction (fun t => c623 h h1 h7 _x13 h3 _x21 t)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1341 h t h2 _x10 h8 _x21 h3)
  exact c1958 h h10 h0 h9 _x15 _x23 _x27
theorem c2809 (_x18 : p 2 7) (_x13 : p 1 7) (_x15 : p 2 4) (_x21 : ¬ p 3 6) (_x6 : p 0 6) (_x22 : ¬ p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 5 := fun t => c1954 h _x6 t _x27 _x18 _x15 _x24
  have h1 : ¬ p 1 6 := fun t => c2496 h _x13 t _x26 _x23 _x15 _x18
  have h2 : ¬ p 0 7 := fun t => c1968 h t _x6 _x26 _x23 _x15 _x18
  have h3 : ¬ p 1 5 := fun t => c2480 h _x13 t _x26 _x24 _x15 _x18
  exact c1413 h h2 h0 h3 h1 _x21 _x22
theorem c2810 (_x15 : p 2 4) (_x21 : ¬ p 3 6) (_x10 : ¬ p 1 4) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c2806 h t _x21 _x10 _x23 _x24 _x25 _x26 _x27
  have h1 : p 0 6 := Classical.byContradiction (fun t => c2801 h t _x10 _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h3 : p 1 7 := Classical.byContradiction (fun t => c2808 h t _x15 _x21 _x10 _x23 _x24 _x25 _x26 _x27)
  have h4 : ¬ p 1 2 := fun t => c2426 h h3 t _x15 _x24 _x26 _x27
  have h5 : ¬ p 0 1 := fun t => c1462 h h1 t h3 _x27 _x23 _x24
  have h6 : ¬ p 2 7 := fun t => c2809 h t h3 _x15 _x21 h1 h2 _x23 _x24 _x26 _x27
  have h7 : p 0 3 := Classical.byContradiction (fun t => c347 h h0 t h2 h6 h4 _x10)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c249 h h0 h5 h4 h6 h2 t)
  exact c1972 h h1 h7 h8 _x25 _x27 _x26
theorem c2811 (_x3 : p 0 3) (_x8 : ¬ p 1 2) (_x13 : p 1 7) (_x15 : ¬ p 2 4) (_x4 : ¬ p 0 4) (_x21 : ¬ p 3 6) (_x6 : p 0 6) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c1462 h _x6 t _x13 _x27 _x23 _x24
  have h1 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h2 : ¬ p 3 5 := fun t => c1976 h _x6 _x3 t _x27 _x25 _x24
  have h3 : ¬ p 3 4 := fun t => c1972 h _x6 _x3 t _x25 _x27 _x26
  have h4 : ¬ p 1 3 := fun t => c1396 h _x6 _x3 t _x13 _x27 _x26
  have h5 : p 2 5 := Classical.byContradiction (fun t => c21 h _x4 h0 h4 h2 t _x15)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c245 h t h0 _x8 _x15 h3 h1)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c129 h _x4 h0 _x8 t _x21 h3)
  exact c1960 h h6 _x6 h7 h5 _x23 _x25
theorem c2812 (_x8 : ¬ p 1 2) (_x13 : p 1 7) (_x21 : ¬ p 3 6) (_x10 : ¬ p 1 4) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c2801 h t _x10 _x23 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 0 1 := fun t => c1462 h h0 t _x13 _x27 _x23 _x24
  have h2 : ¬ p 2 4 := fun t => c2810 h t _x21 _x10 _x23 _x24 _x25 _x26 _x27
  have h3 : ¬ p 0 4 := fun t => c2806 h t _x21 _x10 _x23 _x24 _x25 _x26 _x27
  have h4 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h5 : ¬ p 0 3 := fun t => c2811 h t _x8 _x13 h2 h3 _x21 h0 _x23 _x24 _x25 _x26 _x27
  have h6 : p 2 7 := Classical.byContradiction (fun t => c267 h h5 h1 _x10 h2 t h4)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c227 h h3 h5 _x21 t _x8 _x10)
  have h8 : ¬ p 0 5 := fun t => c1948 h h0 t _x23 _x25 h6 h7
  have h9 : ¬ p 1 5 := fun t => c2474 h _x13 t _x23 _x24 h7 h6
  have h10 : p 3 4 := Classical.byContradiction (fun t => c103 h h8 h5 t h2 _x8 h9)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c97 h h8 h5 t h2 _x10 h9)
  exact c2572 h h7 h11 h10 _x25 _x27 _x26
theorem c2813 (_x13 : p 1 7) (_x21 : ¬ p 3 6) (_x10 : ¬ p 1 4) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c2810 h t _x21 _x10 _x23 _x24 _x25 _x26 _x27
  have h1 : ¬ p 0 4 := fun t => c2806 h t _x21 _x10 _x23 _x24 _x25 _x26 _x27
  have h2 : p 0 6 := Classical.byContradiction (fun t => c2801 h t _x10 _x23 _x24 _x25 _x26 _x27)
  have h3 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h4 : ¬ p 0 1 := fun t => c1462 h h2 t _x13 _x27 _x23 _x24
  have h5 : p 1 2 := Classical.byContradiction (fun t => c2812 h t _x13 _x21 _x10 _x23 _x24 _x25 _x26 _x27)
  have h6 : ¬ p 2 6 := fun t => c2438 h _x13 h5 t _x26 _x23 _x25
  have h7 : ¬ p 0 2 := fun t => c1012 h h2 t h5 _x13 _x27 _x26
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1797 h t h1 h0 h6 _x21 h3)
  have h9 : p 0 3 := Classical.byContradiction (fun t => c147 h t h4 _x10 h0 h6 _x21)
  have h10 : p 3 4 := Classical.byContradiction (fun t => c151 h h7 h4 _x10 t _x21 h6)
  exact c1970 h h8 h9 h10 _x24 _x26 _x27
theorem c2814 (_x3 : p 0 3) (_x11 : ¬ p 1 5) (_x21 : ¬ p 3 6) (_x10 : ¬ p 1 4) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h1 : ¬ p 2 4 := fun t => c2810 h t _x21 _x10 _x23 _x24 _x25 _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c2813 h t _x21 _x10 _x23 _x24 _x25 _x26 _x27
  have h3 : p 2 6 := Classical.byContradiction (fun t => c2325 h h2 _x10 h1 t _x21 h0)
  have h4 : ¬ p 0 4 := fun t => c2806 h t _x21 _x10 _x23 _x24 _x25 _x26 _x27
  have h5 : p 0 6 := Classical.byContradiction (fun t => c2801 h t _x10 _x23 _x24 _x25 _x26 _x27)
  have h6 : ¬ p 3 5 := fun t => c1976 h h5 _x3 t _x27 _x25 _x24
  have h7 : ¬ p 3 4 := fun t => c1972 h h5 _x3 t _x25 _x27 _x26
  have h8 : p 2 5 := Classical.byContradiction (fun t => c2249 h h2 _x10 h1 t h6 h0)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1273 h t h4 h7 h6 _x11 h2)
  exact c1960 h h9 h5 h3 h8 _x23 _x25
theorem c2815 (_x11 : ¬ p 1 5) (_x21 : ¬ p 3 6) (_x10 : ¬ p 1 4) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h1 : ¬ p 2 4 := fun t => c2810 h t _x21 _x10 _x23 _x24 _x25 _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c2813 h t _x21 _x10 _x23 _x24 _x25 _x26 _x27
  have h3 : p 2 6 := Classical.byContradiction (fun t => c2325 h h2 _x10 h1 t _x21 h0)
  have h4 : ¬ p 0 4 := fun t => c2806 h t _x21 _x10 _x23 _x24 _x25 _x26 _x27
  have h5 : p 0 6 := Classical.byContradiction (fun t => c2801 h t _x10 _x23 _x24 _x25 _x26 _x27)
  have h6 : ¬ p 0 3 := fun t => c2814 h t _x11 _x21 _x10 _x23 _x24 _x25 _x26 _x27
  have h7 : p 0 2 := Classical.byContradiction (fun t => c311 h h6 t h1 _x10 h2 h0)
  have h8 : ¬ p 2 5 := fun t => c1904 h h5 h7 t _x27 _x25 _x24
  have h9 : ¬ p 0 7 := fun t => c1906 h t h7 h3 _x24 _x23 _x27
  exact c889 h h9 h4 h1 h8 _x11 h2
theorem c2816 (_x21 : ¬ p 3 6) (_x10 : ¬ p 1 4) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c2801 h t _x10 _x23 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h2 : ¬ p 0 4 := fun t => c2806 h t _x21 _x10 _x23 _x24 _x25 _x26 _x27
  have h3 : ¬ p 2 4 := fun t => c2810 h t _x21 _x10 _x23 _x24 _x25 _x26 _x27
  have h4 : ¬ p 1 7 := fun t => c2813 h t _x21 _x10 _x23 _x24 _x25 _x26 _x27
  have h5 : p 2 6 := Classical.byContradiction (fun t => c2325 h h4 _x10 h3 t _x21 h1)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c2815 h t _x21 _x10 _x23 _x24 _x25 _x26 _x27)
  have h7 : ¬ p 0 1 := fun t => c1448 h h0 t h6 _x27 _x25 _x24
  have h8 : ¬ p 1 2 := fun t => c2436 h h6 t h5 _x24 _x25 _x27
  have h9 : p 2 3 := Classical.byContradiction (fun t => c281 h h2 h7 h4 h1 t h3)
  have h10 : p 0 3 := Classical.byContradiction (fun t => c345 h h2 t h1 h4 h8 h3)
  have h11 : ¬ p 2 7 := fun t => c1780 h h0 h10 h9 t _x25 _x24
  have h12 : ¬ p 3 4 := fun t => c2572 h h5 h9 t _x25 _x27 _x26
  exact c249 h h2 h7 h8 h11 h1 h12
theorem c2817 (_x3 : p 0 3) (_x13 : ¬ p 1 7) (_x10 : ¬ p 1 4) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c2816 h t _x10 _x23 _x24 _x25 _x26 _x27)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c2801 h t _x10 _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 0 7 := fun t => c1978 h t _x3 h0 _x24 _x23 _x27
  have h3 : ¬ p 0 5 := fun t => c1980 h t _x3 h0 _x24 _x25 _x27
  have h4 : ¬ p 3 5 := fun t => c1976 h h1 _x3 t _x27 _x25 _x24
  have h5 : ¬ p 3 4 := fun t => c1972 h h1 _x3 t _x25 _x27 _x26
  exact c1291 h h2 h3 h4 h5 _x10 _x13
theorem c2818 (_x13 : ¬ p 1 7) (_x15 : ¬ p 2 4) (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 4) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c2801 h t _x10 _x23 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h2 : ¬ p 0 3 := fun t => c2817 h t _x13 _x10 _x23 _x24 _x25 _x26 _x27
  have h3 : p 1 2 := Classical.byContradiction (fun t => c345 h _x4 h2 h1 _x13 t _x15)
  have h4 : p 0 2 := Classical.byContradiction (fun t => c311 h h2 t _x15 _x10 _x13 h1)
  have h5 : ¬ p 1 5 := fun t => c726 h h0 h4 h3 t _x23 _x24
  have h6 : ¬ p 2 5 := fun t => c1904 h h0 h4 t _x27 _x25 _x24
  have h7 : p 0 7 := Classical.byContradiction (fun t => c889 h t _x4 _x15 h6 h5 _x13)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c91 h _x4 h2 t h5 h6 _x15)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c2271 h _x13 h5 h6 _x15 t h1)
  exact c290 h h7 h4 h3 h8 h9 _x25
theorem c2819 (_x15 : ¬ p 2 4) (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 4) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c2816 h t _x10 _x23 _x24 _x25 _x26 _x27)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c2801 h t _x10 _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h3 : p 1 7 := Classical.byContradiction (fun t => c2818 h t _x15 _x4 _x10 _x23 _x24 _x25 _x26 _x27)
  have h4 : ¬ p 1 3 := fun t => c2510 h h3 t h0 _x26 _x23 _x25
  have h5 : ¬ p 0 1 := fun t => c1462 h h1 t h3 _x27 _x23 _x24
  have h6 : p 2 7 := Classical.byContradiction (fun t => c261 h _x4 h5 h4 h2 t _x15)
  have h7 : ¬ p 2 3 := fun t => c2578 h h6 t h0 _x24 _x23 _x27
  have h8 : ¬ p 0 2 := fun t => c1918 h h1 t h6 _x27 _x23 _x24
  have h9 : p 0 7 := Classical.byContradiction (fun t => c265 h t h5 _x10 _x15 h7 h2)
  have h10 : ¬ p 0 3 := fun t => c1982 h h9 t h0 _x26 _x23 _x25
  have h11 : ¬ p 1 5 := fun t => c1508 h h9 h1 _x24 _x23 t h3
  have h12 : ¬ p 3 5 := fun t => c2032 h h9 h1 h0 t _x23 _x25
  exact c71 h h10 h8 _x15 _x10 h11 h12
theorem c2820 (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 4) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c2816 h t _x10 _x23 _x24 _x25 _x26 _x27)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c2801 h t _x10 _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h3 : p 2 4 := Classical.byContradiction (fun t => c2819 h t _x4 _x10 _x23 _x24 _x25 _x26 _x27)
  have h4 : ¬ p 0 2 := fun t => c1900 h h1 t h3 _x25 _x27 _x26
  have h5 : ¬ p 2 3 := fun t => c2584 h h3 t h0 _x26 _x27 _x25
  have h6 : p 1 7 := Classical.byContradiction (fun t => c307 h _x4 h4 h5 h2 t _x10)
  have h7 : ¬ p 1 3 := fun t => c2510 h h6 t h0 _x26 _x23 _x25
  have h8 : ¬ p 1 2 := fun t => c2426 h h6 t h3 _x24 _x26 _x27
  have h9 : p 2 7 := Classical.byContradiction (fun t => c321 h _x4 h4 t h2 h7 _x10)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c349 h t _x4 _x10 h8 h5 h2)
  exact c1968 h h10 h1 _x26 _x23 h3 h9
theorem c2821 (_x13 : p 1 7) (_x15 : p 2 4) (_x10 : ¬ p 1 4) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c2820 h t _x10 _x23 _x24 _x25 _x26 _x27)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c2801 h t _x10 _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 2 7 := fun t => c1924 h h1 h0 _x15 t _x27 _x26
  have h3 : ¬ p 0 2 := fun t => c1900 h h1 t _x15 _x25 _x27 _x26
  have h4 : p 3 6 := Classical.byContradiction (fun t => c2816 h t _x10 _x23 _x24 _x25 _x26 _x27)
  have h5 : ¬ p 3 5 := fun t => c2012 h h1 h0 _x25 _x27 t h4
  have h6 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h7 : ¬ p 0 1 := fun t => c1462 h h1 t _x13 _x27 _x23 _x24
  have h8 : ¬ p 1 5 := fun t => c1480 h h1 h0 _x25 _x13 t _x26
  exact c511 h h3 h7 h8 h5 h6 h2
theorem c2822 (_x15 : p 2 4) (_x10 : ¬ p 1 4) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c2816 h t _x10 _x23 _x24 _x25 _x26 _x27)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c2801 h t _x10 _x23 _x24 _x25 _x26 _x27)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c2820 h t _x10 _x23 _x24 _x25 _x26 _x27)
  have h3 : ¬ p 3 5 := fun t => c2012 h h1 h2 _x25 _x27 t h0
  have h4 : ¬ p 0 3 := fun t => c1984 h h2 t h0 _x26 _x27 _x25
  have h5 : ¬ p 0 2 := fun t => c1900 h h1 t _x15 _x25 _x27 _x26
  have h6 : ¬ p 2 7 := fun t => c1924 h h1 h2 _x15 t _x27 _x26
  have h7 : ¬ p 2 3 := fun t => c2584 h _x15 t h0 _x26 _x27 _x25
  have h8 : ¬ p 1 7 := fun t => c2821 h t _x15 _x10 _x23 _x24 _x25 _x26 _x27
  have h9 : p 3 4 := Classical.byContradiction (fun t => c319 h h4 h5 h6 h8 _x10 t)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c559 h h4 h5 h6 h8 t h3)
  have h11 : ¬ p 0 5 := fun t => c2028 h h1 t _x27 _x25 h9 h0
  have h12 : ¬ p 0 1 := fun t => c1086 h h1 t h10 _x23 h9 h0
  exact c517 h h11 h12 h8 h6 h7 h3
theorem c2823 (_x13 : ¬ p 1 7) (_x15 : ¬ p 2 4) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x6 : p 0 6) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c311 h _x3 t _x15 _x10 _x13 _x22)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c2249 h _x13 _x10 _x15 t _x20 _x22)
  exact c1904 h _x6 h0 h1 _x27 _x25 _x24
theorem c2824 (_x10 : ¬ p 1 4) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h1 : p 0 6 := Classical.byContradiction (fun t => c2801 h t _x10 _x23 _x24 _x25 _x26 _x27)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c2816 h t _x10 _x23 _x24 _x25 _x26 _x27)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c2820 h t _x10 _x23 _x24 _x25 _x26 _x27)
  have h4 : ¬ p 0 3 := fun t => c1984 h h3 t h2 _x26 _x27 _x25
  have h5 : ¬ p 3 5 := fun t => c2012 h h1 h3 _x25 _x27 t h2
  have h6 : ¬ p 2 4 := fun t => c2822 h t _x10 _x23 _x24 _x25 _x26 _x27
  have h7 : p 1 7 := Classical.byContradiction (fun t => c2823 h t h6 h5 h4 h1 _x10 h0 _x24 _x25 _x27)
  have h8 : ¬ p 0 1 := fun t => c1462 h h1 t h7 _x27 _x23 _x24
  have h9 : p 2 7 := Classical.byContradiction (fun t => c267 h h4 h8 _x10 h6 t h0)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c27 h h4 h8 _x10 h6 t h5)
  exact c1936 h h1 h3 _x25 h9 h10 _x26
theorem c2825 (_x16 : p 2 5) (_x21 : p 3 6) (_x20 : ¬ p 3 5) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x6 : p 0 6) (_x10 : p 1 4) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c1984 h _x4 t _x21 _x26 _x27 _x25
  have h1 : ¬ p 1 7 := fun t => c1468 h _x6 _x4 _x10 t _x27 _x26
  have h2 : ¬ p 0 1 := fun t => c1444 h _x6 t _x10 _x25 _x27 _x26
  have h3 : ¬ p 2 3 := fun t => c2580 h _x16 t _x21 _x24 _x25 _x27
  have h4 : ¬ p 2 7 := fun t => c1936 h _x6 _x4 _x25 t _x16 _x26
  have h5 : ¬ p 0 2 := fun t => c1904 h _x6 t _x16 _x27 _x25 _x24
  have h6 : p 0 5 := Classical.byContradiction (fun t => c517 h t h2 h1 h4 h3 _x20)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c559 h h0 h5 h4 h1 t _x20)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c279 h h0 h2 h1 h4 _x15 t)
  exact c1168 h _x6 h6 h7 _x10 h8 _x21
theorem c2826 (_x21 : p 3 6) (_x20 : ¬ p 3 5) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x6 : p 0 6) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c2824 h t _x23 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 1 7 := fun t => c1468 h _x6 _x4 h0 t _x27 _x26
  have h2 : ¬ p 0 1 := fun t => c1444 h _x6 t h0 _x25 _x27 _x26
  have h3 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h4 : ¬ p 0 3 := fun t => c1984 h _x4 t _x21 _x26 _x27 _x25
  have h5 : ¬ p 2 5 := fun t => c2825 h t _x21 _x20 _x15 _x4 _x6 h0 _x24 _x25 _x26 _x27
  have h6 : p 0 2 := Classical.byContradiction (fun t => c523 h t h2 h1 h3 _x20 h5)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c519 h h4 h2 h1 t h5 _x20)
  exact c1920 h _x4 h6 h7 _x27 _x26 _x24
theorem c2827 (_x16 : ¬ p 2 5) (_x3 : ¬ p 0 3) (_x20 : ¬ p 3 5) (_x13 : ¬ p 1 7) (_x4 : p 0 4) (_x1 : ¬ p 0 1) (_x22 : ¬ p 3 7) (_x24 : p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c523 h t _x1 _x13 _x22 _x20 _x16)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c519 h _x3 _x1 _x13 t _x16 _x20)
  exact c1920 h _x4 h0 h1 _x27 _x26 _x24
theorem c2828 (_x3 : ¬ p 0 3) (_x21 : ¬ p 3 6) (_x20 : ¬ p 3 5) (_x13 : ¬ p 1 7) (_x4 : p 0 4) (_x1 : ¬ p 0 1) (_x6 : p 0 6) (_x22 : ¬ p 3 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c2827 h t _x3 _x20 _x13 _x4 _x1 _x22 _x24 _x26 _x27)
  have h1 : ¬ p 2 6 := fun t => c1940 h _x6 _x4 _x25 _x27 h0 t
  have h2 : ¬ p 2 7 := fun t => c1936 h _x6 _x4 _x25 t h0 _x26
  exact c619 h _x3 _x1 _x13 h2 h1 _x21
theorem c2829 (_x20 : ¬ p 3 5) (_x15 : ¬ p 2 4) (_x4 : p 0 4) (_x6 : p 0 6) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c2824 h t _x23 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 1 7 := fun t => c1468 h _x6 _x4 h0 t _x27 _x26
  have h2 : ¬ p 0 1 := fun t => c1444 h _x6 t h0 _x25 _x27 _x26
  have h3 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h4 : ¬ p 3 6 := fun t => c2826 h t _x20 _x15 _x4 _x6 _x23 _x24 _x25 _x26 _x27
  have h5 : p 0 3 := Classical.byContradiction (fun t => c2828 h t h4 _x20 h1 _x4 h2 _x6 h3 _x24 _x25 _x26 _x27)
  have h6 : ¬ p 3 4 := fun t => c1972 h _x6 h5 t _x25 _x27 _x26
  have h7 : p 0 2 := Classical.byContradiction (fun t => c283 h t h2 h1 h3 h6 _x15)
  have h8 : ¬ p 1 2 := fun t => c722 h _x6 h7 t h0 _x23 _x26
  have h9 : ¬ p 2 5 := fun t => c1904 h _x6 h7 t _x27 _x25 _x24
  have h10 : p 0 7 := Classical.byContradiction (fun t => c485 h t h2 h8 h9 _x20 h3)
  have h11 : p 1 5 := Classical.byContradiction (fun t => c2271 h h1 t h9 _x15 h6 h3)
  exact c1510 h h10 _x6 _x26 h11 h0 _x25
theorem c2830 (_x2 : p 0 2) (_x3 : ¬ p 0 3) (_x21 : ¬ p 3 6) (_x13 : ¬ p 1 7) (_x4 : p 0 4) (_x1 : ¬ p 0 1) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 7 := fun t => c1920 h _x4 _x2 t _x27 _x26 _x24
  have h1 : ¬ p 2 6 := fun t => c1912 h _x4 _x2 t _x26 _x27 _x25
  exact c619 h _x3 _x1 _x13 h0 h1 _x21
theorem c2831 (_x20 : p 3 5) (_x4 : p 0 4) (_x6 : p 0 6) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c2824 h t _x23 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 1 7 := fun t => c1468 h _x6 _x4 h0 t _x27 _x26
  have h2 : ¬ p 0 1 := fun t => c1444 h _x6 t h0 _x25 _x27 _x26
  have h3 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h4 : ¬ p 3 6 := fun t => c2012 h _x6 _x4 _x25 _x27 _x20 t
  have h5 : ¬ p 0 3 := fun t => c1976 h _x6 t _x20 _x27 _x25 _x24
  have h6 : ¬ p 0 2 := fun t => c2830 h t h5 h4 h1 _x4 h2 _x24 _x25 _x26 _x27
  have h7 : p 2 6 := Classical.byContradiction (fun t => c623 h h6 h2 h1 h3 h4 t)
  have h8 : ¬ p 1 2 := fun t => c2440 h h0 t h7 _x26 _x27 _x25
  have h9 : ¬ p 2 7 := fun t => c1928 h _x6 _x4 _x23 _x27 t h7
  have h10 : p 1 6 := Classical.byContradiction (fun t => c641 h h5 h6 h9 h1 t h4)
  have h11 : ¬ p 2 5 := fun t => c1940 h _x6 _x4 _x25 _x27 t h7
  have h12 : p 0 5 := Classical.byContradiction (fun t => c585 h t h5 h3 h1 h8 h11)
  exact c1500 h _x6 h12 _x27 _x25 h0 h10
theorem c2832 (_x4 : p 0 4) (_x6 : p 0 6) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c2824 h t _x23 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 0 1 := fun t => c1444 h _x6 t h0 _x25 _x27 _x26
  have h2 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h3 : ¬ p 1 7 := fun t => c1468 h _x6 _x4 h0 t _x27 _x26
  have h4 : ¬ p 3 5 := fun t => c2831 h t _x4 _x6 _x23 _x24 _x25 _x26 _x27
  have h5 : p 2 4 := Classical.byContradiction (fun t => c2829 h h4 t _x4 _x6 _x23 _x24 _x25 _x26 _x27)
  have h6 : ¬ p 0 2 := fun t => c1900 h _x6 t h5 _x25 _x27 _x26
  have h7 : ¬ p 2 7 := fun t => c1924 h _x6 _x4 h5 t _x27 _x26
  have h8 : p 2 5 := Classical.byContradiction (fun t => c523 h h6 h1 h3 h2 h4 t)
  have h9 : p 1 5 := Classical.byContradiction (fun t => c511 h h6 h1 t h4 h2 h7)
  have h10 : ¬ p 2 6 := fun t => c1940 h _x6 _x4 _x25 _x27 h8 t
  have h11 : ¬ p 0 7 := fun t => c1966 h t _x6 _x26 h8 h5 _x25
  have h12 : ¬ p 1 6 := fun t => c1484 h _x6 _x4 _x25 _x27 h9 t
  have h13 : p 3 6 := Classical.byContradiction (fun t => c623 h h6 h1 h3 h2 t h10)
  have h14 : p 1 3 := Classical.byContradiction (fun t => c633 h h11 h6 h10 h12 t h2)
  exact c2512 h h0 h14 h13 _x26 _x27 _x25
theorem c2833 (_x18 : ¬ p 2 7) (_x14 : ¬ p 2 3) (_x2 : ¬ p 0 2) (_x9 : ¬ p 1 3) (_x21 : p 3 6) (_x20 : ¬ p 3 5) (_x13 : ¬ p 1 7) (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x6 : p 0 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c277 h _x4 _x1 _x13 _x18 _x14 t)
  have h1 : p 0 5 := Classical.byContradiction (fun t => c557 h t _x2 _x18 _x13 _x9 _x20)
  exact c2028 h _x6 h1 _x27 _x25 h0 _x21
theorem c2834 (_x2 : ¬ p 0 2) (_x21 : p 3 6) (_x20 : ¬ p 3 5) (_x13 : ¬ p 1 7) (_x6 : p 0 6) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c2824 h t _x23 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 1 3 := fun t => c2512 h h0 t _x21 _x26 _x27 _x25
  have h2 : ¬ p 0 4 := fun t => c2832 h t _x6 _x23 _x24 _x25 _x26 _x27
  have h3 : ¬ p 0 1 := fun t => c1444 h _x6 t h0 _x25 _x27 _x26
  have h4 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h5 : p 2 5 := Classical.byContradiction (fun t => c523 h _x2 h3 _x13 h4 _x20 t)
  have h6 : ¬ p 2 3 := fun t => c2580 h h5 t _x21 _x24 _x25 _x27
  have h7 : p 2 4 := Classical.byContradiction (fun t => c281 h h2 h3 _x13 h4 h6 t)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c2833 h t h6 _x2 h1 _x21 _x20 _x13 h2 h3 _x6 _x25 _x27)
  have h9 : ¬ p 3 4 := fun t => c2594 h h8 h7 t _x21 _x26 _x27
  have h10 : ¬ p 1 2 := fun t => c2448 h h0 t h8 _x27 _x26 _x24
  exact c297 h h2 _x2 h10 _x13 h4 h9
theorem c2835 (_x21 : p 3 6) (_x20 : ¬ p 3 5) (_x13 : ¬ p 1 7) (_x6 : p 0 6) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c2832 h t _x6 _x23 _x24 _x25 _x26 _x27
  have h1 : p 1 4 := Classical.byContradiction (fun t => c2824 h t _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 0 1 := fun t => c1444 h _x6 t h1 _x25 _x27 _x26
  have h3 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h4 : ¬ p 1 3 := fun t => c2512 h h1 t _x21 _x26 _x27 _x25
  have h5 : p 0 2 := Classical.byContradiction (fun t => c2834 h t _x21 _x20 _x13 _x6 _x23 _x24 _x25 _x26 _x27)
  have h6 : ¬ p 2 4 := fun t => c1900 h _x6 h5 t _x25 _x27 _x26
  have h7 : ¬ p 2 7 := fun t => c1914 h _x6 h5 t _x25 _x23 _x26
  exact c261 h h0 h2 h4 h3 h7 h6
theorem c2836 (_x2 : p 0 2) (_x20 : ¬ p 3 5) (_x13 : ¬ p 1 7) (_x6 : p 0 6) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c2832 h t _x6 _x23 _x24 _x25 _x26 _x27
  have h1 : p 1 4 := Classical.byContradiction (fun t => c2824 h t _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 0 1 := fun t => c1444 h _x6 t h1 _x25 _x27 _x26
  have h3 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h4 : ¬ p 1 2 := fun t => c722 h _x6 _x2 t h1 _x23 _x26
  have h5 : ¬ p 2 4 := fun t => c1900 h _x6 _x2 t _x25 _x27 _x26
  have h6 : ¬ p 2 5 := fun t => c1904 h _x6 _x2 t _x27 _x25 _x24
  have h7 : p 0 3 := Classical.byContradiction (fun t => c345 h h0 t h3 _x13 h4 h5)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c9 h h0 h2 h4 h6 _x20 t)
  exact c1972 h _x6 h7 h8 _x25 _x27 _x26
theorem c2837 (_x20 : ¬ p 3 5) (_x13 : ¬ p 1 7) (_x6 : p 0 6) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c2824 h t _x23 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 0 1 := fun t => c1444 h _x6 t h0 _x25 _x27 _x26
  have h2 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h3 : ¬ p 3 6 := fun t => c2835 h t _x20 _x13 _x6 _x23 _x24 _x25 _x26 _x27
  have h4 : ¬ p 0 2 := fun t => c2836 h t _x20 _x13 _x6 _x23 _x24 _x25 _x26 _x27
  have h5 : p 2 5 := Classical.byContradiction (fun t => c523 h h4 h1 _x13 h2 _x20 t)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c623 h h4 h1 _x13 h2 h3 t)
  have h7 : ¬ p 1 2 := fun t => c2440 h h0 t h6 _x26 _x27 _x25
  have h8 : ¬ p 0 7 := fun t => c1960 h t _x6 h6 h5 _x23 _x25
  have h9 : ¬ p 1 6 := fun t => c2468 h t h0 _x25 _x27 h5 h6
  exact c625 h h8 h4 h7 h9 h3 h2
theorem c2838 (_x21 : ¬ p 3 6) (_x7 : ¬ p 0 7) (_x8 : ¬ p 1 2) (_x16 : p 2 5) (_x2 : ¬ p 0 2) (_x13 : ¬ p 1 7) (_x1 : ¬ p 0 1) (_x10 : p 1 4) (_x22 : ¬ p 3 7) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c623 h _x2 _x1 _x13 _x22 _x21 t)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c625 h _x7 _x2 _x8 t _x21 _x22)
  exact c2468 h h1 _x10 _x25 _x27 _x16 h0
theorem c2839 (_x8 : ¬ p 1 2) (_x16 : p 2 5) (_x2 : ¬ p 0 2) (_x20 : p 3 5) (_x13 : ¬ p 1 7) (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x6 : p 0 6) (_x10 : p 1 4) (_x22 : ¬ p 3 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c1976 h _x6 t _x20 _x27 _x25 _x24
  have h1 : p 3 4 := Classical.byContradiction (fun t => c297 h _x4 _x2 _x8 _x13 _x22 t)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c345 h _x4 h0 _x22 _x13 _x8 t)
  have h3 : ¬ p 0 7 := fun t => c2034 h t _x6 _x24 h1 _x20 _x27
  have h4 : p 3 6 := Classical.byContradiction (fun t => c2838 h t h3 _x8 _x16 _x2 _x13 _x1 _x10 _x22 _x25 _x27)
  have h5 : ¬ p 1 6 := fun t => c2540 h t _x10 _x25 _x27 _x20 h4
  have h6 : ¬ p 2 6 := fun t => c2612 h t h2 _x25 _x27 _x20 h4
  exact c635 h h0 _x2 h6 h5 _x13 _x22
theorem c2840 (_x16 : p 2 5) (_x2 : ¬ p 0 2) (_x13 : ¬ p 1 7) (_x6 : p 0 6) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c2837 h t _x13 _x6 _x23 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 0 3 := fun t => c1976 h _x6 t h0 _x27 _x25 _x24
  have h2 : ¬ p 0 4 := fun t => c2832 h t _x6 _x23 _x24 _x25 _x26 _x27
  have h3 : p 1 4 := Classical.byContradiction (fun t => c2824 h t _x23 _x24 _x25 _x26 _x27)
  have h4 : ¬ p 0 1 := fun t => c1444 h _x6 t h3 _x25 _x27 _x26
  have h5 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h6 : p 1 2 := Classical.byContradiction (fun t => c2839 h t _x16 _x2 h0 _x13 h2 h4 _x6 h3 h5 _x24 _x25 _x27)
  have h7 : ¬ p 2 7 := fun t => c2448 h h3 h6 t _x27 _x26 _x24
  have h8 : ¬ p 1 6 := fun t => c2432 h t h6 _x16 _x27 _x25 _x24
  have h9 : ¬ p 3 6 := fun t => c2068 h h3 h6 _x16 h0 t _x24
  exact c641 h h1 _x2 h7 _x13 h8 h9
theorem c2841 (_x8 : p 1 2) (_x2 : ¬ p 0 2) (_x13 : ¬ p 1 7) (_x6 : p 0 6) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h1 : p 3 5 := Classical.byContradiction (fun t => c2837 h t _x13 _x6 _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 0 3 := fun t => c1976 h _x6 t h1 _x27 _x25 _x24
  have h3 : ¬ p 2 5 := fun t => c2840 h t _x2 _x13 _x6 _x23 _x24 _x25 _x26 _x27
  have h4 : p 1 5 := Classical.byContradiction (fun t => c551 h h2 _x2 h3 t _x13 h0)
  have h5 : ¬ p 0 4 := fun t => c2832 h t _x6 _x23 _x24 _x25 _x26 _x27
  have h6 : p 1 4 := Classical.byContradiction (fun t => c2824 h t _x23 _x24 _x25 _x26 _x27)
  have h7 : ¬ p 0 1 := fun t => c1444 h _x6 t h6 _x25 _x27 _x26
  have h8 : ¬ p 2 3 := fun t => c2048 h h6 _x8 t h1 _x26 _x24
  have h9 : ¬ p 2 7 := fun t => c2448 h h6 _x8 t _x27 _x26 _x24
  have h10 : ¬ p 2 6 := fun t => c2440 h h6 _x8 t _x26 _x27 _x25
  have h11 : p 0 5 := Classical.byContradiction (fun t => c521 h t h7 _x13 h0 h8 h3)
  have h12 : p 3 4 := Classical.byContradiction (fun t => c277 h h5 h7 _x13 h9 h8 t)
  have h13 : p 3 6 := Classical.byContradiction (fun t => c623 h _x2 h7 _x13 h0 t h10)
  exact c1168 h _x6 h11 h4 h6 h12 h13
theorem c2842 (_x2 : ¬ p 0 2) (_x13 : ¬ p 1 7) (_x6 : p 0 6) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c2837 h t _x13 _x6 _x23 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 0 3 := fun t => c1976 h _x6 t h0 _x27 _x25 _x24
  have h2 : ¬ p 0 4 := fun t => c2832 h t _x6 _x23 _x24 _x25 _x26 _x27
  have h3 : p 1 4 := Classical.byContradiction (fun t => c2824 h t _x23 _x24 _x25 _x26 _x27)
  have h4 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h5 : ¬ p 2 5 := fun t => c2840 h t _x2 _x13 _x6 _x23 _x24 _x25 _x26 _x27
  have h6 : p 1 5 := Classical.byContradiction (fun t => c551 h h1 _x2 h5 t _x13 h4)
  have h7 : ¬ p 0 7 := fun t => c1506 h t _x6 _x24 h3 h6 _x27
  have h8 : ¬ p 1 2 := fun t => c2841 h t _x2 _x13 _x6 _x23 _x24 _x25 _x26 _x27
  have h9 : p 3 4 := Classical.byContradiction (fun t => c297 h h2 _x2 h8 _x13 h4 t)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c585 h t h1 h4 _x13 h8 h5)
  have h11 : p 2 4 := Classical.byContradiction (fun t => c345 h h2 h1 h4 _x13 h8 t)
  have h12 : ¬ p 1 3 := fun t => c1166 h _x6 h10 h6 t h9 _x24
  have h13 : ¬ p 3 6 := fun t => c1168 h _x6 h10 h6 h3 h9 t
  have h14 : ¬ p 2 6 := fun t => c784 h _x6 h10 h6 h3 h11 t
  exact c637 h h7 _x2 h14 h13 h12 _x13
theorem c2843 (_x13 : ¬ p 1 7) (_x6 : p 0 6) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c2832 h t _x6 _x23 _x24 _x25 _x26 _x27
  have h1 : p 1 4 := Classical.byContradiction (fun t => c2824 h t _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h3 : p 3 5 := Classical.byContradiction (fun t => c2837 h t _x13 _x6 _x23 _x24 _x25 _x26 _x27)
  have h4 : ¬ p 0 3 := fun t => c1976 h _x6 t h3 _x27 _x25 _x24
  have h5 : p 0 2 := Classical.byContradiction (fun t => c2842 h t _x13 _x6 _x23 _x24 _x25 _x26 _x27)
  have h6 : ¬ p 1 2 := fun t => c722 h _x6 h5 t h1 _x23 _x26
  have h7 : ¬ p 2 4 := fun t => c1900 h _x6 h5 t _x25 _x27 _x26
  exact c345 h h0 h4 h2 _x13 h6 h7
theorem c2844 (_x2 : p 0 2) (_x6 : p 0 6) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c2824 h t _x23 _x24 _x25 _x26 _x27)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c2843 h t _x6 _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 0 5 := fun t => c1498 h _x6 t _x27 h1 h0 _x24
  have h3 : ¬ p 0 7 := fun t => c1512 h t _x6 _x26 _x23 h0 h1
  have h4 : ¬ p 0 1 := fun t => c1444 h _x6 t h0 _x25 _x27 _x26
  have h5 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h6 : ¬ p 1 2 := fun t => c722 h _x6 _x2 t h0 _x23 _x26
  have h7 : ¬ p 2 5 := fun t => c1904 h _x6 _x2 t _x27 _x25 _x24
  have h8 : p 3 5 := Classical.byContradiction (fun t => c485 h h3 h4 h6 h7 t h5)
  have h9 : p 1 3 := Classical.byContradiction (fun t => c593 h h3 h2 h7 h6 t h5)
  exact c2502 h h1 h9 h8 _x26 _x24 _x25
theorem c2845 (_x20 : p 3 5) (_x8 : ¬ p 1 2) (_x6 : p 0 6) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c2844 h t _x6 _x23 _x24 _x25 _x26 _x27
  have h1 : p 1 4 := Classical.byContradiction (fun t => c2824 h t _x23 _x24 _x25 _x26 _x27)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c2843 h t _x6 _x23 _x24 _x25 _x26 _x27)
  have h3 : ¬ p 0 5 := fun t => c1498 h _x6 t _x27 h2 h1 _x24
  have h4 : ¬ p 0 7 := fun t => c1512 h t _x6 _x26 _x23 h1 h2
  have h5 : ¬ p 0 1 := fun t => c1444 h _x6 t h1 _x25 _x27 _x26
  have h6 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h7 : ¬ p 3 6 := fun t => c2530 h h2 h1 _x24 t _x20 _x27
  have h8 : ¬ p 1 3 := fun t => c2502 h h2 t _x20 _x26 _x24 _x25
  have h9 : p 1 6 := Classical.byContradiction (fun t => c625 h h4 h0 _x8 t h7 h6)
  have h10 : p 2 6 := Classical.byContradiction (fun t => c601 h h4 h5 _x8 t h7 h6)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c593 h h4 h3 t _x8 h8 h6)
  exact c2468 h h9 h1 _x25 _x27 h11 h10
theorem c2846 (_x8 : ¬ p 1 2) (_x6 : p 0 6) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c2824 h t _x23 _x24 _x25 _x26 _x27)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c2843 h t _x6 _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 0 5 := fun t => c1498 h _x6 t _x27 h1 h0 _x24
  have h3 : ¬ p 0 7 := fun t => c1512 h t _x6 _x26 _x23 h0 h1
  have h4 : ¬ p 0 1 := fun t => c1444 h _x6 t h0 _x25 _x27 _x26
  have h5 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h6 : ¬ p 3 5 := fun t => c2845 h t _x8 _x6 _x23 _x24 _x25 _x26 _x27
  have h7 : p 2 5 := Classical.byContradiction (fun t => c485 h h3 h4 _x8 t h6 h5)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c489 h h2 h4 _x8 t h5 h6)
  exact c2462 h h1 h0 _x24 _x26 h7 h8
theorem c2847 (_x6 : p 0 6) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c2824 h t _x23 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h2 : ¬ p 0 4 := fun t => c2832 h t _x6 _x23 _x24 _x25 _x26 _x27
  have h3 : p 1 7 := Classical.byContradiction (fun t => c2843 h t _x6 _x23 _x24 _x25 _x26 _x27)
  have h4 : ¬ p 0 7 := fun t => c1512 h t _x6 _x26 _x23 h0 h3
  have h5 : p 1 2 := Classical.byContradiction (fun t => c2846 h t _x6 _x23 _x24 _x25 _x26 _x27)
  have h6 : ¬ p 2 4 := fun t => c2426 h h3 h5 t _x24 _x26 _x27
  have h7 : ¬ p 2 6 := fun t => c2440 h h0 h5 t _x26 _x27 _x25
  have h8 : ¬ p 2 5 := fun t => c2430 h h3 h5 t _x26 _x24 _x25
  have h9 : p 3 5 := Classical.byContradiction (fun t => c1721 h h4 h2 h6 h8 t h1)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c1797 h h4 h2 h6 h7 t h1)
  exact c2530 h h3 h0 _x24 h10 h9 _x27
theorem c2848 (_x20 : p 3 5) (_x8 : p 1 2) (_x13 : p 1 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c2824 h t _x23 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 2 6 := fun t => c2440 h h0 _x8 t _x26 _x27 _x25
  have h2 : ¬ p 2 7 := fun t => c2448 h h0 _x8 t _x27 _x26 _x24
  have h3 : ¬ p 2 4 := fun t => c2426 h _x13 _x8 t _x24 _x26 _x27
  have h4 : ¬ p 0 6 := fun t => c2847 h t _x23 _x24 _x25 _x26 _x27
  have h5 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h6 : ¬ p 3 6 := fun t => c2530 h _x13 h0 _x24 t _x20 _x27
  have h7 : ¬ p 1 3 := fun t => c2502 h _x13 t _x20 _x26 _x24 _x25
  have h8 : p 0 4 := Classical.byContradiction (fun t => c1799 h h4 t h3 h2 h5 h6)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c607 h h4 t h7 h5 h2 h1)
  exact c1464 h h8 h9 _x13 _x27 _x26 _x24
theorem c2849 (_x8 : p 1 2) (_x13 : p 1 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c2847 h t _x23 _x24 _x25 _x26 _x27
  have h1 : p 1 4 := Classical.byContradiction (fun t => c2824 h t _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h3 : ¬ p 2 7 := fun t => c2448 h h1 _x8 t _x27 _x26 _x24
  have h4 : ¬ p 2 6 := fun t => c2440 h h1 _x8 t _x26 _x27 _x25
  have h5 : ¬ p 2 5 := fun t => c2430 h _x13 _x8 t _x26 _x24 _x25
  have h6 : ¬ p 3 5 := fun t => c2848 h t _x8 _x13 _x23 _x24 _x25 _x26 _x27
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1887 h t h0 h4 h5 h6 h2)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c1875 h h0 t h6 h2 h3 h4)
  exact c1496 h h7 h8 _x26 _x24 h1 _x13
theorem c2850 (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x13 : p 1 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c2849 h t _x13 _x23 _x24 _x25 _x26 _x27
  have h1 : ¬ p 0 6 := fun t => c2847 h t _x23 _x24 _x25 _x26 _x27
  have h2 : p 1 4 := Classical.byContradiction (fun t => c2824 h t _x23 _x24 _x25 _x26 _x27)
  have h3 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h4 : p 0 5 := Classical.byContradiction (fun t => c1875 h h1 t _x20 h3 _x18 _x17)
  have h5 : ¬ p 0 7 := fun t => c1496 h t h4 _x26 _x24 h2 _x13
  have h6 : ¬ p 0 1 := fun t => c1460 h h4 t _x13 _x25 _x24 _x26
  have h7 : p 1 3 := Classical.byContradiction (fun t => c665 h h5 h1 _x17 h0 t h3)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c603 h h1 h6 h0 _x18 h3 t)
  exact c2506 h _x13 h7 h8 _x24 _x23 _x27
theorem c2851 (_x17 : ¬ p 2 6) (_x20 : ¬ p 3 5) (_x13 : p 1 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c2849 h t _x13 _x23 _x24 _x25 _x26 _x27
  have h1 : ¬ p 0 6 := fun t => c2847 h t _x23 _x24 _x25 _x26 _x27
  have h2 : p 1 4 := Classical.byContradiction (fun t => c2824 h t _x23 _x24 _x25 _x26 _x27)
  have h3 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h4 : p 2 7 := Classical.byContradiction (fun t => c2850 h t _x17 _x20 _x13 _x23 _x24 _x25 _x26 _x27)
  have h5 : ¬ p 2 5 := fun t => c2462 h _x13 h2 _x24 _x26 t h4
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1887 h t h1 _x17 h5 _x20 h3)
  have h7 : ¬ p 0 1 := fun t => c1442 h h6 t h2 _x24 _x26 _x27
  have h8 : p 1 3 := Classical.byContradiction (fun t => c377 h h1 h7 t _x20 h5 _x17)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c365 h h1 h7 h0 h5 _x20 t)
  exact c2506 h _x13 h8 h9 _x24 _x23 _x27
theorem c2852 (_x7 : p 0 7) (_x18 : ¬ p 2 7) (_x20 : ¬ p 3 5) (_x8 : ¬ p 1 2) (_x13 : p 1 7) (_x10 : p 1 4) (_x22 : ¬ p 3 7) (_x24 : p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c1442 h _x7 t _x10 _x24 _x26 _x27
  have h1 : ¬ p 0 5 := fun t => c1496 h _x7 t _x26 _x24 _x10 _x13
  exact c489 h h1 h0 _x8 _x18 _x22 _x20
theorem c2853 (_x20 : ¬ p 3 5) (_x13 : p 1 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c2849 h t _x13 _x23 _x24 _x25 _x26 _x27
  have h1 : p 1 4 := Classical.byContradiction (fun t => c2824 h t _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h3 : p 2 6 := Classical.byContradiction (fun t => c2851 h t _x20 _x13 _x23 _x24 _x25 _x26 _x27)
  have h4 : ¬ p 2 5 := fun t => c2458 h _x13 h1 _x24 h3 t _x27
  have h5 : ¬ p 2 4 := fun t => c2450 h _x13 h1 t h3 _x26 _x27
  have h6 : ¬ p 2 7 := fun t => c2454 h _x13 h1 _x23 _x26 h3 t
  have h7 : ¬ p 0 7 := fun t => c2852 h t h6 _x20 h0 _x13 h1 h2 _x24 _x26 _x27
  have h8 : p 0 4 := Classical.byContradiction (fun t => c1721 h h7 t h5 h4 _x20 h2)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c485 h h7 t h0 h4 _x20 h2)
  exact c1464 h h8 h9 _x13 _x27 _x26 _x24
theorem c2854 (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x21 : ¬ p 3 6) (_x8 : ¬ p 1 2) (_x13 : p 1 7) (_x6 : ¬ p 0 6) (_x10 : p 1 4) (_x22 : ¬ p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 5 := fun t => c2458 h _x13 _x10 _x24 _x17 t _x27
  have h1 : ¬ p 2 7 := fun t => c2454 h _x13 _x10 _x23 _x26 _x17 t
  have h2 : p 0 5 := Classical.byContradiction (fun t => c1871 h _x6 t h0 h1 _x22 _x21)
  have h3 : p 0 7 := Classical.byContradiction (fun t => c669 h t _x6 _x21 _x9 _x8 h1)
  exact c1496 h h3 h2 _x26 _x24 _x10 _x13
theorem c2855 (_x9 : ¬ p 1 3) (_x21 : ¬ p 3 6) (_x27 : p 5 7) (_x8 : ¬ p 1 2) (_x13 : p 1 7) (_x6 : ¬ p 0 6) (_x10 : p 1 4) (_x22 : ¬ p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 2 6 := fun t => c2854 h t _x9 _x21 _x8 _x13 _x6 _x10 _x22 _x23 _x24 _x26 _x27
  have h1 : p 0 7 := Classical.byContradiction (fun t => c665 h t _x6 h0 _x8 _x9 _x22)
  have h2 : ¬ p 0 1 := fun t => c1442 h h1 t _x10 _x24 _x26 _x27
  have h3 : ¬ p 0 5 := fun t => c1496 h h1 t _x26 _x24 _x10 _x13
  have h4 : p 2 7 := Classical.byContradiction (fun t => c603 h _x6 h2 _x8 t _x22 _x21)
  have h5 : p 2 5 := Classical.byContradiction (fun t => c473 h _x6 h3 t _x8 _x9 _x21)
  exact c2462 h _x13 _x10 _x24 _x26 h5 h4
theorem c2856 (_x13 : p 1 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c2847 h t _x23 _x24 _x25 _x26 _x27
  have h1 : p 1 4 := Classical.byContradiction (fun t => c2824 h t _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h3 : ¬ p 1 2 := fun t => c2849 h t _x13 _x23 _x24 _x25 _x26 _x27
  have h4 : p 3 5 := Classical.byContradiction (fun t => c2853 h t _x13 _x23 _x24 _x25 _x26 _x27)
  have h5 : ¬ p 3 6 := fun t => c2530 h _x13 h1 _x24 t h4 _x27
  have h6 : ¬ p 1 3 := fun t => c2502 h _x13 t h4 _x26 _x24 _x25
  exact c2855 h h6 h5 _x27 h3 _x13 h0 h1 h2 _x23 _x24 _x26
theorem c2857 (_x17 : ¬ p 2 6) (_x20 : p 3 5) (_x9 : ¬ p 1 3) (_x8 : ¬ p 1 2) (_x13 : ¬ p 1 7) (_x6 : ¬ p 0 6) (_x22 : ¬ p 3 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c657 h _x6 t _x22 _x13 _x8 _x17)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c665 h t _x6 _x17 _x8 _x9 _x22)
  exact c1974 h h1 h0 _x20 _x26 _x24 _x25
theorem c2858 (_x20 : p 3 5) (_x9 : ¬ p 1 3) (_x21 : ¬ p 3 6) (_x8 : ¬ p 1 2) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h1 : ¬ p 1 7 := fun t => c2856 h t _x23 _x24 _x25 _x26 _x27
  have h2 : ¬ p 0 6 := fun t => c2847 h t _x23 _x24 _x25 _x26 _x27
  have h3 : p 0 2 := Classical.byContradiction (fun t => c627 h h2 t _x8 h1 h0 _x21)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c2824 h t _x23 _x24 _x25 _x26 _x27)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c2857 h t _x20 _x9 _x8 h1 h2 h0 _x24 _x25 _x26)
  have h6 : ¬ p 2 3 := fun t => c2576 h h5 t _x20 _x27 _x25 _x24
  have h7 : ¬ p 0 1 := fun t => c692 h h3 t h4 _x23 _x26 h5
  have h8 : ¬ p 0 4 := fun t => c1912 h t h3 h5 _x26 _x27 _x25
  have h9 : ¬ p 0 7 := fun t => c1906 h t h3 h5 _x24 _x23 _x27
  have h10 : ¬ p 0 5 := fun t => c1908 h t h3 h5 _x24 _x25 _x27
  have h11 : p 2 5 := Classical.byContradiction (fun t => c595 h h9 h10 t h6 _x9 h1)
  have h12 : p 2 4 := Classical.byContradiction (fun t => c281 h h8 h7 h1 h0 h6 t)
  exact c2739 h h9 h2 _x9 h4 h11 h6 h12 _x21 _x24 _x25 _x26 _x27
theorem c2859 (_x17 : p 2 6) (_x20 : ¬ p 3 5) (_x21 : ¬ p 3 6) (_x8 : ¬ p 1 2) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h1 : ¬ p 1 7 := fun t => c2856 h t _x23 _x24 _x25 _x26 _x27
  have h2 : ¬ p 0 6 := fun t => c2847 h t _x23 _x24 _x25 _x26 _x27
  have h3 : p 0 2 := Classical.byContradiction (fun t => c627 h h2 t _x8 h1 h0 _x21)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c2824 h t _x23 _x24 _x25 _x26 _x27)
  have h5 : ¬ p 0 1 := fun t => c692 h h3 t h4 _x23 _x26 _x17
  have h6 : ¬ p 0 7 := fun t => c1906 h t h3 _x17 _x24 _x23 _x27
  have h7 : ¬ p 0 5 := fun t => c1908 h t h3 _x17 _x24 _x25 _x27
  have h8 : p 2 7 := Classical.byContradiction (fun t => c603 h h2 h5 _x8 t h0 _x21)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c1417 h h6 h7 _x20 _x21 t h1)
  exact c2456 h h9 h4 _x23 _x27 h8 _x17
theorem c2860 (_x9 : ¬ p 1 3) (_x21 : ¬ p 3 6) (_x8 : ¬ p 1 2) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h1 : ¬ p 1 7 := fun t => c2856 h t _x23 _x24 _x25 _x26 _x27
  have h2 : ¬ p 0 6 := fun t => c2847 h t _x23 _x24 _x25 _x26 _x27
  have h3 : p 0 2 := Classical.byContradiction (fun t => c627 h h2 t _x8 h1 h0 _x21)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c2824 h t _x23 _x24 _x25 _x26 _x27)
  have h5 : ¬ p 3 5 := fun t => c2858 h t _x9 _x21 _x8 _x23 _x24 _x25 _x26 _x27
  have h6 : ¬ p 2 6 := fun t => c2859 h t h5 _x21 _x8 _x23 _x24 _x25 _x26 _x27
  have h7 : p 0 3 := Classical.byContradiction (fun t => c657 h h2 t h0 h1 _x8 h6)
  have h8 : p 0 7 := Classical.byContradiction (fun t => c665 h t h2 h6 _x8 _x9 h0)
  have h9 : ¬ p 3 4 := fun t => c1970 h h8 h7 t _x24 _x26 _x27
  have h10 : ¬ p 0 1 := fun t => c1442 h h8 t h4 _x24 _x26 _x27
  have h11 : ¬ p 2 4 := fun t => c1898 h h8 h3 t _x24 _x26 _x27
  exact c125 h h2 h10 _x8 h11 h9 _x21
theorem c2861 (_x20 : ¬ p 3 5) (_x21 : ¬ p 3 6) (_x8 : ¬ p 1 2) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c2860 h t _x21 _x8 _x23 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h2 : ¬ p 1 7 := fun t => c2856 h t _x23 _x24 _x25 _x26 _x27
  have h3 : ¬ p 0 6 := fun t => c2847 h t _x23 _x24 _x25 _x26 _x27
  have h4 : p 0 2 := Classical.byContradiction (fun t => c627 h h3 t _x8 h2 h1 _x21)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c2824 h t _x23 _x24 _x25 _x26 _x27)
  have h6 : ¬ p 2 6 := fun t => c2859 h t _x20 _x21 _x8 _x23 _x24 _x25 _x26 _x27
  have h7 : p 0 3 := Classical.byContradiction (fun t => c657 h h3 t h1 h2 _x8 h6)
  have h8 : ¬ p 2 7 := fun t => c324 h h7 h4 t _x25 h5 h0
  have h9 : ¬ p 0 5 := fun t => c1228 h t h7 h0 h5 _x25 _x27
  exact c1875 h h3 h9 _x20 h1 h8 h6
theorem c2862 (_x3 : p 0 3) (_x20 : p 3 5) (_x9 : p 1 3) (_x2 : p 0 2) (_x21 : ¬ p 3 6) (_x8 : ¬ p 1 2) (_x6 : ¬ p 0 6) (_x10 : p 1 4) (_x22 : ¬ p 3 7) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c1200 h _x3 t _x10 _x25 _x27 _x20
  have h1 : ¬ p 2 7 := fun t => c324 h _x3 _x2 t _x25 _x10 _x9
  exact c603 h _x6 h0 _x8 h1 _x22 _x21
theorem c2863 (_x21 : ¬ p 3 6) (_x8 : ¬ p 1 2) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c2856 h t _x23 _x24 _x25 _x26 _x27
  have h1 : ¬ p 0 6 := fun t => c2847 h t _x23 _x24 _x25 _x26 _x27
  have h2 : p 1 4 := Classical.byContradiction (fun t => c2824 h t _x23 _x24 _x25 _x26 _x27)
  have h3 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h4 : p 0 2 := Classical.byContradiction (fun t => c627 h h1 t _x8 h0 h3 _x21)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c2860 h t _x21 _x8 _x23 _x24 _x25 _x26 _x27)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c2861 h t _x21 _x8 _x23 _x24 _x25 _x26 _x27)
  have h7 : ¬ p 1 6 := fun t => c2504 h t h5 h6 _x27 _x25 _x24
  have h8 : ¬ p 0 3 := fun t => c2862 h t h6 h5 h4 _x21 _x8 h1 h2 h3 _x25 _x27
  have h9 : p 2 7 := Classical.byContradiction (fun t => c659 h h1 h8 h3 t _x8 h7)
  have h10 : ¬ p 2 4 := fun t => c2236 h h2 h5 h6 _x27 h9 t
  have h11 : ¬ p 2 3 := fun t => c2574 h h9 t h6 _x26 _x24 _x25
  have h12 : ¬ p 0 1 := fun t => c812 h h4 t h2 _x23 _x27 h9
  have h13 : ¬ p 0 4 := fun t => c1920 h t h4 h9 _x27 _x26 _x24
  exact c281 h h13 h12 h0 h3 h11 h10
theorem c2864 (_x20 : p 3 5) (_x8 : ¬ p 1 2) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c2824 h t _x23 _x24 _x25 _x26 _x27)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c2863 h t _x8 _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 1 3 := fun t => c2512 h h0 t h1 _x26 _x27 _x25
  have h3 : ¬ p 1 7 := fun t => c2856 h t _x23 _x24 _x25 _x26 _x27
  have h4 : ¬ p 0 6 := fun t => c2847 h t _x23 _x24 _x25 _x26 _x27
  have h5 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h6 : p 2 6 := Classical.byContradiction (fun t => c2857 h t _x20 h2 _x8 h3 h4 h5 _x24 _x25 _x26)
  have h7 : ¬ p 1 6 := fun t => c2540 h t h0 _x25 _x27 _x20 h1
  have h8 : ¬ p 2 4 := fun t => c2612 h h6 t _x25 _x27 _x20 h1
  have h9 : ¬ p 2 7 := fun t => c2632 h t h6 h1 _x20 _x23 _x25
  have h10 : p 0 2 := Classical.byContradiction (fun t => c643 h h4 t h9 h5 h2 h7)
  have h11 : p 0 4 := Classical.byContradiction (fun t => c963 h h4 t h8 h9 h3 h7)
  exact c1552 h h11 h10 h6 h1 _x20 _x23
theorem c2865 (_x12 : ¬ p 1 6) (_x18 : ¬ p 2 7) (_x20 : ¬ p 3 5) (_x21 : p 3 6) (_x8 : ¬ p 1 2) (_x13 : ¬ p 1 7) (_x6 : ¬ p 0 6) (_x22 : ¬ p 3 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c1419 h _x6 t _x20 _x22 _x13 _x12)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c659 h _x6 t _x22 _x18 _x8 _x12)
  exact c1980 h h0 h1 _x21 _x24 _x25 _x27
theorem c2866 (_x3 : p 0 3) (_x15 : ¬ p 2 4) (_x2 : p 0 2) (_x8 : ¬ p 1 2) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c2864 h t _x8 _x23 _x24 _x25 _x26 _x27
  have h1 : p 3 6 := Classical.byContradiction (fun t => c2863 h t _x8 _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h3 : ¬ p 0 7 := fun t => c1978 h t _x3 h1 _x24 _x23 _x27
  have h4 : ¬ p 0 4 := fun t => c1984 h t _x3 h1 _x26 _x27 _x25
  have h5 : ¬ p 2 5 := fun t => c1544 h _x3 _x2 t _x23 _x24 h1
  exact c1721 h h3 h4 _x15 h5 h0 h2
theorem c2867 (_x15 : ¬ p 2 4) (_x18 : ¬ p 2 7) (_x2 : p 0 2) (_x8 : ¬ p 1 2) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c2824 h t _x23 _x24 _x25 _x26 _x27)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c2863 h t _x8 _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 1 3 := fun t => c2512 h h0 t h1 _x26 _x27 _x25
  have h3 : ¬ p 1 7 := fun t => c2856 h t _x23 _x24 _x25 _x26 _x27
  have h4 : ¬ p 0 6 := fun t => c2847 h t _x23 _x24 _x25 _x26 _x27
  have h5 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h6 : ¬ p 0 3 := fun t => c2866 h t _x15 _x2 _x8 _x23 _x24 _x25 _x26 _x27
  have h7 : p 2 6 := Classical.byContradiction (fun t => c647 h h4 h6 h2 h3 _x18 t)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c345 h t h6 h5 h3 _x8 _x15)
  exact c1912 h h8 _x2 h7 _x26 _x27 _x25
theorem c2868 (_x18 : ¬ p 2 7) (_x2 : p 0 2) (_x8 : ¬ p 1 2) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c2864 h t _x8 _x23 _x24 _x25 _x26 _x27
  have h1 : p 3 6 := Classical.byContradiction (fun t => c2863 h t _x8 _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 1 7 := fun t => c2856 h t _x23 _x24 _x25 _x26 _x27
  have h3 : ¬ p 0 6 := fun t => c2847 h t _x23 _x24 _x25 _x26 _x27
  have h4 : p 1 4 := Classical.byContradiction (fun t => c2824 h t _x23 _x24 _x25 _x26 _x27)
  have h5 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h6 : p 1 6 := Classical.byContradiction (fun t => c2865 h t _x18 h0 h1 _x8 h2 h3 h5 _x24 _x25 _x27)
  have h7 : p 2 4 := Classical.byContradiction (fun t => c2867 h t _x18 _x2 _x8 _x23 _x24 _x25 _x26 _x27)
  have h8 : ¬ p 0 1 := fun t => c720 h _x2 t h6 _x26 _x23 h7
  have h9 : ¬ p 0 5 := fun t => c736 h t _x2 h7 h4 h6 _x26
  have h10 : ¬ p 2 3 := fun t => c2584 h h7 t h1 _x26 _x27 _x25
  exact c517 h h9 h8 h2 _x18 h10 h0
theorem c2869 (_x2 : p 0 2) (_x8 : ¬ p 1 2) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c2864 h t _x8 _x23 _x24 _x25 _x26 _x27
  have h1 : p 3 6 := Classical.byContradiction (fun t => c2863 h t _x8 _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 1 7 := fun t => c2856 h t _x23 _x24 _x25 _x26 _x27
  have h3 : ¬ p 0 6 := fun t => c2847 h t _x23 _x24 _x25 _x26 _x27
  have h4 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h5 : p 2 7 := Classical.byContradiction (fun t => c2868 h t _x2 _x8 _x23 _x24 _x25 _x26 _x27)
  have h6 : ¬ p 0 3 := fun t => c1848 h t _x2 h5 _x27 _x26 h1
  have h7 : ¬ p 0 5 := fun t => c1916 h t _x2 h5 _x25 _x24 _x26
  have h8 : ¬ p 2 3 := fun t => c2578 h h5 t h1 _x24 _x23 _x27
  have h9 : p 2 6 := Classical.byContradiction (fun t => c657 h h3 h6 h4 h2 _x8 t)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c599 h t h7 h0 h8 _x8 h2)
  exact c1906 h h10 _x2 h9 _x24 _x23 _x27
theorem c2870 (_x18 : p 2 7) (_x17 : p 2 6) (_x2 : ¬ p 0 2) (_x21 : p 3 6) (_x13 : ¬ p 1 7) (_x6 : ¬ p 0 6) (_x10 : p 1 4) (_x22 : ¬ p 3 7) (_x23 : p 4 5) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c2578 h _x18 t _x21 _x24 _x23 _x27
  have h1 : ¬ p 1 6 := fun t => c2456 h t _x10 _x23 _x27 _x18 _x17
  exact c631 h _x6 _x2 h0 _x22 _x13 h1
theorem c2871 (_x8 : ¬ p 1 2) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c2856 h t _x23 _x24 _x25 _x26 _x27
  have h1 : ¬ p 0 6 := fun t => c2847 h t _x23 _x24 _x25 _x26 _x27
  have h2 : p 1 4 := Classical.byContradiction (fun t => c2824 h t _x23 _x24 _x25 _x26 _x27)
  have h3 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h4 : p 3 6 := Classical.byContradiction (fun t => c2863 h t _x8 _x23 _x24 _x25 _x26 _x27)
  have h5 : ¬ p 3 5 := fun t => c2864 h t _x8 _x23 _x24 _x25 _x26 _x27
  have h6 : ¬ p 0 2 := fun t => c2869 h t _x8 _x23 _x24 _x25 _x26 _x27
  have h7 : p 0 5 := Classical.byContradiction (fun t => c537 h t h6 _x8 h0 h3 h5)
  have h8 : ¬ p 0 3 := fun t => c1980 h h7 t h4 _x24 _x25 _x27
  have h9 : p 2 6 := Classical.byContradiction (fun t => c657 h h1 h8 h3 h0 _x8 t)
  have h10 : ¬ p 2 7 := fun t => c2870 h t h9 h6 h4 h0 h1 h2 h3 _x23 _x24 _x27
  have h11 : p 1 6 := Classical.byContradiction (fun t => c2865 h t h10 h5 h4 _x8 h0 h1 h3 _x24 _x25 _x27)
  have h12 : ¬ p 0 7 := fun t => c1494 h t h7 _x26 h11 h2 _x25
  have h13 : ¬ p 2 5 := fun t => c2468 h h11 h2 _x25 _x27 t h9
  exact c583 h h12 h8 h5 h13 _x8 h0
theorem c2872 (_x21 : p 3 6) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c2824 h t _x23 _x24 _x25 _x26 _x27)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c2871 h t _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 2 6 := fun t => c2440 h h0 h1 t _x26 _x27 _x25
  have h3 : ¬ p 2 7 := fun t => c2448 h h0 h1 t _x27 _x26 _x24
  have h4 : ¬ p 1 7 := fun t => c2856 h t _x23 _x24 _x25 _x26 _x27
  have h5 : ¬ p 0 6 := fun t => c2847 h t _x23 _x24 _x25 _x26 _x27
  have h6 : ¬ p 1 3 := fun t => c2512 h h0 t _x21 _x26 _x27 _x25
  have h7 : ¬ p 2 3 := fun t => c2052 h h0 h1 t _x21 _x26 _x23
  have h8 : p 0 3 := Classical.byContradiction (fun t => c647 h h5 t h6 h4 h3 h2)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c667 h t h5 h2 h7 h6 h4)
  exact c1978 h h9 h8 _x21 _x24 _x23 _x27
theorem c2873 (_x3 : p 0 3) (_x1 : p 0 1) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x10 : p 1 4) (_x22 : ¬ p 3 7) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c1200 h _x3 _x1 _x10 _x25 _x27 t
  have h1 : ¬ p 0 5 := fun t => c1228 h t _x3 _x9 _x10 _x25 _x27
  exact c1875 h _x6 h1 h0 _x22 _x18 _x17
theorem c2874 (_x2 : ¬ p 0 2) (_x23 : p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c2872 h t _x23 _x24 _x25 _x26 _x27
  have h1 : p 1 4 := Classical.byContradiction (fun t => c2824 h t _x23 _x24 _x25 _x26 _x27)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c2871 h t _x23 _x24 _x25 _x26 _x27)
  have h3 : ¬ p 2 6 := fun t => c2440 h h1 h2 t _x26 _x27 _x25
  have h4 : ¬ p 2 7 := fun t => c2448 h h1 h2 t _x27 _x26 _x24
  have h5 : ¬ p 1 7 := fun t => c2856 h t _x23 _x24 _x25 _x26 _x27
  have h6 : ¬ p 0 6 := fun t => c2847 h t _x23 _x24 _x25 _x26 _x27
  have h7 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h8 : p 1 3 := Classical.byContradiction (fun t => c639 h h6 _x2 h4 h5 t h0)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c623 h _x2 t h5 h7 h0 h3)
  have h10 : ¬ p 0 7 := fun t => c1442 h t h9 h1 _x24 _x26 _x27
  have h11 : ¬ p 0 3 := fun t => c2873 h t h9 h8 h3 h4 h6 h1 h7 _x25 _x27
  have h12 : p 1 6 := Classical.byContradiction (fun t => c635 h h11 _x2 h3 t h5 h7)
  have h13 : ¬ p 2 4 := fun t => c2428 h h12 h2 t _x25 _x27 _x26
  have h14 : ¬ p 0 4 := fun t => c1456 h t h9 h12 _x26 _x27 _x25
  exact c1797 h h10 h14 h13 h3 h0 h7
theorem c2875 (_x23 : p 4 5) (_x24 : p 4 6) (_x27 : p 5 7) (_x26 : p 5 6) (_x25 : p 4 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c2759 h t _x23 _x27 _x26 _x25 _x24
  have h1 : p 1 4 := Classical.byContradiction (fun t => c2824 h t _x23 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 0 6 := fun t => c2847 h t _x23 _x24 _x25 _x26 _x27
  have h3 : p 1 2 := Classical.byContradiction (fun t => c2871 h t _x23 _x24 _x25 _x26 _x27)
  have h4 : ¬ p 2 7 := fun t => c2448 h h1 h3 t _x27 _x26 _x24
  have h5 : ¬ p 2 6 := fun t => c2440 h h1 h3 t _x26 _x27 _x25
  have h6 : ¬ p 3 6 := fun t => c2872 h t _x23 _x24 _x25 _x26 _x27
  have h7 : p 0 2 := Classical.byContradiction (fun t => c2874 h t _x23 _x24 _x25 _x26 _x27)
  have h8 : ¬ p 0 7 := fun t => c842 h t h7 h3 h1 _x23 _x27
  have h9 : ¬ p 0 5 := fun t => c844 h t h7 h3 h1 _x25 _x27
  have h10 : p 3 5 := Classical.byContradiction (fun t => c1875 h h2 h9 t h0 h4 h5)
  have h11 : p 2 5 := Classical.byContradiction (fun t => c1871 h h2 h9 t h4 h0 h6)
  have h12 : ¬ p 2 3 := fun t => c2048 h h1 h3 t h10 _x26 _x24
  have h13 : ¬ p 0 1 := fun t => c816 h h7 t h1 _x25 _x27 h11
  have h14 : ¬ p 1 6 := fun t => c2432 h t h3 h11 _x27 _x25 _x24
  exact c609 h h8 h13 h14 h5 h12 h0
theorem c2876 (_x2 : p 0 2) (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x17 : ¬ p 2 6) (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 5 := fun t => c844 h t _x2 _x8 _x10 _x25 _x27
  have h1 : p 3 5 := Classical.byContradiction (fun t => c1875 h _x6 h0 t _x22 _x18 _x17)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c1871 h _x6 h0 t _x18 _x22 _x21)
  have h3 : ¬ p 2 3 := fun t => c2048 h _x10 _x8 t h1 _x26 _x24
  have h4 : ¬ p 0 1 := fun t => c816 h _x2 t _x10 _x25 _x27 h2
  have h5 : ¬ p 0 7 := fun t => c1902 h t _x2 h2 _x26 _x24 _x25
  have h6 : ¬ p 1 6 := fun t => c2432 h t _x8 h2 _x27 _x25 _x24
  exact c609 h h5 h4 h6 _x17 h3 _x22
theorem c2877 (_x1 : ¬ p 0 1) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x17 : ¬ p 2 6) (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h1 : p 1 3 := Classical.byContradiction (fun t => c607 h _x6 _x1 t _x22 _x18 _x17)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c623 h _x2 _x1 t _x22 _x21 _x17)
  have h3 : ¬ p 3 4 := fun t => c2498 h h2 h1 t _x24 _x26 _x27
  have h4 : ¬ p 2 5 := fun t => c2430 h h2 _x8 t _x26 _x24 _x25
  exact c1541 h _x6 _x2 h4 h0 h3 _x21
theorem c2878 (_x16 : ¬ p 2 5) (_x7 : ¬ p 0 7) (_x1 : p 0 1) (_x2 : ¬ p 0 2) (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x17 : ¬ p 2 6) (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x8 : p 1 2) (_x23 : ¬ p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 3 4 := Classical.byContradiction (fun t => c1541 h _x6 _x2 _x16 _x23 t _x21)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c1887 h _x7 _x6 _x17 _x16 t _x22)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c1871 h _x6 t _x16 _x18 _x22 _x21)
  have h3 : ¬ p 2 3 := fun t => c2048 h _x10 _x8 t h1 _x26 _x24
  have h4 : ¬ p 1 6 := fun t => c1098 h h2 _x1 t _x24 h0 h1
  have h5 : ¬ p 1 7 := fun t => c1218 h h2 _x1 t _x25 h0 h1
  exact c631 h _x6 _x2 h3 _x22 h5 h4
theorem c2879 (_x22 : ¬ p 3 7) (_x10 : p 1 4) (_x17 : ¬ p 2 6) (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h1 : ¬ p 0 2 := fun t => c2876 h t _x22 _x10 _x17 _x21 _x18 _x6 _x8 _x24 _x25 _x26 _x27
  have h2 : p 0 1 := Classical.byContradiction (fun t => c2877 h t h1 _x22 _x17 _x21 _x18 _x6 _x8 _x24 _x25 _x26 _x27)
  have h3 : ¬ p 0 7 := fun t => c1442 h t h2 _x10 _x24 _x26 _x27
  have h4 : p 2 5 := Classical.byContradiction (fun t => c2878 h t h3 h2 h1 _x22 _x10 _x17 _x21 _x18 _x6 _x8 h0 _x24 _x25 _x26)
  have h5 : ¬ p 1 7 := fun t => c2430 h t _x8 h4 _x26 _x24 _x25
  have h6 : ¬ p 1 6 := fun t => c2432 h t _x8 h4 _x27 _x25 _x24
  have h7 : ¬ p 0 4 := fun t => c680 h t h2 _x8 h4 _x26 _x24
  have h8 : p 1 3 := Classical.byContradiction (fun t => c639 h _x6 h1 _x18 h5 t _x21)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c1347 h _x6 h7 t _x22 h5 h6)
  exact c2196 h h8 _x8 h4 _x27 _x25 h9
theorem c2880 (_x2 : ¬ p 0 2) (_x22 : p 3 7) (_x10 : p 1 4) (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x8 : p 1 2) (_x23 : ¬ p 4 5) (_x24 : p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c2520 h _x10 t _x22 _x27 _x26 _x24
  have h1 : p 1 7 := Classical.byContradiction (fun t => c639 h _x6 _x2 _x18 t h0 _x21)
  have h2 : ¬ p 3 5 := fun t => c2534 h h1 _x10 _x24 _x26 t _x22
  have h3 : ¬ p 2 4 := fun t => c2426 h h1 _x8 t _x24 _x26 _x27
  exact c1529 h _x6 _x2 h3 _x23 h2 _x21
theorem c2881 (_x10 : p 1 4) (_x17 : ¬ p 2 6) (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h1 : p 3 7 := Classical.byContradiction (fun t => c2879 h t _x10 _x17 _x21 _x18 _x6 _x8 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 1 3 := fun t => c2520 h _x10 t h1 _x27 _x26 _x24
  have h3 : p 0 2 := Classical.byContradiction (fun t => c2880 h t h1 _x10 _x21 _x18 _x6 _x8 h0 _x24 _x26 _x27)
  have h4 : ¬ p 0 3 := fun t => c296 h t h3 _x8 _x10 _x25 h1
  have h5 : ¬ p 0 5 := fun t => c844 h t h3 _x8 _x10 _x25 _x27
  have h6 : p 1 7 := Classical.byContradiction (fun t => c647 h _x6 h4 h2 t _x18 _x17)
  have h7 : p 2 4 := Classical.byContradiction (fun t => c1589 h h5 h4 _x21 _x17 t h0)
  exact c2426 h h6 _x8 h7 _x24 _x26 _x27
theorem c2882 (_x13 : p 1 7) (_x10 : ¬ p 1 4) (_x17 : ¬ p 2 6) (_x21 : ¬ p 3 6) (_x6 : ¬ p 0 6) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h1 : ¬ p 2 5 := fun t => c2430 h _x13 _x8 t _x26 _x24 _x25
  have h2 : p 0 1 := Classical.byContradiction (fun t => c689 h _x6 t _x10 h0 h1 _x17)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c2119 h _x10 t _x21 _x17 h1 h0)
  have h4 : ¬ p 0 4 := fun t => c1464 h t h2 _x13 _x27 _x26 _x24
  have h5 : ¬ p 0 5 := fun t => c1460 h t h2 _x13 _x25 _x24 _x26
  have h6 : ¬ p 3 4 := fun t => c2498 h _x13 h3 t _x24 _x26 _x27
  exact c1611 h h5 h4 h6 _x21 _x17 h1
theorem c2883 (_x22 : p 3 7) (_x4 : p 0 4) (_x19 : p 3 4) (_x13 : ¬ p 1 7) (_x17 : ¬ p 2 6) (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c1992 h _x4 t _x22 _x27 _x26 _x24
  have h1 : p 1 3 := Classical.byContradiction (fun t => c647 h _x6 h0 t _x13 _x18 _x17)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c619 h h0 t _x13 _x18 _x17 _x21)
  have h3 : ¬ p 1 5 := fun t => c2516 h t h1 _x22 _x25 _x24 _x26
  have h4 : ¬ p 0 5 := fun t => c1180 h t h2 h1 _x19 _x25 _x27
  exact c1031 h _x6 h4 h3 _x13 _x18 _x17
theorem c2884 (_x17 : ¬ p 2 6) (_x21 : ¬ p 3 6) (_x27 : p 5 7) (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 1 4 := fun t => c2881 h t _x17 _x21 _x18 _x6 _x8 _x24 _x25 _x26 _x27
  have h1 : ¬ p 1 7 := fun t => c2882 h t h0 _x17 _x21 _x6 _x8 _x24 _x25 _x26 _x27
  have h2 : p 3 4 := Classical.byContradiction (fun t => c2329 h h1 h0 t _x21 _x17 _x18)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c959 h _x6 t h0 h1 _x18 _x17)
  have h4 : ¬ p 3 7 := fun t => c2883 h t h3 h2 h1 _x17 _x21 _x18 _x6 _x24 _x25 _x26 _x27
  have h5 : p 2 4 := Classical.byContradiction (fun t => c2325 h h1 h0 t _x17 _x21 h4)
  exact c2768 h _x17 _x8 _x21 h5 h3 h2 _x6 h4 _x24 _x25 _x26 _x27
theorem c2885 (_x19 : p 3 4) (_x13 : ¬ p 1 7) (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c2884 h t _x21 _x27 _x18 _x6 _x8 _x24 _x25 _x26)
  have h1 : ¬ p 1 5 := fun t => c2436 h t _x8 h0 _x24 _x25 _x27
  have h2 : ¬ p 1 4 := fun t => c2440 h t _x8 h0 _x26 _x27 _x25
  have h3 : ¬ p 2 3 := fun t => c2572 h h0 t _x19 _x25 _x27 _x26
  have h4 : p 0 1 := Classical.byContradiction (fun t => c617 h _x6 t _x13 _x18 h3 _x21)
  have h5 : ¬ p 0 7 := fun t => c914 h t h4 _x8 h0 _x24 _x25
  have h6 : ¬ p 0 3 := fun t => c132 h t h4 _x8 h0 _x24 _x19
  have h7 : p 0 4 := Classical.byContradiction (fun t => c339 h t h6 h3 _x18 _x13 h2)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c577 h h5 h6 h3 t h1 _x13)
  exact c800 h h7 h4 _x8 h8 _x27 _x25
theorem c2886 (_x13 : ¬ p 1 7) (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c2884 h t _x21 _x27 _x18 _x6 _x8 _x24 _x25 _x26)
  have h1 : ¬ p 1 5 := fun t => c2436 h t _x8 h0 _x24 _x25 _x27
  have h2 : ¬ p 1 4 := fun t => c2440 h t _x8 h0 _x26 _x27 _x25
  have h3 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h4 : ¬ p 3 4 := fun t => c2885 h t _x13 _x21 _x18 _x6 _x8 _x24 _x25 _x26 _x27
  have h5 : p 0 1 := Classical.byContradiction (fun t => c1085 h _x6 t h1 h3 h4 _x21)
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1363 h t _x6 _x21 h4 h2 _x13)
  exact c914 h h6 h5 _x8 h0 _x24 _x25
theorem c2887 (_x19 : ¬ p 3 4) (_x16 : ¬ p 2 5) (_x13 : p 1 7) (_x11 : ¬ p 1 5) (_x17 : p 2 6) (_x21 : ¬ p 3 6) (_x6 : ¬ p 0 6) (_x23 : ¬ p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c1085 h _x6 t _x11 _x23 _x19 _x21)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c1541 h _x6 t _x16 _x23 _x19 _x21)
  exact c936 h h1 h0 _x13 _x25 _x24 _x17
theorem c2888 (_x21 : ¬ p 3 6) (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h1 : p 2 6 := Classical.byContradiction (fun t => c2884 h t _x21 _x27 _x18 _x6 _x8 _x24 _x25 _x26)
  have h2 : ¬ p 1 5 := fun t => c2436 h t _x8 h1 _x24 _x25 _x27
  have h3 : p 1 7 := Classical.byContradiction (fun t => c2886 h t _x21 _x18 _x6 _x8 _x24 _x25 _x26 _x27)
  have h4 : ¬ p 2 4 := fun t => c2426 h h3 _x8 t _x24 _x26 _x27
  have h5 : ¬ p 2 5 := fun t => c2430 h h3 _x8 t _x26 _x24 _x25
  have h6 : p 3 4 := Classical.byContradiction (fun t => c2887 h t h5 h3 h2 h1 _x21 _x6 h0 _x24 _x25)
  have h7 : ¬ p 3 7 := fun t => c2294 h h3 _x8 h1 _x24 h6 t
  have h8 : ¬ p 1 3 := fun t => c2498 h h3 t h6 _x24 _x26 _x27
  exact c2237 h h2 h8 h7 _x18 h4 h0
theorem c2889 (_x13 : p 1 7) (_x17 : p 2 6) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c2436 h t _x8 _x17 _x24 _x25 _x27
  have h1 : ¬ p 1 4 := fun t => c2440 h t _x8 _x17 _x26 _x27 _x25
  have h2 : ¬ p 2 4 := fun t => c2426 h _x13 _x8 t _x24 _x26 _x27
  have h3 : ¬ p 3 5 := fun t => c2362 h _x13 _x8 _x17 _x21 t _x27
  have h4 : ¬ p 2 5 := fun t => c2430 h _x13 _x8 t _x26 _x24 _x25
  have h5 : ¬ p 2 3 := fun t => c2282 h _x13 _x8 t _x21 _x24 _x25
  have h6 : p 3 7 := Classical.byContradiction (fun t => c2251 h h0 h1 h2 _x18 t h3)
  have h7 : ¬ p 1 3 := fun t => c2296 h t _x8 _x17 _x24 _x25 h6
  have h8 : p 0 3 := Classical.byContradiction (fun t => c2690 h t h4 h5 h2 h1 h0 _x21 h6 _x25 _x26)
  have h9 : ¬ p 0 5 := fun t => c1988 h t h8 h6 _x25 _x24 _x26
  have h10 : ¬ p 0 4 := fun t => c1992 h t h8 h6 _x27 _x26 _x24
  exact c111 h h9 h10 h1 h7 h5 h4
theorem c2890 (_x22 : p 3 7) (_x16 : ¬ p 2 5) (_x17 : p 2 6) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c2889 h t _x17 _x21 _x18 _x8 _x24 _x25 _x26 _x27
  have h1 : ¬ p 1 5 := fun t => c2436 h t _x8 _x17 _x24 _x25 _x27
  have h2 : ¬ p 1 4 := fun t => c2440 h t _x8 _x17 _x26 _x27 _x25
  have h3 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h4 : ¬ p 1 3 := fun t => c2296 h t _x8 _x17 _x24 _x25 _x22
  have h5 : p 3 4 := Classical.byContradiction (fun t => c2225 h h0 h4 t h3 _x16 _x18)
  have h6 : ¬ p 2 3 := fun t => c2572 h _x17 t h5 _x25 _x27 _x26
  have h7 : ¬ p 2 4 := fun t => c2596 h _x17 t h5 _x22 _x27 _x26
  have h8 : p 3 5 := Classical.byContradiction (fun t => c2263 h h0 h2 h3 t h6 _x18)
  have h9 : p 0 3 := Classical.byContradiction (fun t => c2690 h t _x16 h6 h7 h2 h1 _x21 _x22 _x25 _x26)
  have h10 : ¬ p 0 7 := fun t => c2641 h t h2 h1 h7 h6 h5 h8 _x21 _x24 _x25 _x26
  have h11 : ¬ p 0 1 := fun t => c372 h h9 t _x8 _x17 _x26 h8
  exact c821 h h10 h11 h1 h3 h7 _x18
theorem c2891 (_x16 : ¬ p 2 5) (_x17 : p 2 6) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c2889 h t _x17 _x21 _x18 _x8 _x24 _x25 _x26 _x27
  have h1 : ¬ p 1 5 := fun t => c2436 h t _x8 _x17 _x24 _x25 _x27
  have h2 : ¬ p 1 4 := fun t => c2440 h t _x8 _x17 _x26 _x27 _x25
  have h3 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h4 : ¬ p 3 7 := fun t => c2890 h t _x16 _x17 _x21 _x18 _x8 _x24 _x25 _x26 _x27
  have h5 : p 2 3 := Classical.byContradiction (fun t => c2261 h h0 h2 h3 _x16 t h4)
  have h6 : p 3 4 := Classical.byContradiction (fun t => c2259 h h1 h2 t h4 _x18 _x16)
  exact c2572 h _x17 h5 h6 _x25 _x27 _x26
theorem c2892 (_x17 : p 2 6) (_x21 : p 3 6) (_x18 : ¬ p 2 7) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h1 : ¬ p 1 5 := fun t => c2436 h t _x8 _x17 _x24 _x25 _x27
  have h2 : ¬ p 1 7 := fun t => c2889 h t _x17 _x21 _x18 _x8 _x24 _x25 _x26 _x27
  have h3 : p 2 5 := Classical.byContradiction (fun t => c2891 h t _x17 _x21 _x18 _x8 _x24 _x25 _x26 _x27)
  have h4 : ¬ p 2 3 := fun t => c2580 h h3 t _x21 _x24 _x25 _x27
  have h5 : ¬ p 3 4 := fun t => c2628 h _x17 h3 _x27 _x25 t _x21
  exact c2279 h h2 h1 h0 h5 h4 _x18
theorem c2893 (_x11 : ¬ p 1 5) (_x13 : ¬ p 1 7) (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c2888 h t _x18 _x6 _x8 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 2 6 := fun t => c2892 h t h0 _x18 _x8 _x24 _x25 _x26 _x27
  have h2 : p 0 5 := Classical.byContradiction (fun t => c1031 h _x6 t _x11 _x13 _x18 h1)
  have h3 : ¬ p 0 3 := fun t => c1980 h h2 t h0 _x24 _x25 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c647 h _x6 h3 t _x13 _x18 h1)
  have h5 : ¬ p 1 4 := fun t => c2512 h t h4 h0 _x26 _x27 _x25
  have h6 : ¬ p 0 2 := fun t => c412 h h2 t _x8 h4 h0 _x26
  have h7 : p 0 4 := Classical.byContradiction (fun t => c959 h _x6 t h5 _x13 _x18 h1)
  have h8 : p 3 5 := Classical.byContradiction (fun t => c559 h h3 h6 _x18 _x13 _x11 t)
  have h9 : ¬ p 3 7 := fun t => c2004 h h2 h7 _x24 h0 t _x27
  have h10 : ¬ p 2 4 := fun t => c114 h h2 h7 t _x8 h4 h8
  exact c311 h h3 h6 h10 h5 _x13 h9
theorem c2894 (_x13 : ¬ p 1 7) (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c2888 h t _x18 _x6 _x8 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 2 6 := fun t => c2892 h t h0 _x18 _x8 _x24 _x25 _x26 _x27
  have h2 : p 1 5 := Classical.byContradiction (fun t => c2893 h t _x13 _x18 _x6 _x8 _x24 _x25 _x26 _x27)
  have h3 : ¬ p 1 3 := fun t => c2508 h h2 t h0 _x24 _x25 _x27
  have h4 : p 0 3 := Classical.byContradiction (fun t => c647 h _x6 t h3 _x13 _x18 h1)
  have h5 : ¬ p 0 5 := fun t => c1980 h t h4 h0 _x24 _x25 _x27
  have h6 : ¬ p 0 4 := fun t => c1984 h t h4 h0 _x26 _x27 _x25
  have h7 : ¬ p 0 2 := fun t => c416 h h4 t _x8 h2 _x26 h0
  have h8 : p 3 5 := Classical.byContradiction (fun t => c557 h h5 h7 _x18 _x13 h3 t)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c959 h _x6 h6 t _x13 _x18 h1)
  have h10 : ¬ p 2 3 := fun t => c2048 h h9 _x8 t h8 _x26 _x24
  have h11 : ¬ p 3 7 := fun t => c2538 h h2 h9 _x25 t h0 _x26
  have h12 : ¬ p 0 1 := fun t => c1200 h h4 t h9 _x25 _x27 h8
  exact c621 h _x6 h12 _x13 h11 h10 h1
theorem c2895 (_x11 : p 1 5) (_x15 : ¬ p 2 4) (_x13 : p 1 7) (_x17 : ¬ p 2 6) (_x21 : p 3 6) (_x6 : ¬ p 0 6) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 4 := fun t => c2550 h _x13 _x11 _x26 _x21 t _x25
  have h1 : ¬ p 3 5 := fun t => c2542 h _x13 _x11 t _x21 _x24 _x25
  have h2 : ¬ p 1 3 := fun t => c2508 h _x11 t _x21 _x24 _x25 _x27
  have h3 : p 0 5 := Classical.byContradiction (fun t => c1627 h _x6 t h1 h0 _x15 _x17)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c137 h _x6 t h2 h0 _x15 _x17)
  exact c1460 h h3 h4 _x13 _x25 _x24 _x26
theorem c2896 (_x18 : ¬ p 2 7) (_x6 : ¬ p 0 6) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h1 : p 3 6 := Classical.byContradiction (fun t => c2888 h t _x18 _x6 _x8 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 2 6 := fun t => c2892 h t h1 _x18 _x8 _x24 _x25 _x26 _x27
  have h3 : p 1 7 := Classical.byContradiction (fun t => c2894 h t _x18 _x6 _x8 _x24 _x25 _x26 _x27)
  have h4 : ¬ p 2 4 := fun t => c2426 h h3 _x8 t _x24 _x26 _x27
  have h5 : ¬ p 2 5 := fun t => c2430 h h3 _x8 t _x26 _x24 _x25
  have h6 : ¬ p 2 3 := fun t => c2282 h h3 _x8 t h1 _x24 _x25
  have h7 : ¬ p 1 5 := fun t => c2895 h t h4 h3 h2 h1 _x6 _x24 _x25 _x26 _x27
  have h8 : p 0 1 := Classical.byContradiction (fun t => c701 h _x6 t h7 h0 h4 h2)
  have h9 : ¬ p 0 4 := fun t => c1464 h t h8 h3 _x27 _x26 _x24
  have h10 : ¬ p 0 3 := fun t => c1392 h t h8 h3 _x27 _x26 h1
  have h11 : ¬ p 0 5 := fun t => c1460 h t h8 h3 _x25 _x24 _x26
  have h12 : p 3 7 := Classical.byContradiction (fun t => c1711 h h9 h10 t _x18 h5 h0)
  have h13 : p 1 4 := Classical.byContradiction (fun t => c761 h _x6 h9 t h7 h5 h2)
  have h14 : p 1 3 := Classical.byContradiction (fun t => c115 h h11 h9 h4 h6 t h7)
  exact c2520 h h13 h14 h12 _x27 _x26 _x24
theorem c2897 (_x13 : p 1 7) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c2896 h t _x6 _x8 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 1 5 := fun t => c2444 h t _x8 h0 _x25 _x24 _x26
  have h2 : ¬ p 1 4 := fun t => c2448 h t _x8 h0 _x27 _x26 _x24
  have h3 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h4 : ¬ p 2 4 := fun t => c2426 h _x13 _x8 t _x24 _x26 _x27
  have h5 : p 0 5 := Classical.byContradiction (fun t => c783 h _x6 t h1 h2 h4 _x17)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c701 h _x6 t h1 h3 h4 _x17)
  exact c1460 h h5 h6 _x13 _x25 _x24 _x26
theorem c2898 (_x16 : p 2 5) (_x17 : ¬ p 2 6) (_x21 : p 3 6) (_x10 : ¬ p 1 4) (_x18 : p 2 7) (_x8 : p 1 2) (_x23 : ¬ p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c2614 h _x18 _x16 t _x21 _x24 _x25
  have h1 : ¬ p 2 3 := fun t => c2580 h _x16 t _x21 _x24 _x25 _x27
  have h2 : ¬ p 1 6 := fun t => c2432 h t _x8 _x16 _x27 _x25 _x24
  exact c2143 h h2 _x10 _x23 h0 h1 _x17
theorem c2899 (_x17 : ¬ p 2 6) (_x21 : p 3 6) (_x6 : ¬ p 0 6) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c2896 h t _x6 _x8 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 1 3 := fun t => c2376 h t _x8 h0 _x27 _x26 _x21
  have h2 : ¬ p 1 5 := fun t => c2444 h t _x8 h0 _x25 _x24 _x26
  have h3 : ¬ p 1 4 := fun t => c2448 h t _x8 h0 _x27 _x26 _x24
  have h4 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h5 : ¬ p 2 5 := fun t => c2898 h t _x17 _x21 h3 h0 _x8 h4 _x24 _x25 _x27
  have h6 : p 0 4 := Classical.byContradiction (fun t => c761 h _x6 t h3 h2 h5 _x17)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c449 h _x6 t h1 h2 h5 _x17)
  exact c1984 h h6 h7 _x21 _x26 _x27 _x25
theorem c2900 (_x3 : p 0 3) (_x9 : ¬ p 1 3) (_x21 : p 3 6) (_x11 : ¬ p 1 5) (_x10 : ¬ p 1 4) (_x18 : p 2 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h1 : ¬ p 0 4 := fun t => c1984 h t _x3 _x21 _x26 _x27 _x25
  have h2 : ¬ p 0 2 := fun t => c1776 h _x3 t _x18 _x25 _x24 _x21
  have h3 : p 2 3 := Classical.byContradiction (fun t => c63 h h1 h2 t _x9 _x11 h0)
  have h4 : ¬ p 2 5 := fun t => c2580 h t h3 _x21 _x24 _x25 _x27
  have h5 : ¬ p 3 5 := fun t => c2574 h _x18 h3 t _x26 _x24 _x25
  exact c81 h h1 h2 h4 h5 _x9 _x10
theorem c2901 (_x16 : ¬ p 2 5) (_x3 : ¬ p 0 3) (_x17 : p 2 6) (_x9 : ¬ p 1 3) (_x21 : p 3 6) (_x11 : ¬ p 1 5) (_x10 : ¬ p 1 4) (_x23 : ¬ p 4 5) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c83 h _x3 t _x16 _x23 _x10 _x9)
  have h1 : ¬ p 0 4 := fun t => c1912 h t h0 _x17 _x26 _x27 _x25
  have h2 : p 2 3 := Classical.byContradiction (fun t => c99 h h1 _x3 t _x16 _x11 _x10)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c91 h h1 _x3 _x9 _x11 _x16 t)
  exact c2584 h h3 h2 _x21 _x26 _x27 _x25
theorem c2902 (_x21 : p 3 6) (_x6 : ¬ p 0 6) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c2896 h t _x6 _x8 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 1 5 := fun t => c2444 h t _x8 h0 _x25 _x24 _x26
  have h2 : ¬ p 1 4 := fun t => c2448 h t _x8 h0 _x27 _x26 _x24
  have h3 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h4 : ¬ p 1 3 := fun t => c2376 h t _x8 h0 _x27 _x26 _x21
  have h5 : p 2 6 := Classical.byContradiction (fun t => c2899 h t _x21 _x6 _x8 _x24 _x25 _x26 _x27)
  have h6 : ¬ p 0 3 := fun t => c2900 h t h4 _x21 h1 h2 h0 _x24 _x25 _x26 _x27
  have h7 : p 2 5 := Classical.byContradiction (fun t => c2901 h t h6 h5 h4 _x21 h1 h2 h3 _x25 _x26 _x27)
  have h8 : ¬ p 3 5 := fun t => c2614 h h0 h7 t _x21 _x24 _x25
  have h9 : ¬ p 1 6 := fun t => c2432 h t _x8 h7 _x27 _x25 _x24
  exact c1129 h _x6 h6 h8 h3 h2 h9
theorem c2903 (_x9 : ¬ p 1 3) (_x6 : ¬ p 0 6) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c2902 h t _x6 _x8 _x24 _x25 _x26 _x27
  have h1 : p 2 7 := Classical.byContradiction (fun t => c2896 h t _x6 _x8 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 1 5 := fun t => c2444 h t _x8 h1 _x25 _x24 _x26
  have h3 : ¬ p 1 4 := fun t => c2448 h t _x8 h1 _x27 _x26 _x24
  have h4 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h5 : p 0 5 := Classical.byContradiction (fun t => c1173 h _x6 t h4 h3 _x9 h0)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c1157 h _x6 t h4 h2 _x9 h0)
  have h7 : ¬ p 0 2 := fun t => c1916 h h5 t h1 _x25 _x24 _x26
  have h8 : ¬ p 2 6 := fun t => c1938 h h5 h6 _x25 h1 t _x26
  have h9 : p 2 4 := Classical.byContradiction (fun t => c189 h _x6 h7 t h3 _x9 h0)
  have h10 : ¬ p 1 7 := fun t => c2897 h t h8 _x6 _x8 _x24 _x25 _x26 _x27
  have h11 : ¬ p 0 7 := fun t => c1952 h t h5 _x26 _x24 h9 h1
  exact c637 h h11 h7 h8 h0 _x9 h10
theorem c2904 (_x15 : p 2 4) (_x4 : p 0 4) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c2896 h t _x6 _x8 _x24 _x25 _x26 _x27)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c2903 h t _x6 _x8 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 0 3 := fun t => c328 h _x4 t h1 _x8 h0 _x25
  have h3 : ¬ p 0 2 := fun t => c1920 h _x4 t h0 _x27 _x26 _x24
  have h4 : ¬ p 1 5 := fun t => c2444 h t _x8 h0 _x25 _x24 _x26
  have h5 : ¬ p 1 6 := fun t => c2428 h t _x8 _x15 _x25 _x27 _x26
  have h6 : ¬ p 3 5 := fun t => c2064 h h1 _x8 _x15 _x24 _x26 t
  exact c439 h h2 h3 _x17 h5 h4 h6
theorem c2905 (_x4 : p 0 4) (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c2897 h t _x17 _x6 _x8 _x24 _x25 _x26 _x27
  have h1 : ¬ p 3 6 := fun t => c2902 h t _x6 _x8 _x24 _x25 _x26 _x27
  have h2 : p 2 7 := Classical.byContradiction (fun t => c2896 h t _x6 _x8 _x24 _x25 _x26 _x27)
  have h3 : ¬ p 1 5 := fun t => c2444 h t _x8 h2 _x25 _x24 _x26
  have h4 : ¬ p 1 4 := fun t => c2448 h t _x8 h2 _x27 _x26 _x24
  have h5 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h6 : ¬ p 0 2 := fun t => c1920 h _x4 t h2 _x27 _x26 _x24
  have h7 : ¬ p 2 4 := fun t => c2904 h t _x4 _x17 _x6 _x8 _x24 _x25 _x26 _x27
  have h8 : p 3 7 := Classical.byContradiction (fun t => c2325 h h0 h4 h7 _x17 h1 t)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c2131 h h3 h4 h7 _x17 h1 t)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c737 h _x6 h6 h7 h5 h3 t)
  exact c2370 h h10 _x8 h2 h8 h9 _x26
theorem c2906 (_x17 : ¬ p 2 6) (_x6 : ¬ p 0 6) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c2902 h t _x6 _x8 _x24 _x25 _x26 _x27
  have h1 : p 2 7 := Classical.byContradiction (fun t => c2896 h t _x6 _x8 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 1 5 := fun t => c2444 h t _x8 h1 _x25 _x24 _x26
  have h3 : ¬ p 1 4 := fun t => c2448 h t _x8 h1 _x27 _x26 _x24
  have h4 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h5 : ¬ p 1 7 := fun t => c2897 h t _x17 _x6 _x8 _x24 _x25 _x26 _x27
  have h6 : ¬ p 0 4 := fun t => c2905 h t _x17 _x6 _x8 _x24 _x25 _x26 _x27
  have h7 : p 3 7 := Classical.byContradiction (fun t => c1343 h _x6 h6 h3 h5 t h0)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c761 h _x6 h6 h3 h2 t _x17)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c1145 h _x6 h6 h3 h2 t h0)
  have h10 : ¬ p 1 6 := fun t => c2370 h t _x8 h1 h7 h9 _x26
  have h11 : ¬ p 2 3 := fun t => c2588 h h8 t h7 _x25 _x24 _x26
  have h12 : ¬ p 2 4 := fun t => c2606 h h1 t _x24 _x26 h9 h7
  exact c2157 h h10 h2 h4 h12 h11 h0
theorem c2907 (_x4 : ¬ p 0 4) (_x22 : ¬ p 3 7) (_x17 : p 2 6) (_x9 : p 1 3) (_x21 : ¬ p 3 6) (_x11 : ¬ p 1 5) (_x10 : ¬ p 1 4) (_x18 : p 2 7) (_x6 : ¬ p 0 6) (_x26 : p 5 6) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c1343 h _x6 _x4 _x10 t _x22 _x21)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c1145 h _x6 _x4 _x10 _x11 t _x21)
  exact c2382 h h0 _x9 h1 _x26 _x17 _x18
theorem c2908 (_x6 : ¬ p 0 6) (_x8 : p 1 2) (_x27 : p 5 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c2896 h t _x6 _x8 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 1 4 := fun t => c2448 h t _x8 h0 _x27 _x26 _x24
  have h2 : ¬ p 1 5 := fun t => c2444 h t _x8 h0 _x25 _x24 _x26
  have h3 : ¬ p 3 6 := fun t => c2902 h t _x6 _x8 _x24 _x25 _x26 _x27
  have h4 : p 1 3 := Classical.byContradiction (fun t => c2903 h t _x6 _x8 _x24 _x25 _x26 _x27)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c2906 h t _x6 _x8 _x24 _x25 _x26 _x27)
  have h6 : ¬ p 3 7 := fun t => c2368 h h4 _x8 h5 _x26 _x27 t
  have h7 : p 0 4 := Classical.byContradiction (fun t => c2907 h t h6 h5 h4 h3 h2 h1 h0 _x6 _x26)
  have h8 : ¬ p 0 5 := fun t => c1938 h t h7 _x25 h0 h5 _x26
  have h9 : p 3 4 := Classical.byContradiction (fun t => c1167 h _x6 h8 h2 h1 t h3)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c1415 h _x6 h8 h2 t h6 h3)
  exact c2310 h h10 h4 h9 _x24 h5 h0
theorem c2909 (_x21 : ¬ p 3 6) (_x12 : ¬ p 1 6) (_x13 : ¬ p 1 7) (_x4 : p 0 4) (_x10 : ¬ p 1 4) (_x17 : p 2 6) (_x11 : ¬ p 1 5) (_x6 : p 0 6) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h1 : ¬ p 0 2 := fun t => c1912 h _x4 t _x17 _x26 _x27 _x25
  have h2 : ¬ p 2 5 := fun t => c1940 h _x6 _x4 _x25 _x27 t _x17
  have h3 : p 0 7 := Classical.byContradiction (fun t => c865 h t h1 h2 h0 _x10 _x13)
  have h4 : ¬ p 2 4 := fun t => c1922 h h3 _x4 t _x17 _x26 _x27
  have h5 : p 3 7 := Classical.byContradiction (fun t => c2802 h _x13 h4 _x4 _x21 _x6 _x10 t _x24 _x25 _x26 _x27)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c2157 h _x12 _x11 h0 h4 t _x21)
  exact c1812 h _x6 _x4 _x25 h5 h6 _x17
theorem c2910 (_x18 : p 2 7) (_x4 : p 0 4) (_x17 : p 2 6) (_x11 : ¬ p 1 5) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c2908 h t _x8 _x27 _x24 _x25 _x26)
  have h1 : ¬ p 1 7 := fun t => c970 h h0 _x4 _x25 t _x8 _x17
  have h2 : ¬ p 1 4 := fun t => c2440 h t _x8 _x17 _x26 _x27 _x25
  have h3 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h4 : ¬ p 0 2 := fun t => c1912 h _x4 t _x17 _x26 _x27 _x25
  have h5 : ¬ p 2 5 := fun t => c1940 h h0 _x4 _x25 _x27 t _x17
  have h6 : p 0 7 := Classical.byContradiction (fun t => c865 h t h4 h5 h3 h2 h1)
  have h7 : ¬ p 2 4 := fun t => c1922 h h6 _x4 t _x17 _x26 _x27
  have h8 : ¬ p 1 6 := fun t => c972 h h0 _x4 _x25 _x18 _x8 t
  have h9 : p 3 6 := Classical.byContradiction (fun t => c2909 h t h8 h1 _x4 h2 _x17 _x11 h0 _x24 _x25 _x26 _x27)
  have h10 : ¬ p 1 3 := fun t => c2376 h t _x8 _x18 _x27 _x26 h9
  have h11 : ¬ p 0 3 := fun t => c1984 h _x4 t h9 _x26 _x27 _x25
  exact c75 h h11 h4 h7 h3 _x11 h10
theorem c2911 (_x4 : p 0 4) (_x17 : p 2 6) (_x11 : ¬ p 1 5) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 4 := fun t => c2440 h t _x8 _x17 _x26 _x27 _x25
  have h1 : p 0 6 := Classical.byContradiction (fun t => c2908 h t _x8 _x27 _x24 _x25 _x26)
  have h2 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h3 : ¬ p 0 2 := fun t => c1912 h _x4 t _x17 _x26 _x27 _x25
  have h4 : ¬ p 2 5 := fun t => c1940 h h1 _x4 _x25 _x27 t _x17
  have h5 : ¬ p 1 7 := fun t => c970 h h1 _x4 _x25 t _x8 _x17
  have h6 : p 0 7 := Classical.byContradiction (fun t => c865 h t h3 h4 h2 h0 h5)
  have h7 : ¬ p 2 4 := fun t => c1922 h h6 _x4 t _x17 _x26 _x27
  have h8 : ¬ p 2 7 := fun t => c2910 h t _x4 _x17 _x11 _x8 _x24 _x25 _x26 _x27
  have h9 : ¬ p 3 6 := fun t => c2892 h _x17 t h8 _x8 _x24 _x25 _x26 _x27
  have h10 : p 0 5 := Classical.byContradiction (fun t => c869 h t h3 h8 h5 h0 h2)
  have h11 : p 3 7 := Classical.byContradiction (fun t => c2802 h h5 h7 _x4 h9 h1 h0 t _x24 _x25 _x26 _x27)
  have h12 : ¬ p 0 3 := fun t => c1988 h h10 t h11 _x25 _x24 _x26
  have h13 : ¬ p 1 3 := fun t => c2296 h t _x8 _x17 _x24 _x25 h11
  exact c2697 h _x17 _x4 h10 h13 _x11 h0 h12 h4 h11 _x24 _x25 _x26 _x27
theorem c2912 (_x13 : ¬ p 1 7) (_x18 : ¬ p 2 7) (_x4 : ¬ p 0 4) (_x17 : p 2 6) (_x11 : ¬ p 1 5) (_x6 : p 0 6) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h1 : p 0 2 := Classical.byContradiction (fun t => c871 h _x4 t _x18 _x13 _x11 h0)
  have h2 : ¬ p 2 4 := fun t => c1900 h _x6 h1 t _x25 _x27 _x26
  have h3 : ¬ p 0 5 := fun t => c1908 h t h1 _x17 _x24 _x25 _x27
  exact c891 h h3 _x4 h2 _x18 _x13 _x11
theorem c2913 (_x9 : ¬ p 1 3) (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) (_x11 : ¬ p 1 5) (_x6 : p 0 6) (_x23 : ¬ p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c75 h t _x2 _x15 _x23 _x11 _x9)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c69 h _x5 _x2 _x15 _x10 _x9 t)
  exact c1976 h _x6 h0 h1 _x27 _x25 _x24
theorem c2914 (_x18 : ¬ p 2 7) (_x17 : p 2 6) (_x11 : ¬ p 1 5) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c2911 h t _x17 _x11 _x8 _x24 _x25 _x26 _x27
  have h1 : ¬ p 1 4 := fun t => c2440 h t _x8 _x17 _x26 _x27 _x25
  have h2 : p 0 6 := Classical.byContradiction (fun t => c2908 h t _x8 _x27 _x24 _x25 _x26)
  have h3 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h4 : p 1 7 := Classical.byContradiction (fun t => c2912 h t _x18 h0 _x17 _x11 h2 _x24 _x25 _x26 _x27)
  have h5 : ¬ p 2 4 := fun t => c2426 h h4 _x8 t _x24 _x26 _x27
  have h6 : ¬ p 2 5 := fun t => c2430 h h4 _x8 t _x26 _x24 _x25
  have h7 : ¬ p 0 2 := fun t => c1012 h h2 t _x8 h4 _x27 _x26
  have h8 : ¬ p 0 5 := fun t => c1042 h h2 t _x27 h4 _x8 _x17
  have h9 : p 0 7 := Classical.byContradiction (fun t => c881 h t h0 h1 _x11 h6 _x18)
  have h10 : p 1 3 := Classical.byContradiction (fun t => c2913 h t h8 h7 h5 h1 _x11 h2 h3 _x24 _x25 _x27)
  have h11 : ¬ p 3 7 := fun t => c666 h h9 h2 _x17 _x8 h10 t
  have h12 : ¬ p 3 4 := fun t => c1368 h h9 h2 _x24 t h10 h4
  exact c2259 h _x11 h1 h12 h11 _x18 h6
theorem c2915 (_x13 : p 1 7) (_x17 : p 2 6) (_x11 : ¬ p 1 5) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 4 := fun t => c2440 h t _x8 _x17 _x26 _x27 _x25
  have h1 : p 0 6 := Classical.byContradiction (fun t => c2908 h t _x8 _x27 _x24 _x25 _x26)
  have h2 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h3 : ¬ p 2 4 := fun t => c2426 h _x13 _x8 t _x24 _x26 _x27
  have h4 : ¬ p 2 5 := fun t => c2430 h _x13 _x8 t _x26 _x24 _x25
  have h5 : ¬ p 0 2 := fun t => c1012 h h1 t _x8 _x13 _x27 _x26
  have h6 : ¬ p 0 5 := fun t => c1042 h h1 t _x27 _x13 _x8 _x17
  have h7 : p 1 3 := Classical.byContradiction (fun t => c2913 h t h6 h5 h3 h0 _x11 h1 h2 _x24 _x25 _x27)
  have h8 : ¬ p 0 3 := fun t => c1396 h h1 t h7 _x13 _x27 _x26
  have h9 : ¬ p 3 4 := fun t => c2498 h _x13 h7 t _x24 _x26 _x27
  exact c79 h h8 h5 h4 _x11 h0 h9
theorem c2916 (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x15 : ¬ p 2 4) (_x17 : p 2 6) (_x11 : ¬ p 1 5) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c2915 h t _x17 _x11 _x8 _x24 _x25 _x26 _x27
  have h1 : p 2 7 := Classical.byContradiction (fun t => c2914 h t _x17 _x11 _x8 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 1 4 := fun t => c2440 h t _x8 _x17 _x26 _x27 _x25
  have h3 : p 0 6 := Classical.byContradiction (fun t => c2908 h t _x8 _x27 _x24 _x25 _x26)
  have h4 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h5 : p 1 3 := Classical.byContradiction (fun t => c2913 h t _x5 _x2 _x15 h2 _x11 h3 h4 _x24 _x25 _x27)
  have h6 : ¬ p 3 7 := fun t => c2368 h h5 _x8 _x17 _x26 _x27 t
  have h7 : p 2 3 := Classical.byContradiction (fun t => c2277 h h0 _x11 h4 _x15 t h6)
  have h8 : p 0 3 := Classical.byContradiction (fun t => c1253 h _x5 t h6 h0 h2 h4)
  exact c1780 h h3 h8 h7 h1 _x25 _x24
theorem c2917 (_x9 : p 1 3) (_x16 : ¬ p 2 5) (_x12 : ¬ p 1 6) (_x5 : p 0 5) (_x15 : ¬ p 2 4) (_x18 : p 2 7) (_x10 : ¬ p 1 4) (_x17 : p 2 6) (_x6 : p 0 6) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c478 h _x6 _x5 t _x9 _x8 _x17
  have h1 : ¬ p 3 6 := fun t => c2304 h _x9 _x8 _x18 _x25 _x24 t
  exact c2129 h _x12 _x10 _x15 _x16 h0 h1
theorem c2918 (_x2 : ¬ p 0 2) (_x15 : ¬ p 2 4) (_x17 : p 2 6) (_x11 : ¬ p 1 5) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c2915 h t _x17 _x11 _x8 _x24 _x25 _x26 _x27
  have h1 : p 0 6 := Classical.byContradiction (fun t => c2908 h t _x8 _x27 _x24 _x25 _x26)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c2914 h t _x17 _x11 _x8 _x24 _x25 _x26 _x27)
  have h3 : ¬ p 0 1 := fun t => c916 h h1 t _x8 h2 _x25 _x24
  have h4 : ¬ p 1 4 := fun t => c2440 h t _x8 _x17 _x26 _x27 _x25
  have h5 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h6 : p 0 7 := Classical.byContradiction (fun t => c857 h t _x2 _x15 h5 _x11 h0)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c2916 h t _x2 _x15 _x17 _x11 _x8 _x24 _x25 _x26 _x27)
  have h8 : ¬ p 1 6 := fun t => c1044 h h1 h7 _x27 h2 _x8 t
  have h9 : ¬ p 2 5 := fun t => c1942 h h6 h7 t _x17 _x24 _x25
  have h10 : ¬ p 1 3 := fun t => c2917 h t h9 h8 h7 _x15 h2 h4 _x17 h1 _x8 _x24 _x25
  have h11 : p 0 3 := Classical.byContradiction (fun t => c75 h t _x2 _x15 h5 _x11 h10)
  have h12 : p 3 5 := Classical.byContradiction (fun t => c23 h _x2 h3 h10 t h5 _x15)
  exact c1976 h h1 h11 h12 _x27 _x25 _x24
theorem c2919 (_x9 : ¬ p 1 3) (_x5 : ¬ p 0 5) (_x16 : ¬ p 2 5) (_x15 : ¬ p 2 4) (_x1 : ¬ p 0 1) (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 4) (_x6 : p 0 6) (_x24 : p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c89 h _x5 t _x9 _x10 _x15 _x16)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c21 h _x4 _x1 _x9 t _x16 _x15)
  exact c1976 h _x6 h0 h1 _x27 _x25 _x24
theorem c2920 (_x15 : ¬ p 2 4) (_x17 : p 2 6) (_x11 : ¬ p 1 5) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c2915 h t _x17 _x11 _x8 _x24 _x25 _x26 _x27
  have h1 : p 0 6 := Classical.byContradiction (fun t => c2908 h t _x8 _x27 _x24 _x25 _x26)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c2914 h t _x17 _x11 _x8 _x24 _x25 _x26 _x27)
  have h3 : ¬ p 0 1 := fun t => c916 h h1 t _x8 h2 _x25 _x24
  have h4 : ¬ p 0 4 := fun t => c2911 h t _x17 _x11 _x8 _x24 _x25 _x26 _x27
  have h5 : ¬ p 1 4 := fun t => c2440 h t _x8 _x17 _x26 _x27 _x25
  have h6 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h7 : p 0 2 := Classical.byContradiction (fun t => c2918 h t _x15 _x17 _x11 _x8 _x24 _x25 _x26 _x27)
  have h8 : ¬ p 2 5 := fun t => c1904 h h1 h7 t _x27 _x25 _x24
  have h9 : ¬ p 0 5 := fun t => c1908 h t h7 _x17 _x24 _x25 _x27
  have h10 : p 0 7 := Classical.byContradiction (fun t => c889 h t h4 _x15 h8 _x11 h0)
  have h11 : ¬ p 1 6 := fun t => c1010 h h10 h7 _x8 t _x26 _x27
  have h12 : p 1 3 := Classical.byContradiction (fun t => c2919 h t h9 h8 _x15 h3 h4 h5 h1 _x24 _x25 _x27)
  have h13 : ¬ p 3 6 := fun t => c2304 h h12 _x8 h2 _x25 _x24 t
  have h14 : ¬ p 3 5 := fun t => c410 h h1 h7 _x8 h12 t _x26
  exact c1095 h h4 h3 h11 h13 h14 h6
theorem c2921 (_x9 : p 1 3) (_x12 : ¬ p 1 6) (_x15 : p 2 4) (_x1 : ¬ p 0 1) (_x18 : p 2 7) (_x4 : ¬ p 0 4) (_x8 : p 1 2) (_x23 : ¬ p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 3 6 := fun t => c2304 h _x9 _x8 _x18 _x25 _x24 t
  have h1 : ¬ p 3 5 := fun t => c2064 h _x9 _x8 _x15 _x24 _x26 t
  exact c1095 h _x4 _x1 _x12 h0 h1 _x23
theorem c2922 (_x17 : p 2 6) (_x11 : ¬ p 1 5) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c2908 h t _x8 _x27 _x24 _x25 _x26)
  have h1 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h2 : ¬ p 1 4 := fun t => c2440 h t _x8 _x17 _x26 _x27 _x25
  have h3 : ¬ p 0 4 := fun t => c2911 h t _x17 _x11 _x8 _x24 _x25 _x26 _x27
  have h4 : p 2 7 := Classical.byContradiction (fun t => c2914 h t _x17 _x11 _x8 _x24 _x25 _x26 _x27)
  have h5 : ¬ p 0 1 := fun t => c916 h h0 t _x8 h4 _x25 _x24
  have h6 : p 2 4 := Classical.byContradiction (fun t => c2920 h t _x17 _x11 _x8 _x24 _x25 _x26 _x27)
  have h7 : ¬ p 0 2 := fun t => c1900 h h0 t h6 _x25 _x27 _x26
  have h8 : ¬ p 1 6 := fun t => c2428 h t _x8 h6 _x25 _x27 _x26
  have h9 : ¬ p 0 5 := fun t => c1954 h h0 t _x27 h4 h6 _x24
  have h10 : ¬ p 1 3 := fun t => c2921 h t h8 h6 h5 h4 h3 _x8 h1 _x24 _x25 _x26
  have h11 : p 2 3 := Classical.byContradiction (fun t => c61 h h9 h7 t h10 h2 h1)
  have h12 : ¬ p 3 6 := fun t => c2584 h h6 h11 t _x26 _x27 _x25
  have h13 : ¬ p 3 5 := fun t => c2574 h h4 h11 t _x26 _x24 _x25
  exact c1095 h h3 h5 h8 h12 h13 h1
theorem c2923 (_x20 : ¬ p 3 5) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x13 : ¬ p 1 7) (_x2 : ¬ p 0 2) (_x17 : ¬ p 2 6) (_x11 : ¬ p 1 5) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c2401 h _x13 _x11 _x20 t _x17 _x18)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c559 h t _x2 _x18 _x13 _x11 _x20)
  exact c1984 h _x4 h1 h0 _x26 _x27 _x25
theorem c2924 (_x15 : p 2 4) (_x11 : ¬ p 1 5) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c2922 h t _x11 _x8 _x24 _x25 _x26 _x27
  have h1 : p 0 6 := Classical.byContradiction (fun t => c2908 h t _x8 _x27 _x24 _x25 _x26)
  have h2 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h3 : ¬ p 0 2 := fun t => c1900 h h1 t _x15 _x25 _x27 _x26
  have h4 : ¬ p 1 6 := fun t => c2428 h t _x8 _x15 _x25 _x27 _x26
  have h5 : ¬ p 1 7 := fun t => c2426 h t _x8 _x15 _x24 _x26 _x27
  have h6 : p 0 4 := Classical.byContradiction (fun t => c751 h t h3 h0 h4 _x11 h2)
  have h7 : ¬ p 2 7 := fun t => c1924 h h1 h6 _x15 t _x27 _x26
  have h8 : p 3 5 := Classical.byContradiction (fun t => c2923 h t h7 h6 h5 h3 h0 _x11 _x25 _x26 _x27)
  have h9 : ¬ p 3 7 := fun t => c2008 h h1 h6 _x25 t h8 _x26
  have h10 : ¬ p 0 3 := fun t => c1976 h h1 t h8 _x27 _x25 _x24
  exact c635 h h10 h3 h0 h4 h5 h9
theorem c2925 (_x4 : p 0 4) (_x20 : p 3 5) (_x18 : ¬ p 2 7) (_x15 : ¬ p 2 4) (_x11 : ¬ p 1 5) (_x6 : p 0 6) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h1 : ¬ p 3 7 := fun t => c2008 h _x6 _x4 _x25 t _x20 _x26
  have h2 : ¬ p 3 6 := fun t => c2012 h _x6 _x4 _x25 _x27 _x20 t
  have h3 : p 1 3 := Classical.byContradiction (fun t => c2237 h _x11 t h1 _x18 _x15 h0)
  have h4 : ¬ p 1 4 := fun t => c1142 h _x6 _x4 t h3 _x20 _x26
  have h5 : ¬ p 1 7 := fun t => c2502 h t h3 _x20 _x26 _x24 _x25
  exact c2802 h h5 _x15 _x4 h2 _x6 h4 h1 _x24 _x25 _x26 _x27
theorem c2926 (_x13 : ¬ p 1 7) (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x18 : ¬ p 2 7) (_x15 : ¬ p 2 4) (_x11 : ¬ p 1 5) (_x8 : p 1 2) (_x23 : ¬ p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c871 h _x4 t _x18 _x13 _x11 _x23)
  have h1 : p 0 5 := Classical.byContradiction (fun t => c891 h t _x4 _x15 _x18 _x13 _x11)
  have h2 : p 3 7 := Classical.byContradiction (fun t => c1255 h _x4 _x3 t _x13 _x11 _x23)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c331 h _x4 _x3 t _x13 _x18 _x15)
  exact c532 h h1 h0 _x8 h3 h2 _x27
theorem c2927 (_x20 : p 3 5) (_x18 : ¬ p 2 7) (_x11 : ¬ p 1 5) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c2924 h t _x11 _x8 _x24 _x25 _x26 _x27
  have h1 : p 0 6 := Classical.byContradiction (fun t => c2908 h t _x8 _x27 _x24 _x25 _x26)
  have h2 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h3 : ¬ p 0 3 := fun t => c1976 h h1 t _x20 _x27 _x25 _x24
  have h4 : ¬ p 0 4 := fun t => c2925 h t _x20 _x18 h0 _x11 h1 _x24 _x25 _x26 _x27
  have h5 : p 1 7 := Classical.byContradiction (fun t => c2926 h t h4 h3 _x18 h0 _x11 _x8 h2 _x27)
  have h6 : ¬ p 2 5 := fun t => c2430 h h5 _x8 t _x26 _x24 _x25
  have h7 : ¬ p 1 3 := fun t => c2502 h h5 t _x20 _x26 _x24 _x25
  exact c91 h h4 h3 h7 _x11 h6 h0
theorem c2928 (_x2 : ¬ p 0 2) (_x4 : ¬ p 0 4) (_x18 : ¬ p 2 7) (_x11 : ¬ p 1 5) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c2927 h t _x18 _x11 _x8 _x24 _x25 _x26 _x27
  have h1 : ¬ p 2 6 := fun t => c2922 h t _x11 _x8 _x24 _x25 _x26 _x27
  have h2 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h3 : p 1 6 := Classical.byContradiction (fun t => c751 h _x4 _x2 h1 t _x11 h2)
  have h4 : p 3 7 := Classical.byContradiction (fun t => c1671 h _x4 _x2 _x18 t h0 h2)
  have h5 : p 3 6 := Classical.byContradiction (fun t => c1551 h _x4 _x2 h1 t h0 h2)
  have h6 : ¬ p 2 3 := fun t => c2284 h h3 _x8 t h4 _x25 _x24
  have h7 : p 1 3 := Classical.byContradiction (fun t => c63 h _x4 _x2 h6 t _x11 h2)
  have h8 : p 1 4 := Classical.byContradiction (fun t => c67 h _x4 _x2 h6 h0 _x11 t)
  exact c2512 h h8 h7 h5 _x26 _x27 _x25
theorem c2929 (_x4 : ¬ p 0 4) (_x18 : ¬ p 2 7) (_x11 : ¬ p 1 5) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c2927 h t _x18 _x11 _x8 _x24 _x25 _x26 _x27
  have h1 : ¬ p 2 4 := fun t => c2924 h t _x11 _x8 _x24 _x25 _x26 _x27
  have h2 : p 0 6 := Classical.byContradiction (fun t => c2908 h t _x8 _x27 _x24 _x25 _x26)
  have h3 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h4 : p 0 2 := Classical.byContradiction (fun t => c2928 h t _x4 _x18 _x11 _x8 _x24 _x25 _x26 _x27)
  have h5 : ¬ p 2 5 := fun t => c1904 h h2 h4 t _x27 _x25 _x24
  have h6 : ¬ p 1 7 := fun t => c1012 h h2 h4 _x8 t _x27 _x26
  have h7 : p 0 7 := Classical.byContradiction (fun t => c889 h t _x4 h1 h5 _x11 h6)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c2233 h h6 t h0 h3 h1 _x18)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c2275 h h6 _x11 h0 t h1 _x18)
  exact c290 h h7 h4 _x8 h8 h9 _x25
theorem c2930 (_x13 : ¬ p 1 7) (_x18 : ¬ p 2 7) (_x11 : ¬ p 1 5) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c2929 h t _x18 _x11 _x8 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 3 5 := fun t => c2927 h t _x18 _x11 _x8 _x24 _x25 _x26 _x27
  have h2 : ¬ p 2 4 := fun t => c2924 h t _x11 _x8 _x24 _x25 _x26 _x27
  have h3 : ¬ p 2 6 := fun t => c2922 h t _x11 _x8 _x24 _x25 _x26 _x27
  have h4 : p 0 6 := Classical.byContradiction (fun t => c2908 h t _x8 _x27 _x24 _x25 _x26)
  have h5 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h6 : p 1 3 := Classical.byContradiction (fun t => c2233 h _x13 t h1 h5 h2 _x18)
  have h7 : p 3 4 := Classical.byContradiction (fun t => c2275 h _x13 _x11 h1 t h2 _x18)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c2923 h h1 _x18 h0 _x13 t h3 _x11 _x25 _x26 _x27)
  exact c170 h h4 h8 _x8 h6 h7 _x24
theorem c2931 (_x18 : ¬ p 2 7) (_x11 : ¬ p 1 5) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c2924 h t _x11 _x8 _x24 _x25 _x26 _x27
  have h1 : p 0 6 := Classical.byContradiction (fun t => c2908 h t _x8 _x27 _x24 _x25 _x26)
  have h2 : ¬ p 3 5 := fun t => c2927 h t _x18 _x11 _x8 _x24 _x25 _x26 _x27
  have h3 : p 0 4 := Classical.byContradiction (fun t => c2929 h t _x18 _x11 _x8 _x24 _x25 _x26 _x27)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c2930 h t _x18 _x11 _x8 _x24 _x25 _x26 _x27)
  have h5 : ¬ p 1 4 := fun t => c1468 h h1 h3 t h4 _x27 _x26
  have h6 : ¬ p 0 2 := fun t => c1012 h h1 t _x8 h4 _x27 _x26
  have h7 : p 3 7 := Classical.byContradiction (fun t => c2251 h _x11 h5 h0 _x18 t h2)
  have h8 : p 0 3 := Classical.byContradiction (fun t => c71 h t h6 h0 h5 _x11 h2)
  exact c1992 h h3 h8 h7 _x27 _x26 _x24
theorem c2932 (_x20 : ¬ p 3 5) (_x11 : ¬ p 1 5) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c2908 h t _x8 _x27 _x24 _x25 _x26)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c2931 h t _x11 _x8 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 0 1 := fun t => c916 h h0 t _x8 h1 _x25 _x24
  have h3 : ¬ p 1 4 := fun t => c2448 h t _x8 h1 _x27 _x26 _x24
  have h4 : ¬ p 2 4 := fun t => c2924 h t _x11 _x8 _x24 _x25 _x26 _x27
  have h5 : ¬ p 2 6 := fun t => c2922 h t _x11 _x8 _x24 _x25 _x26 _x27
  have h6 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h7 : p 3 6 := Classical.byContradiction (fun t => c2131 h _x11 h3 h4 h5 t _x20)
  have h8 : ¬ p 1 3 := fun t => c2376 h t _x8 h1 _x27 _x26 h7
  have h9 : ¬ p 2 5 := fun t => c2898 h t h5 h7 h3 h1 _x8 h6 _x24 _x25 _x27
  have h10 : ¬ p 0 3 := fun t => c2900 h t h8 h7 _x11 h3 h1 _x24 _x25 _x26 _x27
  exact c27 h h10 h2 h3 h4 h9 _x20
theorem c2933 (_x11 : ¬ p 1 5) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c2908 h t _x8 _x27 _x24 _x25 _x26)
  have h1 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h2 : ¬ p 2 4 := fun t => c2924 h t _x11 _x8 _x24 _x25 _x26 _x27
  have h3 : p 2 7 := Classical.byContradiction (fun t => c2931 h t _x11 _x8 _x24 _x25 _x26 _x27)
  have h4 : ¬ p 0 1 := fun t => c916 h h0 t _x8 h3 _x25 _x24
  have h5 : p 3 5 := Classical.byContradiction (fun t => c2932 h t _x11 _x8 _x24 _x25 _x26 _x27)
  have h6 : ¬ p 0 3 := fun t => c1976 h h0 t h5 _x27 _x25 _x24
  have h7 : ¬ p 2 3 := fun t => c2574 h h3 t h5 _x26 _x24 _x25
  exact c45 h h6 h4 _x11 h1 h2 h7
theorem c2935 (_x9 : ¬ p 1 3) (_x7 : ¬ p 0 7) (_x10 : p 1 4) (_x3 : ¬ p 0 3) (_x20 : p 3 5) (_x17 : ¬ p 2 6) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c645 h _x7 _x3 _x9 t _x17 _x18)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c605 h _x7 _x1 _x9 t _x17 _x18)
  exact c2540 h h0 _x10 _x25 _x27 _x20 h1
theorem c2936 (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x20 : p 3 5) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c2908 h t _x8 _x27 _x24 _x25 _x26)
  have h1 : ¬ p 0 3 := fun t => c1976 h h0 t _x20 _x27 _x25 _x24
  have h2 : p 1 5 := Classical.byContradiction (fun t => c2933 h t _x8 _x24 _x25 _x26 _x27)
  have h3 : ¬ p 2 6 := fun t => c2436 h h2 _x8 t _x24 _x25 _x27
  have h4 : ¬ p 2 7 := fun t => c2444 h h2 _x8 t _x25 _x24 _x26
  have h5 : ¬ p 0 1 := fun t => c1448 h h0 t h2 _x27 _x25 _x24
  have h6 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h7 : ¬ p 0 7 := fun t => c1506 h t h0 _x24 _x10 h2 _x27
  have h8 : p 1 3 := Classical.byContradiction (fun t => c2935 h t h7 _x10 h1 _x20 h3 h4 h5 _x25 _x27)
  have h9 : ¬ p 3 7 := fun t => c2516 h h2 h8 t _x25 _x24 _x26
  have h10 : ¬ p 0 5 := fun t => c1170 h h0 t _x20 h8 _x10 _x24
  exact c1709 h h10 h1 h9 h4 _x15 h6
theorem c2937 (_x15 : ¬ p 2 4) (_x20 : p 3 5) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 6 := Classical.byContradiction (fun t => c2908 h t _x8 _x27 _x24 _x25 _x26)
  have h1 : ¬ p 0 3 := fun t => c1976 h h0 t _x20 _x27 _x25 _x24
  have h2 : p 1 5 := Classical.byContradiction (fun t => c2933 h t _x8 _x24 _x25 _x26 _x27)
  have h3 : ¬ p 2 6 := fun t => c2436 h h2 _x8 t _x24 _x25 _x27
  have h4 : ¬ p 2 7 := fun t => c2444 h h2 _x8 t _x25 _x24 _x26
  have h5 : ¬ p 0 1 := fun t => c1448 h h0 t h2 _x27 _x25 _x24
  have h6 : ¬ p 1 4 := fun t => c2936 h t _x15 _x20 _x8 _x24 _x25 _x26 _x27
  have h7 : p 3 7 := Classical.byContradiction (fun t => c267 h h1 h5 h6 _x15 h4 t)
  have h8 : ¬ p 1 3 := fun t => c2516 h h2 t h7 _x25 _x24 _x26
  have h9 : ¬ p 1 6 := fun t => c2544 h t h2 _x20 h7 _x25 _x24
  have h10 : ¬ p 0 4 := fun t => c2008 h h0 t _x25 h7 _x20 _x26
  exact c211 h h10 h1 h8 h9 h3 _x15
theorem c2938 (_x20 : p 3 5) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c2933 h t _x8 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 2 7 := fun t => c2444 h h0 _x8 t _x25 _x24 _x26
  have h2 : p 0 6 := Classical.byContradiction (fun t => c2908 h t _x8 _x27 _x24 _x25 _x26)
  have h3 : ¬ p 0 3 := fun t => c1976 h h2 t _x20 _x27 _x25 _x24
  have h4 : p 2 4 := Classical.byContradiction (fun t => c2937 h t _x20 _x8 _x24 _x25 _x26 _x27)
  have h5 : ¬ p 0 2 := fun t => c1900 h h2 t h4 _x25 _x27 _x26
  have h6 : ¬ p 1 6 := fun t => c2428 h t _x8 h4 _x25 _x27 _x26
  have h7 : ¬ p 3 6 := fun t => c2062 h h0 _x8 h4 _x24 t _x20
  have h8 : ¬ p 1 7 := fun t => c2426 h t _x8 h4 _x24 _x26 _x27
  exact c641 h h3 h5 h1 h8 h6 h7
theorem c2939 (_x15 : p 2 4) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c2938 h t _x8 _x24 _x25 _x26 _x27
  have h1 : p 1 5 := Classical.byContradiction (fun t => c2933 h t _x8 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 2 6 := fun t => c2436 h h1 _x8 t _x24 _x25 _x27
  have h3 : ¬ p 2 7 := fun t => c2444 h h1 _x8 t _x25 _x24 _x26
  have h4 : p 0 6 := Classical.byContradiction (fun t => c2908 h t _x8 _x27 _x24 _x25 _x26)
  have h5 : ¬ p 0 1 := fun t => c1448 h h4 t h1 _x27 _x25 _x24
  have h6 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h7 : ¬ p 0 2 := fun t => c1900 h h4 t _x15 _x25 _x27 _x26
  have h8 : ¬ p 1 7 := fun t => c2426 h t _x8 _x15 _x24 _x26 _x27
  have h9 : ¬ p 0 4 := fun t => c766 h h4 t _x15 _x8 h1 _x26
  have h10 : p 3 7 := Classical.byContradiction (fun t => c1671 h h9 h7 h3 t h0 h6)
  have h11 : p 3 6 := Classical.byContradiction (fun t => c1551 h h9 h7 h2 t h0 h6)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c831 h h9 h5 h8 h3 t h6)
  exact c2604 h h12 _x15 _x24 h11 h10 _x27
theorem c2940 (_x9 : ¬ p 1 3) (_x15 : ¬ p 2 4) (_x20 : ¬ p 3 5) (_x18 : ¬ p 2 7) (_x1 : ¬ p 0 1) (_x6 : p 0 6) (_x8 : p 1 2) (_x23 : ¬ p 4 5) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c23 h t _x1 _x9 _x20 _x23 _x15)
  have h1 : p 1 7 := Classical.byContradiction (fun t => c2233 h t _x9 _x20 _x23 _x15 _x18)
  exact c1012 h _x6 h0 _x8 h1 _x27 _x26
theorem c2941 (_x13 : p 1 7) (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c2933 h t _x8 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h2 : p 0 6 := Classical.byContradiction (fun t => c2908 h t _x8 _x27 _x24 _x25 _x26)
  have h3 : ¬ p 0 1 := fun t => c1448 h h2 t h0 _x27 _x25 _x24
  have h4 : ¬ p 2 7 := fun t => c2444 h h0 _x8 t _x25 _x24 _x26
  have h5 : ¬ p 3 5 := fun t => c2938 h t _x8 _x24 _x25 _x26 _x27
  have h6 : ¬ p 2 4 := fun t => c2939 h t _x8 _x24 _x25 _x26 _x27
  have h7 : p 1 3 := Classical.byContradiction (fun t => c2940 h t h6 h5 h4 h3 h2 _x8 h1 _x26 _x27)
  have h8 : ¬ p 3 6 := fun t => c2508 h h0 h7 t _x24 _x25 _x27
  have h9 : ¬ p 2 6 := fun t => c2436 h h0 _x8 t _x24 _x25 _x27
  have h10 : ¬ p 2 5 := fun t => c2430 h _x13 _x8 t _x26 _x24 _x25
  have h11 : ¬ p 0 4 := fun t => c1480 h h2 t _x25 _x13 h0 _x26
  have h12 : ¬ p 0 3 := fun t => c1396 h h2 t h7 _x13 _x27 _x26
  exact c1591 h h11 h12 h8 h9 h10 h1
theorem c2942 (_x8 : p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h1 : p 0 6 := Classical.byContradiction (fun t => c2908 h t _x8 _x27 _x24 _x25 _x26)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c2933 h t _x8 _x24 _x25 _x26 _x27)
  have h3 : ¬ p 0 1 := fun t => c1448 h h1 t h2 _x27 _x25 _x24
  have h4 : ¬ p 2 7 := fun t => c2444 h h2 _x8 t _x25 _x24 _x26
  have h5 : ¬ p 2 6 := fun t => c2436 h h2 _x8 t _x24 _x25 _x27
  have h6 : ¬ p 3 5 := fun t => c2938 h t _x8 _x24 _x25 _x26 _x27
  have h7 : ¬ p 2 4 := fun t => c2939 h t _x8 _x24 _x25 _x26 _x27
  have h8 : p 1 3 := Classical.byContradiction (fun t => c2940 h t h7 h6 h4 h3 h1 _x8 h0 _x26 _x27)
  have h9 : ¬ p 3 7 := fun t => c2516 h h2 h8 t _x25 _x24 _x26
  have h10 : ¬ p 3 6 := fun t => c2508 h h2 h8 t _x24 _x25 _x27
  have h11 : ¬ p 1 7 := fun t => c2941 h t _x8 _x24 _x25 _x26 _x27
  have h12 : p 1 4 := Classical.byContradiction (fun t => c2325 h h11 t h7 h5 h10 h9)
  have h13 : p 0 5 := Classical.byContradiction (fun t => c829 h t h3 h11 h4 h7 h0)
  have h14 : p 0 2 := Classical.byContradiction (fun t => c623 h t h3 h11 h9 h10 h5)
  exact c844 h h13 h14 _x8 h12 _x25 _x27
theorem c2943 (_x17 : ¬ p 2 6) (_x22 : ¬ p 3 7) (_x13 : ¬ p 1 7) (_x21 : ¬ p 3 6) (_x6 : p 0 6) (_x11 : p 1 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c1448 h _x6 t _x11 _x27 _x25 _x24
  have h1 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h2 : p 0 7 := Classical.byContradiction (fun t => c601 h t h0 h1 _x17 _x21 _x22)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c623 h t h0 _x13 _x22 _x21 _x17)
  have h4 : ¬ p 1 4 := fun t => c1510 h h2 _x6 _x26 _x11 t _x25
  have h5 : ¬ p 2 4 := fun t => c1898 h h2 h3 t _x24 _x26 _x27
  exact c2325 h _x13 h4 h5 _x17 _x21 _x22
theorem c2944 (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x9 : p 1 3) (_x13 : ¬ p 1 7) (_x21 : ¬ p 3 6) (_x6 : p 0 6) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h1 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h2 : p 3 5 := Classical.byContradiction (fun t => c2177 h _x13 h0 _x15 h1 t _x22)
  have h3 : ¬ p 0 3 := fun t => c1976 h _x6 t h2 _x27 _x25 _x24
  have h4 : p 0 4 := Classical.byContradiction (fun t => c345 h t h3 _x22 _x13 h0 _x15)
  have h5 : ¬ p 1 4 := fun t => c1142 h _x6 h4 t _x9 h2 _x26
  exact c2802 h _x13 _x15 h4 _x21 _x6 h5 _x22 _x24 _x25 _x26 _x27
theorem c2945 (_x9 : p 1 3) (_x13 : ¬ p 1 7) (_x21 : ¬ p 3 6) (_x6 : p 0 6) (_x11 : p 1 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c1448 h _x6 t _x11 _x27 _x25 _x24
  have h1 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h2 : ¬ p 3 7 := fun t => c2516 h _x11 _x9 t _x25 _x24 _x26
  have h3 : p 2 6 := Classical.byContradiction (fun t => c2943 h t h2 _x13 _x21 _x6 _x11 _x24 _x25 _x26 _x27)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c2944 h t h2 _x9 _x13 _x21 _x6 _x24 _x25 _x26 _x27)
  have h5 : ¬ p 0 5 := fun t => c1956 h _x6 t _x27 _x25 h4 h3
  have h6 : ¬ p 3 4 := fun t => c2104 h _x11 _x9 t h4 h3 _x26
  exact c1213 h h5 h0 _x13 h2 h6 h1
theorem c2946 (_x22 : ¬ p 3 7) (_x15 : p 2 4) (_x13 : ¬ p 1 7) (_x21 : ¬ p 3 6) (_x6 : p 0 6) (_x11 : p 1 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c1900 h _x6 t _x15 _x25 _x27 _x26
  have h1 : ¬ p 0 1 := fun t => c1448 h _x6 t _x11 _x27 _x25 _x24
  have h2 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h3 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h4 : p 2 6 := Classical.byContradiction (fun t => c2943 h t _x22 _x13 _x21 _x6 _x11 _x24 _x25 _x26 _x27)
  have h5 : ¬ p 0 5 := fun t => c1956 h _x6 t _x27 _x25 _x15 h4
  have h6 : ¬ p 1 6 := fun t => c2484 h t _x11 _x27 _x25 _x15 h4
  have h7 : p 3 5 := Classical.byContradiction (fun t => c537 h h5 h0 h2 _x13 _x22 t)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c1213 h h5 h1 _x13 _x22 t h3)
  have h9 : p 0 7 := Classical.byContradiction (fun t => c625 h t h0 h2 h6 _x21 _x22)
  exact c2034 h h9 _x6 _x24 h8 h7 _x27
theorem c2947 (_x17 : p 2 6) (_x22 : p 3 7) (_x15 : p 2 4) (_x1 : ¬ p 0 1) (_x6 : p 0 6) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 3 := fun t => c2592 h _x15 t _x22 _x27 _x26 _x24
  have h1 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h2 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h3 : ¬ p 0 5 := fun t => c1956 h _x6 t _x27 _x25 _x15 _x17
  have h4 : ¬ p 3 4 := fun t => c2596 h _x17 _x15 t _x22 _x27 _x26
  exact c1 h h3 _x1 h1 h0 h4 h2
theorem c2948 (_x15 : p 2 4) (_x13 : ¬ p 1 7) (_x21 : ¬ p 3 6) (_x6 : p 0 6) (_x11 : p 1 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c2945 h t _x13 _x21 _x6 _x11 _x24 _x25 _x26 _x27
  have h1 : ¬ p 0 1 := fun t => c1448 h _x6 t _x11 _x27 _x25 _x24
  have h2 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h3 : ¬ p 0 2 := fun t => c1900 h _x6 t _x15 _x25 _x27 _x26
  have h4 : p 3 7 := Classical.byContradiction (fun t => c2946 h t _x15 _x13 _x21 _x6 _x11 _x24 _x25 _x26 _x27)
  have h5 : ¬ p 2 6 := fun t => c2947 h t h4 _x15 h1 _x6 _x24 _x25 _x26 _x27
  have h6 : p 0 7 := Classical.byContradiction (fun t => c637 h t h3 h5 _x21 h0 _x13)
  have h7 : ¬ p 1 4 := fun t => c1510 h h6 _x6 _x26 _x11 t _x25
  have h8 : ¬ p 2 5 := fun t => c1966 h h6 _x6 _x26 t _x15 _x25
  exact c2119 h h7 h0 _x21 h5 h8 h2
theorem c2949 (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x21 : ¬ p 3 6) (_x1 : ¬ p 0 1) (_x6 : p 0 6) (_x11 : p 1 5) (_x23 : ¬ p 4 5) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c141 h t _x1 _x9 _x21 _x17 _x15)
  have h1 : ¬ p 1 6 := fun t => c1484 h _x6 h0 _x25 _x27 _x11 t
  have h2 : ¬ p 3 5 := fun t => c2008 h _x6 h0 _x25 _x22 t _x26
  exact c2113 h h1 _x9 h2 _x23 _x15 _x17
theorem c2950 (_x20 : ¬ p 3 5) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x21 : ¬ p 3 6) (_x1 : ¬ p 0 1) (_x6 : p 0 6) (_x11 : p 1 5) (_x8 : ¬ p 1 2) (_x23 : ¬ p 4 5) (_x27 : p 5 7) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c2057 h t _x8 _x15 _x23 _x20 _x21)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c7 h t _x1 _x8 _x15 _x23 _x20)
  exact c1412 h _x6 h1 _x22 _x27 _x11 h0
theorem c2951 (_x22 : p 3 7) (_x13 : ¬ p 1 7) (_x21 : ¬ p 3 6) (_x6 : p 0 6) (_x11 : p 1 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c2948 h t _x13 _x21 _x6 _x11 _x24 _x25 _x26 _x27
  have h1 : ¬ p 1 3 := fun t => c2945 h t _x13 _x21 _x6 _x11 _x24 _x25 _x26 _x27
  have h2 : ¬ p 0 1 := fun t => c1448 h _x6 t _x11 _x27 _x25 _x24
  have h3 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h4 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h5 : p 2 6 := Classical.byContradiction (fun t => c2949 h t _x22 h0 h1 _x21 h2 _x6 _x11 h4 _x25 _x26 _x27)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c2950 h t _x22 h0 _x21 h2 _x6 _x11 h3 h4 _x27)
  have h7 : ¬ p 0 3 := fun t => c1976 h _x6 t h6 _x27 _x25 _x24
  have h8 : ¬ p 2 5 := fun t => c2616 h h5 t h6 _x22 _x25 _x24
  have h9 : ¬ p 0 4 := fun t => c2008 h _x6 t _x25 _x22 h6 _x26
  exact c87 h h9 h7 h1 h3 h8 h4
theorem c2952 (_x13 : ¬ p 1 7) (_x21 : ¬ p 3 6) (_x6 : p 0 6) (_x11 : p 1 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c1448 h _x6 t _x11 _x27 _x25 _x24
  have h1 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h2 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h3 : ¬ p 1 3 := fun t => c2945 h t _x13 _x21 _x6 _x11 _x24 _x25 _x26 _x27
  have h4 : ¬ p 2 4 := fun t => c2948 h t _x13 _x21 _x6 _x11 _x24 _x25 _x26 _x27
  have h5 : ¬ p 3 7 := fun t => c2951 h t _x13 _x21 _x6 _x11 _x24 _x25 _x26 _x27
  have h6 : p 2 6 := Classical.byContradiction (fun t => c2943 h t h5 _x13 _x21 _x6 _x11 _x24 _x25 _x26 _x27)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c2177 h _x13 h1 h4 h2 t h5)
  have h8 : ¬ p 0 3 := fun t => c1976 h _x6 t h7 _x27 _x25 _x24
  have h9 : p 0 4 := Classical.byContradiction (fun t => c345 h t h8 h5 _x13 h1 h4)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c85 h t h8 h3 h1 h4 h2)
  have h11 : ¬ p 0 2 := fun t => c2830 h t h8 _x21 _x13 h9 h0 _x24 _x25 _x26 _x27
  have h12 : ¬ p 1 6 := fun t => c1484 h _x6 h9 _x25 _x27 _x11 t
  have h13 : ¬ p 2 7 := fun t => c1932 h h10 h9 _x24 h6 t _x27
  exact c641 h h8 h11 h13 _x13 h12 _x21
theorem c2953 (_x20 : p 3 5) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x13 : p 1 7) (_x6 : p 0 6) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h1 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h2 : ¬ p 0 3 := fun t => c1976 h _x6 t _x20 _x27 _x25 _x24
  have h3 : ¬ p 1 3 := fun t => c2502 h _x13 t _x20 _x26 _x24 _x25
  exact c85 h _x5 h2 h3 h0 _x15 h1
theorem c2954 (_x15 : ¬ p 2 4) (_x21 : ¬ p 3 6) (_x6 : p 0 6) (_x11 : p 1 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 1 7 := Classical.byContradiction (fun t => c2952 h t _x21 _x6 _x11 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 0 5 := fun t => c1488 h _x6 t _x11 h0 _x25 _x24
  have h2 : ¬ p 0 4 := fun t => c1480 h _x6 t _x25 h0 _x11 _x26
  have h3 : ¬ p 0 1 := fun t => c1448 h _x6 t _x11 _x27 _x25 _x24
  have h4 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h5 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h6 : ¬ p 3 5 := fun t => c2953 h t _x15 h1 h0 _x6 _x24 _x25 _x26 _x27
  have h7 : p 1 6 := Classical.byContradiction (fun t => c2057 h t h4 _x15 h5 h6 _x21)
  have h8 : p 0 3 := Classical.byContradiction (fun t => c7 h t h3 h4 _x15 h5 h6)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c3 h h2 h3 h4 t h6 h5)
  have h10 : ¬ p 2 7 := fun t => c652 h _x6 h8 h9 t h0 h7
  have h11 : ¬ p 3 7 := fun t => c2950 h h6 t _x15 _x21 h3 _x6 _x11 h4 h5 _x27
  exact c1723 h h1 h2 _x15 h10 h11 h6
theorem c2955 (_x21 : ¬ p 3 6) (_x6 : p 0 6) (_x11 : p 1 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c1448 h _x6 t _x11 _x27 _x25 _x24
  have h1 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h2 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h3 : p 1 7 := Classical.byContradiction (fun t => c2952 h t _x21 _x6 _x11 _x24 _x25 _x26 _x27)
  have h4 : ¬ p 0 4 := fun t => c1480 h _x6 t _x25 h3 _x11 _x26
  have h5 : p 2 4 := Classical.byContradiction (fun t => c2954 h t _x21 _x6 _x11 _x24 _x25 _x26 _x27)
  have h6 : ¬ p 0 2 := fun t => c1900 h _x6 t h5 _x25 _x27 _x26
  have h7 : ¬ p 2 7 := fun t => c2480 h h3 _x11 _x26 _x24 h5 t
  have h8 : ¬ p 2 6 := fun t => c2478 h h3 _x11 _x26 t h5 _x25
  have h9 : p 3 4 := Classical.byContradiction (fun t => c129 h h4 h0 h1 h8 _x21 t)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c1551 h h4 h6 h8 _x21 t h2)
  have h11 : ¬ p 0 3 := fun t => c1972 h _x6 t h9 _x25 _x27 _x26
  have h12 : ¬ p 0 7 := fun t => c2034 h t _x6 _x24 h9 h10 _x27
  have h13 : ¬ p 1 6 := fun t => c2562 h h3 t _x24 h9 h10 _x27
  exact c653 h h12 h11 _x21 h13 h1 h7
theorem c2956 (_x13 : p 1 7) (_x6 : p 0 6) (_x11 : p 1 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c2955 h t _x6 _x11 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 1 3 := fun t => c2508 h _x11 t h0 _x24 _x25 _x27
  have h2 : ¬ p 0 1 := fun t => c1448 h _x6 t _x11 _x27 _x25 _x24
  have h3 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h4 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h5 : ¬ p 3 4 := fun t => c2550 h _x13 _x11 _x26 h0 t _x25
  have h6 : ¬ p 0 4 := fun t => c1480 h _x6 t _x25 _x13 _x11 _x26
  have h7 : ¬ p 0 5 := fun t => c1488 h _x6 t _x11 _x13 _x25 _x24
  have h8 : ¬ p 3 5 := fun t => c2542 h _x13 _x11 t h0 _x24 _x25
  have h9 : p 2 5 := Classical.byContradiction (fun t => c9 h h6 h2 h3 t h8 h5)
  have h10 : p 0 2 := Classical.byContradiction (fun t => c49 h h7 t h3 h1 h5 h4)
  exact c1904 h _x6 h10 h9 _x27 _x25 _x24
theorem c2957 (_x4 : ¬ p 0 4) (_x20 : ¬ p 3 5) (_x13 : ¬ p 1 7) (_x9 : ¬ p 1 3) (_x21 : p 3 6) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 2) (_x23 : ¬ p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1279 h t _x4 _x23 _x20 _x9 _x13)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c3 h _x4 _x1 _x8 t _x20 _x23)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c51 h _x4 t _x8 _x9 _x20 _x23)
  exact c1754 h h0 h2 h1 _x21 _x24 _x25
theorem c2958 (_x20 : ¬ p 3 5) (_x6 : p 0 6) (_x11 : p 1 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c2956 h t _x6 _x11 _x24 _x25 _x26 _x27
  have h1 : p 3 6 := Classical.byContradiction (fun t => c2955 h t _x6 _x11 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 1 3 := fun t => c2508 h _x11 t h1 _x24 _x25 _x27
  have h3 : ¬ p 0 1 := fun t => c1448 h _x6 t _x11 _x27 _x25 _x24
  have h4 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h5 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h6 : p 0 4 := Classical.byContradiction (fun t => c2957 h t _x20 h0 h2 h1 h3 h4 h5 _x24 _x25)
  have h7 : ¬ p 1 6 := fun t => c1484 h _x6 h6 _x25 _x27 _x11 t
  have h8 : ¬ p 0 3 := fun t => c1984 h h6 t h1 _x26 _x27 _x25
  have h9 : p 2 4 := Classical.byContradiction (fun t => c7 h h8 h3 h4 t h5 _x20)
  have h10 : ¬ p 0 2 := fun t => c1900 h _x6 t h9 _x25 _x27 _x26
  have h11 : ¬ p 2 3 := fun t => c2584 h h9 t h1 _x26 _x27 _x25
  have h12 : ¬ p 2 7 := fun t => c1924 h _x6 h6 h9 t _x27 _x26
  have h13 : p 1 4 := Classical.byContradiction (fun t => c55 h h8 h10 h4 t h5 _x20)
  have h14 : p 0 5 := Classical.byContradiction (fun t => c557 h t h10 h12 h0 h2 _x20)
  have h15 : ¬ p 0 7 := fun t => c1506 h t _x6 _x24 h13 _x11 _x27
  have h16 : ¬ p 2 6 := fun t => c784 h _x6 h14 _x11 h13 h9 t
  exact c649 h h15 h8 h11 h16 h7 h0
theorem c2959 (_x6 : p 0 6) (_x11 : p 1 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h1 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h2 : ¬ p 0 1 := fun t => c1448 h _x6 t _x11 _x27 _x25 _x24
  have h3 : p 3 6 := Classical.byContradiction (fun t => c2955 h t _x6 _x11 _x24 _x25 _x26 _x27)
  have h4 : ¬ p 1 3 := fun t => c2508 h _x11 t h3 _x24 _x25 _x27
  have h5 : ¬ p 1 7 := fun t => c2956 h t _x6 _x11 _x24 _x25 _x26 _x27
  have h6 : p 3 5 := Classical.byContradiction (fun t => c2958 h t _x6 _x11 _x24 _x25 _x26 _x27)
  have h7 : ¬ p 0 3 := fun t => c1976 h _x6 t h6 _x27 _x25 _x24
  have h8 : ¬ p 0 4 := fun t => c2012 h _x6 t _x25 _x27 h6 h3
  have h9 : p 2 5 := Classical.byContradiction (fun t => c87 h h8 h7 h4 h0 t h1)
  have h10 : ¬ p 0 2 := fun t => c1904 h _x6 t h9 _x27 _x25 _x24
  have h11 : ¬ p 2 7 := fun t => c2614 h t h9 h6 h3 _x24 _x25
  have h12 : ¬ p 2 3 := fun t => c2580 h h9 t h3 _x24 _x25 _x27
  have h13 : p 3 4 := Classical.byContradiction (fun t => c317 h h8 h10 h11 h5 h4 t)
  have h14 : p 1 4 := Classical.byContradiction (fun t => c339 h h8 h7 h12 h11 h5 t)
  have h15 : ¬ p 0 7 := fun t => c2034 h t _x6 _x24 h13 h6 _x27
  have h16 : ¬ p 2 6 := fun t => c2628 h t h9 _x27 _x25 h13 h3
  exact c2935 h h4 h15 h14 h7 h6 h16 h11 h2 _x25 _x27
theorem c2960 (_x7 : ¬ p 0 7) (_x2 : ¬ p 0 2) (_x4 : ¬ p 0 4) (_x20 : p 3 5) (_x13 : ¬ p 1 7) (_x9 : ¬ p 1 3) (_x21 : p 3 6) (_x6 : ¬ p 0 6) (_x8 : ¬ p 1 2) (_x23 : ¬ p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c895 h _x7 _x4 _x23 t _x8 _x13)
  have h1 : ¬ p 2 7 := fun t => c2614 h t h0 _x20 _x21 _x24 _x25
  have h2 : ¬ p 2 3 := fun t => c2580 h h0 t _x21 _x24 _x25 _x27
  have h3 : p 3 4 := Classical.byContradiction (fun t => c317 h _x4 _x2 h1 _x13 _x9 t)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c667 h _x7 _x6 t h2 _x9 _x13)
  exact c2628 h h4 h0 _x27 _x25 h3 _x21
theorem c2961 (_x2 : ¬ p 0 2) (_x4 : ¬ p 0 4) (_x20 : p 3 5) (_x13 : ¬ p 1 7) (_x9 : ¬ p 1 3) (_x21 : p 3 6) (_x6 : ¬ p 0 6) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h1 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h2 : p 0 7 := Classical.byContradiction (fun t => c2960 h t _x2 _x4 _x20 _x13 _x9 _x21 _x6 h0 h1 _x24 _x25 _x27)
  have h3 : ¬ p 0 5 := fun t => c2014 h h2 t _x20 _x21 _x24 _x25
  have h4 : ¬ p 0 3 := fun t => c1974 h h2 t _x20 _x26 _x24 _x25
  have h5 : p 3 4 := Classical.byContradiction (fun t => c49 h h3 _x2 h0 _x9 t h1)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c85 h h3 h4 _x9 h0 t h1)
  have h7 : p 2 5 := Classical.byContradiction (fun t => c87 h _x4 h4 _x9 h0 t h1)
  have h8 : ¬ p 2 7 := fun t => c2594 h t h6 h5 _x21 _x26 _x27
  have h9 : ¬ p 2 6 := fun t => c2628 h t h7 _x27 _x25 h5 _x21
  exact c647 h _x6 h4 _x9 _x13 h8 h9
theorem c2962 (_x7 : p 0 7) (_x2 : p 0 2) (_x20 : p 3 5) (_x9 : ¬ p 1 3) (_x21 : p 3 6) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h1 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h2 : ¬ p 2 4 := fun t => c1898 h _x7 _x2 t _x24 _x26 _x27
  have h3 : ¬ p 0 5 := fun t => c2014 h _x7 t _x20 _x21 _x24 _x25
  have h4 : ¬ p 0 3 := fun t => c1974 h _x7 t _x20 _x26 _x24 _x25
  exact c85 h h3 h4 _x9 h0 h2 h1
theorem c2963 (_x4 : ¬ p 0 4) (_x20 : p 3 5) (_x13 : ¬ p 1 7) (_x9 : ¬ p 1 3) (_x21 : p 3 6) (_x6 : ¬ p 0 6) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h1 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h2 : p 0 2 := Classical.byContradiction (fun t => c2961 h t _x4 _x20 _x13 _x9 _x21 _x6 _x24 _x25 _x26 _x27)
  have h3 : ¬ p 0 7 := fun t => c2962 h t h2 _x20 _x9 _x21 _x24 _x25 _x26 _x27
  have h4 : p 2 5 := Classical.byContradiction (fun t => c895 h h3 _x4 h1 t h0 _x13)
  have h5 : ¬ p 2 7 := fun t => c2614 h t h4 _x20 _x21 _x24 _x25
  have h6 : ¬ p 2 3 := fun t => c2580 h h4 t _x21 _x24 _x25 _x27
  have h7 : p 1 4 := Classical.byContradiction (fun t => c351 h h3 _x4 t _x9 h6 h5)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c663 h h3 _x6 t _x9 h6 h5)
  exact c2540 h h8 h7 _x25 _x27 _x20 _x21
theorem c2964 (_x2 : p 0 2) (_x7 : ¬ p 0 7) (_x4 : p 0 4) (_x20 : p 3 5) (_x13 : ¬ p 1 7) (_x9 : ¬ p 1 3) (_x6 : ¬ p 0 6) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 6 := fun t => c1912 h _x4 _x2 t _x26 _x27 _x25
  have h1 : ¬ p 2 3 := fun t => c1520 h _x4 _x2 t _x20 _x26 _x24
  exact c667 h _x7 _x6 h0 h1 _x9 _x13
theorem c2965 (_x17 : p 2 6) (_x20 : p 3 5) (_x13 : ¬ p 1 7) (_x21 : p 3 6) (_x11 : p 1 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c2959 h t _x11 _x24 _x25 _x26 _x27
  have h1 : ¬ p 1 3 := fun t => c2508 h _x11 t _x21 _x24 _x25 _x27
  have h2 : p 0 4 := Classical.byContradiction (fun t => c2963 h t _x20 _x13 h1 _x21 h0 _x24 _x25 _x26 _x27)
  have h3 : ¬ p 0 7 := fun t => c2002 h t h2 _x24 _x21 _x20 _x27
  have h4 : ¬ p 0 2 := fun t => c2964 h t h3 h2 _x20 _x13 h1 h0 _x24 _x25 _x26 _x27
  have h5 : ¬ p 0 3 := fun t => c1984 h h2 t _x21 _x26 _x27 _x25
  have h6 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h7 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h8 : ¬ p 2 4 := fun t => c2612 h _x17 t _x25 _x27 _x20 _x21
  have h9 : p 0 5 := Classical.byContradiction (fun t => c911 h h3 t h7 h8 h6 _x13)
  have h10 : p 3 4 := Classical.byContradiction (fun t => c313 h h3 h4 h8 t h1 _x13)
  have h11 : ¬ p 1 6 := fun t => c1156 h h9 h2 h10 _x21 t _x11
  have h12 : ¬ p 2 7 := fun t => c1932 h h9 h2 _x24 _x17 t _x27
  have h13 : ¬ p 3 7 := fun t => c2010 h h9 h2 _x25 t _x21 _x26
  exact c659 h h0 h5 h13 h12 h6 h11
theorem c2966 (_x20 : p 3 5) (_x13 : ¬ p 1 7) (_x21 : p 3 6) (_x11 : p 1 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c2508 h _x11 t _x21 _x24 _x25 _x27
  have h1 : ¬ p 0 6 := fun t => c2959 h t _x11 _x24 _x25 _x26 _x27
  have h2 : p 0 4 := Classical.byContradiction (fun t => c2963 h t _x20 _x13 h0 _x21 h1 _x24 _x25 _x26 _x27)
  have h3 : ¬ p 0 3 := fun t => c1984 h h2 t _x21 _x26 _x27 _x25
  have h4 : ¬ p 0 7 := fun t => c2002 h t h2 _x24 _x21 _x20 _x27
  have h5 : ¬ p 2 6 := fun t => c2965 h t _x20 _x13 _x21 _x11 _x24 _x25 _x26 _x27
  have h6 : p 2 3 := Classical.byContradiction (fun t => c667 h h4 h1 h5 t h0 _x13)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c647 h h1 h3 h0 _x13 t h5)
  exact c2574 h h7 h6 _x20 _x26 _x24 _x25
theorem c2967 (_x7 : ¬ p 0 7) (_x3 : ¬ p 0 3) (_x13 : ¬ p 1 7) (_x21 : p 3 6) (_x11 : p 1 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c2966 h t _x13 _x21 _x11 _x24 _x25 _x26 _x27
  have h1 : ¬ p 1 3 := fun t => c2508 h _x11 t _x21 _x24 _x25 _x27
  have h2 : ¬ p 0 6 := fun t => c2959 h t _x11 _x24 _x25 _x26 _x27
  have h3 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h4 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h5 : p 2 5 := Classical.byContradiction (fun t => c583 h _x7 _x3 h0 t h3 _x13)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c1249 h _x7 _x3 h0 h4 t _x13)
  have h7 : ¬ p 2 3 := fun t => c2580 h h5 t _x21 _x24 _x25 _x27
  have h8 : ¬ p 3 7 := fun t => c2538 h _x11 h6 _x25 t _x21 _x26
  have h9 : p 2 6 := Classical.byContradiction (fun t => c667 h _x7 h2 t h7 h1 _x13)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c661 h _x7 h2 t h3 h7 h8)
  exact c2468 h h10 h6 _x25 _x27 h5 h9
theorem c2968 (_x4 : p 0 4) (_x13 : ¬ p 1 7) (_x21 : p 3 6) (_x11 : p 1 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 5 := fun t => c2966 h t _x13 _x21 _x11 _x24 _x25 _x26 _x27
  have h1 : ¬ p 0 6 := fun t => c2959 h t _x11 _x24 _x25 _x26 _x27
  have h2 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h3 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h4 : ¬ p 0 3 := fun t => c1984 h _x4 t _x21 _x26 _x27 _x25
  have h5 : p 0 7 := Classical.byContradiction (fun t => c2967 h t h4 _x13 _x21 _x11 _x24 _x25 _x26 _x27)
  have h6 : ¬ p 0 1 := fun t => c1446 h h5 t _x11 _x26 _x24 _x25
  have h7 : ¬ p 3 4 := fun t => c1994 h h5 _x4 t _x21 _x26 _x27
  have h8 : ¬ p 1 6 := fun t => c1474 h h5 _x4 _x24 t _x11 _x27
  have h9 : p 2 4 := Classical.byContradiction (fun t => c7 h h4 h6 h2 t h3 h0)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c11 h h4 h6 h2 t h3 h7)
  have h11 : ¬ p 0 2 := fun t => c1898 h h5 t h9 _x24 _x26 _x27
  have h12 : ¬ p 2 3 := fun t => c2584 h h9 t _x21 _x26 _x27 _x25
  have h13 : ¬ p 3 7 := fun t => c2604 h h10 h9 _x24 _x21 t _x27
  exact c631 h h1 h11 h12 h13 _x13 h8
theorem c2969 (_x13 : ¬ p 1 7) (_x21 : p 3 6) (_x11 : p 1 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 3 := fun t => c2508 h _x11 t _x21 _x24 _x25 _x27
  have h1 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h2 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h3 : ¬ p 3 5 := fun t => c2966 h t _x13 _x21 _x11 _x24 _x25 _x26 _x27
  have h4 : ¬ p 0 4 := fun t => c2968 h t _x13 _x21 _x11 _x24 _x25 _x26 _x27
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1279 h t h4 h2 h3 h0 _x13)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c2957 h h4 h3 _x13 h0 _x21 t h1 h2 _x24 _x25)
  exact c1446 h h5 h6 _x11 _x26 _x24 _x25
theorem c2970 (_x4 : ¬ p 0 4) (_x20 : ¬ p 3 5) (_x19 : ¬ p 3 4) (_x13 : p 1 7) (_x9 : ¬ p 1 3) (_x6 : ¬ p 0 6) (_x11 : p 1 5) (_x8 : ¬ p 1 2) (_x23 : ¬ p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c51 h _x4 t _x8 _x9 _x20 _x23)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c1159 h _x6 _x4 _x23 _x20 _x9 t)
  have h2 : p 2 6 := Classical.byContradiction (fun t => c237 h _x6 _x4 _x19 _x9 _x8 t)
  have h3 : ¬ p 0 1 := fun t => c936 h h0 t _x13 _x25 _x24 h2
  have h4 : ¬ p 0 5 := fun t => c1020 h t h0 h2 h1 _x13 _x27
  have h5 : ¬ p 2 4 := fun t => c2484 h h1 _x11 _x27 _x25 t h2
  exact c5 h h4 h3 _x8 h5 _x19 _x20
theorem c2971 (_x21 : p 3 6) (_x11 : p 1 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 6 := fun t => c2959 h t _x11 _x24 _x25 _x26 _x27
  have h1 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h2 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h3 : ¬ p 1 3 := fun t => c2508 h _x11 t _x21 _x24 _x25 _x27
  have h4 : p 1 7 := Classical.byContradiction (fun t => c2969 h t _x21 _x11 _x24 _x25 _x26 _x27)
  have h5 : ¬ p 3 4 := fun t => c2550 h h4 _x11 _x26 _x21 t _x25
  have h6 : ¬ p 3 5 := fun t => c2542 h h4 _x11 t _x21 _x24 _x25
  have h7 : p 0 4 := Classical.byContradiction (fun t => c2970 h t h6 h5 h4 h3 h0 _x11 h1 h2 _x24 _x25 _x27)
  have h8 : ¬ p 0 7 := fun t => c1478 h t h7 _x24 _x26 _x11 h4
  have h9 : ¬ p 0 3 := fun t => c1984 h h7 t _x21 _x26 _x27 _x25
  have h10 : ¬ p 0 1 := fun t => c1464 h h7 t h4 _x27 _x26 _x24
  have h11 : p 2 4 := Classical.byContradiction (fun t => c7 h h9 h10 h1 t h2 h6)
  have h12 : p 2 5 := Classical.byContradiction (fun t => c11 h h9 h10 h1 t h2 h5)
  have h13 : ¬ p 2 7 := fun t => c2480 h h4 _x11 _x26 _x24 h11 t
  have h14 : ¬ p 2 3 := fun t => c2584 h h11 t _x21 _x26 _x27 _x25
  have h15 : ¬ p 3 7 := fun t => c2604 h h12 h11 _x24 _x21 t _x27
  have h16 : ¬ p 1 4 := fun t => c2738 h h4 h8 h0 h3 t h12 h14 h11 _x24 _x26 _x27
  exact c2199 h h16 h1 h13 h15 h6 h2
theorem c2972 (_x4 : p 0 4) (_x20 : ¬ p 3 5) (_x13 : p 1 7) (_x11 : p 1 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c2971 h t _x11 _x24 _x25 _x26 _x27
  have h1 : ¬ p 0 6 := fun t => c2959 h t _x11 _x24 _x25 _x26 _x27
  have h2 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h3 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h4 : ¬ p 0 7 := fun t => c1478 h t _x4 _x24 _x26 _x11 _x13
  have h5 : ¬ p 0 1 := fun t => c1464 h _x4 t _x13 _x27 _x26 _x24
  have h6 : p 2 5 := Classical.byContradiction (fun t => c365 h h1 h5 h2 t _x20 h0)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c1073 h h1 h5 t h3 _x20 h0)
  have h8 : ¬ p 2 6 := fun t => c2458 h _x13 h7 _x24 t h6 _x27
  have h9 : ¬ p 2 7 := fun t => c2462 h _x13 h7 _x24 _x26 h6 t
  have h10 : p 0 5 := Classical.byContradiction (fun t => c369 h t h5 h2 h8 h0 _x20)
  have h11 : p 1 3 := Classical.byContradiction (fun t => c605 h h4 h5 t h0 h8 h9)
  have h12 : p 3 7 := Classical.byContradiction (fun t => c601 h h4 h5 h2 h8 h0 t)
  exact c1284 h h10 _x4 _x25 h12 h11 _x11
theorem c2973 (_x1 : ¬ p 0 1) (_x4 : ¬ p 0 4) (_x20 : ¬ p 3 5) (_x13 : p 1 7) (_x21 : ¬ p 3 6) (_x6 : ¬ p 0 6) (_x11 : p 1 5) (_x8 : ¬ p 1 2) (_x23 : ¬ p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c365 h _x6 _x1 _x8 t _x20 _x21)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c3 h _x4 _x1 _x8 t _x20 _x23)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c1073 h _x6 _x1 t _x23 _x20 _x21)
  have h3 : ¬ p 2 6 := fun t => c2458 h _x13 h2 _x24 t h0 _x27
  have h4 : ¬ p 3 4 := fun t => c2270 h _x13 _x11 h0 h1 t _x25
  exact c129 h _x4 _x1 _x8 h3 _x21 h4
theorem c2974 (_x17 : ¬ p 2 6) (_x7 : ¬ p 0 7) (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x20 : ¬ p 3 5) (_x13 : p 1 7) (_x21 : ¬ p 3 6) (_x11 : p 1 5) (_x24 : p 4 6) (_x26 : p 5 6) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c1603 h _x5 _x4 t _x17 _x21 _x20)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c1873 h _x7 _x5 _x20 _x21 _x17 t)
  exact c2480 h _x13 _x11 _x26 _x24 h0 h1
theorem c2975 (_x20 : ¬ p 3 5) (_x13 : p 1 7) (_x11 : p 1 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c2971 h t _x11 _x24 _x25 _x26 _x27
  have h1 : ¬ p 0 6 := fun t => c2959 h t _x11 _x24 _x25 _x26 _x27
  have h2 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h3 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h4 : ¬ p 0 4 := fun t => c2972 h t _x20 _x13 _x11 _x24 _x25 _x26 _x27
  have h5 : p 0 1 := Classical.byContradiction (fun t => c2973 h t h4 _x20 _x13 h0 h1 _x11 h2 h3 _x24 _x25 _x27)
  have h6 : ¬ p 0 5 := fun t => c1460 h t h5 _x13 _x25 _x24 _x26
  have h7 : ¬ p 0 7 := fun t => c1446 h t h5 _x11 _x26 _x24 _x25
  have h8 : p 2 6 := Classical.byContradiction (fun t => c2974 h t h7 h6 h4 _x20 _x13 h0 _x11 _x24 _x26)
  have h9 : ¬ p 2 5 := fun t => c2470 h _x13 _x11 t h8 _x24 _x25
  have h10 : ¬ p 2 4 := fun t => c2478 h _x13 _x11 _x26 h8 t _x25
  exact c1601 h h1 h4 h10 h9 _x20 h0
theorem c2976 (_x4 : ¬ p 0 4) (_x20 : p 3 5) (_x13 : p 1 7) (_x21 : ¬ p 3 6) (_x6 : ¬ p 0 6) (_x11 : p 1 5) (_x8 : ¬ p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : ¬ p 1 3 := fun t => c2502 h _x13 t _x20 _x26 _x24 _x25
  have h1 : p 2 4 := Classical.byContradiction (fun t => c233 h _x6 _x4 t _x8 h0 _x21)
  have h2 : ¬ p 2 7 := fun t => c2480 h _x13 _x11 _x26 _x24 h1 t
  have h3 : ¬ p 2 6 := fun t => c2478 h _x13 _x11 _x26 t h1 _x25
  have h4 : ¬ p 2 3 := fun t => c2274 h _x13 _x11 _x20 t h1 _x25
  have h5 : p 0 7 := Classical.byContradiction (fun t => c669 h t _x6 _x21 h0 _x8 h2)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c231 h _x6 _x4 t h0 h4 h3)
  have h7 : ¬ p 0 1 := fun t => c1446 h h5 t _x11 _x26 _x24 _x25
  have h8 : ¬ p 3 7 := fun t => c2534 h _x13 h6 _x24 _x26 _x20 t
  exact c603 h _x6 h7 _x8 h2 h8 _x21
theorem c2977 (_x13 : p 1 7) (_x11 : p 1 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 6 := fun t => c2971 h t _x11 _x24 _x25 _x26 _x27
  have h1 : ¬ p 0 6 := fun t => c2959 h t _x11 _x24 _x25 _x26 _x27
  have h2 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h3 : p 3 5 := Classical.byContradiction (fun t => c2975 h t _x13 _x11 _x24 _x25 _x26 _x27)
  have h4 : ¬ p 1 3 := fun t => c2502 h _x13 t h3 _x26 _x24 _x25
  have h5 : p 0 4 := Classical.byContradiction (fun t => c2976 h t h3 _x13 h0 h1 _x11 h2 _x24 _x25 _x26)
  have h6 : ¬ p 0 7 := fun t => c1478 h t h5 _x24 _x26 _x11 _x13
  have h7 : ¬ p 0 1 := fun t => c1464 h h5 t _x13 _x27 _x26 _x24
  have h8 : p 2 7 := Classical.byContradiction (fun t => c669 h h6 h1 h0 h4 h2 t)
  have h9 : ¬ p 2 4 := fun t => c2480 h _x13 _x11 _x26 _x24 t h8
  have h10 : p 3 4 := Classical.byContradiction (fun t => c125 h h1 h7 h2 h9 t h0)
  have h11 : ¬ p 2 6 := fun t => c2638 h h8 t _x26 h3 h10 _x25
  have h12 : ¬ p 3 7 := fun t => c2552 h _x13 _x11 _x26 _x24 h10 t
  exact c665 h h6 h1 h11 h2 h4 h12
theorem c2978 (_x7 : ¬ p 0 7) (_x17 : ¬ p 2 6) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x13 : ¬ p 1 7) (_x21 : ¬ p 3 6) (_x8 : ¬ p 1 2) (_x24 : p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c655 h _x7 t _x21 _x17 _x8 _x13)
  have h1 : p 3 7 := Classical.byContradiction (fun t => c601 h _x7 _x1 _x8 _x17 _x21 t)
  exact c1992 h _x4 h0 h1 _x27 _x26 _x24
theorem c2979 (_x17 : ¬ p 2 6) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x20 : p 3 5) (_x11 : p 1 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c2977 h t _x11 _x24 _x25 _x26 _x27
  have h1 : ¬ p 3 6 := fun t => c2971 h t _x11 _x24 _x25 _x26 _x27
  have h2 : ¬ p 0 6 := fun t => c2959 h t _x11 _x24 _x25 _x26 _x27
  have h3 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h4 : p 0 7 := Classical.byContradiction (fun t => c2978 h t _x17 _x1 _x4 h0 h1 h3 _x24 _x26 _x27)
  have h5 : ¬ p 3 7 := fun t => c2006 h h4 _x4 _x24 _x26 _x20 t
  have h6 : ¬ p 0 3 := fun t => c1974 h h4 t _x20 _x26 _x24 _x25
  exact c657 h h2 h6 h5 h0 h3 _x17
theorem c2980 (_x17 : p 2 6) (_x4 : p 0 4) (_x20 : p 3 5) (_x11 : p 1 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c2977 h t _x11 _x24 _x25 _x26 _x27
  have h1 : ¬ p 3 6 := fun t => c2971 h t _x11 _x24 _x25 _x26 _x27
  have h2 : ¬ p 0 6 := fun t => c2959 h t _x11 _x24 _x25 _x26 _x27
  have h3 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h4 : ¬ p 2 3 := fun t => c2576 h _x17 t _x20 _x27 _x25 _x24
  have h5 : ¬ p 0 2 := fun t => c1912 h _x4 t _x17 _x26 _x27 _x25
  have h6 : p 0 7 := Classical.byContradiction (fun t => c671 h t h2 h1 h4 h3 h0)
  have h7 : p 3 7 := Classical.byContradiction (fun t => c627 h h2 h5 h3 h0 t h1)
  exact c2006 h h6 _x4 _x24 _x26 _x20 h7
theorem c2981 (_x4 : p 0 4) (_x20 : p 3 5) (_x11 : p 1 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c2977 h t _x11 _x24 _x25 _x26 _x27
  have h1 : ¬ p 0 6 := fun t => c2959 h t _x11 _x24 _x25 _x26 _x27
  have h2 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h3 : ¬ p 2 6 := fun t => c2980 h t _x4 _x20 _x11 _x24 _x25 _x26 _x27
  have h4 : p 0 1 := Classical.byContradiction (fun t => c2979 h h3 t _x4 _x20 _x11 _x24 _x25 _x26 _x27)
  have h5 : ¬ p 1 3 := fun t => c1184 h _x4 h4 t _x20 _x27 _x25
  have h6 : ¬ p 3 7 := fun t => c1204 h _x4 h4 _x11 _x20 t _x25
  exact c2857 h h3 _x20 h5 h2 h0 h1 h6 _x24 _x25 _x26
theorem c2982 (_x1 : p 0 1) (_x20 : p 3 5) (_x11 : p 1 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c2981 h t _x20 _x11 _x24 _x25 _x26 _x27
  have h1 : ¬ p 1 7 := fun t => c2977 h t _x11 _x24 _x25 _x26 _x27
  have h2 : ¬ p 3 6 := fun t => c2971 h t _x11 _x24 _x25 _x26 _x27
  have h3 : ¬ p 0 6 := fun t => c2959 h t _x11 _x24 _x25 _x26 _x27
  have h4 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h5 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h6 : ¬ p 0 7 := fun t => c1446 h t _x1 _x11 _x26 _x24 _x25
  have h7 : p 2 5 := Classical.byContradiction (fun t => c895 h h6 h0 h5 t h4 h1)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c671 h h6 h3 h2 t h4 h1)
  have h9 : ¬ p 3 7 := fun t => c2588 h h7 h8 t _x25 _x24 _x26
  have h10 : ¬ p 2 6 := fun t => c2576 h t h8 _x20 _x27 _x25 _x24
  have h11 : p 1 4 := Classical.byContradiction (fun t => c1343 h h3 h0 t h1 h9 h2)
  have h12 : p 0 3 := Classical.byContradiction (fun t => c657 h h3 t h9 h1 h4 h10)
  exact c1200 h h12 _x1 h11 _x25 _x27 _x20
theorem c2983 (_x22 : ¬ p 3 7) (_x17 : ¬ p 2 6) (_x1 : ¬ p 0 1) (_x4 : ¬ p 0 4) (_x20 : p 3 5) (_x13 : ¬ p 1 7) (_x21 : ¬ p 3 6) (_x6 : ¬ p 0 6) (_x8 : ¬ p 1 2) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c1343 h _x6 _x4 t _x13 _x22 _x21)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c627 h _x6 t _x8 _x13 _x22 _x21)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c603 h _x6 _x1 _x8 t _x22 _x21)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c2857 h _x17 _x20 t _x8 _x13 _x6 _x22 _x24 _x25 _x26)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c657 h _x6 t _x22 _x13 _x8 _x17)
  exact c324 h h4 h1 h2 _x25 h0 h3
theorem c2984 (_x22 : p 3 7) (_x20 : p 3 5) (_x11 : p 1 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 1 := fun t => c2982 h t _x20 _x11 _x24 _x25 _x26 _x27
  have h1 : ¬ p 0 4 := fun t => c2981 h t _x20 _x11 _x24 _x25 _x26 _x27
  have h2 : ¬ p 1 7 := fun t => c2977 h t _x11 _x24 _x25 _x26 _x27
  have h3 : ¬ p 3 6 := fun t => c2971 h t _x11 _x24 _x25 _x26 _x27
  have h4 : ¬ p 0 6 := fun t => c2959 h t _x11 _x24 _x25 _x26 _x27
  have h5 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h6 : ¬ p 1 3 := fun t => c2516 h _x11 t _x22 _x25 _x24 _x26
  have h7 : p 2 4 := Classical.byContradiction (fun t => c233 h h4 h1 t h5 h6 h3)
  have h8 : ¬ p 2 7 := fun t => c2606 h t h7 _x24 _x26 _x20 _x22
  have h9 : ¬ p 2 3 := fun t => c2592 h h7 t _x22 _x27 _x26 _x24
  exact c617 h h4 h0 h2 h8 h9 h3
theorem c2985 (_x20 : p 3 5) (_x11 : p 1 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 7 := fun t => c2977 h t _x11 _x24 _x25 _x26 _x27
  have h1 : ¬ p 3 6 := fun t => c2971 h t _x11 _x24 _x25 _x26 _x27
  have h2 : ¬ p 0 6 := fun t => c2959 h t _x11 _x24 _x25 _x26 _x27
  have h3 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h4 : ¬ p 0 4 := fun t => c2981 h t _x20 _x11 _x24 _x25 _x26 _x27
  have h5 : ¬ p 0 1 := fun t => c2982 h t _x20 _x11 _x24 _x25 _x26 _x27
  have h6 : ¬ p 3 7 := fun t => c2984 h t _x20 _x11 _x24 _x25 _x26 _x27
  have h7 : p 1 4 := Classical.byContradiction (fun t => c1343 h h2 h4 t h0 h6 h1)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c603 h h2 h5 h3 t h6 h1)
  have h9 : p 2 6 := Classical.byContradiction (fun t => c2983 h h6 t h5 h4 _x20 h0 h1 h2 h3 _x24 _x25 _x26)
  exact c2466 h _x11 h7 _x25 h8 h9 _x26
theorem c2986 (_x1 : ¬ p 0 1) (_x4 : ¬ p 0 4) (_x20 : ¬ p 3 5) (_x13 : ¬ p 1 7) (_x21 : ¬ p 3 6) (_x6 : ¬ p 0 6) (_x8 : ¬ p 1 2) (_x23 : ¬ p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c365 h _x6 _x1 _x8 t _x20 _x21)
  have h1 : p 3 7 := Classical.byContradiction (fun t => c1215 h _x4 _x1 _x13 t _x20 _x23)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c3 h _x4 _x1 _x8 t _x20 _x23)
  exact c2588 h h0 h2 h1 _x25 _x24 _x26
theorem c2987 (_x4 : ¬ p 0 4) (_x20 : ¬ p 3 5) (_x13 : ¬ p 1 7) (_x21 : ¬ p 3 6) (_x6 : ¬ p 0 6) (_x11 : p 1 5) (_x8 : ¬ p 1 2) (_x23 : ¬ p 4 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c2986 h t _x4 _x20 _x13 _x21 _x6 _x8 _x23 _x24 _x25 _x26)
  have h1 : ¬ p 0 7 := fun t => c1446 h t h0 _x11 _x26 _x24 _x25
  have h2 : p 2 5 := Classical.byContradiction (fun t => c895 h h1 _x4 _x23 t _x8 _x13)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c671 h h1 _x6 _x21 t _x8 _x13)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c1279 h h1 _x4 _x23 _x20 t _x13)
  have h5 : ¬ p 3 7 := fun t => c2588 h h2 h3 t _x25 _x24 _x26
  have h6 : ¬ p 1 4 := fun t => c2096 h t h4 h3 h2 _x26 _x24
  exact c1343 h _x6 _x4 h6 _x13 h5 _x21
theorem c2988 (_x1 : p 0 1) (_x11 : p 1 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h1 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h2 : ¬ p 0 6 := fun t => c2959 h t _x11 _x24 _x25 _x26 _x27
  have h3 : ¬ p 3 6 := fun t => c2971 h t _x11 _x24 _x25 _x26 _x27
  have h4 : ¬ p 1 7 := fun t => c2977 h t _x11 _x24 _x25 _x26 _x27
  have h5 : ¬ p 3 5 := fun t => c2985 h t _x11 _x24 _x25 _x26 _x27
  have h6 : p 0 4 := Classical.byContradiction (fun t => c2987 h t h5 h4 h3 h2 _x11 h1 h0 _x24 _x25 _x26)
  have h7 : ¬ p 1 6 := fun t => c1456 h h6 _x1 t _x26 _x27 _x25
  have h8 : ¬ p 0 7 := fun t => c1446 h t _x1 _x11 _x26 _x24 _x25
  have h9 : p 2 4 := Classical.byContradiction (fun t => c2057 h h7 h1 t h0 h5 h3)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c1417 h h8 t h5 h3 h7 h4)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c671 h h8 h2 h3 t h1 h4)
  have h12 : ¬ p 1 3 := fun t => c2092 h _x11 t h11 h9 _x24 _x26
  have h13 : ¬ p 2 6 := fun t => c706 h h6 _x1 _x11 _x26 t h9
  have h14 : ¬ p 3 7 := fun t => c1720 h h10 h6 h9 h11 t _x27
  exact c665 h h8 h2 h13 h1 h12 h14
theorem c2989 (_x22 : ¬ p 3 7) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x13 : ¬ p 1 7) (_x21 : ¬ p 3 6) (_x6 : ¬ p 0 6) (_x8 : ¬ p 1 2) (_x24 : p 4 6) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c627 h _x6 t _x8 _x13 _x22 _x21)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c603 h _x6 _x1 _x8 t _x22 _x21)
  exact c1920 h _x4 h0 h1 _x27 _x26 _x24
theorem c2990 (_x11 : p 1 5) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h1 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h2 : ¬ p 0 6 := fun t => c2959 h t _x11 _x24 _x25 _x26 _x27
  have h3 : ¬ p 3 6 := fun t => c2971 h t _x11 _x24 _x25 _x26 _x27
  have h4 : ¬ p 1 7 := fun t => c2977 h t _x11 _x24 _x25 _x26 _x27
  have h5 : ¬ p 3 5 := fun t => c2985 h t _x11 _x24 _x25 _x26 _x27
  have h6 : p 0 4 := Classical.byContradiction (fun t => c2987 h t h5 h4 h3 h2 _x11 h0 h1 _x24 _x25 _x26)
  have h7 : ¬ p 0 1 := fun t => c2988 h t _x11 _x24 _x25 _x26 _x27
  have h8 : p 2 5 := Classical.byContradiction (fun t => c365 h h2 h7 h0 t h5 h3)
  have h9 : p 1 4 := Classical.byContradiction (fun t => c1073 h h2 h7 t h1 h5 h3)
  have h10 : p 3 7 := Classical.byContradiction (fun t => c2989 h t h7 h6 h4 h3 h2 h0 _x24 _x26 _x27)
  have h11 : ¬ p 2 3 := fun t => c2588 h h8 t h10 _x25 _x24 _x26
  have h12 : p 0 7 := Classical.byContradiction (fun t => c671 h t h2 h3 h11 h0 h4)
  have h13 : p 2 7 := Classical.byContradiction (fun t => c617 h h2 h7 h4 t h11 h3)
  exact c882 h h12 h6 h9 _x11 h8 h13
theorem c2991 (_x17 : p 2 6) (_x14 : ¬ p 2 3) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x4 : p 0 4) (_x13 : ¬ p 1 7) (_x11 : ¬ p 1 5) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c1912 h _x4 t _x17 _x26 _x27 _x25
  have h1 : ¬ p 0 7 := fun t => c1922 h t _x4 _x15 _x17 _x26 _x27
  exact c545 h h1 h0 _x14 _x20 _x11 _x13
theorem c2992 (_x20 : ¬ p 3 5) (_x22 : p 3 7) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x13 : ¬ p 1 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 3 := fun t => c1992 h _x4 t _x22 _x27 _x26 _x24
  have h1 : ¬ p 1 5 := fun t => c2990 h t _x24 _x25 _x26 _x27
  have h2 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h3 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h4 : p 2 4 := Classical.byContradiction (fun t => c7 h h0 _x1 h2 t h3 _x20)
  have h5 : ¬ p 2 3 := fun t => c2592 h h4 t _x22 _x27 _x26 _x24
  have h6 : ¬ p 2 6 := fun t => c2991 h t h5 h4 _x20 _x4 _x13 h1 _x25 _x26 _x27
  have h7 : p 0 6 := Classical.byContradiction (fun t => c389 h t _x1 h1 _x20 h5 h6)
  have h8 : ¬ p 3 4 := fun t => c1996 h h7 _x4 t _x22 _x27 _x26
  have h9 : ¬ p 2 7 := fun t => c1924 h h7 _x4 h4 t _x27 _x26
  exact c2279 h _x13 h1 h3 h8 h5 h9
theorem c2993 (_x14 : ¬ p 2 3) (_x6 : ¬ p 0 6) (_x7 : ¬ p 0 7) (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x1 : ¬ p 0 1) (_x13 : ¬ p 1 7) (_x11 : ¬ p 1 5) (_x8 : ¬ p 1 2) (_x23 : ¬ p 4 5) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c45 h _x3 _x1 _x11 _x23 t _x14)
  have h1 : p 3 6 := Classical.byContradiction (fun t => c671 h _x7 _x6 t _x14 _x8 _x13)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c577 h _x7 _x3 _x14 t _x11 _x13)
  exact c2604 h h2 h0 _x24 h1 _x22 _x27
theorem c2994 (_x22 : p 3 7) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x13 : ¬ p 1 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c2990 h t _x24 _x25 _x26 _x27
  have h1 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h2 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h3 : ¬ p 0 3 := fun t => c1992 h _x4 t _x22 _x27 _x26 _x24
  have h4 : p 3 5 := Classical.byContradiction (fun t => c2992 h t _x22 _x1 _x4 _x13 _x24 _x25 _x26 _x27)
  have h5 : ¬ p 0 7 := fun t => c2006 h t _x4 _x24 _x26 h4 _x22
  have h6 : ¬ p 0 6 := fun t => c2008 h t _x4 _x25 _x22 h4 _x26
  have h7 : p 2 3 := Classical.byContradiction (fun t => c2993 h t h6 h5 h3 _x22 _x1 _x13 h0 h1 h2 _x24 _x27)
  have h8 : ¬ p 2 7 := fun t => c2574 h t h7 h4 _x26 _x24 _x25
  have h9 : ¬ p 2 4 := fun t => c2592 h t h7 _x22 _x27 _x26 _x24
  exact c821 h h5 _x1 h0 h2 h9 h8
theorem c2995 (_x6 : ¬ p 0 6) (_x20 : p 3 5) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x13 : ¬ p 1 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c2994 h t _x1 _x4 _x13 _x24 _x25 _x26 _x27
  have h1 : ¬ p 1 5 := fun t => c2990 h t _x24 _x25 _x26 _x27
  have h2 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h3 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h4 : p 3 6 := Classical.byContradiction (fun t => c2989 h h0 _x1 _x4 _x13 t _x6 h2 _x24 _x26 _x27)
  have h5 : ¬ p 0 3 := fun t => c1984 h _x4 t h4 _x26 _x27 _x25
  have h6 : p 2 6 := Classical.byContradiction (fun t => c657 h _x6 h5 h0 _x13 h2 t)
  have h7 : ¬ p 2 3 := fun t => c2576 h h6 t _x20 _x27 _x25 _x24
  have h8 : ¬ p 2 4 := fun t => c2612 h h6 t _x25 _x27 _x20 h4
  exact c45 h h5 _x1 h1 h3 h8 h7
theorem c2996 (_x20 : p 3 5) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x13 : ¬ p 1 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 3 7 := fun t => c2994 h t _x1 _x4 _x13 _x24 _x25 _x26 _x27
  have h1 : ¬ p 1 5 := fun t => c2990 h t _x24 _x25 _x26 _x27
  have h2 : p 0 6 := Classical.byContradiction (fun t => c2995 h t _x20 _x1 _x4 _x13 _x24 _x25 _x26 _x27)
  have h3 : ¬ p 3 6 := fun t => c2012 h h2 _x4 _x25 _x27 _x20 t
  have h4 : ¬ p 0 3 := fun t => c1976 h h2 t _x20 _x27 _x25 _x24
  have h5 : ¬ p 0 2 := fun t => c2830 h t h4 h3 _x13 _x4 _x1 _x24 _x25 _x26 _x27
  have h6 : p 2 5 := Classical.byContradiction (fun t => c551 h h4 h5 t h1 _x13 h0)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c623 h h5 _x1 _x13 h0 h3 t)
  exact c1940 h h2 _x4 _x25 _x27 h6 h7
theorem c2997 (_x6 : p 0 6) (_x15 : p 2 4) (_x20 : ¬ p 3 5) (_x22 : ¬ p 3 7) (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 2 := fun t => c1900 h _x6 t _x15 _x25 _x27 _x26
  have h1 : ¬ p 2 7 := fun t => c1924 h _x6 _x4 _x15 t _x27 _x26
  exact c511 h h0 _x1 _x11 _x20 _x22 h1
theorem c2998 (_x1 : ¬ p 0 1) (_x4 : p 0 4) (_x13 : ¬ p 1 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c2990 h t _x24 _x25 _x26 _x27
  have h1 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h2 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h3 : ¬ p 3 7 := fun t => c2994 h t _x1 _x4 _x13 _x24 _x25 _x26 _x27
  have h4 : ¬ p 3 5 := fun t => c2996 h t _x1 _x4 _x13 _x24 _x25 _x26 _x27
  have h5 : p 2 4 := Classical.byContradiction (fun t => c2177 h _x13 h1 t h2 h4 h3)
  have h6 : ¬ p 0 6 := fun t => c2997 h t h5 h4 h3 _x1 _x4 h0 _x25 _x26 _x27
  have h7 : p 3 6 := Classical.byContradiction (fun t => c2989 h h3 _x1 _x4 _x13 t h6 h1 _x24 _x26 _x27)
  have h8 : ¬ p 0 3 := fun t => c1984 h _x4 t h7 _x26 _x27 _x25
  have h9 : ¬ p 2 3 := fun t => c2584 h h5 t h7 _x26 _x27 _x25
  have h10 : p 2 6 := Classical.byContradiction (fun t => c657 h h6 h8 h3 _x13 h1 t)
  exact c2991 h h10 h9 h5 h4 _x4 _x13 h0 _x25 _x26 _x27
theorem c2999 (_x6 : ¬ p 0 6) (_x20 : ¬ p 3 5) (_x22 : ¬ p 3 7) (_x4 : p 0 4) (_x13 : ¬ p 1 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h1 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h2 : p 2 4 := Classical.byContradiction (fun t => c2177 h _x13 h1 t h0 _x20 _x22)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c2998 h t _x4 _x13 _x24 _x25 _x26 _x27)
  have h4 : ¬ p 1 6 := fun t => c1456 h _x4 h3 t _x26 _x27 _x25
  have h5 : ¬ p 1 5 := fun t => c2990 h t _x24 _x25 _x26 _x27
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1431 h t _x6 h4 h5 _x20 _x22)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c1419 h _x6 t _x20 _x22 _x13 h4)
  have h8 : ¬ p 2 6 := fun t => c1922 h h6 _x4 h2 t _x26 _x27
  have h9 : ¬ p 0 2 := fun t => c1898 h h6 t h2 _x24 _x26 _x27
  have h10 : ¬ p 2 7 := fun t => c1952 h h6 h7 _x26 _x24 h2 t
  exact c2923 h _x20 h10 _x4 _x13 h9 h8 h5 _x25 _x26 _x27
theorem c3000 (_x20 : ¬ p 3 5) (_x22 : ¬ p 3 7) (_x4 : p 0 4) (_x13 : ¬ p 1 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c2998 h t _x4 _x13 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h2 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h3 : p 2 4 := Classical.byContradiction (fun t => c2177 h _x13 h1 t h2 _x20 _x22)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c2999 h t _x20 _x22 _x4 _x13 _x24 _x25 _x26 _x27)
  have h5 : ¬ p 2 7 := fun t => c1924 h h4 _x4 h3 t _x27 _x26
  have h6 : ¬ p 1 4 := fun t => c1444 h h4 h0 t _x25 _x27 _x26
  exact c2199 h h6 h1 h5 _x22 _x20 h2
theorem c3001 (_x6 : p 0 6) (_x22 : ¬ p 3 7) (_x4 : p 0 4) (_x13 : ¬ p 1 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c3000 h t _x22 _x4 _x13 _x24 _x25 _x26 _x27)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c2998 h t _x4 _x13 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 1 6 := fun t => c1456 h _x4 h1 t _x26 _x27 _x25
  have h3 : ¬ p 1 5 := fun t => c2990 h t _x24 _x25 _x26 _x27
  have h4 : ¬ p 3 6 := fun t => c2012 h _x6 _x4 _x25 _x27 h0 t
  have h5 : ¬ p 0 3 := fun t => c1976 h _x6 t h0 _x27 _x25 _x24
  have h6 : ¬ p 1 4 := fun t => c1444 h _x6 h1 t _x25 _x27 _x26
  have h7 : ¬ p 2 6 := fun t => c2909 h h4 h2 _x13 _x4 h6 t h3 _x6 _x24 _x25 _x26 _x27
  have h8 : p 2 4 := Classical.byContradiction (fun t => c2325 h _x13 h6 t h7 h4 _x22)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c635 h h5 t h7 h2 _x13 _x22)
  exact c1900 h _x6 h9 h8 _x25 _x27 _x26
theorem c3002 (_x22 : ¬ p 3 7) (_x4 : p 0 4) (_x13 : ¬ p 1 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c2998 h t _x4 _x13 _x24 _x25 _x26 _x27)
  have h1 : ¬ p 1 6 := fun t => c1456 h _x4 h0 t _x26 _x27 _x25
  have h2 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h3 : p 3 5 := Classical.byContradiction (fun t => c3000 h t _x22 _x4 _x13 _x24 _x25 _x26 _x27)
  have h4 : ¬ p 1 3 := fun t => c1184 h _x4 h0 t h3 _x27 _x25
  have h5 : ¬ p 0 6 := fun t => c3001 h t _x22 _x4 _x13 _x24 _x25 _x26 _x27
  have h6 : p 2 6 := Classical.byContradiction (fun t => c2857 h t h3 h4 h2 _x13 h5 _x22 _x24 _x25 _x26)
  have h7 : ¬ p 2 3 := fun t => c2576 h h6 t h3 _x27 _x25 _x24
  have h8 : ¬ p 0 2 := fun t => c1912 h _x4 t h6 _x26 _x27 _x25
  exact c631 h h5 h8 h7 _x22 _x13 h1
theorem c3003 (_x20 : p 3 5) (_x4 : p 0 4) (_x13 : ¬ p 1 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 7 := Classical.byContradiction (fun t => c3002 h t _x4 _x13 _x24 _x25 _x26 _x27)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c2998 h t _x4 _x13 _x24 _x25 _x26 _x27)
  have h2 : ¬ p 1 6 := fun t => c1456 h _x4 h1 t _x26 _x27 _x25
  have h3 : ¬ p 1 5 := fun t => c2990 h t _x24 _x25 _x26 _x27
  have h4 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h5 : ¬ p 0 7 := fun t => c2006 h t _x4 _x24 _x26 _x20 h0
  have h6 : ¬ p 0 6 := fun t => c2008 h t _x4 _x25 h0 _x20 _x26
  have h7 : ¬ p 1 3 := fun t => c1184 h _x4 h1 t _x20 _x27 _x25
  have h8 : ¬ p 0 2 := fun t => c2964 h t h5 _x4 _x20 _x13 h7 h6 _x24 _x25 _x26 _x27
  have h9 : p 2 4 := Classical.byContradiction (fun t => c737 h h6 h8 t h4 h3 h2)
  have h10 : ¬ p 2 7 := fun t => c2606 h t h9 _x24 _x26 _x20 h0
  have h11 : ¬ p 2 3 := fun t => c2592 h h9 t h0 _x27 _x26 _x24
  exact c663 h h5 h6 h2 h7 h11 h10
theorem c3004 (_x6 : ¬ p 0 6) (_x20 : ¬ p 3 5) (_x3 : ¬ p 0 3) (_x22 : p 3 7) (_x12 : ¬ p 1 6) (_x11 : ¬ p 1 5) (_x8 : ¬ p 1 2) (_x23 : ¬ p 4 5) (_x24 : p 4 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c461 h _x6 _x3 _x20 _x11 _x8 t)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c1121 h _x6 _x3 t _x23 _x11 _x12)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c463 h _x6 _x3 _x20 t _x8 _x12)
  exact c2626 h h0 h2 _x27 _x22 h1 _x24
theorem c3005 (_x4 : p 0 4) (_x13 : ¬ p 1 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c2990 h t _x24 _x25 _x26 _x27
  have h1 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h2 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h3 : p 0 1 := Classical.byContradiction (fun t => c2998 h t _x4 _x13 _x24 _x25 _x26 _x27)
  have h4 : ¬ p 1 6 := fun t => c1456 h _x4 h3 t _x26 _x27 _x25
  have h5 : p 3 7 := Classical.byContradiction (fun t => c3002 h t _x4 _x13 _x24 _x25 _x26 _x27)
  have h6 : ¬ p 0 3 := fun t => c1992 h _x4 t h5 _x27 _x26 _x24
  have h7 : ¬ p 3 5 := fun t => c3003 h t _x4 _x13 _x24 _x25 _x26 _x27
  have h8 : p 0 6 := Classical.byContradiction (fun t => c3004 h t h7 h6 h5 h4 h0 h1 h2 _x24 _x27)
  have h9 : ¬ p 3 4 := fun t => c1996 h h8 _x4 t h5 _x27 _x26
  have h10 : ¬ p 1 3 := fun t => c1300 h h8 h3 t h5 _x25 _x24
  have h11 : p 0 2 := Classical.byContradiction (fun t => c59 h h6 t h1 h0 h2 h9)
  have h12 : ¬ p 2 4 := fun t => c1900 h h8 h11 t _x25 _x27 _x26
  have h13 : ¬ p 2 6 := fun t => c1912 h _x4 h11 t _x26 _x27 _x25
  exact c2113 h h4 h10 h7 h2 h12 h13
theorem c3006 (_x9 : ¬ p 1 3) (_x6 : p 0 6) (_x20 : ¬ p 3 5) (_x13 : ¬ p 1 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c3005 h t _x13 _x24 _x25 _x26 _x27
  have h1 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h2 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h3 : p 0 2 := Classical.byContradiction (fun t => c51 h h0 t h1 _x9 _x20 h2)
  have h4 : ¬ p 2 4 := fun t => c1900 h _x6 h3 t _x25 _x27 _x26
  have h5 : p 0 5 := Classical.byContradiction (fun t => c113 h t h0 h4 h1 _x9 _x20)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c2233 h _x13 _x9 _x20 h2 h4 t)
  exact c1916 h h5 h3 h6 _x25 _x24 _x26
theorem c3007 (_x6 : p 0 6) (_x20 : ¬ p 3 5) (_x22 : p 3 7) (_x13 : ¬ p 1 7) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 4 := fun t => c3005 h t _x13 _x24 _x25 _x26 _x27
  have h1 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h2 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h3 : p 1 3 := Classical.byContradiction (fun t => c3006 h t _x6 _x20 _x13 _x24 _x25 _x26 _x27)
  have h4 : ¬ p 0 1 := fun t => c1372 h _x6 t h3 _x22 _x27 _x26
  have h5 : p 2 3 := Classical.byContradiction (fun t => c3 h h0 h4 h1 t _x20 h2)
  have h6 : ¬ p 2 4 := fun t => c2592 h t h5 _x22 _x27 _x26 _x24
  have h7 : ¬ p 2 5 := fun t => c2588 h t h5 _x22 _x25 _x24 _x26
  have h8 : p 0 3 := Classical.byContradiction (fun t => c7 h t h4 h1 h6 h2 _x20)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c9 h h0 h4 h1 h7 _x20 t)
  exact c1972 h _x6 h8 h9 _x25 _x27 _x26
theorem c3008 (_x1 : ¬ p 0 1) (_x17 : p 2 6) (_x20 : ¬ p 3 5) (_x22 : p 3 7) (_x4 : ¬ p 0 4) (_x24 : p 4 6) (_x25 : p 4 7) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 2 := fun t => c2942 h t _x24 _x25 _x26 _x27
  have h1 : ¬ p 4 5 := fun t => c2875 h t _x24 _x27 _x26 _x25
  have h2 : p 2 3 := Classical.byContradiction (fun t => c3 h _x4 _x1 h0 t _x20 h1)
  have h3 : ¬ p 2 5 := fun t => c2588 h t h2 _x22 _x25 _x24 _x26
  have h4 : ¬ p 3 4 := fun t => c2572 h _x17 h2 t _x25 _x27 _x26
  exact c9 h _x4 _x1 h0 h3 _x20 h4
end A5.SixCert
